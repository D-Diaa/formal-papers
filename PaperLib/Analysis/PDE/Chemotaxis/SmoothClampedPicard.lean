/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.ClampedForcing

import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Short-Time Gauss–Seidel Picard Contraction for Clamped Chemotaxis

This module proves short-time `ParabolicC2HolderSpace (1 / 2)` existence (with canonical Fermi-atlas
extension invariance) for smoothly clamped quasilinear parabolic chemotaxis systems with homogeneous
Neumann boundary conditions on smooth bounded Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`).

## Main results

* `PaperLib.Analysis.PDE.exists_clamped_chemotaxis_shortTime_canonical`: canonical short-time
  Gauss–Seidel Picard solver returning `(canU, canV)` with seam compatibility and `canU u = u`,
  `canV v = v`.
* `PaperLib.Analysis.PDE.exists_clamped_chemotaxis_shortTime`: short-time Gauss–Seidel Picard
  existence in `ParabolicC2HolderSpace (1 / 2) × ParabolicC2HolderSpace (1 / 2)`, preserving
  nonnegativity `u ≥ 0` via the active-locus drift minimum principle.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser, 1995.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Metric Set Topology InnerProductSpace TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BigOperators BoundedContinuousFunction ContDiff Gradient Laplacian NNReal

section ClampedPicard

variable {n : ℕ}

local notation "ParC2" n:arg hab:arg =>
  ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab

local notation "SlabH" n:arg a:arg b:arg =>
  HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ

local notation "Ck2" n:arg =>
  CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ

private abbrev SliceNeu (Ω : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) {hab : a < b}
    (w : ParC2 n hab) : Prop :=
  ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
    inner ℝ (gradient (fun z ↦ w (slabMk z t)) y) ν = 0

private lemma abs_slabHolder_apply_le {a b : ℝ} (F : SlabH n a b)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) : |F p| ≤ ‖F‖ := by
  have h1 : |F p| ≤ ‖F.toBoundedContinuousFunction‖ := by
    simpa [Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm p
  have h2 : ‖F.toBoundedContinuousFunction‖ ≤ ‖F‖ := by
    rw [HolderSpace.norm_def]
    exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
  exact h1.trans h2

private lemma abs_parC2_apply_le {a b : ℝ} {hab : a < b} (W : ParC2 n hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) : |W p| ≤ ‖W‖ := by
  have h1 : |W p| ≤ ‖valueL W‖ := by
    simpa [Real.norm_eq_abs] using (valueL W).norm_coe_le_norm p
  exact h1.trans (norm_valueL_le W)

private lemma abs_ck2_apply_le (w₀ : Ck2 n) (y : EuclideanSpace ℝ (Fin n)) :
    |w₀ y| ≤ ‖w₀‖ := by
  simpa [Real.norm_eq_abs] using w₀.norm_apply_le y

private lemma domainNeumann_upper_of_nonneg_shift (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d Λ : ℝ} (hd : 0 < d) (hΛ : 0 ≤ Λ) {a b : ℝ} (hab : a < b)
    (W : ParC2 n hab) {M₀ M_F : ℝ} (hM₀ : 0 ≤ M₀) (hMF : 0 ≤ M_F)
    (h_init : ∀ y ∈ closure Ω, W (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) ≤ M₀)
    (h_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ W (slabMk z t)) y) ν = 0)
    (h_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL W p - d * Δ (fun z ↦ W (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * W p ≤ M_F)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b)
    (hp : (p : ParabolicSpaceTime _).space ∈ closure Ω) :
    W p ≤ M₀ + (b - a) * M_F := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    TauCeti.PDE.parabolicC2TimeRightExt W t x - (M₀ + (t - a) * M_F)
  have hw_cont : ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc a b) := by
    have hswap : MapsTo Prod.swap (closure Ω ×ˢ Icc a b) (Icc a b ×ˢ univ) :=
      fun q hq ↦ ⟨hq.2, trivial⟩
    have hc1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        TauCeti.PDE.parabolicC2TimeRightExt W q.2 q.1) (closure Ω ×ˢ Icc a b) :=
      (TauCeti.PDE.continuousOn_parabolicC2TimeRightExt W).comp continuous_swap.continuousOn hswap
    exact hc1.sub (continuousOn_const.add
      ((continuousOn_snd.sub continuousOn_const).mul continuousOn_const))
  have hw_slice : ∀ (t : ℝ) (ht : t ∈ Icc a b),
      (fun y ↦ w y t) = (fun y ↦ W (slabMk y ⟨t, ht⟩)) - fun _ ↦ (M₀ + (t - a) * M_F) :=
    fun t ht ↦ funext fun y ↦ by
      simp [w, TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc W ht]
  have hw_grad : ∀ (t : ℝ) (ht : t ∈ Icc a b) (y : EuclideanSpace ℝ (Fin n)),
      gradient (fun z ↦ w z t) y = gradient (fun z ↦ W (slabMk z ⟨t, ht⟩)) y := fun t ht y ↦ by
    have hfd := (W.hasSpatialFDerivAt ⟨t, ht⟩ y).sub (hasFDerivAt_const (M₀ + (t - a) * M_F) y)
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y) = _
    rw [hw_slice t ht, hfd.fderiv, sub_zero, ← W.fderiv_eq ⟨t, ht⟩ y]; rfl
  have hmax := parabolic_neumann_drift_max_nonpos hn hΩ
    (t₀ := a) (T := b) (A := d) (B := 0) (L := 0)
    (α := fun _ _ ↦ d) (b := 0) (w := w)
    (fun _ _ _ _ ↦ hd.le) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp)
    hw_cont
    (fun x _ t ht ↦ (TauCeti.PDE.differentiableAt_parabolicC2TimeRightExt W ht x).sub
      (((differentiableAt_id.sub_const a).mul_const M_F).const_add M₀))
    (fun t ht x _ ↦ by
      rw [hw_slice t (Ioc_subset_Icc_self ht)]
      exact ((W.contDiff_spatialSlice ⟨t, Ioc_subset_Icc_self ht⟩).contDiffAt).sub contDiffAt_const)
    (fun t ht x _ ↦ by
      rw [hw_slice t (Ioc_subset_Icc_self ht)]
      exact (((W.contDiff_spatialSlice ⟨t, Ioc_subset_Icc_self ht⟩).differentiable
        (by norm_num) x).sub (differentiableAt_const _)))
    (fun x hx t ht hw_pos ↦ by
      have ht_cc : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hdt : deriv (w x) t = timeDerivL W (slabMk x ⟨t, ht_cc⟩) - M_F := by
        have h1 := TauCeti.PDE.hasDerivAt_parabolicC2TimeRightExt W ht x
        have h2 : HasDerivAt (fun s ↦ M₀ + (s - a) * M_F) M_F t :=
          ((((hasDerivAt_id t).sub_const a).mul_const M_F).const_add M₀).congr_deriv (by ring)
        exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
      have hlap : Laplacian.laplacian (fun y ↦ w y t) x =
          Laplacian.laplacian (fun y ↦ W (slabMk y ⟨t, ht_cc⟩)) x := by
        rw [hw_slice t ht_cc,
          ((W.contDiff_spatialSlice ⟨t, ht_cc⟩).contDiffAt.laplacian_sub contDiffAt_const),
          InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero]
      have hW_pos : 0 ≤ W (slabMk x ⟨t, ht_cc⟩) := by
        dsimp [w] at hw_pos
        rw [TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc W ht_cc] at hw_pos
        have hbar_nn : 0 ≤ M₀ + (t - a) * M_F :=
          add_nonneg hM₀ (mul_nonneg (sub_nonneg.mpr ht_cc.1) hMF)
        linarith
      have hpde_x := h_pde (slabMk x ⟨t, ht_cc⟩) (by simpa [space_slabMk] using subset_closure hx)
      simp only [space_slabMk, slabTime_slabMk] at hpde_x
      rw [hdt, hlap]
      simp only [Pi.zero_apply, inner_zero_left, add_zero, zero_mul]
      linarith [mul_nonneg hΛ hW_pos])
    (fun x hx t ht _ ν hν ↦ by
      rw [hw_grad t (Ioc_subset_Icc_self ht) x, h_bc ⟨t, Ioc_subset_Icc_self ht⟩ x hx ν hν])
    (fun x hx ↦ by
      dsimp [w]
      rw [TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc W (left_mem_Icc.mpr hab.le)]
      linarith [h_init x hx])
    (p : ParabolicSpaceTime _).space hp (slabTime p) (slabTime p).2
  dsimp [w] at hmax
  rw [TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc W (slabTime p).2,
    slabMk_space_slabTime] at hmax
  have hsub : (slabTime p : ℝ) - a ≤ b - a := sub_le_sub_right (slabTime p).2.2 a
  nlinarith [mul_le_mul_of_nonneg_right hsub hMF]

private lemma abs_domainNeumann_le_of_nonneg_shift (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d Λ : ℝ} (hd : 0 < d) (hΛ : 0 ≤ Λ) {a b : ℝ} (hab : a < b)
    (W : ParC2 n hab) (F : SlabH n a b) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (h_init : ∀ y ∈ closure Ω, |W (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩)| ≤ M₀)
    (h_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ W (slabMk z t)) y) ν = 0)
    (h_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL W p - d * Δ (fun z ↦ W (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * W p = F p)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b)
    (hp : (p : ParabolicSpaceTime _).space ∈ closure Ω) :
    |W p| ≤ M₀ + (b - a) * ‖F‖ := by
  have hFp : ∀ q : slab (E := EuclideanSpace ℝ (Fin n)) a b, |F q| ≤ ‖F‖ :=
    abs_slabHolder_apply_le F
  have hup := domainNeumann_upper_of_nonneg_shift hn hΩ hd hΛ hab W hM₀ (norm_nonneg F)
    (fun y hy ↦ (abs_le.mp (h_init y hy)).2) h_bc
    (fun q hq ↦ (h_pde q hq).trans_le ((le_abs_self (F q)).trans (hFp q))) p hp
  have hneg_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ (-W) (slabMk z t)) y) ν = 0 := fun t y hy ν hν ↦ by
    have hfun : (fun z ↦ (-W) (slabMk z t)) = -(fun z ↦ W (slabMk z t)) :=
      funext fun z ↦ ParabolicC2HolderSpace.neg_apply W _
    rw [hfun, TauCeti.gradient_neg, inner_neg_left, h_bc t y hy ν hν, neg_zero]
  have hlow := domainNeumann_upper_of_nonneg_shift hn hΩ hd hΛ hab (-W) hM₀ (norm_nonneg F)
    (fun y hy ↦ by rw [ParabolicC2HolderSpace.neg_apply]; linarith [(abs_le.mp (h_init y hy)).1])
    hneg_bc
    (fun q hq ↦ by
      have hfun : (fun z ↦ (-W) (slabMk z (slabTime q))) = -(fun z ↦ W (slabMk z (slabTime q))) :=
        funext fun z ↦ ParabolicC2HolderSpace.neg_apply W _
      rw [map_neg, HolderSpace.neg_apply, ParabolicC2HolderSpace.neg_apply, hfun,
        InnerProductSpace.laplacian_neg, Pi.neg_apply]
      linarith [h_pde q hq, (abs_le.mp (hFp q)).1]) p hp
  rw [ParabolicC2HolderSpace.neg_apply] at hlow
  exact abs_le.mpr ⟨by linarith, hup⟩

private lemma clamped_u_nonneg (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ B_u η B_v K : ℝ} (hd₁ : 0 < d₁) {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hF : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hF0_nn : ∀ s : ℝ, 0 ≤ clampF f B_u η B_v 0 s)
    (hK_pos : 0 < K)
    (hK_Phi : ∀ k ≤ 3, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} (hab : a < b) (U V : ParC2 n hab)
    (hU_init : ∀ y ∈ closure Ω, 0 ≤ U (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩))
    (hU_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ U (slabMk z t)) y) ν = 0)
    (hU_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL U p - d₁ * Δ (fun z ↦ U (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space =
          -TauCeti.PDE.divVec (fun y ↦
              (U (slabMk y (slabTime p)) * clampPhi Φ η B_v (V (slabMk y (slabTime p)))) •
                gradient (fun z ↦ V (slabMk z (slabTime p))) y)
              (p : ParabolicSpaceTime _).space +
            clampF f B_u η B_v (U p) (V p))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b)
    (hp : (p : ParabolicSpaceTime _).space ∈ closure Ω) :
    0 ≤ U p := by
  obtain ⟨hPhi_bdd, -, -⟩ := c2_lip_and_second_diff (hPhi3.of_le (by norm_num)) hK_pos.le
    fun k hk s ↦ hK_Phi k (by omega) s
  obtain ⟨hDPhi_cd, hK_DPhi⟩ := deriv_contDiff2_and_bound hPhi3 hK_Phi
  obtain ⟨hDPhi_bdd, -, -⟩ := c2_lip_and_second_diff hDPhi_cd hK_pos.le hK_DPhi
  obtain ⟨-, hF_lip, -⟩ := c2_lip_and_second_diff hF hK_pos.le hK_F
  let u_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ TauCeti.PDE.parabolicC2TimeRightExt U t x
  let b_fn : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x t ↦
    clampPhi Φ η B_v (V (slabMk x (projIcc a b hab.le t))) •
      gradient (fun z ↦ V (slabMk z (projIcc a b hab.le t))) x
  have hgradV_le : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖gradient (fun z ↦ V (slabMk z t)) x‖ ≤ ‖spatialFDerivL V‖ := fun t x ↦ by
    have h1 : ‖gradient (fun z ↦ V (slabMk z t)) x‖ = ‖spatialFDerivL V (slabMk x t)‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map, V.fderiv_eq t x]
    rw [h1]
    exact (spatialFDerivL V).norm_coe_le_norm (slabMk x t)
  have hlapV_le : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)),
      |Δ (fun z ↦ V (slabMk z t)) x| ≤ (n : ℝ) * ‖V‖ := fun t x ↦ by
    rw [laplacian_spatialSlice_eq_laplacianHolderL V t x]
    exact (abs_slabHolder_apply_le (laplacianHolderL (by norm_num) V)
      (slabMk x t)).trans (norm_laplacianHolderL_apply_le (by norm_num) V)
  let M_c : ℝ := K * ‖spatialFDerivL V‖ ^ 2 + K * ((n : ℝ) * ‖V‖)
  have hu_cont : ContinuousOn (Function.uncurry u_fn) (closure Ω ×ˢ Icc a b) := by
    have hswap : MapsTo Prod.swap (closure Ω ×ˢ Icc a b) (Icc a b ×ˢ univ) :=
      fun q hq ↦ ⟨hq.2, trivial⟩
    exact (TauCeti.PDE.continuousOn_parabolicC2TimeRightExt U).comp
      continuous_swap.continuousOn hswap
  have hmin := parabolic_neumann_drift_min_nonneg hn hΩ
    (t₀ := a) (T := b) (A := d₁) (B := K * ‖spatialFDerivL V‖) (L := M_c + K)
    (α := fun _ _ ↦ d₁) (v := u_fn) (b := b_fn)
    (fun _ _ _ _ ↦ hd₁.le) (fun _ _ _ _ ↦ le_rfl)
    (fun x _ t _ ↦ by
      dsimp [b_fn]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hPhi_bdd _) (hgradV_le _ x) (norm_nonneg _) hK_pos.le)
    hu_cont
    (fun x _ t ht ↦ TauCeti.PDE.differentiableAt_parabolicC2TimeRightExt U ht x)
    (fun t ht x _ ↦ by
      have heq : (fun y ↦ u_fn y t) = fun y ↦ U (slabMk y ⟨t, Ioc_subset_Icc_self ht⟩) :=
        funext fun y ↦ TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U (Ioc_subset_Icc_self ht) y
      rw [heq]; exact (U.contDiff_spatialSlice _).contDiffAt)
    (fun t ht x _ ↦ by
      have heq : (fun y ↦ u_fn y t) = fun y ↦ U (slabMk y ⟨t, Ioc_subset_Icc_self ht⟩) :=
        funext fun y ↦ TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U (Ioc_subset_Icc_self ht) y
      rw [heq]; exact (U.contDiff_spatialSlice _).differentiable (by norm_num) x)
    (fun x hx t ht hu_neg ↦ by
      have ht_cc : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hslice : (fun y ↦ u_fn y t) = fun y ↦ U (slabMk y ⟨t, ht_cc⟩) :=
        funext fun y ↦ TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U ht_cc y
      have hdt : deriv (u_fn x) t = timeDerivL U (slabMk x ⟨t, ht_cc⟩) :=
        (TauCeti.PDE.hasDerivAt_parabolicC2TimeRightExt U ht x).deriv
      have hb_eq : b_fn x t = clampPhi Φ η B_v (V (slabMk x ⟨t, ht_cc⟩)) •
          gradient (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x := by
        dsimp [b_fn]; rw [projIcc_of_mem hab.le ht_cc]
      have hpde_x := hU_pde (slabMk x ⟨t, ht_cc⟩) (by simpa [space_slabMk] using subset_closure hx)
      simp only [space_slabMk, slabTime_slabMk] at hpde_x
      rw [divVec_chemotaxis_flux (hPhi3.of_le (by norm_num))
        ((U.contDiff_spatialSlice ⟨t, ht_cc⟩).of_le one_le_two)
        (V.contDiff_spatialSlice ⟨t, ht_cc⟩) x] at hpde_x
      rw [hdt, hslice, hb_eq, real_inner_smul_left, real_inner_comm,
        show u_fn x t = U (slabMk x ⟨t, ht_cc⟩) from
          TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U ht_cc x]
      have hU_lt0 : U (slabMk x ⟨t, ht_cc⟩) < 0 := by
        simpa [u_fn, TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U ht_cc] using hu_neg
      set c : ℝ := -(deriv (clampPhi Φ η B_v) (V (slabMk x ⟨t, ht_cc⟩)) *
          ‖gradient (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x‖ ^ 2 +
        clampPhi Φ η B_v (V (slabMk x ⟨t, ht_cc⟩)) * Δ (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x)
      have hc_le : c ≤ M_c := by
        have h1 : |deriv (clampPhi Φ η B_v) (V (slabMk x ⟨t, ht_cc⟩)) *
            ‖gradient (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x‖ ^ 2| ≤
            K * ‖spatialFDerivL V‖ ^ 2 := by
          rw [abs_mul, show |‖gradient (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x‖ ^ 2| =
            ‖gradient (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x‖ ^ 2 from abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (hDPhi_bdd _)
            (pow_le_pow_left₀ (norm_nonneg _) (hgradV_le ⟨t, ht_cc⟩ x) 2) (sq_nonneg _) hK_pos.le
        have h2 : |clampPhi Φ η B_v (V (slabMk x ⟨t, ht_cc⟩)) *
            Δ (fun z ↦ V (slabMk z ⟨t, ht_cc⟩)) x| ≤ K * ((n : ℝ) * ‖V‖) := by
          rw [abs_mul]
          exact mul_le_mul (hPhi_bdd _) (hlapV_le ⟨t, ht_cc⟩ x) (abs_nonneg _) hK_pos.le
        dsimp [c, M_c]
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
      have hcU : M_c * U (slabMk x ⟨t, ht_cc⟩) ≤ c * U (slabMk x ⟨t, ht_cc⟩) :=
        mul_le_mul_of_nonpos_right hc_le hU_lt0.le
      have hF_diff : |clampF f B_u η B_v (U (slabMk x ⟨t, ht_cc⟩)) (V (slabMk x ⟨t, ht_cc⟩)) -
          clampF f B_u η B_v 0 (V (slabMk x ⟨t, ht_cc⟩))| ≤
          -K * U (slabMk x ⟨t, ht_cc⟩) := by
        have hl := hF_lip.dist_le_mul (U (slabMk x ⟨t, ht_cc⟩), V (slabMk x ⟨t, ht_cc⟩))
          (0, V (slabMk x ⟨t, ht_cc⟩))
        rw [Function.uncurry, Function.uncurry, Real.dist_eq, Prod.dist_eq, dist_self,
          Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _), abs_of_neg hU_lt0] at hl
        change |clampF f B_u η B_v (U (slabMk x ⟨t, ht_cc⟩)) (V (slabMk x ⟨t, ht_cc⟩)) -
          clampF f B_u η B_v 0 (V (slabMk x ⟨t, ht_cc⟩))| ≤
          K * -U (slabMk x ⟨t, ht_cc⟩) at hl
        linarith
      have hF_low : K * U (slabMk x ⟨t, ht_cc⟩) ≤
          clampF f B_u η B_v (U (slabMk x ⟨t, ht_cc⟩)) (V (slabMk x ⟨t, ht_cc⟩)) := by
        linarith [(abs_le.mp hF_diff).1, hF0_nn (V (slabMk x ⟨t, ht_cc⟩))]
      dsimp [c] at hcU
      linarith [hpde_x, hcU, hF_low])
    (fun x hx t ht _ ν hν ↦ by
      have ht_cc : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hslice : (fun y ↦ u_fn y t) = fun y ↦ U (slabMk y ⟨t, ht_cc⟩) :=
        funext fun y ↦ TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U ht_cc y
      rw [hslice, hU_bc ⟨t, ht_cc⟩ x hx ν hν])
    (fun x hx ↦ by
      simpa [u_fn, TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U (left_mem_Icc.mpr hab.le)]
        using hU_init x hx)
    (p : ParabolicSpaceTime _).space hp (slabTime p) (slabTime p).2
  dsimp only [u_fn] at hmin
  rwa [TauCeti.PDE.parabolicC2TimeRightExt_of_mem_Icc U (slabTime p).2,
    slabMk_space_slabTime] at hmin

private lemma can_congr_arg {a b : ℝ} {hab : a < b} {P : ParC2 n hab → Prop}
    (can : ∀ w : ParC2 n hab, P w → ParC2 n hab)
    {w₁ w₂ : ParC2 n hab} (h : w₁ = w₂) (hw₁ : P w₁) (hw₂ : P w₂) :
    can w₁ hw₁ = can w₂ hw₂ := by
  cases h; rfl

private lemma hasSliceNeu_sub {Ω : Set (EuclideanSpace ℝ (Fin n))} {a b : ℝ} {hab : a < b}
    {w₁ w₂ : ParC2 n hab}
    (h1 : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ w₁ (slabMk z t)) y) ν = 0)
    (h2 : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ w₂ (slabMk z t)) y) ν = 0) :
    ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ (w₁ - w₂) (slabMk z t)) y) ν = 0 :=
  fun t y hy ν hν ↦ by
    have hfd := (w₁.hasSpatialFDerivAt t y).sub (w₂.hasSpatialFDerivAt t y)
    have hgr : gradient (fun z ↦ (w₁ - w₂) (slabMk z t)) y =
        gradient (fun z ↦ w₁ (slabMk z t)) y - gradient (fun z ↦ w₂ (slabMk z t)) y := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y) = _
      have hfun : (fun z ↦ (w₁ - w₂) (slabMk z t)) =
          (fun z ↦ w₁ (slabMk z t)) - fun z ↦ w₂ (slabMk z t) :=
        funext fun z ↦ ParabolicC2HolderSpace.sub_apply _ _ _
      rw [hfun, hfd.fderiv, map_sub, ← w₁.fderiv_eq t y, ← w₂.fderiv_eq t y]; rfl
    rw [hgr, inner_sub_left, h1 t y hy ν hν, h2 t y hy ν hν, sub_self]

private lemma norm_apply_le_of_opNorm_le_one {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    (hT : ‖T‖ ≤ 1) (x : X) : ‖T x‖ ≤ ‖x‖ := by
  have h := T.le_of_opNorm_le hT x
  rwa [one_mul] at h

private lemma norm_eq_of_eq {X : Type*} [Norm X] {a b : X} (h : a = b) : ‖a‖ = ‖b‖ :=
  congrArg Norm.norm h

private lemma norm_sub_eq_of_eq {X : Type*} [AddGroup X] [Norm X] {a₁ a₂ b₁ b₂ : X}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) : ‖a₁ - a₂‖ = ‖b₁ - b₂‖ := by
  subst h₁; subst h₂; rfl

private lemma prod_mem_closedBall_iff {X : Type*} [SeminormedAddCommGroup X]
    {x₁ x₂ y₁ y₂ : X} {r : ℝ} :
    (x₁, x₂) ∈ Metric.closedBall (y₁, y₂) r ↔ ‖x₁ - y₁‖ ≤ r ∧ ‖x₂ - y₂‖ ≤ r := by
  rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_le_iff]

private lemma prod_dist_le_iff {X : Type*} [SeminormedAddCommGroup X]
    {x₁ x₂ y₁ y₂ : X} {r : ℝ} :
    dist (x₁, x₂) (y₁, y₂) ≤ r ↔ ‖x₁ - y₁‖ ≤ r ∧ ‖x₂ - y₂‖ ≤ r := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_le_iff]

private lemma norm_sub_le_dist_prod {X : Type*} [SeminormedAddCommGroup X]
    (x₁ x₂ y₁ y₂ : X) :
    ‖x₁ - y₁‖ ≤ dist (x₁, x₂) (y₁, y₂) ∧ ‖x₂ - y₂‖ ≤ dist (x₁, x₂) (y₁, y₂) := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma constTime_canonical_base_bound {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d Λ C_sch : ℝ} (hd : 0 < d) (hΛ : 0 ≤ Λ) (hC_pos : 0 < C_sch)
    (can : ∀ {a b : ℝ} (hab : a < b) (v : ParC2 n hab),
      (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) → ParC2 n hab)
    (hCan_bd : ∀ {a b : ℝ} (hab : a < b) (v : ParC2 n hab) (hv_bc)
      (F : SlabH n a b) (w₀ : Ck2 n),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
        closure Ω → timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * v p = F p) →
      (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient w₀ y) ν = 0) →
      (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) →
      ∀ B : ℝ, 0 ≤ B → (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B) →
        ‖can hab v hv_bc‖ ≤ C_sch * (‖F‖ + ‖w₀‖ + B))
    {a b : ℝ} (hab : a < b) (w₀ : Ck2 n)
    (hw₀_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient w₀ y) ν = 0)
    {R_init : ℝ} (hR_pos : 0 < R_init) (hw₀_norm : ‖w₀‖ ≤ R_init) :
    ∃ (W₀ : ParC2 n hab) (hW₀_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν,
        TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (fun z ↦ W₀ (slabMk z t)) y) ν = 0),
      (∀ y, W₀ (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) ∧
      ‖can hab W₀ hW₀_bc‖ ≤ C_sch * ((d * (n : ℝ) + 24 * Λ + 2) * R_init) := by
  have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨W₀, hW₀_def⟩ : ∃ x : ParC2 n hab, x = TauCeti.PDE.constTimeParabolicC2 hab w₀ := ⟨_, rfl⟩
  have hW₀_norm : ‖W₀‖ ≤ R_init := by
    rw [norm_eq_of_eq hW₀_def]
    exact _root_.le_trans (norm_apply_le_of_opNorm_le_one (TauCeti.PDE.constTimeParabolicC2 hab)
      (TauCeti.PDE.norm_constTimeParabolicC2_le_one hab) w₀) hw₀_norm
  have hW₀_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ W₀ (slabMk z t)) y) ν = 0 := fun t y hy ν hν ↦ by
    have hfun : (fun z ↦ W₀ (slabMk z t)) = w₀ := funext fun z ↦ by
      rw [congrArg (fun w ↦ w (slabMk z t)) hW₀_def,
        TauCeti.PDE.constTimeParabolicC2_apply, space_slabMk]
    rw [hfun]; exact hw₀_bc y hy ν hν
  have hW₀_init : ∀ y, W₀ (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y := fun y ↦
    (congrArg (fun w ↦ w (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩)) hW₀_def).trans
      (by rw [TauCeti.PDE.constTimeParabolicC2_apply, space_slabMk])
  obtain ⟨F_W₀, hFW₀_def⟩ : ∃ f : SlabH n a b,
      f = (-d) • laplacianHolderL hα_half W₀ + Λ • valueHolderL hα_half W₀ := ⟨_, rfl⟩
  have hpde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL W₀ p - d * Δ (fun z ↦ W₀ (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * W₀ p = F_W₀ p := fun p _ ↦ by
    have hdt0 : timeDerivL W₀ p = 0 :=
      (congrArg (fun w ↦ timeDerivL w p) hW₀_def).trans
        ((congrArg (fun g ↦ g p) (TauCeti.PDE.timeDerivL_constTimeParabolicC2 hab w₀)).trans
          (HolderSpace.zero_apply p))
    have hlap0 : Δ (fun z ↦ W₀ (slabMk z (slabTime p))) (p : ParabolicSpaceTime _).space =
        laplacianHolderL hα_half W₀ p := by
      simpa only [slabMk_space_slabTime] using
        laplacian_spatialSlice_eq_laplacianHolderL W₀ (slabTime p)
          (p : ParabolicSpaceTime _).space
    have hFW₀_p : F_W₀ p = -d * laplacianHolderL hα_half W₀ p + Λ * W₀ p :=
      (congrArg (fun g ↦ g p) hFW₀_def).trans
        ((HolderSpace.add_apply _ _ p).trans (congrArg₂ (· + ·)
          (HolderSpace.smul_apply _ _ p)
          ((HolderSpace.smul_apply _ _ p).trans
            (congrArg (Λ * ·) (valueHolderL_apply hα_half W₀ p)))))
    linarith only [hdt0, congrArg (d * ·) hlap0, hFW₀_p]
  have hFW₀_norm : ‖F_W₀‖ ≤ (d * (n : ℝ) + 24 * Λ) * R_init := by
    have h1 := norm_add_le ((-d) • laplacianHolderL hα_half W₀)
      (Λ • valueHolderL hα_half W₀)
    have h2 : ‖(-d) • laplacianHolderL hα_half W₀‖ ≤ d * (n : ℝ) * R_init := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((norm_laplacianHolderL_apply_le hα_half W₀).trans
          (mul_le_mul_of_nonneg_left hW₀_norm (Nat.cast_nonneg n))) hd.le
    have h3 : ‖Λ • valueHolderL hα_half W₀‖ ≤ 24 * Λ * R_init := by
      rw [norm_smul, Real.norm_of_nonneg hΛ]
      have hv := norm_valueHolderL_le_mul hα_half W₀
      nlinarith only [hΛ, hv, hW₀_norm]
    rw [norm_eq_of_eq hFW₀_def, add_mul]
    linarith only [h1, h2, h3]
  have h1 := hCan_bd hab W₀ hW₀_bc F_W₀ w₀ hpde hw₀_bc (fun y _ ↦ hW₀_init y) R_init hR_pos.le
    fun p _ ↦ (abs_parC2_apply_le W₀ p).trans hW₀_norm
  exact ⟨W₀, hW₀_bc, hW₀_init, _root_.le_trans h1
    (mul_le_mul_of_nonneg_left (by linarith only [hFW₀_norm, hw₀_norm]) hC_pos.le)⟩

private lemma canonical_stepSolve_sub_le (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d Λ C_sch : ℝ} (hd : 0 < d) (hΛ : 0 ≤ Λ)
    (can : ∀ {a b : ℝ} (hab : a < b) (v : ParC2 n hab),
      (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) → ParC2 n hab)
    (hCan_bd : ∀ {a b : ℝ} (hab : a < b) (v : ParC2 n hab) (hv_bc)
      (F : SlabH n a b) (w₀ : Ck2 n),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
        closure Ω → timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * v p = F p) →
      (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient w₀ y) ν = 0) →
      (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) →
      ∀ B : ℝ, 0 ≤ B → (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B) →
        ‖can hab v hv_bc‖ ≤ C_sch * (‖F‖ + ‖w₀‖ + B))
    (hSub : ∀ {a b : ℝ} (hab : a < b) (v₁ v₂ : ParC2 n hab) (hv₁) (hv₂) (hv₁₂),
      can hab (v₁ - v₂) hv₁₂ = can hab v₁ hv₁ - can hab v₂ hv₂)
    {a b : ℝ} (hab : a < b) (h_le1 : b - a ≤ 1) (w₀ : Ck2 n)
    {F₁ F₂ : SlabH n a b} {w₁ w₂ : ParC2 n hab}
    (hw₁_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL w₁ p - d * Δ (fun z ↦ w₁ (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * w₁ p = F₁ p)
    (hw₂_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL w₂ p - d * Δ (fun z ↦ w₂ (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * w₂ p = F₂ p)
    (hw₁_init : ∀ y ∈ closure Ω, w₁ (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y)
    (hw₂_init : ∀ y ∈ closure Ω, w₂ (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y)
    (hw₁_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ w₁ (slabMk z t)) y) ν = 0)
    (hw₂_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ w₂ (slabMk z t)) y) ν = 0) :
    ‖can hab w₁ hw₁_bc - can hab w₂ hw₂_bc‖ ≤ 2 * C_sch * ‖F₁ - F₂‖ := by
  have hbc₁₂ := hasSliceNeu_sub hw₁_bc hw₂_bc
  have heq_sub : can hab w₁ hw₁_bc - can hab w₂ hw₂_bc = can hab (w₁ - w₂) hbc₁₂ :=
    (hSub hab w₁ w₂ hw₁_bc hw₂_bc hbc₁₂).symm
  have hpde₁₂ : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL (w₁ - w₂) p - d * Δ (fun z ↦ (w₁ - w₂) (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * (w₁ - w₂) p = (F₁ - F₂) p := fun p hp ↦ by
    have h1 := hw₁_pde p hp
    have h2 := hw₂_pde p hp
    have hfun : (fun z ↦ (w₁ - w₂) (slabMk z (slabTime p))) =
        (fun z ↦ w₁ (slabMk z (slabTime p))) - fun z ↦ w₂ (slabMk z (slabTime p)) :=
      funext fun z ↦ ParabolicC2HolderSpace.sub_apply _ _ _
    rw [map_sub, HolderSpace.sub_apply, HolderSpace.sub_apply, ParabolicC2HolderSpace.sub_apply,
      hfun, ((w₁.contDiff_spatialSlice (slabTime p)).contDiffAt).laplacian_sub
        ((w₂.contDiff_spatialSlice (slabTime p)).contDiffAt)]
    linarith only [h1, h2]
  have hinit₁₂ : ∀ y ∈ closure Ω,
      (w₁ - w₂) (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = (0 : Ck2 n) y := fun y hy ↦ by
    rw [ParabolicC2HolderSpace.sub_apply, hw₁_init y hy, hw₂_init y hy, sub_self,
      CkHolderSpace.coe_zero, Pi.zero_apply]
  have h0_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (⇑(0 : Ck2 n)) y) ν = 0 := fun y _ ν _ ↦ by
    rw [CkHolderSpace.coe_zero]; simp [gradient]
  have hbdd₁₂ : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |(w₁ - w₂) p| ≤ ‖F₁ - F₂‖ := fun p hp ↦ by
    have h1 := abs_domainNeumann_le_of_nonneg_shift hn hΩ hd hΛ hab (w₁ - w₂) (F₁ - F₂) le_rfl
      (fun y hy ↦ by rw [hinit₁₂ y hy]; simp) hbc₁₂ hpde₁₂ p hp
    nlinarith only [h1, h_le1, norm_nonneg (F₁ - F₂)]
  have hsch := hCan_bd hab (w₁ - w₂) hbc₁₂ (F₁ - F₂) 0 hpde₁₂ h0_bc hinit₁₂
    ‖F₁ - F₂‖ (norm_nonneg _) hbdd₁₂
  rw [norm_zero, add_zero] at hsch
  rw [norm_eq_of_eq heq_sub]
  linarith only [hsch]

private lemma can_idempotent_and_trace {Ω : Set (EuclideanSpace ℝ (Fin n))} {a b : ℝ} {hab : a < b}
    (can : ∀ (v : ParC2 n hab), SliceNeu Ω a b v → ParC2 n hab)
    (hSub : ∀ (v₁ v₂ : ParC2 n hab) (hv₁ : SliceNeu Ω a b v₁) (hv₂ : SliceNeu Ω a b v₂)
      (hv₁₂ : SliceNeu Ω a b (v₁ - v₂)),
      can (v₁ - v₂) hv₁₂ = can v₁ hv₁ - can v₂ hv₂)
    (hZero : ∀ (v : ParC2 n hab) (hv_bc : SliceNeu Ω a b v) (t : Icc a b),
      (∀ y ∈ closure Ω, v (slabMk y t) = 0) → ∀ x, can v hv_bc (slabMk x t) = 0)
    (w_raw W₀ w_base : ParC2 n hab) {w₀ : Ck2 n}
    (hw_bc : SliceNeu Ω a b w_raw) (hW₀_bc : SliceNeu Ω a b W₀)
    (hcan_bc : SliceNeu Ω a b (can w_raw hw_bc))
    (hcan_eq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → can w_raw hw_bc p = w_raw p)
    (hw_init : ∀ y ∈ closure Ω, w_raw (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y)
    (hW₀_init : ∀ y, W₀ (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y)
    (hwb_def : w_base = can W₀ hW₀_bc) :
    can (can w_raw hw_bc) hcan_bc = can w_raw hw_bc ∧
    ∀ x, can w_raw hw_bc (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) =
      w_base (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) := by
  let t_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  refine ⟨?_, fun x ↦ ?_⟩
  · have hbc_diff := hasSliceNeu_sub hcan_bc hw_bc
    ext p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hz := hZero (can w_raw hw_bc - w_raw) hbc_diff t (fun y hy ↦ by
      rw [ParabolicC2HolderSpace.sub_apply, hcan_eq _ (by simpa using hy), sub_self]) x
    rw [hSub (can w_raw hw_bc) w_raw hcan_bc hw_bc hbc_diff,
      ParabolicC2HolderSpace.sub_apply] at hz
    exact sub_eq_zero.mp hz
  · have hbc_sub := hasSliceNeu_sub hw_bc hW₀_bc
    have hzero := hZero (w_raw - W₀) hbc_sub t_a (fun y hy ↦ by
      rw [ParabolicC2HolderSpace.sub_apply, hw_init y hy, hW₀_init y, sub_self]) x
    rw [hSub w_raw W₀ hw_bc hW₀_bc hbc_sub, ParabolicC2HolderSpace.sub_apply] at hzero
    exact (sub_eq_zero.mp hzero).trans (congrArg (fun w' ↦ w' (slabMk x t_a)) hwb_def.symm)

private lemma exists_canonical_linear_step (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d Λ : ℝ} (hd : 0 < d) (hΛ : 0 ≤ Λ) :
    ∃ (C_sch : ℝ)
      (can : ∀ {a b : ℝ} (hab : a < b) (v : ParC2 n hab),
        SliceNeu Ω a b v → ParC2 n hab)
      (stepSolve : ∀ {a b : ℝ} (hab : a < b), SlabH n a b →
        ∀ w₀ : Ck2 n, (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient w₀ y) ν = 0) → ParC2 n hab),
      0 < C_sch ∧
      (∀ {a b c : ℝ} (hab : a < b) (hbc : b < c) (v₁ : ParC2 n hab) (v₂ : ParC2 n hbc)
        (hv₁) (hv₂),
        (∀ y ∈ closure Ω,
          v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
            v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ y ∈ closure Ω,
          timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
            timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ x, can hab v₁ hv₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          can hbc v₂ hv₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
        (∀ x, timeDerivL (can hab v₁ hv₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          timeDerivL (can hbc v₂ hv₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))) ∧
      (∀ {a b : ℝ} (hab : a < b), b - a ≤ 1 →
        ∀ (w₀ : Ck2 n) (hw₀_bc : ∀ y ∈ frontier Ω, ∀ ν,
            TauCeti.PDE.HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient w₀ y) ν = 0)
          {R_init : ℝ}, 0 < R_init → ‖w₀‖ ≤ R_init →
          ∃ w_base : ParC2 n hab,
            ‖w_base‖ ≤ C_sch * ((d * (n : ℝ) + 24 * Λ + 2) * R_init) ∧
            (∀ F : SlabH n a b,
              let w := stepSolve hab F w₀ hw₀_bc
              (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
                (p : ParabolicSpaceTime _).space ∈ closure Ω →
                  timeDerivL w p - d * Δ (fun z ↦ w (slabMk z (slabTime p)))
                    (p : ParabolicSpaceTime _).space + Λ * w p = F p) ∧
              (∀ y ∈ closure Ω, w (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) ∧
              (∃ hw_bc : SliceNeu Ω a b w, can hab w hw_bc = w) ∧
              (∀ x, w (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) =
                w_base (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩)) ∧
              ‖w‖ ≤ 2 * C_sch * (‖F‖ + R_init)) ∧
            (∀ F₁ F₂ : SlabH n a b,
              ‖stepSolve hab F₁ w₀ hw₀_bc - stepSolve hab F₂ w₀ hw₀_bc‖ ≤
                2 * C_sch * ‖F₁ - F₂‖)) := by
  obtain ⟨C_sch, can, hC_pos, hSolve, hCan, hSub, hZero, hSeam⟩ :=
    exists_domainNeumann_canonical_schauder hn hΩ hd Λ
  generalize hstep_sym :
    (fun {a b : ℝ} (hab : a < b) (F : SlabH n a b) (w₀ : Ck2 n)
        (hw₀_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient w₀ y) ν = 0) ↦
      can hab (hSolve hab F w₀ hw₀_bc).choose
        (hSolve hab F w₀ hw₀_bc).choose_spec.2.2.1) = stepSolve
  have hstep_def := hstep_sym.symm
  refine ⟨C_sch, can, stepSolve, hC_pos, hSeam,
    fun {a b} hab h_le1 w₀ hw₀_bc {R_init} hR_pos hw₀_norm ↦ ?_⟩
  let t_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨W₀, hW₀_bc, hW₀_init, hwb_raw⟩ := constTime_canonical_base_bound hd hΛ hC_pos can
    (fun hab' v' hv' ↦ (hCan hab' v' hv').2.2.2.1) hab w₀ hw₀_bc hR_pos hw₀_norm
  obtain ⟨w_base, hwb_def⟩ : ∃ x : ParC2 n hab, x = can hab W₀ hW₀_bc := ⟨_, rfl⟩
  have hwb_norm : ‖w_base‖ ≤ C_sch * ((d * (n : ℝ) + 24 * Λ + 2) * R_init) := by
    rw [norm_eq_of_eq hwb_def]; exact hwb_raw
  refine ⟨w_base, hwb_norm, fun F ↦ ?_, fun F₁ F₂ ↦ ?_⟩
  · dsimp only
    let sol := hSolve hab F w₀ hw₀_bc
    obtain ⟨w_raw, hw_def⟩ : ∃ x, x = sol.choose := ⟨_, rfl⟩
    have hw_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL w_raw p - d * Δ (fun z ↦ w_raw (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + Λ * w_raw p = F p := by
      rw [hw_def]; exact sol.choose_spec.1
    have hw_init : ∀ y ∈ closure Ω, w_raw (slabMk y t_a) = w₀ y := by
      rw [hw_def]; exact sol.choose_spec.2.1
    have hw_bc : SliceNeu Ω a b w_raw := by
      rw [hw_def]; exact sol.choose_spec.2.2.1
    have hstep_eq : stepSolve hab F w₀ hw₀_bc = can hab w_raw hw_bc := by
      have h1 : stepSolve hab F w₀ hw₀_bc = can hab sol.choose sol.choose_spec.2.2.1 := by
        rw [hstep_def]
      exact h1.trans (can_congr_arg (can hab) hw_def.symm _ hw_bc)
    obtain ⟨hcan_eq, hcan_bc, hcan_pde, hcan_bd, -⟩ := hCan hab w_raw hw_bc
    have hw_bdd : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |w_raw p| ≤ R_init + ‖F‖ := fun p hp ↦ by
      have h1 := abs_domainNeumann_le_of_nonneg_shift hn hΩ hd hΛ hab w_raw F hR_pos.le
        (fun y hy ↦ by rw [hw_init y hy]; exact (abs_ck2_apply_le w₀ y).trans hw₀_norm)
        hw_bc hw_pde p hp
      nlinarith only [h1, h_le1, norm_nonneg F]
    have hnorm : ‖can hab w_raw hw_bc‖ ≤ 2 * C_sch * (‖F‖ + R_init) := by
      have h1 := hcan_bd F w₀ hw_pde hw₀_bc hw_init (R_init + ‖F‖) (by positivity) hw_bdd
      nlinarith only [h1, hC_pos, hw₀_norm, norm_nonneg F]
    obtain ⟨hcan_id, htrace_eq⟩ := can_idempotent_and_trace (can hab) (hSub hab) (hZero hab)
      w_raw W₀ w_base hw_bc hW₀_bc hcan_bc hcan_eq hw_init hW₀_init hwb_def
    rw [hstep_eq]
    exact ⟨hcan_pde F hw_pde, fun y hy ↦ (hcan_eq _ (by simpa using hy)).trans (hw_init y hy),
      ⟨hcan_bc, hcan_id⟩, htrace_eq, hnorm⟩
  · let sol₁ := hSolve hab F₁ w₀ hw₀_bc
    let sol₂ := hSolve hab F₂ w₀ hw₀_bc
    have hs1 : stepSolve hab F₁ w₀ hw₀_bc = can hab sol₁.choose sol₁.choose_spec.2.2.1 := by
      rw [hstep_def]
    have hs2 : stepSolve hab F₂ w₀ hw₀_bc = can hab sol₂.choose sol₂.choose_spec.2.2.1 := by
      rw [hstep_def]
    rw [norm_sub_eq_of_eq hs1 hs2]
    exact canonical_stepSolve_sub_le hn hΩ hd hΛ can
      (fun hab' v' hv' ↦ (hCan hab' v' hv').2.2.2.1) hSub hab h_le1 w₀
      sol₁.choose_spec.1 sol₂.choose_spec.1 sol₁.choose_spec.2.1 sol₂.choose_spec.2.1
      sol₁.choose_spec.2.2.1 sol₂.choose_spec.2.2.1

private lemma mem_iff_of_eq {α : Type*} {x y : α} {S : Set α} (h : x = y) : x ∈ S ↔ y ∈ S := by
  rw [h]

private lemma gs_fixedPoint_is_clamped_sol (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K : ℝ} (hd₁ : 0 < d₁)
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi2 : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hF0_nn : ∀ s : ℝ, 0 ≤ clampF f B_u η B_v 0 s)
    (hK_pos : 0 < K)
    (hK_Phi3 : ∀ k ≤ 3, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    (hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} (hab : a < b) (u₀ v₀ : Ck2 n)
    (hu₀_nn : ∀ y ∈ closure Ω, 0 ≤ u₀ y)
    (canU canV : ∀ (v : ParC2 n hab), SliceNeu Ω a b v → ParC2 n hab)
    (u v : ParC2 n hab)
    (hv_pde_raw : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + α * v p =
        compC2Holder hG_cd hK_pos.le hK_G
          (prodHolder (valueHolderL (by norm_num) u) (valueHolderL (by norm_num) v)) p)
    (hu_pde_raw : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL u p - d₁ * Δ (fun z ↦ u (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + 0 * u p =
        clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F u v p)
    (hv_init_raw : ∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y)
    (hu_init_raw : ∀ y ∈ closure Ω, u (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ y)
    (hv_can_raw : ∃ hv_bc : SliceNeu Ω a b v, canV v hv_bc = v)
    (hu_can_raw : ∃ hu_bc : SliceNeu Ω a b u, canU u hu_bc = u) :
    ∃ (hu_bc : SliceNeu Ω a b u) (hv_bc : SliceNeu Ω a b v),
      IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u v ∧
      (∀ y ∈ closure Ω,
        u (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ y ∧
        v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y) ∧
      canU u hu_bc = u ∧ canV v hv_bc = v := by
  obtain ⟨hv_bc, hv_can_id⟩ := hv_can_raw
  obtain ⟨hu_bc, hu_can_id⟩ := hu_can_raw
  have hv_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + α * v p =
          clampG g B_u η B_v (u p) (v p) := fun p hp ↦
    (hv_pde_raw p hp).trans
      (by rw [compC2Holder_apply, prodHolder_apply, valueHolderL_apply, valueHolderL_apply]; rfl)
  have hu_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL u p - d₁ * Δ (fun z ↦ u (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space =
          -TauCeti.PDE.divVec (fun y ↦
              (u (slabMk y (slabTime p)) * clampPhi Φ η B_v (v (slabMk y (slabTime p)))) •
                gradient (fun z ↦ v (slabMk z (slabTime p))) y)
              (p : ParabolicSpaceTime _).space +
            clampF f B_u η B_v (u p) (v p) := fun p hp ↦ by
    have h0 := hu_pde_raw p hp
    rw [zero_mul, add_zero] at h0
    exact h0.trans (clampedUForcing_apply hPhi3 hPhi2 hDPhi2 hF_cd hK_pos.le
      hK_Phi2 hK_DPhi2 hK_F u v p)
  have hu_nn : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → 0 ≤ u p :=
    clamped_u_nonneg hn hΩ hd₁ hPhi3 hF_cd hF0_nn hK_pos hK_Phi3 hK_F hab u v
      (fun y hy ↦ by rw [hu_init_raw y hy]; exact hu₀_nn y hy) hu_bc hu_pde
  exact ⟨hu_bc, hv_bc,
    ⟨hu_nn, fun t y hy ν hν ↦ ⟨hu_bc t y hy ν hν, hv_bc t y hy ν hν⟩, hu_pde, hv_pde⟩,
    fun y hy ↦ ⟨hu_init_raw y hy, hv_init_raw y hy⟩, hu_can_id, hv_can_id⟩

/-- **Canonical short-time Gauss–Seidel Picard existence for smoothly clamped chemotaxis**: returns
canonical extension operators `(canU, canV)` with seam compatibility such that for every
`R_init > 0`, there is `τ > 0` admitting a `(canU, canV)`-fixed clamped solution on `[a, b]`
whenever `0 < b - a ≤ τ`. -/
theorem exists_clamped_chemotaxis_shortTime_canonical (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v) :
    ∃ (canU canV : ∀ {a b : ℝ} (hab : a < b)
        (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
        (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      (∀ {a b c : ℝ} (hab : a < b) (hbc : b < c)
        (v₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
        (v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
        (hv₁) (hv₂),
        (∀ y ∈ closure Ω,
          v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
            v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ y ∈ closure Ω,
          timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
            timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ x, canU hab v₁ hv₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          canU hbc v₂ hv₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
        (∀ x, timeDerivL (canU hab v₁ hv₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          timeDerivL (canU hbc v₂ hv₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))) ∧
      (∀ {a b c : ℝ} (hab : a < b) (hbc : b < c)
        (v₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
        (v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
        (hv₁) (hv₂),
        (∀ y ∈ closure Ω,
          v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
            v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ y ∈ closure Ω,
          timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
            timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ x, canV hab v₁ hv₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          canV hbc v₂ hv₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
        (∀ x, timeDerivL (canV hab v₁ hv₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          timeDerivL (canV hbc v₂ hv₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))) ∧
      (∀ R_init : ℝ, 0 < R_init → ∃ τ > 0,
        ∀ {a b : ℝ} (hab : a < b), b - a ≤ τ →
          ∀ (u₀ v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
            (∀ y ∈ closure Ω, 0 ≤ u₀ y) →
            (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
              inner ℝ (gradient u₀ y) ν = 0) →
            (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
              inner ℝ (gradient v₀ y) ν = 0) →
            ‖u₀‖ ≤ R_init → ‖v₀‖ ≤ R_init →
            ∃ (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
              (hu_bc : _) (hv_bc : _),
              IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u v ∧
              (∀ y ∈ closure Ω,
                u (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ y ∧
                v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y) ∧
              canU hab u hu_bc = u ∧ canV hab v hv_bc = v) := by
  obtain ⟨C_schU, canU, stepU, hCU_pos, hSeamU, hLinU⟩ :=
    exists_canonical_linear_step hn hΩ hd₁ (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨C_schV, canV, stepV, hCV_pos, hSeamV, hLinV⟩ :=
    exists_canonical_linear_step hn hΩ hd₂ hα_nn
  obtain ⟨K, hK_pos, hPhi3, hF_cd, hG_cd, -, -, hF0_nn, -, hK_Phi3, hK_FG⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  have hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v) := hPhi3.of_le (by norm_num)
  have hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K :=
    fun k hk s ↦ hK_Phi3 k (by omega) s
  obtain ⟨hDPhi2, hK_DPhi2⟩ := deriv_contDiff2_and_bound hPhi3 hK_Phi3
  have hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K :=
    fun k hk p ↦ (hK_FG k hk p).1
  have hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K :=
    fun k hk p ↦ (hK_FG k hk p).2
  have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  refine ⟨canU, canV, hSeamU, hSeamV, fun R_init hR_pos ↦ ?_⟩
  obtain ⟨R_base, hRb_def⟩ : ∃ x : ℝ,
      x = (C_schU * (d₁ * (n : ℝ) + 2) + C_schV * (d₂ * (n : ℝ) + 24 * α + 2) + 1) * R_init :=
    ⟨_, rfl⟩
  have hRb_pos : 0 < R_base := by rw [hRb_def]; positivity
  obtain ⟨R_low, hRlow_def⟩ : ∃ x : ℝ, x = 24 * (R_base + 1) := ⟨_, rfl⟩
  have hRlow_pos : 0 < R_low := by rw [hRlow_def]; positivity
  obtain ⟨M_v_star, hMv_def⟩ : ∃ x : ℝ,
      x = 2 * C_schV * (K * (1 + 2 * R_low) + R_init) := ⟨_, rfl⟩
  have hMv_pos : 0 < M_v_star := by rw [hMv_def]; positivity
  obtain ⟨M_Fu_star, hMFu_def⟩ : ∃ x : ℝ,
      x = K * (3 * (n : ℝ) + 1) * (1 + R_low) * (1 + 24 * M_v_star) ^ 3 := ⟨_, rfl⟩
  have hMFu_pos : 0 < M_Fu_star := by rw [hMFu_def]; positivity
  obtain ⟨M_u_star, hMu_def⟩ : ∃ x : ℝ, x = 2 * C_schU * (M_Fu_star + R_init) := ⟨_, rfl⟩
  have hMu_pos : 0 < M_u_star := by rw [hMu_def]; positivity
  obtain ⟨R_ball, hRball_def⟩ : ∃ x : ℝ, x = R_base + M_u_star + M_v_star + 1 := ⟨_, rfl⟩
  have hRball_pos : 0 < R_ball := by rw [hRball_def]; positivity
  obtain ⟨M_tot, hMtot_def⟩ : ∃ x : ℝ, x = R_base + R_ball := ⟨_, rfl⟩
  have hMtot_pos : 0 < M_tot := by rw [hMtot_def]; positivity
  obtain ⟨C_LipV, hCLipV_def⟩ : ∃ x : ℝ, x = 96 * C_schV * K * (1 + 48 * M_tot) := ⟨_, rfl⟩
  have hCLipV_pos : 0 < C_LipV := by rw [hCLipV_def]; positivity
  obtain ⟨C_LipU_coef, hCLipU_def⟩ : ∃ x : ℝ,
      x = 600 * C_schU * K * ((n : ℝ) + 1) * (1 + 48 * M_tot) ^ 4 := ⟨_, rfl⟩
  have hCLipU_pos : 0 < C_LipU_coef := by rw [hCLipU_def]; positivity
  obtain ⟨C_LipTot, hCLip_def⟩ : ∃ x : ℝ, x = C_LipV + C_LipU_coef * (24 + C_LipV) := ⟨_, rfl⟩
  have hCLip_pos : 0 < C_LipTot := by rw [hCLip_def]; positivity
  obtain ⟨D_den, hD_def⟩ : ∃ x : ℝ, x = 2 * (C_LipTot + R_ball + 1) := ⟨_, rfl⟩
  have hD_pos : 0 < D_den := by rw [hD_def]; positivity
  let τ : ℝ := min 1 ((1 / D_den) ^ 4)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  refine ⟨τ, hτ_pos, fun {a b} hab h_le_τ u₀ v₀ hu₀_nn hu₀_bc hv₀_bc hu₀_norm hv₀_norm ↦ ?_⟩
  have h_le1 : b - a ≤ 1 := h_le_τ.trans (min_le_left _ _)
  have hh_pos : 0 < b - a := sub_pos.mpr hab
  have hh_q : (b - a) ^ (1 / 4 : ℝ) ≤ 1 / D_den := by
    have hle4 : b - a ≤ (1 / D_den) ^ 4 := h_le_τ.trans (min_le_right _ _)
    have hp := Real.rpow_le_rpow hh_pos.le hle4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hh_Rball : (b - a) ^ (1 / 4 : ℝ) * R_ball ≤ 1 := by
    have h1 : R_ball ≤ D_den := by rw [hD_def]; linarith [hCLip_pos, hRball_pos]
    calc (b - a) ^ (1 / 4 : ℝ) * R_ball ≤ (1 / D_den) * R_ball :=
          mul_le_mul_of_nonneg_right hh_q hRball_pos.le
      _ = R_ball / D_den := one_div_mul_eq_div D_den R_ball
      _ ≤ 1 := (div_le_one hD_pos).mpr h1
  have hh_Lip : C_LipTot * (b - a) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have h1 : 2 * C_LipTot ≤ D_den := by rw [hD_def]; linarith [hRball_pos]
    calc C_LipTot * (b - a) ^ (1 / 4 : ℝ) ≤ C_LipTot * (1 / D_den) :=
          mul_le_mul_of_nonneg_left hh_q hCLip_pos.le
      _ = C_LipTot / D_den := mul_one_div _ _
      _ ≤ 1 / 2 := (div_le_div_iff₀ hD_pos two_pos).mpr (by linarith)
  obtain ⟨u_base, hub_raw, hu_step_all, hu_step_sub⟩ :=
    hLinU hab h_le1 u₀ hu₀_bc hR_pos hu₀_norm
  obtain ⟨v_base, hvb_raw, hv_step_all, hv_step_sub⟩ :=
    hLinV hab h_le1 v₀ hv₀_bc hR_pos hv₀_norm
  have hub_norm : ‖u_base‖ ≤ R_base := by
    have hextra : 0 ≤ (C_schV * (d₂ * (n : ℝ) + 24 * α + 2) + 1) * R_init := by positivity
    have heq : C_schU * ((d₁ * (n : ℝ) + 24 * 0 + 2) * R_init) +
        (C_schV * (d₂ * (n : ℝ) + 24 * α + 2) + 1) * R_init = R_base := by
      rw [hRb_def]; ring
    linarith only [hub_raw, hextra, heq]
  have hvb_norm : ‖v_base‖ ≤ R_base := by
    have hextra : 0 ≤ (C_schU * (d₁ * (n : ℝ) + 2) + 1) * R_init := by positivity
    have heq : C_schV * ((d₂ * (n : ℝ) + 24 * α + 2) * R_init) +
        (C_schU * (d₁ * (n : ℝ) + 2) + 1) * R_init = R_base := by
      rw [hRb_def]; ring
    linarith only [hvb_raw, hextra, heq]
  obtain ⟨gForcing, hgF_def⟩ : ∃ f : ParC2 n hab → ParC2 n hab → SlabH n a b,
      f = fun u v ↦ compC2Holder hG_cd hK_pos.le hK_G
        (prodHolder (valueHolderL hα_half u) (valueHolderL hα_half v)) := ⟨_, rfl⟩
  obtain ⟨vStep, hvStep_def⟩ : ∃ f : ParC2 n hab → ParC2 n hab → ParC2 n hab,
      f = fun u v ↦ stepV hab (gForcing u v) v₀ hv₀_bc := ⟨_, rfl⟩
  obtain ⟨uForcing, huF_def⟩ : ∃ f : ParC2 n hab → ParC2 n hab → SlabH n a b,
      f = clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F := ⟨_, rfl⟩
  obtain ⟨uStep, huStep_def⟩ : ∃ f : ParC2 n hab → ParC2 n hab → ParC2 n hab,
      f = fun u v ↦ stepU hab (uForcing u (vStep u v)) u₀ hu₀_bc := ⟨_, rfl⟩
  obtain ⟨Φ_GS, hΦ_def⟩ :
      ∃ F : ParC2 n hab × ParC2 n hab → ParC2 n hab × ParC2 n hab,
      F = fun P ↦ (uStep P.1 P.2, vStep P.1 P.2) := ⟨_, rfl⟩
  have hΦ_eq : ∀ u v, Φ_GS (u, v) = (uStep u v, vStep u v) := fun _ _ ↦ by rw [hΦ_def]
  let t_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let S_ball : Set (ParC2 n hab × ParC2 n hab) :=
    Metric.closedBall (u_base, v_base) R_ball ∩
      (⋂ x : EuclideanSpace ℝ (Fin n),
        {P : ParC2 n hab × ParC2 n hab | P.1 (slabMk x t_a) = u_base (slabMk x t_a)}) ∩
      (⋂ x : EuclideanSpace ℝ (Fin n),
        {P : ParC2 n hab × ParC2 n hab | P.2 (slabMk x t_a) = v_base (slabMk x t_a)})
  have hS_closed : IsClosed S_ball := by
    refine (Metric.isClosed_closedBall.inter ?_).inter ?_
    · refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
      exact ((BoundedContinuousFunction.evalCLM ℝ (slabMk x t_a)).continuous.comp
        valueL.continuous).comp continuous_fst
    · refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
      exact ((BoundedContinuousFunction.evalCLM ℝ (slabMk x t_a)).continuous.comp
        valueL.continuous).comp continuous_snd
  have hbase_mem : (u_base, v_base) ∈ S_ball :=
    ⟨⟨Metric.mem_closedBall_self hRball_pos.le, mem_iInter.mpr fun _ ↦ rfl⟩,
     mem_iInter.mpr fun _ ↦ rfl⟩
  have hmaps : MapsTo Φ_GS S_ball S_ball := by
    rintro ⟨u, v⟩ ⟨⟨hball, hu_tr⟩, hv_tr⟩
    obtain ⟨hu_diff_norm, hv_diff_norm⟩ := prod_mem_closedBall_iff.mp hball
    have hu_zero : ∀ x, (u - u_base) (slabMk x t_a) = 0 := fun x ↦ by
      rw [ParabolicC2HolderSpace.sub_apply, (mem_iInter.mp hu_tr x), sub_self]
    have hv_zero : ∀ x, (v - v_base) (slabMk x t_a) = 0 := fun x ↦ by
      rw [ParabolicC2HolderSpace.sub_apply, (mem_iInter.mp hv_tr x), sub_self]
    have hu_low : ‖valueHolderL hα_half u‖ + ‖spatialFDerivHolderL hα_half u‖ ≤ R_low := by
      have hd := (norm_zeroInit_lowerHolder_le h_le1 (u - u_base) hu_zero).2
      have hb := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα_half u_base
      have h1 : u = u_base + (u - u_base) := (add_sub_cancel u_base u).symm
      have htri_v : ‖valueHolderL hα_half u‖ ≤
          ‖valueHolderL hα_half u_base‖ + ‖valueHolderL hα_half (u - u_base)‖ := by
        conv_lhs => rw [h1, map_add]
        exact norm_add_le _ _
      have htri_dx : ‖spatialFDerivHolderL hα_half u‖ ≤
          ‖spatialFDerivHolderL hα_half u_base‖ + ‖spatialFDerivHolderL hα_half (u - u_base)‖ := by
        conv_lhs => rw [h1, map_add]
        exact norm_add_le _ _
      have hd' : 24 * (b - a) ^ (1 / 4 : ℝ) * ‖u - u_base‖ ≤ 24 := by
        have hm := mul_le_mul_of_nonneg_left hu_diff_norm
          (by positivity : 0 ≤ 24 * (b - a) ^ (1 / 4 : ℝ))
        nlinarith only [hm, hh_Rball]
      rw [hRlow_def]; linarith only [htri_v, htri_dx, hb, hd, hd', hub_norm]
    have hv_low : ‖valueHolderL hα_half v‖ ≤ R_low := by
      have hd := (norm_zeroInit_lowerHolder_le h_le1 (v - v_base) hv_zero).2
      have hb := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα_half v_base
      have h1 : v = v_base + (v - v_base) := (add_sub_cancel v_base v).symm
      have htri_v : ‖valueHolderL hα_half v‖ ≤
          ‖valueHolderL hα_half v_base‖ + ‖valueHolderL hα_half (v - v_base)‖ := by
        conv_lhs => rw [h1, map_add]
        exact norm_add_le _ _
      have hd' : 24 * (b - a) ^ (1 / 4 : ℝ) * ‖v - v_base‖ ≤ 24 := by
        have hm := mul_le_mul_of_nonneg_left hv_diff_norm
          (by positivity : 0 ≤ 24 * (b - a) ^ (1 / 4 : ℝ))
        nlinarith only [hm, hh_Rball]
      rw [hRlow_def]
      linarith only [htri_v, hb, hd, hd', hvb_norm,
        norm_nonneg (spatialFDerivHolderL hα_half v_base),
        norm_nonneg (spatialFDerivHolderL hα_half (v - v_base))]
    have hg_norm : ‖gForcing u v‖ ≤ K * (1 + 2 * R_low) := by
      have hg_eq : gForcing u v = compC2Holder hG_cd hK_pos.le hK_G
          (prodHolder (valueHolderL hα_half u) (valueHolderL hα_half v)) := by rw [hgF_def]
      rw [norm_eq_of_eq hg_eq]
      have hp : ‖prodHolder (valueHolderL hα_half u) (valueHolderL hα_half v)‖ ≤ 2 * R_low := by
        have hp0 := norm_prodHolder_le (valueHolderL hα_half u) (valueHolderL hα_half v)
        linarith only [hp0, hu_low, hv_low, norm_nonneg (spatialFDerivHolderL hα_half u)]
      exact _root_.le_trans (norm_compC2Holder_le hG_cd hK_pos.le hK_G _)
        (mul_le_mul_of_nonneg_left (by linarith only [hp]) hK_pos.le)
    have hvn_eq : vStep u v = stepV hab (gForcing u v) v₀ hv₀_bc := by rw [hvStep_def]
    have hun_eq : uStep u v = stepU hab (uForcing u (vStep u v)) u₀ hu₀_bc := by rw [huStep_def]
    have hvn_norm : ‖vStep u v‖ ≤ M_v_star := by
      rw [norm_eq_of_eq hvn_eq]
      have h1 := (hv_step_all (gForcing u v)).2.2.2.2
      rw [hMv_def]; nlinarith only [h1, hCV_pos, hg_norm]
    have hFu_norm : ‖uForcing u (vStep u v)‖ ≤ M_Fu_star := by
      have hfu_eq : uForcing u (vStep u v) = clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le
          hK_Phi2 hK_DPhi2 hK_F u (vStep u v) := by rw [huF_def]
      rw [norm_eq_of_eq hfu_eq]
      have h1 := norm_clampedUForcing_le hPhi2 hDPhi2 hF_cd hK_pos hK_Phi2 hK_DPhi2 hK_F
        u (vStep u v) hRlow_pos.le hu_low
      have hV3 : (1 + 24 * ‖vStep u v‖) ^ 3 ≤ (1 + 24 * M_v_star) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hvn_norm]) 3
      rw [hMFu_def]; exact _root_.le_trans h1 (mul_le_mul_of_nonneg_left hV3 (by positivity))
    have hun_norm : ‖uStep u v‖ ≤ M_u_star := by
      rw [norm_eq_of_eq hun_eq]
      have h1 := (hu_step_all (uForcing u (vStep u v))).2.2.2.2
      rw [hMu_def]; nlinarith only [h1, hCU_pos, hFu_norm]
    rw [mem_iff_of_eq (hΦ_eq u v)]
    refine ⟨⟨prod_mem_closedBall_iff.mpr ⟨?_, ?_⟩, mem_iInter.mpr fun x ↦ ?_⟩,
      mem_iInter.mpr fun x ↦ ?_⟩
    · have htri := norm_sub_le (uStep u v) u_base
      rw [hRball_def]; linarith only [htri, hun_norm, hub_norm, hMv_pos]
    · have htri := norm_sub_le (vStep u v) v_base
      rw [hRball_def]; linarith only [htri, hvn_norm, hvb_norm, hMu_pos]
    · change uStep u v (slabMk x t_a) = u_base (slabMk x t_a)
      rw [hun_eq]; exact (hu_step_all (uForcing u (vStep u v))).2.2.2.1 x
    · change vStep u v (slabMk x t_a) = v_base (slabMk x t_a)
      rw [hvn_eq]; exact (hv_step_all (gForcing u v)).2.2.2.1 x
  have hcoe_rest : ∀ P : S_ball,
      ((hmaps.restrict Φ_GS S_ball S_ball P : S_ball) : ParC2 n hab × ParC2 n hab) = Φ_GS P.1 :=
    fun _ ↦ rfl
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ_GS S_ball S_ball) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun P₁ P₂ ↦ ?_⟩
    rcases P₁ with ⟨⟨u₁, v₁⟩, ⟨⟨hb₁, hu₁_tr⟩, hv₁_tr⟩⟩
    rcases P₂ with ⟨⟨u₂, v₂⟩, ⟨⟨hb₂, hu₂_tr⟩, hv₂_tr⟩⟩
    have hM_bound : ∀ {u v : ParC2 n hab}, (u, v) ∈ Metric.closedBall (u_base, v_base) R_ball →
        ‖u‖ ≤ M_tot ∧ ‖v‖ ≤ M_tot := fun {u v} hb ↦ by
      obtain ⟨hbu, hbv⟩ := prod_mem_closedBall_iff.mp hb
      have h1 := norm_le_insert' u u_base
      have h2 := norm_le_insert' v v_base
      exact ⟨by rw [hMtot_def]; linarith only [h1, hbu, hub_norm],
             by rw [hMtot_def]; linarith only [h2, hbv, hvb_norm]⟩
    obtain ⟨hu₁_M, hv₁_M⟩ := hM_bound hb₁
    obtain ⟨hu₂_M, hv₂_M⟩ := hM_bound hb₂
    have hm₁ := @hmaps (u₁, v₁) ⟨⟨hb₁, hu₁_tr⟩, hv₁_tr⟩
    rw [mem_iff_of_eq (hΦ_eq u₁ v₁)] at hm₁
    have hm₂ := @hmaps (u₂, v₂) ⟨⟨hb₂, hu₂_tr⟩, hv₂_tr⟩
    rw [mem_iff_of_eq (hΦ_eq u₂ v₂)] at hm₂
    obtain ⟨-, hvn₁_M⟩ := hM_bound hm₁.1.1
    obtain ⟨-, hvn₂_M⟩ := hM_bound hm₂.1.1
    rw [Subtype.dist_eq, Subtype.dist_eq, hcoe_rest, hcoe_rest, hΦ_eq, hΦ_eq]
    set D := dist (u₁, v₁) (u₂, v₂)
    have hD_nn : 0 ≤ D := dist_nonneg
    obtain ⟨hdu_D, hdv_D⟩ := norm_sub_le_dist_prod u₁ v₁ u₂ v₂
    have hdu_zero : ∀ x, (u₁ - u₂) (slabMk x t_a) = 0 := fun x ↦ by
      rw [ParabolicC2HolderSpace.sub_apply, mem_iInter.mp hu₁_tr x,
        mem_iInter.mp hu₂_tr x, sub_self]
    have hdv_zero : ∀ x, (v₁ - v₂) (slabMk x t_a) = 0 := fun x ↦ by
      rw [ParabolicC2HolderSpace.sub_apply, mem_iInter.mp hv₁_tr x,
        mem_iInter.mp hv₂_tr x, sub_self]
    have hdu_low : ‖valueHolderL hα_half (u₁ - u₂)‖ + ‖spatialFDerivHolderL hα_half (u₁ - u₂)‖ ≤
        24 * (b - a) ^ (1 / 4 : ℝ) * D := by
      have h := (norm_zeroInit_lowerHolder_le h_le1 (u₁ - u₂) hdu_zero).2
      have hm := mul_le_mul_of_nonneg_left hdu_D (by positivity : 0 ≤ 24 * (b - a) ^ (1 / 4 : ℝ))
      linarith only [h, hm]
    have hdv_low : ‖valueHolderL hα_half (v₁ - v₂)‖ ≤ 24 * (b - a) ^ (1 / 4 : ℝ) * D := by
      have h := (norm_zeroInit_lowerHolder_le h_le1 (v₁ - v₂) hdv_zero).2
      have hm := mul_le_mul_of_nonneg_left hdv_D (by positivity : 0 ≤ 24 * (b - a) ^ (1 / 4 : ℝ))
      linarith only [h, hm, norm_nonneg (spatialFDerivHolderL hα_half (v₁ - v₂))]
    have hvn_diff : ‖vStep u₁ v₁ - vStep u₂ v₂‖ ≤ C_LipV * (b - a) ^ (1 / 4 : ℝ) * D := by
      have hg_sub : ‖gForcing u₁ v₁ - gForcing u₂ v₂‖ ≤
          48 * K * (1 + 48 * M_tot) * (b - a) ^ (1 / 4 : ℝ) * D := by
        have hg1 : gForcing u₁ v₁ = compC2Holder hG_cd hK_pos.le hK_G
            (prodHolder (valueHolderL hα_half u₁) (valueHolderL hα_half v₁)) := by rw [hgF_def]
        have hg2 : gForcing u₂ v₂ = compC2Holder hG_cd hK_pos.le hK_G
            (prodHolder (valueHolderL hα_half u₂) (valueHolderL hα_half v₂)) := by rw [hgF_def]
        rw [norm_sub_eq_of_eq hg1 hg2]
        have h1 := norm_compC2Holder_sub_le hG_cd hK_pos.le hK_G
          (prodHolder (valueHolderL hα_half u₁) (valueHolderL hα_half v₁))
          (prodHolder (valueHolderL hα_half u₂) (valueHolderL hα_half v₂))
        have hp2 : 1 + ‖prodHolder (valueHolderL hα_half u₂) (valueHolderL hα_half v₂)‖ ≤
            1 + 48 * M_tot := by
          have hp := norm_prodHolder_le (valueHolderL hα_half u₂) (valueHolderL hα_half v₂)
          have hu2v := norm_valueHolderL_le_mul hα_half u₂
          have hv2v := norm_valueHolderL_le_mul hα_half v₂
          linarith only [hp, hu2v, hv2v, hu₂_M, hv₂_M]
        have hp_sub : ‖prodHolder (valueHolderL hα_half u₁) (valueHolderL hα_half v₁) -
            prodHolder (valueHolderL hα_half u₂) (valueHolderL hα_half v₂)‖ ≤
            48 * (b - a) ^ (1 / 4 : ℝ) * D := by
          rw [prodHolder_sub, ← map_sub, ← map_sub]
          have hp0 := norm_prodHolder_le (valueHolderL hα_half (u₁ - u₂))
            (valueHolderL hα_half (v₁ - v₂))
          linarith only [hp0, hdu_low, hdv_low,
            norm_nonneg (spatialFDerivHolderL hα_half (u₁ - u₂))]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hp2 hK_pos.le) hp_sub
          (norm_nonneg _) (by positivity)
        have heq_r : K * (1 + 48 * M_tot) * (48 * (b - a) ^ (1 / 4 : ℝ) * D) =
            48 * K * (1 + 48 * M_tot) * (b - a) ^ (1 / 4 : ℝ) * D := by ring
        linarith only [h1, hm, heq_r]
      have hsch : ‖vStep u₁ v₁ - vStep u₂ v₂‖ ≤ 2 * C_schV * ‖gForcing u₁ v₁ - gForcing u₂ v₂‖ := by
        have hv1 : vStep u₁ v₁ = stepV hab (gForcing u₁ v₁) v₀ hv₀_bc := by rw [hvStep_def]
        have hv2 : vStep u₂ v₂ = stepV hab (gForcing u₂ v₂) v₀ hv₀_bc := by rw [hvStep_def]
        rw [norm_sub_eq_of_eq hv1 hv2]
        exact hv_step_sub (gForcing u₁ v₁) (gForcing u₂ v₂)
      rw [hCLipV_def]; nlinarith only [hCV_pos, hsch, hg_sub]
    have hun_diff : ‖uStep u₁ v₁ - uStep u₂ v₂‖ ≤
        C_LipU_coef * (24 + C_LipV) * (b - a) ^ (1 / 4 : ℝ) * D := by
      have hFu_sub : ‖uForcing u₁ (vStep u₁ v₁) - uForcing u₂ (vStep u₂ v₂)‖ ≤
          300 * K * ((n : ℝ) + 1) * (1 + 48 * M_tot) ^ 4 *
            (‖valueHolderL hα_half (u₁ - u₂)‖ + ‖spatialFDerivHolderL hα_half (u₁ - u₂)‖ +
              ‖vStep u₁ v₁ - vStep u₂ v₂‖) := by
        have hf1 : uForcing u₁ (vStep u₁ v₁) = clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le
            hK_Phi2 hK_DPhi2 hK_F u₁ (vStep u₁ v₁) := by rw [huF_def]
        have hf2 : uForcing u₂ (vStep u₂ v₂) = clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le
            hK_Phi2 hK_DPhi2 hK_F u₂ (vStep u₂ v₂) := by rw [huF_def]
        rw [norm_sub_eq_of_eq hf1 hf2]
        exact norm_clampedUForcing_sub_le hPhi2 hDPhi2 hF_cd hK_pos hK_Phi2 hK_DPhi2
          hK_F u₁ (vStep u₁ v₁) u₂ (vStep u₂ v₂) hMtot_pos hu₁_M hvn₁_M hu₂_M hvn₂_M
      have hsch : ‖uStep u₁ v₁ - uStep u₂ v₂‖ ≤
          2 * C_schU * ‖uForcing u₁ (vStep u₁ v₁) - uForcing u₂ (vStep u₂ v₂)‖ := by
        have hu1 : uStep u₁ v₁ = stepU hab (uForcing u₁ (vStep u₁ v₁)) u₀ hu₀_bc := by
          rw [huStep_def]
        have hu2 : uStep u₂ v₂ = stepU hab (uForcing u₂ (vStep u₂ v₂)) u₀ hu₀_bc := by
          rw [huStep_def]
        rw [norm_sub_eq_of_eq hu1 hu2]
        exact hu_step_sub (uForcing u₁ (vStep u₁ v₁)) (uForcing u₂ (vStep u₂ v₂))
      have hsum : ‖valueHolderL hα_half (u₁ - u₂)‖ + ‖spatialFDerivHolderL hα_half (u₁ - u₂)‖ +
          ‖vStep u₁ v₁ - vStep u₂ v₂‖ ≤ (24 + C_LipV) * (b - a) ^ (1 / 4 : ℝ) * D := by
        linarith only [hdu_low, hvn_diff]
      have hm := mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 300 * K * ((n : ℝ) + 1) * (1 + 48 * M_tot) ^ 4)
      rw [hCLipU_def]
      nlinarith only [hCU_pos, hsch, hFu_sub, hm]
    have hCV_le : C_LipV * (b - a) ^ (1 / 4 : ℝ) * D ≤ (1 / 2 : ℝ) * D := by
      have h1 : C_LipV ≤ C_LipTot := by
        have : 0 ≤ C_LipU_coef * (24 + C_LipV) := by positivity
        rw [hCLip_def]; linarith
      exact mul_le_mul_of_nonneg_right
        (_root_.le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) hh_Lip) hD_nn
    have hCU_le : C_LipU_coef * (24 + C_LipV) * (b - a) ^ (1 / 4 : ℝ) * D ≤ (1 / 2 : ℝ) * D := by
      have h1 : C_LipU_coef * (24 + C_LipV) ≤ C_LipTot := by
        rw [hCLip_def]; linarith [hCLipV_pos]
      exact mul_le_mul_of_nonneg_right
        (_root_.le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) hh_Lip) hD_nn
    have hcoe_half : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe_half]
    exact prod_dist_le_iff.mpr ⟨by linarith only [hun_diff, hCU_le],
      by linarith only [hvn_diff, hCV_le]⟩
  obtain ⟨⟨u, v⟩, -, hfix, -, -⟩ := hcontract.exists_fixedPoint' hS_closed.isComplete hmaps
    hbase_mem (edist_ne_top _ _)
  have hfix_pair : (uStep u v, vStep u v) = (u, v) := (hΦ_eq u v).symm.trans hfix
  have hv_eq_step : vStep u v = v := congrArg Prod.snd hfix_pair
  have hv_eq : stepV hab (gForcing u v) v₀ hv₀_bc = v := by
    have h1 : vStep u v = stepV hab (gForcing u v) v₀ hv₀_bc := by rw [hvStep_def]
    exact h1.symm.trans hv_eq_step
  have hu_eq : stepU hab (uForcing u v) u₀ hu₀_bc = u := by
    have h1 : uStep u v = stepU hab (uForcing u (vStep u v)) u₀ hu₀_bc := by rw [huStep_def]
    rw [hv_eq_step] at h1
    exact h1.symm.trans (congrArg Prod.fst hfix_pair)
  obtain ⟨hv_pde_raw, hv_init_raw, hv_can_raw, -, -⟩ := hv_step_all (gForcing u v)
  obtain ⟨hu_pde_raw, hu_init_raw, hu_can_raw, -, -⟩ := hu_step_all (uForcing u v)
  rw [hv_eq] at hv_pde_raw hv_init_raw hv_can_raw
  rw [hu_eq] at hu_pde_raw hu_init_raw hu_can_raw
  have hgF_app : ∀ p, gForcing u v p = compC2Holder hG_cd hK_pos.le hK_G
      (prodHolder (valueHolderL hα_half u) (valueHolderL hα_half v)) p := fun p ↦ by rw [hgF_def]
  have huF_app : ∀ p, uForcing u v p =
      clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F u v p := fun p ↦ by
    rw [huF_def]
  obtain ⟨hu_bc, hv_bc, hcl_sol, hinit_sol, hu_can_id, hv_can_id⟩ :=
    gs_fixedPoint_is_clamped_sol hn hΩ hd₁ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd hF0_nn hK_pos
      hK_Phi3 hK_Phi2 hK_DPhi2 hK_F hK_G hab u₀ v₀ hu₀_nn (canU hab) (canV hab)
      u v
      (fun p hp ↦ (hv_pde_raw p hp).trans (hgF_app p))
      (fun p hp ↦ (hu_pde_raw p hp).trans (huF_app p))
      hv_init_raw hu_init_raw hv_can_raw hu_can_raw
  exact ⟨u, v, hu_bc, hv_bc, hcl_sol, hinit_sol, hu_can_id, hv_can_id⟩

/-- **Short-time Gauss–Seidel Picard existence for smoothly clamped chemotaxis**: for every
`R_init > 0`, there exists a step horizon `τ > 0` such that any Neumann-compatible initial pair
`u₀, v₀ ∈ C^{2, 1/2}_b(ℝⁿ)` with `u₀ ≥ 0` on `closure Ω` and `‖u₀‖, ‖v₀‖ ≤ R_init` admits a
classical `ParabolicC2HolderSpace (1 / 2)` clamped chemotaxis solution on `[a, b]` whenever
`0 < b - a ≤ τ`. -/
theorem exists_clamped_chemotaxis_shortTime (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v)
    {R_init : ℝ} (hR : 0 < R_init) :
    ∃ τ > 0, ∀ {a b : ℝ} (hab : a < b), b - a ≤ τ →
      ∀ (u₀ v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        (∀ y ∈ closure Ω, 0 ≤ u₀ y) →
        (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient u₀ y) ν = 0) →
        (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient v₀ y) ν = 0) →
        ‖u₀‖ ≤ R_init → ‖v₀‖ ≤ R_init →
        ∃ u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
          IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u v ∧
          ∀ y ∈ closure Ω,
            u (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ y ∧
            v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y := by
  obtain ⟨_, _, -, -, hshort⟩ :=
    exists_clamped_chemotaxis_shortTime_canonical hn hΩ hd₁ hd₂ hα_nn hΦ hf hg hf_nn hg_nn
      hBu hη hBv
  obtain ⟨τ, hτ, hsol⟩ := hshort R_init hR
  refine ⟨τ, hτ, fun hab hle u₀ v₀ hu₀_nn hu₀_bc hv₀_bc hu₀_n hv₀_n ↦ ?_⟩
  obtain ⟨u, v, _, _, hcl, hinit, -, -⟩ :=
    hsol hab hle u₀ v₀ hu₀_nn hu₀_bc hv₀_bc hu₀_n hv₀_n
  exact ⟨u, v, hcl, hinit⟩

end ClampedPicard

end PaperLib.Analysis.PDE

end
