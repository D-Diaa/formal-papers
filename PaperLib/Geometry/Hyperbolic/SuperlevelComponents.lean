/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Calculus.Gradient

/-!
# Connected-Component Decomposition of Planar Regular $C^2$ Superlevel Domains

Proves that any regular compactly supported $C^2$ planar superlevel domain
$\Omega = \{w \in \mathbb{C} : v(w) > 0\}$ decomposes into finitely many bounded open connected
components whose closures are pairwise disjoint, together with smooth isolating superlevel cutoffs
and smooth 1D partitions of unity on compact intervals.

## Main declarations

* `HyperbolicGeometry.finite_connectedComponents_superlevel`: finite decomposition of
  `{w : ℂ | 0 < v w}` into nonempty open bounded preconnected components with pairwise disjoint
  closures.
* `HyperbolicGeometry.exists_cutoff_connectedComponent_superlevel`: smooth isolating regular
  superlevel defining function `vC` for each connected component inside a prescribed open superset.
* `HyperbolicGeometry.exists_smooth_partition_Icc`: finite smooth nonnegative partition of unity
  subordinate to a given open cover of a compact subset of `ℝ`.
-/

public section

noncomputable section

open Complex Filter Metric Set TopologicalSpace Topology
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace HyperbolicGeometry

private lemma monotoneOn_of_deriv_pos_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hfpos : ∀ t ∈ Icc a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hfc
    (fun t ht ↦ (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hfd t (interior_subset ht)).deriv]
      exact hfpos t (interior_subset ht)

private lemma hasDerivAt_comp_add_smul {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (p u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v (p + s • u)) ⟪∇ v (p + t • u), u⟫_ℝ t := by
  have hdiff : DifferentiableAt ℝ v (p + t • u) :=
    (hv.differentiable (by norm_num)).differentiableAt
  have hv' : HasFDerivAt v (InnerProductSpace.toDual ℝ ℂ (∇ v (p + t • u))) (p + t • u) := by
    rw [toDual_gradient]; exact hdiff.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add p
  refine (hv'.comp_hasDerivAt t hline).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply]

private lemma exists_ball_same_connectedComponent {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hreg : ∀ w, v w = 0 → fderiv ℝ v w ≠ 0) {w₀ : ℂ} (hw₀ : w₀ ∈ closure {w | 0 < v w}) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w₁ ∈ ball w₀ δ ∩ {w | 0 < v w}, ∀ w₂ ∈ ball w₀ δ ∩ {w | 0 < v w},
        connectedComponentIn {w | 0 < v w} w₁ = connectedComponentIn {w | 0 < v w} w₂ := by
  let s : Set ℂ := {w | 0 < v w}
  have hs_open : IsOpen s := isOpen_lt continuous_const hv.continuous
  have hcl : 0 ≤ v w₀ := by
    rw [hv.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg] at hw₀
    exact hw₀
  rcases lt_or_eq_of_le hcl with hpos | hz
  · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hs_open w₀ hpos
    refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    have hpre : IsPreconnected (ball w₀ δ) := (convex_ball w₀ δ).isPreconnected
    exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hw₁.1 hsub hw₂.1)
  · have hfd0 : fderiv ℝ v w₀ ≠ 0 := hreg w₀ hz.symm
    let g : ℂ := ∇ v w₀
    have hg_norm : ‖g‖ = ‖fderiv ℝ v w₀‖ := TauCeti.norm_gradient_eq_norm_fderiv v w₀
    have hg_pos : 0 < ‖g‖ := by rw [hg_norm]; exact norm_pos_iff.mpr hfd0
    let u : ℂ := ‖g‖⁻¹ • g
    have hu_norm : ‖u‖ = 1 := by simp [u, hg_pos.ne']
    have hgu : ⟪g, u⟫_ℝ = ‖g‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    have hcont_g : Continuous (fun w : ℂ ↦ ⟪∇ v w, u⟫_ℝ) :=
      ((hv.gradient_right (m := 1) (by norm_num)).continuous).inner continuous_const
    have hnhd : {w : ℂ | ‖g‖ / 2 < ⟪∇ v w, u⟫_ℝ} ∈ 𝓝 w₀ :=
      (isOpen_lt continuous_const hcont_g).mem_nhds
        (by change ‖g‖ / 2 < ⟪g, u⟫_ℝ; linarith [hgu])
    obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.mp hnhd
    let p₀ : ℂ := w₀ + (ρ / 2) • u
    have hp₀_pos : 0 < v p₀ := by
      have hseg : ∀ t ∈ Icc (0 : ℝ) (ρ / 2), w₀ + t • u ∈ ball w₀ ρ := fun t ht ↦ by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hu_norm,
          mul_one]
        exact ht.2.trans_lt (half_lt_self hρ)
      let f : ℝ → ℝ := fun t ↦ v (w₀ + t • u)
      have hfc : ContinuousOn f (Icc 0 (ρ / 2)) :=
        (hv.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      have hmvt := exists_hasDerivAt_eq_slope f (fun t ↦ ⟪∇ v (w₀ + t • u), u⟫_ℝ) (half_pos hρ) hfc
        (fun t _ ↦ hasDerivAt_comp_add_smul hv w₀ u t)
      obtain ⟨c, hc, hc_eq⟩ := hmvt
      have hgt : ‖g‖ / 2 < (f (ρ / 2) - f 0) / (ρ / 2 - 0) :=
        hc_eq ▸ hρB (hseg c (Ioo_subset_Icc_self hc))
      have hf0 : f 0 = 0 := by simpa [f] using hz.symm
      rw [hf0, sub_zero, sub_zero, lt_div_iff₀ (half_pos hρ)] at hgt
      change 0 < f (ρ / 2)
      nlinarith [half_pos hρ, hg_pos]
    obtain ⟨δ₁, hδ₁, hδ₁B⟩ := Metric.isOpen_iff.mp hs_open p₀ hp₀_pos
    let δ : ℝ := min δ₁ (ρ / 4)
    have hδ : 0 < δ := lt_min hδ₁ (by positivity)
    refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    have hconn_p0 : ∀ w ∈ ball w₀ δ ∩ s,
        connectedComponentIn s w = connectedComponentIn s p₀ := fun w ⟨hwB, hws⟩ ↦ by
      have hwn : ‖w - w₀‖ < δ := mem_ball_iff_norm.mp hwB
      let t₀ : ℝ := ⟪w - w₀, u⟫_ℝ
      let y : ℂ := (w - w₀) - t₀ • u
      have hyu : ⟪y, u⟫_ℝ = 0 := by
        rw [show y = (w - w₀) - t₀ • u from rfl, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu_norm]
        dsimp only [t₀]
        ring
      have hpyth : ‖y‖ ^ 2 + t₀ ^ 2 = ‖w - w₀‖ ^ 2 := by
        have heq : w - w₀ = y + t₀ • u := by simp [y]
        conv_rhs => rw [heq, norm_add_sq_real]
        rw [real_inner_smul_right, hyu, mul_zero, mul_zero, add_zero, norm_smul,
          Real.norm_eq_abs, hu_norm, mul_one, sq_abs]
      have hynorm : ‖y‖ < δ := by
        nlinarith [sq_nonneg t₀, norm_nonneg y, norm_nonneg (w - w₀)]
      have ht₀norm : |t₀| < δ := by
        nlinarith [sq_nonneg ‖y‖, abs_nonneg t₀, norm_nonneg (w - w₀), sq_abs t₀]
      have ht₀_lt : t₀ < ρ / 2 := by
        linarith [(abs_lt.mp ht₀norm).2, min_le_right δ₁ (ρ / 4)]
      let γ₁ : ℝ → ℂ := fun θ ↦ w₀ + y + ((1 - θ) * t₀ + θ * (ρ / 2)) • u
      have hγ₁_cont : Continuous γ₁ := by fun_prop
      have hγ₁_sub : γ₁ '' Icc 0 1 ⊆ s := by
        rintro _ ⟨θ, hθ, rfl⟩
        have hball : ∀ θ' ∈ Icc (0 : ℝ) 1, γ₁ θ' ∈ ball w₀ ρ := fun θ' hθ' ↦ by
          let t' : ℝ := (1 - θ') * t₀ + θ' * (ρ / 2)
          have ht'_le : |t'| ≤ ρ / 2 := by
            have h1 : |t₀| ≤ ρ / 2 :=
              (lt_of_lt_of_le ht₀norm (min_le_right _ _)).le.trans (by linarith)
            have h2 : |ρ / 2| = ρ / 2 := abs_of_pos (half_pos hρ)
            have := abs_add_le ((1 - θ') * t₀) (θ' * (ρ / 2))
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ'.2),
              abs_of_nonneg hθ'.1, h2] at this
            nlinarith [hθ'.1, hθ'.2]
          have hy_lt : ‖y‖ < ρ / 4 := hynorm.trans_le (min_le_right _ _)
          have hsq : ‖γ₁ θ' - w₀‖ ^ 2 < ρ ^ 2 := by
            have heq : γ₁ θ' - w₀ = y + t' • u := by simp [γ₁, t', add_assoc]
            rw [heq, norm_add_sq_real, real_inner_smul_right, hyu, mul_zero, mul_zero, add_zero,
              norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs]
            have ht'_sq : t' ^ 2 ≤ ρ ^ 2 / 4 := by
              have : |t'| ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht'_le 2
              rw [sq_abs] at this
              linarith
            have hy_sq : ‖y‖ ^ 2 < ρ ^ 2 / 16 := by
              have : ‖y‖ ^ 2 < (ρ / 4) ^ 2 := pow_lt_pow_left₀ hy_lt (norm_nonneg _) two_ne_zero
              linarith
            linarith [sq_pos_of_pos hρ]
          rw [mem_ball_iff_norm]
          nlinarith [norm_nonneg (γ₁ θ' - w₀)]
        let φ : ℝ → ℝ := fun θ' ↦ v (γ₁ θ')
        have hφ_deriv : ∀ θ' ∈ Icc (0 : ℝ) 1,
            HasDerivAt φ ((ρ / 2 - t₀) * ⟪∇ v (γ₁ θ'), u⟫_ℝ) θ' := fun θ' _ ↦ by
          have hdiff : DifferentiableAt ℝ v (γ₁ θ') :=
            (hv.differentiable (by norm_num)).differentiableAt
          have hv' : HasFDerivAt v (InnerProductSpace.toDual ℝ ℂ (∇ v (γ₁ θ'))) (γ₁ θ') := by
            rw [toDual_gradient]; exact hdiff.hasFDerivAt
          have hl : HasDerivAt γ₁ ((ρ / 2 - t₀) • u) θ' := by
            have hd : HasDerivAt (fun x : ℝ ↦ (1 - x) * t₀ + x * (ρ / 2)) (ρ / 2 - t₀) θ' := by
              have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * t₀) (-1 * t₀) θ' := by
                simpa using ((hasDerivAt_id θ').const_sub (1 : ℝ)).mul_const t₀
              have h2 : HasDerivAt (fun x : ℝ ↦ x * (ρ / 2)) (ρ / 2) θ' := by
                simpa using (hasDerivAt_id θ').mul_const (ρ / 2)
              exact (h1.add h2).congr_deriv (by ring)
            simpa [γ₁] using (hd.smul_const u).const_add (w₀ + y)
          refine (hv'.comp_hasDerivAt θ' hl).congr_deriv ?_
          rw [map_smul, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
        have hφ_mono : MonotoneOn φ (Icc 0 1) :=
          monotoneOn_of_deriv_pos_Icc
            (hv.continuous.comp hγ₁_cont).continuousOn hφ_deriv fun θ' hθ' ↦
              mul_nonneg (sub_nonneg.mpr ht₀_lt.le)
                ((half_pos hg_pos).trans (hρB (hball θ' hθ'))).le
        have hγ0 : γ₁ 0 = w := by
          dsimp only [γ₁, y]; rw [sub_zero, one_mul, zero_mul, add_zero]; abel
        have hle : φ 0 ≤ φ θ := hφ_mono ⟨le_rfl, zero_le_one⟩ hθ hθ.1
        change 0 < v (γ₁ θ)
        change 0 < v w at hws
        linarith [show φ 0 = v w from congrArg v hγ0]
      let γ₂ : ℝ → ℂ := fun θ ↦ p₀ + (1 - θ) • y
      have hγ₂_cont : Continuous γ₂ := by fun_prop
      have hγ₂_sub : γ₂ '' Icc 0 1 ⊆ s := by
        rintro _ ⟨θ, hθ, rfl⟩
        refine hδ₁B ?_
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
        have h1 : (1 - θ) * ‖y‖ ≤ ‖y‖ :=
          mul_le_of_le_one_left (norm_nonneg y) (by linarith [hθ.1])
        exact h1.trans_lt (hynorm.trans_le (min_le_left _ _))
      have hpc₁ : IsPreconnected (γ₁ '' Icc 0 1) :=
        isPreconnected_Icc.image γ₁ hγ₁_cont.continuousOn
      have hpc₂ : IsPreconnected (γ₂ '' Icc 0 1) :=
        isPreconnected_Icc.image γ₂ hγ₂_cont.continuousOn
      have hjoin : γ₁ 1 = γ₂ 0 := by
        dsimp only [γ₁, γ₂, p₀]
        norm_num
        abel
      have hpc : IsPreconnected (γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1) :=
        hpc₁.union (γ₁ 1) ⟨(1 : ℝ), ⟨zero_le_one, le_rfl⟩, rfl⟩
          ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, hjoin.symm⟩ hpc₂
      have hw_mem : w ∈ γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 :=
        Or.inl ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, by
          dsimp only [γ₁, y]; rw [sub_zero, one_mul, zero_mul, add_zero]; abel⟩
      have hp_mem : p₀ ∈ γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 :=
        Or.inr ⟨(1 : ℝ), ⟨zero_le_one, le_rfl⟩, by simp [γ₂]⟩
      have hsub_union : γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 ⊆ s := union_subset hγ₁_sub hγ₂_sub
      exact connectedComponentIn_eq (hpc.subset_connectedComponentIn hw_mem hsub_union hp_mem)
    exact (hconn_p0 w₁ hw₁).trans (hconn_p0 w₂ hw₂).symm

/-- **Finite connected-component decomposition**: if `v : ℂ → ℝ` is `C²` with `{w | -1 ≤ v w}`
compact and `fderiv ℝ v w ≠ 0` on `{v = 0}`, then `{w | 0 < v w}` is a finite union of nonempty
open bounded preconnected sets whose closures are pairwise disjoint. -/
theorem finite_connectedComponents_superlevel {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : IsCompact {w | -1 ≤ v w}) (hreg : ∀ w, v w = 0 → fderiv ℝ v w ≠ 0) :
    ∃ F : Finset (Set ℂ),
      (∀ C ∈ F, C.Nonempty ∧ IsOpen C ∧ IsPreconnected C ∧ Bornology.IsBounded C ∧
        C ⊆ {w | 0 < v w}) ∧
      ({w | 0 < v w} = ⋃ C ∈ F, C) ∧
      (∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ → Disjoint (closure C₁) (closure C₂)) := by
  classical
  let s : Set ℂ := {w | 0 < v w}
  have hs_open : IsOpen s := isOpen_lt continuous_const hv.continuous
  have hcl_sub : closure s ⊆ {w | -1 ≤ v w} := by
    rw [hv.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg]
    intro w hw; change 0 ≤ v w at hw; change -1 ≤ v w; linarith
  have hcl_comp : IsCompact (closure s) := IsCompact.of_isClosed_subset hK isClosed_closure hcl_sub
  have hcov : ∀ w₀ : closure s, ∃ δ > 0,
      ∀ w₁ ∈ ball (w₀ : ℂ) δ ∩ s, ∀ w₂ ∈ ball (w₀ : ℂ) δ ∩ s,
        connectedComponentIn s w₁ = connectedComponentIn s w₂ := fun w₀ ↦
    exists_ball_same_connectedComponent hv hreg w₀.2
  choose δ hδ_pos hδ_cc using hcov
  obtain ⟨I, hI⟩ := hcl_comp.elim_finite_subcover
    (fun w₀ : closure s ↦ ball (w₀ : ℂ) (δ w₀)) (fun _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos ⟨z, hz⟩)⟩
  let fC (w₀ : closure s) : Set ℂ :=
    if h : (ball (w₀ : ℂ) (δ w₀) ∩ s).Nonempty then connectedComponentIn s h.some else ∅
  let F : Finset (Set ℂ) := (I.image fC).filter Set.Nonempty
  have hmem_F : ∀ C, C ∈ F ↔ C.Nonempty ∧ ∃ w ∈ s, C = connectedComponentIn s w := by
    intro C
    simp only [F, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w₀, _, rfl⟩, hne⟩
      refine ⟨hne, ?_⟩
      by_cases hne₀ : (ball (w₀ : ℂ) (δ w₀) ∩ s).Nonempty
      · simp only [fC, hne₀, ↓reduceDIte]
        exact ⟨hne₀.some, hne₀.some_mem.2, rfl⟩
      · simp only [fC, hne₀, ↓reduceDIte] at hne
        exact absurd rfl hne.ne_empty.symm
    · rintro ⟨hne, w, hws, rfl⟩
      have hw_cl : w ∈ closure s := subset_closure hws
      obtain ⟨w₀, hw₀I, hw_ball⟩ := mem_iUnion₂.mp (hI hw_cl)
      have hne₀ : (ball (w₀ : ℂ) (δ w₀) ∩ s).Nonempty := ⟨w, hw_ball, hws⟩
      refine ⟨⟨w₀, hw₀I, ?_⟩, hne⟩
      simp only [fC, hne₀, ↓reduceDIte]
      exact hδ_cc w₀ hne₀.some hne₀.some_mem w ⟨hw_ball, hws⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hne, w, hws, rfl⟩ := (hmem_F C).mp hC
    refine ⟨hne, hs_open.connectedComponentIn, isPreconnected_connectedComponentIn, ?_,
      connectedComponentIn_subset s w⟩
    exact hK.isBounded.subset ((connectedComponentIn_subset s w).trans
      (fun z (hz : 0 < v z) ↦ by change -1 ≤ v z; linarith))
  · ext w
    constructor
    · intro hws
      have hmem : connectedComponentIn s w ∈ F :=
        (hmem_F _).mpr ⟨⟨w, mem_connectedComponentIn hws⟩, w, hws, rfl⟩
      exact mem_iUnion₂.mpr ⟨_, hmem, mem_connectedComponentIn hws⟩
    · intro hw
      obtain ⟨C, hCF, hwC⟩ := mem_iUnion₂.mp hw
      obtain ⟨_, u, _, rfl⟩ := (hmem_F C).mp hCF
      exact connectedComponentIn_subset s u hwC
  · intro C₁ hC₁ C₂ hC₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨_, u₁, hu₁, rfl⟩ := (hmem_F C₁).mp hC₁
    obtain ⟨_, u₂, hu₂, rfl⟩ := (hmem_F C₂).mp hC₂
    have hz_cl : z ∈ closure s := closure_mono (connectedComponentIn_subset s u₁) hz₁
    obtain ⟨δz, hδz, hccz⟩ := exists_ball_same_connectedComponent hv hreg hz_cl
    obtain ⟨w₁, hw₁C, hw₁B⟩ := Metric.mem_closure_iff.mp hz₁ δz hδz
    obtain ⟨w₂, hw₂C, hw₂B⟩ := Metric.mem_closure_iff.mp hz₂ δz hδz
    have heq₁ : connectedComponentIn s u₁ = connectedComponentIn s w₁ :=
      connectedComponentIn_eq hw₁C
    have heq₂ : connectedComponentIn s u₂ = connectedComponentIn s w₂ :=
      connectedComponentIn_eq hw₂C
    exact hne (heq₁.trans ((hccz w₁ ⟨by simpa [mem_ball, dist_comm] using hw₁B,
      connectedComponentIn_subset s u₁ hw₁C⟩ w₂ ⟨by simpa [mem_ball, dist_comm] using hw₂B,
      connectedComponentIn_subset s u₂ hw₂C⟩).trans heq₂.symm))

/-- **Smooth isolating superlevel function**: given a finite decomposition of `{w | 0 < v w}` into
components `F` with pairwise disjoint closures and `closure {w | 0 < v w} ⊆ Ω` for an open set
`Ω`, each component `C ∈ F` admits a regular `C²` defining function `vC` with `{w | 0 < vC w} = C`
and `{-1 ≤ vC}` compact inside `Ω`. -/
theorem exists_cutoff_connectedComponent_superlevel {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : IsCompact {w | -1 ≤ v w}) (hreg : ∀ w, v w = 0 → fderiv ℝ v w ≠ 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hsub : closure {w | 0 < v w} ⊆ Ω)
    {F : Finset (Set ℂ)}
    (hFC : ∀ C ∈ F, C ⊆ {w | 0 < v w})
    (hFs : {w | 0 < v w} = ⋃ C ∈ F, C)
    (hdisj : ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ → Disjoint (closure C₁) (closure C₂))
    {C : Set ℂ} (hC : C ∈ F) :
    ∃ vC : ℂ → ℝ, ContDiff ℝ 2 vC ∧ IsCompact {w | -1 ≤ vC w} ∧
      (∀ w, vC w = 0 → fderiv ℝ vC w ≠ 0) ∧
      closure {w | 0 < vC w} ⊆ Ω ∧ C = {w | 0 < vC w} := by
  classical
  let s : Set ℂ := {w | 0 < v w}
  have hcl_comp : IsCompact (closure s) :=
    IsCompact.of_isClosed_subset hK isClosed_closure
      (by rw [hv.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg]
          exact fun w (hw : 0 ≤ v w) ↦ show -1 ≤ v w by linarith)
  have hs_cl : closure s = ⋃ C' ∈ F, closure C' := by
    dsimp only [s]; rw [hFs, Finset.closure_biUnion]
  have hC_cl_sub : ∀ C' ∈ F, closure C' ⊆ Ω := fun C' hC' ↦
    (closure_mono (hFC C' hC')).trans hsub
  let K : Set ℂ := closure C
  have hK_c : IsCompact K :=
    IsCompact.of_isClosed_subset hcl_comp isClosed_closure (closure_mono (hFC C hC))
  let U : Set ℂ := Ω ∩ (⋃ C' ∈ F.erase C, closure C')ᶜ
  have hU_open : IsOpen U := hΩ.inter
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl
  have hKU : K ⊆ U := fun w hw ↦ ⟨hC_cl_sub C hC hw, fun hmem ↦ by
    simp only [mem_iUnion, Finset.mem_erase, exists_prop] at hmem
    obtain ⟨C', ⟨hne, hC'F⟩, hw'⟩ := hmem
    exact (Set.disjoint_left.mp (hdisj C hC C' hC'F hne.symm)) hw hw'⟩
  obtain ⟨χ, hχ_cd, hχ_ran, hχ_one, hχ_hc, hχ_supp⟩ := hK_c.exists_contDiff_cutoff hU_open hKU
  have hχ_01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1 := fun w ↦ hχ_ran (mem_range_self w)
  let vC : ℂ → ℝ := fun w ↦ χ w * (v w + 2) - 2
  have hvC_cd : ContDiff ℝ 2 vC :=
    ((hχ_cd.of_le (by norm_num)).mul (hv.add contDiff_const)).sub contDiff_const
  have hset_eq : C = {w | 0 < vC w} := by
    ext w
    constructor
    · intro hwC
      have hχ1 : χ w = 1 := hχ_one (subset_closure hwC) |> interior_subset
      have hvw : 0 < v w := hFC C hC hwC
      simp only [mem_ofPred_eq, vC, hχ1, one_mul, add_sub_cancel_right]
      exact hvw
    · intro hvw
      change 0 < χ w * (v w + 2) - 2 at hvw
      have hχ_pos : 0 < χ w := by
        by_contra hnp
        have h0 : χ w = 0 := le_antisymm (not_lt.mp hnp) (hχ_01 w).1
        rw [h0, zero_mul, zero_sub] at hvw
        linarith
      have hwU : w ∈ U := hχ_supp (subset_tsupport χ (Function.mem_support.mpr hχ_pos.ne'))
      have hv_pos : 0 < v w := by
        by_contra hnv
        have hv_le : v w + 2 ≤ 2 := by linarith [not_lt.mp hnv]
        rcases le_or_gt (v w + 2) 0 with hneg | hpos2
        · have : χ w * (v w + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hχ_01 w).1 hneg
          linarith
        · have : χ w * (v w + 2) ≤ 1 * 2 :=
            mul_le_mul (hχ_01 w).2 hv_le hpos2.le zero_le_one
          linarith
      have hws : w ∈ {x | 0 < v x} := hv_pos
      rw [hFs] at hws
      obtain ⟨C', hC'F, hwC'⟩ := mem_iUnion₂.mp hws
      by_cases hcc : C' = C
      · rwa [← hcc]
      · exfalso
        exact hwU.2 (mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hcc, hC'F⟩, subset_closure hwC'⟩)
  have hvC_comp : IsCompact {w | -1 ≤ vC w} := by
    refine IsCompact.of_isClosed_subset hχ_hc.isCompact
      (isClosed_le continuous_const hvC_cd.continuous) fun w hw ↦ ?_
    change -1 ≤ χ w * (v w + 2) - 2 at hw
    by_contra hnts
    have h0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hnts
    rw [h0, zero_mul, zero_sub] at hw
    linarith
  have hvC_reg : ∀ w, vC w = 0 → fderiv ℝ vC w ≠ 0 := fun w hw0 ↦ by
    have hχ_pos : 0 < χ w := by
      by_contra hnp
      have h0 : χ w = 0 := le_antisymm (not_lt.mp hnp) (hχ_01 w).1
      rw [show vC w = χ w * (v w + 2) - 2 from rfl, h0, zero_mul, zero_sub] at hw0
      norm_num at hw0
    have hwU : w ∈ U := hχ_supp (subset_tsupport χ (Function.mem_support.mpr hχ_pos.ne'))
    have hwK : w ∈ K := by
      rcases lt_or_eq_of_le (hχ_01 w).2 with hlt | h1
      · have hv_pos : 0 < v w := by
          have : v w + 2 = 2 / χ w :=
            eq_div_of_mul_eq hχ_pos.ne' (by linarith [show χ w * (v w + 2) - 2 = 0 from hw0])
          have : 2 < 2 / χ w := (lt_div_iff₀ hχ_pos).mpr (by linarith)
          linarith
        have hws : w ∈ {x | 0 < v x} := hv_pos
        rw [hFs] at hws
        obtain ⟨C', hC'F, hwC'⟩ := mem_iUnion₂.mp hws
        by_cases hcc : C' = C
        · exact subset_closure (hcc ▸ hwC')
        · exact absurd (mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hcc, hC'F⟩,
            subset_closure hwC'⟩) hwU.2
      · have hvw : v w = 0 := by simp [vC, h1] at hw0; linarith
        have hw_fr : w ∈ frontier s := by
          rw [hv.continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero hreg]; exact hvw
        have hw_cl : w ∈ closure s := frontier_subset_closure hw_fr
        rw [hs_cl] at hw_cl
        obtain ⟨C', hC'F, hwC'⟩ := mem_iUnion₂.mp hw_cl
        by_cases hcc : C' = C
        · change w ∈ closure C; rwa [← hcc]
        · exact absurd (mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hcc, hC'F⟩, hwC'⟩) hwU.2
    have hev : vC =ᶠ[𝓝 w] v := by
      filter_upwards [isOpen_interior.mem_nhds (hχ_one hwK)] with y hy
      have h1 : χ y = 1 := interior_subset hy
      simp [vC, h1]
    rw [hev.fderiv_eq]
    have hvw : v w = 0 := by
      have h1 : χ w = 1 := hχ_one hwK |> interior_subset
      simp [vC, h1] at hw0
      linarith
    exact hreg w hvw
  refine ⟨vC, hvC_cd, hvC_comp, hvC_reg, ?_, hset_eq⟩
  rw [← hset_eq]
  exact hC_cl_sub C hC

/-- **Smooth 1D partition of unity**: for any compact `K ⊆ ℝ` covered by open sets
`(J i)_{i : ι}`, there exist a finite index set `I` and nonnegative compactly supported `C^∞`
functions `ψ i` with `tsupport (ψ i) ⊆ J i`, `∑ i ∈ I, ψ i y = 1` on `K`, and
`∑ i ∈ I, ψ i y ≤ 1` everywhere. -/
theorem exists_smooth_partition_Icc {K : Set ℝ} (hKc : IsCompact K)
    {ι : Type*} (J : ι → Set ℝ) (hJ_open : ∀ i, IsOpen (J i))
    (hJK : K ⊆ ⋃ i, J i) :
    ∃ (I : Finset ι) (ψ : ι → ℝ → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ J i ∧
        ∀ y, 0 ≤ ψ i y) ∧
      (∀ y ∈ K, ∑ i ∈ I, ψ i y = 1) ∧
      (∀ y, ∑ i ∈ I, ψ i y ≤ 1) := by
  classical
  let s_pt (y : K) : {i : ι // (y : ℝ) ∈ J i} :=
    ⟨Classical.choose (mem_iUnion.mp (hJK y.2)),
      Classical.choose_spec (mem_iUnion.mp (hJK y.2))⟩
  have hball : ∀ y : K, ∃ r > 0, closedBall (y : ℝ) r ⊆ J (s_pt y).1 := fun y ↦ by
    obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp (hJ_open (s_pt y).1) (y : ℝ) (s_pt y).2
    exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hδB⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨Y, hY⟩ := hKc.elim_finite_subcover (fun y : K ↦ ball (y : ℝ) (r y))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  let ftilde (y : K) : ℝ → ℝ :=
    Classical.choose ((isCompact_closedBall (y : ℝ) (r y)).exists_contDiff_cutoff
      (hJ_open (s_pt y).1) (hr_sub y))
  have hftilde : ∀ y : K, ContDiff ℝ (⊤ : ℕ∞) (ftilde y) ∧ range (ftilde y) ⊆ Icc 0 1 ∧
      closedBall (y : ℝ) (r y) ⊆ interior (ftilde y ⁻¹' {1}) ∧ HasCompactSupport (ftilde y) ∧
      tsupport (ftilde y) ⊆ J (s_pt y).1 := fun y ↦
    Classical.choose_spec ((isCompact_closedBall (y : ℝ) (r y)).exists_contDiff_cutoff
      (hJ_open (s_pt y).1) (hr_sub y))
  let S : ℝ → ℝ := fun x ↦ ∑ y ∈ Y, ftilde y x
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun y _ ↦ (hftilde y).1
  have hS_pos : ∀ x ∈ K, 0 < S x := fun x hx ↦ by
    obtain ⟨y, hyY, hxy⟩ := mem_iUnion₂.mp (hY hx)
    have h1 : ftilde y x = 1 :=
      ((hftilde y).2.2.1 (ball_subset_closedBall hxy)) |> interior_subset
    have hnn : ∀ z ∈ Y, 0 ≤ ftilde z x := fun z _ ↦ ((hftilde z).2.1 (mem_range_self x)).1
    have hle := Finset.single_le_sum hnn hyY
    linarith
  let U : Set ℝ := {x : ℝ | 0 < S x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hS_cd.continuous
  obtain ⟨θ, hθ_cd, hθ_ran, hθ_one, hθ_hc, hθ_supp⟩ := hKc.exists_contDiff_cutoff hU_open hS_pos
  let I : Finset ι := Y.image (fun y ↦ (s_pt y).1)
  let ψ (i : ι) (x : ℝ) : ℝ :=
    if i ∈ I then θ x * (∑ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i), ftilde y x) / S x else 0
  have hψ_inv : ∀ i x, x ∉ tsupport θ → ψ i x = 0 := fun i x hx ↦ by
    have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hi : i ∈ I <;> simp [ψ, hi, hθ0]
  have hψ_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) := fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [ψ, hi, ↓reduceIte]
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxU : x ∈ U
      · exact ((hθ_cd.contDiffAt.mul
          (ContDiff.sum fun y _ ↦ (hftilde y).1).contDiffAt).div
          hS_cd.contDiffAt (by change 0 < S x at hxU; exact hxU.ne'))
      · have hx_nts : x ∉ tsupport θ := fun hts ↦ hxU (hθ_supp hts)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_closure.isOpen_compl.mem_nhds hx_nts)] with z hz
        have hθz : θ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hθz]
    · simp only [ψ, hi, ↓reduceIte]; exact contDiff_const
  refine ⟨I, ψ, fun i ↦ ⟨hψ_cd i, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact hθ_hc.isCompact fun x hx ↦ ?_
    by_contra hnts
    exact hx (hψ_inv i x hnts)
  · by_cases hi : i ∈ I
    · have hsub : Function.support (ψ i) ⊆ ⋃ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i),
          tsupport (ftilde y) := fun x hx ↦ by
        simp only [ψ, hi, ↓reduceIte, Function.mem_support, ne_eq, div_eq_zero_iff, mul_eq_zero,
          not_or] at hx
        have hsum_ne : ∑ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i), ftilde y x ≠ 0 := hx.1.2
        obtain ⟨y, hyF, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        exact mem_iUnion₂.mpr ⟨y, hyF, subset_tsupport _ (Function.mem_support.mpr hy_ne)⟩
      have hcl_sub : ⋃ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i), tsupport (ftilde y) ⊆ J i := by
        intro x hx
        obtain ⟨y, hyF, hyx⟩ := mem_iUnion₂.mp hx
        rw [Finset.mem_filter] at hyF
        rw [← hyF.2]
        exact (hftilde y).2.2.2.2 hyx
      exact ((isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).closure_subset_iff.mpr
        hsub).trans hcl_sub
    · simp only [ψ, hi, ↓reduceIte]
      rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]
      exact empty_subset _
  · intro x
    by_cases hi : i ∈ I
    · simp only [ψ, hi, ↓reduceIte]
      have hθ0 : 0 ≤ θ x := (hθ_ran (mem_range_self x)).1
      have hnn : 0 ≤ ∑ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i), ftilde y x :=
        Finset.sum_nonneg fun y _ ↦ ((hftilde y).2.1 (mem_range_self x)).1
      have hS0 : 0 ≤ S x := Finset.sum_nonneg fun y _ ↦ ((hftilde y).2.1 (mem_range_self x)).1
      exact div_nonneg (mul_nonneg hθ0 hnn) hS0
    · simp only [ψ, hi, ↓reduceIte]; exact le_rfl
  · intro x hx
    have hθ1 : θ x = 1 := hθ_one hx |> interior_subset
    have hSp : 0 < S x := hS_pos x hx
    have hpart : ∑ i ∈ I, ∑ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i), ftilde y x = S x :=
      Finset.sum_fiberwise_of_maps_to (s := Y) (t := I) (g := fun y ↦ (s_pt y).1)
        (fun y hy ↦ Finset.mem_image_of_mem _ hy) (fun y ↦ ftilde y x)
    simp only [ψ]
    rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi]
    rw [← Finset.sum_div, ← Finset.mul_sum, hθ1, one_mul, hpart, div_self hSp.ne']
  · intro x
    by_cases hx : x ∈ U
    · have hSp : 0 < S x := hx
      have hθle : θ x ≤ 1 := (hθ_ran (mem_range_self x)).2
      have hpart : ∑ i ∈ I, ∑ y ∈ Y.filter (fun y ↦ (s_pt y).1 = i), ftilde y x = S x :=
        Finset.sum_fiberwise_of_maps_to (s := Y) (t := I) (g := fun y ↦ (s_pt y).1)
          (fun y hy ↦ Finset.mem_image_of_mem _ hy) (fun y ↦ ftilde y x)
      simp only [ψ]
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi]
      rw [← Finset.sum_div, ← Finset.mul_sum, hpart]
      change θ x * S x / S x ≤ 1
      rw [mul_div_cancel_right₀ _ hSp.ne']
      exact hθle
    · have hnts : x ∉ tsupport θ := fun hts ↦ hx (hθ_supp hts)
      have h0 : ∀ i ∈ I, ψ i x = 0 := fun i _ ↦ hψ_inv i x hnts
      rw [Finset.sum_eq_zero h0]
      exact zero_le_one

end HyperbolicGeometry
