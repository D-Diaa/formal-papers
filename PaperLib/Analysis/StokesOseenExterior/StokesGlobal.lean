/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesBoundary

import PaperLib.Analysis.StokesOseenExterior.StokesInterior
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Stokes $H^2 \times H^1$ Regularity and Scale-Invariant Ball Bounds

This module assembles global second-order $H^2 \times H^1$ Stokes regularity on bounded
$C^{3,0}$ domains in $\mathbb{R}^3$ and derives scale-invariant $H^2 \times H^1$ estimates on
Euclidean balls $B(0, R)$ of arbitrary radius $R > 0$.

## Main declarations

* `TauCeti.PDE.exists_global_stokes_h2_of_hasCkHolderBoundary`: global real Stokes $H^2 \times H^1$
  regularity on every bounded open $C^{3,0}$ domain $D \subset \mathbb{R}^3$.
* `TauCeti.PDE.exists_scale_invariant_stokes_h2_ball`: scale-invariant $H^2 \times H^1$ regularity
  on $B(0, R)$ for all $R > 0$ with universal constant independent of $R$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private lemma lp_coeFn_sum_fin3 {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    (u : Fin 3 → Lp E 2 μ) :
    ((∑ i : Fin 3, u i : Lp E 2 μ) : Euclid3 → E) =ᵐ[μ]
      fun x ↦ ∑ i : Fin 3, (u i : Euclid3 → E) x := by
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (u 0 + u 1) (u 2), Lp.coeFn_add (u 0) (u 1)] with x h1 h2
  rw [Fin.sum_univ_three, h1, Pi.add_apply, h2, Pi.add_apply]

/-! ## Section 1: Global Real Stokes `H² × H¹` on Bounded `C^{3,0}` Domains -/

section GlobalRealStokes

private lemma lp_norm_le_sum_of_cover {ι : Type*} [Fintype ι] {D : Opens Euclid3}
    {V : ι → Opens Euclid3} (hcov : D ≤ ⨆ i, V i)
    {F : Type*} [NormedAddCommGroup F]
    (g : Lp F 2 (volume.restrict (D : Set Euclid3)))
    (gV : ∀ i, Lp F 2 (volume.restrict (V i : Set Euclid3)))
    (hgV : ∀ i, (gV i : Euclid3 → F) =ᵐ[volume.restrict (V i : Set Euclid3)] (g : Euclid3 → F)) :
    ‖g‖ ≤ ∑ i : ι, ‖gV i‖ := by
  have hsub : (D : Set Euclid3) ⊆ ⋃ i : ι, (V i : Set Euclid3) := by
    intro x hx
    simpa [Opens.mem_iSup] using hcov hx
  obtain ⟨G, hG, hGn⟩ := Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion hsub gV hgV
  have hEq : g = G := Lp.ext hG.symm
  rwa [hEq]

private lemma w1p_norm_le_value_add_gradient {D : Opens Euclid3} (u : W1p volume D 2) :
    ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hsq, add_sq]
  nlinarith [norm_nonneg (W1p.value u), norm_nonneg (W1p.gradient u)]

private lemma lp_norm_restrict_le {D₀ D₁ : Opens Euclid3} (h : D₀ ≤ D₁)
    {F : Type*} [NormedAddCommGroup F]
    {g₀ : Lp F 2 (volume.restrict (D₀ : Set Euclid3))}
    {g₁ : Lp F 2 (volume.restrict (D₁ : Set Euclid3))}
    (hge : (g₀ : Euclid3 → F) =ᵐ[volume.restrict (D₀ : Set Euclid3)] (g₁ : Euclid3 → F)) :
    ‖g₀‖ ≤ ‖g₁‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hge]
  exact ENNReal.toReal_mono (Lp.memLp g₁).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))

private lemma restrict_wkp2_ball {D B B₀ : Opens Euclid3}
    (hBB₀ : B ≤ B₀) (hB₀D : B₀ ≤ D) (hBD : B ≤ D)
    (uj : W1p volume D 2) (W₀ : Wkp volume B₀ 2 2)
    (hW₀_lo : Wkp.lowerOrder 1 W₀ = W1p.restrictL hB₀D uj) :
    Wkp.lowerOrder 1 (Wkp.restrictL hBB₀ 2 W₀) = W1p.restrictL hBD uj ∧
      ‖Wkp.iteratedGradient 1 (Wkp.restrictL hBB₀ 2 W₀)‖ ≤ ‖Wkp.iteratedGradient 1 W₀‖ := by
  refine ⟨?_, lp_norm_restrict_le hBB₀ (Wkp.iteratedGradient_restrictL_ae hBB₀ 1 W₀)⟩
  apply W1p.ext_value; apply Lp.ext
  have h1 : W1p.value (Wkp.lowerOrder 1 (Wkp.restrictL hBB₀ 2 W₀)) =
      Wkp.value 2 (Wkp.restrictL hBB₀ 2 W₀) := by
    rw [← Wkp.firstOrder_one, Wkp.value_firstOrder]
  rw [h1]
  have h2 : Wkp.value 2 W₀ = W1p.value (W1p.restrictL hB₀D uj) := by
    rw [← Wkp.value_firstOrder, Wkp.firstOrder_one, hW₀_lo]
  have hrest := Wkp.value_restrictL_ae hBB₀ 2 W₀
  rw [h2] at hrest
  exact EventuallyEq.trans hrest (EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset hBB₀ (W1p.value_restrictL_ae hB₀D uj))
    (W1p.value_restrictL_ae hBD uj).symm)

private lemma restrict_pressure_ball {D B B₀ : Opens Euclid3}
    (hBB₀ : B ≤ B₀) (hB₀D : B₀ ≤ D) (hBD : B ≤ D)
    (p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (P₀ : W1p volume B₀ 2)
    (hP₀_val : W1p.value P₀ = Wkp.restrictL hB₀D 0 p) :
    W1p.value (W1p.restrictL hBB₀ P₀) = Wkp.restrictL hBD 0 p ∧
      ‖W1p.gradient (W1p.restrictL hBB₀ P₀)‖ ≤ ‖W1p.gradient P₀‖ := by
  refine ⟨?_, lp_norm_restrict_le hBB₀ (W1p.gradient_restrictL_ae hBB₀ P₀)⟩
  apply Lp.ext
  have h1 := W1p.value_restrictL_ae hBB₀ P₀
  rw [hP₀_val] at h1
  let p0 : Wkp volume D 2 0 := p
  have h2 := Wkp.value_restrictL_ae hB₀D 0 p0
  rw [Wkp.value_zero, Wkp.value_zero] at h2
  have h3 := Wkp.value_restrictL_ae hBD 0 p0
  rw [Wkp.value_zero, Wkp.value_zero] at h3
  exact EventuallyEq.trans h1
    (EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hBB₀ h2) h3.symm)

private lemma exists_local_stokes_ball_at {D : Opens Euclid3} {r₀ M : ℝ}
    (hD : HasCkHolderBoundary 3 0 r₀ M (D : Set Euclid3))
    {x : Euclid3} (hx : x ∈ closure (D : Set Euclid3)) :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      let B : Opens Euclid3 := ⟨(D : Set Euclid3) ∩ ball x r, D.isOpen.inter isOpen_ball⟩
      let hBD : B ≤ D := Set.inter_subset_left
      ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
        {h : W1p volume D 2} {u : Fin 3 → W1p volume D 2}
        {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))},
        IsWeakStokesOn D f (W1p.value h) u p →
        (∀ j : Fin 3, u j ∈ w1p0Submodule volume D 2) →
        (∀ j : Fin 3, ∃ W : Wkp volume B 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL hBD (u j) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
        (∃ P : W1p volume B 2,
          W1p.value P = Wkp.restrictL hBD 0 p ∧
          ‖W1p.gradient P‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  by_cases hxD : x ∈ (D : Set Euclid3)
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp D.isOpen x hxD
    have hr : 0 < ε / 2 := half_pos hε
    have h2r : ball x (2 * (ε / 2)) ⊆ (D : Set Euclid3) := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
    have h1r : ball x (ε / 2) ⊆ (D : Set Euclid3) :=
      (ball_subset_ball (by linarith)).trans h2r
    obtain ⟨C, hC, hint⟩ := exists_interior_stokes_h2_ball x hr
    refine ⟨ε / 2, C, hr, hC, ?_⟩
    intro B hBD f h u p hs _
    let B₀ : Opens Euclid3 := ⟨ball x (ε / 2), isOpen_ball⟩
    have hBB₀ : B ≤ B₀ := Set.inter_subset_right
    have hB₀D : B₀ ≤ D := h1r
    obtain ⟨hW, hP⟩ := hint h2r hs
    refine ⟨fun j ↦ ?_, ?_⟩
    · obtain ⟨W₀, hW₀_lo, hW₀_n⟩ := hW j
      obtain ⟨hlo, hle⟩ := restrict_wkp2_ball hBB₀ hB₀D hBD (u j) W₀ hW₀_lo
      exact ⟨Wkp.restrictL hBB₀ 2 W₀, hlo, hle.trans hW₀_n⟩
    · obtain ⟨P₀, hP₀_val, hP₀_n⟩ := hP
      obtain ⟨hval, hle⟩ := restrict_pressure_ball hBB₀ hB₀D hBD p P₀ hP₀_val
      exact ⟨W1p.restrictL hBB₀ P₀, hval, hle.trans hP₀_n⟩
  · have hxfr : x ∈ frontier (D : Set Euclid3) := ⟨hx, by rwa [D.isOpen.interior_eq]⟩
    have hprops := hasCkHolderBoundary_iff.1 hD
    have hr₀ : 0 < r₀ := hprops.2.2.2.2.1
    have hM : 0 < M := hprops.2.2.2.2.2.1
    have hbd := exists_boundary_stokes_h2_ball hD hxfr
    dsimp only at hbd
    obtain ⟨C, hC, hbdry⟩ := hbd
    refine ⟨r₀ / (4 * (M + 1)), C, by positivity, hC, fun hs hu0 ↦ hbdry hs hu0⟩

/-- **Global Real Stokes $H^2 \times H^1$ Regularity on Bounded $C^{3,0}$ Domains**:
every weak Stokes solution $(u, p)$ on a bounded open $C^{3,0}$ domain $D \subset \mathbb{R}^3$
with $u_j \in W^{1,2}_0(D)$ belongs to $H^2(D)^3 \times H^1(D)$ with global quantitative estimate
independent of $\|p\|_{L^2(D)}$. -/
theorem exists_global_stokes_h2_of_hasCkHolderBoundary {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) {r₀ M : ℝ}
    (hD : HasCkHolderBoundary 3 0 r₀ M (D : Set Euclid3)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
        {h : W1p volume D 2} {u : Fin 3 → W1p volume D 2}
        {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))},
        IsWeakStokesOn D f (W1p.value h) u p →
        (∀ j : Fin 3, u j ∈ w1p0Submodule volume D 2) →
        (∀ j : Fin 3, ∃ W : Wkp volume D 2 2,
          Wkp.lowerOrder 1 W = u j ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤
            C * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + ‖W1p.value h‖ +
              ∑ l : Fin 3, ‖W1p.gradient (u l)‖)) ∧
        (∃ P : W1p volume D 2,
          W1p.value P = p ∧
          ‖W1p.gradient P‖ ≤
            C * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + ‖W1p.value h‖ +
              ∑ l : Fin 3, ‖W1p.gradient (u l)‖)) := by
  obtain ⟨R_D, hR_D_sub⟩ := hD_bdd.subset_ball (0 : Euclid3)
  let R₀ : ℝ := max R_D 1
  have hD_ball : (D : Set Euclid3) ⊆ ball (0 : Euclid3) R₀ :=
    hR_D_sub.trans (ball_subset_ball (le_max_left _ _))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hloc : ∀ x : closure (D : Set Euclid3),
      ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
        let B : Opens Euclid3 := ⟨(D : Set Euclid3) ∩ ball x.1 r, D.isOpen.inter isOpen_ball⟩
        let hBD : B ≤ D := Set.inter_subset_left
        ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
          {h : W1p volume D 2} {u : Fin 3 → W1p volume D 2}
          {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))},
          IsWeakStokesOn D f (W1p.value h) u p →
          (∀ j : Fin 3, u j ∈ w1p0Submodule volume D 2) →
          (∀ j : Fin 3, ∃ W : Wkp volume B 2 2,
            Wkp.lowerOrder 1 W = W1p.restrictL hBD (u j) ∧
            ‖Wkp.iteratedGradient 1 W‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
          (∃ P : W1p volume B 2,
            W1p.value P = Wkp.restrictL hBD 0 p ∧
            ‖W1p.gradient P‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) :=
    fun x ↦ exists_local_stokes_ball_at hD x.2
  choose rad C_loc hrad_pos hC_loc_pos hball_est using hloc
  have hcov_cl : closure (D : Set Euclid3) ⊆ ⋃ x : closure (D : Set Euclid3), ball x.1 (rad x) :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
  obtain ⟨s, hs_cov⟩ := hD_bdd.isCompact_closure.elim_finite_subcover
    (fun x : closure (D : Set Euclid3) ↦ ball x.1 (rad x)) (fun _ ↦ isOpen_ball) hcov_cl
  let V : s → Opens Euclid3 := fun i ↦
    ⟨(D : Set Euclid3) ∩ ball i.1.1 (rad i.1), D.isOpen.inter isOpen_ball⟩
  have hV_le : ∀ i : s, V i ≤ D := fun _ ↦ Set.inter_subset_left
  have hV_cov : D ≤ ⨆ i : s, V i := by
    intro y hy
    obtain ⟨x, hx_mem, hy_ball⟩ := mem_iUnion₂.mp (hs_cov (subset_closure hy))
    exact Opens.mem_iSup.mpr ⟨⟨x, hx_mem⟩, hy, hy_ball⟩
  let C_sum : ℝ := ∑ i : s, C_loc i.1
  have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun i _ ↦ (hC_loc_pos i.1).le
  let C_glob : ℝ := (C_sum + 1) * (2 * R₀ + 1)
  have hC_glob_pos : 0 < C_glob := by positivity
  refine ⟨C_glob, hC_glob_pos, fun {f h u p} hs hu0 ↦ ?_⟩
  have hE_le : ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖ ≤
      (2 * R₀ + 1) * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + ‖W1p.value h‖ +
        ∑ l : Fin 3, ‖W1p.gradient (u l)‖) := by
    have hh_le := w1p_norm_le_value_add_gradient h
    have hu_le : ∀ l : Fin 3, ‖u l‖ ≤ (2 * R₀ + 1) * ‖W1p.gradient (u l)‖ := fun l ↦ by
      have hp := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hD_ball (hu0 l)
      linarith [w1p_norm_le_value_add_gradient (u l)]
    have hu_sum : ∑ l : Fin 3, ‖u l‖ ≤ (2 * R₀ + 1) * ∑ l : Fin 3, ‖W1p.gradient (u l)‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ hu_le l
    have hf_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2R : 1 ≤ 2 * R₀ + 1 := by linarith
    nlinarith [norm_nonneg (W1p.gradient h), norm_nonneg (W1p.value h)]
  have hE_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖ := by
    have hf_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hu_nn : 0 ≤ ∑ l : Fin 3, ‖u l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [norm_nonneg h]
  have hstep : ∀ i : s,
      (∀ j : Fin 3, ∃ W : Wkp volume (V i) 2 2,
        Wkp.lowerOrder 1 W = W1p.restrictL (hV_le i) (u j) ∧
        ‖Wkp.iteratedGradient 1 W‖ ≤ C_loc i.1 * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
      (∃ P : W1p volume (V i) 2,
        W1p.value P = Wkp.restrictL (hV_le i) 0 p ∧
        ‖W1p.gradient P‖ ≤ C_loc i.1 * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) :=
    fun i ↦ hball_est i.1 hs hu0
  refine ⟨fun j ↦ ?_, ?_⟩
  · choose W_i hW_i_lo hW_i_n using fun i : s ↦ (hstep i).1 j
    have hW_val : ∀ i : s, Wkp.value 2 (W_i i) =ᵐ[volume.restrict (V i : Set Euclid3)]
        W1p.value (u j) := fun i ↦ by
      have h1 : Wkp.value 2 (W_i i) = W1p.value (W1p.restrictL (hV_le i) (u j)) := by
        rw [← Wkp.value_firstOrder, Wkp.firstOrder_one, hW_i_lo i]
      rw [h1]
      exact W1p.value_restrictL_ae (hV_le i) (u j)
    obtain ⟨W, hW_val_ae, hW_rest, _⟩ := Wkp.exists_glue hV_le hV_cov 2 W_i hW_val
    have hW_lo : Wkp.lowerOrder 1 W = u j := by
      apply W1p.ext_value
      apply Lp.ext
      have h1 : W1p.value (Wkp.lowerOrder 1 W) = Wkp.value 2 W := by
        rw [← Wkp.firstOrder_one, Wkp.value_firstOrder]
      rw [h1]; exact hW_val_ae
    refine ⟨W, hW_lo, ?_⟩
    have hgrad_ae : ∀ i : s,
        (Wkp.iteratedGradient 1 (W_i i) : Euclid3 → _) =ᵐ[volume.restrict (V i : Set Euclid3)]
          (Wkp.iteratedGradient 1 W : Euclid3 → _) := fun i ↦ by
      rw [← hW_rest i]; exact Wkp.iteratedGradient_restrictL_ae (hV_le i) 1 W
    have h1 : ‖Wkp.iteratedGradient 1 W‖ ≤
        C_sum * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
      calc ‖Wkp.iteratedGradient 1 W‖
          ≤ ∑ i : s, ‖Wkp.iteratedGradient 1 (W_i i)‖ :=
            lp_norm_le_sum_of_cover hV_cov _ _ hgrad_ae
        _ ≤ ∑ i : s, C_loc i.1 * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) :=
            Finset.sum_le_sum fun i _ ↦ hW_i_n i
        _ = C_sum * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
            rw [← Finset.sum_mul]
    calc ‖Wkp.iteratedGradient 1 W‖
        ≤ (C_sum + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by nlinarith
      _ ≤ C_glob * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + ‖W1p.value h‖ +
            ∑ l : Fin 3, ‖W1p.gradient (u l)‖) := by
          dsimp only [C_glob]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hE_le (by linarith)
  · choose P_i hP_i_val hP_i_n using fun i : s ↦ (hstep i).2
    have hP_val : ∀ i : s, Wkp.value 1 (P_i i : Wkp volume (V i) 2 1)
        =ᵐ[volume.restrict (V i : Set Euclid3)] (p : Euclid3 → ℝ) := fun i ↦ by
      have hvo : Wkp.value 1 (P_i i : Wkp volume (V i) 2 1) = W1p.value (P_i i) :=
        Wkp.value_one (P_i i)
      rw [hvo, hP_i_val i]
      let p0 : Wkp volume D 2 0 := p
      have h1 := Wkp.value_restrictL_ae (hV_le i) 0 p0
      rwa [Wkp.value_zero, Wkp.value_zero] at h1
    obtain ⟨P, hP_val_ae, hP_rest, _⟩ := Wkp.exists_glue hV_le hV_cov 1
      (fun i ↦ (P_i i : Wkp volume (V i) 2 1)) hP_val
    have hP_eq : W1p.value P = p := by
      apply Lp.ext
      rw [← Wkp.value_one P]
      exact hP_val_ae
    refine ⟨P, hP_eq, ?_⟩
    have hgrad_ae : ∀ i : s,
        (W1p.gradient (P_i i) : Euclid3 → Euclid3) =ᵐ[volume.restrict (V i : Set Euclid3)]
          (W1p.gradient P : Euclid3 → Euclid3) := fun i ↦ by
      rw [← hP_rest i]
      simpa only [Wkp.iteratedGradient_zero] using Wkp.iteratedGradient_restrictL_ae (hV_le i) 0 P
    have h1 : ‖W1p.gradient P‖ ≤
        C_sum * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
      calc ‖W1p.gradient P‖
          ≤ ∑ i : s, ‖W1p.gradient (P_i i)‖ :=
            lp_norm_le_sum_of_cover hV_cov _ _ hgrad_ae
        _ ≤ ∑ i : s, C_loc i.1 * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) :=
            Finset.sum_le_sum fun i _ ↦ hP_i_n i
        _ = C_sum * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
            rw [← Finset.sum_mul]
    calc ‖W1p.gradient P‖
        ≤ (C_sum + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by nlinarith
      _ ≤ C_glob * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + ‖W1p.value h‖ +
            ∑ l : Fin 3, ‖W1p.gradient (u l)‖) := by
          dsimp only [C_glob]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hE_le (by linarith)

end GlobalRealStokes

/-! ## Section 2: Scale-Invariant Ball Stokes `H² × H¹` on `ball 0 R` -/

section ScaleInvariantBallStokes

private def dilationCLE {R : ℝ} (hR : 0 < R) : Euclid3 ≃L[ℝ] Euclid3 :=
  (LinearEquiv.smulOfNeZero ℝ Euclid3 R hR.ne').toContinuousLinearEquiv

private lemma dilationCLE_apply {R : ℝ} (hR : 0 < R) (x : Euclid3) :
    dilationCLE hR x = R • x := rfl

private lemma dilationCLE_symm_apply {R : ℝ} (hR : 0 < R) (x : Euclid3) :
    (dilationCLE hR).symm x = R⁻¹ • x := rfl

private lemma dilationCLE_adjoint {R : ℝ} (hR : 0 < R) :
    ((dilationCLE hR : Euclid3 →L[ℝ] Euclid3)).adjoint =
      (dilationCLE hR : Euclid3 →L[ℝ] Euclid3) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, dilationCLE_apply, inner_smul_left, inner_smul_right,
    conj_trivial]

private lemma dilationCLE_symm_adjoint {R : ℝ} (hR : 0 < R) :
    (((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3)).adjoint =
      ((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, dilationCLE_symm_apply, inner_smul_left,
    inner_smul_right, conj_trivial]

private lemma dilationCLE_det {R : ℝ} (hR : 0 < R) :
    LinearMap.det ((dilationCLE hR : Euclid3 →L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3) = R ^ 3 := by
  have hlin : ((dilationCLE hR : Euclid3 →L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3) =
      R • LinearMap.id := by ext x; simp [dilationCLE_apply]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private lemma dilationCLE_toLinearMap_det {R : ℝ} (hR : 0 < R) :
    LinearMap.det ((dilationCLE hR : Euclid3 ≃L[ℝ] Euclid3).toLinearEquiv : Euclid3 →ₗ[ℝ] Euclid3) =
      R ^ 3 := dilationCLE_det hR

private lemma dilationCLE_preimage_ball {R : ℝ} (hR : 0 < R) :
    (ball (0 : Euclid3) 1) = (dilationCLE hR) ⁻¹' (ball (0 : Euclid3) R) := by
  ext y
  simp only [mem_preimage, mem_ball_zero_iff, dilationCLE_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma dilationCLE_symm_preimage_ball {R : ℝ} (hR : 0 < R) :
    (ball (0 : Euclid3) R) = (dilationCLE hR).symm ⁻¹' (ball (0 : Euclid3) 1) := by
  ext x
  simp only [mem_preimage, mem_ball_zero_iff, dilationCLE_symm_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  rw [inv_mul_lt_iff₀ hR, mul_one]

private lemma dilationCLE_norm_le {R : ℝ} (hR : 0 < R) :
    ‖(dilationCLE hR : Euclid3 →L[ℝ] Euclid3)‖ ≤ R :=
  ContinuousLinearMap.opNorm_le_bound _ hR.le fun x ↦ by
    simp only [ContinuousLinearEquiv.coe_coe, dilationCLE_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, le_refl]

private lemma dilationCLE_symm_norm_le {R : ℝ} (hR : 0 < R) :
    ‖((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3)‖ ≤ R⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hR).le fun x ↦ by
    simp only [ContinuousLinearEquiv.coe_coe, dilationCLE_symm_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), le_refl]

private lemma dilationCLE_symm_det {R : ℝ} (hR : 0 < R) :
    LinearMap.det (((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3) =
      (R ^ 3)⁻¹ := by
  have hlin : (((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3) =
      R⁻¹ • LinearMap.id := by ext x; simp [dilationCLE_symm_apply]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, inv_pow]

private lemma dilationCLE_symm_toLinearMap_det {R : ℝ} (hR : 0 < R) :
    LinearMap.det (((dilationCLE hR).symm : Euclid3 ≃L[ℝ] Euclid3).toLinearEquiv :
      Euclid3 →ₗ[ℝ] Euclid3) = (R ^ 3)⁻¹ := dilationCLE_symm_det hR

private lemma norm_comp_dilationCLE {F : Type*} [NormedAddCommGroup F]
    {R : ℝ} (hR : 0 < R)
    (g : Lp F 2 (volume.restrict (ball (0 : Euclid3) R)))
    (g₁ : Lp F 2 (volume.restrict (ball (0 : Euclid3) 1)))
    (hge : (g₁ : Euclid3 → F) =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ (g : Euclid3 → F) (dilationCLE hR y)) :
    ‖g₁‖ = ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖g‖ := by
  have hpre := dilationCLE_preimage_ball hR
  have hdet := dilationCLE_toLinearMap_det hR
  have h1 := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage volume (g : Euclid3 → F)
    (dilationCLE hR) 2 (s := ball (0 : Euclid3) R)
  rw [← hpre, hdet, abs_of_pos (inv_pos.mpr (pow_pos hR 3))] at h1
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hge]
  change (eLpNorm ((g : Euclid3 → F) ∘ dilationCLE hR) 2 _).toReal = _
  rw [h1, ENNReal.toReal_mul, show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hR 3)),
    ENNReal.toReal_ofReal (by positivity), Real.inv_rpow (pow_pos hR 3).le]

private lemma norm_comp_dilationCLE_symm {F : Type*} [NormedAddCommGroup F]
    {R : ℝ} (hR : 0 < R)
    (g₁ : Lp F 2 (volume.restrict (ball (0 : Euclid3) 1)))
    (g : Lp F 2 (volume.restrict (ball (0 : Euclid3) R)))
    (hge : (g : Euclid3 → F) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ (g₁ : Euclid3 → F) ((dilationCLE hR).symm x)) :
    ‖g‖ = ((R ^ 3) ^ (1 / 2 : ℝ)) * ‖g₁‖ := by
  have hpre := dilationCLE_symm_preimage_ball hR
  have hdet := dilationCLE_symm_toLinearMap_det hR
  have h1 := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage volume (g₁ : Euclid3 → F)
    (dilationCLE hR).symm 2 (s := ball (0 : Euclid3) 1)
  rw [← hpre, hdet, inv_inv, abs_of_pos (pow_pos hR 3)] at h1
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hge]
  change (eLpNorm ((g₁ : Euclid3 → F) ∘ (dilationCLE hR).symm) 2 _).toReal = _
  rw [h1, ENNReal.toReal_mul, show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_pos (pow_pos hR 3), ENNReal.toReal_ofReal (by positivity)]

private def scaleW1pBall {R : ℝ} (hR : 0 < R) :
    W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2 →L[ℝ]
      W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2 :=
  let e := dilationCLE hR
  W1p.compL (U := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) (V := ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
    (L := R) e ENNReal.ofNat_ne_top e.differentiable.differentiableOn e.injective.injOn
    (fun y hy ↦ by
      have hy' : y ∈ ball (0 : Euclid3) 1 := hy
      change dilationCLE hR y ∈ ball (0 : Euclid3) R
      rwa [dilationCLE_preimage_ball hR] at hy')
    (fun x _ ↦ by rw [e.fderiv]; exact dilationCLE_norm_le hR)
    (pow_pos hR 3)
    (fun x _ ↦ by
      rw [e.fderiv]
      change R ^ 3 ≤ |LinearMap.det ((dilationCLE hR : Euclid3 →L[ℝ] Euclid3) :
        Euclid3 →ₗ[ℝ] Euclid3)|
      rw [dilationCLE_det hR, abs_of_pos (pow_pos hR 3)])

private def unscaleW1pBall {R : ℝ} (hR : 0 < R) :
    W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2 →L[ℝ]
      W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2 :=
  let es := (dilationCLE hR).symm
  W1p.compL (U := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) (V := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩)
    (L := R⁻¹) es ENNReal.ofNat_ne_top es.differentiable.differentiableOn es.injective.injOn
    (fun x hx ↦ by
      have hx' : x ∈ ball (0 : Euclid3) R := hx
      change (dilationCLE hR).symm x ∈ ball (0 : Euclid3) 1
      rwa [dilationCLE_symm_preimage_ball hR] at hx')
    (fun x _ ↦ by rw [es.fderiv]; exact dilationCLE_symm_norm_le hR)
    (inv_pos.mpr (pow_pos hR 3))
    (fun x _ ↦ by
      rw [es.fderiv]
      change (R ^ 3)⁻¹ ≤ |LinearMap.det (((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3) :
        Euclid3 →ₗ[ℝ] Euclid3)|
      rw [dilationCLE_symm_det hR, abs_of_pos (inv_pos.mpr (pow_pos hR 3))])

private lemma value_scaleW1pBall_ae {R : ℝ} (hR : 0 < R)
    (u : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    W1p.value (scaleW1pBall hR u) =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ W1p.value u (dilationCLE hR y) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

private lemma gradient_scaleW1pBall_ae {R : ℝ} (hR : 0 < R)
    (u : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    W1p.gradient (scaleW1pBall hR u) =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ R • W1p.gradient u (dilationCLE hR y) := by
  have h0 : (W1p.gradient (scaleW1pBall hR u) : Euclid3 → Euclid3)
      =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ (fderiv ℝ (dilationCLE hR) y).adjoint (W1p.gradient u (dilationCLE hR y)) :=
    W1p.gradient_compL_ae _ _ _ _ _ _ _ _ u
  filter_upwards [h0] with y hy
  rw [hy, (dilationCLE hR).fderiv, dilationCLE_adjoint hR]
  rfl

private lemma value_unscaleW1pBall_ae {R : ℝ} (hR : 0 < R)
    (u : W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2) :
    W1p.value (unscaleW1pBall hR u) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ W1p.value u ((dilationCLE hR).symm x) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

private lemma gradient_unscaleW1pBall_ae {R : ℝ} (hR : 0 < R)
    (u : W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2) :
    W1p.gradient (unscaleW1pBall hR u) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ R⁻¹ • W1p.gradient u ((dilationCLE hR).symm x) := by
  have h0 : (W1p.gradient (unscaleW1pBall hR u) : Euclid3 → Euclid3)
      =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      fun x ↦ (fderiv ℝ (dilationCLE hR).symm x).adjoint
        (W1p.gradient u ((dilationCLE hR).symm x)) :=
    W1p.gradient_compL_ae _ _ _ _ _ _ _ _ u
  filter_upwards [h0] with x hx
  rw [hx, (dilationCLE hR).symm.fderiv, dilationCLE_symm_adjoint hR]; rfl

private lemma scaleW1pBall_mem_w1p0 {R : ℝ} (hR : 0 < R)
    {u : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2}
    (hu : u ∈ w1p0Submodule volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    scaleW1pBall hR u ∈
      w1p0Submodule volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2 :=
  W1p.compL_mem_w1p0Submodule _ _ _ _ _ _ _ _ (dilationCLE hR).toHomeomorph.isProperMap
    (dilationCLE_preimage_ball hR) hu

private lemma unscaleW1pBall_mem_w1p0 {R : ℝ} (hR : 0 < R)
    {u : W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2}
    (hu : u ∈ w1p0Submodule volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2) :
    unscaleW1pBall hR u ∈
      w1p0Submodule volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2 :=
  W1p.compL_mem_w1p0Submodule _ _ _ _ _ _ _ _ (dilationCLE hR).symm.toHomeomorph.isProperMap
    (dilationCLE_symm_preimage_ball hR) hu

private lemma scaleW1pBall_unscaleW1pBall {R : ℝ} (hR : 0 < R)
    (u : W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2) :
    scaleW1pBall hR (unscaleW1pBall hR u) = u :=
  W1p.compL_compL_of_leftInvOn _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun y _ ↦ (dilationCLE hR).symm_apply_apply y) u

private lemma setIntegral_comp_dilationCLE {R : ℝ} (hR : 0 < R) (F : Euclid3 → ℝ) :
    ∫ y in ball (0 : Euclid3) 1, F (dilationCLE hR y) =
      (R ^ 3)⁻¹ * ∫ x in ball (0 : Euclid3) R, F x := by
  have hpre := dilationCLE_preimage_ball hR
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := volume)
    ((ball (0 : Euclid3) R).indicator F) R (hR := hR.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h1
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  convert h1 using 2
  ext y
  change (ball (0 : Euclid3) 1).indicator (fun z ↦ F (dilationCLE hR z)) y =
    (ball (0 : Euclid3) R).indicator F (R • y)
  by_cases hy : y ∈ ball (0 : Euclid3) 1
  · have hy' : R • y ∈ ball (0 : Euclid3) R := by rw [hpre] at hy; exact hy
    rw [indicator_of_mem hy, indicator_of_mem hy', dilationCLE_apply]
  · have hy' : R • y ∉ ball (0 : Euclid3) R := fun hm ↦ hy (hpre.symm ▸ hm)
    rw [indicator_of_notMem hy, indicator_of_notMem hy']

private lemma qmp_dilationCLE_ball {R : ℝ} (hR : 0 < R) :
    QuasiMeasurePreserving (dilationCLE hR)
      (volume.restrict (ball (0 : Euclid3) 1)) (volume.restrict (ball (0 : Euclid3) R)) :=
  (Measure.ContinuousLinearMap.quasiMeasurePreserving volume
    (dilationCLE hR : Euclid3 →L[ℝ] Euclid3)
    (LinearEquiv.isUnit_det' (dilationCLE hR).toLinearEquiv).ne_zero).restrict
    (fun y hy ↦ by rwa [dilationCLE_preimage_ball hR] at hy)

private lemma memLp_comp_dilationCLE {R : ℝ} (hR : 0 < R)
    (g : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))) :
    MemLp (fun y ↦ (g : Euclid3 → ℝ) (dilationCLE hR y)) 2
      (volume.restrict (ball (0 : Euclid3) 1)) := by
  rw [memLp_iff]
  have h1 := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage volume (g : Euclid3 → ℝ)
    (dilationCLE hR) 2 (s := ball (0 : Euclid3) R)
  rw [← dilationCLE_preimage_ball hR] at h1
  change eLpNorm ((g : Euclid3 → ℝ) ∘ dilationCLE hR) 2 _ < ⊤
  rw [h1]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (Lp.memLp g).eLpNorm_lt_top

private def compLpDilation {R : ℝ} (hR : 0 < R)
    (g : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))) :
    Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) 1)) :=
  (memLp_comp_dilationCLE hR g).toLp (fun y ↦ (g : Euclid3 → ℝ) (dilationCLE hR y))

private lemma compLpDilation_ae {R : ℝ} (hR : 0 < R)
    (g : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))) :
    (compLpDilation hR g : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ (g : Euclid3 → ℝ) (dilationCLE hR y) :=
  (memLp_comp_dilationCLE hR g).coeFn_toLp

private lemma norm_compLpDilation {R : ℝ} (hR : 0 < R)
    (g : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))) :
    ‖compLpDilation hR g‖ = ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖g‖ :=
  norm_comp_dilationCLE hR g (compLpDilation hR g) (compLpDilation_ae hR g)

private lemma inner_grad_scaleW1pBall {R : ℝ} (hR : 0 < R)
    (u φ : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    ⟪W1p.gradient (scaleW1pBall hR u), W1p.gradient (scaleW1pBall hR φ)⟫_ℝ =
      R⁻¹ * ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  change ∫ y in ball (0 : Euclid3) 1,
      ⟪W1p.gradient (scaleW1pBall hR u) y, W1p.gradient (scaleW1pBall hR φ) y⟫_ℝ =
    R⁻¹ * ∫ x in ball (0 : Euclid3) R, ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ
  have hInt : ∫ y in ball (0 : Euclid3) 1,
      ⟪W1p.gradient (scaleW1pBall hR u) y, W1p.gradient (scaleW1pBall hR φ) y⟫_ℝ =
      ∫ y in ball (0 : Euclid3) 1,
        R ^ 2 * ⟪W1p.gradient u (dilationCLE hR y), W1p.gradient φ (dilationCLE hR y)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_scaleW1pBall_ae hR u, gradient_scaleW1pBall_ae hR φ] with y h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right]; ring
  have hsc := setIntegral_comp_dilationCLE hR
    (fun x ↦ ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ)
  rw [hInt, integral_const_mul, hsc]
  have hRne : R ≠ 0 := hR.ne'
  field_simp [hRne]

private lemma w1pPartialDerivL_scaleW1pBall_ae {R : ℝ} (hR : 0 < R) (j : Fin 3)
    (φ : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) j
        (scaleW1pBall hR φ) : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ R * (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j φ :
        Euclid3 → ℝ) (dilationCLE hR y) := by
  filter_upwards [w1pPartialDerivL_apply_ae (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩)
      j (scaleW1pBall hR φ),
    gradient_scaleW1pBall_ae hR φ,
    (qmp_dilationCLE_ball hR).ae
      (w1pPartialDerivL_apply_ae (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j φ)]
    with y h1 h2 h3
  rw [h1, h2, real_inner_smul_left, ← h3]

private lemma inner_dilation_scaled_eq {R c d : ℝ} (hR : 0 < R)
    (p : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
    (g1 : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) 1)))
    (gR : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
    (hg : (g1 : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) 1)]
      fun y ↦ d * (gR : Euclid3 → ℝ) (dilationCLE hR y)) :
    ⟪c • compLpDilation hR p, g1⟫_ℝ = (c * d / R ^ 3) * ⟪p, gR⟫_ℝ := by
  rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
  change ∫ y in ball (0 : Euclid3) 1,
      ((c • compLpDilation hR p : Lp ℝ 2 _) : Euclid3 → ℝ) y * (g1 : Euclid3 → ℝ) y =
    (c * d / R ^ 3) * ∫ x in ball (0 : Euclid3) R, (p : Euclid3 → ℝ) x * (gR : Euclid3 → ℝ) x
  have hInt : ∫ y in ball (0 : Euclid3) 1,
      ((c • compLpDilation hR p : Lp ℝ 2 _) : Euclid3 → ℝ) y * (g1 : Euclid3 → ℝ) y =
      ∫ y in ball (0 : Euclid3) 1,
        (c * d) * ((p : Euclid3 → ℝ) (dilationCLE hR y) *
          (gR : Euclid3 → ℝ) (dilationCLE hR y)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (compLpDilation hR p), compLpDilation_ae hR p, hg]
      with y h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
  have hsc := setIntegral_comp_dilationCLE hR
    (fun x ↦ (p : Euclid3 → ℝ) x * (gR : Euclid3 → ℝ) x)
  rw [hInt, integral_const_mul, hsc]
  have hRne : R ≠ 0 := hR.ne'
  field_simp [hRne]

private lemma inner_press_scaleW1pBall {R : ℝ} (hR : 0 < R) (j : Fin 3)
    (p : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
    (φ : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    ⟪R • compLpDilation hR p,
        w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) j (scaleW1pBall hR φ)⟫_ℝ =
      R⁻¹ * ⟪p, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j φ⟫_ℝ := by
  rw [inner_dilation_scaled_eq hR p _ _ (w1pPartialDerivL_scaleW1pBall_ae hR j φ)]
  have hRne : R ≠ 0 := hR.ne'
  congr 1; field_simp [hRne]

private lemma inner_rhs_scaleW1pBall {R : ℝ} (hR : 0 < R)
    (fj : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
    (φ : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    ⟪(R ^ 2) • compLpDilation hR fj, W1p.value (scaleW1pBall hR φ)⟫_ℝ =
      R⁻¹ * ⟪fj, W1p.value φ⟫_ℝ := by
  rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
  change ∫ y in ball (0 : Euclid3) 1,
      (((R ^ 2) • compLpDilation hR fj : Lp ℝ 2 _) : Euclid3 → ℝ) y *
        W1p.value (scaleW1pBall hR φ) y =
    R⁻¹ * ∫ x in ball (0 : Euclid3) R, (fj : Euclid3 → ℝ) x * W1p.value φ x
  have hInt : ∫ y in ball (0 : Euclid3) 1,
      (((R ^ 2) • compLpDilation hR fj : Lp ℝ 2 _) : Euclid3 → ℝ) y *
        W1p.value (scaleW1pBall hR φ) y =
      ∫ y in ball (0 : Euclid3) 1,
        R ^ 2 * ((fj : Euclid3 → ℝ) (dilationCLE hR y) * W1p.value φ (dilationCLE hR y)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (R ^ 2) (compLpDilation hR fj),
      compLpDilation_ae hR fj, value_scaleW1pBall_ae hR φ] with y h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
  have hsc := setIntegral_comp_dilationCLE hR
    (fun x ↦ (fj : Euclid3 → ℝ) x * W1p.value φ x)
  rw [hInt, integral_const_mul, hsc]
  have hRne : R ≠ 0 := hR.ne'
  field_simp [hRne]

private lemma isWeakStokesOn_scale_ball_div {R : ℝ} (hR : 0 < R)
    {h : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2}
    {u : Fin 3 → W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2}
    (hdivR : ∑ j : Fin 3, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j (u j) =
      W1p.value h) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) j
        (scaleW1pBall hR (u j)) =
      W1p.value (R • scaleW1pBall hR h) := by
  have hqmp := qmp_dilationCLE_ball hR
  have hval_smul : W1p.value (R • scaleW1pBall hR h) = R • W1p.value (scaleW1pBall hR h) := by
    simp only [← W1p.valueL_apply, map_smul]
  rw [hval_smul]
  apply Lp.ext
  have hsumR : ∀ᵐ x ∂volume.restrict (ball (0 : Euclid3) R),
      (∑ j : Fin 3, (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
        j (u j) : Euclid3 → ℝ) x) = W1p.value h x := by
    filter_upwards [lp_coeFn_sum_fin3
      (fun j ↦ w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j (u j))] with x hx
    have h3 := congrFun (congrArg (fun z : Lp ℝ 2 _ ↦ (z : Euclid3 → ℝ)) hdivR) x
    rw [← h3, hx]
  filter_upwards
    [lp_coeFn_sum_fin3 (fun j ↦ w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩)
      j (scaleW1pBall hR (u j))),
    ae_all_iff.2 (fun j ↦ w1pPartialDerivL_scaleW1pBall_ae hR j (u j)),
    hqmp.ae hsumR, Lp.coeFn_smul R (W1p.value (scaleW1pBall hR h)),
    value_scaleW1pBall_ae hR h] with y h1 h2 h3 h4 h5
  rw [h1, h4]
  calc ∑ j : Fin 3, (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) j
          (scaleW1pBall hR (u j)) : Euclid3 → ℝ) y
      = ∑ j : Fin 3, R * (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j
          (u j) : Euclid3 → ℝ) (dilationCLE hR y) :=
        Finset.sum_congr rfl fun j _ ↦ h2 j
    _ = R * ∑ j : Fin 3, (w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) R, isOpen_ball⟩) j
          (u j) : Euclid3 → ℝ) (dilationCLE hR y) :=
        (Finset.mul_sum _ _ _).symm
    _ = R * W1p.value h (dilationCLE hR y) := congrArg (R * ·) h3
    _ = R * W1p.value (scaleW1pBall hR h) y := congrArg (R * ·) h5.symm

private lemma isWeakStokesOn_scale_ball {R : ℝ} (hR : 0 < R)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    {h : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2}
    {u : Fin 3 → W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2}
    {p : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    (hs : IsWeakStokesOn (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3)
      f (W1p.value h) u p) :
    IsWeakStokesOn (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3)
      (fun j ↦ (R ^ 2) • compLpDilation hR (f j))
      (W1p.value (R • scaleW1pBall hR h))
      (fun j ↦ scaleW1pBall hR (u j))
      (R • compLpDilation hR p) := by
  rw [isWeakStokesOn_iff]
  refine ⟨isWeakStokesOn_scale_ball_div hR (isWeakStokesOn_iff.1 hs).1, fun j φ ↦ ?_⟩
  let φ₁ : W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2 :=
    W1p.ofTestFunctionₗ volume ⟨ball (0 : Euclid3) 1, isOpen_ball⟩ 2 φ
  have hφ₁_mem : φ₁ ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) 1, isOpen_ball⟩ 2 :=
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  let φR : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2 :=
    unscaleW1pBall hR φ₁
  have hφR_mem : φR ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2 :=
    unscaleW1pBall_mem_w1p0 hR hφ₁_mem
  have hφ_eq : scaleW1pBall hR φR = φ₁ := scaleW1pBall_unscaleW1pBall hR φ₁
  have h1 := inner_grad_scaleW1pBall hR (u j) φR
  have h2 := inner_press_scaleW1pBall hR j p φR
  have h3 := inner_rhs_scaleW1pBall hR (f j) φR
  rw [hφ_eq] at h1 h2 h3
  change ⟪W1p.gradient (scaleW1pBall hR (u j)), W1p.gradient φ₁⟫_ℝ -
      ⟪R • compLpDilation hR p,
        w1pPartialDerivL (Ω := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) j φ₁⟫_ℝ =
    ⟪(R ^ 2) • compLpDilation hR (f j), W1p.value φ₁⟫_ℝ
  rw [h1, h2, h3, ← mul_sub, hs.test_w1p0 j hφR_mem]

private lemma norm_grad_scaleW1pBall {R : ℝ} (hR : 0 < R)
    (v : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    ‖W1p.gradient (scaleW1pBall hR v)‖ =
      R * ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖W1p.gradient v‖ := by
  have h1 := norm_comp_dilationCLE hR (R • W1p.gradient v) (W1p.gradient (scaleW1pBall hR v))
    (by filter_upwards [gradient_scaleW1pBall_ae hR v,
          (qmp_dilationCLE_ball hR).ae (Lp.coeFn_smul R (W1p.gradient v))] with y ha hb
        rw [ha, hb, Pi.smul_apply])
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hR]; ring

private lemma qmp_dilationCLE_symm_ball {R : ℝ} (hR : 0 < R) :
    QuasiMeasurePreserving (dilationCLE hR).symm
      (volume.restrict (ball (0 : Euclid3) R)) (volume.restrict (ball (0 : Euclid3) 1)) :=
  (Measure.ContinuousLinearMap.quasiMeasurePreserving volume
    ((dilationCLE hR).symm : Euclid3 →L[ℝ] Euclid3)
    (LinearEquiv.isUnit_det' (dilationCLE hR).symm.toLinearEquiv).ne_zero).restrict
    (fun x hx ↦ by rwa [dilationCLE_symm_preimage_ball hR] at hx)

private lemma unscale_wkp2_ball {R : ℝ} (hR : 0 < R)
    (uj : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2)
    (W₁ : Wkp volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2 2)
    (hW₁_lo : Wkp.lowerOrder 1 W₁ = scaleW1pBall hR uj) :
    ∃ W : Wkp volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2 2,
      Wkp.lowerOrder 1 W = uj ∧
      ‖Wkp.iteratedGradient 1 W‖ =
        R⁻¹ ^ 2 * (R ^ 3) ^ (1 / 2 : ℝ) * ‖Wkp.iteratedGradient 1 W₁‖ := by
  have hpre : ((⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3) =
      (dilationCLE hR).symm ⁻¹'
        ((⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3) :=
    dilationCLE_symm_preimage_ball hR
  obtain ⟨W, hW_val, hW_hess, _⟩ := Wkp.exists_value_ae_eq_comp_continuousLinearEquiv
    (mu := volume) (U := ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
    (W := ⟨ball (0 : Euclid3) 1, isOpen_ball⟩) (p := 2) ENNReal.ofNat_ne_top
    (dilationCLE hR).symm hpre W₁
  have hqmp_s := qmp_dilationCLE_symm_ball hR
  have hW_lo : Wkp.lowerOrder 1 W = uj := by
    apply W1p.ext_value; apply Lp.ext
    have h1 : W1p.value (Wkp.lowerOrder 1 W) = Wkp.value 2 W := by
      rw [← Wkp.firstOrder_one, Wkp.value_firstOrder]
    rw [h1]
    have hW₁_v : Wkp.value 2 W₁ = W1p.value (scaleW1pBall hR uj) := by
      rw [← Wkp.value_firstOrder, Wkp.firstOrder_one, hW₁_lo]
    filter_upwards [hW_val, hqmp_s.ae (value_scaleW1pBall_ae hR uj)] with x hx1 hx2
    rw [hx1, hW₁_v, hx2, (dilationCLE hR).apply_symm_apply]
  refine ⟨W, hW_lo, ?_⟩
  have hadj := dilationCLE_symm_adjoint hR
  have hhess_smul : (Wkp.iteratedGradient 1 W : Euclid3 → _) =ᵐ[volume.restrict (ball 0 R)]
      fun x ↦ (((R⁻¹ ^ 2) • Wkp.iteratedGradient 1 W₁ : Lp _ 2 _) : Euclid3 → _)
        ((dilationCLE hR).symm x) := by
    filter_upwards [hW_hess, hqmp_s.ae (Lp.coeFn_smul (R⁻¹ ^ 2) (Wkp.iteratedGradient 1 W₁))]
      with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hadj,
      ContinuousLinearEquiv.coe_coe, dilationCLE_symm_apply, map_smul, smul_smul, sq]
  rw [norm_comp_dilationCLE_symm hR _ _ hhess_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos (inv_pos.mpr hR))]
  ring

private lemma unscale_pressure_ball {R : ℝ} (hR : 0 < R)
    (p : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
    (P₁ : W1p volume (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3) 2)
    (hP₁_val : W1p.value P₁ = R • compLpDilation hR p) :
    ∃ P : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2,
      W1p.value P = p ∧
      ‖W1p.gradient P‖ = R⁻¹ ^ 2 * (R ^ 3) ^ (1 / 2 : ℝ) * ‖W1p.gradient P₁‖ := by
  let P : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2 :=
    R⁻¹ • unscaleW1pBall hR P₁
  have hqmp_s := qmp_dilationCLE_symm_ball hR
  have hP_val : W1p.value P = p := by
    apply Lp.ext
    have hsm : W1p.value P = R⁻¹ • W1p.value (unscaleW1pBall hR P₁) := by
      simp only [P, ← W1p.valueL_apply, map_smul]
    rw [hsm]
    filter_upwards [Lp.coeFn_smul R⁻¹ (W1p.value (unscaleW1pBall hR P₁)),
      value_unscaleW1pBall_ae hR P₁,
      hqmp_s.ae (Lp.coeFn_smul R (compLpDilation hR p)),
      hqmp_s.ae (compLpDilation_ae hR p)] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, hP₁_val, h3, Pi.smul_apply, smul_eq_mul, h4,
      (dilationCLE hR).apply_symm_apply, inv_mul_cancel_left₀ hR.ne']
  refine ⟨P, hP_val, ?_⟩
  have hsm : W1p.gradient P = R⁻¹ • W1p.gradient (unscaleW1pBall hR P₁) := by
    simp only [P, ← W1p.gradientL_apply, map_smul]
  have h1 : (W1p.gradient (unscaleW1pBall hR P₁) : Euclid3 → Euclid3)
      =ᵐ[volume.restrict (ball 0 R)]
      fun x ↦ ((R⁻¹ • W1p.gradient P₁ : Lp _ 2 _) : Euclid3 → Euclid3)
        ((dilationCLE hR).symm x) := by
    filter_upwards [gradient_unscaleW1pBall_ae hR P₁,
      hqmp_s.ae (Lp.coeFn_smul R⁻¹ (W1p.gradient P₁))] with x ha hb
    rw [ha, hb, Pi.smul_apply]
  rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    norm_comp_dilationCLE_symm hR _ _ h1, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  ring

private lemma scaled_rhs_ball_eq {R : ℝ} (hR : 0 < R)
    (f : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
    (h : W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2)
    (u : Fin 3 → W1p volume (⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) 2) :
    R⁻¹ ^ 2 * (R ^ 3) ^ (1 / 2 : ℝ) *
        (∑ l : Fin 3, ‖(R ^ 2) • compLpDilation hR (f l)‖ +
          ‖W1p.gradient (R • scaleW1pBall hR h)‖ + ‖W1p.value (R • scaleW1pBall hR h)‖ +
          ∑ l : Fin 3, ‖W1p.gradient (scaleW1pBall hR (u l))‖) =
      ∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + R⁻¹ * ‖W1p.value h‖ +
        R⁻¹ * ∑ l : Fin 3, ‖W1p.gradient (u l)‖ := by
  have hsR_pos : 0 < (R ^ 3) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (pow_pos hR 3) _
  have hf_n : ∀ l : Fin 3, ‖(R ^ 2) • compLpDilation hR (f l)‖ =
      R ^ 2 * ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖f l‖ := fun l ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hR),
      norm_compLpDilation hR, mul_assoc]
  have hh_val : ‖W1p.value (R • scaleW1pBall hR h)‖ =
      R * ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖W1p.value h‖ := by
    have hsm : W1p.value (R • scaleW1pBall hR h) = R • W1p.value (scaleW1pBall hR h) := by
      simp only [← W1p.valueL_apply, map_smul]
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      norm_comp_dilationCLE hR (W1p.value h) (W1p.value (scaleW1pBall hR h))
        (value_scaleW1pBall_ae hR h), mul_assoc]
  have hh_grad : ‖W1p.gradient (R • scaleW1pBall hR h)‖ =
      R ^ 2 * ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖W1p.gradient h‖ := by
    have hsm : W1p.gradient (R • scaleW1pBall hR h) = R • W1p.gradient (scaleW1pBall hR h) := by
      simp only [← W1p.gradientL_apply, map_smul]
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_grad_scaleW1pBall hR h]; ring
  have hu_grad : ∀ l : Fin 3, ‖W1p.gradient (scaleW1pBall hR (u l))‖ =
      R * ((R ^ 3) ^ (1 / 2 : ℝ))⁻¹ * ‖W1p.gradient (u l)‖ :=
    fun l ↦ norm_grad_scaleW1pBall hR (u l)
  simp_rw [hf_n, hu_grad, hh_grad, hh_val, ← Finset.mul_sum]
  have hRne : R ≠ 0 := hR.ne'
  have hsne : (R ^ 3) ^ (1 / 2 : ℝ) ≠ 0 := hsR_pos.ne'
  field_simp [hRne, hsne]

private lemma mul_le_of_scaled_bound {a b c s e1 e2 : ℝ} (hs : 0 ≤ s)
    (ha : a = s * b) (hb : b ≤ c * e1) (he : s * e1 = e2) : a ≤ c * e2 := by
  calc a = s * b := ha
    _ ≤ s * (c * e1) := mul_le_mul_of_nonneg_left hb hs
    _ = c * (s * e1) := by ring
    _ = c * e2 := by rw [he]

/-- **Scale-Invariant Ball Stokes $H^2 \times H^1$ Regularity**: there exists a universal constant
$C > 0$ such that on every ball $B(0, R)$ ($R > 0$), weak Stokes solutions with homogeneous
Dirichlet boundary condition satisfy the exact scale-invariant second-order bound. -/
theorem exists_scale_invariant_stokes_h2_ball :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 0 < R →
        let B : Opens Euclid3 := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
        ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (B : Set Euclid3))}
          {h : W1p volume B 2} {u : Fin 3 → W1p volume B 2}
          {p : Lp ℝ 2 (volume.restrict (B : Set Euclid3))},
          IsWeakStokesOn B f (W1p.value h) u p →
          (∀ j : Fin 3, u j ∈ w1p0Submodule volume B 2) →
          (∀ j : Fin 3, ∃ W : Wkp volume B 2 2,
            Wkp.lowerOrder 1 W = u j ∧
            ‖Wkp.iteratedGradient 1 W‖ ≤
              C * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + R⁻¹ * ‖W1p.value h‖ +
                R⁻¹ * ∑ l : Fin 3, ‖W1p.gradient (u l)‖)) ∧
          (∃ P : W1p volume B 2,
            W1p.value P = p ∧
            ‖W1p.gradient P‖ ≤
              C * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + R⁻¹ * ‖W1p.value h‖ +
                R⁻¹ * ∑ l : Fin 3, ‖W1p.gradient (u l)‖)) := by
  obtain ⟨r₀, M, hB₁⟩ := exists_hasCkHolderBoundary_ball3 (by omega : 1 ≤ 3) (le_refl (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) (one_pos : (0 : ℝ) < 1) (0 : Euclid3)
  obtain ⟨C₁, hC₁, hglob⟩ := exists_global_stokes_h2_of_hasCkHolderBoundary
    (D := (⟨ball (0 : Euclid3) 1, isOpen_ball⟩ : Opens Euclid3)) isBounded_ball hB₁
  refine ⟨C₁, hC₁, fun {R} hR ↦ ?_⟩
  intro B f h u p hs hu0
  obtain ⟨hW₁, P₁, hP₁_val, hP₁_grad⟩ := hglob (isWeakStokesOn_scale_ball hR hs)
    (fun j ↦ scaleW1pBall_mem_w1p0 hR (hu0 j))
  have hfac_nn : 0 ≤ R⁻¹ ^ 2 * (R ^ 3) ^ (1 / 2 : ℝ) := by positivity
  have hRHS := scaled_rhs_ball_eq hR f h u
  refine ⟨fun j ↦ ?_, ?_⟩
  · obtain ⟨W₁, hW₁_lo, hW₁_n⟩ := hW₁ j
    obtain ⟨W, hW_lo, hW_n⟩ := unscale_wkp2_ball hR (u j) W₁ hW₁_lo
    exact ⟨W, hW_lo, mul_le_of_scaled_bound hfac_nn hW_n hW₁_n hRHS⟩
  · obtain ⟨P, hP_val, hP_grad⟩ := unscale_pressure_ball hR p P₁ hP₁_val
    exact ⟨P, hP_val, mul_le_of_scaled_bound hfac_nn hP_grad hP₁_grad hRHS⟩

end ScaleInvariantBallStokes

end TauCeti.PDE
