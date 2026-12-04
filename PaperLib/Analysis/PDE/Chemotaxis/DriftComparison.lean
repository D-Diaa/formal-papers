/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannComparison
public import PaperLib.Analysis.PDE.Chemotaxis.DomainComponents

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Parabolic Neumann Drift Comparison and Smooth State-Space Clamping

This module establishes two foundational tools for quasilinear parabolic chemotaxis systems under
homogeneous Neumann boundary conditions on smooth bounded Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Active-locus parabolic Neumann maximum and minimum principles with bounded drift**, together
   with the unconditional exponential chemical positivity lower bound `v(x, t) ≥ m₀ exp(-α t)` for
   every classical chemotaxis solution.
2. **Smooth `ContDiffBump` state-space clamps** `(clampU, clampV, clampPhi, clampF, clampG)` that
   agree with `(Φ, f, g)` on `[0, B_u] × [η / 2, B_v]`, map `v` globally into
   `[η / 4, B_v + η / 4]` away from the singularity at `0`, preserve reaction nonnegativity, and
   possess globally bounded derivatives up to order `3` (for `Φ̃`) and order `2` (for `f̃, g̃`).

## Main definitions

* `PaperLib.Analysis.PDE.clampU`, `PaperLib.Analysis.PDE.clampV`: smooth state-space cutoffs on
  `ℝ` keeping `u` compactly supported and `v` strictly positive.
* `PaperLib.Analysis.PDE.clampPhi`, `PaperLib.Analysis.PDE.clampF`,
  `PaperLib.Analysis.PDE.clampG`: smoothly clamped chemotaxis sensitivity and reaction rates.

## Main results

* `PaperLib.Analysis.PDE.parabolic_neumann_drift_max_nonpos`,
  `PaperLib.Analysis.PDE.parabolic_neumann_drift_min_nonneg`: active-locus parabolic Neumann
  maximum and minimum principles with bounded first-order drift.
* `PaperLib.Analysis.PDE.chemotaxis_chemical_lower_bound`: uniform exponential chemical lower bound
  for any `IsChemotaxisClassicalSol`.
* `PaperLib.Analysis.PDE.clampU_zero`, `PaperLib.Analysis.PDE.clampUV_properties`,
  `PaperLib.Analysis.PDE.exists_clamped_chemotaxis_bounds`: global `C³_b` / `C²_b` derivative
  bounds, compact-box agreement, and positivity preservation for `(clampPhi, clampF, clampG)`.

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Universitext, Springer-Verlag, New York, 1993.
* M. E. Taylor, *Partial Differential Equations I. Basic Theory*, 2nd ed., Applied Mathematical
  Sciences 115, Springer, New York, 2011.

## Tags

maximum principle, Neumann boundary condition, chemotaxis, smooth truncation
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal

/-! ### Active-locus parabolic Neumann maximum & minimum principles with bounded drift -/

section DriftMaximumPrinciple

variable {n : ℕ}

private lemma mem_closure_or_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : x ∈ Ω ∨ x ∈ frontier Ω := by
  by_cases hxΩ : x ∈ Ω
  · exact Or.inl hxΩ
  · exact Or.inr ⟨hx, by rwa [hΩ.interior_eq]⟩

private lemma deriv_nonneg_of_Icc_max {g : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hg : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Icc a t, g s ≤ g t) :
    0 ≤ deriv g t := by
  have hloc : IsLocalMaxOn g (Iic t) t :=
    Filter.mem_of_superset (Icc_mem_nhdsLE hat) fun s hs ↦ hmax s hs
  exact hloc.hasDerivWithinAt_Iic_nonneg hg.hasDerivAt.hasDerivWithinAt

private lemma hasDerivAt_ray {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ν : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • ν)) (inner ℝ (gradient f x) ν) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • ν) ν 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
  have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x))
      (x + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf_at.comp_hasDerivAt 0 hline

private lemma inner_gradient_nonpos_of_inward_max {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ν : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hray : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, f (x + s • ν) ≤ f x) :
    inner ℝ (gradient f x) ν ≤ 0 := by
  obtain ⟨δ, hδ, hle⟩ := hray
  have hloc : IsLocalMaxOn (fun s : ℝ ↦ f (x + s • ν)) (Ici 0) 0 := by
    filter_upwards [Icc_mem_nhdsGE (half_pos hδ)] with s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · exact le_rfl
    · have hs_lt : s < δ := lt_of_le_of_lt hs.2 (half_lt_self hδ)
      simpa only [zero_smul, add_zero] using hle s ⟨hs_pos, hs_lt⟩
  exact hloc.hasDerivWithinAt_Ici_nonpos (hasDerivAt_ray hf).hasDerivWithinAt

private lemma laplacian_comb {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (c₁ c₂ c₃ : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y ↦ c₁ * f y + c₂ * g y + c₃) x =
      c₁ * Laplacian.laplacian f x + c₂ * Laplacian.laplacian g x := by
  have hc1 : ContDiffAt ℝ 2 (c₁ • f) x := hf.const_smul c₁
  have hc2 : ContDiffAt ℝ 2 (c₂ • g) x := hg.const_smul c₂
  have hrew : (fun y ↦ c₁ * f y + c₂ * g y + c₃) =
      (fun y ↦ (c₁ • f) y + (c₂ • g) y) + fun _ ↦ c₃ := by
    funext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrew12 : (fun y ↦ (c₁ • f) y + (c₂ • g) y) = (c₁ • f) + (c₂ • g) := rfl
  rw [hrew, (hc1.add hc2).laplacian_add contDiffAt_const, InnerProductSpace.laplacian_const,
    Pi.zero_apply, add_zero, hrew12, hc1.laplacian_add hc2,
    InnerProductSpace.laplacian_smul c₁ hf, InnerProductSpace.laplacian_smul c₂ hg]
  simp only [smul_eq_mul]

/-- **Active-locus parabolic Neumann maximum principle with bounded drift.**
On a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), if `0 ≤ α x t ≤ A`, `‖b x t‖ ≤ B`, and
`∂_t w - α Δw + ⟪b, ∇w⟫ ≤ L w` wherever `w > 0` in `Ω × (t₀, T]`, with `0 ≤ ⟪∇w, ν⟫` wherever
`w > 0` on `frontier Ω × (t₀, T]` and `w(·, t₀) ≤ 0` on `closure Ω`, then `w ≤ 0` on
`closure Ω × [t₀, T]`. -/
theorem parabolic_neumann_drift_max_nonpos (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {t₀ T A B L : ℝ} {α w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hα_nn : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, α x t ≤ A)
    (hb_le : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, ‖b x t‖ ≤ B)
    (hw_cont : ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc t₀ T))
    (hw_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (w x) t)
    (hw_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hw_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 < w x t →
      deriv (w x) t - α x t * Laplacian.laplacian (fun y ↦ w y t) x +
        inner ℝ (b x t) (gradient (fun y ↦ w y t) x) ≤ L * w x t)
    (hw_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T, 0 < w x t →
      ∀ ν : EuclideanSpace ℝ (Fin n), TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
        0 ≤ inner ℝ (gradient (fun y ↦ w y t) x) ν)
    (hw_init : ∀ x ∈ closure Ω, w x t₀ ≤ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, w x t ≤ 0 := by
  obtain ⟨ρ, hρ_cd, -, -, -, hρ_fr⟩ := TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ
  have hρ_c2 : ContDiff ℝ 2 ρ := hρ_cd.of_le (by simp)
  have hgradρ_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hρ_cd.continuous_fderiv (by simp))
  obtain ⟨B_lap0, hB_lap0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hρ_c2.continuous_laplacian.continuousOn
  obtain ⟨G_ρ0, hG_ρ0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hgradρ_cont.continuousOn
  obtain ⟨R₀, hR₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hρ_cd.continuous.continuousOn
  set A' : ℝ := max 0 A
  set B' : ℝ := max 0 B
  set B_lap : ℝ := max 0 B_lap0
  set G_ρ : ℝ := max 0 G_ρ0
  set M : ℝ := A' * B_lap + B' * G_ρ + 1
  set R : ℝ := max 0 R₀
  set lam : ℝ := L + 1
  have hM_pos : 0 < M := by positivity
  have hR_ge : ∀ x ∈ closure Ω, 0 ≤ R - ρ x := fun x hx ↦ by
    have hle : |ρ x| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ x hx
    linarith [(abs_le.mp hle).2, le_max_right 0 R₀]
  have h_eps : ∀ ε : ℝ, 0 < ε → ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T,
      Real.exp (-lam * (t - t₀)) * w x t - ε * (M * (t - t₀) + (R - ρ x)) ≤ 0 := by
    intro ε hε x hx t ht
    let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure Ω ×ˢ Icc t₀ T
    let z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
      Real.exp (-lam * (p.2 - t₀)) * w p.1 p.2 - ε * (M * (p.2 - t₀) + (R - ρ p.1))
    have hz_cont : ContinuousOn z K := by
      have he : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Real.exp (-lam * (p.2 - t₀))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_const))
      have hp : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ε * (M * (p.2 - t₀) + (R - ρ p.1))) :=
        continuous_const.mul ((continuous_const.mul (continuous_snd.sub continuous_const)).add
          (continuous_const.sub (hρ_cd.continuous.comp continuous_fst)))
      exact (he.continuousOn.mul hw_cont).sub hp.continuousOn
    obtain ⟨⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, hmax⟩ :=
      (hΩ.isCompact_closure.prod isCompact_Icc).exists_isMaxOn ⟨(x, t), hx, ht⟩ hz_cont
    suffices hz₁ : z (x₁, t₁) ≤ 0 from (hmax (a := (x, t)) ⟨hx, ht⟩).trans hz₁
    by_contra hz_pos
    push Not at hz_pos
    have hpert_nn : 0 ≤ ε * (M * (t₁ - t₀) + (R - ρ x₁)) := mul_nonneg hε.le
      (add_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr ht₁.1)) (hR_ge x₁ hx₁))
    have hw₁_pos : 0 < w x₁ t₁ := by
      have hmul : 0 < Real.exp (-lam * (t₁ - t₀)) * w x₁ t₁ := by
        dsimp only [z] at hz_pos; linarith
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hmul
    have ht₁_gt : t₀ < t₁ := by
      refine lt_of_le_of_ne ht₁.1 ?_
      rintro rfl
      have h0 : z (x₁, t₀) ≤ 0 := by
        dsimp only [z]
        simp only [sub_self, mul_zero, Real.exp_zero, one_mul, zero_add]
        have h1 := hw_init x₁ hx₁
        have h2 : 0 ≤ ε * (R - ρ x₁) := mul_nonneg hε.le (hR_ge x₁ hx₁)
        linarith
      linarith
    have ht₁_Ioc : t₁ ∈ Ioc t₀ T := ⟨ht₁_gt, ht₁.2⟩
    rcases mem_closure_or_frontier hΩ.isOpen hx₁ with hx₁Ω | hx₁fr
    · let φ_t : ℝ → ℝ := fun s ↦
        Real.exp (-lam * (s - t₀)) * w x₁ s - ε * (M * (s - t₀) + (R - ρ x₁))
      have hφ_deriv : HasDerivAt φ_t
          (Real.exp (-lam * (t₁ - t₀)) * (deriv (w x₁) t₁ - lam * w x₁ t₁) - ε * M) t₁ := by
        have hin : HasDerivAt (fun s : ℝ ↦ -lam * (s - t₀)) (-lam) t₁ := by
          simpa using ((hasDerivAt_id t₁).sub_const t₀).const_mul (-lam)
        have hp : HasDerivAt (fun s : ℝ ↦ ε * (M * (s - t₀) + (R - ρ x₁))) (ε * M) t₁ := by
          have h1 : HasDerivAt (fun s : ℝ ↦ M * (s - t₀)) M t₁ := by
            simpa using ((hasDerivAt_id t₁).sub_const t₀).const_mul M
          simpa using (h1.add_const (R - ρ x₁)).const_mul ε
        exact ((hin.exp.mul (hw_diff_t x₁ hx₁Ω t₁ ht₁_Ioc).hasDerivAt).sub hp).congr_deriv
          (by ring)
      have hdt_nn : 0 ≤ Real.exp (-lam * (t₁ - t₀)) *
          (deriv (w x₁) t₁ - lam * w x₁ t₁) - ε * M := by
        rw [← hφ_deriv.deriv]
        exact deriv_nonneg_of_Icc_max ht₁_gt hφ_deriv.differentiableAt fun s hs ↦
          hmax (a := (x₁, s)) ⟨subset_closure hx₁Ω, hs.1, hs.2.trans ht₁.2⟩
      let gx : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ z (y, t₁)
      have hgx_eq : gx = fun y ↦
          Real.exp (-lam * (t₁ - t₀)) * w y t₁ + ε * ρ y + (-ε * (M * (t₁ - t₀) + R)) := by
        funext y; dsimp only [gx, z]; ring
      have hgx_loc : IsLocalMax gx x₁ := by
        filter_upwards [hΩ.isOpen.mem_nhds hx₁Ω] with y hy
        exact hmax (a := (y, t₁)) ⟨subset_closure hy, ht₁⟩
      have hwc2 := hw_cd_x t₁ ht₁_Ioc x₁ hx₁Ω
      have hgx_cd : ContDiffAt ℝ 2 gx x₁ := by
        rw [hgx_eq]
        exact ((contDiffAt_const.mul hwc2).add (contDiffAt_const.mul hρ_c2.contDiffAt)).add
          contDiffAt_const
      have hfd_gx : HasFDerivAt gx
          (Real.exp (-lam * (t₁ - t₀)) • fderiv ℝ (fun y ↦ w y t₁) x₁ +
            ε • fderiv ℝ ρ x₁) x₁ := by
        have h1 := ((hwc2.differentiableAt (by norm_num)).hasFDerivAt.const_mul
          (Real.exp (-lam * (t₁ - t₀)))).fun_add
            (((hρ_cd.differentiable (by simp) x₁).hasFDerivAt).const_mul ε)
        rw [hgx_eq]
        simpa using h1.add_const (-ε * (M * (t₁ - t₀) + R))
      have hfd_zero : fderiv ℝ gx x₁ = 0 := hgx_loc.fderiv_eq_zero
      have hgrad_rel : Real.exp (-lam * (t₁ - t₀)) • gradient (fun y ↦ w y t₁) x₁ =
          -(ε • gradient ρ x₁) := by
        have hsum_zero : Real.exp (-lam * (t₁ - t₀)) • fderiv ℝ (fun y ↦ w y t₁) x₁ +
            ε • fderiv ℝ ρ x₁ = 0 := hfd_gx.fderiv.symm.trans hfd_zero
        have hmap := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          hsum_zero
        simp only [map_add, map_smul, map_zero] at hmap
        exact eq_neg_of_add_eq_zero_left hmap
      have hdr_eq : Real.exp (-lam * (t₁ - t₀)) *
          inner ℝ (b x₁ t₁) (gradient (fun y ↦ w y t₁) x₁) =
          -ε * inner ℝ (b x₁ t₁) (gradient ρ x₁) := by
        calc Real.exp (-lam * (t₁ - t₀)) * inner ℝ (b x₁ t₁) (gradient (fun y ↦ w y t₁) x₁)
            = inner ℝ (b x₁ t₁) (Real.exp (-lam * (t₁ - t₀)) • gradient (fun y ↦ w y t₁) x₁) := by
                rw [real_inner_smul_right]
          _ = inner ℝ (b x₁ t₁) (-(ε • gradient ρ x₁)) := by rw [hgrad_rel]
          _ = -ε * inner ℝ (b x₁ t₁) (gradient ρ x₁) := by
                rw [inner_neg_right, real_inner_smul_right]; ring
      have hlap_np : Laplacian.laplacian gx x₁ ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax hgx_cd hgx_loc
      rw [hgx_eq, laplacian_comb _ _ _ hwc2 hρ_c2.contDiffAt] at hlap_np
      have hα0 : 0 ≤ α x₁ t₁ := hα_nn x₁ hx₁Ω t₁ ht₁_Ioc
      have hα_lap : α x₁ t₁ * (Real.exp (-lam * (t₁ - t₀)) *
          Laplacian.laplacian (fun y ↦ w y t₁) x₁ + ε * Laplacian.laplacian ρ x₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα0 hlap_np
      have hαA : α x₁ t₁ ≤ A' := (hα_le x₁ hx₁Ω t₁ ht₁_Ioc).trans (le_max_right 0 A)
      have hlap0 : |Laplacian.laplacian ρ x₁| ≤ B_lap0 := by
        simpa [Real.norm_eq_abs] using hB_lap0 x₁ (subset_closure hx₁Ω)
      have hlap_bd : |Laplacian.laplacian ρ x₁| ≤ B_lap :=
        hlap0.trans (le_max_right 0 B_lap0)
      have hα_prod : α x₁ t₁ * |Laplacian.laplacian ρ x₁| ≤ A' * B_lap :=
        mul_le_mul hαA hlap_bd (abs_nonneg _) (le_max_left 0 A)
      have hα_low : -(A' * B_lap) ≤ α x₁ t₁ * Laplacian.laplacian ρ x₁ := by
        nlinarith [neg_abs_le (Laplacian.laplacian ρ x₁)]
      have hbB : ‖b x₁ t₁‖ ≤ B' := (hb_le x₁ hx₁Ω t₁ ht₁_Ioc).trans (le_max_right 0 B)
      have hgG : ‖gradient ρ x₁‖ ≤ G_ρ :=
        (hG_ρ0 x₁ (subset_closure hx₁Ω)).trans (le_max_right 0 G_ρ0)
      have hdr_abs : |inner ℝ (b x₁ t₁) (gradient ρ x₁)| ≤ B' * G_ρ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hbB hgG (norm_nonneg _) (le_max_left 0 B))
      have hdr_low : -(B' * G_ρ) ≤ -inner ℝ (b x₁ t₁) (gradient ρ x₁) := by
        linarith [(abs_le.mp hdr_abs).2]
      have hpde₁ := hw_pde x₁ hx₁Ω t₁ ht₁_Ioc hw₁_pos
      have hexp_pos : 0 < Real.exp (-lam * (t₁ - t₀)) := Real.exp_pos _
      have hpde_exp : Real.exp (-lam * (t₁ - t₀)) *
          (deriv (w x₁) t₁ - α x₁ t₁ * Laplacian.laplacian (fun y ↦ w y t₁) x₁ +
            inner ℝ (b x₁ t₁) (gradient (fun y ↦ w y t₁) x₁) - lam * w x₁ t₁) < 0 := by
        refine mul_neg_of_pos_of_neg hexp_pos ?_
        dsimp only [lam]
        linarith
      dsimp only [M] at hdt_nn
      nlinarith
    · set ν := gradient ρ x₁
      have hν_norm : ‖ν‖ = 1 := (hρ_fr x₁ hx₁fr).1
      have hν_inw : TauCeti.PDE.HasInwardUnitNormalAt Ω ν x₁ :=
        ((hρ_fr x₁ hx₁fr).2 ν).mpr rfl
      obtain ⟨-, -, ⟨δ, hδ, hray⟩, -⟩ := TauCeti.PDE.hasInwardUnitNormalAt_iff.mp hν_inw
      let gy : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        Real.exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (R - ρ y))
      have hρ_diff : DifferentiableAt ℝ ρ x₁ := hρ_cd.differentiable (by simp) x₁
      have hw_bd := hw_diff_bd t₁ ht₁_Ioc x₁ hx₁fr
      have hgy_diff : DifferentiableAt ℝ gy x₁ :=
        (hw_bd.const_mul (Real.exp (-lam * (t₁ - t₀)))).fun_sub
          (((hρ_diff.const_sub R).const_add (M * (t₁ - t₀))).const_mul ε)
      have hdir_np : inner ℝ (gradient gy x₁) ν ≤ 0 :=
        inner_gradient_nonpos_of_inward_max hgy_diff ⟨δ, hδ, fun s hs ↦
          hmax (a := (x₁ + s • ν, t₁)) ⟨subset_closure (hray s hs), ht₁⟩⟩
      have hcomp_gy : HasDerivAt (fun s : ℝ ↦ gy (x₁ + s • ν))
          (Real.exp (-lam * (t₁ - t₀)) * inner ℝ (gradient (fun y ↦ w y t₁) x₁) ν + ε) 0 := by
        have hdw := hasDerivAt_ray (ν := ν) hw_bd
        have hdρ := hasDerivAt_ray (ν := ν) hρ_diff
        have hdρ1 : inner ℝ (gradient ρ x₁) ν = 1 := by
          change inner ℝ ν ν = 1
          rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
        rw [hdρ1] at hdρ
        exact ((hdw.const_mul (Real.exp (-lam * (t₁ - t₀)))).sub
          (((hasDerivAt_const (0 : ℝ) (M * (t₁ - t₀))).add
            ((hasDerivAt_const (0 : ℝ) R).sub hdρ)).const_mul ε)).congr_deriv (by ring)
      have hinner_eq : inner ℝ (gradient gy x₁) ν =
          Real.exp (-lam * (t₁ - t₀)) * inner ℝ (gradient (fun y ↦ w y t₁) x₁) ν + ε :=
        (hasDerivAt_ray (ν := ν) hgy_diff).unique hcomp_gy
      rw [hinner_eq] at hdir_np
      have hbc_nn : 0 ≤ Real.exp (-lam * (t₁ - t₀)) *
          inner ℝ (gradient (fun y ↦ w y t₁) x₁) ν :=
        mul_nonneg (Real.exp_pos _).le (hw_bc x₁ hx₁fr t₁ ht₁_Ioc hw₁_pos ν hν_inw)
      linarith
  intro x hx t ht
  have hew_np : Real.exp (-lam * (t - t₀)) * w x t ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set C : ℝ := M * (t - t₀) + (R - ρ x)
    have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr ht.1)) (hR_ge x hx)
    set ε : ℝ := (Real.exp (-lam * (t - t₀)) * w x t) / (2 * (C + 1))
    have hε : 0 < ε := div_pos hpos (by linarith)
    have hbd := h_eps ε hε x hx t ht
    have hmul : ε * C < Real.exp (-lam * (t - t₀)) * w x t := by
      have h1 : ε * C < ε * (C + 1) := by nlinarith
      have h2 : ε * (C + 1) = (Real.exp (-lam * (t - t₀)) * w x t) / 2 := by
        dsimp only [ε]; field_simp [show C + 1 ≠ 0 by linarith]
      linarith
    dsimp only [C] at hmul
    linarith
  exact nonpos_of_mul_nonpos_right hew_np (Real.exp_pos _)

/-- **Active-locus parabolic Neumann minimum principle with bounded drift.** -/
theorem parabolic_neumann_drift_min_nonneg (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {t₀ T A B L : ℝ} {α v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hα_nn : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, α x t ≤ A)
    (hb_le : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, ‖b x t‖ ≤ B)
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc t₀ T))
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hv_cd_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc t₀ T, ∀ x ∈ frontier Ω,
      DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, v x t < 0 →
      L * v x t ≤ deriv (v x) t - α x t * Laplacian.laplacian (fun y ↦ v y t) x +
        inner ℝ (b x t) (gradient (fun y ↦ v y t) x))
    (hv_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc t₀ T, v x t < 0 →
      ∀ ν : EuclideanSpace ℝ (Fin n), TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ v y t) x) ν ≤ 0)
    (hv_init : ∀ x ∈ closure Ω, 0 ≤ v x t₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc t₀ T, 0 ≤ v x t := by
  intro x hx t ht
  have hneg := parabolic_neumann_drift_max_nonpos hn hΩ hα_nn hα_le hb_le
    (w := fun y s ↦ -v y s)
    hv_cont.neg
    (fun y hy s hs ↦ (hv_diff_t y hy s hs).neg)
    (fun s hs y hy ↦ (hv_cd_x s hs y hy).neg)
    (fun s hs y hy ↦ (hv_diff_bd s hs y hy).neg)
    (fun y hy s hs hpos ↦ by
      have hv_lt : v y s < 0 := by linarith
      have hdt : deriv (fun r ↦ -v y r) s = -deriv (v y) s := deriv.neg
      have hlap : Laplacian.laplacian (fun z ↦ -v z s) y =
          -Laplacian.laplacian (fun z ↦ v z s) y := by
        change Laplacian.laplacian (-(fun z ↦ v z s)) y = _
        exact congrFun (InnerProductSpace.laplacian_neg (f := fun z ↦ v z s)) y
      have hgr : gradient (fun z ↦ -v z s) y = -gradient (fun z ↦ v z s) y := by
        change gradient (-(fun z ↦ v z s)) y = _
        exact TauCeti.gradient_neg
      rw [hdt, hlap, hgr, inner_neg_right]
      linarith [hv_pde y hy s hs hv_lt])
    (fun y hy s hs hpos ν hν ↦ by
      have hv_lt : v y s < 0 := by linarith
      have hgr : gradient (fun z ↦ -v z s) y = -gradient (fun z ↦ v z s) y := by
        change gradient (-(fun z ↦ v z s)) y = _
        exact TauCeti.gradient_neg
      rw [hgr, inner_neg_left]
      linarith [hv_bc y hy s hs hv_lt ν hν])
    (fun y hy ↦ neg_nonpos.mpr (hv_init y hy)) x hx t ht
  linarith

/-- **Unconditional chemical positivity lower bound for classical chemotaxis solutions**: for any
`IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T` on a nonempty smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) with `d₂ > 0`, `g(u, v) ≥ 0` for `u ≥ 0, v > 0`, and `v₀ > 0` on
`closure Ω`, there exists `η > 0` such that `η ≤ v(x, t)` for all `(x, t) ∈ closure Ω × [0, T)`. -/
theorem chemotaxis_chemical_lower_bound (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty) {d₁ d₂ α : ℝ} (hd₂ : 0 < d₂)
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hsol : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T) :
    ∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v x t := by
  rcases hsol with
    ⟨-, -, hv0, hunn, hvpos, -, hvc, hc2, -, -, -, -, -, hdv, hbc⟩
  obtain ⟨x_min, hx_min, hmin⟩ :=
    hΩ.isCompact_closure.exists_isMinOn hΩ_ne.closure hv₀_cont
  set m₀ : ℝ := v₀ x_min
  have hm₀_pos : 0 < m₀ := hv₀_pos x_min hx_min
  have hpointwise : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, m₀ * Real.exp (-α * t) ≤ v x t := by
    intro t ht x hx
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa [hv0 x hx] using (hmin hx : m₀ ≤ v₀ x)
    · let bar : ℝ → ℝ := fun s ↦ m₀ * Real.exp (-α * s)
      have hbar_deriv : ∀ s : ℝ, HasDerivAt bar (-α * bar s) s := fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) s := by
          simpa using (hasDerivAt_id s).const_mul (-α)
        exact (h1.exp.const_mul m₀).congr_deriv (by dsimp [bar]; ring)
      have hsub_Icc : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hsub_Ioc : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hge := parabolic_neumann_drift_min_nonneg hn hΩ
        (t₀ := 0) (T := t) (A := d₂) (B := 0) (L := -α)
        (α := fun _ _ ↦ d₂) (b := fun _ _ ↦ 0)
        (v := fun y s ↦ v y s - bar s)
        (fun _ _ _ _ ↦ hd₂.le) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp)
        ((hvc.mono (prod_mono Subset.rfl hsub_Icc)).sub
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_snd))).continuousOn))
        (fun y hy s hs ↦
          ((hdv y hy s (hsub_Ioc hs)).differentiableAt).sub (hbar_deriv s).differentiableAt)
        (fun s hs y hy ↦ (hc2 s (hsub_Ioc hs) y (subset_closure hy)).2.sub contDiffAt_const)
        (fun s hs y hy ↦
          (((hc2 s (hsub_Ioc hs) y (frontier_subset_closure hy)).2.differentiableAt
            (by norm_num)).sub (differentiableAt_const _)))
        (fun y hy s hs _ ↦ by
          have hs_oo := hsub_Ioc hs
          have hdt_eq : deriv (fun r ↦ v y r - bar r) s =
              (d₂ * Laplacian.laplacian (fun z ↦ v z s) y - α * v y s + g (u y s) (v y s)) -
                (-α * bar s) :=
            ((hdv y hy s hs_oo).sub (hbar_deriv s)).deriv
          have hvc2 := (hc2 s hs_oo y (subset_closure hy)).2
          have hlap_eq : Laplacian.laplacian (fun z ↦ v z s - bar s) y =
              Laplacian.laplacian (fun z ↦ v z s) y := by
            change Laplacian.laplacian
              ((fun z : EuclideanSpace ℝ (Fin n) ↦ v z s) -
                (fun _ : EuclideanSpace ℝ (Fin n) ↦ bar s)) y = _
            rw [hvc2.laplacian_sub contDiffAt_const]
            simp [InnerProductSpace.laplacian_const]
          have hg_nonneg : 0 ≤ g (u y s) (v y s) :=
            hg_nn (u y s) (hunn y (subset_closure hy) s (Ioo_subset_Ico_self hs_oo))
              (v y s) (hvpos y (subset_closure hy) s (Ioo_subset_Ico_self hs_oo))
          rw [hdt_eq, hlap_eq, inner_zero_left, add_zero]
          linarith)
        (fun y hy s hs _ ν hν ↦ by
          have hs_oo := hsub_Ioc hs
          have hvd : DifferentiableAt ℝ (fun z ↦ v z s) y :=
            (hc2 s hs_oo y (frontier_subset_closure hy)).2.differentiableAt (by norm_num)
          have hgr_eq : gradient (fun z ↦ v z s - bar s) y = gradient (fun z ↦ v z s) y := by
            change gradient ((fun z ↦ v z s) - fun _ ↦ bar s) y = _
            rw [TauCeti.gradient_sub hvd (differentiableAt_const _)]
            simp [gradient]
          rw [hgr_eq, (hbc y hy s hs_oo ν hν).2])
        (fun y hy ↦ by
          dsimp [bar]
          simp only [mul_zero, Real.exp_zero, mul_one, hv0 y hy]
          exact sub_nonneg.mpr (hmin hy))
        x hx t (right_mem_Icc.mpr ht_pos.le)
      linarith
  let η : ℝ := m₀ * min 1 (Real.exp (-α * T))
  have hη_pos : 0 < η := mul_pos hm₀_pos (lt_min zero_lt_one (Real.exp_pos _))
  refine ⟨η, hη_pos, fun t ht x hx ↦ ?_⟩
  have hexp_ge : min 1 (Real.exp (-α * T)) ≤ Real.exp (-α * t) := by
    rcases le_or_gt 0 α with hα | hα
    · exact (min_le_right 1 _).trans (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
    · exact (min_le_left 1 _).trans (Real.one_le_exp (by nlinarith [ht.1]))
  exact (mul_le_mul_of_nonneg_left hexp_ge hm₀_pos.le).trans (hpointwise t ht x hx)

end DriftMaximumPrinciple

/-! ### Smooth `ContDiffBump` state-space clamps and globally bounded `C³` / `C²` reactions -/

section SmoothClamps

/-- Smooth compactly supported clamp for `u`, equal to `s` on `[0, B_u]` when `0 < B_u` and
preserving `clampU B_u 0 = 0` and `clampU B_u s ≥ 0` for `s ≥ 0`. -/
def clampU (B_u s : ℝ) : ℝ :=
  if h : 0 < B_u then
    let b : ContDiffBump (B_u / 2) := ⟨B_u / 2 + 1, B_u / 2 + 2, by positivity, by linarith⟩
    b s * s
  else 0

/-- At the origin `s = 0`, `clampU B_u 0 = 0` for every threshold `B_u`. -/
@[simp]
theorem clampU_zero (B_u : ℝ) : clampU B_u 0 = 0 := by
  simp [clampU]

/-- Smooth strictly positive clamp for `v`, equal to `s` on `[η / 2, B_v]` when `0 < η < B_v`,
mapping all of `ℝ` into `[η / 4, B_v + η / 4]` and constant (`= η / 2`) outside a compact set. -/
def clampV (η B_v s : ℝ) : ℝ :=
  if h : 0 < η ∧ η < B_v then
    let b : ContDiffBump ((η / 2 + B_v) / 2) :=
      ⟨(B_v - η / 2) / 2, (B_v - η / 2) / 2 + η / 4,
        by linarith [h.1, h.2], by linarith [h.1]⟩
    η / 2 + b s * (s - η / 2)
  else 1

/-- Smoothly clamped chemotaxis sensitivity `s ↦ Φ (clampV η B_v s)`. -/
def clampPhi (Φ : ℝ → ℝ) (η B_v s : ℝ) : ℝ :=
  Φ (clampV η B_v s)

/-- Smoothly clamped cell kinetics `(u, v) ↦ f (clampU B_u u) (clampV η B_v v)`. -/
def clampF (f : ℝ → ℝ → ℝ) (B_u η B_v u v : ℝ) : ℝ :=
  f (clampU B_u u) (clampV η B_v v)

/-- Smoothly clamped chemical kinetics `(u, v) ↦ g (clampU B_u u) (clampV η B_v v)`. -/
def clampG (g : ℝ → ℝ → ℝ) (B_u η B_v u v : ℝ) : ℝ :=
  g (clampU B_u u) (clampV η B_v v)

/-- Basic smoothness, support, range, and agreement properties of `clampU` and `clampV`. -/
theorem clampUV_properties {B_u η B_v : ℝ} (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v) :
    ContDiff ℝ ∞ (clampU B_u) ∧
    HasCompactSupport (clampU B_u) ∧
    clampU B_u 0 = 0 ∧
    (∀ s ≥ 0, 0 ≤ clampU B_u s) ∧
    (∀ s ∈ Icc 0 B_u, clampU B_u s = s) ∧
    ContDiff ℝ ∞ (clampV η B_v) ∧
    HasCompactSupport (fun s ↦ clampV η B_v s - η / 2) ∧
    (∀ s : ℝ, clampV η B_v s ∈ Icc (η / 4) (B_v + η / 4)) ∧
    (∀ s ∈ Icc (η / 2) B_v, clampV η B_v s = s) := by
  let bu : ContDiffBump (B_u / 2) := ⟨B_u / 2 + 1, B_u / 2 + 2, by positivity, by linarith⟩
  have hcu_eq : clampU B_u = fun s ↦ bu s * s := by
    ext s; simp [clampU, hBu, bu]
  let bv : ContDiffBump ((η / 2 + B_v) / 2) :=
    ⟨(B_v - η / 2) / 2, (B_v - η / 2) / 2 + η / 4, by linarith, by linarith⟩
  have hcv_eq : clampV η B_v = fun s ↦ η / 2 + bv s * (s - η / 2) := by
    ext s; simp [clampV, hη, hBv, bv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcu_eq]; exact bu.contDiff.mul contDiff_id
  · rw [hcu_eq]; exact bu.hasCompactSupport.mul_right
  · rw [hcu_eq]; simp
  · intro s hs; rw [hcu_eq]; exact mul_nonneg bu.nonneg hs
  · intro s hs
    rw [hcu_eq]; dsimp only
    have hb1 : bu s = 1 := bu.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [bu]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hb1, one_mul]
  · rw [hcv_eq]; exact contDiff_const.add (bv.contDiff.mul (contDiff_id.sub contDiff_const))
  · have hsub : (fun s ↦ clampV η B_v s - η / 2) = fun s ↦ bv s * (s - η / 2) := by
      ext s; rw [hcv_eq]; ring
    rw [hsub]; exact bv.hasCompactSupport.mul_right
  · intro s
    rw [hcv_eq]; dsimp only
    by_cases hdist : |(s - (η / 2 + B_v) / 2)| < (B_v - η / 2) / 2 + η / 4
    · have hs_low : η / 4 < s := by linarith [(abs_lt.mp hdist).1]
      have hs_high : s < B_v + η / 4 := by linarith [(abs_lt.mp hdist).2]
      have hb0 : 0 ≤ bv s := bv.nonneg
      have hb1 : bv s ≤ 1 := bv.le_one
      exact ⟨by nlinarith, by nlinarith⟩
    · push Not at hdist
      have hb0 : bv s = 0 := bv.zero_of_le_dist (by simpa [Real.dist_eq] using hdist)
      rw [hb0, zero_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
  · intro s hs
    rw [hcv_eq]; dsimp only
    have hb1 : bv s = 1 := bv.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [bv]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hb1, one_mul]; ring

/-- **Global regularity, derivative bounds, agreement, and positivity preservation for the
clamped chemotaxis coefficients `(clampPhi, clampF, clampG)`.** -/
theorem exists_clamped_chemotaxis_bounds {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v)
    (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {B_u η B_v : ℝ} (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v) :
    ∃ K : ℝ, 0 < K ∧
      ContDiff ℝ 3 (clampPhi Φ η B_v) ∧
      ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)) ∧
      ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)) ∧
      (∀ s ∈ Icc (η / 2) B_v, clampPhi Φ η B_v s = Φ s) ∧
      (∀ u ∈ Icc 0 B_u, ∀ v ∈ Icc (η / 2) B_v,
        clampF f B_u η B_v u v = f u v ∧ clampG g B_u η B_v u v = g u v) ∧
      (∀ v : ℝ, 0 ≤ clampF f B_u η B_v 0 v) ∧
      (∀ u ≥ 0, ∀ v : ℝ, 0 ≤ clampG g B_u η B_v u v) ∧
      (∀ k ≤ 3, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K) ∧
      (∀ k ≤ 2, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K ∧
        ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K) := by
  obtain ⟨hcu_cd, hcu_cs, hcu_0, hcu_nn, hcu_id, hcv_cd, hcv_cs, hcv_rng, hcv_id⟩ :=
    clampUV_properties hBu hη hBv
  have hcv_pos : ∀ s : ℝ, clampV η B_v s ∈ Ioi (0 : ℝ) := fun s ↦ by
    have h := (hcv_rng s).1
    change 0 < clampV η B_v s
    linarith
  have hPhi_cd : ContDiff ℝ 3 (clampPhi Φ η B_v) :=
    hΦ.comp_contDiff (hcv_cd.of_le (by simp)) hcv_pos
  let mapUV : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampU B_u p.1, clampV η B_v p.2)
  have hmapUV_cd : ContDiff ℝ 2 mapUV :=
    ((hcu_cd.of_le (by simp)).comp contDiff_fst).prodMk
      ((hcv_cd.of_le (by simp)).comp contDiff_snd)
  have hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)) := hf.comp hmapUV_cd
  have hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)) := hg.comp hmapUV_cd
  obtain ⟨R_v, hRv⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hcv_cs.isBounded
  obtain ⟨R_u, hRu⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hcu_cs.isBounded
  let Rv' : ℝ := max R_v 0 + 1
  let Ru' : ℝ := max R_u 0 + 1
  let R_big : ℝ := Ru' + Rv' + 2
  let v_far : ℝ := Rv' + 1
  have hv_far_abs : Rv' < |v_far| := by
    rw [abs_of_pos (by dsimp [v_far, Rv']; positivity)]
    dsimp [v_far]; linarith
  let u_far : ℝ := Ru' + 1
  have hu_far_abs : Ru' < |u_far| := by
    rw [abs_of_pos (by dsimp [u_far, Ru']; positivity)]
    dsimp [u_far]; linarith
  have hPhi_const_out : ∀ s : ℝ, Rv' < |s| →
      clampPhi Φ η B_v =ᶠ[𝓝 s] fun _ ↦ Φ (η / 2) := by
    intro s hs
    have hopen : IsOpen {y : ℝ | max R_v 0 < |y|} := isOpen_lt continuous_const continuous_abs
    have hs_mem : s ∈ {y : ℝ | max R_v 0 < |y|} := by
      change max R_v 0 < |s|; dsimp only [Rv'] at hs; linarith
    filter_upwards [hopen.mem_nhds hs_mem] with y hy
    have hnot : y ∉ tsupport (fun r ↦ clampV η B_v r - η / 2) := fun hmem ↦ by
      have hb := hRv hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      have : max R_v 0 < |y| := hy
      linarith [le_max_left R_v 0]
    have hzero : (fun r ↦ clampV η B_v r - η / 2) y = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun r ↦ clampV η B_v r - η / 2) hnot
    have heq : clampV η B_v y = η / 2 := by dsimp only at hzero; linarith
    simp [clampPhi, heq]
  have hcu_far : clampU B_u =ᶠ[𝓝 u_far] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {y : ℝ | max R_u 0 < |y|} := isOpen_lt continuous_const continuous_abs
    have hu_mem : u_far ∈ {y : ℝ | max R_u 0 < |y|} := by
      change max R_u 0 < |u_far|; dsimp only [Ru'] at hu_far_abs; linarith
    filter_upwards [hopen.mem_nhds hu_mem] with y hy
    have hnot : y ∉ tsupport (clampU B_u) := fun hmem ↦ by
      have hb := hRu hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      have : max R_u 0 < |y| := hy
      linarith [le_max_left R_u 0]
    exact image_eq_zero_of_notMem_tsupport hnot
  have hcv_far : clampV η B_v =ᶠ[𝓝 v_far] fun _ ↦ η / 2 := by
    have hopen : IsOpen {y : ℝ | max R_v 0 < |y|} := isOpen_lt continuous_const continuous_abs
    have hv_mem : v_far ∈ {y : ℝ | max R_v 0 < |y|} := by
      change max R_v 0 < |v_far|; dsimp only [Rv'] at hv_far_abs; linarith
    filter_upwards [hopen.mem_nhds hv_mem] with y hy
    have hnot : y ∉ tsupport (fun r ↦ clampV η B_v r - η / 2) := fun hmem ↦ by
      have hb := hRv hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      have : max R_v 0 < |y| := hy
      linarith [le_max_left R_v 0]
    have hzero : (fun r ↦ clampV η B_v r - η / 2) y = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun r ↦ clampV η B_v r - η / 2) hnot
    dsimp only at hzero; linarith
  have hPhi_k_bdd : ∀ k ≤ 3, ∃ M_k ≥ 0, ∀ s : ℝ,
      ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ M_k := by
    intro k hk
    have hcont : Continuous (fun s ↦ ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖) :=
      (hPhi_cd.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) R_big).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 0 M₀, le_max_left 0 M₀, fun s ↦ ?_⟩
    by_cases hs : |s| ≤ Rv'
    · have hmem : s ∈ closedBall (0 : ℝ) R_big := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        dsimp [R_big, Ru']; linarith [le_max_right R_u 0]
      exact (by simpa using hM₀ s hmem : ‖iteratedFDeriv ℝ k _ s‖ ≤ M₀).trans
        (le_max_right 0 M₀)
    · push Not at hs
      have hev1 := hPhi_const_out s hs
      rw [(hev1.iteratedFDeriv ℝ k).eq_of_nhds]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [norm_iteratedFDeriv_zero]
        have hev2 := hPhi_const_out v_far hv_far_abs
        have hfar_eq : clampPhi Φ η B_v v_far = Φ (η / 2) := hev2.eq_of_nhds
        have hmem : v_far ∈ closedBall (0 : ℝ) R_big := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
            abs_of_pos (by dsimp [v_far, Rv']; positivity)]
          dsimp [v_far, R_big, Ru']; linarith [le_max_right R_u 0]
        have hb := hM₀ v_far hmem
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_iteratedFDeriv_zero, hfar_eq] at hb
        exact hb.trans (le_max_right 0 M₀)
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
        exact le_max_left 0 M₀
  have h2D_k_bdd : ∀ (H : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry H) →
      (∀ u₁ u₂ v, clampU B_u u₁ = clampU B_u u₂ → H u₁ v = H u₂ v) →
      (∀ u v₁ v₂, clampV η B_v v₁ = clampV η B_v v₂ → H u v₁ = H u v₂) →
      ∀ k ≤ 2, ∃ M_k ≥ 0, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (Function.uncurry H) p‖ ≤ M_k := by
    intro H hH_cd hH_u hH_v k hk
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ k (Function.uncurry H) p‖) :=
      (hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm
    let K_box : Set (ℝ × ℝ) := closedBall (0 : ℝ) R_big ×ˢ closedBall (0 : ℝ) R_big
    have hK_cpt : IsCompact K_box :=
      (isCompact_closedBall (0 : ℝ) R_big).prod (isCompact_closedBall (0 : ℝ) R_big)
    obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max 0 M₀, le_max_left 0 M₀, fun p ↦ ?_⟩
    let useU : Bool := decide (|p.1| ≤ Ru')
    let useV : Bool := decide (|p.2| ≤ Rv')
    let L₁ : ℝ × ℝ →L[ℝ] ℝ := if useU then ContinuousLinearMap.fst ℝ ℝ ℝ else 0
    let L₂ : ℝ × ℝ →L[ℝ] ℝ := if useV then ContinuousLinearMap.snd ℝ ℝ ℝ else 0
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := L₁.prod L₂
    let c : ℝ × ℝ := (if useU then 0 else u_far, if useV then 0 else v_far)
    have hL_norm : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
      rw [one_mul, Prod.norm_def]
      refine max_le ?_ ?_
      · dsimp [L, L₁]
        split_ifs
        · exact le_max_left ‖q.1‖ ‖q.2‖
        · simp [Prod.norm_def]
      · dsimp [L, L₂]
        split_ifs
        · exact le_max_right ‖q.1‖ ‖q.2‖
        · simp [Prod.norm_def]
    have hLp_in : L p + c ∈ K_box := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        simp only [Prod.fst_add, L, ContinuousLinearMap.prod_apply, L₁, c, useU]
        split_ifs with hu
        · simp only [ContinuousLinearMap.coe_fst', add_zero]
          have hu' : |p.1| ≤ Ru' := of_decide_eq_true hu
          dsimp [R_big, Rv']; linarith [le_max_right R_v 0]
        · simp only [zero_apply, zero_add]
          rw [abs_of_pos (by dsimp [u_far, Ru']; positivity)]
          dsimp [u_far, R_big, Rv']; linarith [le_max_right R_v 0]
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        simp only [Prod.snd_add, L, ContinuousLinearMap.prod_apply, L₂, c, useV]
        split_ifs with hv
        · simp only [ContinuousLinearMap.coe_snd', add_zero]
          have hv' : |p.2| ≤ Rv' := of_decide_eq_true hv
          dsimp [R_big, Ru']; linarith [le_max_right R_u 0]
        · simp only [zero_apply, zero_add]
          rw [abs_of_pos (by dsimp [v_far, Rv']; positivity)]
          dsimp [v_far, R_big, Ru']; linarith [le_max_right R_u 0]
    have hev_p : Function.uncurry H =ᶠ[𝓝 p] fun q ↦ Function.uncurry H (L q + c) := by
      have hu_ev : ∀ᶠ x in 𝓝 p.1,
          clampU B_u x = clampU B_u ((if useU then x else 0) + if useU then 0 else u_far) := by
        dsimp [useU]
        split_ifs with hu
        · exact Eventually.of_forall fun x ↦ by simp
        · simp only [decide_eq_true_eq] at hu
          have hu' : Ru' < |p.1| := not_le.mp hu
          have hopen : IsOpen {y : ℝ | max R_u 0 < |y|} := isOpen_lt continuous_const continuous_abs
          have hfar0 : clampU B_u u_far = 0 := hcu_far.eq_of_nhds
          have hp_mem : p.1 ∈ {y : ℝ | max R_u 0 < |y|} := by
            change max R_u 0 < |p.1|; dsimp only [Ru'] at hu'; linarith
          filter_upwards [hopen.mem_nhds hp_mem] with x hx
          have hnot : x ∉ tsupport (clampU B_u) := fun hmem ↦ by
            have hb := hRu hmem
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
            have : max R_u 0 < |x| := hx
            linarith [le_max_left R_u 0]
          simp [image_eq_zero_of_notMem_tsupport hnot, hfar0]
      have hv_ev : ∀ᶠ y in 𝓝 p.2,
          clampV η B_v y = clampV η B_v ((if useV then y else 0) + if useV then 0 else v_far) := by
        dsimp [useV]
        split_ifs with hv
        · exact Eventually.of_forall fun y ↦ by simp
        · simp only [decide_eq_true_eq] at hv
          have hv' : Rv' < |p.2| := not_le.mp hv
          have hopen : IsOpen {y : ℝ | max R_v 0 < |y|} := isOpen_lt continuous_const continuous_abs
          have hfar0 : clampV η B_v v_far = η / 2 := hcv_far.eq_of_nhds
          have hp_mem : p.2 ∈ {y : ℝ | max R_v 0 < |y|} := by
            change max R_v 0 < |p.2|; dsimp only [Rv'] at hv'; linarith
          filter_upwards [hopen.mem_nhds hp_mem] with y hy
          have hnot : y ∉ tsupport (fun r ↦ clampV η B_v r - η / 2) := fun hmem ↦ by
            have hb := hRv hmem
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
            have : max R_v 0 < |y| := hy
            linarith [le_max_left R_v 0]
          have hz0 : (fun r ↦ clampV η B_v r - η / 2) y = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun r ↦ clampV η B_v r - η / 2) hnot
          have hy0 : clampV η B_v y = η / 2 := by dsimp only at hz0; linarith
          simp [hy0, hfar0]
      filter_upwards [prod_mem_nhds hu_ev hv_ev] with q hq
      have h1_eq : (L q + c).1 = (if useU then q.1 else 0) + if useU then 0 else u_far := by
        dsimp [L, L₁, c]; split_ifs <;> simp
      have h2_eq : (L q + c).2 = (if useV then q.2 else 0) + if useV then 0 else v_far := by
        dsimp [L, L₂, c]; split_ifs <;> simp
      dsimp only [Function.uncurry]
      rw [h1_eq, h2_eq]
      exact (hH_u _ _ _ hq.1).trans (hH_v _ _ _ hq.2)
    let g_sh : ℝ × ℝ → ℝ := fun z ↦ Function.uncurry H (z + c)
    have hg_sh_cd : ContDiff ℝ 2 g_sh := hH_cd.comp (contDiff_id.add contDiff_const)
    have haff : (fun q : ℝ × ℝ ↦ Function.uncurry H (L q + c)) = g_sh ∘ L := rfl
    have hcomp_it : iteratedFDeriv ℝ k (fun q : ℝ × ℝ ↦ Function.uncurry H (L q + c)) p =
        (iteratedFDeriv ℝ k (Function.uncurry H) (L p + c)).compContinuousLinearMap
          (fun _ ↦ L) := by
      rw [haff, L.iteratedFDeriv_comp_right hg_sh_cd p (by exact_mod_cast hk)]
      dsimp only [g_sh]
      rw [iteratedFDeriv_comp_add_right]
    rw [(hev_p.iteratedFDeriv ℝ k).eq_of_nhds, hcomp_it]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k (Function.uncurry H) (L p + c)) (fun _ : Fin k ↦ L)
    have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg L) hL_norm
    have h2 := h1.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
    have h3 : ‖iteratedFDeriv ℝ k (Function.uncurry H) (L p + c)‖ ≤ M₀ := by
      simpa using hM₀ (L p + c) hLp_in
    exact h2.trans (h3.trans (le_max_right 0 M₀))
  choose M_phi hM_phi_nn hM_phi using fun k : Fin 4 ↦ hPhi_k_bdd k.1 (Nat.lt_succ_iff.mp k.2)
  choose M_F hM_F_nn hM_F using fun k : Fin 3 ↦
    h2D_k_bdd (clampF f B_u η B_v) hF_cd
      (fun _ _ _ h ↦ by simp [clampF, h])
      (fun _ _ _ h ↦ by simp [clampF, h]) k.1 (Nat.lt_succ_iff.mp k.2)
  choose M_G hM_G_nn hM_G using fun k : Fin 3 ↦
    h2D_k_bdd (clampG g B_u η B_v) hG_cd
      (fun _ _ _ h ↦ by simp [clampG, h])
      (fun _ _ _ h ↦ by simp [clampG, h]) k.1 (Nat.lt_succ_iff.mp k.2)
  let K : ℝ := 1 + (∑ k : Fin 4, M_phi k) + (∑ k : Fin 3, M_F k) + (∑ k : Fin 3, M_G k)
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ ∑ k : Fin 4, M_phi k := Finset.sum_nonneg fun k _ ↦ hM_phi_nn k
    have h2 : 0 ≤ ∑ k : Fin 3, M_F k := Finset.sum_nonneg fun k _ ↦ hM_F_nn k
    have h3 : 0 ≤ ∑ k : Fin 3, M_G k := Finset.sum_nonneg fun k _ ↦ hM_G_nn k
    dsimp [K]; positivity
  refine ⟨K, hK_pos, hPhi_cd, hF_cd, hG_cd,
    fun s hs ↦ by simp [clampPhi, hcv_id s hs],
    fun u hu v hv ↦ ⟨by simp [clampF, hcu_id u hu, hcv_id v hv],
      by simp [clampG, hcu_id u hu, hcv_id v hv]⟩,
    fun v ↦ by
      simp only [clampF, hcu_0]
      exact hf_nn _ (hcv_pos v),
    fun u hu v ↦ hg_nn _ (hcu_nn u hu) _ (hcv_pos v),
    fun k hk s ↦ ?_, fun k hk p ↦ ⟨?_, ?_⟩⟩
  · let kf : Fin 4 := ⟨k, Nat.lt_succ_of_le hk⟩
    have hle1 : M_phi kf ≤ ∑ j : Fin 4, M_phi j :=
      Finset.single_le_sum (fun j _ ↦ hM_phi_nn j) (Finset.mem_univ kf)
    have h2 : 0 ≤ ∑ j : Fin 3, M_F j := Finset.sum_nonneg fun j _ ↦ hM_F_nn j
    have h3 : 0 ≤ ∑ j : Fin 3, M_G j := Finset.sum_nonneg fun j _ ↦ hM_G_nn j
    dsimp [K]
    linarith [hM_phi kf s]
  · let kf : Fin 3 := ⟨k, Nat.lt_succ_of_le hk⟩
    have hle1 : M_F kf ≤ ∑ j : Fin 3, M_F j :=
      Finset.single_le_sum (fun j _ ↦ hM_F_nn j) (Finset.mem_univ kf)
    have h1 : 0 ≤ ∑ j : Fin 4, M_phi j := Finset.sum_nonneg fun j _ ↦ hM_phi_nn j
    have h3 : 0 ≤ ∑ j : Fin 3, M_G j := Finset.sum_nonneg fun j _ ↦ hM_G_nn j
    dsimp [K]
    linarith [hM_F kf p]
  · let kf : Fin 3 := ⟨k, Nat.lt_succ_of_le hk⟩
    have hle1 : M_G kf ≤ ∑ j : Fin 3, M_G j :=
      Finset.single_le_sum (fun j _ ↦ hM_G_nn j) (Finset.mem_univ kf)
    have h1 : 0 ≤ ∑ j : Fin 4, M_phi j := Finset.sum_nonneg fun j _ ↦ hM_phi_nn j
    have h2 : 0 ≤ ∑ j : Fin 3, M_F j := Finset.sum_nonneg fun j _ ↦ hM_F_nn j
    dsimp [K]
    linarith [hM_G kf p]

end SmoothClamps

end PaperLib.Analysis.PDE

end
