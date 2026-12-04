/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.HelmholtzHalfSpace

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quadratic Boundary Partition and Single-Chart Stokes Pressure Commutator Bounds

This internal helper module provides the quadratic smooth partition of unity subordinate to
normal-aligned small-slope $C^k$ ($k \ge 2$) charts, weighted half-space orthogonal decompositions,
and single-chart pressure commutator bounds used in
`PaperLib.Analysis.EllipticBoundarySystems.StokesPressureCommutator`:

1. **Quadratic boundary partition of unity**:
   - `SmallSlopeChartPatch`, `QuadraticBoundaryPartition`, `exists_quadratic_boundary_partition`:
     covers `closure Ω` by an interior cutoff `θ₀` and finitely many normal-aligned small-slope
     boundary charts with `θ₀² + ∑_m θ_m² = 1`.
2. **Weighted half-space projection and single-chart pressure commutator estimate**:
   - `exists_weighted_orthogonal_decomp_halfSpace`: `R`-weighted orthogonal decomposition
     `W^{1,2}(H) = W^{1,2}_0(H) ⊕ W^{1,2}_0(H)^⊥_R` preserving the half-space Rellich
     equipartition inequality.
   - `chart_pressure_gradient_L2_bound`: localized `L²` gradient and weighted-projection bounds.
   - `exists_patch_u_fl_and_firstOrder_bounds`: second-order chart lift and `W^{1,2}(H)` bounds
     preserving zero Dirichlet trace on a small-slope boundary patch.

## Main declarations

* `TauCeti.PDE.SmallSlopeChartPatch`
* `TauCeti.PDE.QuadraticBoundaryPartition`
* `TauCeti.PDE.exists_quadratic_boundary_partition`
* `TauCeti.PDE.exists_weighted_orthogonal_decomp_halfSpace`
* `TauCeti.PDE.chart_pressure_gradient_L2_bound`
* `TauCeti.PDE.exists_patch_u_fl_and_firstOrder_bounds`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

/-! ### Section 1: Quadratic Smooth Partition of Unity Subordinate to Small-Slope Charts -/

section QuadraticPartition

/-- A single normal-aligned small-slope $C^k$ boundary chart equipped with nested inner and outer
smooth cutoffs `θ` and `η₂` (`η₂ = 1` on `W₁ ⊇ tsupport θ`). -/
structure SmallSlopeChartPatch (d k : ℕ) (η_s : ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Affine isometry aligning the chart axis with the inward normal direction. -/
  e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  /-- Local $C^k$ boundary graph function in tangential coordinates. -/
  psiLoc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ
  /-- Normal half-height of the chart cylinder. -/
  hc : ℝ
  /-- Tangential radius of the chart cylinder. -/
  rc : ℝ
  /-- Uniform $C^k$ derivative bound on `psiLoc`. -/
  lFl : ℝ
  /-- Lipschitz constant for `psiLoc`. -/
  K : ℝ≥0
  hh_c : 0 < hc
  hr_c : 0 < rc
  hL_fl : 0 ≤ lFl
  hψ_cd : ContDiff ℝ (k : ℕ) psiLoc
  hlip : LipschitzWith K psiLoc
  hslope : ∀ y, ‖_root_.gradient psiLoc y‖ ≤ η_s
  hψ_bd : ∀ m, 1 ≤ m → m ≤ k → ∀ y, ‖iteratedFDeriv ℝ m psiLoc y‖ ≤ lFl
  hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k - 1)
    (fun y ↦ _root_.gradient psiLoc y)
  hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K e psiLoc hc rc
  /-- Open neighborhood containing the support of the inner cutoff `θ`. -/
  W₁ : Set (EuclideanSpace ℝ (Fin d))
  hW₁_open : IsOpen W₁
  /-- Smooth inner partition cutoff supported inside `W₁`. -/
  θ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Uniform $C^1$ bound on `θ`. -/
  mTheta : ℝ
  hθ_cd : ContDiff ℝ ∞ θ
  hM_θ : 0 ≤ mTheta
  hθ_bd : ∀ x, |θ x| ≤ mTheta
  hθ_grad : ∀ x, ‖∇ θ x‖ ≤ mTheta
  hθ_cpt : HasCompactSupport θ
  hθ_supp_W₁ : tsupport θ ⊆ W₁
  hθ_supp_cyl : tsupport θ ⊆ e ⁻¹' normalCylinder hc rc
  /-- Smooth outer plateau cutoff equal to `1` on `W₁` and supported inside the chart cylinder. -/
  η₂ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Uniform $C^1$ bound on `η₂`. -/
  M₂ : ℝ
  hη₂_cd : ContDiff ℝ ∞ η₂
  hM₂ : 0 ≤ M₂
  hη₂_bd : ∀ x, |η₂ x| ≤ M₂
  hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂
  hη₂_cpt : HasCompactSupport η₂
  hη₂_supp : tsupport η₂ ⊆ e ⁻¹' normalCylinder hc rc
  hη₂_one : ∀ x ∈ W₁, η₂ x = 1

/-- A finite quadratic smooth partition of unity `θ₀² + ∑_i θ_i² = 1` on `closure Ω`, with an
interior cutoff `θ₀` compactly supported in `Ω` and boundary patches of slope `≤ η_s`. -/
structure QuadraticBoundaryPartition (d k : ℕ) (η_s : ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Number of boundary chart patches in the finite cover. -/
  n : ℕ
  /-- Indexed family of small-slope boundary chart patches. -/
  patches : Fin n → SmallSlopeChartPatch d k η_s Ω
  /-- Smooth interior cutoff compactly supported in `Ω`. -/
  θ₀ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Uniform $C^1$ bound on `θ₀`. -/
  M₀ : ℝ
  hθ₀_cd : ContDiff ℝ ∞ θ₀
  hM₀ : 0 ≤ M₀
  hθ₀_bd : ∀ x, |θ₀ x| ≤ M₀
  hθ₀_grad : ∀ x, ‖∇ θ₀ x‖ ≤ M₀
  hθ₀_cpt : HasCompactSupport θ₀
  hθ₀_supp : tsupport θ₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))
  hsum_sq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
    θ₀ x ^ 2 + ∑ i : Fin n, (patches i).θ x ^ 2 = 1

private lemma contDiff_inv_sqrt_of_pos {d : ℕ} {S_reg : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_cd : ContDiff ℝ ∞ S_reg) (hS_pos : ∀ x, 0 < S_reg x) :
    ContDiff ℝ ∞ fun x ↦ (Real.sqrt (S_reg x))⁻¹ := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  have hsq : ContDiffAt ℝ ∞ (fun y ↦ Real.sqrt (S_reg y)) x :=
    (hS_cd.contDiffAt).sqrt (hS_pos x).ne'
  exact hsq.inv (Real.sqrt_pos.mpr (hS_pos x)).ne'

/-- Existence of a quadratic smooth partition of unity subordinate to normal-aligned small-slope
$C^k$ charts (`k ≥ 2`) with prescribed slope tolerance `η_s > 0`. -/
theorem exists_quadratic_boundary_partition {d k : ℕ} {γ : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {η_s : ℝ} (hη_s : 0 < η_s) :
    Nonempty (QuadraticBoundaryPartition d k η_s Ω) := by
  classical
  have hfr_cpt : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpt : ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
        (ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (h_c r_c L_fl : ℝ) (K : ℝ≥0)
        (V : Opens (EuclideanSpace ℝ (Fin d))) (W₁ : Set (EuclideanSpace ℝ (Fin d)))
        (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (M₁ : ℝ)
        (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (M₂ : ℝ),
        0 < h_c ∧ 0 < r_c ∧ 0 ≤ L_fl ∧ ContDiff ℝ (k : ℕ) ψ_loc ∧ LipschitzWith K ψ_loc ∧
        (∀ y, ‖_root_.gradient ψ_loc y‖ ≤ η_s) ∧
        (∀ m, 1 ≤ m → m ≤ k → ∀ y, ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ L_fl) ∧
        IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k - 1)
          (fun y ↦ _root_.gradient ψ_loc y) ∧
        (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K e ψ_loc h_c r_c ∧
        x₀ ∈ (V : Set _) ∧ IsOpen W₁ ∧ W₁ ⊆ e ⁻¹' normalCylinder h_c r_c ∧
        ContDiff ℝ ∞ η₁ ∧ 0 ≤ M₁ ∧ (∀ x, |η₁ x| ≤ M₁) ∧ (∀ x, ‖∇ η₁ x‖ ≤ M₁) ∧
        tsupport η₁ ⊆ W₁ ∧ (∀ x ∈ (V : Set _), η₁ x = 1) ∧
        ContDiff ℝ ∞ η₂ ∧ 0 ≤ M₂ ∧ (∀ x, |η₂ x| ≤ M₂) ∧ (∀ x, ‖∇ η₂ x‖ ≤ M₂) ∧
        HasCompactSupport η₂ ∧ tsupport η₂ ⊆ e ⁻¹' normalCylinder h_c r_c ∧
        (∀ x ∈ W₁, η₂ x = 1) := by
    intro x₀ hx₀
    obtain ⟨e, ψ_loc, h_c, r_c, L_fl, K, hex₀, hh_c, hr_c, hL_fl, _, _, hψ_cd, hlip,
        hslope, hψ_bd, hψ_grad, hchart⟩ :=
      exists_normalAligned_smallSlope_chart hd hk hΩ hx₀ hη_s
    have hx₀_cyl : x₀ ∈ e ⁻¹' normalCylinder h_c r_c := by
      rw [mem_preimage, mem_normalCylinder, hex₀, WithLp.zero_fst, WithLp.zero_snd, norm_zero]
      exact ⟨neg_lt_zero.mpr hh_c, hh_c, hr_c⟩
    obtain ⟨V, W₁, η₁, M₁, η₂, M₂, hx₀V, _, hW₁_open, hW₁_sub, hη₁_cd, hM₁, hη₁_bd, hη₁_grad,
        hη₁_supp, hη₁_one, hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_cpt, hη₂_supp, hη₂_one⟩ :=
      exists_nested_cutoffs_in_open ((isOpen_normalCylinder h_c r_c).preimage e.continuous) hx₀_cyl
    exact ⟨e, ψ_loc, h_c, r_c, L_fl, K, V, W₁, η₁, M₁, η₂, M₂, hh_c, hr_c, hL_fl, hψ_cd, hlip,
      hslope, hψ_bd, hψ_grad, hchart, hx₀V, hW₁_open, hW₁_sub, hη₁_cd, hM₁, hη₁_bd, hη₁_grad,
      hη₁_supp, hη₁_one, hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_cpt, hη₂_supp, hη₂_one⟩
  choose e ψ_loc h_c r_c L_fl K V W₁ η₁ _M₁ η₂ M₂ hspec using hpt
  have hcov : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ x : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), (V x.1 x.2 : Set _) :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, (hspec x hx).2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦ (V x.1 x.2 : Set _))
    (fun x ↦ (V x.1 x.2).isOpen) hcov
  let eqv := t.equivFin
  let idx : Fin t.card → frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i ↦ (eqv.symm i).1
  have hfr_cov : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ i : Fin t.card, (V (idx i).1 (idx i).2 : Set _) := by
    intro x hx
    obtain ⟨y, hy_t, hy_V⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨eqv ⟨y, hy_t⟩, by simpa [idx] using hy_V⟩
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    closure (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ⋃ i : Fin t.card, (V (idx i).1 (idx i).2 : Set _)
  have hK₀_cpt : IsCompact K₀ :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset
      (isClosed_closure.sdiff (isOpen_iUnion fun i ↦ (V (idx i).1 (idx i).2).isOpen))
      sdiff_subset
  have hK₀_sub : K₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    have hx_not_fr : x ∉ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        interior (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      fun hfr ↦ hx.2 (hfr_cov hfr)
    rw [Ω.isOpen.interior_eq, Set.mem_sdiff] at hx_not_fr
    by_contra hxΩ
    exact hx_not_fr ⟨hx.1, hxΩ⟩
  obtain ⟨η₀, _, hη₀_cd, _, hη₀_one, hη₀_cpt, hη₀_supp, _, _, _⟩ :=
    hK₀_cpt.exists_contDiff_cutoff_with_bounds Ω.isOpen hK₀_sub
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    η₀ x ^ 2 + ∑ i : Fin t.card, η₁ (idx i).1 (idx i).2 x ^ 2
  have hS_cd : ContDiff ℝ ∞ S :=
    (hη₀_cd.pow 2).add
      (ContDiff.sum fun i _ ↦ ((hspec (idx i).1 (idx i).2).2.2.2.2.2.2.2.2.2.2.2.2.1).pow 2)
  have hS_ge1 : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), 1 ≤ S x := by
    intro x hx
    by_cases hU : x ∈ ⋃ i : Fin t.card, (V (idx i).1 (idx i).2 : Set _)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hU
      have h1 : η₁ (idx i).1 (idx i).2 x = 1 :=
        (hspec (idx i).1 (idx i).2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hi
      have hterm : (1 : ℝ) ≤ ∑ j : Fin t.card, η₁ (idx j).1 (idx j).2 x ^ 2 :=
        calc (1 : ℝ) = η₁ (idx i).1 (idx i).2 x ^ 2 := by rw [h1, one_pow]
          _ ≤ ∑ j : Fin t.card, η₁ (idx j).1 (idx j).2 x ^ 2 :=
              Finset.single_le_sum (f := fun j ↦ η₁ (idx j).1 (idx j).2 x ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      dsimp only [S]
      linarith [sq_nonneg (η₀ x)]
    · have hxK₀ : x ∈ K₀ := ⟨hx, hU⟩
      have h0 : η₀ x = 1 := interior_subset (hη₀_one hxK₀)
      have hsum_nn : 0 ≤ ∑ j : Fin t.card, η₁ (idx j).1 (idx j).2 x ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      dsimp only [S]
      linarith [show η₀ x ^ 2 = 1 by rw [h0, one_pow]]
  let U_S : Set (EuclideanSpace ℝ (Fin d)) := {x | (1 / 2 : ℝ) < S x}
  have hUS_open : IsOpen U_S := isOpen_lt continuous_const hS_cd.continuous
  have hcl_sub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U_S :=
    fun x hx ↦ lt_of_lt_of_le (by norm_num) (hS_ge1 x hx)
  obtain ⟨χ_Ω, _, hχ_cd, _, hχ_one, hχ_cpt, hχ_supp, _, _, _⟩ :=
    hΩ.isBounded.isCompact_closure.exists_contDiff_cutoff_with_bounds hUS_open hcl_sub
  let S_reg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ S x + (1 - χ_Ω x) ^ 2
  have hSreg_cd : ContDiff ℝ ∞ S_reg := hS_cd.add ((contDiff_const.sub hχ_cd).pow 2)
  have hSreg_pos : ∀ x, 0 < S_reg x := fun x ↦ by
    dsimp only [S_reg]
    by_cases hx : x ∈ tsupport χ_Ω
    · have hS_half : (1 / 2 : ℝ) < S x := hχ_supp hx
      linarith [sq_nonneg (1 - χ_Ω x)]
    · have hχ0 : χ_Ω x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hS_nn : 0 ≤ S x := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hχ0, sub_zero, one_pow]
      linarith
  let invSqrtS : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (Real.sqrt (S_reg x))⁻¹
  have hinvSqrtS_cd : ContDiff ℝ ∞ invSqrtS := contDiff_inv_sqrt_of_pos hSreg_cd hSreg_pos
  let θ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ invSqrtS x * (χ_Ω x * η₀ x)
  have hθ₀_cd : ContDiff ℝ ∞ θ₀ := hinvSqrtS_cd.mul (hχ_cd.mul hη₀_cd)
  have hθ₀_cpt : HasCompactSupport θ₀ := (hη₀_cpt.mul_left).mul_left
  have hθ₀_supp : tsupport θ₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun _ hx ↦ hη₀_supp (tsupport_mul_subset_right (tsupport_mul_subset_right hx))
  obtain ⟨M₀, hM₀, hθ₀_bd, hθ₀_grad⟩ :=
    (hθ₀_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hθ₀_cpt
  let patchAt : Fin t.card → SmallSlopeChartPatch d k η_s Ω := fun i ↦
    let sp := hspec (idx i).1 (idx i).2
    let θ_i : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ invSqrtS x * (χ_Ω x * η₁ (idx i).1 (idx i).2 x)
    have hθ_i_cd : ContDiff ℝ ∞ θ_i :=
      hinvSqrtS_cd.mul (hχ_cd.mul sp.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hθ_i_supp_W₁ : tsupport θ_i ⊆ W₁ (idx i).1 (idx i).2 := fun _ hx ↦
      sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (tsupport_mul_subset_right (tsupport_mul_subset_right hx))
    have hθ_i_supp_cyl : tsupport θ_i ⊆
        (e (idx i).1 (idx i).2) ⁻¹' normalCylinder (h_c (idx i).1 (idx i).2)
          (r_c (idx i).1 (idx i).2) :=
      hθ_i_supp_W₁.trans sp.2.2.2.2.2.2.2.2.2.2.2.1
    have hθ_i_cpt : HasCompactSupport θ_i := (hχ_cpt.mul_right).mul_left
    let hM_ex := (hθ_i_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hθ_i_cpt
    { e := e (idx i).1 (idx i).2
      psiLoc := ψ_loc (idx i).1 (idx i).2
      hc := h_c (idx i).1 (idx i).2
      rc := r_c (idx i).1 (idx i).2
      lFl := L_fl (idx i).1 (idx i).2
      K := K (idx i).1 (idx i).2
      hh_c := sp.1
      hr_c := sp.2.1
      hL_fl := sp.2.2.1
      hψ_cd := sp.2.2.2.1
      hlip := sp.2.2.2.2.1
      hslope := sp.2.2.2.2.2.1
      hψ_bd := sp.2.2.2.2.2.2.1
      hψ_grad := sp.2.2.2.2.2.2.2.1
      hchart := sp.2.2.2.2.2.2.2.2.1
      W₁ := W₁ (idx i).1 (idx i).2
      hW₁_open := sp.2.2.2.2.2.2.2.2.2.2.1
      θ := θ_i
      mTheta := hM_ex.choose
      hθ_cd := hθ_i_cd
      hM_θ := hM_ex.choose_spec.1
      hθ_bd := hM_ex.choose_spec.2.1
      hθ_grad := hM_ex.choose_spec.2.2
      hθ_cpt := hθ_i_cpt
      hθ_supp_W₁ := hθ_i_supp_W₁
      hθ_supp_cyl := hθ_i_supp_cyl
      η₂ := η₂ (idx i).1 (idx i).2
      M₂ := M₂ (idx i).1 (idx i).2
      hη₂_cd := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hM₂ := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hη₂_bd := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hη₂_grad := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hη₂_cpt := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hη₂_supp := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hη₂_one := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  refine ⟨{
    n := t.card
    patches := patchAt
    θ₀ := θ₀
    M₀ := M₀
    hθ₀_cd := hθ₀_cd
    hM₀ := hM₀
    hθ₀_bd := hθ₀_bd
    hθ₀_grad := hθ₀_grad
    hθ₀_cpt := hθ₀_cpt
    hθ₀_supp := hθ₀_supp
    hsum_sq := fun x hx ↦ ?_ }⟩
  have hχ1 : χ_Ω x = 1 := interior_subset (hχ_one hx)
  have hSreg_eq : S_reg x = S x := by simp [S_reg, hχ1]
  have hS_pos : 0 < S x := lt_of_lt_of_le zero_lt_one (hS_ge1 x hx)
  have hinv_sq : invSqrtS x ^ 2 = (S x)⁻¹ := by
    dsimp only [invSqrtS]
    rw [hSreg_eq, inv_pow, Real.sq_sqrt hS_pos.le]
  have hθ_eq : ∀ i : Fin t.card, (patchAt i).θ x =
      invSqrtS x * (χ_Ω x * η₁ (idx i).1 (idx i).2 x) := fun _ ↦ rfl
  simp_rw [hθ_eq]
  calc θ₀ x ^ 2 + ∑ i : Fin t.card, (invSqrtS x * (χ_Ω x * η₁ (idx i).1 (idx i).2 x)) ^ 2
      = invSqrtS x ^ 2 * (η₀ x ^ 2 + ∑ i : Fin t.card, η₁ (idx i).1 (idx i).2 x ^ 2) := by
          simp only [θ₀, hχ1, one_mul, mul_pow, ← Finset.mul_sum]
          ring
    _ = (S x)⁻¹ * S x := by rw [hinv_sq]
    _ = 1 := inv_mul_cancel₀ hS_pos.ne'

end QuadraticPartition

/-! ### Section 2: Single-Chart Commutator and Weighted Half-Space Projection Lemmas -/

section SingleChartCommutator

/-- Multiplication by a bounded `C¹` function compactly supported in `Ω` lands in
`w1p0Submodule volume Ω 2`. -/
theorem mem_w1p0Submodule_of_tsupport_subset_open {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsBoundedContDiff 1 η)
    (hsupp : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : W1p volume Ω 2) :
    w1pBoundedSMulL (Ω := Ω) hη q ∈ w1p0Submodule volume Ω 2 := by
  refine (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).2 ?_
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  let μ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hmem : ∀ᵐ x ∂μ, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp only [μ]
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [frontierTraceEuclidL_w1pBoundedSMulL_ae hd hΩ hη q, hmem] with x h1 hxfr
  have hx_not_Ω : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro hxΩ
    exact hxfr.2 (Ω.isOpen.interior_eq.symm ▸ hxΩ)
  have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not_Ω (hsupp hm)
  exact h1.trans (by simp [hη0])

/-- Partition decomposition `q = θ₀² q + ∑ m, θ_m² q` in `W^{1,2}(Ω)`. -/
theorem w1p_partition_sum_eq {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (P : QuadraticBoundaryPartition d k η_s Ω) (q : W1p volume Ω 2) :
    let hθ₀_bcd : IsBoundedContDiff 1 P.θ₀ :=
      IsBoundedContDiff.of_hasCompactSupport (P.hθ₀_cd.of_le (by simp)) P.hθ₀_cpt
    let hθ_bcd : ∀ m : Fin P.n, IsBoundedContDiff 1 (P.patches m).θ := fun m ↦
      IsBoundedContDiff.of_hasCompactSupport ((P.patches m).hθ_cd.of_le (by simp))
        (P.patches m).hθ_cpt
    q = w1pBoundedSMulL (Ω := Ω) hθ₀_bcd (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd q) +
      ∑ m : Fin P.n,
        w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q) := by
  intro hθ₀_bcd hθ_bcd
  refine W1p.ext_value (Lp.ext ?_)
  have hval_sum : W1p.value (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd
        (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd q) +
      ∑ m : Fin P.n,
        w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q)) =
      W1p.value (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd q)) +
        ∑ m : Fin P.n,
          W1p.value (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m)
            (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q)) := by
    simp only [← W1p.valueL_apply, map_add, map_sum]
  rw [hval_sum]
  let μ :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hae₀ : (W1p.value (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd
      (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd q)) : _ → ℝ) =ᵐ[μ]
      fun x ↦ P.θ₀ x ^ 2 * W1p.value q x := by
    filter_upwards [value_w1pBoundedSMulL_ae (Ω := Ω) hθ₀_bcd
        (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd q),
      value_w1pBoundedSMulL_ae (Ω := Ω) hθ₀_bcd q] with x h1 h2
    rw [h1, h2]
    ring
  have hae_m : ∀ m : Fin P.n, (W1p.value (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m)
      (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q)) : _ → ℝ) =ᵐ[μ]
      fun x ↦ (P.patches m).θ x ^ 2 * W1p.value q x := fun m ↦ by
    filter_upwards [value_w1pBoundedSMulL_ae (Ω := Ω) (hθ_bcd m)
        (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q),
      value_w1pBoundedSMulL_ae (Ω := Ω) (hθ_bcd m) q] with x h1 h2
    rw [h1, h2]
    ring
  have hcoe_add := Lp.coeFn_add
    (W1p.value (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd q)))
    (∑ m : Fin P.n,
      W1p.value (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q)))
  have hcoe_sum := Lp.coeFn_finsetSum Finset.univ fun m : Fin P.n ↦
    W1p.value (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q))
  filter_upwards [hcoe_add, hcoe_sum, hae₀, ae_all_iff.2 hae_m,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hadd hsum h0 hm hxΩ
  rw [hadd, Pi.add_apply, hsum, Finset.sum_apply, h0]
  have hsum' : ∑ m : Fin P.n,
      (W1p.value (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m)
        (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) q)) : _ → ℝ) x =
      ∑ m : Fin P.n, (P.patches m).θ x ^ 2 * W1p.value q x :=
    Finset.sum_congr rfl fun m _ ↦ hm m
  rw [hsum', ← Finset.sum_mul, ← add_mul, P.hsum_sq x (subset_closure hxΩ), one_mul]

/-- Pulling back the forward-localized `θ q` recovers `θ² q` in `W^{1,2}(Ω)`. -/
theorem chartPullbackTestL_chartForwardLocalizeL_eq {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pt : SmallSlopeChartPatch d k η_s Ω) (q : W1p volume Ω 2) :
    let hθ_bcd : IsBoundedContDiff 1 pt.θ :=
      IsBoundedContDiff.of_hasCompactSupport (pt.hθ_cd.of_le (by simp)) pt.hθ_cpt
    chartPullbackTestL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl
      (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
        pt.hθ_supp_cyl q) =
      w1pBoundedSMulL (Ω := Ω) hθ_bcd (w1pBoundedSMulL (Ω := Ω) hθ_bcd q) := by
  intro hθ_bcd
  refine W1p.ext_value (Lp.ext ?_)
  let U_chart := chartEpigraph pt.e pt.hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨pt.psiLoc, pt.hchart.lipschitzWith.continuous⟩
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  have hU_eq : (U_chart : Set _) = pt.e ⁻¹' (epi : Set _) :=
    coe_chartEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous
  have hmp_U : MeasurePreserving pt.e (volume.restrict (U_chart : Set _))
      (volume.restrict (epi : Set _)) :=
    hU_eq ▸ pt.e.measurePreserving.restrict_preimage epi.isOpen.measurableSet
  have hmp_fl : MeasurePreserving fl (volume.restrict (epi : Set _))
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) := by
    let Hset : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    have h1 := (measurePreserving_graphFlattening pt.psiLoc
      pt.hchart.lipschitzWith.continuous).restrict_preimage_emb fl.measurableEmbedding Hset
    have hpre : fl ⁻¹' Hset = (epi : Set _) := by
      ext z
      simp only [Hset, epi, fl, Set.mem_preimage, SetLike.mem_coe, mem_normalHalfSpace,
        mem_normalEpigraph, graphFlattening_apply, ContinuousMap.coe_mk, WithLp.toLp_fst, sub_pos]
    rwa [hpre] at h1
  have hfwd_pull := (ae_restrict_iff' U_chart.isOpen.measurableSet).1
    ((hmp_fl.comp hmp_U).quasiMeasurePreserving.ae
      (value_chartForwardLocalizeL_ae pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
        pt.hθ_supp_cyl q))
  have h1 := value_chartPullbackTestL_ae pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
    pt.hθ_supp_cyl (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl q)
  have h2 := value_w1pBoundedSMulL_ae (Ω := Ω) hθ_bcd (w1pBoundedSMulL (Ω := Ω) hθ_bcd q)
  have h3 := value_w1pBoundedSMulL_ae (Ω := Ω) hθ_bcd q
  filter_upwards [h1, h2, h3, ae_restrict_of_ae hfwd_pull,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hfp hxΩ
  rw [hx1, hx2, hx3]
  by_cases hxU : x ∈ (U_chart : Set _)
  · have hfp' := hfp hxU
    dsimp only [Function.comp_apply] at hfp'
    have hinv : pt.e.symm (fl.symm (fl (pt.e x))) = x := by
      rw [fl.symm_apply_apply, pt.e.symm_apply_apply]
    rw [indicator_of_mem hxU, hfp', hinv, indicator_of_mem hxΩ]
  · have hx_not_ts : x ∉ tsupport pt.θ := by
      intro hts
      exact hxU (by
        have hcyl : pt.e x ∈ normalCylinder pt.hc pt.rc := pt.hθ_supp_cyl hts
        have hepi : pt.psiLoc (pt.e x).snd < (pt.e x).fst := by
          simpa [pt.e.symm_apply_apply] using (pt.hchart.mem_iff hcyl).1 hxΩ
        simpa [U_chart, mem_chartEpigraph] using hepi)
    rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport hx_not_ts, zero_mul]

private def invShearGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (w : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (w.fst, w.snd + w.fst • v)

private lemma invShearGrad_shearGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (g : WithLp 2 (ℝ × E)) :
    invShearGrad v (shearGrad v g) = g := by
  apply WithLp.ofLp_injective 2
  ext
  · simp [invShearGrad, fst_shearGrad]
  · simp [invShearGrad, fst_shearGrad, snd_shearGrad]

/-- Shear deviation estimate `‖shearGrad v g - g‖ ≤ ‖v‖ * ‖g‖`. -/
theorem norm_shearGrad_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (g : WithLp 2 (ℝ × E)) :
    ‖shearGrad v g - g‖ ≤ ‖v‖ * ‖g‖ := by
  have hsq : ‖shearGrad v g - g‖ ^ 2 ≤ (‖v‖ * ‖g‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (shearGrad v g - g).fst = 0 := by simp [fst_shearGrad]
    have hsnd : (shearGrad v g - g).snd = -(g.fst • v) := by
      change (shearGrad v g).snd - g.snd = -(g.fst • v)
      rw [snd_shearGrad]
      abel
    rw [hfst, hsnd, norm_zero, zero_pow two_ne_zero, zero_add, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hfst_le : g.fst ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖g.snd‖]
    rw [mul_pow, mul_comm (‖v‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hfst_le (sq_nonneg ‖v‖)
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma norm_invShearGrad_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (w : WithLp 2 (ℝ × E)) :
    ‖invShearGrad v w - w‖ ≤ ‖v‖ * ‖w‖ := by
  have hsq : ‖invShearGrad v w - w‖ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (invShearGrad v w - w).fst = 0 := by
      change w.fst - w.fst = 0
      ring
    have hsnd : (invShearGrad v w - w).snd = w.fst • v := by
      change (w.snd + w.fst • v) - w.snd = w.fst • v
      abel
    rw [hfst, hsnd, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hfst_le : w.fst ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖w.snd‖]
    rw [mul_pow, mul_comm (‖v‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hfst_le (sq_nonneg ‖v‖)
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma norm_invShearGrad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (w : WithLp 2 (ℝ × E)) :
    ‖invShearGrad v w‖ ≤ (1 + ‖v‖) * ‖w‖ := by
  calc ‖invShearGrad v w‖ = ‖w + (invShearGrad v w - w)‖ := by rw [add_sub_cancel]
    _ ≤ ‖w‖ + ‖invShearGrad v w - w‖ := norm_add_le _ _
    _ ≤ ‖w‖ + ‖v‖ * ‖w‖ := add_le_add le_rfl (norm_invShearGrad_sub_le v w)
    _ = (1 + ‖v‖) * ‖w‖ := by ring

/-- Second-order weak directional derivative evaluates a.e. via `Wkp.iteratedGradient 1`. -/
theorem value_wkpLineDerivL_zero_one_ae {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (v₁ v₂ : F) (u : Wkp (volume : Measure F) Ω 2 2) :
    (Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ u)) : F → ℝ) =ᵐ[
      volume.restrict (Ω : Set F)] fun x ↦ ⟪Wkp.iteratedGradient 1 u x v₁, v₂⟫_ℝ := by
  obtain ⟨d₂, hd₂, hgrad₂⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v₂
  have hveq : Wkp.value 1 (d₂ : Wkp volume Ω 2 1) = W1p.value d₂ := Wkp.value_one _
  have hd₂' : HasWeakLineDerivOn volume Ω (Wkp.value 2 u)
      (Wkp.value 1 (d₂ : Wkp volume Ω 2 1)) v₂ := hveq.symm ▸ hd₂
  have heq : (d₂ : Wkp volume Ω 2 1) = wkpLineDerivL (Ω := Ω) 1 v₂ u :=
    eq_wkpLineDerivL_of_hasWeakLineDerivOn (k := 1) hd₂'
  rw [← heq, Wkp.value_zero]
  exact (wkpLineDerivL_zero_ae v₁ (d₂ : Wkp volume Ω 2 1)).trans (hgrad₂ v₁)

private lemma sum_inner_orthonormalBasis_eq {F ι₁ ι₂ : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ F) (b₂ : OrthonormalBasis ι₂ ℝ F) (A : F →L[ℝ] F) :
    ∑ i : ι₁, ⟪A (b₁ i), b₁ i⟫_ℝ = ∑ j : ι₂, ⟪A (b₂ j), b₂ j⟫_ℝ := by
  classical
  have hexp : ∀ i : ι₁, ⟪A (b₁ i), b₁ i⟫_ℝ =
      ∑ j : ι₂, ∑ k : ι₂, ⟪b₁ i, b₂ j⟫_ℝ * ⟪b₁ i, b₂ k⟫_ℝ * ⟪A (b₂ j), b₂ k⟫_ℝ := fun i ↦ by
    conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm (b₂ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hterm : ∀ k : ι₂,
      (∑ i : ι₁, ⟪b₁ i, b₂ j⟫_ℝ * ⟪b₁ i, b₂ k⟫_ℝ * ⟪A (b₂ j), b₂ k⟫_ℝ) =
        if j = k then ⟪A (b₂ j), b₂ k⟫_ℝ else 0 := fun k ↦ by
    rw [← Finset.sum_mul]
    have hb : ∑ i : ι₁, ⟪b₁ i, b₂ j⟫_ℝ * ⟪b₁ i, b₂ k⟫_ℝ = ⟪b₂ j, b₂ k⟫_ℝ := by
      simpa only [real_inner_comm (b₂ j)] using b₁.sum_inner_mul_inner (b₂ j) (b₂ k)
    have hjk : ⟪b₂ j, b₂ k⟫_ℝ = if j = k then 1 else 0 := by
      split_ifs with h
      · rw [h, real_inner_self_eq_norm_sq, b₂.orthonormal.1 k, one_pow]
      · exact b₂.orthonormal.2 h
    rw [hb, hjk]
    split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Orthogonal invariance of the `W^{2,2}` Laplacian trace over any orthonormal basis `f`. -/
theorem sum_wkpLineDerivL_orthonormalBasis_eq_laplacian {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 2) :
    ∑ o : ι, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (f o) (wkpLineDerivL (Ω := Ω) 1 (f o) v)) =
      Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 v) := by
  refine Lp.ext ?_
  let std : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hstd : ∀ i : Fin d, std i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    ext j; simp [std]
  have h1 := Lp.coeFn_finsetSum Finset.univ fun o : ι ↦
    Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (f o) (wkpLineDerivL (Ω := Ω) 1 (f o) v))
  have hlap_val : Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 v) =
      ∑ i : Fin d, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (EuclideanSpace.single i (1 : ℝ))
        (wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ)) v)) := by
    rw [wkpLaplacianL_apply, ← Wkp.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Wkp.valueL_apply 0 _
  have h2 := Lp.coeFn_finsetSum Finset.univ fun i : Fin d ↦
    Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (EuclideanSpace.single i (1 : ℝ))
      (wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ)) v))
  have h3 := ae_all_iff.2 fun o : ι ↦ value_wkpLineDerivL_zero_one_ae (f o) (f o) v
  have h4 := ae_all_iff.2 fun i : Fin d ↦
    value_wkpLineDerivL_zero_one_ae (std i) (std i) v
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, Finset.sum_apply, hlap_val, hx2, Finset.sum_apply]
  simp_rw [hx3]
  have hrhs : ∑ i : Fin d, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (EuclideanSpace.single i (1 : ℝ))
        (wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ)) v)) x =
      ∑ i : Fin d, ⟪Wkp.iteratedGradient 1 v x (std i), std i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hstd i, hx4 i]
  rw [hrhs]
  exact sum_inner_orthonormalBasis_eq f std (Wkp.iteratedGradient 1 v x)

/-- Divergence in a rotated chart frame equals the sum of frame directional derivatives of
`rotCompL g β u`. -/
theorem sobolevDivHkL_eq_sum_rotCompL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevHkVec Ω 2) :
    (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u) : W1p volume Ω 2) =
      ∑ β : Option (Fin (d - 1)),
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u)) := by
  refine W1p.ext_value (Lp.ext ?_)
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hdiv_val : W1p.value (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) =
      sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u) := by
    have h1 := value_wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)
    have h2 := value_wkpCastLEL (Nat.zero_le 1) (sobolevDivHkL (Ω := Ω) 1 u)
    rw [Wkp.value_one] at h1
    rw [Wkp.value_zero] at h2
    rw [h1, ← h2]
    exact value_sobolevDivHkL_eq_sobolevDivL 1 u
  have hval_sum : W1p.value (∑ β : Option (Fin (d - 1)),
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u))) =
      ∑ β : Option (Fin (d - 1)),
        Wkp.value 1 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u)) := by
    rw [← W1p.valueL_apply (mu := volume) (Omega := Ω) (p := 2), map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [W1p.valueL_apply, Wkp.value_firstOrder]
  rw [hdiv_val, hval_sum]
  have hrot_ae := sobolevDivL_eq_rot_ae g (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)
  have hterm_ae : ∀ β : Option (Fin (d - 1)),
      (Wkp.value 1 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u)) : _ → ℝ) =ᵐ[μ]
      fun x ↦ ⟪W1p.gradient (rotCompL g β (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)) x,
        chartFrame g β⟫_ℝ := fun β ↦ by
    have h1 := value_wkpLineDerivL_eq_inner_grad_ae 1 (chartFrame g β) (rotCompL g β u)
    rwa [rotCompL_sobolevHkVecCastLEL_one g 1 β u] at h1
  have hsum_coe := Lp.coeFn_finsetSum Finset.univ fun β : Option (Fin (d - 1)) ↦
    Wkp.value 1 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u))
  filter_upwards [hrot_ae, hsum_coe, ae_all_iff.2 hterm_ae] with x hx1 hx2 hx3
  rw [hx1, hx2, Finset.sum_apply, Fintype.sum_option]
  have h0 : ⟪W1p.gradient (rotCompL g none (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)) x,
        chartFrame g none⟫_ℝ =
      Wkp.value 1 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g none) (rotCompL g none u)) x :=
    (hx3 none).symm
  have hi : ∀ j : Fin (d - 1),
      ⟪W1p.gradient (rotCompL g (some j) (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)) x,
        chartFrame g (some j)⟫_ℝ =
      Wkp.value 1 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g (some j)) (rotCompL g (some j) u)) x :=
    fun j ↦ (hx3 (some j)).symm
  rw [h0]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ hi j)

private lemma chartForwardLocalizeL_mem_w1p0Submodule_of_mem_w1p0 {d k : ℕ} {η_s : ℝ}
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (pt : SmallSlopeChartPatch d k η_s Ω) {w : W1p volume Ω 2}
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
        pt.hθ_supp_cyl w ∈
      w1p0Submodule volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 := by
  have htr : partialBoundaryTraceL hd hLip (frontier (Ω : Set _)) w = 0 := by
    have hfr : frontierTraceEuclidL hd hLip w = 0 :=
      (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hLip w).1 hw
    have hmeas : (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
        inter_self]
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    have hae := (partialBoundaryTraceL_ae_eq hd hLip (frontier (Ω : Set _)) w).trans
      (by rwa [hmeas, ← Lp.eq_zero_iff_ae_eq_zero])
    exact hae
  exact chartForwardLocalizeL_mem_w1p0Submodule hd hLip isClosed_frontier isClosed_empty
    (Set.union_empty _) pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl
    (disjoint_empty _) htr

/-- Multiplication by a bounded `C¹` cutoff depends only on values inside a set containing its
topological support. -/
theorem w1pBoundedSMulL_congr_on_tsupport {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {θ : F → ℝ} (hθ : IsBoundedContDiff 1 θ) {W₁ : Set F}
    (htsupp : tsupport θ ⊆ W₁) {w₁ w₂ : W1p (volume : Measure F) Ω 2}
    (hcongr : ∀ᵐ z ∂volume.restrict (Ω : Set F), z ∈ W₁ → W1p.value w₁ z = W1p.value w₂ z) :
    w1pBoundedSMulL (Ω := Ω) hθ w₁ = w1pBoundedSMulL (Ω := Ω) hθ w₂ := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pBoundedSMulL_ae (Ω := Ω) hθ w₁,
    value_w1pBoundedSMulL_ae (Ω := Ω) hθ w₂, hcongr] with z h1 h2 hc
  rw [h1, h2]
  by_cases hz : z ∈ tsupport θ
  · rw [hc (htsupp hz)]
  · have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [hθ0]

private lemma wkpBoundedSMulL_one_eq_w1pBoundedSMulL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ) (w : W1p (volume : Measure F) Ω 2) :
    (wkpBoundedSMulL (Ω := Ω) 1 hψ w : W1p volume Ω 2) = w1pBoundedSMulL (Ω := Ω) hψ w := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_wkpBoundedSMulL_one_ae (Ω := Ω) hψ w,
    value_w1pBoundedSMulL_ae (Ω := Ω) hψ w] with z hz1 hz2
  rw [hz1, hz2]

private lemma weighted_orth_decomp_abstract {V A B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (S₀ : ClosedSubmodule ℝ V) (f : V →L[ℝ] A) (g : V →L[ℝ] B)
    (hnorm_v : ∀ v : V, ‖v‖ ^ 2 = ‖f v‖ ^ 2 + ‖g v‖ ^ 2)
    {R : ℝ} (hR : 1 ≤ R) (w : V) :
    ∃ q₀ q_perp : V, q₀ ∈ S₀ ∧ w = q₀ + q_perp ∧
      (∀ ψ ∈ S₀, R ^ 2 * ⟪f q_perp, f ψ⟫_ℝ + ⟪g q_perp, g ψ⟫_ℝ = 0) ∧
      R ^ 2 * ‖f q_perp‖ ^ 2 + ‖g q_perp‖ ^ 2 ≤ R ^ 2 * ‖f w‖ ^ 2 + ‖g w‖ ^ 2 := by
  let X := WithLp 2 (A × B)
  let Φ : V →L[ℝ] X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.toContinuousLinearMap.comp
      ((R • f).prod g)
  have hΦ_apply : ∀ v : V, Φ v = WithLp.toLp 2 (R • f v, g v) := fun _ ↦ rfl
  have hΦ_norm_sq : ∀ v : V, ‖Φ v‖ ^ 2 = R ^ 2 * ‖f v‖ ^ 2 + ‖g v‖ ^ 2 := fun v ↦ by
    rw [hΦ_apply, WithLp.prod_norm_sq_eq_of_L2]
    change ‖R • f v‖ ^ 2 + ‖g v‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), mul_pow]
  have hle_Φ : ∀ v : V, ‖v‖ ≤ ‖Φ v‖ := fun v ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm_v v, hΦ_norm_sq v]
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have hnn : ‖f v‖ ^ 2 ≤ R ^ 2 * ‖f v‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hR2
    linarith
  let S_R : Submodule ℝ X := S₀.toSubmodule.map Φ.toLinearMap
  have hS_R_closed : IsClosed (S_R : Set X) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_tend ↦ ?_
    have huc : ∀ n : ℕ, ∃ v : V, v ∈ S₀ ∧ Φ v = u n := fun n ↦ hu_mem n
    choose v hv_mem hv_eq using huc
    have hca_v : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu_tend.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc dist (v m) (v n) = ‖v m - v n‖ := dist_eq_norm _ _
        _ ≤ ‖Φ (v m - v n)‖ := hle_Φ _
        _ = dist (u m) (u n) := by rw [Φ.map_sub, hv_eq m, hv_eq n, dist_eq_norm]
        _ < ε := hN m hm n hn
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hca_v
    have hv₀_mem : v₀ ∈ S₀ := S₀.isClosed.mem_of_tendsto hv₀ (Eventually.of_forall hv_mem)
    have hΦ_tend : Tendsto (fun n ↦ Φ (v n)) atTop (𝓝 (Φ v₀)) :=
      (Φ.continuous.tendsto v₀).comp hv₀
    have hu_eq : u = fun n ↦ Φ (v n) := funext fun n ↦ (hv_eq n).symm
    have hy_eq : y = Φ v₀ := tendsto_nhds_unique hu_tend (hu_eq ▸ hΦ_tend)
    exact hy_eq ▸ ⟨v₀, hv₀_mem, rfl⟩
  have : CompleteSpace S_R := hS_R_closed.completeSpace_coe
  have : CompleteSpace S_Rᗮ := S_R.isClosed_orthogonal.completeSpace_coe
  obtain ⟨q₀, hq₀_mem, hΦq₀⟩ := Submodule.starProjection_apply_mem S_R (Φ w)
  let q_perp : V := w - q₀
  have hΦ_perp : Φ q_perp = S_Rᗮ.starProjection (Φ w) := by
    have hsum := S_R.starProjection_add_starProjection_orthogonal (Φ w)
    have hΦq₀' : Φ q₀ = S_R.starProjection (Φ w) := hΦq₀
    rw [show q_perp = w - q₀ from rfl, Φ.map_sub, hΦq₀']
    exact sub_eq_of_eq_add' hsum.symm
  have horth : ∀ ψ ∈ S₀, R ^ 2 * ⟪f q_perp, f ψ⟫_ℝ + ⟪g q_perp, g ψ⟫_ℝ = 0 := fun ψ hψ ↦ by
    have hmem_perp : Φ q_perp ∈ S_Rᗮ := hΦ_perp ▸ Submodule.starProjection_apply_mem S_Rᗮ (Φ w)
    have h0 : ⟪Φ q_perp, Φ ψ⟫_ℝ = 0 := by
      rw [Submodule.mem_orthogonal] at hmem_perp
      rw [real_inner_comm]
      exact hmem_perp (Φ ψ) ⟨ψ, hψ, rfl⟩
    have h1 : ⟪R • f q_perp, R • f ψ⟫_ℝ = R ^ 2 * ⟪f q_perp, f ψ⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have hinner : ⟪Φ q_perp, Φ ψ⟫_ℝ = R ^ 2 * ⟪f q_perp, f ψ⟫_ℝ + ⟪g q_perp, g ψ⟫_ℝ := by
      rw [hΦ_apply, hΦ_apply, WithLp.prod_inner_apply]
      exact congrArg (· + ⟪g q_perp, g ψ⟫_ℝ) h1
    rwa [← hinner]
  have hle_norm : R ^ 2 * ‖f q_perp‖ ^ 2 + ‖g q_perp‖ ^ 2 ≤ R ^ 2 * ‖f w‖ ^ 2 + ‖g w‖ ^ 2 := by
    rw [← hΦ_norm_sq q_perp, ← hΦ_norm_sq w, hΦ_perp]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le S_Rᗮ (Φ w)) 2
  exact ⟨q₀, q_perp, hq₀_mem, (add_sub_cancel q₀ w).symm, horth, hle_norm⟩

/-- Weighted `W^{1,2}(H)` orthogonal decomposition relative to `w1p0Submodule volume H 2` with
value weight `R ^ 2` (`1 ≤ R`), preserving the half-space Rellich equipartition inequality. -/
theorem exists_weighted_orthogonal_decomp_halfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R : ℝ} (hR : 1 ≤ R)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∃ q₀ q_perp : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2,
      q₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
      w = q₀ + q_perp ∧
      (∀ ψ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2,
        R ^ 2 * ⟪W1p.value q_perp, W1p.value ψ⟫_ℝ +
          ⟪W1p.gradient q_perp, W1p.gradient ψ⟫_ℝ = 0) ∧
      R ^ 2 * ‖W1p.value q_perp‖ ^ 2 + ‖W1p.gradient q_perp‖ ^ 2 ≤
        R ^ 2 * ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 ∧
      ∫ z in (normalHalfSpace (E := E) 0 : Set _), ‖(W1p.gradient q_perp z).snd‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖W1p.gradient q_perp‖ ^ 2 := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  obtain ⟨q₀, q_perp, hq₀, hsum, horth, hle⟩ :=
    weighted_orth_decomp_abstract (w1p0Submodule volume H 2)
      (W1p.valueL (mu := volume) (Omega := H))
      (W1p.gradientL (mu := volume) (Omega := H))
      (fun v ↦ by
        rw [W1p.valueL_apply, W1p.gradientL_apply]
        exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v) hR w
  simp only [W1p.valueL_apply, W1p.gradientL_apply] at horth hle
  exact ⟨q₀, q_perp, hq₀, hsum, horth, hle,
    integral_tangential_gradient_sq_le_half_of_weighted_orthogonal R q_perp horth⟩

private lemma sq_add_le_mul_eta {η a b : ℝ} (hη : 0 < η) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
  have hinv : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
  have hmul : η * (a + b) ^ 2 ≤ η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2) := by
    calc η * (a + b) ^ 2
        = η * a ^ 2 + 2 * η * a * b + η * b ^ 2 := by ring
      _ ≤ η * a ^ 2 + 2 * η * a * b + η * b ^ 2 + (η * a - b) ^ 2 := by
          linarith [sq_nonneg (η * a - b)]
      _ = η * (1 + η) * a ^ 2 + (η + 1) * b ^ 2 := by ring
      _ = η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2) := by
          field_simp [hη.ne']
  exact le_of_mul_le_mul_left hmul hη

private lemma chart_pressure_value_sq_le {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (q : W1p volume Ω 2) :
    let q_m := chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl q
    ‖W1p.value q_m‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), pt.θ x ^ 2 * |W1p.value q x| ^ 2 := by
  intro q_m
  let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value q_m)]
  have hcongr : (∫ z in (H : Set _), ‖W1p.value q_m z‖ ^ 2) =
      ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x ^ 2 * |W1p.value q x| ^ 2)
        (pt.e.symm (fl.symm z)) := by
    refine integral_congr_ae ?_
    filter_upwards [value_chartForwardLocalizeL_ae pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd
      pt.hθ_grad pt.hθ_supp_cyl q] with z hz
    rw [hz, Real.norm_eq_abs]
    by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, abs_mul, mul_pow, sq_abs]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, abs_zero, zero_pow two_ne_zero]
  have hF_zero : ∀ᵐ x ∂μΩ,
      x ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) →
        pt.θ x ^ 2 * |W1p.value q x| ^ 2 = 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ hxU
    have hx_not_ts : x ∉ tsupport pt.θ := fun hm ↦
      hxU (inter_tsupport_subset_chartEpigraph pt.hchart pt.hθ_supp_cyl ⟨hxΩ, hm⟩)
    rw [image_eq_zero_of_notMem_tsupport hx_not_ts, zero_pow two_ne_zero, zero_mul]
  rw [hcongr, ← setIntegral_omega_eq_halfSpace_of_chart pt.hchart hF_zero]

private lemma chart_pressure_gradient_sq_le {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {M_fl : ℝ}
    (hgrad_fl : ∀ z, ‖_root_.gradient
      (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        pt.θ (pt.e.symm
          ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm w))) z‖ ≤ M_fl)
    (q : W1p volume Ω 2) :
    let q_m := chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl q
    ‖W1p.gradient q_m‖ ^ 2 ≤
      (1 + η_s) ^ 3 *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) +
        ((1 + η_s⁻¹) * M_fl ^ 2) * ‖W1p.value q‖ ^ 2 := by
  intro q_m
  let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
    fun z ↦ pt.θ (pt.e.symm (fl.symm z))
  let C_pt : ℝ := (1 + η_s⁻¹) * M_fl ^ 2
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict (H : Set _)
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have hψ_cd2 : ContDiff ℝ ((k - 2) + 2 : ℕ) pt.psiLoc :=
    pt.hψ_cd.of_le (by exact_mod_cast (show (k - 2) + 2 ≤ k by omega))
  have hθ_fl_1 : IsBoundedContDiff 1 θ_fl :=
    (isBoundedContDiff_chartCutoff hψ_cd2 pt.hθ_cd pt.hθ_supp_cyl).1.of_le (by omega)
  let q_m2 := chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
    pt.hη₂_supp q
  have hqm_eq : q_m = w1pBoundedSMulL (Ω := H) hθ_fl_1 q_m2 := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [value_chartForwardLocalizeL_ae pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd
        pt.hθ_grad pt.hθ_supp_cyl q,
      value_w1pBoundedSMulL_ae (Ω := H) hθ_fl_1 q_m2,
      value_chartForwardLocalizeL_ae pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
        pt.hη₂_supp q] with z h1 h2 h3
    rw [h1, h2, h3]
    let x := pt.e.symm (fl.symm z)
    change (Ω : Set _).indicator (fun y ↦ pt.θ y * W1p.value q y) x =
      pt.θ x * (Ω : Set _).indicator (fun y ↦ pt.η₂ y * W1p.value q y) x
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      by_cases hxt : x ∈ tsupport pt.θ
      · rw [pt.hη₂_one x (pt.hθ_supp_W₁ hxt), one_mul]
      · have h0 : pt.θ x = 0 := image_eq_zero_of_notMem_tsupport hxt
        rw [h0, zero_mul, zero_mul]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, mul_zero]
  have hqm_grad : (W1p.gradient q_m : _ → _) =ᵐ[μH]
      fun z ↦ θ_fl z • W1p.gradient q_m2 z + W1p.value q_m2 z • _root_.gradient θ_fl z :=
    hqm_eq ▸ gradient_w1pBoundedSMulL_ae (Ω := H) hθ_fl_1 q_m2
  have hqm2_on := gradient_chartForwardLocalizeL_on_ae hψ_cd2 pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂
    pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp pt.hW₁_open pt.hη₂_one q
  have hpt_sq : ∀ᵐ z ∂μH, ‖W1p.gradient q_m z‖ ^ 2 ≤
      (1 + η_s) ^ 3 * (Ω : Set _).indicator
        (fun x ↦ pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) (pt.e.symm (fl.symm z)) +
        C_pt * (Ω : Set _).indicator (fun x ↦ |W1p.value q x| ^ 2) (pt.e.symm (fl.symm z)) := by
    filter_upwards [hqm_grad, hqm2_on, ae_restrict_mem H.isOpen.measurableSet]
      with z hgm hg2 hzH
    let x := pt.e.symm (fl.symm z)
    by_cases hxt : x ∈ tsupport pt.θ
    · have hxW₁ : x ∈ pt.W₁ := pt.hθ_supp_W₁ hxt
      have hxU : x ∈ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) := by
        dsimp only [x, fl]
        rw [coe_chartEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous, Set.mem_preimage,
          pt.e.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
        simp only [ContinuousMap.coe_mk]
        have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
        change pt.psiLoc z.snd < z.fst + pt.psiLoc z.snd
        linarith
      have hxΩ : x ∈ (Ω : Set _) :=
        mem_omega_of_mem_chartEpigraph_tsupport pt.hchart pt.hθ_supp_cyl hxU hxt
      obtain ⟨hv2, hsh2⟩ := hg2 hxW₁
      have hg2_inv : W1p.gradient q_m2 z =
          invShearGrad (_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient q x)) := by
        rw [← hsh2, invShearGrad_shearGrad]
      have hg2_norm : ‖W1p.gradient q_m2 z‖ ≤ (1 + η_s) * ‖W1p.gradient q x‖ := by
        rw [hg2_inv]
        calc ‖invShearGrad (_root_.gradient pt.psiLoc z.snd)
                (pt.e.linearIsometryEquiv (W1p.gradient q x))‖
            ≤ (1 + ‖_root_.gradient pt.psiLoc z.snd‖) *
                ‖pt.e.linearIsometryEquiv (W1p.gradient q x)‖ := norm_invShearGrad_le _ _
          _ ≤ (1 + η_s) * ‖W1p.gradient q x‖ := by
              rw [pt.e.linearIsometryEquiv.norm_map]
              exact mul_le_mul_of_nonneg_right (by linarith [pt.hslope z.snd]) (norm_nonneg _)
      have htot : ‖W1p.gradient q_m z‖ ≤
          (1 + η_s) * (|pt.θ x| * ‖W1p.gradient q x‖) + M_fl * |W1p.value q x| := by
        rw [hgm]
        calc ‖θ_fl z • W1p.gradient q_m2 z + W1p.value q_m2 z • _root_.gradient θ_fl z‖
            ≤ ‖θ_fl z • W1p.gradient q_m2 z‖ + ‖W1p.value q_m2 z • _root_.gradient θ_fl z‖ :=
              norm_add_le _ _
          _ = |θ_fl z| * ‖W1p.gradient q_m2 z‖ + |W1p.value q_m2 z| * ‖_root_.gradient θ_fl z‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |pt.θ x| * ((1 + η_s) * ‖W1p.gradient q x‖) + |W1p.value q x| * M_fl := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left hg2_norm (abs_nonneg _)
              · rw [hv2]
                exact mul_le_mul_of_nonneg_left (hgrad_fl z) (abs_nonneg _)
          _ = (1 + η_s) * (|pt.θ x| * ‖W1p.gradient q x‖) + M_fl * |W1p.value q x| := by ring
      have hsq_le := (pow_le_pow_left₀ (norm_nonneg _) htot 2).trans (sq_add_le_mul_eta hη_s)
      rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      calc ‖W1p.gradient q_m z‖ ^ 2
          ≤ (1 + η_s) * ((1 + η_s) * (|pt.θ x| * ‖W1p.gradient q x‖)) ^ 2 +
              (1 + η_s⁻¹) * (M_fl * |W1p.value q x|) ^ 2 := hsq_le
        _ = (1 + η_s) ^ 3 * (pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) +
              C_pt * |W1p.value q x| ^ 2 := by
            dsimp only [C_pt]
            rw [mul_pow, mul_pow, sq_abs]
            ring
    · have hz_not_ts : z ∉ tsupport θ_fl := by
        intro hts
        have hsub : tsupport θ_fl ⊆ (fl.symm.trans pt.e.symm.toHomeomorph) ⁻¹' tsupport pt.θ :=
          tsupport_comp_subset_preimage pt.θ (pt.e.symm.continuous.comp fl.symm.continuous)
        exact hxt (hsub hts)
      have hθ_fl_0 : θ_fl z = 0 := image_eq_zero_of_notMem_tsupport hz_not_ts
      have hgrad_θ_0 : _root_.gradient θ_fl z = 0 := by
        have hnhds : θ_fl =ᶠ[𝓝 z] Function.const _ (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.1 hz_not_ts
        rw [hnhds.gradient_eq, gradient_const]
      have h0 : W1p.gradient q_m z = 0 := by
        rw [hgm, hθ_fl_0, hgrad_θ_0, zero_smul, smul_zero, add_zero]
      rw [h0, norm_zero, zero_pow two_ne_zero]
      have hnn1 : 0 ≤ (1 + η_s) ^ 3 *
          (Ω : Set _).indicator (fun x ↦ pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) x := by
        by_cases hxΩ : x ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ]; positivity
        · rw [indicator_of_notMem hxΩ, mul_zero]
      have hnn2 : 0 ≤ C_pt * (Ω : Set _).indicator (fun x ↦ |W1p.value q x| ^ 2) x := by
        by_cases hxΩ : x ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ]; positivity
        · rw [indicator_of_notMem hxΩ, mul_zero]
      exact add_nonneg hnn1 hnn2
  have hF₁_zero : ∀ᵐ x ∂μΩ,
      x ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) →
        pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2 = 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ hxU
    have hx_not_ts : x ∉ tsupport pt.θ := fun hm ↦
      hxU (inter_tsupport_subset_chartEpigraph pt.hchart pt.hθ_supp_cyl ⟨hxΩ, hm⟩)
    rw [image_eq_zero_of_notMem_tsupport hx_not_ts, zero_pow two_ne_zero, zero_mul]
  have hpb₁ : (∫ z in (H : Set _), (Ω : Set _).indicator
        (fun x ↦ pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) (pt.e.symm (fl.symm z))) =
      ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2 :=
    (setIntegral_omega_eq_halfSpace_of_chart pt.hchart hF₁_zero).symm
  have hpb₂_le : (∫ z in (H : Set _),
        (Ω : Set _).indicator (fun x ↦ |W1p.value q x| ^ 2) (pt.e.symm (fl.symm z))) ≤
      ‖W1p.value q‖ ^ 2 := by
    let U_chart := chartEpigraph pt.e pt.hchart.lipschitzWith.continuous
    have hF₂_zero : ∀ᵐ x ∂μΩ, x ∉ (U_chart : Set _) →
        (U_chart : Set _).indicator (fun y ↦ |W1p.value q y| ^ 2) x = 0 := by
      filter_upwards with x hxU
      exact indicator_of_notMem hxU _
    have hle_ind : (∫ z in (H : Set _),
          (Ω : Set _).indicator (fun x ↦ |W1p.value q x| ^ 2) (pt.e.symm (fl.symm z))) =
        ∫ z in (H : Set _),
          (Ω : Set _).indicator
            (fun x ↦ (U_chart : Set _).indicator (fun y ↦ |W1p.value q y| ^ 2) x)
            (pt.e.symm (fl.symm z)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with z hzH
      let x := pt.e.symm (fl.symm z)
      have hxU : x ∈ (U_chart : Set _) := by
        dsimp only [U_chart, x, fl]
        rw [coe_chartEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous, Set.mem_preimage,
          pt.e.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
        simp only [ContinuousMap.coe_mk]
        have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
        change pt.psiLoc z.snd < z.fst + pt.psiLoc z.snd
        linarith
      by_cases hxΩ : x ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, indicator_of_mem hxU]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
    rw [hle_ind, ← setIntegral_omega_eq_halfSpace_of_chart pt.hchart hF₂_zero,
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.value q)]
    refine setIntegral_mono_on ?_ ((Lp.memLp (W1p.value q)).norm.integrable_sq.congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs]))
      Ω.isOpen.measurableSet fun x _ ↦ ?_
    · exact ((Lp.memLp (W1p.value q)).norm.integrable_sq.congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])).indicator
        U_chart.isOpen.measurableSet
    · by_cases hxU : x ∈ (U_chart : Set _)
      · rw [indicator_of_mem hxU, Real.norm_eq_abs]
      · rw [indicator_of_notMem hxU]; positivity
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace pt.hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving pt.e.symm
      (volume.restrict (normalEpigraph ⟨pt.psiLoc, pt.hchart.lipschitzWith.continuous⟩ : Set _))
      (volume.restrict (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _)) :=
    (coe_normalEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous) ▸
      pt.e.symm.measurePreserving.restrict_preimage
        (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous).isOpen.measurableSet
  have hmp := hmp_g.comp hmp_fl
  have hme : MeasurableEmbedding (fun z ↦ pt.e.symm (fl.symm z)) :=
    pt.e.symm.toHomeomorph.measurableEmbedding.comp fl.symm.measurableEmbedding
  have hint1 : Integrable (fun z ↦ (Ω : Set _).indicator
        (fun x ↦ pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) (pt.e.symm (fl.symm z))) μH := by
    have hint_Ω : Integrable (fun x ↦ pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) μΩ := by
      refine ((Lp.memLp (W1p.gradient q)).norm.integrable_sq.const_mul (pt.mTheta ^ 2)).mono'
        ((pt.hθ_cd.continuous.pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
      filter_upwards with x
      have hb := pow_le_pow_left₀ (abs_nonneg (pt.θ x)) (pt.hθ_bd x) 2
      rw [sq_abs] at hb
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    exact (hmp.integrable_comp_emb hme).2
      ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hint_Ω).restrict
  have hint2 : Integrable (fun z ↦ (Ω : Set _).indicator
        (fun x ↦ |W1p.value q x| ^ 2) (pt.e.symm (fl.symm z))) μH := by
    have hint_Ω : Integrable (fun x ↦ |W1p.value q x| ^ 2) μΩ :=
      (Lp.memLp (W1p.value q)).norm.integrable_sq.congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
    exact (hmp.integrable_comp_emb hme).2
      ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hint_Ω).restrict
  have hint_rhs1 := hint1.const_mul ((1 + η_s) ^ 3)
  have hint_rhs2 := hint2.const_mul C_pt
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient q_m)]
  have hmono := integral_mono_ae (Lp.memLp (W1p.gradient q_m)).norm.integrable_sq
    (hint_rhs1.add hint_rhs2) hpt_sq
  have hadd := integral_add hint_rhs1 hint_rhs2
  rw [integral_const_mul, integral_const_mul, hpb₁] at hadd
  calc (∫ z in (H : Set _), ‖W1p.gradient q_m z‖ ^ 2)
      ≤ (∫ z in (H : Set _),
          ((1 + η_s) ^ 3 * (Ω : Set _).indicator
            (fun x ↦ pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) (pt.e.symm (fl.symm z)) +
            C_pt * (Ω : Set _).indicator (fun x ↦ |W1p.value q x| ^ 2)
              (pt.e.symm (fl.symm z)))) := hmono
    _ = (1 + η_s) ^ 3 * (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) +
          C_pt * (∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ |W1p.value q x| ^ 2)
            (pt.e.symm (fl.symm z))) := hadd
    _ ≤ (1 + η_s) ^ 3 * (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) +
          C_pt * ‖W1p.value q‖ ^ 2 := by
        have hC_nn : 0 ≤ C_pt := by positivity
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpb₂_le hC_nn)

/-- Localized `L²` value, gradient, and weighted-projection bounds on a single small-slope chart
patch `pt` for any `q ∈ W^{1,2}(Ω)` and `1 ≤ R`. -/
theorem chart_pressure_gradient_L2_bound {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω) :
    ∃ (M_fl C_pt : ℝ), 0 ≤ M_fl ∧ 0 ≤ C_pt ∧
      ∀ (R : ℝ), 1 ≤ R → ∀ (q : W1p volume Ω 2),
        let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
        let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
        let θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
          fun z ↦ pt.θ (pt.e.symm (fl.symm z))
        let q_m := chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
          pt.hθ_supp_cyl q
        (∀ z, ‖_root_.gradient θ_fl z‖ ≤ M_fl) ∧
        ‖W1p.value q_m‖ ^ 2 ≤
          (∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value q x| ^ 2) ∧
        ‖W1p.gradient q_m‖ ^ 2 ≤
          (1 + η_s) ^ 3 * (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) +
            C_pt * ‖W1p.value q‖ ^ 2 ∧
        ∃ q₀ q_m_perp : W1p volume H 2,
          q₀ ∈ w1p0Submodule volume H 2 ∧
          q_m = q₀ + q_m_perp ∧
          (∀ ψ ∈ w1p0Submodule volume H 2,
            R ^ 2 * ⟪W1p.value q_m_perp, W1p.value ψ⟫_ℝ +
              ⟪W1p.gradient q_m_perp, W1p.gradient ψ⟫_ℝ = 0) ∧
          R ^ 2 * ‖W1p.value q_m_perp‖ ^ 2 + ‖W1p.gradient q_m_perp‖ ^ 2 ≤
            R ^ 2 * ‖W1p.value q_m‖ ^ 2 + ‖W1p.gradient q_m‖ ^ 2 ∧
          ∫ z in (H : Set _), ‖(W1p.gradient q_m_perp z).snd‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖W1p.gradient q_m_perp‖ ^ 2 := by
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
    fun z ↦ pt.θ (pt.e.symm (fl.symm z))
  have hψ_cd2 : ContDiff ℝ ((k - 2) + 2 : ℕ) pt.psiLoc :=
    pt.hψ_cd.of_le (by exact_mod_cast (show (k - 2) + 2 ≤ k by omega))
  have hθ_fl_1 : IsBoundedContDiff 1 θ_fl :=
    (isBoundedContDiff_chartCutoff hψ_cd2 pt.hθ_cd pt.hθ_supp_cyl).1.of_le (by omega)
  let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  choose M_c hM_c using fun o : Option (Fin (d - 1)) ↦ (hθ_fl_1.deriv (e_H o)).bounded
  let M_fl : ℝ := ∑ o : Option (Fin (d - 1)), max (M_c o) 0
  have hM_fl : 0 ≤ M_fl := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hgrad_fl : ∀ z, ‖_root_.gradient θ_fl z‖ ≤ M_fl := fun z ↦ by
    have hrep : _root_.gradient θ_fl z =
        ∑ o : Option (Fin (d - 1)), ⟪e_H o, _root_.gradient θ_fl z⟫_ℝ • e_H o := by
      simpa only [OrthonormalBasis.repr_apply_apply] using
        (e_H.sum_repr' (_root_.gradient θ_fl z)).symm
    rw [hrep]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, e_H.orthonormal.1 o, mul_one, real_inner_comm,
      inner_gradient_left]
    exact (hM_c o z).trans (le_max_left _ _)
  refine ⟨M_fl, (1 + η_s⁻¹) * M_fl ^ 2, hM_fl, by positivity, fun R hR q ↦ ?_⟩
  exact ⟨hgrad_fl, chart_pressure_value_sq_le pt q,
    chart_pressure_gradient_sq_le hk hη_s pt hgrad_fl q,
    exists_weighted_orthogonal_decomp_halfSpace hR _⟩

end SingleChartCommutator

/-! ### Section 3: Second-Order Chart Lift and Shear Gradient Commutator Helpers -/

section SecondOrderShearLift

private lemma chartForwardLocalizeL_theta_eq_smul_eta2 {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (hθ_fl_1 : IsBoundedContDiff 1
      (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))))
    (w : W1p volume Ω 2) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl w =
      w1pBoundedSMulL (Ω := H) hθ_fl_1
        (chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
          pt.hη₂_supp w) := by
  intro H
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_chartForwardLocalizeL_ae pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd
      pt.hθ_grad pt.hθ_supp_cyl w,
    value_w1pBoundedSMulL_ae (Ω := H) hθ_fl_1
      (chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
        pt.hη₂_supp w),
    value_chartForwardLocalizeL_ae pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
      pt.hη₂_supp w] with z h1 h2 h3
  rw [h1, h2, h3]
  let x := pt.e.symm (fl.symm z)
  change (Ω : Set _).indicator (fun y ↦ pt.θ y * W1p.value w y) x =
    pt.θ x * (Ω : Set _).indicator (fun y ↦ pt.η₂ y * W1p.value w y) x
  by_cases hxΩ : x ∈ (Ω : Set _)
  · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
    by_cases hxt : x ∈ tsupport pt.θ
    · rw [pt.hη₂_one x (pt.hθ_supp_W₁ hxt), one_mul]
    · have h0 : pt.θ x = 0 := image_eq_zero_of_notMem_tsupport hxt
      rw [h0, zero_mul, zero_mul]
  · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, mul_zero]

/-- Chart-localization compatibility for `Wkp.firstOrder 1` on a boundary patch. -/
theorem firstOrder_one_eq_chartForwardLocalizeL_patch {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (v : Wkp volume Ω 2 2)
    (v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hv_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 v_fl z =
        (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
          (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) :
    Wkp.firstOrder 1 v_fl =
      chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp
        (Wkp.firstOrder 1 v) := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [hv_fl_ae, value_chartForwardLocalizeL_ae pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂
    pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp (Wkp.firstOrder 1 v)] with z h1 h2
  rw [Wkp.value_firstOrder, h1, h2, Wkp.value_firstOrder]

private lemma firstOrder_rotCompL_mem_w1p0 {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevHkVec Ω 2) (hu : ∀ i : Fin d, HasZeroDirichletTrace (u i))
    (α : Option (Fin (d - 1))) :
    Wkp.firstOrder 1 (rotCompL g α u) ∈ w1p0Submodule volume Ω 2 := by
  rw [rotCompL_sobolevHkVecCastLEL_one g 1 α u, rotCompL_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
  exact hasZeroDirichletTrace_iff.1 (hu i)

private lemma norm_gradient_firstOrder_rotCompL_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevHkVec Ω 2) (α : Option (Fin (d - 1))) :
    ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL g α u))‖ ≤
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by
  rw [rotCompL_sobolevHkVecCastLEL_one g 1 α u]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hin := inner_sobolevGradL_eq_rot g
    (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)
    (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)
  simp only [real_inner_self_eq_norm_sq] at hin
  rw [hin]
  cases α with
  | none =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  | some j =>
    have hterm : ‖W1p.gradient (rotCompL g (some j)
          (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u))‖ ^ 2 ≤
        ∑ k : Fin (d - 1), ‖W1p.gradient (rotCompL g (some k)
          (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u))‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦
        ‖W1p.gradient (rotCompL g (some k) (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u))‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hterm.trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma firstOrder_wkpBoundedSMulL_two_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 2 ψ) (v : Wkp volume Ω 2 2) :
    Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := Ω) 2 hψ v) =
      w1pBoundedSMulL (Ω := Ω) (hψ.of_le (Nat.le_succ 1)) (Wkp.firstOrder 1 v) := by
  refine W1p.ext_value (Lp.ext ?_)
  have hv1 := value_wkpBoundedSMulL_ae (Ω := Ω) 2 hψ v
  have hv2 := value_w1pBoundedSMulL_ae (Ω := Ω) (hψ.of_le (Nat.le_succ 1)) (Wkp.firstOrder 1 v)
  filter_upwards [hv1, hv2] with z h1 h2
  rw [Wkp.value_firstOrder]
  change (Wkp.value 2 (wkpBoundedSMulL (Ω := Ω) 2 hψ v) : F → ℝ) z = _
  rw [h1, h2, Wkp.value_firstOrder]

private lemma exists_patch_lift_wkp2 {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω 2 2,
        ∃ u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2,
          ‖u_fl‖ ≤ C * ‖u‖ ∧
          ∀ᵐ z ∂volume.restrict
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
            Wkp.value 2 u_fl z =
              (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 u x)
                (pt.e.symm
                  ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) := by
  have hψ_cd2 : ContDiff ℝ (0 + 2 : ℕ) pt.psiLoc :=
    pt.hψ_cd.of_le (by exact_mod_cast hk)
  have hψ_bd2 : ∀ m, 1 ≤ m → m ≤ 0 + 2 → ∀ y, ‖iteratedFDeriv ℝ m pt.psiLoc y‖ ≤ pt.lFl :=
    fun m hm1 hm2 y ↦ pt.hψ_bd m hm1 (hm2.trans hk) y
  exact exists_chart_forward_lift_wkp (d := d) (k := 0) (m := 2) (by omega)
    (Ω := Ω) (K := pt.K) (L_fl := pt.lFl) pt.hL_fl
    (g_chart := pt.e) (ψ_loc := pt.psiLoc) (a_c := pt.hc) (δ := pt.rc)
    hψ_cd2 hψ_bd2 pt.hchart pt.η₂ pt.hη₂_cd pt.hη₂_supp

private lemma patch_u_fl_and_firstOrder_bounds_for_u {d k : ℕ} {η_s : ℝ}
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (pt : SmallSlopeChartPatch d k η_s Ω)
    (hθ_fl_2 : IsBoundedContDiff 2 (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))))
    {C_p0 : ℝ} (hC_p0 : 0 < C_p0)
    (hp0 : ∀ w ∈ w1p0Submodule volume Ω 2, ‖W1p.value w‖ ≤ C_p0 * ‖W1p.gradient w‖)
    {C_lift : ℝ}
    (hex_lift : ∀ v : Wkp volume Ω 2 2,
      ∃ v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2,
        ‖v_fl‖ ≤ C_lift * ‖v‖ ∧
        ∀ᵐ z ∂volume.restrict
          (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
          Wkp.value 2 v_fl z =
            (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
              (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (u : SobolevHkVec Ω 2) (hu_dir : ∀ i : Fin d, HasZeroDirichletTrace (u i)) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let hθ_fl_1 := hθ_fl_2.of_le (Nat.le_succ 1)
    let L_η₂ := chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
      pt.hη₂_supp
    let M_θ := w1pBoundedSMulL (Ω := H) hθ_fl_1
    let C₁ : ℝ := (1 + ‖M_θ‖) * (‖L_η₂‖ * (C_p0 + 1))
    ∃ u_fl : Option (Fin (d - 1)) → Wkp volume H 2 2,
      (∀ α : Option (Fin (d - 1)),
        ∀ᵐ z ∂volume.restrict (H : Set _),
          Wkp.value 2 (u_fl α) z =
            (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e α u) x)
              (pt.e.symm (fl.symm z))) ∧
      (∀ α : Option (Fin (d - 1)),
        Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α)) ∈
          w1p0Submodule volume H 2) ∧
      (∀ α : Option (Fin (d - 1)),
        ‖Wkp.firstOrder 1 (u_fl α)‖ ≤
          C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) ∧
      (∀ α : Option (Fin (d - 1)),
        ‖Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α))‖ ≤
          C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) := by
  intro H fl hθ_fl_1 L_η₂ M_θ C₁
  choose u_fl _ hu_fl_ae using fun α : Option (Fin (d - 1)) ↦ hex_lift (rotCompL pt.e α u)
  have hrot_dir : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder 1 (rotCompL pt.e α u) ∈ w1p0Submodule volume Ω 2 := fun α ↦
    firstOrder_rotCompL_mem_w1p0 pt.e u hu_dir α
  have hfo_eq : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder 1 (u_fl α) = L_η₂ (Wkp.firstOrder 1 (rotCompL pt.e α u)) := fun α ↦
    firstOrder_one_eq_chartForwardLocalizeL_patch pt (rotCompL pt.e α u) (u_fl α) (hu_fl_ae α)
  have hũ_eq : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α)) =
        M_θ (Wkp.firstOrder 1 (u_fl α)) := fun α ↦
    firstOrder_wkpBoundedSMulL_two_eq hθ_fl_2 (u_fl α)
  have hũ_mem : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α)) ∈
        w1p0Submodule volume H 2 := fun α ↦ by
    have heq_loc :
        Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α)) =
          chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
            pt.hθ_supp_cyl (Wkp.firstOrder 1 (rotCompL pt.e α u)) :=
      (hũ_eq α).trans ((congrArg M_θ (hfo_eq α)).trans
        (chartForwardLocalizeL_theta_eq_smul_eta2 pt hθ_fl_1
          (Wkp.firstOrder 1 (rotCompL pt.e α u))).symm)
    exact heq_loc.symm ▸
      chartForwardLocalizeL_mem_w1p0Submodule_of_mem_w1p0 hd hLip pt (hrot_dir α)
  have hbd_fl : ∀ α : Option (Fin (d - 1)),
      ‖Wkp.firstOrder 1 (u_fl α)‖ ≤
        ‖L_η₂‖ * (C_p0 + 1) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ :=
    fun α ↦ by
    have hp : ‖Wkp.firstOrder 1 (rotCompL pt.e α u)‖ ≤
        (C_p0 + 1) * ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ := by
      calc ‖Wkp.firstOrder 1 (rotCompL pt.e α u)‖
          ≤ ‖W1p.value (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ +
              ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ :=
            W1p.norm_le_norm_value_add_norm_gradient _
        _ ≤ C_p0 * ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ +
              ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ := by
            gcongr; exact hp0 _ (hrot_dir α)
        _ = (C_p0 + 1) * ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ := by ring
    calc ‖Wkp.firstOrder 1 (u_fl α)‖
        = ‖L_η₂ (Wkp.firstOrder 1 (rotCompL pt.e α u))‖ := congrArg norm (hfo_eq α)
      _ ≤ ‖L_η₂‖ * ‖Wkp.firstOrder 1 (rotCompL pt.e α u)‖ := L_η₂.le_opNorm _
      _ ≤ ‖L_η₂‖ * ((C_p0 + 1) * ‖W1p.gradient (Wkp.firstOrder 1 (rotCompL pt.e α u))‖) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ ‖L_η₂‖ * ((C_p0 + 1) *
            ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) := by
          gcongr; exact norm_gradient_firstOrder_rotCompL_le pt.e u α
      _ = ‖L_η₂‖ * (C_p0 + 1) *
            ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by ring
  have hM_nn : 0 ≤ ‖M_θ‖ := norm_nonneg _
  have hL_nn : 0 ≤ ‖L_η₂‖ := norm_nonneg _
  have hbc : 0 ≤ ‖L_η₂‖ * (C_p0 + 1) := mul_nonneg hL_nn (by linarith)
  have hle1 : ‖L_η₂‖ * (C_p0 + 1) ≤ C₁ :=
    le_mul_of_one_le_left hbc (by linarith)
  have hle2 : ‖M_θ‖ * (‖L_η₂‖ * (C_p0 + 1)) ≤ C₁ :=
    mul_le_mul_of_nonneg_right (by linarith) hbc
  refine ⟨u_fl, hu_fl_ae, hũ_mem, fun α ↦ ?_, fun α ↦ ?_⟩
  · exact (hbd_fl α).trans (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
  · refine (congrArg norm (hũ_eq α)).trans_le ?_
    calc ‖M_θ (Wkp.firstOrder 1 (u_fl α))‖
        ≤ ‖M_θ‖ * ‖Wkp.firstOrder 1 (u_fl α)‖ := M_θ.le_opNorm _
      _ ≤ ‖M_θ‖ * (‖L_η₂‖ * (C_p0 + 1) *
            ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) :=
          mul_le_mul_of_nonneg_left (hbd_fl α) hM_nn
      _ = (‖M_θ‖ * (‖L_η₂‖ * (C_p0 + 1))) *
            ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by ring
      _ ≤ C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ :=
          mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)

/-- Second-order chart lift on a `SmallSlopeChartPatch` (`2 ≤ k`): for any `u ∈ H² ∩ H¹₀(Ω)`,
lifting the rotated components `rotCompL pt.e α u` to `H` via `pt.η₂` and multiplying by `θ_fl`
preserves zero Dirichlet trace on `H` and bounds the `W^{1,2}(H)` norms of both `u_fl` and `ũ` by
a constant depending only on `(pt, Ω)` times `‖sobolevGradL u₁‖`. -/
theorem exists_patch_u_fl_and_firstOrder_bounds {d k : ℕ} {η_s : ℝ} {γ : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (u : SobolevHkVec Ω 2), (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
        ∃ u_fl : Option (Fin (d - 1)) → Wkp volume H 2 2,
          (∀ α : Option (Fin (d - 1)),
            ∀ᵐ z ∂volume.restrict (H : Set _),
              Wkp.value 2 (u_fl α) z =
                (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e α u) x)
                  (pt.e.symm (fl.symm z))) ∧
          (∀ α : Option (Fin (d - 1)),
            Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α)) ∈
              w1p0Submodule volume H 2) ∧
          (∀ α : Option (Fin (d - 1)),
            ‖Wkp.firstOrder 1 (u_fl α)‖ ≤
              C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) ∧
          (∀ α : Option (Fin (d - 1)),
            ‖Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl α))‖ ≤
              C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) := by
  subst hθ_fl_eq
  refine (PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_poincare_w1p0
    (hΩ.isC11Domain hk) (p := 2)).elim fun C_p0 ⟨hC_p0, hp0⟩ ↦ ?_
  refine (exists_patch_lift_wkp2 hk pt).elim fun _ ⟨_, hex_lift⟩ ↦ ?_
  exact ⟨_, by positivity, fun u hu_dir ↦
    patch_u_fl_and_firstOrder_bounds_for_u hd hΩ.isBoundedLipschitzDomain pt hθ_fl_2 hC_p0 hp0
      hex_lift u hu_dir⟩

end SecondOrderShearLift

end TauCeti.PDE
