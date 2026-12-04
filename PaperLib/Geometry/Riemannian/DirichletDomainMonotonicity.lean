/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedEigenbasis

import PaperLib.Geometry.Riemannian.DirichletEigenbasis
import PaperLib.Geometry.Riemannian.EllipsoidGeometry
import PaperLib.Geometry.Riemannian.OrientationCoverEigenbasis
import PaperLib.Geometry.Sphere.Cap
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Sphere.Connected
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dirichlet Domain Monotonicity, Weyl Counting Comparisons, and Sharpness

This module defines the non-strict and strict Weyl Dirichlet eigenvalue counting functions on open
subsets `Ω : TopologicalSpace.Opens M` of smooth Riemannian manifolds `(M, g)`, proves
Courant–Fischer nonemptiness on arbitrary nonempty open subsets in positive dimension, establishes
domain monotonicity of Dirichlet eigenvalues and Dirichlet Weyl counting functions, compares
Dirichlet counting functions against closed-manifold Laplace–Beltrami counting functions, proves
failure of Poincaré coercivity on the full compact manifold `Ω = ⊤`, and verifies non-vacuity and
sharpness witnesses on `UnitSphereTwo` and `(0, 1) ⊆ ℝ` under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Riemannian.dirichletEigenvalueCounting`: non-strict Weyl Dirichlet counting
  function `N_Ω(Λ) = #{k : ℕ | λ_k(Ω) ≤ Λ}`.
* `PaperLib.Geometry.Riemannian.dirichletEigenvalueStrictCounting`: strict Weyl Dirichlet counting
  function `N_Ω^{<}(Λ) = #{k : ℕ | λ_k(Ω) < Λ}`.

## Main results

* `PaperLib.Geometry.Riemannian.courantFischerSet_dirichlet_nonempty`: Courant–Fischer
  nonemptiness on nonempty open subsets in positive dimension.
* `PaperLib.Geometry.Riemannian.dirichletEigenvalue_le_of_le_of_nonempty`: domain monotonicity
  `λ_k(Ω₂) ≤ λ_k(Ω₁)` for nonempty `Ω₁ ≤ Ω₂`.
* `PaperLib.Geometry.Riemannian.dirichletEigenvalueCounting_mono`,
  `PaperLib.Geometry.Riemannian.dirichletEigenvalueStrictCounting_mono`: domain monotonicity of
  Dirichlet Weyl counting functions on proper subdomains of closed connected manifolds.
* `PaperLib.Geometry.Riemannian.dirichletEigenvalueCounting_le_laplaceEigenvalueCounting`:
  closed-manifold vs. Dirichlet Weyl counting comparison `N_Ω(Λ) ≤ N_M(Λ)` and
  `N_Ω^{<}(Λ) ≤ N_M^{<}(Λ)`.
* `PaperLib.Geometry.Riemannian.not_exists_poincare_top`: failure of Poincaré coercivity on `Ω = ⊤`
  for every nonempty compact smooth Riemannian manifold.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics, Vol. I*, Interscience Publishers,
  New York, 1953, Chapter VI, §§1–2, ISBN 0-471-50447-5.
* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics 115, Academic
  Press, Orlando, FL, 1984, Chapter I, §§3–5, ISBN 0-12-170640-0.

## Tags

Dirichlet eigenvalues, Weyl counting function, Courant-Fischer, domain monotonicity, Poincare
inequality
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

namespace PaperLib.Geometry.Riemannian

/-! ### Section 1: Dirichlet Weyl Counting Functions -/

section CountingDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Non-strict Weyl Dirichlet counting function** `N_Ω(Λ) = #{k : ℕ | λ_k(Ω) ≤ Λ}` on an
open subset `Ω : Opens M`. -/
def dirichletEigenvalueCounting (Ω : Opens M) (Λ : ℝ) : ℕ :=
  eigenvalueCounting (dirichletEigenvalue I Ω) Λ

/-- Cardinality characterization of `dirichletEigenvalueCounting`. -/
theorem dirichletEigenvalueCounting_def (Ω : Opens M) (Λ : ℝ) :
    dirichletEigenvalueCounting I Ω Λ =
      Nat.card {k : ℕ | dirichletEigenvalue I Ω k ≤ Λ} := by
  change eigenvalueCounting (dirichletEigenvalue I Ω) Λ = _
  rw [eigenvalueCounting_def]

/-- **Strict Weyl Dirichlet counting function** `N_Ω^{<}(Λ) = #{k : ℕ | λ_k(Ω) < Λ}` on an
open subset `Ω : Opens M`. -/
def dirichletEigenvalueStrictCounting (Ω : Opens M) (Λ : ℝ) : ℕ :=
  eigenvalueStrictCounting (dirichletEigenvalue I Ω) Λ

/-- Cardinality characterization of `dirichletEigenvalueStrictCounting`. -/
theorem dirichletEigenvalueStrictCounting_def (Ω : Opens M) (Λ : ℝ) :
    dirichletEigenvalueStrictCounting I Ω Λ =
      Nat.card {k : ℕ | dirichletEigenvalue I Ω k < Λ} := by
  change eigenvalueStrictCounting (dirichletEigenvalue I Ω) Λ = _
  rw [eigenvalueStrictCounting_def]

variable {I}

/-- Monotonicity of `dirichletEigenvalueCounting` in the cutoff `Λ` when the upper sublevel set is
finite. -/
@[gcongr]
theorem dirichletEigenvalueCounting_le_of_le {Ω : Opens M} {Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≤ Λ₂)
    (hfin : {k : ℕ | dirichletEigenvalue I Ω k ≤ Λ₂}.Finite) :
    dirichletEigenvalueCounting I Ω Λ₁ ≤ dirichletEigenvalueCounting I Ω Λ₂ := by
  rw [dirichletEigenvalueCounting_def, dirichletEigenvalueCounting_def]
  exact Nat.card_mono hfin fun _ hk ↦ mem_ofPred_eq.mpr (le_trans (mem_ofPred_eq.mp hk) hΛ)

/-- Monotonicity of `dirichletEigenvalueStrictCounting` in the cutoff `Λ` when the upper sublevel
set is finite. -/
@[gcongr]
theorem dirichletEigenvalueStrictCounting_le_of_le {Ω : Opens M} {Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≤ Λ₂)
    (hfin : {k : ℕ | dirichletEigenvalue I Ω k < Λ₂}.Finite) :
    dirichletEigenvalueStrictCounting I Ω Λ₁ ≤ dirichletEigenvalueStrictCounting I Ω Λ₂ := by
  rw [dirichletEigenvalueStrictCounting_def, dirichletEigenvalueStrictCounting_def]
  exact Nat.card_mono hfin fun _ hk ↦
    mem_ofPred_eq.mpr (lt_of_lt_of_le (mem_ofPred_eq.mp hk) hΛ)

/-- Strict Dirichlet counting never exceeds non-strict Dirichlet counting when the non-strict
sublevel set is finite. -/
theorem dirichletEigenvalueStrictCounting_le_dirichletEigenvalueCounting {Ω : Opens M} {Λ : ℝ}
    (hfin : {k : ℕ | dirichletEigenvalue I Ω k ≤ Λ}.Finite) :
    dirichletEigenvalueStrictCounting I Ω Λ ≤ dirichletEigenvalueCounting I Ω Λ := by
  rw [dirichletEigenvalueStrictCounting_def, dirichletEigenvalueCounting_def]
  exact Nat.card_mono hfin fun _ hk ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hk))

end CountingDefs

/-! ### Section 2: Courant–Fischer Nonemptiness and Domain Monotonicity -/

section CourantFischerNonempty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On any nonempty open subset `Ω : Opens M` in positive dimension `0 < Module.finrank ℝ E`,
the `k`-th smooth Courant–Fischer set for the Dirichlet Laplacian is nonempty for every `k : ℕ`. -/
theorem courantFischerSet_dirichlet_nonempty
    (hdim : 0 < Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (k : ℕ) :
    ((dirichletBilinForm I Ω).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty := by
  classical
  -- Step 1: Choose a chart around `x₀ ∈ Ω` and construct `k + 1` disjointly centered bump balls.
  obtain ⟨x₀, hx₀⟩ := hne
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let e := extChartAt I x₀
  have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' (Ω : Set M)) :=
    (continuousOn_extChartAt_symm (I := I) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x₀) Ω.isOpen
  have hx₀_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' (Ω : Set M) :=
    ⟨mem_extChartAt_target x₀,
      by simpa only [mem_preimage, e.left_inv (mem_extChartAt_source x₀)] using hx₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open (e x₀) hx₀_mem
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := (‖v₀‖⁻¹) • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀
  let h : ℝ := r / ((k : ℝ) + 2)
  have hh_pos : 0 < h := div_pos hr_pos (by positivity)
  let c : Fin (k + 1) → E := fun i ↦ e x₀ + (((i.1 : ℝ) + 1 / 2) * h) • v
  let b : ∀ i : Fin (k + 1), ContDiffBump (c i) := fun _ ↦
    { rIn := h / 4, rOut := h / 3, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hsupp_sub : ∀ i, _root_.tsupport (b i) ⊆ e.target ∩ e.symm ⁻¹' (Ω : Set M) :=
    fun i z hz ↦ by
      rw [(b i).tsupport_eq, Metric.mem_closedBall] at hz
      have hci_dist : dist (c i) (e x₀) = ((i.1 : ℝ) + 1 / 2) * h := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg]
        positivity
      have hi_le : (i.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.2
      have hbd : dist z (e x₀) < r := by
        calc dist z (e x₀) ≤ dist z (c i) + dist (c i) (e x₀) := dist_triangle z (c i) (e x₀)
          _ ≤ h / 3 + ((i.1 : ℝ) + 1 / 2) * h := add_le_add hz hci_dist.le
          _ ≤ ((k : ℝ) + 5 / 6) * h := by nlinarith
          _ < ((k : ℝ) + 2) * h := by nlinarith
          _ = r := by dsimp [h]; field_simp
      exact hr_sub (Metric.mem_ball.mpr hbd)
  -- Step 2: Pull the chart bump functions back to `M` as `SmoothCompactSupport I Ω` test functions.
  let gf : Fin (k + 1) → M → ℝ := fun i x ↦ if x ∈ e.source then b i (e x) else 0
  have hclosed : ∀ i, IsClosed (e.symm '' _root_.tsupport (b i)) := fun i ↦
    ((b i).hasCompactSupport.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono fun _ hz ↦ (hsupp_sub i hz).1)).isClosed
  have hgf_smooth : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (gf i) := fun i x ↦ by
    by_cases hx : x ∈ e.source
    · refine ((b i).contDiff.comp_contMDiffAt
        (contMDiffAt_extChartAt' (I := I) (by simpa only [e, extChartAt_source] using hx))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
      simp only [gf, e, hz, ↓reduceIte, Function.comp_apply]
    · have hnot : x ∉ e.symm '' _root_.tsupport (b i) :=
        fun ⟨y, hy, hyx⟩ ↦ hx (hyx ▸ e.map_target (hsupp_sub i hy).1)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hclosed i).isOpen_compl.mem_nhds hnot] with z hz
      by_cases hzs : z ∈ e.source
      · have hnot_b : e z ∉ _root_.tsupport (b i) := fun hmem ↦ hz ⟨e z, hmem, e.left_inv hzs⟩
        simp [gf, hzs, image_eq_zero_of_notMem_tsupport hnot_b]
      · simp [gf, hzs]
  have hgf_supp_sub : ∀ i, Function.support (gf i) ⊆ e.symm '' _root_.tsupport (b i) := by
    intro i x hx
    rw [Function.mem_support] at hx
    by_cases hxs : x ∈ e.source
    · simp only [gf, hxs, ↓reduceIte] at hx
      exact ⟨e x, subset_tsupport _ hx, e.left_inv hxs⟩
    · simp [gf, hxs] at hx
  have hgf_comp : ∀ i, HasCompactSupport (gf i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      ((b i).hasCompactSupport.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono fun _ hz ↦ (hsupp_sub i hz).1))
      (hgf_supp_sub i)
  have hgf_tsupp : ∀ i, _root_.tsupport (gf i) ⊆ (Ω : Set M) := by
    intro i
    refine (closure_minimal (hgf_supp_sub i) (hclosed i)).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hsupp_sub i hz).2
  let g : Fin (k + 1) → SmoothCompactSupport I Ω := fun i ↦
    SmoothCompactSupport.mk ⟨gf i, hgf_smooth i⟩ (hgf_comp i) (hgf_tsupp i)
  -- Step 3: Prove linear independence by evaluating at the disjoint bump centers `e.symm (c j)`.
  have hci_tgt : ∀ i, c i ∈ e.target := fun i ↦
    (hsupp_sub i (by
      rw [(b i).tsupport_eq]
      exact Metric.mem_closedBall_self (by dsimp [b]; linarith))).1
  have hg_coe : ∀ i, ((g i : SmoothCompactSupport I Ω) : M → ℝ) = gf i :=
    fun _ ↦ SmoothCompactSupport.coe_mk _ _ _
  have hg_li : LinearIndependent ℝ g := by
    refine Fintype.linearIndependent_iff.mpr fun w hw j ↦ ?_
    let eval : SmoothCompactSupport I Ω →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u (e.symm (c j))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hval := congrArg eval hw
    rw [map_sum, map_zero, Finset.sum_eq_single j] at hval
    · rw [map_smul, smul_eq_mul] at hval
      have hdiag : eval (g j) = 1 := by
        change (g j) (e.symm (c j)) = 1
        rw [congrFun (hg_coe j)]
        dsimp only [gf]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (e.map_target (hci_tgt j)) h,
          e.right_inv (hci_tgt j)]
        exact (b j).one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; linarith))
      rwa [hdiag, mul_one] at hval
    · intro i _ hij
      rw [map_smul, smul_eq_mul]
      have hnot : c j ∉ _root_.tsupport (b i) := by
        rw [(b i).tsupport_eq, Metric.mem_closedBall]
        have hdiff : c j - c i = (((j.1 : ℝ) - (i.1 : ℝ)) * h) • v := by
          dsimp only [c]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
        have hdist : dist (c j) (c i) = |(j.1 : ℝ) - (i.1 : ℝ)| * h := by
          rw [dist_eq_norm, hdiff, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
            abs_mul, abs_of_pos hh_pos]
        have hne_val : (j.1 : ℝ) ≠ (i.1 : ℝ) := fun hEq ↦
          hij (Fin.ext (Nat.cast_injective hEq)).symm
        have habs_ge : 1 ≤ |(j.1 : ℝ) - (i.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : (j.1 : ℕ) + 1 ≤ i.1 := by exact_mod_cast hlt
            have h2 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast h1
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (i.1 : ℕ) + 1 ≤ j.1 := by exact_mod_cast hgt
            have h2 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h1
            rw [abs_of_pos (by linarith)]; linarith
        rw [hdist]; dsimp only [b]; nlinarith
      have hoff : eval (g i) = 0 := by
        change (g i) (e.symm (c j)) = 0
        rw [congrFun (hg_coe i)]
        dsimp only [gf]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (e.map_target (hci_tgt j)) h,
          e.right_inv (hci_tgt j)]
        exact image_eq_zero_of_notMem_tsupport hnot
      rw [hoff, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let W := Submodule.span ℝ (Set.range g)
  have hDim : Module.finrank ℝ W = k + 1 := by rw [finrank_span_eq_card hg_li, Fintype.card_fin]
  exact ⟨_, W, ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range g), hDim⟩, rfl⟩

end CourantFischerNonempty

section DomainMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For strictly negative cutoff `Λ < 0`, the non-strict Dirichlet counting function vanishes. -/
theorem dirichletEigenvalueCounting_eq_zero_of_neg {Ω : Opens M} {Λ : ℝ} (hΛ : Λ < 0) :
    dirichletEigenvalueCounting I Ω Λ = 0 := by
  rw [dirichletEigenvalueCounting_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨k, hk⟩ ↦ absurd (hk.trans_lt hΛ) (dirichletEigenvalue_nonneg k).not_gt⟩

/-- For nonpositive cutoff `Λ ≤ 0`, the strict Dirichlet counting function vanishes. -/
theorem dirichletEigenvalueStrictCounting_eq_zero_of_nonpos {Ω : Opens M} {Λ : ℝ} (hΛ : Λ ≤ 0) :
    dirichletEigenvalueStrictCounting I Ω Λ = 0 := by
  rw [dirichletEigenvalueStrictCounting_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨k, hk⟩ ↦ absurd (lt_of_lt_of_le hk hΛ) (dirichletEigenvalue_nonneg k).not_gt⟩

/-- At cutoff `0`, the strict Dirichlet counting function vanishes. -/
@[simp]
theorem dirichletEigenvalueStrictCounting_zero (Ω : Opens M) :
    dirichletEigenvalueStrictCounting I Ω 0 = 0 :=
  dirichletEigenvalueStrictCounting_eq_zero_of_nonpos le_rfl

/-- **Domain monotonicity of Dirichlet eigenvalues**: if `Ω₁ ≤ Ω₂` are open subsets of a
boundaryless Hausdorff smooth Riemannian manifold of positive dimension with
`(Ω₁ : Set M).Nonempty`, then `dirichletEigenvalue I Ω₂ k ≤ dirichletEigenvalue I Ω₁ k` for all
`k : ℕ`. -/
@[gcongr]
theorem dirichletEigenvalue_le_of_le_of_nonempty
    (hdim : 0 < Module.finrank ℝ E) {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hne₁ : (Ω₁ : Set M).Nonempty) (k : ℕ) :
    dirichletEigenvalue I Ω₂ k ≤ dirichletEigenvalue I Ω₁ k :=
  dirichletEigenvalue_le_of_le h (courantFischerSet_dirichlet_nonempty hdim Ω₁ hne₁ k)

end DomainMonotonicity

/-! ### Section 3: Weyl Counting Comparisons and Compact-Manifold Sharpness -/

section CompactComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Sublevel finiteness `{k : ℕ | dirichletEigenvalue I Ω k ≤ Λ}.Finite` on a proper open domain
of a compact connected boundaryless smooth Riemannian manifold in positive dimension. -/
theorem finite_setOf_dirichletEigenvalue_le [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) {Ω : Opens M} (hne : (Ω : Set M).Nonempty)
    (hΩ : 0 < riemannianVolume I M (Ω : Set M)ᶜ) (Λ : ℝ) :
    {k : ℕ | dirichletEigenvalue I Ω k ≤ Λ}.Finite := by
  obtain ⟨_, _, _, _, htend, _, _⟩ := exists_hilbertBasis_dirichlet (I := I) hdim Ω hne hΩ
  exact finite_setOf_le_of_tendsto_atTop htend Λ

/-- Strict sublevel finiteness `{k : ℕ | dirichletEigenvalue I Ω k < Λ}.Finite` on a proper open
domain of a compact connected boundaryless smooth Riemannian manifold in positive dimension. -/
theorem finite_setOf_dirichletEigenvalue_lt [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) {Ω : Opens M} (hne : (Ω : Set M).Nonempty)
    (hΩ : 0 < riemannianVolume I M (Ω : Set M)ᶜ) (Λ : ℝ) :
    {k : ℕ | dirichletEigenvalue I Ω k < Λ}.Finite := by
  obtain ⟨_, _, _, _, htend, _, _⟩ := exists_hilbertBasis_dirichlet (I := I) hdim Ω hne hΩ
  exact finite_setOf_lt_of_tendsto_atTop htend Λ

/-- **Domain monotonicity of Dirichlet Weyl counting functions**: on a compact connected
boundaryless Hausdorff smooth Riemannian manifold `(M, g)` of positive dimension, if `Ω₁ ≤ Ω₂`
are nonempty open subsets with `0 < riemannianVolume I M (Ω₂ : Set M)ᶜ` (in particular, if
`closure (Ω₂ : Set M) ≠ Set.univ`), then `N_{Ω₁}(Λ) ≤ N_{Ω₂}(Λ)` for every `Λ : ℝ`. -/
@[gcongr]
theorem dirichletEigenvalueCounting_mono [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hne₁ : (Ω₁ : Set M).Nonempty) (hΩ₂ : 0 < riemannianVolume I M (Ω₂ : Set M)ᶜ) (Λ : ℝ) :
    dirichletEigenvalueCounting I Ω₁ Λ ≤ dirichletEigenvalueCounting I Ω₂ Λ := by
  rw [dirichletEigenvalueCounting_def, dirichletEigenvalueCounting_def,
    ← eigenvalueCounting_def, ← eigenvalueCounting_def]
  exact eigenvalueCounting_le_of_pointwise_le
    (fun k ↦ dirichletEigenvalue_le_of_le_of_nonempty (I := I) hdim h hne₁ k)
    (finite_setOf_dirichletEigenvalue_le hdim (hne₁.mono h) hΩ₂ Λ)

/-- Strict-inequality version of `dirichletEigenvalueCounting_mono`. -/
@[gcongr]
theorem dirichletEigenvalueStrictCounting_mono [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hne₁ : (Ω₁ : Set M).Nonempty) (hΩ₂ : 0 < riemannianVolume I M (Ω₂ : Set M)ᶜ) (Λ : ℝ) :
    dirichletEigenvalueStrictCounting I Ω₁ Λ ≤ dirichletEigenvalueStrictCounting I Ω₂ Λ := by
  rw [dirichletEigenvalueStrictCounting_def, dirichletEigenvalueStrictCounting_def,
    ← eigenvalueStrictCounting_def, ← eigenvalueStrictCounting_def]
  exact eigenvalueStrictCounting_le_of_pointwise_le
    (fun k ↦ dirichletEigenvalue_le_of_le_of_nonempty (I := I) hdim h hne₁ k)
    (finite_setOf_dirichletEigenvalue_lt hdim (hne₁.mono h) hΩ₂ Λ)

/-- **Closed-manifold vs. Dirichlet Weyl counting comparison**: on a compact boundaryless
Hausdorff smooth Riemannian manifold `(M, g)` of positive dimension, for any nonempty open subset
`Ω : Opens M`, `N_Ω(Λ) ≤ N_M(Λ)` and `N_Ω^{<}(Λ) ≤ N_M^{<}(Λ)` for every `Λ : ℝ`. -/
theorem dirichletEigenvalueCounting_le_laplaceEigenvalueCounting [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (Λ : ℝ) :
    dirichletEigenvalueCounting I Ω Λ ≤ laplaceEigenvalueCounting I M Λ ∧
      dirichletEigenvalueStrictCounting I Ω Λ ≤ laplaceEigenvalueStrictCounting I M Λ := by
  obtain ⟨_, _, _, _, htendM, _, _, _⟩ := exists_hilbertBasis_laplaceBeltrami (I := I) (M := M) hdim
  have hle : ∀ k, laplaceEigenvalue I M k ≤ dirichletEigenvalue I Ω k := fun k ↦
    laplaceEigenvalue_le_dirichletEigenvalue Ω (courantFischerSet_dirichlet_nonempty hdim Ω hne k)
  rw [dirichletEigenvalueCounting_def, laplaceEigenvalueCounting_def,
    ← eigenvalueCounting_def, ← eigenvalueCounting_def,
    dirichletEigenvalueStrictCounting_def, laplaceEigenvalueStrictCounting_def,
    ← eigenvalueStrictCounting_def, ← eigenvalueStrictCounting_def]
  exact ⟨eigenvalueCounting_le_of_pointwise_le hle (finite_setOf_le_of_tendsto_atTop htendM Λ),
    eigenvalueStrictCounting_le_of_pointwise_le hle (finite_setOf_lt_of_tendsto_atTop htendM Λ)⟩

end CompactComparison

section CompactSharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [Nonempty M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Failure of Poincaré coercivity on the full compact manifold `Ω = ⊤`**: on any nonempty
compact smooth Riemannian manifold `(M, g)`, the constant function `1` belongs to
`SmoothCompactSupport I ⊤` with strictly positive `L²` mass and zero Dirichlet energy, so no
Poincaré inequality holds on `Ω = ⊤`. -/
theorem not_exists_poincare_top :
    ¬ ∃ C_P > 0, ∀ u : SmoothCompactSupport I (⊤ : Opens M),
      massBilinForm I ⊤ u u ≤ C_P * dirichletBilinForm I ⊤ u u := by
  let cOne : C^∞⟮I, M; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  let u₁ : SmoothCompactSupport I (⊤ : Opens M) :=
    SmoothCompactSupport.mk cOne (HasCompactSupport.of_compactSpace _) (subset_univ _)
  have hu₁_coe : (u₁ : M → ℝ) = fun _ ↦ (1 : ℝ) := SmoothCompactSupport.coe_mk _ _ _
  have hmass : 0 < massBilinForm I (⊤ : Opens M) u₁ u₁ := by
    rw [massBilinForm_apply]
    have h1 : ∀ x : M, u₁ x * u₁ x = 1 := fun x ↦ by rw [congrFun hu₁_coe x, mul_one]
    simp_rw [h1, integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def]
    exact riemannianTotalVolume_pos
  have hdir : dirichletBilinForm I (⊤ : Opens M) u₁ u₁ = 0 := by
    rw [dirichletBilinForm_apply, hu₁_coe]
    simp_rw [mgradient_const, Pi.zero_apply, inner_zero_left, integral_zero]
  rintro ⟨_, _, hP⟩
  have h := hP u₁
  rw [hdir, mul_zero] at h
  linarith

end CompactSharpness

/-! ### Section 4: Private Non-Vacuity and Sharpness Witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem witness_dirichletEigenbasis_unitSphereTwo_cap (u₀ : UnitSphereTwo) :
    let Ω₁ : Opens UnitSphereTwo :=
      ⟨Metric.openSphericalCap (u₀ : EllipsoidAmbient) (1 / 2),
        Metric.isOpen_openSphericalCap (u₀ : EllipsoidAmbient) (1 / 2)⟩
    let Ω₂ : Opens UnitSphereTwo :=
      ⟨Metric.openSphericalCap (u₀ : EllipsoidAmbient) 0,
        Metric.isOpen_openSphericalCap (u₀ : EllipsoidAmbient) 0⟩
    0 < dirichletEigenvalue (𝓡 2) Ω₁ 0 ∧
    (∀ k, dirichletEigenvalue (𝓡 2) Ω₂ k ≤ dirichletEigenvalue (𝓡 2) Ω₁ k) ∧
    (∀ Λ : ℝ, dirichletEigenvalueCounting (𝓡 2) Ω₁ Λ ≤
      dirichletEigenvalueCounting (𝓡 2) Ω₂ Λ) ∧
    (∀ Λ : ℝ, dirichletEigenvalueCounting (𝓡 2) Ω₂ Λ ≤
      laplaceEigenvalueCounting (𝓡 2) UnitSphereTwo Λ) := by
  intro Ω₁ Ω₂
  let _ : ConnectedSpace UnitSphereTwo := TauCeti.connectedSpace_sphere (n := 2)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hu₀_inner : ⟪(u₀ : EllipsoidAmbient), (u₀ : EllipsoidAmbient)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow]
  have hne₁ : (Ω₁ : Set UnitSphereTwo).Nonempty :=
    ⟨u₀, Metric.mem_openSphericalCap.mpr (by linarith [hu₀_inner])⟩
  have hne₂ : (Ω₂ : Set UnitSphereTwo).Nonempty :=
    ⟨u₀, Metric.mem_openSphericalCap.mpr (by linarith [hu₀_inner])⟩
  have hsub : Ω₁ ≤ Ω₂ := fun x hx ↦
    Metric.openSphericalCap_anti (u₀ : EllipsoidAmbient) (by norm_num : (0 : ℝ) ≤ 1 / 2) hx
  let neg_u₀ : UnitSphereTwo := ⟨-(u₀ : EllipsoidAmbient), by simp⟩
  have hneg_not_cl₂ : neg_u₀ ∉ closure (Ω₂ : Set UnitSphereTwo) := by
    have hcl_sub : closure (Ω₂ : Set UnitSphereTwo) ⊆
        Metric.closedSphericalCap (u₀ : EllipsoidAmbient) 0 :=
      closure_minimal (Metric.openSphericalCap_subset_closedSphericalCap (u₀ : EllipsoidAmbient) 0)
        (Metric.isClosed_closedSphericalCap (u₀ : EllipsoidAmbient) 0)
    intro hmem
    have hcap := Metric.mem_closedSphericalCap.mp (hcl_sub hmem)
    have hinner : ⟪(neg_u₀ : EllipsoidAmbient), (u₀ : EllipsoidAmbient)⟫_ℝ = -1 := by
      simp only [neg_u₀, inner_neg_left, hu₀_inner]
    linarith
  have hcl_ne₂ : closure (Ω₂ : Set UnitSphereTwo) ≠ Set.univ := fun hEq ↦
    hneg_not_cl₂ (hEq ▸ Set.mem_univ neg_u₀)
  have hpos_compl₂ : 0 < riemannianVolume (𝓡 2) UnitSphereTwo (Ω₂ : Set UnitSphereTwo)ᶜ :=
    (isClosed_closure.isOpen_compl.measure_pos (riemannianVolume (𝓡 2) UnitSphereTwo)
      (Set.nonempty_compl.mpr hcl_ne₂)).trans_le
      (measure_mono (compl_subset_compl.mpr subset_closure))
  have hpos_compl₁ : 0 < riemannianVolume (𝓡 2) UnitSphereTwo (Ω₁ : Set UnitSphereTwo)ᶜ :=
    hpos_compl₂.trans_le (measure_mono (compl_subset_compl.mpr hsub))
  obtain ⟨_, _, _, hpos0₁, _, _, _⟩ :=
    exists_hilbertBasis_dirichlet (I := 𝓡 2) (M := UnitSphereTwo) hdim Ω₁ hne₁ hpos_compl₁
  exact ⟨hpos0₁, fun k ↦ dirichletEigenvalue_le_of_le_of_nonempty hdim hsub hne₁ k,
    fun Λ ↦ dirichletEigenvalueCounting_mono hdim hsub hne₁ hpos_compl₂ Λ,
    fun Λ ↦ (dirichletEigenvalueCounting_le_laplaceEigenvalueCounting
      (I := 𝓡 2) (M := UnitSphereTwo) hdim Ω₂ hne₂ Λ).1⟩

private lemma riemannianVolume_real_eq_volume :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
    riemannianVolume 𝓘(ℝ, ℝ) ℝ = volume := by
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
  dsimp only; symm; rw [eq_riemannianVolume_iff]; intro α; ext s hs
  have hsrc : (chartAt ℝ α).source = univ := by simp
  have hesrc : (extChartAt 𝓘(ℝ, ℝ) α).source = univ := by simp
  have hcoe : ⇑(extChartAt 𝓘(ℝ, ℝ) α) = id := by simp
  rw [Measure.restrict_apply hs, hsrc, inter_univ, chartRiemannianVolume_apply α hs,
    hesrc, inter_univ, hcoe, Set.image_id]
  have hgram : ∀ z : ℝ,
      _root_.Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, ℝ)) α z =
        Matrix.gram ℝ (Module.finBasis ℝ ℝ) := fun z ↦ by
    ext i j
    have hz : z ∈ (chartAt ℝ α).source := by simp
    rw [_root_.Riemannian.Tensor.chartGramMatrix_apply,
      _root_.Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hz,
      _root_.Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hz]
    have hsymm : ∀ v : ℝ, (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) α).symm z v =
        (NormedSpace.fromTangentSpace z).symm v := fun v ↦ by
      rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
        TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      exact tangentCoordChange_self (x := z) (I := 𝓘(ℝ, ℝ)) (by simp)
    simp [Trivialization.basisAt, Matrix.gram_apply, inner_tangentSpace_vectorSpace, hsymm]
  simp_rw [show ∀ y : ℝ, chartVolumeDensity (I := 𝓘(ℝ, ℝ)) α ((extChartAt 𝓘(ℝ, ℝ) α).symm y) =
      Real.sqrt (Matrix.gram ℝ (Module.finBasis ℝ ℝ)).det from fun _ ↦ by
    rw [chartVolumeDensity_def, hgram]]
  rw [lintegral_const, (Module.finBasis ℝ ℝ).volume_eq_smul_addHaar, smul_apply,
    smul_eq_mul, Measure.restrict_apply_univ]

private theorem witness_poincare_unitInterval :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
    let Ω : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
    let Ω₀ : Opens ℝ := ⟨Set.Ioo (1 / 4) (3 / 4), isOpen_Ioo⟩
    (∀ u : SmoothCompactSupport 𝓘(ℝ, ℝ) Ω,
      massBilinForm 𝓘(ℝ, ℝ) Ω u u ≤ 1 * dirichletBilinForm 𝓘(ℝ, ℝ) Ω u u) ∧
    (∀ k, dirichletEigenvalue 𝓘(ℝ, ℝ) Ω k ≤ dirichletEigenvalue 𝓘(ℝ, ℝ) Ω₀ k) := by
  intro _ Ω Ω₀
  refine ⟨fun u ↦ ?_, fun k ↦ ?_⟩
  · -- Step 1: Identify Riemannian mass and Dirichlet energy on `ℝ` with Lebesgue integrals.
    rw [massBilinForm_apply, dirichletBilinForm_apply, riemannianVolume_real_eq_volume, one_mul]
    have hgrad : ∀ x : ℝ,
        ⟪mgradient 𝓘(ℝ, ℝ) (u : ℝ → ℝ) x, mgradient 𝓘(ℝ, ℝ) (u : ℝ → ℝ) x⟫_ℝ =
          deriv (u : ℝ → ℝ) x ^ 2 := fun x ↦ by
      have hg : NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, ℝ) (u : ℝ → ℝ) x) =
          deriv (u : ℝ → ℝ) x := by
        change mgradient 𝓘(ℝ, ℝ) (u : ℝ → ℝ) x = deriv (u : ℝ → ℝ) x
        rw [mgradient_eq_gradient, gradient_eq_deriv, conj_trivial]
      rw [inner_tangentSpace_vectorSpace, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    simp_rw [hgrad]
    -- Step 2: Prove the pointwise Poincaré bound `u(x)^2 ≤ ∫_0^1 (u')^2` on `(0, 1)`.
    have hu0 : u 0 = 0 := u.eq_zero_of_notMem (by simp [Ω])
    have hu_deriv_cont : Continuous (deriv (u : ℝ → ℝ)) :=
      u.contMDiff.contDiff.continuous_deriv (by simp)
    have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        u x * u x ≤ ∫ t in (0 : ℝ)..1, deriv (u : ℝ → ℝ) t ^ 2 := fun x hx ↦ by
      have hftc : u x - u 0 = ∫ t in (0 : ℝ)..x, deriv (u : ℝ → ℝ) t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦
            have hle : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
            ((u.contMDiff.of_le hle).contDiff.differentiable one_ne_zero t).hasDerivAt)
          (hu_deriv_cont.intervalIntegrable 0 x)).symm
      rw [hu0, sub_zero] at hftc
      have hcs : u x ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, deriv (u : ℝ → ℝ) t ^ 2 := by
        let J := ∫ t in (0 : ℝ)..x, deriv (u : ℝ → ℝ) t ^ 2
        have hsq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (x * deriv (u : ℝ → ℝ) t - u x) ^ 2 :=
          intervalIntegral.integral_nonneg hx.1.le fun _ _ ↦ sq_nonneg _
        have hcont_d2 : Continuous fun t ↦ x ^ 2 * deriv (u : ℝ → ℝ) t ^ 2 :=
          continuous_const.mul (hu_deriv_cont.pow 2)
        have hcont_d1 : Continuous fun t ↦ (2 * x * u x) * deriv (u : ℝ → ℝ) t :=
          continuous_const.mul hu_deriv_cont
        have hexp : ∫ t in (0 : ℝ)..x, (x * deriv (u : ℝ → ℝ) t - u x) ^ 2 =
            x ^ 2 * J - x * u x ^ 2 := by
          have hpt_sq : ∀ t, (x * deriv (u : ℝ → ℝ) t - u x) ^ 2 =
              (x ^ 2 * deriv (u : ℝ → ℝ) t ^ 2 - (2 * x * u x) * deriv (u : ℝ → ℝ) t) +
                u x ^ 2 := fun t ↦ by ring
          simp_rw [hpt_sq]
          rw [intervalIntegral.integral_add
                (f := fun t ↦ x ^ 2 * deriv (u : ℝ → ℝ) t ^ 2 -
                  (2 * x * u x) * deriv (u : ℝ → ℝ) t)
                (g := fun _ ↦ u x ^ 2)
                ((hcont_d2.sub hcont_d1).intervalIntegrable 0 x)
                (continuous_const.intervalIntegrable 0 x),
              intervalIntegral.integral_sub
                (f := fun t ↦ x ^ 2 * deriv (u : ℝ → ℝ) t ^ 2)
                (g := fun t ↦ (2 * x * u x) * deriv (u : ℝ → ℝ) t)
                (hcont_d2.intervalIntegrable 0 x)
                (hcont_d1.intervalIntegrable 0 x),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← hftc]
          dsimp only [J]; ring
        rw [hexp] at hsq_nonneg
        nlinarith [hx.1]
      have hx_le1 : x ≤ 1 := hx.2.le
      have hsub_int : ∫ t in (0 : ℝ)..x, deriv (u : ℝ → ℝ) t ^ 2 ≤
          ∫ t in (0 : ℝ)..1, deriv (u : ℝ → ℝ) t ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl hx.1.le hx_le1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((hu_deriv_cont.pow 2).intervalIntegrable 0 1)
      calc u x * u x = u x ^ 2 := (sq (u x)).symm
        _ ≤ x * ∫ t in (0 : ℝ)..x, deriv (u : ℝ → ℝ) t ^ 2 := hcs
        _ ≤ 1 * ∫ t in (0 : ℝ)..x, deriv (u : ℝ → ℝ) t ^ 2 :=
            mul_le_mul_of_nonneg_right hx_le1
              (intervalIntegral.integral_nonneg hx.1.le fun _ _ ↦ sq_nonneg _)
        _ ≤ ∫ t in (0 : ℝ)..1, deriv (u : ℝ → ℝ) t ^ 2 := by simpa only [one_mul] using hsub_int
    -- Step 3: Integrate the pointwise bound over `(0, 1)`.
    have hset_u : ∫ x, u x * u x = ∫ x in Set.Ioo (0 : ℝ) 1, u x * u x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp [u.eq_zero_of_notMem hx]
    have hset_du : ∫ t in (0 : ℝ)..1, deriv (u : ℝ → ℝ) t ^ 2 ≤
        ∫ t, deriv (u : ℝ → ℝ) t ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_le_integral ((hu_deriv_cont.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using u.hasCompactSupport.deriv.mul_right))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hint_Ioo : IntegrableOn (fun x ↦ u x * u x) (Set.Ioo (0 : ℝ) 1) :=
      (u.continuous.mul u.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hle_Ioo : ∫ x in Set.Ioo (0 : ℝ) 1, u x * u x ≤
        ∫ _ in Set.Ioo (0 : ℝ) 1, (∫ t in (0 : ℝ)..1, deriv (u : ℝ → ℝ) t ^ 2) :=
      setIntegral_mono_on hint_Ioo (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo hpt
    simp only [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
      smul_eq_mul, one_mul] at hle_Ioo
    linarith
  · have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    have hdim : 0 < Module.finrank ℝ ℝ := by simp
    have hsub : Ω₀ ≤ Ω := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact dirichletEigenvalue_le_of_le_of_nonempty hdim hsub ⟨1 / 2, by norm_num, by norm_num⟩ k

private theorem witness_sharpness_top_domain_unitSphereTwo :
    let Ω : Opens UnitSphereTwo := ⊤
    ∃ u₁ : SmoothCompactSupport (𝓡 2) Ω,
      0 < massBilinForm (𝓡 2) Ω u₁ u₁ ∧
      dirichletBilinForm (𝓡 2) Ω u₁ u₁ = 0 ∧
      ¬ ∃ C_P > 0, ∀ u : SmoothCompactSupport (𝓡 2) Ω,
        massBilinForm (𝓡 2) Ω u u ≤ C_P * dirichletBilinForm (𝓡 2) Ω u u := by
  intro Ω
  let _ : ConnectedSpace UnitSphereTwo := TauCeti.connectedSpace_sphere (n := 2)
  let cOne : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  let u₁ : SmoothCompactSupport (𝓡 2) Ω :=
    SmoothCompactSupport.mk cOne (HasCompactSupport.of_compactSpace _) (subset_univ _)
  have hu₁_coe : (u₁ : UnitSphereTwo → ℝ) = fun _ ↦ (1 : ℝ) := SmoothCompactSupport.coe_mk _ _ _
  have hmass : 0 < massBilinForm (𝓡 2) Ω u₁ u₁ := by
    rw [massBilinForm_apply]
    have h1 : ∀ x : UnitSphereTwo, u₁ x * u₁ x = 1 := fun x ↦ by
      rw [congrFun hu₁_coe x, mul_one]
    simp_rw [h1, integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def]
    exact riemannianTotalVolume_pos
  have hdir : dirichletBilinForm (𝓡 2) Ω u₁ u₁ = 0 := by
    rw [dirichletBilinForm_apply, hu₁_coe]
    simp_rw [mgradient_const, Pi.zero_apply, inner_zero_left, integral_zero]
  exact ⟨u₁, hmass, hdir, not_exists_poincare_top⟩

end Witnesses

end PaperLib.Geometry.Riemannian
