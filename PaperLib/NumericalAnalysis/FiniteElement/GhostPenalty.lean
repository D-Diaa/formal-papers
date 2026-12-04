/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unfitted Active Submeshes, Cut-Ratio Weights, and Ghost Penalty Stabilization

Domain-agnostic mathematical infrastructure for unfitted / cut finite element methods (CutFEM) and
Burman–Hansbo ghost penalty stabilization: active background submeshes and closed fictitious
domains, cell cut volume ratios and Carathéodory two-subdomain partition additivity, exponential
cut-ratio penalty weights $w(w_{\max}, \kappa) = \frac{1}{2} w_{\max}^{1 - 2\kappa}$ with exact
range and complementary-cut duality, one-sided iterated normal-derivative jump inner products and
weighted $\mathcal{P}_1$/$\mathcal{P}_2$ ghost-penalty forms, Burman's local 1D cut-cell
polynomial norm-extension bounds, and concrete 2D kink/hinge separation witnesses on `ℝ²`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `FiniteElement.activeSubmesh`, `FiniteElement.activeDomain`: active background submesh and closed
  fictitious domain.
* `FiniteElement.cellCutRatio`: cell cut volume ratio $\kappa(K) = \mu_{\mathbb{R}}(K \cap
  \Omega_{\mathrm{sub}}) / \mu_{\mathbb{R}}(K)$.
* `FiniteElement.IsGhostPenaltyCellPair`, `FiniteElement.ghostPenaltyCellPairs`,
  `FiniteElement.ghostPenaltyFaces`: interior ghost-penalty cell pairs and shared facets.
* `FiniteElement.cutGhostWeight`: cut-dependent exponential ghost-penalty weight
  $w(w_{\max}, \kappa) = \frac{1}{2} w_{\max}^{1 - 2\kappa}$.
* `FiniteElement.cellNormalDeriv`, `FiniteElement.normalDerivJump`,
  `FiniteElement.faceNormalJumpInner`: one-sided iterated normal derivatives, jumps, and facet
  inner products.
* `FiniteElement.weightedGhostPenaltyP1`, `FiniteElement.weightedGhostPenaltyP2`: cut-weighted
  $\mathcal{P}_1$ and $\mathcal{P}_2$ ghost-penalty bilinear forms.
* `FiniteElement.PlanarPt`, `FiniteElement.planarLeftCell`, `FiniteElement.planarRightCell`,
  `FiniteElement.planarSharedFacet`, `FiniteElement.planarVerticalMeasure`,
  `FiniteElement.planarMesh`, `FiniteElement.planarCellPairs`,
  `FiniteElement.planarQuadraticKink`, `FiniteElement.planarLinearHinge`: concrete 2D separation
  witnesses.

## Main results

* `FiniteElement.activeSubmesh_subset`, `FiniteElement.activeSubmesh_mono`,
  `FiniteElement.activeSubmesh_union`, `FiniteElement.isClosed_activeDomain`,
  `FiniteElement.subset_activeDomain_of_subset_biUnion`, `FiniteElement.activeDomain_mono`:
  set-theoretic and topological properties of active submeshes and fictitious domains.
* `FiniteElement.cellCutRatio_nonneg`, `FiniteElement.cellCutRatio_le_one`,
  `FiniteElement.cellCutRatio_mem_Icc`, `FiniteElement.cellCutRatio_eq_one_of_subset`,
  `FiniteElement.cellCutRatio_eq_zero_of_disjoint`, `FiniteElement.cellCutRatio_add_eq_one`:
  bounds and Carathéodory two-subdomain partition additivity for cut ratios.
* `FiniteElement.cutGhostWeight_one_left`, `FiniteElement.cutGhostWeight_half`,
  `FiniteElement.cutGhostWeight_pos`, `FiniteElement.continuous_cutGhostWeight`,
  `FiniteElement.antitone_cutGhostWeight`, `FiniteElement.strictAnti_cutGhostWeight`,
  `FiniteElement.image_cutGhostWeight_Icc`, `FiniteElement.cutGhostWeight_mul_one_sub`,
  `FiniteElement.one_le_cutGhostWeight_add_one_sub`: monotonicity, exact interval range, and
  complementary-cut duality for exponential weights.
* `FiniteElement.faceNormalJumpInner_symm`, `FiniteElement.faceNormalJumpInner_self_nonneg`,
  `FiniteElement.faceNormalJumpInner_swap_cells`, `FiniteElement.faceNormalJumpInner_neg_normal`,
  `FiniteElement.faceNormalJumpInner_smul_left`, `FiniteElement.faceNormalJumpInner_add_left`,
  `FiniteElement.faceNormalJumpInner_eq_zero_of_contDiff`,
  `FiniteElement.faceNormalJumpInner_two_eq_zero_of_eqOn_affine`: invariances, bilinearity, and
  consistency of facet jump inner products.
* `FiniteElement.weightedGhostPenaltyP1_bounds`, `FiniteElement.weightedGhostPenaltyP2_bounds`,
  `FiniteElement.weightedGhostPenaltyP1_eq_sum_halfPairs`,
  `FiniteElement.weightedGhostPenaltyP2_eq_sum_halfPairs`: uniform weight equivalence and
  unordered-facet recovery.
* `FiniteElement.integral_Icc_affine_sq_le`, `FiniteElement.burman_grad_extension_1d`,
  `FiniteElement.burman_mass_extension_1d`: Burman's local 1D polynomial norm-extension bounds.
* `FiniteElement.isGhostPenaltyCellPair_planarCells`,
  `FiniteElement.faceNormalJumpInner_one_planarQuadraticKink`,
  `FiniteElement.faceNormalJumpInner_two_planarQuadraticKink`,
  `FiniteElement.weightedGhostPenaltyP1_planarQuadraticKink_eq_zero`,
  `FiniteElement.weightedGhostPenaltyP2_planarQuadraticKink_pos`,
  `FiniteElement.faceNormalJumpInner_one_planarLinearHinge`,
  `FiniteElement.weightedGhostPenaltyP1_planarLinearHinge_pos`: 2D separation witnesses.

## References

* E. Burman, *Ghost penalty*, C. R. Math. Acad. Sci. Paris 348 (2010), no. 21–22, 1217–1220.
* E. Burman, S. Claus, P. Hansbo, M. G. Larson, and A. Massing, *CutFEM: Discretizing geometry
  and partial differential equations*, Internat. J. Numer. Methods Engrg. 104 (2015), no. 7,
  472–501.
-/

public section

namespace FiniteElement

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Active Submeshes, Fictitious Domains, Cut Ratios, and Ghost-Penalty Cell Pairs -/

section ActiveSubmesh

variable {α : Type*}

/-- Active submesh `{T ∈ mesh | (T ∩ Ω_sub).Nonempty}` of background cells intersecting `Ω_sub`. -/
@[expose] noncomputable def activeSubmesh (mesh : Finset (Set α)) (Ω_sub : Set α) :
    Finset (Set α) :=
  @Finset.filter (Set α) (fun T ↦ (T ∩ Ω_sub).Nonempty) (Classical.decPred _) mesh

/-- Definitional unfolding of `activeSubmesh`. -/
theorem activeSubmesh_def (mesh : Finset (Set α)) (Ω_sub : Set α) :
    activeSubmesh mesh Ω_sub =
      @Finset.filter (Set α) (fun T ↦ (T ∩ Ω_sub).Nonempty) (Classical.decPred _) mesh := rfl

@[simp, grind =] theorem mem_activeSubmesh_iff {mesh : Finset (Set α)} {Ω_sub T : Set α} :
    T ∈ activeSubmesh mesh Ω_sub ↔ T ∈ mesh ∧ (T ∩ Ω_sub).Nonempty := by
  rw [activeSubmesh_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Every cell of `activeSubmesh mesh Ω_sub` belongs to `mesh`. -/
theorem activeSubmesh_subset (mesh : Finset (Set α)) (Ω_sub : Set α) :
    activeSubmesh mesh Ω_sub ⊆ mesh := fun _ hT ↦ (mem_activeSubmesh_iff.mp hT).1

/-- Joint monotonicity of `activeSubmesh` in both the background mesh and the subdomain. -/
theorem activeSubmesh_subset_of_subset {mesh₁ mesh₂ : Finset (Set α)} {Ω₁ Ω₂ : Set α}
    (hm : mesh₁ ⊆ mesh₂) (hΩ : Ω₁ ⊆ Ω₂) : activeSubmesh mesh₁ Ω₁ ⊆ activeSubmesh mesh₂ Ω₂ :=
  fun _ hT ↦ let ⟨hmem, hx⟩ := mem_activeSubmesh_iff.mp hT
    mem_activeSubmesh_iff.mpr ⟨hm hmem, hx.mono (Set.inter_subset_inter_right _ hΩ)⟩

/-- Monotonicity of `activeSubmesh mesh` with respect to subdomain inclusion. -/
theorem activeSubmesh_mono (mesh : Finset (Set α)) : Monotone (activeSubmesh mesh) :=
  fun _ _ hΩ ↦ activeSubmesh_subset_of_subset Finset.Subset.rfl hΩ

/-- The active submesh of an empty subdomain is empty. -/
@[simp, grind =] theorem activeSubmesh_empty (mesh : Finset (Set α)) :
    activeSubmesh mesh ∅ = ∅ := by ext T; simp

/-- The active submesh of an empty background mesh is empty. -/
@[simp, grind =] theorem empty_activeSubmesh (Ω_sub : Set α) :
    activeSubmesh (∅ : Finset (Set α)) Ω_sub = ∅ := by ext T; simp

/-- Distributivity of `activeSubmesh` over binary subdomain unions. -/
theorem activeSubmesh_union [DecidableEq (Set α)] (mesh : Finset (Set α)) (Ω₁ Ω₂ : Set α) :
    activeSubmesh mesh (Ω₁ ∪ Ω₂) = activeSubmesh mesh Ω₁ ∪ activeSubmesh mesh Ω₂ := by
  ext T; simp only [mem_activeSubmesh_iff, Finset.mem_union, Set.inter_union_distrib_left,
    Set.union_nonempty]; tauto

end ActiveSubmesh

section ActiveDomain

variable {α : Type*} [TopologicalSpace α]

/-- Active fictitious computational domain `⋃ T ∈ activeSubmesh mesh Ω_sub, closure T`. -/
@[expose] noncomputable def activeDomain (mesh : Finset (Set α)) (Ω_sub : Set α) : Set α :=
  ⋃ T ∈ activeSubmesh mesh Ω_sub, closure T

/-- Definitional unfolding of `activeDomain`. -/
theorem activeDomain_def (mesh : Finset (Set α)) (Ω_sub : Set α) :
    activeDomain mesh Ω_sub = ⋃ T ∈ activeSubmesh mesh Ω_sub, closure T := rfl

/-- Membership characterization for `activeDomain`. -/
@[simp, grind =] theorem mem_activeDomain_iff {mesh : Finset (Set α)} {Ω_sub : Set α} {x : α} :
    x ∈ activeDomain mesh Ω_sub ↔ ∃ T ∈ activeSubmesh mesh Ω_sub, x ∈ closure T := by
  simp [activeDomain_def]

/-- The active fictitious domain `activeDomain mesh Ω_sub` is closed. -/
theorem isClosed_activeDomain (mesh : Finset (Set α)) (Ω_sub : Set α) :
    IsClosed (activeDomain mesh Ω_sub) :=
  (activeSubmesh mesh Ω_sub).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure

/-- Coverage by `mesh` implies `Ω_sub ⊆ activeDomain mesh Ω_sub`. -/
theorem subset_activeDomain_of_subset_biUnion {mesh : Finset (Set α)} {Ω_sub : Set α}
    (hcov : Ω_sub ⊆ ⋃ T ∈ mesh, T) : Ω_sub ⊆ activeDomain mesh Ω_sub := fun x hx ↦ by
  obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp (hcov hx)
  exact mem_activeDomain_iff.mpr
    ⟨T, mem_activeSubmesh_iff.mpr ⟨hT, ⟨x, hxT, hx⟩⟩, subset_closure hxT⟩

/-- Monotonicity of `activeDomain mesh` with respect to subdomain inclusion. -/
theorem activeDomain_mono (mesh : Finset (Set α)) : Monotone (activeDomain mesh) :=
  fun _ _ hΩ _ hx ↦ let ⟨T, hT, hxT⟩ := mem_activeDomain_iff.mp hx
    mem_activeDomain_iff.mpr ⟨T, activeSubmesh_mono mesh hΩ hT, hxT⟩

/-- The active fictitious domain of an empty subdomain is empty. -/
@[simp, grind =] theorem activeDomain_empty (mesh : Finset (Set α)) :
    activeDomain mesh ∅ = ∅ := by simp [activeDomain_def]

end ActiveDomain

section CellCutRatio

variable {α : Type*} [MeasurableSpace α]

/-- Real-valued cell cut volume ratio `κ(K) = μ.real (K ∩ Ω_sub) / μ.real K`. -/
@[expose] noncomputable def cellCutRatio (μ : Measure α) (Ω_sub K : Set α) : ℝ :=
  μ.real (K ∩ Ω_sub) / μ.real K

/-- Definitional unfolding of `cellCutRatio`. -/
theorem cellCutRatio_def (μ : Measure α) (Ω_sub K : Set α) :
    cellCutRatio μ Ω_sub K = μ.real (K ∩ Ω_sub) / μ.real K := rfl

/-- Nonnegativity of `cellCutRatio μ Ω_sub K`. -/
theorem cellCutRatio_nonneg (μ : Measure α) (Ω_sub K : Set α) : 0 ≤ cellCutRatio μ Ω_sub K :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Upper bound `cellCutRatio μ Ω_sub K ≤ 1` for every cell of finite measure `μ K ≠ ⊤`. -/
theorem cellCutRatio_le_one {μ : Measure α} (Ω_sub : Set α) {K : Set α} (hK : μ K ≠ ⊤) :
    cellCutRatio μ Ω_sub K ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left hK) measureReal_nonneg

/-- For every cell with `μ K ≠ ⊤`, `cellCutRatio μ Ω_sub K ∈ Set.Icc 0 1`. -/
theorem cellCutRatio_mem_Icc {μ : Measure α} (Ω_sub : Set α) {K : Set α} (hK : μ K ≠ ⊤) :
    cellCutRatio μ Ω_sub K ∈ Set.Icc 0 1 :=
  ⟨cellCutRatio_nonneg μ Ω_sub K, cellCutRatio_le_one Ω_sub hK⟩

/-- An uncut active cell `K ⊆ Ω_sub` with `0 < μ.real K` has cut ratio `1`. -/
theorem cellCutRatio_eq_one_of_subset {μ : Measure α} {Ω_sub K : Set α}
    (hpos : 0 < μ.real K) (hsub : K ⊆ Ω_sub) : cellCutRatio μ Ω_sub K = 1 := by
  rw [cellCutRatio_def, Set.inter_eq_left.mpr hsub, div_self hpos.ne']

/-- A cell disjoint from `Ω_sub` has cut ratio `0`. -/
theorem cellCutRatio_eq_zero_of_disjoint (μ : Measure α) {Ω_sub K : Set α}
    (hd : Disjoint K Ω_sub) : cellCutRatio μ Ω_sub K = 0 := by
  rw [cellCutRatio_def, hd.inter_eq, measureReal_empty, zero_div]

/-- Partition identity `cellCutRatio μ Ω₁ K + cellCutRatio μ Ω₂ K = 1` when `0 < μ.real K`, `Ω₁`
is measurable, and `(K ∩ Ω₁, K ∩ Ω₂)` partitions `K`. -/
theorem cellCutRatio_add_eq_one {μ : Measure α} {Ω₁ Ω₂ K : Set α}
    (hpos : 0 < μ.real K) (hΩ₁ : MeasurableSet Ω₁)
    (hd : Disjoint (K ∩ Ω₁) (K ∩ Ω₂)) (hcov : K ⊆ Ω₁ ∪ Ω₂) :
    cellCutRatio μ Ω₁ K + cellCutRatio μ Ω₂ K = 1 := by
  have hfin : μ K ≠ ⊤ := fun htop ↦ by simp [Measure.real, htop] at hpos
  have hdiff : K ∩ Ω₂ = K \ Ω₁ := Set.ext fun x ↦
    ⟨fun ⟨hxK, hx₂⟩ ↦ ⟨hxK, fun hx₁ ↦ Set.disjoint_left.mp hd ⟨hxK, hx₁⟩ ⟨hxK, hx₂⟩⟩,
     fun ⟨hxK, hx₁⟩ ↦ (hcov hxK).elim (fun h₁ ↦ (hx₁ h₁).elim) fun h₂ ↦ ⟨hxK, h₂⟩⟩
  have hfin₁ : μ (K ∩ Ω₁) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hfin₂ : μ (K \ Ω₁) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  have hadd_real : μ.real (K ∩ Ω₁) + μ.real (K ∩ Ω₂) = μ.real K := by
    rw [hdiff, Measure.real, Measure.real, Measure.real, ← measure_inter_add_sdiff K hΩ₁,
      ENNReal.toReal_add hfin₁ hfin₂]
  rw [cellCutRatio_def, cellCutRatio_def, ← add_div, hadd_real, div_self hpos.ne']

end CellCutRatio

section GhostPenaltyPairs

variable {α : Type*} [TopologicalSpace α]

/-- Ordered pair `(K₁, K₂)` of distinct active cells sharing a non-boundary interior intersection
`closure K₁ ∩ closure K₂` in the interface zone of `Γ`. -/
@[expose] def IsGhostPenaltyCellPair (mesh : Finset (Set α)) (Ω_sub Γ bdry K₁ K₂ : Set α) :
    Prop :=
  K₁ ∈ activeSubmesh mesh Ω_sub ∧ K₂ ∈ activeSubmesh mesh Ω_sub ∧ K₁ ≠ K₂ ∧
  (closure K₁ ∩ closure K₂).Nonempty ∧ ¬ (closure K₁ ∩ closure K₂ ⊆ bdry) ∧
  ((K₁ ∩ Γ).Nonempty ∨ (K₂ ∩ Γ).Nonempty)

/-- Characterization of `IsGhostPenaltyCellPair`. -/
@[simp, grind =] theorem isGhostPenaltyCellPair_iff (mesh : Finset (Set α))
    (Ω_sub Γ bdry K₁ K₂ : Set α) :
    IsGhostPenaltyCellPair mesh Ω_sub Γ bdry K₁ K₂ ↔
      K₁ ∈ activeSubmesh mesh Ω_sub ∧ K₂ ∈ activeSubmesh mesh Ω_sub ∧ K₁ ≠ K₂ ∧
      (closure K₁ ∩ closure K₂).Nonempty ∧ ¬ (closure K₁ ∩ closure K₂ ⊆ bdry) ∧
      ((K₁ ∩ Γ).Nonempty ∨ (K₂ ∩ Γ).Nonempty) := Iff.rfl

/-- Symmetry of `IsGhostPenaltyCellPair` under swapping `(K₁, K₂)`. -/
theorem IsGhostPenaltyCellPair.symm {mesh : Finset (Set α)} {Ω_sub Γ bdry K₁ K₂ : Set α}
    (h : IsGhostPenaltyCellPair mesh Ω_sub Γ bdry K₁ K₂) :
    IsGhostPenaltyCellPair mesh Ω_sub Γ bdry K₂ K₁ := by
  rcases h with ⟨h₁, h₂, hne, hne_inter, hnot_bdry, hΓ⟩
  exact ⟨h₂, h₁, hne.symm, by rwa [Set.inter_comm], by rwa [Set.inter_comm], hΓ.symm⟩

/-- Finite set of ordered ghost-penalty cell pairs `(K₁, K₂)` extracted from `mesh ×ˢ mesh`. -/
@[expose] noncomputable def ghostPenaltyCellPairs (mesh : Finset (Set α)) (Ω_sub Γ bdry : Set α) :
    Finset (Set α × Set α) :=
  @Finset.filter (Set α × Set α) (fun p ↦ IsGhostPenaltyCellPair mesh Ω_sub Γ bdry p.1 p.2)
    (Classical.decPred _) (mesh ×ˢ mesh)

/-- Definitional unfolding of `ghostPenaltyCellPairs`. -/
theorem ghostPenaltyCellPairs_def (mesh : Finset (Set α)) (Ω_sub Γ bdry : Set α) :
    ghostPenaltyCellPairs mesh Ω_sub Γ bdry =
      @Finset.filter (Set α × Set α) (fun p ↦ IsGhostPenaltyCellPair mesh Ω_sub Γ bdry p.1 p.2)
        (Classical.decPred _) (mesh ×ˢ mesh) := rfl

/-- Membership characterization for `ghostPenaltyCellPairs`. -/
@[simp, grind =] theorem mem_ghostPenaltyCellPairs_iff {mesh : Finset (Set α)}
    {Ω_sub Γ bdry : Set α} {p : Set α × Set α} :
    p ∈ ghostPenaltyCellPairs mesh Ω_sub Γ bdry ↔
      IsGhostPenaltyCellPair mesh Ω_sub Γ bdry p.1 p.2 := by
  rw [ghostPenaltyCellPairs_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨activeSubmesh_subset _ _ h.1, activeSubmesh_subset _ _ h.2.1⟩, h⟩⟩

/-- Cell-pair membership in `ghostPenaltyCellPairs` is symmetric under `Prod.swap`. -/
@[grind =] theorem swap_mem_ghostPenaltyCellPairs_iff {mesh : Finset (Set α)}
    {Ω_sub Γ bdry : Set α} {p : Set α × Set α} :
    p.swap ∈ ghostPenaltyCellPairs mesh Ω_sub Γ bdry ↔
      p ∈ ghostPenaltyCellPairs mesh Ω_sub Γ bdry :=
  ⟨fun h ↦ mem_ghostPenaltyCellPairs_iff.mpr (mem_ghostPenaltyCellPairs_iff.mp h).symm,
   fun h ↦ mem_ghostPenaltyCellPairs_iff.mpr (mem_ghostPenaltyCellPairs_iff.mp h).symm⟩

/-- Finite set of interior ghost-penalty facets `closure K₁ ∩ closure K₂`. -/
@[expose] noncomputable def ghostPenaltyFaces (mesh : Finset (Set α)) (Ω_sub Γ bdry : Set α) :
    Finset (Set α) :=
  @Finset.image _ _ (Classical.decEq _) (fun p ↦ closure p.1 ∩ closure p.2)
    (ghostPenaltyCellPairs mesh Ω_sub Γ bdry)

/-- Definitional unfolding of `ghostPenaltyFaces`. -/
theorem ghostPenaltyFaces_def (mesh : Finset (Set α)) (Ω_sub Γ bdry : Set α) :
    ghostPenaltyFaces mesh Ω_sub Γ bdry =
      @Finset.image _ _ (Classical.decEq _) (fun p ↦ closure p.1 ∩ closure p.2)
        (ghostPenaltyCellPairs mesh Ω_sub Γ bdry) := rfl

/-- Membership characterization for `ghostPenaltyFaces`. -/
@[simp, grind =] theorem mem_ghostPenaltyFaces_iff {mesh : Finset (Set α)}
    {Ω_sub Γ bdry F : Set α} :
    F ∈ ghostPenaltyFaces mesh Ω_sub Γ bdry ↔
      ∃ K₁ K₂, IsGhostPenaltyCellPair mesh Ω_sub Γ bdry K₁ K₂ ∧ closure K₁ ∩ closure K₂ = F := by
  rw [ghostPenaltyFaces_def, @Finset.mem_image _ _ (Classical.decEq _)]
  simp only [Prod.exists, mem_ghostPenaltyCellPairs_iff]

end GhostPenaltyPairs

/-! ### 2. Cut-Dependent Exponential Penalty Weight and Complementary Duality -/

section CutGhostWeight

/-- Cut-dependent exponential ghost-penalty weight `w(wmax, κ) = (1 / 2) * wmax ^ (1 - 2 * κ)`. -/
@[expose] noncomputable def cutGhostWeight (wmax κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * wmax ^ (1 - 2 * κ)

/-- Definitional unfolding of `cutGhostWeight`. -/
theorem cutGhostWeight_def (wmax κ : ℝ) :
    cutGhostWeight wmax κ = (1 / 2 : ℝ) * wmax ^ (1 - 2 * κ) := rfl

/-- Setting `wmax = 1` recovers the constant unweighted CutFEM half-facet factor `1 / 2`. -/
@[simp, grind =] theorem cutGhostWeight_one_left (κ : ℝ) : cutGhostWeight 1 κ = 1 / 2 := by
  simp [cutGhostWeight_def]

/-- At balanced half-cut ratio `κ = 1 / 2`, `cutGhostWeight wmax (1 / 2) = 1 / 2`. -/
@[grind =] theorem cutGhostWeight_half (wmax : ℝ) : cutGhostWeight wmax (1 / 2) = 1 / 2 := by
  rw [cutGhostWeight_def, show (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, mul_one]

/-- Inverse-two normal-form specialization `cutGhostWeight wmax 2⁻¹ = 2⁻¹`. -/
@[simp] theorem cutGhostWeight_inv_two (wmax : ℝ) : cutGhostWeight wmax 2⁻¹ = 2⁻¹ := by
  simpa only [one_div] using cutGhostWeight_half wmax

/-- In the vanishing-cut limit `κ = 0`, `cutGhostWeight wmax 0 = (1 / 2) * wmax`. -/
@[simp, grind =] theorem cutGhostWeight_zero (wmax : ℝ) :
    cutGhostWeight wmax 0 = (1 / 2) * wmax := by
  rw [cutGhostWeight_def, mul_zero, sub_zero, Real.rpow_one]

/-- On an uncut cell `κ = 1`, `cutGhostWeight wmax 1 = (1 / 2) * wmax⁻¹`. -/
@[simp, grind =] theorem cutGhostWeight_one_right (wmax : ℝ) :
    cutGhostWeight wmax 1 = (1 / 2) * wmax⁻¹ := by
  rw [cutGhostWeight_def, show (1 : ℝ) - 2 * 1 = -1 by ring, Real.rpow_neg_one]

/-- Strict positivity of `cutGhostWeight wmax κ` for `0 < wmax`. -/
theorem cutGhostWeight_pos {wmax : ℝ} (hw : 0 < wmax) (κ : ℝ) : 0 < cutGhostWeight wmax κ :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos hw _)

/-- Continuity of `κ ↦ cutGhostWeight wmax κ` on `ℝ` for `0 < wmax`. -/
theorem continuous_cutGhostWeight {wmax : ℝ} (hw : 0 < wmax) :
    Continuous (cutGhostWeight wmax) := by
  rw [show cutGhostWeight wmax = fun κ ↦ (1 / 2 : ℝ) * wmax ^ (1 - 2 * κ) by
    funext κ; exact cutGhostWeight_def wmax κ]
  exact continuous_const.mul (continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl hw.ne')

/-- For `1 ≤ wmax`, `cutGhostWeight wmax` is antitone in `κ`. -/
theorem antitone_cutGhostWeight {wmax : ℝ} (hw : 1 ≤ wmax) : Antitone (cutGhostWeight wmax) :=
  fun _ _ hκ ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hw (by linarith)) (by norm_num)

/-- For `1 < wmax`, `cutGhostWeight wmax` is strictly antitone in `κ`. -/
theorem strictAnti_cutGhostWeight {wmax : ℝ} (hw : 1 < wmax) : StrictAnti (cutGhostWeight wmax) :=
  fun _ _ hκ ↦ mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt hw (by linarith)) (by norm_num)

/-- For `1 ≤ wmax` and `κ ∈ [0, 1]`, `cutGhostWeight wmax κ ∈ [(1/2) * wmax⁻¹, (1/2) * wmax]`. -/
theorem cutGhostWeight_mem_Icc {wmax κ : ℝ} (hw : 1 ≤ wmax) (hκ : κ ∈ Set.Icc 0 1) :
    cutGhostWeight wmax κ ∈ Set.Icc ((1 / 2 : ℝ) * wmax⁻¹) ((1 / 2 : ℝ) * wmax) :=
  ⟨by simpa using antitone_cutGhostWeight hw hκ.2, by simpa using antitone_cutGhostWeight hw hκ.1⟩

/-- Exact range `cutGhostWeight wmax '' [0, 1] = [(1 / 2) * wmax⁻¹, (1 / 2) * wmax]`. -/
theorem image_cutGhostWeight_Icc {wmax : ℝ} (hw : 1 ≤ wmax) :
    cutGhostWeight wmax '' Set.Icc 0 1 =
      Set.Icc ((1 / 2 : ℝ) * wmax⁻¹) ((1 / 2 : ℝ) * wmax) := by
  refine Set.Subset.antisymm (by rintro _ ⟨κ, hκ, rfl⟩; exact cutGhostWeight_mem_Icc hw hκ) ?_
  simpa [cutGhostWeight_zero, cutGhostWeight_one_right] using
    intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) (by norm_num)
      (continuous_cutGhostWeight (by linarith)).continuousOn

/-- Complementary-cut product identity `w(κ) * w(1 - κ) = 1 / 4` for `0 < wmax`. -/
theorem cutGhostWeight_mul_one_sub {wmax : ℝ} (hw : 0 < wmax) (κ : ℝ) :
    cutGhostWeight wmax κ * cutGhostWeight wmax (1 - κ) = 1 / 4 := by
  rw [cutGhostWeight_def, cutGhostWeight_def,
    show (1 / 2 : ℝ) * wmax ^ (1 - 2 * κ) * ((1 / 2 : ℝ) * wmax ^ (1 - 2 * (1 - κ))) =
      (1 / 4 : ℝ) * (wmax ^ (1 - 2 * κ) * wmax ^ (1 - 2 * (1 - κ))) by ring,
    ← Real.rpow_add hw, show 1 - 2 * κ + (1 - 2 * (1 - κ)) = 0 by ring, Real.rpow_zero, mul_one]

/-- Arithmetic–geometric mean lower bound `1 ≤ w(κ) + w(1 - κ)` for `0 < wmax`. -/
theorem one_le_cutGhostWeight_add_one_sub {wmax : ℝ} (hw : 0 < wmax) (κ : ℝ) :
    1 ≤ cutGhostWeight wmax κ + cutGhostWeight wmax (1 - κ) := by
  nlinarith [cutGhostWeight_mul_one_sub hw κ, cutGhostWeight_pos hw κ,
    cutGhostWeight_pos hw (1 - κ), sq_nonneg (cutGhostWeight wmax κ - cutGhostWeight wmax (1 - κ))]

/-- Strict amplification `1 / 2 < cutGhostWeight wmax κ` on small-cut cells `κ < 1 / 2`. -/
theorem half_lt_cutGhostWeight {wmax κ : ℝ} (hw : 1 < wmax) (hκ : κ < 1 / 2) :
    1 / 2 < cutGhostWeight wmax κ := by
  rw [← cutGhostWeight_half wmax]; exact strictAnti_cutGhostWeight hw hκ

/-- Strict attenuation `cutGhostWeight wmax κ < 1 / 2` on large-cut cells `1 / 2 < κ`. -/
theorem cutGhostWeight_lt_half {wmax κ : ℝ} (hw : 1 < wmax) (hκ : 1 / 2 < κ) :
    cutGhostWeight wmax κ < 1 / 2 := by
  rw [← cutGhostWeight_half wmax]; exact strictAnti_cutGhostWeight hw hκ

end CutGhostWeight

/-! ### 3. Iterated Normal Derivative Jumps and Cut-Weighted Ghost-Penalty Forms -/

section NormalJumpForms

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One-sided `m`-th normal derivative of `φ : E → V` within `closure K` along `n` at `x`. -/
@[expose] noncomputable def cellNormalDeriv (m : ℕ) (φ : E → V) (K : Set E) (n x : E) : V :=
  iteratedFDerivWithin ℝ m φ (closure K) x (fun _ : Fin m ↦ n)

/-- Definitional unfolding of `cellNormalDeriv`. -/
theorem cellNormalDeriv_def (m : ℕ) (φ : E → V) (K : Set E) (n x : E) :
    cellNormalDeriv m φ K n x =
      iteratedFDerivWithin ℝ m φ (closure K) x (fun _ : Fin m ↦ n) := rfl

/-- The one-sided normal derivative of the zero field vanishes identically. -/
@[simp, grind =] theorem cellNormalDeriv_zero_fun (m : ℕ) (K : Set E) (n x : E) :
    cellNormalDeriv m (0 : E → V) K n x = 0 := by simp [cellNormalDeriv_def]

/-- Reversing `n ↦ -n` scales `cellNormalDeriv` by `(-1) ^ m`. -/
theorem cellNormalDeriv_neg_normal (m : ℕ) (φ : E → V) (K : Set E) (n x : E) :
    cellNormalDeriv m φ K (-n) x = ((-1 : ℝ) ^ m) • cellNormalDeriv m φ K n x := by
  rw [cellNormalDeriv_def, cellNormalDeriv_def,
    show (fun _ : Fin m ↦ -n) = fun _ : Fin m ↦ (-1 : ℝ) • n by simp]
  simpa using (iteratedFDerivWithin ℝ m φ (closure K) x).map_smul_univ
    (fun _ : Fin m ↦ (-1 : ℝ)) (fun _ : Fin m ↦ n)

/-- Jump `∂_n^m(φ|_{closure K₁})(x) - ∂_n^m(φ|_{closure K₂})(x)` across `(K₁, K₂)`. -/
@[expose] noncomputable def normalDerivJump (m : ℕ) (φ : E → V) (K₁ K₂ : Set E) (n x : E) : V :=
  cellNormalDeriv m φ K₁ n x - cellNormalDeriv m φ K₂ n x

/-- Definitional unfolding of `normalDerivJump`. -/
theorem normalDerivJump_def (m : ℕ) (φ : E → V) (K₁ K₂ : Set E) (n x : E) :
    normalDerivJump m φ K₁ K₂ n x = cellNormalDeriv m φ K₁ n x - cellNormalDeriv m φ K₂ n x := rfl

/-- Swapping `(K₁, K₂)` negates `normalDerivJump`. -/
theorem normalDerivJump_swap_cells (m : ℕ) (φ : E → V) (K₁ K₂ : Set E) (n x : E) :
    normalDerivJump m φ K₂ K₁ n x = -normalDerivJump m φ K₁ K₂ n x := by simp [normalDerivJump_def]

/-- Reversing `n ↦ -n` scales `normalDerivJump` by `(-1) ^ m`. -/
theorem normalDerivJump_neg_normal (m : ℕ) (φ : E → V) (K₁ K₂ : Set E) (n x : E) :
    normalDerivJump m φ K₁ K₂ (-n) x = ((-1 : ℝ) ^ m) • normalDerivJump m φ K₁ K₂ n x := by
  rw [normalDerivJump_def, normalDerivJump_def, cellNormalDeriv_neg_normal,
    cellNormalDeriv_neg_normal, smul_sub]

/-- Globally `C^m` fields have zero `m`-th normal jump at shared closure points. -/
theorem normalDerivJump_eq_zero_of_contDiff {m : ℕ} {φ : E → V} {K₁ K₂ : Set E} {x : E}
    (hφ : ContDiff ℝ m φ) (h₁ : UniqueDiffOn ℝ (closure K₁)) (h₂ : UniqueDiffOn ℝ (closure K₂))
    (hx : x ∈ closure K₁ ∩ closure K₂) (n : E) : normalDerivJump m φ K₁ K₂ n x = 0 := by
  rw [normalDerivJump_def, cellNormalDeriv_def, cellNormalDeriv_def,
    iteratedFDerivWithin_eq_iteratedFDeriv h₁ hφ.contDiffAt hx.1,
    iteratedFDerivWithin_eq_iteratedFDeriv h₂ hφ.contDiffAt hx.2, sub_self]

/-- Second-order one-sided normal derivative vanishes on fields agreeing with `A : E →ᴬ[ℝ] V`. -/
theorem cellNormalDeriv_two_eq_zero_of_eqOn_affine {φ : E → V} {K : Set E} {x : E}
    (A : E →ᴬ[ℝ] V) (hK : UniqueDiffOn ℝ (closure K)) (hx : x ∈ closure K)
    (hφ : Set.EqOn φ A (closure K)) (n : E) : cellNormalDeriv 2 φ K n x = 0 := by
  rw [cellNormalDeriv_def, iteratedFDerivWithin_congr hφ hx 2,
    iteratedFDerivWithin_eq_iteratedFDeriv hK A.contDiff.contDiffAt hx,
    iteratedFDeriv_succ_apply_left (n := 1)]
  have hconst : iteratedFDeriv ℝ 1 (A : E → V) =
      fun _ ↦ (continuousMultilinearCurryFin1 ℝ E V).symm A.contLinear := by
    ext y v; simp [iteratedFDeriv_one_apply]
  rw [hconst, fderiv_const_apply]; rfl

end NormalJumpForms

section FaceJumpInner

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Facet `m`-th normal-derivative jump inner product on `F` with respect to `σ`. -/
@[expose] noncomputable def faceNormalJumpInner (σ : Measure E) (F K₁ K₂ : Set E) (n : E) (m : ℕ)
    (φ₁ φ₂ : E → V) : ℝ :=
  ∫ x in F, ⟪normalDerivJump m φ₁ K₁ K₂ n x, normalDerivJump m φ₂ K₁ K₂ n x⟫_ℝ ∂σ

/-- Definitional unfolding of `faceNormalJumpInner`. -/
theorem faceNormalJumpInner_def (σ : Measure E) (F K₁ K₂ : Set E) (n : E) (m : ℕ)
    (φ₁ φ₂ : E → V) :
    faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ =
      ∫ x in F, ⟪normalDerivJump m φ₁ K₁ K₂ n x, normalDerivJump m φ₂ K₁ K₂ n x⟫_ℝ ∂σ := rfl

/-- Symmetry of `faceNormalJumpInner` in `(φ₁, φ₂)`. -/
theorem faceNormalJumpInner_symm (σ : Measure E) (F K₁ K₂ : Set E) (n : E) (m : ℕ) (φ₁ φ₂ : E → V) :
    faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ = faceNormalJumpInner σ F K₁ K₂ n m φ₂ φ₁ := by
  simp_rw [faceNormalJumpInner_def, real_inner_comm]

/-- Positive semidefiniteness `0 ≤ faceNormalJumpInner σ F K₁ K₂ n m φ φ`. -/
theorem faceNormalJumpInner_self_nonneg (σ : Measure E) (F K₁ K₂ : Set E) (n : E) (m : ℕ)
    (φ : E → V) : 0 ≤ faceNormalJumpInner σ F K₁ K₂ n m φ φ :=
  integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- Invariance of `faceNormalJumpInner` under swapping `(K₁, K₂)`. -/
theorem faceNormalJumpInner_swap_cells (σ : Measure E) (F K₁ K₂ : Set E) (n : E) (m : ℕ)
    (φ₁ φ₂ : E → V) :
    faceNormalJumpInner σ F K₂ K₁ n m φ₁ φ₂ = faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ := by
  rw [faceNormalJumpInner_def, faceNormalJumpInner_def]; congr 1; ext x
  rw [normalDerivJump_swap_cells m φ₁ K₁ K₂, normalDerivJump_swap_cells m φ₂ K₁ K₂, inner_neg_neg]

/-- Invariance of `faceNormalJumpInner` under reversing `n ↦ -n`. -/
@[simp, grind =] theorem faceNormalJumpInner_neg_normal (σ : Measure E) (F K₁ K₂ : Set E) (n : E)
    (m : ℕ) (φ₁ φ₂ : E → V) :
    faceNormalJumpInner σ F K₁ K₂ (-n) m φ₁ φ₂ = faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ := by
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
  simp_rw [faceNormalJumpInner_def, normalDerivJump_neg_normal, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, hsq, one_mul]

section Bilinearity

variable {σ : Measure E} {F K₁ K₂ : Set E} {n : E} {m : ℕ}

/-- Homogeneity of `faceNormalJumpInner` in the first slot under `UniqueDiffOn` and `ContDiffOn`. -/
theorem faceNormalJumpInner_smul_left (c : ℝ) {φ₁ φ₂ : E → V}
    (h₁ : UniqueDiffOn ℝ (closure K₁)) (h₂ : UniqueDiffOn ℝ (closure K₂))
    (hFm : MeasurableSet F) (hF : F ⊆ closure K₁ ∩ closure K₂)
    (hc₁ : ContDiffOn ℝ m φ₁ (closure K₁)) (hc₂ : ContDiffOn ℝ m φ₁ (closure K₂)) :
    faceNormalJumpInner σ F K₁ K₂ n m (c • φ₁) φ₂ =
      c * faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ := by
  rw [faceNormalJumpInner_def, faceNormalJumpInner_def, ← integral_const_mul]
  refine setIntegral_congr_fun hFm fun x hx ↦ ?_; have hx' := hF hx
  rw [normalDerivJump_def, cellNormalDeriv_def, cellNormalDeriv_def,
    iteratedFDerivWithin_const_smul_apply (hc₁ x hx'.1) h₁ hx'.1,
    iteratedFDerivWithin_const_smul_apply (hc₂ x hx'.2) h₂ hx'.2,
    smul_apply, smul_apply, ← smul_sub, inner_smul_left, RCLike.conj_to_real]; rfl

/-- Homogeneity of `faceNormalJumpInner` in the second slot. -/
theorem faceNormalJumpInner_smul_right (c : ℝ) {φ₁ φ₂ : E → V}
    (h₁ : UniqueDiffOn ℝ (closure K₁)) (h₂ : UniqueDiffOn ℝ (closure K₂))
    (hFm : MeasurableSet F) (hF : F ⊆ closure K₁ ∩ closure K₂)
    (hc₁ : ContDiffOn ℝ m φ₂ (closure K₁)) (hc₂ : ContDiffOn ℝ m φ₂ (closure K₂)) :
    faceNormalJumpInner σ F K₁ K₂ n m φ₁ (c • φ₂) =
      c * faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ := by
  rw [faceNormalJumpInner_symm, faceNormalJumpInner_smul_left c h₁ h₂ hFm hF hc₁ hc₂,
    faceNormalJumpInner_symm]

/-- Additivity of `faceNormalJumpInner` in the first slot. -/
theorem faceNormalJumpInner_add_left {φ₁ ψ₁ φ₂ : E → V}
    (h₁ : UniqueDiffOn ℝ (closure K₁)) (h₂ : UniqueDiffOn ℝ (closure K₂))
    (hFm : MeasurableSet F) (hF : F ⊆ closure K₁ ∩ closure K₂)
    (hφ₁₁ : ContDiffOn ℝ m φ₁ (closure K₁)) (hφ₁₂ : ContDiffOn ℝ m φ₁ (closure K₂))
    (hψ₁₁ : ContDiffOn ℝ m ψ₁ (closure K₁)) (hψ₁₂ : ContDiffOn ℝ m ψ₁ (closure K₂))
    (hint₁ : IntegrableOn
      (fun x ↦ ⟪normalDerivJump m φ₁ K₁ K₂ n x, normalDerivJump m φ₂ K₁ K₂ n x⟫_ℝ) F σ)
    (hint₂ : IntegrableOn
      (fun x ↦ ⟪normalDerivJump m ψ₁ K₁ K₂ n x, normalDerivJump m φ₂ K₁ K₂ n x⟫_ℝ) F σ) :
    faceNormalJumpInner σ F K₁ K₂ n m (φ₁ + ψ₁) φ₂ =
      faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ + faceNormalJumpInner σ F K₁ K₂ n m ψ₁ φ₂ := by
  rw [faceNormalJumpInner_def, faceNormalJumpInner_def, faceNormalJumpInner_def,
    ← integral_add hint₁ hint₂]
  refine setIntegral_congr_fun hFm fun x hx ↦ ?_; have hx' := hF hx
  rw [normalDerivJump_def, cellNormalDeriv_def, cellNormalDeriv_def,
    iteratedFDerivWithin_add_apply (hφ₁₁ x hx'.1) (hψ₁₁ x hx'.1) h₁ hx'.1,
    iteratedFDerivWithin_add_apply (hφ₁₂ x hx'.2) (hψ₁₂ x hx'.2) h₂ hx'.2,
    add_apply, add_apply, add_sub_add_comm, inner_add_left]; rfl

/-- Additivity of `faceNormalJumpInner` in the second slot. -/
theorem faceNormalJumpInner_add_right {φ₁ φ₂ ψ₂ : E → V}
    (h₁ : UniqueDiffOn ℝ (closure K₁)) (h₂ : UniqueDiffOn ℝ (closure K₂))
    (hFm : MeasurableSet F) (hF : F ⊆ closure K₁ ∩ closure K₂)
    (hφ₂₁ : ContDiffOn ℝ m φ₂ (closure K₁)) (hφ₂₂ : ContDiffOn ℝ m φ₂ (closure K₂))
    (hψ₂₁ : ContDiffOn ℝ m ψ₂ (closure K₁)) (hψ₂₂ : ContDiffOn ℝ m ψ₂ (closure K₂))
    (hint₁ : IntegrableOn
      (fun x ↦ ⟪normalDerivJump m φ₂ K₁ K₂ n x, normalDerivJump m φ₁ K₁ K₂ n x⟫_ℝ) F σ)
    (hint₂ : IntegrableOn
      (fun x ↦ ⟪normalDerivJump m ψ₂ K₁ K₂ n x, normalDerivJump m φ₁ K₁ K₂ n x⟫_ℝ) F σ) :
    faceNormalJumpInner σ F K₁ K₂ n m φ₁ (φ₂ + ψ₂) =
      faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ + faceNormalJumpInner σ F K₁ K₂ n m φ₁ ψ₂ := by
  rw [faceNormalJumpInner_symm,
    faceNormalJumpInner_add_left h₁ h₂ hFm hF hφ₂₁ hφ₂₂ hψ₂₁ hψ₂₂ hint₁ hint₂,
    faceNormalJumpInner_symm σ F K₁ K₂ n m φ₂ φ₁, faceNormalJumpInner_symm σ F K₁ K₂ n m ψ₂ φ₁]

end Bilinearity

/-- Smooth consistency: vanishes on globally `C^m` fields when cell closures have `UniqueDiffOn`. -/
theorem faceNormalJumpInner_eq_zero_of_contDiff (σ : Measure E) {F K₁ K₂ : Set E} (n : E)
    {m : ℕ} {φ₁ : E → V} (φ₂ : E → V) (hφ₁ : ContDiff ℝ m φ₁)
    (h₁ : UniqueDiffOn ℝ (closure K₁)) (h₂ : UniqueDiffOn ℝ (closure K₂))
    (hF : F ⊆ closure K₁ ∩ closure K₂) : faceNormalJumpInner σ F K₁ K₂ n m φ₁ φ₂ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rw [normalDerivJump_eq_zero_of_contDiff hφ₁ h₁ h₂ (hF hx) n, inner_zero_left]

/-- Piecewise-affine vanishing of `faceNormalJumpInner` at order `m = 2`. -/
theorem faceNormalJumpInner_two_eq_zero_of_eqOn_affine (σ : Measure E) {F K₁ K₂ : Set E} (n : E)
    {φ₁ : E → V} (φ₂ : E → V) {A₁ A₂ : E →ᴬ[ℝ] V} (h₁ : UniqueDiffOn ℝ (closure K₁))
    (h₂ : UniqueDiffOn ℝ (closure K₂)) (hF : F ⊆ closure K₁ ∩ closure K₂)
    (hA₁ : Set.EqOn φ₁ A₁ (closure K₁)) (hA₂ : Set.EqOn φ₁ A₂ (closure K₂)) :
    faceNormalJumpInner σ F K₁ K₂ n 2 φ₁ φ₂ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    have hx' := hF hx
    rw [normalDerivJump_def, cellNormalDeriv_two_eq_zero_of_eqOn_affine A₁ h₁ hx'.1 hA₁ n,
      cellNormalDeriv_two_eq_zero_of_eqOn_affine A₂ h₂ hx'.2 hA₂ n, sub_self, inner_zero_left]

end FaceJumpInner

private lemma weighted_sum_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {pairs : Finset (Set α × Set α)} {Ω_sub : Set α} {γ wmax : ℝ} (J : Set α × Set α → ℝ)
    (hγ : 0 ≤ γ) (hw : 1 ≤ wmax) (hfin : ∀ p ∈ pairs, μ p.1 ≠ ⊤) (hJ : ∀ p ∈ pairs, 0 ≤ J p) :
    wmax⁻¹ * (γ * ∑ p ∈ pairs, cutGhostWeight 1 (cellCutRatio μ Ω_sub p.1) * J p) ≤
      γ * ∑ p ∈ pairs, cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) * J p ∧
    γ * ∑ p ∈ pairs, cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) * J p ≤
      wmax * (γ * ∑ p ∈ pairs, cutGhostWeight 1 (cellCutRatio μ Ω_sub p.1) * J p) := by
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, mul_comm wmax⁻¹ γ, mul_assoc, Finset.mul_sum pairs _ wmax⁻¹]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ by
      simpa [cutGhostWeight_one_left, mul_assoc, mul_comm wmax⁻¹] using mul_le_mul_of_nonneg_right
        (cutGhostWeight_mem_Icc hw (cellCutRatio_mem_Icc Ω_sub (hfin p hp))).1 (hJ p hp)) hγ
  · rw [← mul_assoc, mul_comm wmax γ, mul_assoc, Finset.mul_sum pairs _ wmax]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ by
      simpa [cutGhostWeight_one_left, mul_assoc, mul_comm wmax] using mul_le_mul_of_nonneg_right
        (cutGhostWeight_mem_Icc hw (cellCutRatio_mem_Icc Ω_sub (hfin p hp))).2 (hJ p hp)) hγ

private lemma sum_pairs_eq_sum_halfPairs {α : Type*} {pairs halfPairs : Finset (α × α)}
    (f : α × α → ℝ) (hdisj : ∀ p ∈ halfPairs, p.swap ∉ halfPairs)
    (hcov : ∀ p, p ∈ pairs ↔ p ∈ halfPairs ∨ p.swap ∈ halfPairs) :
    ∑ p ∈ pairs, f p = ∑ p ∈ halfPairs, (f p + f p.swap) := by
  let sSwap := halfPairs.map ⟨Prod.swap, Prod.swap_injective⟩
  have hd : Disjoint halfPairs sSwap := Finset.disjoint_left.mpr fun p hp hps ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hps; exact hdisj q hq (by simpa using hp)
  have heq : pairs = halfPairs.disjUnion sSwap hd := by
    ext p; rw [hcov, Finset.mem_disjUnion, Finset.mem_map]
    exact or_congr_right ⟨fun h ↦ ⟨p.swap, h, Prod.swap_swap p⟩,
      by rintro ⟨q, hq, rfl⟩; simpa using hq⟩
  rw [heq, Finset.sum_disjUnion, Finset.sum_map, ← Finset.sum_add_distrib]; rfl

section WeightedForms

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section ExplicitMeasure

variable (μ : Measure E) (σ : Set E → Measure E) (nF : Set E → E)

/-- Cut-weighted lowest-order (`P₁`) ghost-penalty bilinear form summed over ordered cell pairs. -/
@[expose] noncomputable def weightedGhostPenaltyP1 (pairs : Finset (Set E × Set E))
    (Ω_sub : Set E) (γ wmax scale : ℝ) (φ₁ φ₂ : E → V) : ℝ :=
  γ * ∑ p ∈ pairs, let F := closure p.1 ∩ closure p.2
    cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) * scale *
      faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂

/-- Definitional unfolding of `weightedGhostPenaltyP1`. -/
theorem weightedGhostPenaltyP1_def (pairs : Finset (Set E × Set E)) (Ω_sub : Set E)
    (γ wmax scale : ℝ) (φ₁ φ₂ : E → V) :
    weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ₁ φ₂ =
      γ * ∑ p ∈ pairs, let F := closure p.1 ∩ closure p.2
        cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) * scale *
          faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ := rfl

/-- Cut-weighted quadratic (`P₂`) ghost-penalty bilinear form (`h * g_F^1 + (h^3 / 4) * g_F^2`). -/
@[expose] noncomputable def weightedGhostPenaltyP2 (pairs : Finset (Set E × Set E))
    (Ω_sub : Set E) (γ wmax h : ℝ) (φ₁ φ₂ : E → V) : ℝ :=
  γ * ∑ p ∈ pairs, let F := closure p.1 ∩ closure p.2
    cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) *
      (h * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ +
        (h ^ 3 / 4) * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 2 φ₁ φ₂)

/-- Definitional unfolding of `weightedGhostPenaltyP2`. -/
theorem weightedGhostPenaltyP2_def (pairs : Finset (Set E × Set E)) (Ω_sub : Set E)
    (γ wmax h : ℝ) (φ₁ φ₂ : E → V) :
    weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ₁ φ₂ =
      γ * ∑ p ∈ pairs, let F := closure p.1 ∩ closure p.2
        cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) *
          (h * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ +
            (h ^ 3 / 4) * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 2 φ₁ φ₂) := rfl

/-- Symmetry of `weightedGhostPenaltyP1`. -/
theorem weightedGhostPenaltyP1_symm (pairs : Finset (Set E × Set E)) (Ω_sub : Set E)
    (γ wmax scale : ℝ) (φ₁ φ₂ : E → V) :
    weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ₁ φ₂ =
      weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ₂ φ₁ := by
  simp_rw [weightedGhostPenaltyP1_def, faceNormalJumpInner_symm _ _ _ _ _ _ φ₁ φ₂]

/-- Symmetry of `weightedGhostPenaltyP2`. -/
theorem weightedGhostPenaltyP2_symm (pairs : Finset (Set E × Set E)) (Ω_sub : Set E)
    (γ wmax h : ℝ) (φ₁ φ₂ : E → V) :
    weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ₁ φ₂ =
      weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ₂ φ₁ := by
  simp_rw [weightedGhostPenaltyP2_def, faceNormalJumpInner_symm _ _ _ _ _ _ φ₁ φ₂]

/-- Diagonal nonnegativity of `weightedGhostPenaltyP1`. -/
theorem weightedGhostPenaltyP1_self_nonneg (pairs : Finset (Set E × Set E)) (Ω_sub : Set E)
    {γ wmax scale : ℝ} (hγ : 0 ≤ γ) (hw : 0 < wmax) (hs : 0 ≤ scale) (φ : E → V) :
    0 ≤ weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ φ :=
  mul_nonneg hγ <| Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (mul_nonneg (cutGhostWeight_pos hw _).le hs) (faceNormalJumpInner_self_nonneg _ _ _ _ _ _ _)

/-- Diagonal nonnegativity of `weightedGhostPenaltyP2`. -/
theorem weightedGhostPenaltyP2_self_nonneg (pairs : Finset (Set E × Set E)) (Ω_sub : Set E)
    {γ wmax h : ℝ} (hγ : 0 ≤ γ) (hw : 0 < wmax) (hh : 0 ≤ h) (φ : E → V) :
    0 ≤ weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ φ :=
  mul_nonneg hγ <| Finset.sum_nonneg fun _ _ ↦ mul_nonneg (cutGhostWeight_pos hw _).le <|
    add_nonneg (mul_nonneg hh (faceNormalJumpInner_self_nonneg _ _ _ _ _ _ _))
      (mul_nonneg (by positivity) (faceNormalJumpInner_self_nonneg _ _ _ _ _ _ _))

/-- Smooth consistency of `weightedGhostPenaltyP1` for globally `C^1` fields. -/
theorem weightedGhostPenaltyP1_eq_zero_of_contDiff {pairs : Finset (Set E × Set E)} (Ω_sub : Set E)
    (γ wmax scale : ℝ) {φ₁ : E → V} (φ₂ : E → V) (hφ₁ : ContDiff ℝ 1 φ₁)
    (hud : ∀ p ∈ pairs, UniqueDiffOn ℝ (closure p.1) ∧ UniqueDiffOn ℝ (closure p.2)) :
    weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ₁ φ₂ = 0 := by
  rw [weightedGhostPenaltyP1_def, Finset.sum_eq_zero, mul_zero]; intro p hp
  obtain ⟨h₁, h₂⟩ := hud p hp
  simp [faceNormalJumpInner_eq_zero_of_contDiff _ _ φ₂ hφ₁ h₁ h₂ Set.Subset.rfl]

/-- Smooth consistency of `weightedGhostPenaltyP2` for globally `C^2` fields. -/
theorem weightedGhostPenaltyP2_eq_zero_of_contDiff {pairs : Finset (Set E × Set E)} (Ω_sub : Set E)
    (γ wmax h : ℝ) {φ₁ : E → V} (φ₂ : E → V) (hφ₁ : ContDiff ℝ 2 φ₁)
    (hud : ∀ p ∈ pairs, UniqueDiffOn ℝ (closure p.1) ∧ UniqueDiffOn ℝ (closure p.2)) :
    weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ₁ φ₂ = 0 := by
  rw [weightedGhostPenaltyP2_def, Finset.sum_eq_zero, mul_zero]; intro p hp
  obtain ⟨h₁, h₂⟩ := hud p hp; have hφ₁' : ContDiff ℝ 1 φ₁ := hφ₁.of_le (by decide)
  simp [faceNormalJumpInner_eq_zero_of_contDiff _ _ φ₂ hφ₁' h₁ h₂ Set.Subset.rfl,
    faceNormalJumpInner_eq_zero_of_contDiff _ _ φ₂ hφ₁ h₁ h₂ Set.Subset.rfl]

/-- Orientation-folding identity for `weightedGhostPenaltyP1` over `halfPairs`. -/
theorem weightedGhostPenaltyP1_eq_sum_halfPairs {pairs halfPairs : Finset (Set E × Set E)}
    (Ω_sub : Set E) (γ wmax scale : ℝ) (φ₁ φ₂ : E → V) (hdisj : ∀ p ∈ halfPairs, p.swap ∉ halfPairs)
    (hcov : ∀ p, p ∈ pairs ↔ p ∈ halfPairs ∨ p.swap ∈ halfPairs) :
    weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ₁ φ₂ =
      γ * ∑ p ∈ halfPairs, let F := closure p.1 ∩ closure p.2
        (cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) +
          cutGhostWeight wmax (cellCutRatio μ Ω_sub p.2)) * scale *
          faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ := by
  rw [weightedGhostPenaltyP1_def, sum_pairs_eq_sum_halfPairs _ hdisj hcov]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hF : closure p.2 ∩ closure p.1 = closure p.1 ∩ closure p.2 := Set.inter_comm _ _
  simp only [Prod.fst_swap, Prod.snd_swap, hF, faceNormalJumpInner_swap_cells]; ring

/-- Orientation-folding identity for `weightedGhostPenaltyP2` over `halfPairs`. -/
theorem weightedGhostPenaltyP2_eq_sum_halfPairs {pairs halfPairs : Finset (Set E × Set E)}
    (Ω_sub : Set E) (γ wmax h : ℝ) (φ₁ φ₂ : E → V) (hdisj : ∀ p ∈ halfPairs, p.swap ∉ halfPairs)
    (hcov : ∀ p, p ∈ pairs ↔ p ∈ halfPairs ∨ p.swap ∈ halfPairs) :
    weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ₁ φ₂ =
      γ * ∑ p ∈ halfPairs, let F := closure p.1 ∩ closure p.2
        (cutGhostWeight wmax (cellCutRatio μ Ω_sub p.1) +
          cutGhostWeight wmax (cellCutRatio μ Ω_sub p.2)) *
          (h * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ +
            (h ^ 3 / 4) * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 2 φ₁ φ₂) := by
  rw [weightedGhostPenaltyP2_def, sum_pairs_eq_sum_halfPairs _ hdisj hcov]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hF : closure p.2 ∩ closure p.1 = closure p.1 ∩ closure p.2 := Set.inter_comm _ _
  simp only [Prod.fst_swap, Prod.snd_swap, hF, faceNormalJumpInner_swap_cells]; ring

/-- Conventional unweighted CutFEM recovery for `weightedGhostPenaltyP1` at `wmax = 1`. -/
theorem weightedGhostPenaltyP1_one_eq_sum_halfPairs {pairs halfPairs : Finset (Set E × Set E)}
    (Ω_sub : Set E) (γ scale : ℝ) (φ₁ φ₂ : E → V) (hdisj : ∀ p ∈ halfPairs, p.swap ∉ halfPairs)
    (hcov : ∀ p, p ∈ pairs ↔ p ∈ halfPairs ∨ p.swap ∈ halfPairs) :
    weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ 1 scale φ₁ φ₂ =
      γ * ∑ p ∈ halfPairs, let F := closure p.1 ∩ closure p.2
        scale * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ := by
  rw [weightedGhostPenaltyP1_eq_sum_halfPairs μ σ nF Ω_sub γ 1 scale φ₁ φ₂ hdisj hcov]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [cutGhostWeight_one_left]; ring

/-- Conventional unweighted CutFEM recovery for `weightedGhostPenaltyP2` at `wmax = 1`. -/
theorem weightedGhostPenaltyP2_one_eq_sum_halfPairs {pairs halfPairs : Finset (Set E × Set E)}
    (Ω_sub : Set E) (γ h : ℝ) (φ₁ φ₂ : E → V) (hdisj : ∀ p ∈ halfPairs, p.swap ∉ halfPairs)
    (hcov : ∀ p, p ∈ pairs ↔ p ∈ halfPairs ∨ p.swap ∈ halfPairs) :
    weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ 1 h φ₁ φ₂ =
      γ * ∑ p ∈ halfPairs, let F := closure p.1 ∩ closure p.2
        h * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 1 φ₁ φ₂ +
          (h ^ 3 / 4) * faceNormalJumpInner (σ F) F p.1 p.2 (nF F) 2 φ₁ φ₂ := by
  rw [weightedGhostPenaltyP2_eq_sum_halfPairs μ σ nF Ω_sub γ 1 h φ₁ φ₂ hdisj hcov]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [cutGhostWeight_one_left]; ring

end ExplicitMeasure

/-- Two-sided uniform equivalence between `weightedGhostPenaltyP1` and unweighted (`wmax = 1`). -/
theorem weightedGhostPenaltyP1_bounds {μ : Measure E} (σ : Set E → Measure E) (nF : Set E → E)
    {pairs : Finset (Set E × Set E)} (Ω_sub : Set E) {γ wmax scale : ℝ}
    (hγ : 0 ≤ γ) (hw : 1 ≤ wmax) (hs : 0 ≤ scale) (hfin : ∀ p ∈ pairs, μ p.1 ≠ ⊤) (φ : E → V) :
    wmax⁻¹ * weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ 1 scale φ φ ≤
      weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ φ ∧
    weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ wmax scale φ φ ≤
      wmax * weightedGhostPenaltyP1 μ σ nF pairs Ω_sub γ 1 scale φ φ := by
  simpa only [weightedGhostPenaltyP1_def, mul_assoc] using
    weighted_sum_bounds (fun p ↦ scale * faceNormalJumpInner (σ (closure p.1 ∩ closure p.2))
      (closure p.1 ∩ closure p.2) p.1 p.2 (nF (closure p.1 ∩ closure p.2)) 1 φ φ) hγ hw hfin
      fun _ _ ↦ mul_nonneg hs (faceNormalJumpInner_self_nonneg _ _ _ _ _ _ _)

/-- Two-sided uniform equivalence between `weightedGhostPenaltyP2` and unweighted (`wmax = 1`). -/
theorem weightedGhostPenaltyP2_bounds {μ : Measure E} (σ : Set E → Measure E) (nF : Set E → E)
    {pairs : Finset (Set E × Set E)} (Ω_sub : Set E) {γ wmax h : ℝ}
    (hγ : 0 ≤ γ) (hw : 1 ≤ wmax) (hh : 0 ≤ h) (hfin : ∀ p ∈ pairs, μ p.1 ≠ ⊤) (φ : E → V) :
    wmax⁻¹ * weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ 1 h φ φ ≤
      weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ φ ∧
    weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ wmax h φ φ ≤
      wmax * weightedGhostPenaltyP2 μ σ nF pairs Ω_sub γ 1 h φ φ :=
  weighted_sum_bounds _ hγ hw hfin fun _ _ ↦
    add_nonneg (mul_nonneg hh (faceNormalJumpInner_self_nonneg _ _ _ _ _ _ _))
      (mul_nonneg (by positivity) (faceNormalJumpInner_self_nonneg _ _ _ _ _ _ _))

end WeightedForms

/-! ### 4. Burman Local Polynomial Extension Bounds and Concrete 2D Separation Witnesses -/

section Burman1DExtension

private lemma integral_Icc_shifted_affine_sq {p q : ℝ} (hpq : p ≤ q) (xF a b : ℝ) :
    ∫ x in Set.Icc p q, (a + b * (x - xF)) ^ 2 =
      (a ^ 2 * (q - xF) + a * b * (q - xF) ^ 2 + (1 / 3 : ℝ) * b ^ 2 * (q - xF) ^ 3) -
        (a ^ 2 * (p - xF) + a * b * (p - xF) ^ 2 + (1 / 3 : ℝ) * b ^ 2 * (p - xF) ^ 3) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
  let F : ℝ → ℝ := fun x ↦
    a ^ 2 * (x - xF) + a * b * (x - xF) ^ 2 + (1 / 3 : ℝ) * b ^ 2 * (x - xF) ^ 3
  have hderiv : ∀ x ∈ Set.uIcc p q, HasDerivAt F ((a + b * (x - xF)) ^ 2) x := fun x _ ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ t - xF) 1 x := (hasDerivAt_id x).sub_const xF
    convert ((hu.const_mul (a ^ 2)).add ((hu.pow 2).const_mul (a * b))).add
      ((hu.pow 3).const_mul ((1 / 3 : ℝ) * b ^ 2)) using 1; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ (a + b * (x - xF)) ^ 2).intervalIntegrable _ _)

/-- Sharp-integer 1D affine polynomial extrapolation bound from `[xF - h, xF]` to
`[xF, xF + h]`. -/
theorem integral_Icc_affine_sq_le (xF : ℝ) {h : ℝ} (hh : 0 < h) (a b₁ : ℝ) :
    ∫ x in Set.Icc xF (xF + h), (a + b₁ * (x - xF)) ^ 2 ≤
      14 * ∫ x in Set.Icc (xF - h) xF, (a + b₁ * (x - xF)) ^ 2 := by
  have hL : ∫ x in Set.Icc (xF - h) xF, (a + b₁ * (x - xF)) ^ 2 =
      h * (a ^ 2 - a * (b₁ * h) + (1 / 3 : ℝ) * (b₁ * h) ^ 2) := by
    rw [integral_Icc_shifted_affine_sq (by linarith) xF a b₁]; ring
  have hR : ∫ x in Set.Icc xF (xF + h), (a + b₁ * (x - xF)) ^ 2 =
      h * (a ^ 2 + a * (b₁ * h) + (1 / 3 : ℝ) * (b₁ * h) ^ 2) := by
    rw [integral_Icc_shifted_affine_sq (by linarith) xF a b₁]; ring
  rw [hL, hR]; nlinarith [sq_nonneg (a - (15 / 26 : ℝ) * (b₁ * h)), sq_nonneg (b₁ * h)]

/-- Burman's local 1D gradient norm-extension inequality across `xF` for `P₁` functions. -/
theorem burman_grad_extension_1d (xF : ℝ) {h : ℝ} (hh : 0 < h) (b₁ b₂ : ℝ) :
    ∫ _x in Set.Icc xF (xF + h), b₂ ^ 2 ≤
      2 * (∫ _x in Set.Icc (xF - h) xF, b₁ ^ 2) + 2 * h * (b₁ - b₂) ^ 2 := by
  have hvol₁ : volume.real (Set.Icc (xF - h) xF) = h := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hh.le]
  have hvol₂ : volume.real (Set.Icc xF (xF + h)) = h := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hh.le]
  rw [setIntegral_const, setIntegral_const, hvol₁, hvol₂, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg (2 * b₁ - b₂)]

/-- Burman's local 1D `L²` mass norm-extension inequality across `xF` for `P₁` functions,
uniformly independent of any cut ratio `κ ∈ (0, 1]`. -/
theorem burman_mass_extension_1d (xF : ℝ) {h : ℝ} (hh : 0 < h) (a b₁ b₂ : ℝ) :
    ∫ x in Set.Icc xF (xF + h), (a + b₂ * (x - xF)) ^ 2 ≤
      28 * (∫ x in Set.Icc (xF - h) xF, (a + b₁ * (x - xF)) ^ 2) +
        (2 / 3 : ℝ) * h ^ 3 * (b₁ - b₂) ^ 2 := by
  have hL : ∫ x in Set.Icc (xF - h) xF, (a + b₁ * (x - xF)) ^ 2 =
      h * (a ^ 2 - a * (b₁ * h) + (1 / 3 : ℝ) * (b₁ * h) ^ 2) := by
    rw [integral_Icc_shifted_affine_sq (by linarith) xF a b₁]; ring
  have hR : ∫ x in Set.Icc xF (xF + h), (a + b₂ * (x - xF)) ^ 2 =
      h * (a ^ 2 + a * (b₂ * h) + (1 / 3 : ℝ) * (b₂ * h) ^ 2) := by
    rw [integral_Icc_shifted_affine_sq (by linarith) xF a b₂]; ring
  have hmul : (2 / 3 : ℝ) * h ^ 3 * (b₁ - b₂) ^ 2 =
      (2 / 3 : ℝ) * h * (b₁ * h - b₂ * h) ^ 2 := by ring
  rw [hL, hR, hmul]
  nlinarith [sq_nonneg (54 * a - 28 * (b₁ * h) - b₂ * h),
    sq_nonneg (7 * (b₂ * h) - 20 * (b₁ * h)), sq_nonneg (b₁ * h)]

end Burman1DExtension

section PlanarWitnesses

/-- Euclidean plane `ℝ²` carrier for concrete 2D ghost-penalty witnesses. -/
abbrev PlanarPt := EuclideanSpace ℝ (Fin 2)

/-- Left unit square `K₁ = [-1, 0] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarLeftCell : Set PlanarPt :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Right unit square `K₂ = [0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarRightCell : Set PlanarPt :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Shared interior vertical facet `F = {0} × [0, 1]`. -/
@[expose] def planarSharedFacet : Set PlanarPt :=
  {x | x 0 = 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- One-dimensional vertical arc-length measure on `{0} × ℝ ⊆ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarVerticalMeasure : Measure PlanarPt :=
  volume.map (fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Continuous planar piecewise-quadratic (`P₂`) kink `φ(x, y) = max(0, x) ^ 2`. -/
@[expose] def planarQuadraticKink (x : PlanarPt) : ℝ := max 0 (x 0) ^ 2

/-- Continuous planar piecewise-affine (`P₁`) hinge `ψ(x, y) = max(0, x)`. -/
@[expose] def planarLinearHinge (x : PlanarPt) : ℝ := max 0 (x 0)

private lemma planarLeftCell_ne_planarRightCell : planarLeftCell ≠ planarRightCell := by
  intro heq; have hmem : WithLp.toLp 2 ![-1, 0] ∈ planarLeftCell := by simp [planarLeftCell]
  rw [heq] at hmem; simp [planarRightCell] at hmem; norm_num at hmem

/-- Two-cell planar background mesh `{planarLeftCell, planarRightCell}`. -/
@[expose] def planarMesh : Finset (Set PlanarPt) :=
  Finset.cons planarLeftCell {planarRightCell} (by simp [planarLeftCell_ne_planarRightCell])

/-- Symmetric two-element ordered cell-pair set `{(K₁, K₂), (K₂, K₁)}`. -/
@[expose] def planarCellPairs : Finset (Set PlanarPt × Set PlanarPt) :=
  Finset.cons (planarLeftCell, planarRightCell) {(planarRightCell, planarLeftCell)}
    (by simp [planarLeftCell_ne_planarRightCell])

private lemma isClosed_planarLeftCell : IsClosed planarLeftCell :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

private lemma isClosed_planarRightCell : IsClosed planarRightCell :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

private lemma isClosed_planarSharedFacet : IsClosed planarSharedFacet :=
  (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- Exact intersection `closure planarLeftCell ∩ closure planarRightCell = planarSharedFacet`. -/
theorem closure_planarLeftCell_inter_closure_planarRightCell :
    closure planarLeftCell ∩ closure planarRightCell = planarSharedFacet := by
  rw [isClosed_planarLeftCell.closure_eq, isClosed_planarRightCell.closure_eq]
  ext x; simp only [planarLeftCell, planarRightCell, planarSharedFacet, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun ⟨⟨⟨_, hx0_le⟩, hx1⟩, ⟨hx0_ge, _⟩, _⟩ ↦ ⟨le_antisymm hx0_le hx0_ge, hx1⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨⟨⟨by linarith [hx0], by linarith [hx0]⟩, hx1⟩,
      ⟨by linarith [hx0], by linarith [hx0]⟩, hx1⟩⟩

private lemma closure_planarRightCell_inter_closure_planarLeftCell :
    closure planarRightCell ∩ closure planarLeftCell = planarSharedFacet := by
  rw [Set.inter_comm, closure_planarLeftCell_inter_closure_planarRightCell]

private lemma uniqueDiffOn_planarRightCell : UniqueDiffOn ℝ (closure planarRightCell) := by
  rw [isClosed_planarRightCell.closure_eq]
  have hpre : planarRightCell = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)) ⁻¹'
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [planarRightCell, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq,
      Fin.forall_fin_two, PiLp.coe_continuousLinearEquiv]
  rw [hpre]; exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).uniqueDiffOn_preimage_iff.2
    (UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc (by norm_num))

/-- Total facet measure `planarVerticalMeasure.real planarSharedFacet = 1`. -/
theorem planarVerticalMeasure_real_planarSharedFacet :
    planarVerticalMeasure.real planarSharedFacet = 1 := by
  have hf : Measurable (fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    (continuous_id.smul continuous_const).measurable
  have hpre : (fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ⁻¹' planarSharedFacet =
      Set.Icc (0 : ℝ) 1 := by ext t; simp [planarSharedFacet]
  rw [Measure.real, planarVerticalMeasure,
    Measure.map_apply hf isClosed_planarSharedFacet.measurableSet, hpre, Real.volume_Icc]; norm_num

/-- Non-vacuity witness for `IsGhostPenaltyCellPair` and `ghostPenaltyFaces` on `planarMesh`. -/
theorem isGhostPenaltyCellPair_planarCells :
    let Ω_sub : Set PlanarPt := {x | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
    let Γ : Set PlanarPt := {x | x 0 = -1 / 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let bdry : Set PlanarPt := {x | x 0 = -1 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1}
    IsGhostPenaltyCellPair planarMesh Ω_sub Γ bdry planarLeftCell planarRightCell ∧
      planarSharedFacet ∈ ghostPenaltyFaces planarMesh Ω_sub Γ bdry := by
  intro Ω_sub Γ bdry
  have hp : IsGhostPenaltyCellPair planarMesh Ω_sub Γ bdry planarLeftCell planarRightCell := by
    refine ⟨?_, ?_, planarLeftCell_ne_planarRightCell, ?_, ?_, Or.inl ?_⟩
    · rw [mem_activeSubmesh_iff]
      refine ⟨by simp [planarMesh], ⟨WithLp.toLp 2 ![-1 / 4, 1 / 2], ?_⟩⟩
      simp only [planarLeftCell, Ω_sub, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
    · rw [mem_activeSubmesh_iff]; refine ⟨by simp [planarMesh], ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_⟩⟩
      simp only [planarRightCell, Ω_sub, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
    · rw [closure_planarLeftCell_inter_closure_planarRightCell]
      refine ⟨WithLp.toLp 2 ![0, 1 / 2], ?_⟩
      simp only [planarSharedFacet, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
    · rw [closure_planarLeftCell_inter_closure_planarRightCell]; intro hsub
      have hbd := hsub (show WithLp.toLp 2 ![0, 1 / 2] ∈ planarSharedFacet by
        simp only [planarSharedFacet, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
      simp only [bdry, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hbd; norm_num at hbd
    · refine ⟨WithLp.toLp 2 ![-1 / 2, 1 / 2], ?_⟩
      simp only [planarLeftCell, Γ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  exact ⟨hp, mem_ghostPenaltyFaces_iff.mpr
    ⟨planarLeftCell, planarRightCell, hp, closure_planarLeftCell_inter_closure_planarRightCell⟩⟩

/-- `planarQuadraticKink` is continuous and piecewise `P₂` on `planarLeftCell, planarRightCell`. -/
theorem continuous_and_poly_planarQuadraticKink :
    Continuous planarQuadraticKink ∧
      Set.EqOn planarQuadraticKink (0 : PlanarPt → ℝ) planarLeftCell ∧
      ∃ q ∈ Module.polyFunSubmodule PlanarPt 2, Set.EqOn planarQuadraticKink q planarRightCell := by
  refine ⟨(continuous_const.max (PiLp.continuous_apply 2 _ 0)).pow 2,
    fun x hx ↦ by simp [planarQuadraticKink, max_eq_left hx.1.2],
    ⟨fun x ↦ (x 0) ^ 2, ?_, fun x hx ↦ by simp [planarQuadraticKink, max_eq_right hx.1.1]⟩⟩
  exact Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.X (0 : Fin 2) ^ 2,
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 _).mpr
      (by simp [MvPolynomial.totalDegree_X_pow]), fun x ↦ by simp⟩

/-- `planarLinearHinge` is continuous and piecewise `P₁` on `planarLeftCell, planarRightCell`. -/
theorem continuous_and_poly_planarLinearHinge :
    Continuous planarLinearHinge ∧
      Set.EqOn planarLinearHinge (0 : PlanarPt → ℝ) planarLeftCell ∧
      ∃ q ∈ Module.polyFunSubmodule PlanarPt 1, Set.EqOn planarLinearHinge q planarRightCell := by
  refine ⟨continuous_const.max (PiLp.continuous_apply 2 _ 0),
    fun x hx ↦ by simp [planarLinearHinge, max_eq_left hx.1.2],
    ⟨fun x ↦ x 0, ?_, fun x hx ↦ by simp [planarLinearHinge, max_eq_right hx.1.1]⟩⟩
  exact Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.X (0 : Fin 2),
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr
      (MvPolynomial.totalDegree_X (0 : Fin 2)).le, fun x ↦ by simp⟩

private lemma cellNormalDeriv_planarLeftCell_of_eqOn_zero {m : ℕ} {φ : PlanarPt → ℝ}
    (hφ : Set.EqOn φ (0 : PlanarPt → ℝ) planarLeftCell) {x : PlanarPt}
    (hx : x ∈ planarSharedFacet) (n : PlanarPt) : cellNormalDeriv m φ planarLeftCell n x = 0 := by
  have hxL : x ∈ closure planarLeftCell :=
    (closure_planarLeftCell_inter_closure_planarRightCell.symm ▸ hx).1
  have heq : Set.EqOn φ (0 : PlanarPt → ℝ) (closure planarLeftCell) :=
    isClosed_planarLeftCell.closure_eq.symm ▸ hφ
  rw [cellNormalDeriv_def, iteratedFDerivWithin_congr heq hxL m, iteratedFDerivWithin_zero]; rfl

private lemma fderiv_coord0_sq (x : PlanarPt) :
    fderiv ℝ (fun y : PlanarPt ↦ ((EuclideanSpace.proj (0 : Fin 2) : PlanarPt →L[ℝ] ℝ) y) ^ 2) x =
      (2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : PlanarPt →L[ℝ] ℝ) := by
  let L₀ : PlanarPt →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [((L₀.hasFDerivAt (x := x)).pow 2).fderiv]; simp [L₀]

private lemma faceNormalJumpInner_planarSharedFacet_of_eq {m : ℕ} {φ : PlanarPt → ℝ} {c : ℝ}
    (hjump : ∀ x ∈ planarSharedFacet, normalDerivJump m φ planarLeftCell planarRightCell
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x = c) :
    faceNormalJumpInner planarVerticalMeasure planarSharedFacet planarLeftCell planarRightCell
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) m φ φ = c ^ 2 := by
  have hint : ∀ x ∈ planarSharedFacet,
      ⟪normalDerivJump m φ planarLeftCell planarRightCell
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x,
        normalDerivJump m φ planarLeftCell planarRightCell
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x⟫_ℝ = c ^ 2 :=
    fun x hx ↦ by rw [hjump x hx, RCLike.inner_apply, conj_trivial]; ring
  rw [faceNormalJumpInner_def, setIntegral_congr_fun isClosed_planarSharedFacet.measurableSet hint,
    setIntegral_const, planarVerticalMeasure_real_planarSharedFacet, smul_eq_mul, one_mul]

/-- First-order normal jump inner product of `planarQuadraticKink` across `planarSharedFacet`
along `e₁` vanishes identically. -/
theorem faceNormalJumpInner_one_planarQuadraticKink (σ : Measure PlanarPt) :
    faceNormalJumpInner σ planarSharedFacet planarLeftCell planarRightCell
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 planarQuadraticKink planarQuadraticKink =
      0 := by
  let e₁ : PlanarPt := EuclideanSpace.single 0 1
  let L₀ : PlanarPt →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hxR : x ∈ closure planarRightCell :=
    (closure_planarLeftCell_inter_closure_planarRightCell.symm ▸ hx).2
  have hright : cellNormalDeriv 1 planarQuadraticKink planarRightCell e₁ x = 0 := by
    let q : PlanarPt → ℝ := fun y ↦ (L₀ y) ^ 2
    have heq : Set.EqOn planarQuadraticKink q (closure planarRightCell) := by
      rw [isClosed_planarRightCell.closure_eq]
      intro y hy; simp [planarQuadraticKink, q, L₀, max_eq_right hy.1.1]
    have hq : ContDiff ℝ 1 q := (L₀.contDiff (n := 1)).pow 2
    rw [cellNormalDeriv_def, iteratedFDerivWithin_congr heq hxR 1,
      iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_planarRightCell hq.contDiffAt hxR,
      iteratedFDeriv_one_apply, fderiv_coord0_sq x]; simp [hx.1]
  rw [normalDerivJump_def,
    cellNormalDeriv_planarLeftCell_of_eqOn_zero continuous_and_poly_planarQuadraticKink.2.1 hx e₁,
    hright, sub_self, inner_zero_left]

/-- Second-order normal jump inner product of `planarQuadraticKink` across `planarSharedFacet`
along `e₁` equals `4 > 0`. -/
theorem faceNormalJumpInner_two_planarQuadraticKink :
    faceNormalJumpInner planarVerticalMeasure planarSharedFacet planarLeftCell planarRightCell
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 2 planarQuadraticKink planarQuadraticKink =
      4 := by
  let e₁ : PlanarPt := EuclideanSpace.single 0 1
  let L₀ : PlanarPt →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine (faceNormalJumpInner_planarSharedFacet_of_eq (c := -2) fun x hx ↦ ?_).trans (by norm_num)
  have hxR : x ∈ closure planarRightCell :=
    (closure_planarLeftCell_inter_closure_planarRightCell.symm ▸ hx).2
  have hright : cellNormalDeriv 2 planarQuadraticKink planarRightCell e₁ x = 2 := by
    let q : PlanarPt → ℝ := fun y ↦ (L₀ y) ^ 2
    have heq : Set.EqOn planarQuadraticKink q (closure planarRightCell) := by
      rw [isClosed_planarRightCell.closure_eq]
      intro y hy; simp [planarQuadraticKink, q, L₀, max_eq_right hy.1.1]
    have hq : ContDiff ℝ 2 q := (L₀.contDiff (n := 2)).pow 2
    let T : PlanarPt →L[ℝ] (PlanarPt [×1]→L[ℝ] ℝ) :=
      ((2 : ℝ) • L₀).smulRight ((continuousMultilinearCurryFin1 ℝ PlanarPt ℝ).symm L₀)
    have hq1 : iteratedFDeriv ℝ 1 q = ⇑T := by
      ext y v; rw [iteratedFDeriv_one_apply, fderiv_coord0_sq y]; simp [T, L₀]
    rw [cellNormalDeriv_def, iteratedFDerivWithin_congr heq hxR 2,
      iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_planarRightCell hq.contDiffAt hxR,
      iteratedFDeriv_succ_apply_left (n := 1), hq1, T.fderiv]; simp [Fin.tail, T, L₀, e₁]
  rw [normalDerivJump_def,
    cellNormalDeriv_planarLeftCell_of_eqOn_zero continuous_and_poly_planarQuadraticKink.2.1 hx e₁,
    hright, zero_sub]

/-- On `planarCellPairs`, `weightedGhostPenaltyP1` vanishes identically on `planarQuadraticKink`. -/
theorem weightedGhostPenaltyP1_planarQuadraticKink_eq_zero (μ : Measure PlanarPt)
    (Ω_sub : Set PlanarPt) (γ wmax scale : ℝ) :
    weightedGhostPenaltyP1 μ (fun _ ↦ planarVerticalMeasure)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) planarCellPairs Ω_sub γ wmax scale
      planarQuadraticKink planarQuadraticKink = 0 := by
  rw [weightedGhostPenaltyP1_def, planarCellPairs, Finset.sum_cons, Finset.sum_singleton]
  simp [closure_planarLeftCell_inter_closure_planarRightCell,
    closure_planarRightCell_inter_closure_planarLeftCell,
    faceNormalJumpInner_swap_cells, faceNormalJumpInner_one_planarQuadraticKink]

/-- Strict positivity of `weightedGhostPenaltyP2` on `planarQuadraticKink` for `γ, wmax, h > 0`. -/
theorem weightedGhostPenaltyP2_planarQuadraticKink_pos (μ : Measure PlanarPt)
    (Ω_sub : Set PlanarPt) {γ wmax h : ℝ} (hγ : 0 < γ) (hw : 0 < wmax) (hh : 0 < h) :
    0 < weightedGhostPenaltyP2 μ (fun _ ↦ planarVerticalMeasure)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) planarCellPairs Ω_sub γ wmax h
      planarQuadraticKink planarQuadraticKink := by
  rw [weightedGhostPenaltyP2_def, planarCellPairs, Finset.sum_cons, Finset.sum_singleton]
  simp only [closure_planarLeftCell_inter_closure_planarRightCell,
    closure_planarRightCell_inter_closure_planarLeftCell, faceNormalJumpInner_swap_cells,
    faceNormalJumpInner_one_planarQuadraticKink, faceNormalJumpInner_two_planarQuadraticKink]
  have hw₁ := cutGhostWeight_pos hw (cellCutRatio μ Ω_sub planarLeftCell)
  have hw₂ := cutGhostWeight_pos hw (cellCutRatio μ Ω_sub planarRightCell); positivity

/-- First-order normal jump inner product of `planarLinearHinge` across `planarSharedFacet`
equals `1 > 0`. -/
theorem faceNormalJumpInner_one_planarLinearHinge :
    faceNormalJumpInner planarVerticalMeasure planarSharedFacet planarLeftCell planarRightCell
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 planarLinearHinge planarLinearHinge = 1 := by
  let e₁ : PlanarPt := EuclideanSpace.single 0 1
  let L₀ : PlanarPt →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine (faceNormalJumpInner_planarSharedFacet_of_eq (c := -1) fun x hx ↦ ?_).trans (by norm_num)
  have hxR : x ∈ closure planarRightCell :=
    (closure_planarLeftCell_inter_closure_planarRightCell.symm ▸ hx).2
  have hright : cellNormalDeriv 1 planarLinearHinge planarRightCell e₁ x = 1 := by
    have heq : Set.EqOn planarLinearHinge L₀ (closure planarRightCell) := by
      rw [isClosed_planarRightCell.closure_eq]
      intro y hy; simp [planarLinearHinge, L₀, max_eq_right hy.1.1]
    rw [cellNormalDeriv_def, iteratedFDerivWithin_congr heq hxR 1,
      iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_planarRightCell
        (L₀.contDiff (n := 1)).contDiffAt hxR,
      iteratedFDeriv_one_apply, L₀.fderiv]; simp [L₀, e₁]
  rw [normalDerivJump_def,
    cellNormalDeriv_planarLeftCell_of_eqOn_zero continuous_and_poly_planarLinearHinge.2.1 hx e₁,
    hright, zero_sub]

/-- Strict positivity of `weightedGhostPenaltyP1` on `planarLinearHinge` for `γ, wmax, s > 0`. -/
theorem weightedGhostPenaltyP1_planarLinearHinge_pos (μ : Measure PlanarPt)
    (Ω_sub : Set PlanarPt) {γ wmax scale : ℝ} (hγ : 0 < γ) (hw : 0 < wmax) (hs : 0 < scale) :
    0 < weightedGhostPenaltyP1 μ (fun _ ↦ planarVerticalMeasure)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) planarCellPairs Ω_sub γ wmax scale
      planarLinearHinge planarLinearHinge := by
  rw [weightedGhostPenaltyP1_def, planarCellPairs, Finset.sum_cons, Finset.sum_singleton]
  simp only [closure_planarLeftCell_inter_closure_planarRightCell,
    closure_planarRightCell_inter_closure_planarLeftCell, faceNormalJumpInner_swap_cells,
    faceNormalJumpInner_one_planarLinearHinge]
  have hw₁ := cutGhostWeight_pos hw (cellCutRatio μ Ω_sub planarLeftCell)
  have hw₂ := cutGhostWeight_pos hw (cellCutRatio μ Ω_sub planarRightCell); positivity

end PlanarWitnesses

end FiniteElement
