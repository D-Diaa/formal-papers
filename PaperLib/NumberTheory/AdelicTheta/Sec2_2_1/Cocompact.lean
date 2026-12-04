/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public import PaperLib.MeasureTheory.Geometric.Kirchheim
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# Cocompact discrete subgroups, finite-dimensional seminorms, and uniform separation

This file characterizes full `ℤ`-lattices in finite-dimensional real normed spaces as discrete
cocompact subgroups, records rank and basis existence consequences (including for `Fin N → ℝ`),
records the ambient-norm upper bound for positive-definite seminorms on finite-dimensional real
normed spaces (reusing `Seminorm.exists_le_mul_norm`, `Seminorm.exists_pos_mul_norm_le`, and
`Seminorm.continuous_of_finiteDimensional` from `PaperLib.MeasureTheory.Geometric.Kirchheim`
and `TauCeti.Topology.Algebra.Module.FiniteDimension`), and proves uniform positive separation
between compact sets and their complements inside discrete subgroups.

## Main declarations

* `ZLattice.isZLattice_of_compactSpace_quotient`: a discrete `ℤ`-submodule of a finite-dimensional
  real normed space with compact quotient is a full `ℤ`-lattice.
* `ZLattice.isZLattice_iff_compactSpace_quotient`: equivalence between `IsZLattice ℝ Γ` and
  `CompactSpace (E ⧸ Γ.toAddSubgroup)` for a discrete `ℤ`-submodule `Γ`.
* `ZLattice.isZLattice_toIntSubmodule_of_compactSpace_quotient`: additive-subgroup variant of
  cocompactness implying full lattice structure.
* `ZLattice.rank_of_compactSpace_quotient`, `ZLattice.exists_basis_of_compactSpace_quotient`:
  rank formula and existence of a `ℤ`-basis for discrete cocompact `ℤ`-submodules.
* `ZLattice.rank_pi_of_compactSpace_quotient`, `ZLattice.exists_basis_pi_of_compactSpace_quotient`:
  specializations to `Fin N → ℝ`.
* `ZLattice.pi_norm_eq_sup'_abs`: supremum-of-absolute-values formula for the norm on `Fin N → ℝ`.
* `Seminorm.exists_norm_le_mul`: upper bound on the ambient norm by a positive multiple of any
  positive-definite real seminorm on a finite-dimensional real normed space.
* `ZLattice.isClosed_subset_of_discreteTopology`: every subset of a discrete `ℤ`-submodule in a
  `T₁` topological additive group is closed.
* `ZLattice.exists_pos_le_norm_sub_of_notMem`, `ZLattice.exists_pos_le_norm_add_of_notMem_neg`,
  `ZLattice.exists_pos_le_seminorm_sub_of_notMem`,
  `ZLattice.exists_pos_le_seminorm_add_of_notMem_neg`: uniform positive separation of compact sets
  from the complement inside a discrete subgroup, measured by the ambient norm or any
  positive-definite seminorm.
-/

public section

namespace ZLattice

section Cocompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A discrete `ℤ`-submodule of a finite-dimensional real normed space whose additive quotient is
compact spans the ambient space over `ℝ`, hence is a full `ℤ`-lattice. -/
theorem isZLattice_of_compactSpace_quotient (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [CompactSpace (E ⧸ Γ.toAddSubgroup)] : IsZLattice ℝ Γ := by
  refine ⟨by_contra fun hne ↦ ?_⟩
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (Submodule.span ℝ (Γ : Set E))
    (lt_top_iff_ne_top.mpr hne)
  have hle : Γ.toAddSubgroup ≤ φ.toAddMonoidHom.ker := by
    intro x hx
    exact LinearMap.mem_ker.mp (hφ_ker (Submodule.subset_span hx))
  let ψ : E ⧸ Γ.toAddSubgroup →+ ℝ := QuotientAddGroup.lift Γ.toAddSubgroup φ.toAddMonoidHom hle
  have hψ_cont : Continuous ψ := by
    refine (QuotientAddGroup.isQuotientMap_mk Γ.toAddSubgroup).continuous_iff.mpr ?_
    change Continuous φ
    exact LinearMap.continuous_of_finiteDimensional φ
  have hψ_surj : Function.Surjective ψ := by
    obtain ⟨v, hv⟩ : ∃ v : E, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ_ne (LinearMap.ext h)
    intro r
    refine ⟨QuotientAddGroup.mk ((r / φ v) • v), ?_⟩
    change φ ((r / φ v) • v) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have hcompact : IsCompact (Set.univ : Set ℝ) := by
    rw [← Set.range_eq_univ.mpr hψ_surj]
    exact isCompact_range hψ_cont
  exact NoncompactSpace.noncompact_univ hcompact

/-- A discrete `ℤ`-submodule of a finite-dimensional real normed space is a full `ℤ`-lattice if and
only if the additive quotient `E ⧸ Γ.toAddSubgroup` is compact. -/
theorem isZLattice_iff_compactSpace_quotient (Γ : Submodule ℤ E) [DiscreteTopology Γ] :
    IsZLattice ℝ Γ ↔ CompactSpace (E ⧸ Γ.toAddSubgroup) :=
  ⟨fun _ ↦ Submodule.instCompactSpaceQuotientToAddSubgroup Γ,
    fun _ ↦ isZLattice_of_compactSpace_quotient Γ⟩

/-- A discrete additive subgroup of a finite-dimensional real normed space with compact quotient
defines a full `ℤ`-lattice via `AddSubgroup.toIntSubmodule`. -/
theorem isZLattice_toIntSubmodule_of_compactSpace_quotient (H : AddSubgroup E)
    [DiscreteTopology H] [CompactSpace (E ⧸ H)] :
    let _ : DiscreteTopology H.toIntSubmodule := ‹DiscreteTopology H›
    IsZLattice ℝ H.toIntSubmodule := by
  have : DiscreteTopology H.toIntSubmodule := ‹DiscreteTopology H›
  have : CompactSpace (E ⧸ H.toIntSubmodule.toAddSubgroup) :=
    AddSubgroup.toIntSubmodule_toAddSubgroup H ▸ ‹CompactSpace (E ⧸ H)›
  exact isZLattice_of_compactSpace_quotient H.toIntSubmodule

/-- A discrete cocompact `ℤ`-submodule of a finite-dimensional real normed space has `ℤ`-rank equal
to the real dimension of the ambient space. -/
theorem rank_of_compactSpace_quotient (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [CompactSpace (E ⧸ Γ.toAddSubgroup)] : Module.finrank ℤ Γ = Module.finrank ℝ E := by
  have : IsZLattice ℝ Γ := isZLattice_of_compactSpace_quotient Γ
  exact ZLattice.rank ℝ Γ

/-- A discrete cocompact `ℤ`-submodule of a finite-dimensional real normed space admits a `ℤ`-basis
indexed by `Fin (Module.finrank ℝ E)`. -/
theorem exists_basis_of_compactSpace_quotient (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [CompactSpace (E ⧸ Γ.toAddSubgroup)] :
    Nonempty (Module.Basis (Fin (Module.finrank ℝ E)) ℤ Γ) := by
  have : IsZLattice ℝ Γ := isZLattice_of_compactSpace_quotient Γ
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  exact ⟨Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)⟩

/-- A discrete cocompact `ℤ`-submodule of `Fin N → ℝ` has `ℤ`-rank `N`. -/
theorem rank_pi_of_compactSpace_quotient {N : ℕ} (Γ : Submodule ℤ (Fin N → ℝ))
    [DiscreteTopology Γ] [CompactSpace ((Fin N → ℝ) ⧸ Γ.toAddSubgroup)] :
    Module.finrank ℤ Γ = N := by
  rw [rank_of_compactSpace_quotient Γ, Module.finrank_fin_fun]

/-- A discrete cocompact `ℤ`-submodule of `Fin N → ℝ` admits a `ℤ`-basis indexed by `Fin N`. -/
theorem exists_basis_pi_of_compactSpace_quotient {N : ℕ} (Γ : Submodule ℤ (Fin N → ℝ))
    [DiscreteTopology Γ] [CompactSpace ((Fin N → ℝ) ⧸ Γ.toAddSubgroup)] :
    Nonempty (Module.Basis (Fin N) ℤ Γ) := by
  obtain ⟨b⟩ := exists_basis_of_compactSpace_quotient Γ
  exact ⟨b.reindex (finCongr (Module.finrank_fin_fun ℝ))⟩

end Cocompact

/-- On `Fin N → ℝ` with `0 < N`, the sup-norm equals the finite supremum of the coordinate absolute
values. -/
theorem pi_norm_eq_sup'_abs {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ‖x‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      fun i ↦ |x i| := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x i

end ZLattice

namespace Seminorm

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, the ambient norm is bounded by a positive multiple
of any positive-definite real seminorm. -/
theorem exists_norm_le_mul (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ C > 0, ∀ x : E, ‖x‖ ≤ C * p x := by
  obtain ⟨c, _, hc, _, hle⟩ := p.exists_pos_mul_norm_le hp
  refine ⟨c⁻¹, inv_pos.mpr hc, fun x ↦ ?_⟩
  exact (le_inv_mul_iff₀ hc).mpr (hle x).1

end FiniteDimensional

end Seminorm

namespace ZLattice

open scoped Pointwise

/-- Every subset of a discrete `ℤ`-submodule of a `T₁` topological additive group is closed. -/
theorem isClosed_subset_of_discreteTopology {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T1Space E] {Γ : Submodule ℤ E} [DiscreteTopology Γ]
    {S : Set E} (hS : S ⊆ (Γ : Set E)) : IsClosed S := by
  have hΓ_disc : DiscreteTopology Γ.toAddSubgroup := ‹DiscreteTopology Γ›
  have hΓ_closed : IsClosed (Γ : Set E) := by
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  have hemb : Topology.IsClosedEmbedding ((↑) : Γ → E) :=
    hΓ_closed.isClosedEmbedding_subtypeVal
  have hrange : S ⊆ Set.range ((↑) : Γ → E) := fun x hx ↦ ⟨⟨x, hS hx⟩, rfl⟩
  exact (hemb.isClosed_iff_preimage_isClosed hrange).mpr (isClosed_discrete _)

/-- A compact subset `K` of a normed additive commutative group is uniformly separated in norm from
the complement `(Γ : Set E) \ K` inside any discrete `ℤ`-submodule `Γ`. -/
theorem exists_pos_le_norm_sub_of_notMem {E : Type*} [NormedAddCommGroup E] (Γ : Submodule ℤ E)
    [DiscreteTopology Γ] {K : Set E} (hK : IsCompact K) :
    ∃ δ > 0, ∀ ξ ∈ (Γ : Set E) \ K, ∀ x ∈ K, δ ≤ ‖ξ - x‖ := by
  have hclosed : IsClosed ((Γ : Set E) \ K) :=
    isClosed_subset_of_discreteTopology Set.sdiff_subset
  have hsub : K ⊆ ((Γ : Set E) \ K)ᶜ := fun x hx hmem ↦ hmem.2 hx
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hclosed.isOpen_compl hsub
  refine ⟨δ, hδ, fun ξ hξ x hx ↦ ?_⟩
  refine le_of_not_gt fun hlt ↦ ?_
  have hmem : ξ ∈ Metric.thickening δ K :=
    Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_eq_norm]⟩
  exact hthick hmem hξ

/-- A compact subset `K` of a normed additive commutative group satisfies a uniform positive lower
bound on `‖ξ + x‖` for `ξ ∈ (Γ : Set E) \ (-K)` and `x ∈ K`, for any discrete `ℤ`-submodule `Γ`. -/
theorem exists_pos_le_norm_add_of_notMem_neg {E : Type*} [NormedAddCommGroup E] (Γ : Submodule ℤ E)
    [DiscreteTopology Γ] {K : Set E} (hK : IsCompact K) :
    ∃ δ > 0, ∀ ξ ∈ (Γ : Set E) \ (-K), ∀ x ∈ K, δ ≤ ‖ξ + x‖ := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_sub_of_notMem Γ hK.neg
  refine ⟨δ, hδ, fun ξ hξ x hx ↦ ?_⟩
  have hneg : -x ∈ -K := Set.neg_mem_neg.mpr hx
  simpa only [sub_neg_eq_add] using hsep ξ hξ (-x) hneg

/-- A compact subset `K` of a finite-dimensional real normed space is uniformly separated from
`(Γ : Set E) \ K` with respect to any positive-definite real seminorm `p`. -/
theorem exists_pos_le_seminorm_sub_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ] {K : Set E}
    (hK : IsCompact K) (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ δ > 0, ∀ ξ ∈ (Γ : Set E) \ K, ∀ x ∈ K, δ ≤ p (ξ - x) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_sub_of_notMem Γ hK
  obtain ⟨c, _, hc, _, hcp⟩ := p.exists_pos_mul_norm_le hp
  refine ⟨c * δ, mul_pos hc hδ, fun ξ hξ x hx ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (hsep ξ hξ x hx) hc.le).trans (hcp (ξ - x)).1

/-- A compact subset `K` of a finite-dimensional real normed space satisfies a uniform positive
lower bound on `p (ξ + x)` for `ξ ∈ (Γ : Set E) \ (-K)` and `x ∈ K`, for any discrete
`ℤ`-submodule `Γ` and positive-definite real seminorm `p`. -/
theorem exists_pos_le_seminorm_add_of_notMem_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    {K : Set E} (hK : IsCompact K) (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ δ > 0, ∀ ξ ∈ (Γ : Set E) \ (-K), ∀ x ∈ K, δ ≤ p (ξ + x) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_add_of_notMem_neg Γ hK
  obtain ⟨c, _, hc, _, hcp⟩ := p.exists_pos_mul_norm_le hp
  refine ⟨c * δ, mul_pos hc hδ, fun ξ hξ x hx ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (hsep ξ hξ x hx) hc.le).trans (hcp (ξ + x)).1

end ZLattice
