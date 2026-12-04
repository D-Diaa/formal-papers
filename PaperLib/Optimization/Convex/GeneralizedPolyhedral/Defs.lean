module

public import Mathlib.Analysis.LocallyConvex.Basic
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_3_3P1.QuasiComplete

/-!
# Generalized Polyhedral Convex Sets, Functions, and Multifunctions in Locally Convex Spaces

This module develops generalized polyhedral convexity in real topological and locally convex
topological vector spaces following Bonnans–Shapiro (2000), Zălinescu (2002), Luan–Yao–Yen (2017),
and Mordukhovich–Nam (2022). Intersecting a classical polyhedral convex set
(`TauCeti.IsConvexPolyhedron`) with a closed affine subspace yields generalized polyhedral convex
sets (`PaperLib.Convex.IsGenConvexPolyhedron`), generalized polyhedral convex extended-real
functions (`PaperLib.Convex.IsGenPolyhedralConvexFun`), and generalized polyhedral and generalized
polyhedral convex multifunctions (`PaperLib.SetValuedMap.IsGenPolyhedral`,
`PaperLib.SetValuedMap.IsGenPolyhedralConvex`).

## Main definitions

* `PaperLib.Convex.IsGenConvexPolyhedron`: generalized polyhedral convex sets cut out by finitely
  many continuous linear inequalities intersected with a closed affine subspace.
* `PaperLib.Convex.IsPolyhedralConvexFun`, `PaperLib.Convex.IsGenPolyhedralConvexFun`: polyhedral
  and generalized polyhedral convex extended-real functions via epigraph polyhedrality.
* `PaperLib.SetValuedMap.range`, `PaperLib.SetValuedMap.IsGenPolyhedral`,
  `PaperLib.SetValuedMap.IsPolyhedralConvex`, `PaperLib.SetValuedMap.IsGenPolyhedralConvex`:
  multifunction range and generalized polyhedral / polyhedral convex multifunctions.
* `PaperLib.Convex.evenSupportLp2`: infinite-codimensional closed subspace benchmark in
  $\ell^2(\mathbb{N}; \mathbb{R})$.

## Main results

* Closed subspaces, quotients, and dual extensions:
  `PaperLib.Submodule.instLocallyConvexSpaceQuotient`,
  `PaperLib.ContinuousLinearMap.exists_extension_strongDual`,
  `PaperLib.Submodule.isClosed_sup_of_finiteDimensional`,
  `PaperLib.Submodule.isClosed_sup_of_finiteDimensional_quotient`,
  `PaperLib.Submodule.finiteDimensional_quotient_sup`.
* Polyhedral and generalized polyhedral convex sets:
  `PaperLib.Convex.isConvexPolyhedron_setOf_forall_strongDual_le`,
  `PaperLib.Convex.isConvexPolyhedron_iff_exists_strongDual_le`,
  `PaperLib.Convex.isGenConvexPolyhedron_of_isConvexPolyhedron`,
  `PaperLib.Convex.isGenConvexPolyhedron_empty`, `PaperLib.Convex.isGenConvexPolyhedron_univ`,
  `PaperLib.Convex.isGenConvexPolyhedron_affineSubspace_of_isClosed`,
  `PaperLib.Convex.isGenConvexPolyhedron_submodule_of_isClosed`,
  `PaperLib.Convex.IsGenConvexPolyhedron.isClosed`,
  `PaperLib.Convex.IsGenConvexPolyhedron.convex`,
  `PaperLib.Convex.isGenConvexPolyhedron_iff_exists_isConvexPolyhedron_inter`,
  `PaperLib.Convex.isGenConvexPolyhedron_setOf_continuousLinearMap_eq_and_le`,
  `PaperLib.Convex.IsGenConvexPolyhedron.exists_continuousLinearMap_eq_and_le`,
  `PaperLib.Convex.isGenConvexPolyhedron_iff_isConvexPolyhedron_of_finiteDimensional`,
  `PaperLib.Convex.IsGenConvexPolyhedron.inter`, `PaperLib.Convex.IsGenConvexPolyhedron.prod`,
  `PaperLib.Convex.IsGenConvexPolyhedron.vadd`,
  `PaperLib.Convex.IsGenConvexPolyhedron.preimage_continuousLinearMap`,
  `PaperLib.Convex.IsGenConvexPolyhedron.preimage_continuousAffineMap`.
* Functions and multifunctions:
  `PaperLib.VariationalAnalysis.isClosed_epigraph_iff_lowerSemicontinuous`,
  `PaperLib.VariationalAnalysis.nonempty_epigraph_of_isProper`,
  `PaperLib.SetValuedMap.range_eq_snd_image_graph`, `PaperLib.SetValuedMap.range_inv`,
  `PaperLib.SetValuedMap.dom_inv`, `PaperLib.SetValuedMap.range_eq_image_univ`,
  `PaperLib.SetValuedMap.image_inv_eq_preimage`,
  `PaperLib.SetValuedMap.isGenPolyhedralConvex_of_graph_eq`,
  `PaperLib.SetValuedMap.IsGenPolyhedralConvex.exists_graph_eq`.
* Infinite-dimensional separation benchmark in $\ell^2(\mathbb{N}; \mathbb{R})$:
  `PaperLib.Convex.isGenConvexPolyhedron_evenSupportLp2`,
  `PaperLib.Convex.not_isConvexPolyhedron_evenSupportLp2`.

## References

* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000.
  DOI: `10.1007/978-1-4612-1394-9`.
* C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002.
  DOI: `10.1142/5021`.
* N. N. Luan, J.-C. Yao, and N. D. Yen, "On Some Generalized Polyhedral Convex Constructions",
  *Numerical Functional Analysis and Optimization* 39 (2018), 537–570.
  DOI: `10.1080/01630563.2017.1387863`.
* B. S. Mordukhovich and N. M. Nam, *Convex Analysis and Beyond*, Springer, 2022.
  DOI: `10.1007/978-3-030-94785-9`.
-/

public section

open Filter Set Topology
open scoped Pointwise ENNReal lp

universe u v

namespace PaperLib

/-! ### Closed Subspaces, Quotients, and Dual Extensions -/

section SubspacesAndQuotients

namespace Submodule

/-- The quotient `X ⧸ X₀` of a real locally convex topological additive group `X` by a submodule
`X₀` carries a canonical `LocallyConvexSpace ℝ` structure. -/
scoped instance instLocallyConvexSpaceQuotient {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [LocallyConvexSpace ℝ X] (X₀ : _root_.Submodule ℝ X) :
    LocallyConvexSpace ℝ (X ⧸ X₀) :=
  _root_.Submodule.locallyConvexSpace_quotient X₀

/-- In a real topological vector space `X`, the sum `X₀ ⊔ F` of a closed submodule `X₀` and a
finite-dimensional submodule `F` is closed in `X`. -/
theorem isClosed_sup_of_finiteDimensional {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {X₀ F : _root_.Submodule ℝ X} (hX₀ : IsClosed (X₀ : Set X)) [FiniteDimensional ℝ F] :
    IsClosed ((X₀ ⊔ F : _root_.Submodule ℝ X) : Set X) :=
  _root_.Submodule.isClosed_sup_finiteDimensional X₀ F hX₀

/-- In a real topological vector space `X`, if `X₀` is a closed submodule of finite codimension
(`FiniteDimensional ℝ (X ⧸ X₀)`), then `X₀ ⊔ K` is closed in `X` for every submodule `K`. -/
theorem isClosed_sup_of_finiteDimensional_quotient {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {X₀ : _root_.Submodule ℝ X} (hX₀ : IsClosed (X₀ : Set X)) [FiniteDimensional ℝ (X ⧸ X₀)]
    (K : _root_.Submodule ℝ X) :
    IsClosed ((X₀ ⊔ K : _root_.Submodule ℝ X) : Set X) :=
  _root_.Submodule.isClosed_mono_of_finiteDimensional_quotient hX₀ le_sup_left

/-- If `X₀` is a submodule of finite codimension in a real vector space `X`, then `X₀ ⊔ K` also
has finite codimension for every submodule `K` of `X`. -/
theorem finiteDimensional_quotient_sup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (X₀ K : _root_.Submodule ℝ X) [FiniteDimensional ℝ (X ⧸ X₀)] :
    FiniteDimensional ℝ (X ⧸ (X₀ ⊔ K)) :=
  Module.Finite.of_surjective (_root_.Submodule.factor (le_sup_left : X₀ ≤ X₀ ⊔ K))
    (_root_.Submodule.factor_surjective le_sup_left)

end Submodule

/-- In a real locally convex topological vector space `X`, every continuous linear functional
`ψ : StrongDual ℝ V₁` on a linear subspace `V₁` extends to `StrongDual ℝ X`. -/
theorem ContinuousLinearMap.exists_extension_strongDual {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] (V₁ : _root_.Submodule ℝ X) (ψ : StrongDual ℝ V₁) :
    ∃ ψTil : StrongDual ℝ X, ∀ v : V₁, ψTil v = ψ v :=
  StrongDual.exists_extension V₁ ψ

end SubspacesAndQuotients

open scoped PaperLib.Submodule

/-! ### Continuous-Dual Presentation of Convex Polyhedra -/

namespace Convex

section StrongDualPolyhedron

/-- The solution set `{x : X | ∀ i, xStar i x ≤ α i}` of finitely many non-strict continuous
linear inequalities in a real topological vector space is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_forall_strongDual_le {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [Finite ι] (xStar : ι → StrongDual ℝ X) (α : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : X | ∀ i, xStar i x ≤ α i} := by
  let g : ι → (X →ᴬ[ℝ] ℝ) := fun i ↦
    (xStar i).toContinuousAffineMap - ContinuousAffineMap.const ℝ X (α i)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp [g]

/-- In a real topological additive group module `X`, a subset `D` is a convex polyhedron if and
only if it is cut out by finitely many continuous linear inequalities `xStar i x ≤ α i`. -/
theorem isConvexPolyhedron_iff_exists_strongDual_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] {D : Set X} :
    TauCeti.IsConvexPolyhedron D ↔
      ∃ (m : ℕ) (xStar : Fin m → StrongDual ℝ X) (α : Fin m → ℝ),
        D = {x : X | ∀ i, xStar i x ≤ α i} := by
  rw [TauCeti.isConvexPolyhedron_iff]
  constructor
  · rintro ⟨m, g, rfl⟩
    refine ⟨m, fun i ↦ (g i).contLinear, fun i ↦ -g i 0, ?_⟩
    ext x
    refine forall_congr' fun i ↦ ?_
    have hval : (g i).contLinear x = g i x - g i 0 := by
      simpa using (g i).contLinear_apply_vsub x 0
    rw [hval]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨m, xStar, α, rfl⟩
    exact TauCeti.isConvexPolyhedron_iff.mp
      (isConvexPolyhedron_setOf_forall_strongDual_le xStar α)

end StrongDualPolyhedron

end Convex

/-! ### Generalized Polyhedral Convex Sets -/

namespace Convex

section BasicDefs

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A subset `D` of a real topological vector space `X` is a *generalized convex polyhedron*
(or *generalized polyhedral convex set*) if there exist finitely many continuous linear functionals
`xStar : Fin m → StrongDual ℝ X`, scalars `α : Fin m → ℝ`, and a closed affine subspace
`L : AffineSubspace ℝ X` such that `D = {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i}`. -/
def IsGenConvexPolyhedron (D : Set X) : Prop :=
  ∃ (m : ℕ) (xStar : Fin m → StrongDual ℝ X) (α : Fin m → ℝ) (L : AffineSubspace ℝ X),
    IsClosed (L : Set X) ∧ D = {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i}

/-- Definitional unfolding of `PaperLib.Convex.IsGenConvexPolyhedron`. -/
theorem isGenConvexPolyhedron_def (D : Set X) :
    IsGenConvexPolyhedron D =
      (∃ (m : ℕ) (xStar : Fin m → StrongDual ℝ X) (α : Fin m → ℝ) (L : AffineSubspace ℝ X),
        IsClosed (L : Set X) ∧ D = {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i}) := by
  rfl

@[grind =]
theorem isGenConvexPolyhedron_iff {D : Set X} :
    IsGenConvexPolyhedron D ↔
      ∃ (m : ℕ) (xStar : Fin m → StrongDual ℝ X) (α : Fin m → ℝ) (L : AffineSubspace ℝ X),
        IsClosed (L : Set X) ∧ D = {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i} :=
  Iff.rfl

/-- The empty set in any real topological vector space is a generalized convex polyhedron. -/
theorem isGenConvexPolyhedron_empty : IsGenConvexPolyhedron (∅ : Set X) :=
  ⟨0, Fin.elim0, Fin.elim0, ⊥, by simp, by ext x; simp⟩

/-- The whole space `Set.univ` is a generalized convex polyhedron. -/
theorem isGenConvexPolyhedron_univ : IsGenConvexPolyhedron (Set.univ : Set X) :=
  ⟨0, Fin.elim0, Fin.elim0, ⊤, by simp, by ext x; simp⟩

/-- Every closed affine subspace of `X` is a generalized convex polyhedron. -/
theorem isGenConvexPolyhedron_affineSubspace_of_isClosed {L : AffineSubspace ℝ X}
    (hL : IsClosed (L : Set X)) : IsGenConvexPolyhedron (L : Set X) :=
  ⟨0, Fin.elim0, Fin.elim0, L, hL, by ext x; simp⟩

/-- Every closed linear subspace of `X` is a generalized convex polyhedron. -/
theorem isGenConvexPolyhedron_submodule_of_isClosed {S : Submodule ℝ X}
    (hS : IsClosed (S : Set X)) : IsGenConvexPolyhedron (S : Set X) := by
  simpa using isGenConvexPolyhedron_affineSubspace_of_isClosed (L := S.toAffineSubspace)
    (by simpa using hS)

/-- Every generalized convex polyhedron is closed. -/
theorem IsGenConvexPolyhedron.isClosed {D : Set X} (hD : IsGenConvexPolyhedron D) :
    IsClosed D := by
  obtain ⟨m, xStar, α, L, hL, rfl⟩ := hD
  have hEq : {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i} =
      (L : Set X) ∩ ⋂ i, {x : X | xStar i x ≤ α i} := by
    ext x
    simp
  rw [hEq]
  exact hL.inter (isClosed_iInter fun i ↦ isClosed_le (xStar i).continuous continuous_const)

/-- Every generalized convex polyhedron is convex. -/
theorem IsGenConvexPolyhedron.convex {D : Set X} (hD : IsGenConvexPolyhedron D) :
    Convex ℝ D := by
  obtain ⟨m, xStar, α, L, _, rfl⟩ := hD
  have hEq : {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i} =
      (L : Set X) ∩ ⋂ i, {x : X | xStar i x ≤ α i} := by
    ext x
    simp
  rw [hEq]
  exact L.convex.inter
    (convex_iInter fun i ↦ (convex_Iic (α i)).linear_preimage (xStar i).toLinearMap)

/-- The intersection of two generalized convex polyhedra is a generalized convex polyhedron. -/
theorem IsGenConvexPolyhedron.inter {D₁ D₂ : Set X} (h₁ : IsGenConvexPolyhedron D₁)
    (h₂ : IsGenConvexPolyhedron D₂) : IsGenConvexPolyhedron (D₁ ∩ D₂) := by
  obtain ⟨m₁, xStar₁, α₁, L₁, hL₁, rfl⟩ := h₁
  obtain ⟨m₂, xStar₂, α₂, L₂, hL₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Sum.elim xStar₁ xStar₂ ∘ finSumFinEquiv.symm,
    Sum.elim α₁ α₂ ∘ finSumFinEquiv.symm, L₁ ⊓ L₂, ?_, ?_⟩
  · rw [AffineSubspace.coe_inf]
    exact hL₁.inter hL₂
  · ext x
    have hsum : (∀ k : Fin (m₁ + m₂),
        Sum.elim xStar₁ xStar₂ (finSumFinEquiv.symm k) x ≤
          Sum.elim α₁ α₂ (finSumFinEquiv.symm k)) ↔
        (∀ i, xStar₁ i x ≤ α₁ i) ∧ ∀ j, xStar₂ j x ≤ α₂ j :=
      ⟨fun h ↦ ⟨fun i ↦ by simpa using h (finSumFinEquiv (.inl i)),
        fun j ↦ by simpa using h (finSumFinEquiv (.inr j))⟩,
        fun ⟨h₁, h₂⟩ k ↦ by
          obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
          · simpa using h₁ i
          · simpa using h₂ j⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, AffineSubspace.coe_inf, Function.comp_apply,
      hsum]
    tauto

/-- The preimage of a generalized convex polyhedron under a continuous linear map is a
generalized convex polyhedron. -/
theorem IsGenConvexPolyhedron.preimage_continuousLinearMap {D : Set Y}
    (hD : IsGenConvexPolyhedron D) (T : X →L[ℝ] Y) :
    IsGenConvexPolyhedron (T ⁻¹' D) := by
  obtain ⟨m, yStar, α, L, hL, rfl⟩ := hD
  refine ⟨m, fun i ↦ (yStar i).comp T, α, L.comap T.toAffineMap, ?_, ?_⟩
  · rw [AffineSubspace.coe_comap]
    exact hL.preimage T.continuous
  · ext x
    simp [AffineSubspace.coe_comap]

/-- The Cartesian product of two generalized convex polyhedra is a generalized convex
polyhedron. -/
theorem IsGenConvexPolyhedron.prod {D₁ : Set X} {D₂ : Set Y}
    (h₁ : IsGenConvexPolyhedron D₁) (h₂ : IsGenConvexPolyhedron D₂) :
    IsGenConvexPolyhedron (D₁ ×ˢ D₂) := by
  have hEq : D₁ ×ˢ D₂ =
      (ContinuousLinearMap.fst ℝ X Y ⁻¹' D₁) ∩ (ContinuousLinearMap.snd ℝ X Y ⁻¹' D₂) := by
    ext ⟨x, y⟩
    simp
  rw [hEq]
  exact (h₁.preimage_continuousLinearMap _).inter (h₂.preimage_continuousLinearMap _)

end BasicDefs

section TopologicalAddGroupProps

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y]

/-- Every polyhedral convex set in a real topological additive group module is a generalized
convex polyhedron. -/
theorem isGenConvexPolyhedron_of_isConvexPolyhedron {D : Set X}
    (hD : TauCeti.IsConvexPolyhedron D) : IsGenConvexPolyhedron D := by
  obtain ⟨m, xStar, α, rfl⟩ := isConvexPolyhedron_iff_exists_strongDual_le.mp hD
  exact ⟨m, xStar, α, ⊤, by simp, by ext x; simp⟩

/-- A subset `D` of `X` is a generalized convex polyhedron if and only if `D = P ∩ L` for a
convex polyhedron `P` and a closed affine subspace `L` of `X`. -/
theorem isGenConvexPolyhedron_iff_exists_isConvexPolyhedron_inter {D : Set X} :
    IsGenConvexPolyhedron D ↔
      ∃ (P : Set X) (L : AffineSubspace ℝ X),
        TauCeti.IsConvexPolyhedron P ∧ IsClosed (L : Set X) ∧ D = P ∩ (L : Set X) := by
  constructor
  · rintro ⟨m, xStar, α, L, hL, rfl⟩
    refine ⟨{x : X | ∀ i, xStar i x ≤ α i}, L,
      isConvexPolyhedron_setOf_forall_strongDual_le xStar α, hL, ?_⟩
    ext x
    simp [and_comm]
  · rintro ⟨P, L, hP, hL, rfl⟩
    obtain ⟨m, xStar, α, rfl⟩ := isConvexPolyhedron_iff_exists_strongDual_le.mp hP
    exact ⟨m, xStar, α, L, hL, by ext x; simp [and_comm]⟩

/-- The preimage of a generalized convex polyhedron under a continuous affine map is a
generalized convex polyhedron. -/
theorem IsGenConvexPolyhedron.preimage_continuousAffineMap {D : Set Y}
    (hD : IsGenConvexPolyhedron D) (B : X →ᴬ[ℝ] Y) :
    IsGenConvexPolyhedron (B ⁻¹' D) := by
  obtain ⟨P, L, hP, hL, rfl⟩ := isGenConvexPolyhedron_iff_exists_isConvexPolyhedron_inter.mp hD
  refine isGenConvexPolyhedron_iff_exists_isConvexPolyhedron_inter.mpr
    ⟨B ⁻¹' P, L.comap B.toAffineMap, hP.preimage B, ?_, ?_⟩
  · rw [AffineSubspace.coe_comap]
    exact hL.preimage B.continuous
  · rw [AffineSubspace.coe_comap, Set.preimage_inter]
    rfl

/-- Any translate `x₀ +ᵥ D` of a generalized convex polyhedron `D` is a generalized convex
polyhedron. -/
theorem IsGenConvexPolyhedron.vadd {D : Set X} (hD : IsGenConvexPolyhedron D) (x₀ : X) :
    IsGenConvexPolyhedron (x₀ +ᵥ D) := by
  let shift : X →ᴬ[ℝ] X :=
    (ContinuousLinearMap.id ℝ X).toContinuousAffineMap - ContinuousAffineMap.const ℝ X x₀
  have hEq : x₀ +ᵥ D = shift ⁻¹' D := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_preimage, shift, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.id_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, vadd_eq_add]
    exact ⟨fun ⟨d, hd, hdx⟩ ↦ by subst hdx; simpa using hd,
      fun hx ↦ ⟨x - x₀, hx, add_sub_cancel x₀ x⟩⟩
  rw [hEq]
  exact hD.preimage_continuousAffineMap shift

/-- A set cut out by a continuous linear operator equation `A x = z` into a `T₁` topological
module `Z` together with finitely many continuous linear inequalities `xStar i x ≤ α i` is a
generalized convex polyhedron. -/
theorem isGenConvexPolyhedron_setOf_continuousLinearMap_eq_and_le {Z ι : Type*}
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z] [Finite ι]
    (A : X →L[ℝ] Z) (z : Z) (xStar : ι → StrongDual ℝ X) (α : ι → ℝ) :
    IsGenConvexPolyhedron {x : X | A x = z ∧ ∀ i, xStar i x ≤ α i} := by
  let L : AffineSubspace ℝ X := (AffineSubspace.mk' z ⊥).comap A.toAffineMap
  have hL_coe : (L : Set X) = {x : X | A x = z} := by
    ext x
    simp [L, AffineSubspace.coe_comap, sub_eq_zero]
  have hL : IsClosed (L : Set X) := by
    rw [hL_coe]
    exact isClosed_singleton.preimage A.continuous
  refine isGenConvexPolyhedron_iff_exists_isConvexPolyhedron_inter.mpr
    ⟨{x : X | ∀ i, xStar i x ≤ α i}, L,
      isConvexPolyhedron_setOf_forall_strongDual_le xStar α, hL, ?_⟩
  ext x
  simp [hL_coe, and_comm]

end TopologicalAddGroupProps

section OperatorRepresentation

/-- **Operator-equation representation of generalized convex polyhedra.** Every generalized
convex polyhedron `D` in a real locally convex topological vector space `X` admits a locally
convex Hausdorff topological vector space `Z` in the same universe, a continuous linear map
`A : X →L[ℝ] Z` (surjective whenever `D` is nonempty), `z : Z`, and finitely many continuous
linear inequalities `xStar i x ≤ α i` cutting out `D = {x | A x = z ∧ ∀ i, xStar i x ≤ α i}`. -/
theorem IsGenConvexPolyhedron.exists_continuousLinearMap_eq_and_le {X : Type u}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {D : Set X} (hD : IsGenConvexPolyhedron D) :
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module ℝ Z) (_ : TopologicalSpace Z)
      (_ : IsTopologicalAddGroup Z) (_ : ContinuousSMul ℝ Z) (_ : LocallyConvexSpace ℝ Z)
      (_ : T2Space Z) (A : X →L[ℝ] Z) (z : Z) (m : ℕ) (xStar : Fin m → StrongDual ℝ X)
      (α : Fin m → ℝ),
      (D.Nonempty → Function.Surjective A) ∧ D = {x : X | A x = z ∧ ∀ i, xStar i x ≤ α i} := by
  obtain ⟨m, xStar, α, L, hL, rfl⟩ := hD
  rcases L.eq_bot_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · let X₀ : Submodule ℝ X := ⊤
    have hX₀ : IsClosed (X₀ : Set X) := by simp [X₀]
    let A : X →L[ℝ] (X ⧸ X₀) := { toLinearMap := X₀.mkQ, cont := X₀.continuous_mkQ }
    refine ⟨X ⧸ X₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, A, 0, 1, fun _ ↦ 0, fun _ ↦ -1,
      fun _ ↦ X₀.mkQ_surjective, ?_⟩
    ext x
    simp only [AffineSubspace.bot_coe, Set.mem_empty_iff_false, false_and, Set.mem_ofPred_eq,
      Fin.forall_fin_one, zero_apply, false_iff, not_and]
    intro _
    norm_num
  · let X₀ : Submodule ℝ X := L.direction
    have hX₀ : IsClosed (X₀ : Set X) := by
      have hdir : (X₀ : Set X) = (Homeomorph.vaddConst x₀).symm '' (L : Set X) := by
        rw [AffineSubspace.coe_direction_eq_vsub_set_right hx₀]
        ext v
        simp [vsub_eq_sub, sub_eq_neg_add]
      rw [hdir]
      exact (Homeomorph.vaddConst x₀).symm.isClosed_image.mpr hL
    let A : X →L[ℝ] (X ⧸ X₀) := { toLinearMap := X₀.mkQ, cont := X₀.continuous_mkQ }
    refine ⟨X ⧸ X₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, A, A x₀, m, xStar, α, fun _ ↦ X₀.mkQ_surjective, ?_⟩
    ext x
    have hmem : x ∈ L ↔ A x = A x₀ := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub]
      change x - x₀ ∈ X₀ ↔ X₀.mkQ x = X₀.mkQ x₀
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero X₀).symm
    simp [hmem]

/-- **Finite-dimensional collapse.** In a finite-dimensional Hausdorff real topological vector
space `X`, generalized polyhedral convex sets coincide with classical polyhedral convex sets. -/
theorem isGenConvexPolyhedron_iff_isConvexPolyhedron_of_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [T2Space X] [FiniteDimensional ℝ X] {D : Set X} :
    IsGenConvexPolyhedron D ↔ TauCeti.IsConvexPolyhedron D := by
  refine ⟨fun hD ↦ ?_, isGenConvexPolyhedron_of_isConvexPolyhedron⟩
  obtain ⟨m, xStar, α, L, _, rfl⟩ := hD
  rcases L.eq_bot_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · convert TauCeti.isConvexPolyhedron_empty (E := X) using 1
    ext x
    simp
  · let X₀ : _root_.Submodule ℝ X := L.direction
    let b := Module.Basis.ofVectorSpace ℝ (X ⧸ X₀)
    let φ : Module.Basis.ofVectorSpaceIndex ℝ (X ⧸ X₀) → StrongDual ℝ X :=
      fun j ↦ LinearMap.toContinuousLinearMap ((b.coord j).comp X₀.mkQ)
    let ψ := Sum.elim φ (-φ)
    let β := Sum.elim (fun j ↦ φ j x₀) (fun j ↦ -φ j x₀)
    have hL_poly : TauCeti.IsConvexPolyhedron (L : Set X) := by
      convert isConvexPolyhedron_setOf_forall_strongDual_le ψ β using 1
      ext x
      have hmem : x ∈ (L : Set X) ↔ X₀.mkQ (x - x₀) = 0 := by
        rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub,
          ← _root_.Submodule.Quotient.mk_eq_zero]
        rfl
      rw [hmem]
      simp only [Set.mem_ofPred_eq, Sum.forall, ψ, β, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        neg_apply]
      constructor
      · intro hx
        have hφ : ∀ j, φ j x = φ j x₀ := fun j ↦ by
          have hj : b.coord j (X₀.mkQ (x - x₀)) = 0 := by simp [hx]
          simpa [φ, map_sub, sub_eq_zero] using hj
        exact ⟨fun j ↦ (hφ j).le, fun j ↦ by linarith [hφ j]⟩
      · rintro ⟨h₁, h₂⟩
        refine b.ext_elem fun j ↦ ?_
        have hφ : φ j x = φ j x₀ := le_antisymm (h₁ j) (by linarith [h₂ j])
        have hj : φ j (x - x₀) = 0 := by simp [map_sub, hφ]
        simpa [φ] using hj
    have hP : TauCeti.IsConvexPolyhedron {x : X | ∀ i, xStar i x ≤ α i} :=
      isConvexPolyhedron_setOf_forall_strongDual_le xStar α
    convert hL_poly.inter hP using 1
    ext x
    simp

end OperatorRepresentation

end Convex

/-! ### Polyhedral and Generalized Polyhedral Convex Functions -/

namespace VariationalAnalysis

/-- The real epigraph `VariationalAnalysis.epigraph f` of `f : X → EReal` is closed in `X × ℝ`
if and only if `f` is lower semicontinuous on `X`. -/
theorem isClosed_epigraph_iff_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {f : X → EReal} :
    IsClosed (_root_.VariationalAnalysis.epigraph f) ↔ LowerSemicontinuous f := by
  constructor
  · intro hcl
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    have hreal : ∀ r : ℝ, IsOpen {x : X | (r : EReal) < f x} := fun r ↦ by
      have hEq : {x : X | (r : EReal) < f x} =
          (fun x : X ↦ (x, r)) ⁻¹' (_root_.VariationalAnalysis.epigraph f)ᶜ := by
        ext x
        simp [_root_.VariationalAnalysis.mem_epigraph_iff]
      rw [hEq]
      exact hcl.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
    intro y
    induction y with
    | top =>
      convert isOpen_empty
      ext x
      simp
    | coe r => exact hreal r
    | bot =>
      have hEq : f ⁻¹' Set.Ioi (⊥ : EReal) = ⋃ r : ℝ, {x : X | (r : EReal) < f x} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ lt_trans (EReal.bot_lt_coe r) hr⟩
        induction hfx : f x with
        | bot => simp [hfx] at hx
        | coe s => exact ⟨s - 1, by exact_mod_cast sub_one_lt s⟩
        | top => exact ⟨0, EReal.coe_lt_top 0⟩
      rw [hEq]
      exact isOpen_iUnion hreal
  · intro hlsc
    rw [_root_.VariationalAnalysis.epigraph_def]
    exact hlsc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

/-- Every proper extended-real function `f : X → EReal` has nonempty real epigraph. -/
theorem nonempty_epigraph_of_isProper {X : Type*} {f : X → EReal} (hf : TauCeti.IsProper f) :
    (_root_.VariationalAnalysis.epigraph f).Nonempty := by
  obtain ⟨x₀, r, hxr⟩ := hf.exists_eq_coe
  exact ⟨(x₀, r), _root_.VariationalAnalysis.mem_epigraph_iff.mpr (le_of_eq hxr)⟩

end VariationalAnalysis

namespace Convex

section PolyhedralFunctions

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- An extended-real function `f : X → EReal` is a *polyhedral convex function* if its real
epigraph `VariationalAnalysis.epigraph f` is a convex polyhedron in `X × ℝ`. -/
def IsPolyhedralConvexFun (f : X → EReal) : Prop :=
  TauCeti.IsConvexPolyhedron (_root_.VariationalAnalysis.epigraph f)

/-- Definitional unfolding of `PaperLib.Convex.IsPolyhedralConvexFun`. -/
theorem isPolyhedralConvexFun_def (f : X → EReal) :
    IsPolyhedralConvexFun f =
      TauCeti.IsConvexPolyhedron (_root_.VariationalAnalysis.epigraph f) := by
  rfl

@[simp, grind =]
theorem isPolyhedralConvexFun_iff {f : X → EReal} :
    IsPolyhedralConvexFun f ↔
      TauCeti.IsConvexPolyhedron (_root_.VariationalAnalysis.epigraph f) :=
  Iff.rfl

/-- An extended-real function `f : X → EReal` is a *generalized polyhedral convex function* if
its real epigraph `VariationalAnalysis.epigraph f` is a generalized convex polyhedron in
`X × ℝ`. -/
def IsGenPolyhedralConvexFun (f : X → EReal) : Prop :=
  IsGenConvexPolyhedron (_root_.VariationalAnalysis.epigraph f)

/-- Definitional unfolding of `PaperLib.Convex.IsGenPolyhedralConvexFun`. -/
theorem isGenPolyhedralConvexFun_def (f : X → EReal) :
    IsGenPolyhedralConvexFun f =
      IsGenConvexPolyhedron (_root_.VariationalAnalysis.epigraph f) := by
  rfl

@[simp, grind =]
theorem isGenPolyhedralConvexFun_iff {f : X → EReal} :
    IsGenPolyhedralConvexFun f ↔
      IsGenConvexPolyhedron (_root_.VariationalAnalysis.epigraph f) :=
  Iff.rfl

/-- Every polyhedral convex function is lower semicontinuous. -/
theorem IsPolyhedralConvexFun.lowerSemicontinuous {f : X → EReal}
    (hf : IsPolyhedralConvexFun f) : LowerSemicontinuous f :=
  PaperLib.VariationalAnalysis.isClosed_epigraph_iff_lowerSemicontinuous.mp
    (TauCeti.IsConvexPolyhedron.isClosed hf)

/-- Every polyhedral convex function has convex real epigraph. -/
theorem IsPolyhedralConvexFun.convex_epigraph {f : X → EReal}
    (hf : IsPolyhedralConvexFun f) : _root_.Convex ℝ (_root_.VariationalAnalysis.epigraph f) :=
  TauCeti.IsConvexPolyhedron.convex hf

/-- Every generalized polyhedral convex function is lower semicontinuous. -/
theorem IsGenPolyhedralConvexFun.lowerSemicontinuous {f : X → EReal}
    (hf : IsGenPolyhedralConvexFun f) : LowerSemicontinuous f :=
  PaperLib.VariationalAnalysis.isClosed_epigraph_iff_lowerSemicontinuous.mp
    (IsGenConvexPolyhedron.isClosed hf)

/-- Every generalized polyhedral convex function has convex real epigraph. -/
theorem IsGenPolyhedralConvexFun.convex_epigraph {f : X → EReal}
    (hf : IsGenPolyhedralConvexFun f) : _root_.Convex ℝ (_root_.VariationalAnalysis.epigraph f) :=
  IsGenConvexPolyhedron.convex hf

/-- Every polyhedral convex function on a topological additive group module is generalized
polyhedral convex. -/
theorem IsPolyhedralConvexFun.isGenPolyhedralConvexFun [IsTopologicalAddGroup X]
    {f : X → EReal} (hf : IsPolyhedralConvexFun f) : IsGenPolyhedralConvexFun f :=
  isGenConvexPolyhedron_of_isConvexPolyhedron hf

end PolyhedralFunctions

end Convex

/-! ### Multifunction Range and Polyhedral / Generalized Polyhedral Multifunctions -/

namespace SetValuedMap

section RangeOps

variable {X Y : Type*}

/-- The range $\mathrm{rge}(F) := \{y \in Y \mid \exists x \in X,\ y \in F(x)\}$ of a set-valued
map `F : X → Set Y`. -/
def range (F : X → Set Y) : Set Y :=
  {y : Y | ∃ x : X, y ∈ F x}

/-- Definitional unfolding of `PaperLib.SetValuedMap.range`. -/
theorem range_def (F : X → Set Y) :
    range F = {y : Y | ∃ x : X, y ∈ F x} := by
  rfl

@[grind =]
theorem mem_range_iff {F : X → Set Y} {y : Y} :
    y ∈ range F ↔ ∃ x : X, y ∈ F x :=
  Iff.rfl

/-- The range of `F` equals the second coordinate projection of `SetValuedMap.graph F`. -/
theorem range_eq_snd_image_graph (F : X → Set Y) :
    range F = Prod.snd '' _root_.SetValuedMap.graph F := by
  ext y
  simp [mem_range_iff, _root_.SetValuedMap.mem_graph_iff]

/-- The range of the inverse multifunction `inv F` coincides with the effective domain `dom F`. -/
@[simp]
theorem range_inv (F : X → Set Y) :
    range (_root_.SetValuedMap.inv F) = _root_.SetValuedMap.dom F := by
  ext x
  simp [mem_range_iff, Set.Nonempty]

/-- The effective domain of the inverse multifunction `inv F` coincides with `range F`. -/
@[simp]
theorem dom_inv (F : X → Set Y) :
    _root_.SetValuedMap.dom (_root_.SetValuedMap.inv F) = range F := by
  ext y
  simp [mem_range_iff, Set.Nonempty]

/-- The range of `F` equals the image of `Set.univ` under `F`. -/
theorem range_eq_image_univ (F : X → Set Y) :
    range F = _root_.SetValuedMap.image F Set.univ := by
  ext y
  simp [mem_range_iff]

/-- Applying `SetValuedMap.image` to `inv F` recovers the lower-inverse `preimage F`. -/
theorem image_inv_eq_preimage (F : X → Set Y) (B : Set Y) :
    _root_.SetValuedMap.image (_root_.SetValuedMap.inv F) B = _root_.SetValuedMap.preimage F B := by
  ext x
  simp [Set.Nonempty, and_comm]

end RangeOps

section PolyhedralMultifunctions

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A set-valued map `F : X → Set Y` is *generalized polyhedral* if its graph is a finite union
of generalized convex polyhedra in `X × Y`. -/
def IsGenPolyhedral (F : X → Set Y) : Prop :=
  ∃ s : Finset (Set (X × Y)),
    (∀ P ∈ s, Convex.IsGenConvexPolyhedron P) ∧ _root_.SetValuedMap.graph F = ⋃ P ∈ s, P

/-- Definitional unfolding of `PaperLib.SetValuedMap.IsGenPolyhedral`. -/
theorem isGenPolyhedral_def (F : X → Set Y) :
    IsGenPolyhedral F =
      (∃ s : Finset (Set (X × Y)),
        (∀ P ∈ s, Convex.IsGenConvexPolyhedron P) ∧ _root_.SetValuedMap.graph F = ⋃ P ∈ s, P) := by
  rfl

@[grind =]
theorem isGenPolyhedral_iff {F : X → Set Y} :
    IsGenPolyhedral F ↔
      ∃ s : Finset (Set (X × Y)),
        (∀ P ∈ s, Convex.IsGenConvexPolyhedron P) ∧ _root_.SetValuedMap.graph F = ⋃ P ∈ s, P :=
  Iff.rfl

/-- A set-valued map `F : X → Set Y` is *polyhedral convex* if its graph is a convex polyhedron
in `X × Y`. -/
def IsPolyhedralConvex (F : X → Set Y) : Prop :=
  TauCeti.IsConvexPolyhedron (_root_.SetValuedMap.graph F)

/-- Definitional unfolding of `PaperLib.SetValuedMap.IsPolyhedralConvex`. -/
theorem isPolyhedralConvex_def (F : X → Set Y) :
    IsPolyhedralConvex F = TauCeti.IsConvexPolyhedron (_root_.SetValuedMap.graph F) := by
  rfl

@[simp, grind =]
theorem isPolyhedralConvex_iff {F : X → Set Y} :
    IsPolyhedralConvex F ↔ TauCeti.IsConvexPolyhedron (_root_.SetValuedMap.graph F) :=
  Iff.rfl

/-- Every polyhedral convex multifunction is a polyhedral multifunction in the sense of
Robinson (`MonotoneOperator.IsPolyhedralMultifunction`). -/
theorem IsPolyhedralConvex.isPolyhedralMultifunction {F : X → Set Y}
    (hF : IsPolyhedralConvex F) : MonotoneOperator.IsPolyhedralMultifunction F := by
  classical
  rw [MonotoneOperator.isPolyhedralMultifunction_def]
  refine ⟨{_root_.SetValuedMap.graph F}, fun P hP ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hP]
    exact hF
  · ext p
    rw [MonotoneOperator.mem_graph_iff]
    simp [_root_.SetValuedMap.mem_graph_iff]

/-- Relational inversion preserves polyhedral convexity of multifunctions. -/
theorem IsPolyhedralConvex.inv {F : X → Set Y} (hF : IsPolyhedralConvex F) :
    IsPolyhedralConvex (_root_.SetValuedMap.inv F) := by
  let swap : Y × X →ᴬ[ℝ] X × Y :=
    ((_root_.ContinuousLinearMap.snd ℝ Y X).prod
      (_root_.ContinuousLinearMap.fst ℝ Y X)).toContinuousAffineMap
  have hEq : _root_.SetValuedMap.graph (_root_.SetValuedMap.inv F) =
      swap ⁻¹' _root_.SetValuedMap.graph F := by
    ext ⟨y, x⟩
    simp [swap, _root_.SetValuedMap.mem_graph_iff, _root_.SetValuedMap.mem_inv_iff]
  rw [isPolyhedralConvex_def, hEq]
  exact hF.preimage swap

/-- A multifunction `F` has polyhedral convex inverse if and only if `F` is polyhedral convex. -/
theorem isPolyhedralConvex_inv_iff {F : X → Set Y} :
    IsPolyhedralConvex (_root_.SetValuedMap.inv F) ↔ IsPolyhedralConvex F :=
  ⟨fun h ↦ by simpa only [_root_.SetValuedMap.inv_inv] using h.inv, IsPolyhedralConvex.inv⟩

/-- A set-valued map `F : X → Set Y` is *generalized polyhedral convex* if its graph is a
generalized convex polyhedron in `X × Y`. -/
def IsGenPolyhedralConvex (F : X → Set Y) : Prop :=
  Convex.IsGenConvexPolyhedron (_root_.SetValuedMap.graph F)

/-- Definitional unfolding of `PaperLib.SetValuedMap.IsGenPolyhedralConvex`. -/
theorem isGenPolyhedralConvex_def (F : X → Set Y) :
    IsGenPolyhedralConvex F = Convex.IsGenConvexPolyhedron (_root_.SetValuedMap.graph F) := by
  rfl

@[simp, grind =]
theorem isGenPolyhedralConvex_iff {F : X → Set Y} :
    IsGenPolyhedralConvex F ↔ Convex.IsGenConvexPolyhedron (_root_.SetValuedMap.graph F) :=
  Iff.rfl

/-- Every generalized polyhedral convex multifunction is generalized polyhedral. -/
theorem IsGenPolyhedralConvex.isGenPolyhedral {F : X → Set Y}
    (hF : IsGenPolyhedralConvex F) : IsGenPolyhedral F := by
  classical
  exact ⟨{_root_.SetValuedMap.graph F}, fun P hP ↦ Finset.mem_singleton.mp hP ▸ hF, by simp⟩

/-- Every polyhedral convex multifunction between topological additive group modules is
generalized polyhedral convex. -/
theorem IsPolyhedralConvex.isGenPolyhedralConvex [IsTopologicalAddGroup X]
    [IsTopologicalAddGroup Y] {F : X → Set Y} (hF : IsPolyhedralConvex F) :
    IsGenPolyhedralConvex F :=
  Convex.isGenConvexPolyhedron_of_isConvexPolyhedron hF

/-- Relational inversion preserves generalized polyhedral convexity of multifunctions. -/
theorem IsGenPolyhedralConvex.inv {F : X → Set Y} (hF : IsGenPolyhedralConvex F) :
    IsGenPolyhedralConvex (_root_.SetValuedMap.inv F) := by
  let swap : Y × X →L[ℝ] X × Y :=
    (_root_.ContinuousLinearMap.snd ℝ Y X).prod (_root_.ContinuousLinearMap.fst ℝ Y X)
  have hEq : _root_.SetValuedMap.graph (_root_.SetValuedMap.inv F) =
      swap ⁻¹' _root_.SetValuedMap.graph F := by
    ext ⟨y, x⟩
    simp [swap, _root_.SetValuedMap.mem_graph_iff, _root_.SetValuedMap.mem_inv_iff]
  rw [isGenPolyhedralConvex_def, hEq]
  exact hF.preimage_continuousLinearMap swap

/-- A multifunction `F` has generalized polyhedral convex inverse if and only if `F` is
generalized polyhedral convex. -/
theorem isGenPolyhedralConvex_inv_iff {F : X → Set Y} :
    IsGenPolyhedralConvex (_root_.SetValuedMap.inv F) ↔ IsGenPolyhedralConvex F :=
  ⟨fun h ↦ by simpa only [_root_.SetValuedMap.inv_inv] using h.inv, IsGenPolyhedralConvex.inv⟩

/-- Any multifunction `F : X → Set Y` whose graph is cut out by a joint continuous linear
equation `A₁ x + A₂ y = z` into a `T₁` topological additive group module `Z` together with
finitely many joint continuous linear inequalities `xStar i x + yStar i y ≤ β i` is generalized
polyhedral convex. -/
theorem isGenPolyhedralConvex_of_graph_eq [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [T1Space Z] {F : X → Set Y} (A₁ : X →L[ℝ] Z) (A₂ : Y →L[ℝ] Z) (z : Z) {m : ℕ}
    (xStar : Fin m → StrongDual ℝ X) (yStar : Fin m → StrongDual ℝ Y) (β : Fin m → ℝ)
    (hF : _root_.SetValuedMap.graph F =
      {p : X × Y | A₁ p.1 + A₂ p.2 = z ∧ ∀ i : Fin m, xStar i p.1 + yStar i p.2 ≤ β i}) :
    IsGenPolyhedralConvex F := by
  rw [isGenPolyhedralConvex_def, hF]
  let A : X × Y →L[ℝ] Z :=
    A₁.comp (_root_.ContinuousLinearMap.fst ℝ X Y) + A₂.comp (_root_.ContinuousLinearMap.snd ℝ X Y)
  let Φ : Fin m → StrongDual ℝ (X × Y) := fun i ↦
    (xStar i).comp (_root_.ContinuousLinearMap.fst ℝ X Y) +
      (yStar i).comp (_root_.ContinuousLinearMap.snd ℝ X Y)
  convert Convex.isGenConvexPolyhedron_setOf_continuousLinearMap_eq_and_le A z Φ β using 1
  ext ⟨x, y⟩
  simp [A, Φ]

end PolyhedralMultifunctions

section GraphEquationRepresentation

/-- **Graph operator-equation representation of generalized polyhedral convex multifunctions.**
Every generalized polyhedral convex multifunction `F : X → Set Y` between real locally convex
topological vector spaces admits a locally convex Hausdorff topological vector space `Z`,
continuous linear operators `A₁ : X →L[ℝ] Z` and `A₂ : Y →L[ℝ] Z`, `z : Z`, and finitely many
continuous linear functionals `xStar : Fin m → StrongDual ℝ X`, `yStar : Fin m → StrongDual ℝ Y`,
and scalars `β : Fin m → ℝ` cutting out `SetValuedMap.graph F`. -/
theorem IsGenPolyhedralConvex.exists_graph_eq {X : Type u} {Y : Type v}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {F : X → Set Y} (hF : IsGenPolyhedralConvex F) :
    ∃ (Z : Type (max u v)) (_ : AddCommGroup Z) (_ : Module ℝ Z) (_ : TopologicalSpace Z)
      (_ : IsTopologicalAddGroup Z) (_ : ContinuousSMul ℝ Z) (_ : LocallyConvexSpace ℝ Z)
      (_ : T2Space Z) (A₁ : X →L[ℝ] Z) (A₂ : Y →L[ℝ] Z) (z : Z) (m : ℕ)
      (xStar : Fin m → StrongDual ℝ X) (yStar : Fin m → StrongDual ℝ Y) (β : Fin m → ℝ),
      _root_.SetValuedMap.graph F =
        {p : X × Y | A₁ p.1 + A₂ p.2 = z ∧ ∀ i : Fin m, xStar i p.1 + yStar i p.2 ≤ β i} := by
  obtain ⟨Z, _, _, _, _, _, _, _, A, z, m, Φ, β, _, hEq⟩ :=
    Convex.IsGenConvexPolyhedron.exists_continuousLinearMap_eq_and_le hF
  let A₁ : X →L[ℝ] Z := A.comp (_root_.ContinuousLinearMap.inl ℝ X Y)
  let A₂ : Y →L[ℝ] Z := A.comp (_root_.ContinuousLinearMap.inr ℝ X Y)
  let xStar : Fin m → StrongDual ℝ X := fun i ↦ (Φ i).comp (_root_.ContinuousLinearMap.inl ℝ X Y)
  let yStar : Fin m → StrongDual ℝ Y := fun i ↦ (Φ i).comp (_root_.ContinuousLinearMap.inr ℝ X Y)
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, A₁, A₂, z, m, xStar, yStar, β, ?_⟩
  rw [hEq]
  ext ⟨x, y⟩
  have hxy : ((x, y) : X × Y) = (x, 0) + (0, y) := by simp
  have hA : A (x, y) = A₁ x + A₂ y := by
    rw [hxy, map_add]
    rfl
  have hΦ : ∀ i, Φ i (x, y) = xStar i x + yStar i y := fun i ↦ by
    rw [hxy, map_add]
    rfl
  simp [hA, hΦ]

end GraphEquationRepresentation

end SetValuedMap

/-! ### Infinite-Dimensional Separation Benchmark in $\ell^2(\mathbb{N}; \mathbb{R})$ -/

namespace Convex

/-- The closed infinite-codimensional subspace
$H_{\mathrm{even}} := \{x \in \ell^2(\mathbb{N}; \mathbb{R}) \mid \forall n \in \mathbb{N},\
x_{2n+1} = 0\}$ of sequences vanishing at all odd indices. -/
def evenSupportLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | ∀ n : ℕ, x (2 * n + 1) = 0}

/-- Definitional unfolding of `PaperLib.Convex.evenSupportLp2`. -/
theorem evenSupportLp2_def :
    evenSupportLp2 = ({x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, x (2 * n + 1) = 0}) := by
  rfl

@[grind =]
theorem mem_evenSupportLp2_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ evenSupportLp2 ↔ ∀ n : ℕ, x (2 * n + 1) = 0 :=
  Iff.rfl

/-- `PaperLib.Convex.evenSupportLp2` is a generalized convex polyhedron in
$\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem isGenConvexPolyhedron_evenSupportLp2 :
    IsGenConvexPolyhedron evenSupportLp2 := by
  let S : _root_.Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⨅ n : ℕ, LinearMap.ker (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 * n + 1)).toLinearMap
  have hS_coe : (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = evenSupportLp2 := by
    ext x
    simp [S, lp.evalCLM, mem_evenSupportLp2_iff]
  have hS_closed : IsClosed (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [hS_coe, evenSupportLp2_def, Set.ofPred_forall]
    exact isClosed_iInter fun n ↦
      isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 * n + 1)).continuous continuous_const
  rw [← hS_coe]
  exact isGenConvexPolyhedron_submodule_of_isClosed hS_closed

/-- `PaperLib.Convex.evenSupportLp2` is *not* a classical convex polyhedron in
$\ell^2(\mathbb{N}; \mathbb{R})$, strictly separating `PaperLib.Convex.IsGenConvexPolyhedron` from
`TauCeti.IsConvexPolyhedron` in infinite dimensions. -/
theorem not_isConvexPolyhedron_evenSupportLp2 :
    ¬ TauCeti.IsConvexPolyhedron evenSupportLp2 := by
  intro hpoly
  obtain ⟨m, xStar, α, hEq⟩ := isConvexPolyhedron_iff_exists_strongDual_le.mp hpoly
  have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ evenSupportLp2 := by
    simp [mem_evenSupportLp2_iff]
  have hα : ∀ i : Fin m, 0 ≤ α i := fun i ↦ by
    have hi : xStar i 0 ≤ α i := by
      have h0' : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ {x | ∀ j, xStar j x ≤ α j} := hEq ▸ h0_mem
      exact h0' i
    simpa using hi
  let e : Fin (m + 1) → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun k ↦ lp.single 2 (2 * (k : ℕ) + 1) (1 : ℝ)
  let embed : (Fin (m + 1) → ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    Fintype.linearCombination ℝ e
  let M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i ↦ (xStar i).toLinearMap.comp embed
  have hnot_inj : ¬ Function.Injective M := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  rw [← LinearMap.ker_eq_bot, _root_.Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hc_ker, hc_ne⟩ := hnot_inj
  have hmem : embed c ∈ evenSupportLp2 := by
    rw [hEq]
    intro i
    have hMi : M c i = 0 := by
      rw [LinearMap.mem_ker.mp hc_ker]
      rfl
    have hxi : xStar i (embed c) = 0 := hMi
    linarith [hα i]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc_ne
  have hodd := mem_evenSupportLp2_iff.mp hmem (k₀ : ℕ)
  have heval : embed c (2 * (k₀ : ℕ) + 1) = c k₀ := by
    simp only [embed, Fintype.linearCombination_apply, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, e, lp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      have hne : 2 * (k₀ : ℕ) + 1 ≠ 2 * (k : ℕ) + 1 := by
        intro hEqNat
        apply hk
        exact Fin.ext (by omega)
      simp [Pi.single_eq_of_ne hne]
    · intro hk₀_univ
      exact absurd (Finset.mem_univ k₀) hk₀_univ
  exact hk₀ (by simpa [heval] using hodd)

end Convex

end PaperLib
