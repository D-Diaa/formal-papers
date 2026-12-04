module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Selling Reduction, Voronoi's Obtuse Superbase Theorem, and BCC Selling Uniqueness

Three-dimensional lattice reduction via Selling's obtuse superbases on real inner product spaces:
superbases and obtuse superbases, Selling parameters (conorms), the Selling Gram matrix and its
$16$-spanning-tree determinant identity, positive-definiteness of the Selling Gram matrix,
coset minimality modulo $2 L$, Selling's potential-decreasing reduction step, Voronoi's existence
theorem for obtuse superbases (with its $\mathrm{GL}(3, \mathbb{Z})$ matrix-lattice corollary),
uniqueness of the Selling parameters for scaled body-centered cubic (BCC) lattices, and concrete
positive and negative witnesses.

## Main declarations

- **Superbases and obtuse superbases**: `ZLattice.IsSuperbase`, `ZLattice.isSuperbase_def`,
  `ZLattice.isSuperbase_iff`, `ZLattice.IsObtuseSuperbase`, `ZLattice.isObtuseSuperbase_def`,
  `ZLattice.isObtuseSuperbase_iff`, `ZLattice.IsSuperbase.comp_equiv`,
  `ZLattice.IsObtuseSuperbase.comp_equiv`, `ZLattice.IsSuperbase.neg`,
  `ZLattice.IsObtuseSuperbase.neg`, `ZLattice.IsSuperbase.smul_pos`,
  `ZLattice.IsObtuseSuperbase.smul_pos`, `ZLattice.IsSuperbase.map_linearIsometryEquiv`,
  `ZLattice.IsObtuseSuperbase.map_linearIsometryEquiv`.
- **Selling parameters and Selling Gram matrix**: `ZLattice.sellingParams`,
  `ZLattice.sellingParams_def`, `ZLattice.sellingGramMatrix`, `ZLattice.sellingGramMatrix_def`,
  `ZLattice.sellingDet`, `ZLattice.sellingDet_def`, `ZLattice.sellingDet_eq_sum_trees`,
  `ZLattice.IsSuperbase.gram_eq_sellingGramMatrix`, `ZLattice.dotProduct_mulVec_sellingGramMatrix`,
  `ZLattice.IsSuperbase.norm_sq_sum_eq_dotProduct_sellingGramMatrix`,
  `ZLattice.posDef_sellingGramMatrix`.
- **Coset minimality and Selling reduction step**:
  `ZLattice.IsObtuseSuperbase.norm_sq_sum_le_add_two_smul`, `ZLattice.sellingStep`,
  `ZLattice.sellingStep_def`, `ZLattice.IsSuperbase.sellingStep`,
  `ZLattice.IsSuperbase.sum_norm_sq_sellingStep`.
- **Voronoi's existence theorem and BCC Selling uniqueness**:
  `ZLattice.exists_isObtuseSuperbase`, `Matrix.exists_isObtuseSuperbase_euclideanColLattice`,
  `ZLattice.IsObtuseSuperbase.sellingParams_eq_const_of_exists`.
- **Concrete witnesses**: `ZLattice.stdCubicSuperbase`,
  `ZLattice.isObtuseSuperbase_stdCubicSuperbase`, `ZLattice.bccSuperbase`,
  `ZLattice.isObtuseSuperbase_bccSuperbase`, `ZLattice.nonObtuseCubicSuperbase`,
  `ZLattice.isSuperbase_nonObtuseCubicSuperbase`,
  `ZLattice.not_isObtuseSuperbase_nonObtuseCubicSuperbase`.
-/

public section

open Function Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace ZLattice

/-! ## Superbases and Obtuse Superbases -/

section SuperbaseAddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- A 4-tuple `v : Fin 4 → E` is a **superbase** of a `ℤ`-submodule `L` if its vectors sum to `0`,
all lie in `L`, and `{v 1, v 2, v 3}` spans `L` over `ℤ`. -/
def IsSuperbase (L : Submodule ℤ E) (v : Fin 4 → E) : Prop :=
  (∑ i : Fin 4, v i) = 0 ∧ (∀ i, v i ∈ L) ∧
    Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L

/-- Definitional unfolding of `ZLattice.IsSuperbase`. -/
theorem isSuperbase_def (L : Submodule ℤ E) (v : Fin 4 → E) :
    IsSuperbase L v =
      ((∑ i : Fin 4, v i) = 0 ∧ (∀ i, v i ∈ L) ∧
        Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L) := (rfl)

/-- Unfolded characterization of `ZLattice.IsSuperbase`. -/
@[simp, grind =]
theorem isSuperbase_iff {L : Submodule ℤ E} {v : Fin 4 → E} :
    IsSuperbase L v ↔
      (∑ i : Fin 4, v i) = 0 ∧ (∀ i, v i ∈ L) ∧
        Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L := Iff.rfl

/-- In a superbase, the `ℤ`-span of all four vectors equals `L`. -/
theorem IsSuperbase.span_range_eq {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v) :
    Submodule.span ℤ (Set.range v) = L := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hv.2.1 i
  · rw [← hv.2.2]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a.succ, rfl⟩

/-- Deleting any single vector from a zero-sum 4-tuple preserves the `ℤ`-span. -/
private lemma span_erase_eq_span_range {v : Fin 4 → E} (hsum : (∑ i : Fin 4, v i) = 0)
    (k : Fin 4) : Submodule.span ℤ (v '' {j : Fin 4 | j ≠ k}) = Submodule.span ℤ (Set.range v) := by
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  by_cases hik : i = k
  · subst hik
    have hvk : v i = -∑ j ∈ Finset.univ.erase i, v j := by
      have h1 : v i + ∑ j ∈ Finset.univ.erase i, v j = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        exact hsum
      exact eq_neg_of_add_eq_zero_left h1
    rw [hvk]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦
      Submodule.subset_span ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩)
  · exact Submodule.subset_span ⟨i, hik, rfl⟩

/-- A zero-sum 4-tuple in `L` is a superbase of `L` if and only if its full range spans `L` over
`ℤ`. -/
theorem isSuperbase_iff_span_range {L : Submodule ℤ E} {v : Fin 4 → E} :
    IsSuperbase L v ↔
      (∑ i : Fin 4, v i) = 0 ∧ (∀ i, v i ∈ L) ∧ Submodule.span ℤ (Set.range v) = L := by
  refine ⟨fun hv ↦ ⟨hv.1, hv.2.1, hv.span_range_eq⟩, fun ⟨hsum, hmem, hspan⟩ ↦ ⟨hsum, hmem, ?_⟩⟩
  have hrange : (Set.range fun a : Fin 3 ↦ v a.succ) = v '' {j : Fin 4 | j ≠ 0} := by
    ext x
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.succ, Fin.succ_ne_zero a, ha⟩,
      fun ⟨j, hj, hxj⟩ ↦ ⟨j.pred hj, by simp [hxj]⟩⟩
  rw [hrange, span_erase_eq_span_range hsum 0, hspan]

/-- Deleting any single vector from a superbase leaves a 3-element `ℤ`-generating set of `L`. -/
theorem IsSuperbase.span_erase_eq {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v)
    (k : Fin 4) : Submodule.span ℤ (v '' {j : Fin 4 | j ≠ k}) = L := by
  rw [span_erase_eq_span_range hv.1 k, hv.span_range_eq]

/-- Permuting the four indices preserves the superbase property. -/
theorem IsSuperbase.comp_equiv {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v)
    (σ : Equiv.Perm (Fin 4)) : IsSuperbase L (v ∘ σ) := by
  rw [isSuperbase_iff_span_range]
  refine ⟨?_, fun i ↦ hv.2.1 (σ i), ?_⟩
  · simpa only [Function.comp_apply] using (Equiv.sum_comp σ v).trans hv.1
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hv.span_range_eq]

/-- Negating all four vectors preserves the superbase property. -/
theorem IsSuperbase.neg {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v) :
    IsSuperbase L (-v) := by
  rw [isSuperbase_iff_span_range]
  refine ⟨by simp [hv.1], fun i ↦ L.neg_mem (hv.2.1 i),
    le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ L.neg_mem (hv.2.1 i)) ?_⟩
  rw [← hv.span_range_eq]
  refine Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_
  rw [← hi]
  have hmem : (-v) i ∈ Submodule.span ℤ (Set.range (-v)) := Submodule.subset_span ⟨i, rfl⟩
  simpa using Submodule.neg_mem _ hmem

/-- The **Selling reduction step** along a permutation `σ : Equiv.Perm (Fin 4)`: negates `v (σ 0)`,
keeps `v (σ 1)`, and adds `v (σ 0)` to `v (σ 2)` and `v (σ 3)`. -/
def sellingStep (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E) : Fin 4 → E :=
  fun i ↦
    match σ.symm i with
    | 0 => -v (σ 0)
    | 1 => v (σ 1)
    | 2 => v (σ 2) + v (σ 0)
    | 3 => v (σ 3) + v (σ 0)

/-- Definitional unfolding of `ZLattice.sellingStep`. -/
theorem sellingStep_def (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E) (i : Fin 4) :
    sellingStep σ v i =
      match σ.symm i with
      | 0 => -v (σ 0)
      | 1 => v (σ 1)
      | 2 => v (σ 2) + v (σ 0)
      | 3 => v (σ 3) + v (σ 0) := (rfl)

@[simp, grind =]
theorem sellingStep_apply_zero (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E) :
    sellingStep σ v (σ 0) = -v (σ 0) := by simp [sellingStep_def]

@[simp, grind =]
theorem sellingStep_apply_one (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E) :
    sellingStep σ v (σ 1) = v (σ 1) := by simp [sellingStep_def]

@[simp, grind =]
theorem sellingStep_apply_two (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E) :
    sellingStep σ v (σ 2) = v (σ 2) + v (σ 0) := by simp [sellingStep_def]

@[simp, grind =]
theorem sellingStep_apply_three (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E) :
    sellingStep σ v (σ 3) = v (σ 3) + v (σ 0) := by simp [sellingStep_def]

/-- A Selling reduction step preserves the superbase property. -/
theorem IsSuperbase.sellingStep {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v)
    (σ : Equiv.Perm (Fin 4)) : IsSuperbase L (ZLattice.sellingStep σ v) := by
  rw [isSuperbase_iff_span_range]
  have hsum_orig : v (σ 0) + v (σ 1) + v (σ 2) + v (σ 3) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using (Equiv.sum_comp σ v).trans hv.1
  have hmem : ∀ i : Fin 4, ZLattice.sellingStep σ v i ∈ L := fun i ↦ by
    rw [← σ.apply_symm_apply i]
    generalize σ.symm i = k
    fin_cases k
    · change ZLattice.sellingStep σ v (σ 0) ∈ L
      rw [sellingStep_apply_zero]; exact L.neg_mem (hv.2.1 _)
    · change ZLattice.sellingStep σ v (σ 1) ∈ L
      rw [sellingStep_apply_one]; exact hv.2.1 _
    · change ZLattice.sellingStep σ v (σ 2) ∈ L
      rw [sellingStep_apply_two]; exact L.add_mem (hv.2.1 _) (hv.2.1 _)
    · change ZLattice.sellingStep σ v (σ 3) ∈ L
      rw [sellingStep_apply_three]; exact L.add_mem (hv.2.1 _) (hv.2.1 _)
  refine ⟨?_, hmem, le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hmem i) ?_⟩
  · rw [← Equiv.sum_comp σ (ZLattice.sellingStep σ v), Fin.sum_univ_four,
      sellingStep_apply_zero, sellingStep_apply_one, sellingStep_apply_two, sellingStep_apply_three]
    calc -v (σ 0) + v (σ 1) + (v (σ 2) + v (σ 0)) + (v (σ 3) + v (σ 0))
        = v (σ 0) + v (σ 1) + v (σ 2) + v (σ 3) := by abel
      _ = 0 := hsum_orig
  · rw [← hv.span_range_eq]
    refine Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_
    rw [← hi, ← σ.apply_symm_apply i]
    have h0 : -v (σ 0) ∈ Submodule.span ℤ (Set.range (ZLattice.sellingStep σ v)) :=
      Submodule.subset_span ⟨σ 0, sellingStep_apply_zero σ v⟩
    have hv0 : v (σ 0) ∈ Submodule.span ℤ (Set.range (ZLattice.sellingStep σ v)) := by
      simpa using Submodule.neg_mem _ h0
    have h1 : v (σ 1) ∈ Submodule.span ℤ (Set.range (ZLattice.sellingStep σ v)) :=
      Submodule.subset_span ⟨σ 1, sellingStep_apply_one σ v⟩
    have h2 : v (σ 2) + v (σ 0) ∈ Submodule.span ℤ (Set.range (ZLattice.sellingStep σ v)) :=
      Submodule.subset_span ⟨σ 2, sellingStep_apply_two σ v⟩
    have h3 : v (σ 3) + v (σ 0) ∈ Submodule.span ℤ (Set.range (ZLattice.sellingStep σ v)) :=
      Submodule.subset_span ⟨σ 3, sellingStep_apply_three σ v⟩
    generalize σ.symm i = k
    fin_cases k
    · exact hv0
    · exact h1
    · simpa using Submodule.sub_mem _ h2 hv0
    · simpa using Submodule.sub_mem _ h3 hv0

end SuperbaseAddCommGroup

section ObtuseSuperbaseDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A superbase `v : Fin 4 → E` of `L` is an **obtuse superbase** if all pairwise inner products of
distinct vectors are nonpositive: `⟪v i, v j⟫ ≤ 0` for all `i ≠ j`. -/
def IsObtuseSuperbase (L : Submodule ℤ E) (v : Fin 4 → E) : Prop :=
  IsSuperbase L v ∧ ∀ i j : Fin 4, i ≠ j → ⟪v i, v j⟫ ≤ 0

/-- Definitional unfolding of `ZLattice.IsObtuseSuperbase`. -/
theorem isObtuseSuperbase_def (L : Submodule ℤ E) (v : Fin 4 → E) :
    IsObtuseSuperbase L v = (IsSuperbase L v ∧ ∀ i j : Fin 4, i ≠ j → ⟪v i, v j⟫ ≤ 0) := (rfl)

/-- Unfolded characterization of `ZLattice.IsObtuseSuperbase`. -/
@[simp, grind =]
theorem isObtuseSuperbase_iff {L : Submodule ℤ E} {v : Fin 4 → E} :
    IsObtuseSuperbase L v ↔ IsSuperbase L v ∧ ∀ i j : Fin 4, i ≠ j → ⟪v i, v j⟫ ≤ 0 := Iff.rfl

/-- Permuting the four indices preserves the obtuse superbase property. -/
theorem IsObtuseSuperbase.comp_equiv {L : Submodule ℤ E} {v : Fin 4 → E}
    (hv : IsObtuseSuperbase L v) (σ : Equiv.Perm (Fin 4)) : IsObtuseSuperbase L (v ∘ σ) :=
  ⟨hv.1.comp_equiv σ, fun i j hij ↦ hv.2 (σ i) (σ j) (fun h ↦ hij (σ.injective h))⟩

/-- Negating all four vectors preserves the obtuse superbase property. -/
theorem IsObtuseSuperbase.neg {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsObtuseSuperbase L v) :
    IsObtuseSuperbase L (-v) :=
  ⟨hv.1.neg, fun i j hij ↦ by simpa only [Pi.neg_apply, inner_neg_neg] using hv.2 i j hij⟩

/-- Scaling by a real scalar `c` carries a superbase of `L` to a superbase of the dilated
submodule `L.map ((LinearMap.lsmul ℝ E c).restrictScalars ℤ)`. -/
theorem IsSuperbase.smul_pos {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v)
    (c : ℝ) :
    IsSuperbase (L.map ((LinearMap.lsmul ℝ E c).restrictScalars ℤ)) (fun i ↦ c • v i) := by
  rw [isSuperbase_iff_span_range]
  refine ⟨by rw [← Finset.smul_sum, hv.1, smul_zero], fun i ↦ ⟨v i, hv.2.1 i, rfl⟩, ?_⟩
  have hrange : Set.range (fun i : Fin 4 ↦ c • v i) =
      ((LinearMap.lsmul ℝ E c).restrictScalars ℤ) '' Set.range v := by
    ext x
    simp
  rw [hrange, ← Submodule.map_span, hv.span_range_eq]

/-- Scaling by a positive real scalar `c > 0` preserves the obtuse superbase property. -/
theorem IsObtuseSuperbase.smul_pos {L : Submodule ℤ E} {v : Fin 4 → E}
    (hv : IsObtuseSuperbase L v) {c : ℝ} (hc : 0 < c) :
    IsObtuseSuperbase (L.map ((LinearMap.lsmul ℝ E c).restrictScalars ℤ)) (fun i ↦ c • v i) := by
  refine ⟨hv.1.smul_pos c, fun i j hij ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hc.le (hv.2 i j hij))

/-- Pushing forward along a linear isometry equivalence preserves superbases. -/
theorem IsSuperbase.map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsSuperbase L v)
    (e : E ≃ₗᵢ[ℝ] F) :
    IsSuperbase (L.map (e.toLinearMap.restrictScalars ℤ)) (e ∘ v) := by
  rw [isSuperbase_iff_span_range]
  refine ⟨?_, fun i ↦ ⟨v i, hv.2.1 i, rfl⟩, ?_⟩
  · calc ∑ i : Fin 4, (e ∘ v) i = e (∑ i : Fin 4, v i) := (map_sum e v Finset.univ).symm
      _ = 0 := by rw [hv.1, map_zero]
  · have hrange : Set.range (e ∘ v) = (e.toLinearMap.restrictScalars ℤ) '' Set.range v := by
      ext x; simp
    rw [hrange, ← Submodule.map_span, hv.span_range_eq]

/-- Pushing forward along a linear isometry equivalence preserves obtuse superbases. -/
theorem IsObtuseSuperbase.map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {L : Submodule ℤ E} {v : Fin 4 → E} (hv : IsObtuseSuperbase L v)
    (e : E ≃ₗᵢ[ℝ] F) :
    IsObtuseSuperbase (L.map (e.toLinearMap.restrictScalars ℤ)) (e ∘ v) :=
  ⟨hv.1.map_linearIsometryEquiv e, fun i j hij ↦ by
    simpa only [Function.comp_apply, e.inner_map_map] using hv.2 i j hij⟩

end ObtuseSuperbaseDefs

/-! ## Selling Parameters, Selling Gram Matrix, and Spanning-Tree Determinant -/

section SellingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The six **Selling parameters** (conorms) of a 4-tuple `v : Fin 4 → E`, ordered as
`(ρ₀₁, ρ₀₂, ρ₀₃, ρ₁₂, ρ₁₃, ρ₂₃)` where `ρᵢⱼ = -⟪v i, v j⟫`. -/
def sellingParams (v : Fin 4 → E) : Fin 6 → ℝ :=
  ![-⟪v 0, v 1⟫, -⟪v 0, v 2⟫, -⟪v 0, v 3⟫, -⟪v 1, v 2⟫, -⟪v 1, v 3⟫, -⟪v 2, v 3⟫]

/-- Definitional unfolding of `ZLattice.sellingParams`. -/
theorem sellingParams_def (v : Fin 4 → E) :
    sellingParams v =
      ![-⟪v 0, v 1⟫, -⟪v 0, v 2⟫, -⟪v 0, v 3⟫, -⟪v 1, v 2⟫, -⟪v 1, v 3⟫, -⟪v 2, v 3⟫] := (rfl)

@[simp, grind =]
theorem sellingParams_zero (v : Fin 4 → E) : sellingParams v 0 = -⟪v 0, v 1⟫ := (rfl)

@[simp, grind =]
theorem sellingParams_one (v : Fin 4 → E) : sellingParams v 1 = -⟪v 0, v 2⟫ := (rfl)

@[simp, grind =]
theorem sellingParams_two (v : Fin 4 → E) : sellingParams v 2 = -⟪v 0, v 3⟫ := (rfl)

@[simp, grind =]
theorem sellingParams_three (v : Fin 4 → E) : sellingParams v 3 = -⟪v 1, v 2⟫ := (rfl)

@[simp, grind =]
theorem sellingParams_four (v : Fin 4 → E) : sellingParams v 4 = -⟪v 1, v 3⟫ := (rfl)

@[simp, grind =]
theorem sellingParams_five (v : Fin 4 → E) : sellingParams v 5 = -⟪v 2, v 3⟫ := (rfl)

/-- Every Selling parameter of an obtuse superbase is nonnegative. -/
theorem IsObtuseSuperbase.sellingParams_nonneg {L : Submodule ℤ E} {v : Fin 4 → E}
    (hv : IsObtuseSuperbase L v) (k : Fin 6) : 0 ≤ sellingParams v k := by
  fin_cases k
  · exact neg_nonneg.mpr (hv.2 0 1 (by decide))
  · exact neg_nonneg.mpr (hv.2 0 2 (by decide))
  · exact neg_nonneg.mpr (hv.2 0 3 (by decide))
  · exact neg_nonneg.mpr (hv.2 1 2 (by decide))
  · exact neg_nonneg.mpr (hv.2 1 3 (by decide))
  · exact neg_nonneg.mpr (hv.2 2 3 (by decide))

/-- A superbase is obtuse if and only if all six Selling parameters are nonnegative. -/
theorem isObtuseSuperbase_iff_sellingParams_nonneg {L : Submodule ℤ E} {v : Fin 4 → E} :
    IsObtuseSuperbase L v ↔ IsSuperbase L v ∧ ∀ k : Fin 6, 0 ≤ sellingParams v k := by
  refine ⟨fun hv ↦ ⟨hv.1, hv.sellingParams_nonneg⟩, fun ⟨hv, hρ⟩ ↦ ⟨hv, fun i j hij ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa using neg_nonneg.mp (hρ 0)
  · simpa using neg_nonneg.mp (hρ 1)
  · simpa using neg_nonneg.mp (hρ 2)
  · rw [real_inner_comm]; simpa using neg_nonneg.mp (hρ 0)
  · exact (hij rfl).elim
  · simpa using neg_nonneg.mp (hρ 3)
  · simpa using neg_nonneg.mp (hρ 4)
  · rw [real_inner_comm]; simpa using neg_nonneg.mp (hρ 1)
  · rw [real_inner_comm]; simpa using neg_nonneg.mp (hρ 3)
  · exact (hij rfl).elim
  · simpa using neg_nonneg.mp (hρ 5)
  · rw [real_inner_comm]; simpa using neg_nonneg.mp (hρ 2)
  · rw [real_inner_comm]; simpa using neg_nonneg.mp (hρ 4)
  · rw [real_inner_comm]; simpa using neg_nonneg.mp (hρ 5)
  · exact (hij rfl).elim

/-- The $3 \times 3$ **Selling Gram matrix** $M(\rho)$ associated to Selling parameters
`ρ = (ρ₀₁, ρ₀₂, ρ₀₃, ρ₁₂, ρ₁₃, ρ₂₃) : Fin 6 → ℝ`. -/
def sellingGramMatrix (ρ : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => ρ 0 + ρ 3 + ρ 4
    | 0, 1 => -ρ 3
    | 0, 2 => -ρ 4
    | 1, 0 => -ρ 3
    | 1, 1 => ρ 1 + ρ 3 + ρ 5
    | 1, 2 => -ρ 5
    | 2, 0 => -ρ 4
    | 2, 1 => -ρ 5
    | 2, 2 => ρ 2 + ρ 4 + ρ 5

/-- Definitional unfolding of `ZLattice.sellingGramMatrix`. -/
theorem sellingGramMatrix_def (ρ : Fin 6 → ℝ) :
    sellingGramMatrix ρ =
      Matrix.of fun a b ↦
        match a, b with
        | 0, 0 => ρ 0 + ρ 3 + ρ 4
        | 0, 1 => -ρ 3
        | 0, 2 => -ρ 4
        | 1, 0 => -ρ 3
        | 1, 1 => ρ 1 + ρ 3 + ρ 5
        | 1, 2 => -ρ 5
        | 2, 0 => -ρ 4
        | 2, 1 => -ρ 5
        | 2, 2 => ρ 2 + ρ 4 + ρ 5 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_zero_zero (ρ : Fin 6 → ℝ) :
    sellingGramMatrix ρ 0 0 = ρ 0 + ρ 3 + ρ 4 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_zero_one (ρ : Fin 6 → ℝ) : sellingGramMatrix ρ 0 1 = -ρ 3 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_zero_two (ρ : Fin 6 → ℝ) : sellingGramMatrix ρ 0 2 = -ρ 4 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_one_zero (ρ : Fin 6 → ℝ) : sellingGramMatrix ρ 1 0 = -ρ 3 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_one_one (ρ : Fin 6 → ℝ) :
    sellingGramMatrix ρ 1 1 = ρ 1 + ρ 3 + ρ 5 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_one_two (ρ : Fin 6 → ℝ) : sellingGramMatrix ρ 1 2 = -ρ 5 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_two_zero (ρ : Fin 6 → ℝ) : sellingGramMatrix ρ 2 0 = -ρ 4 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_two_one (ρ : Fin 6 → ℝ) : sellingGramMatrix ρ 2 1 = -ρ 5 := (rfl)

@[simp, grind =]
theorem sellingGramMatrix_two_two (ρ : Fin 6 → ℝ) :
    sellingGramMatrix ρ 2 2 = ρ 2 + ρ 4 + ρ 5 := (rfl)

/-- The Selling Gram matrix `sellingGramMatrix ρ` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_sellingGramMatrix (ρ : Fin 6 → ℝ) :
    (sellingGramMatrix ρ).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sellingGramMatrix_def]

/-- The **spanning-tree determinant** $D(\rho) = \det M(\rho)$ of the Selling Gram matrix. -/
def sellingDet (ρ : Fin 6 → ℝ) : ℝ := (sellingGramMatrix ρ).det

/-- Definitional unfolding of `ZLattice.sellingDet`. -/
theorem sellingDet_def (ρ : Fin 6 → ℝ) : sellingDet ρ = (sellingGramMatrix ρ).det := (rfl)

/-- Explicit 16-spanning-tree expansion of `sellingDet ρ` as the sum over all $16$ spanning trees
of $K_4$ of the products of the three edge weights. -/
theorem sellingDet_eq_sum_trees (ρ : Fin 6 → ℝ) :
    sellingDet ρ =
      ρ 0 * ρ 1 * ρ 2 + ρ 0 * ρ 1 * ρ 4 + ρ 0 * ρ 1 * ρ 5 +
      ρ 0 * ρ 2 * ρ 3 + ρ 0 * ρ 2 * ρ 5 + ρ 0 * ρ 3 * ρ 4 +
      ρ 0 * ρ 3 * ρ 5 + ρ 0 * ρ 4 * ρ 5 + ρ 1 * ρ 2 * ρ 3 +
      ρ 1 * ρ 2 * ρ 4 + ρ 1 * ρ 3 * ρ 4 + ρ 1 * ρ 3 * ρ 5 +
      ρ 1 * ρ 4 * ρ 5 + ρ 2 * ρ 3 * ρ 4 + ρ 2 * ρ 3 * ρ 5 +
      ρ 2 * ρ 4 * ρ 5 := by
  rw [sellingDet_def, Matrix.det_fin_three]
  simp only [sellingGramMatrix_zero_zero, sellingGramMatrix_zero_one, sellingGramMatrix_zero_two,
    sellingGramMatrix_one_zero, sellingGramMatrix_one_one, sellingGramMatrix_one_two,
    sellingGramMatrix_two_zero, sellingGramMatrix_two_one, sellingGramMatrix_two_two]
  ring

/-- For a superbase `v` of `L`, the Gram matrix of `(v 1, v 2, v 3)` equals
`sellingGramMatrix (sellingParams v)`. -/
theorem IsSuperbase.gram_eq_sellingGramMatrix {L : Submodule ℤ E} {v : Fin 4 → E}
    (hv : IsSuperbase L v) :
    Matrix.of (fun a b : Fin 3 ↦ ⟪v a.succ, v b.succ⟫) = sellingGramMatrix (sellingParams v) := by
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hv.1
  have hv1 : v 1 = -(v 0 + v 2 + v 3) := eq_neg_of_add_eq_zero_left (by
    calc v 1 + (v 0 + v 2 + v 3) = v 0 + v 1 + v 2 + v 3 := by abel
      _ = 0 := hsum)
  have hv2 : v 2 = -(v 0 + v 1 + v 3) := eq_neg_of_add_eq_zero_left (by
    calc v 2 + (v 0 + v 1 + v 3) = v 0 + v 1 + v 2 + v 3 := by abel
      _ = 0 := hsum)
  have hv3 : v 3 = -(v 0 + v 1 + v 2) := eq_neg_of_add_eq_zero_left (by
    calc v 3 + (v 0 + v 1 + v 2) = v 0 + v 1 + v 2 + v 3 := by abel
      _ = 0 := hsum)
  ext a b
  fin_cases a <;> fin_cases b
  · change ⟪v 1, v 1⟫ = -⟪v 0, v 1⟫ + -⟪v 1, v 2⟫ + -⟪v 1, v 3⟫
    calc ⟪v 1, v 1⟫ = ⟪-(v 0 + v 2 + v 3), v 1⟫ := by rw [← hv1]
      _ = -⟪v 0, v 1⟫ + -⟪v 1, v 2⟫ + -⟪v 1, v 3⟫ := by
          simp only [inner_neg_left, inner_add_left, real_inner_comm (v 2) (v 1),
            real_inner_comm (v 3) (v 1)]
          ring
  · change ⟪v 1, v 2⟫ = -(-⟪v 1, v 2⟫); ring
  · change ⟪v 1, v 3⟫ = -(-⟪v 1, v 3⟫); ring
  · change ⟪v 2, v 1⟫ = -(-⟪v 1, v 2⟫); rw [real_inner_comm]; ring
  · change ⟪v 2, v 2⟫ = -⟪v 0, v 2⟫ + -⟪v 1, v 2⟫ + -⟪v 2, v 3⟫
    calc ⟪v 2, v 2⟫ = ⟪-(v 0 + v 1 + v 3), v 2⟫ := by rw [← hv2]
      _ = -⟪v 0, v 2⟫ + -⟪v 1, v 2⟫ + -⟪v 2, v 3⟫ := by
          simp only [inner_neg_left, inner_add_left, real_inner_comm (v 3) (v 2)]
          ring
  · change ⟪v 2, v 3⟫ = -(-⟪v 2, v 3⟫); ring
  · change ⟪v 3, v 1⟫ = -(-⟪v 1, v 3⟫); rw [real_inner_comm]; ring
  · change ⟪v 3, v 2⟫ = -(-⟪v 2, v 3⟫); rw [real_inner_comm]; ring
  · change ⟪v 3, v 3⟫ = -⟪v 0, v 3⟫ + -⟪v 1, v 3⟫ + -⟪v 2, v 3⟫
    calc ⟪v 3, v 3⟫ = ⟪-(v 0 + v 1 + v 2), v 3⟫ := by rw [← hv3]
      _ = -⟪v 0, v 3⟫ + -⟪v 1, v 3⟫ + -⟪v 2, v 3⟫ := by
          simp only [inner_neg_left, inner_add_left]
          ring

/-- Sum-of-squares expansion of the Selling quadratic form: for `x : Fin 3 → ℝ` and
`xt = Fin.cons 0 x`, `x ⬝ᵥ (sellingGramMatrix ρ *ᵥ x) = ∑_{i < j} ρ_{ij} (xt i - xt j)^2`. -/
theorem dotProduct_mulVec_sellingGramMatrix (ρ : Fin 6 → ℝ) (x : Fin 3 → ℝ) :
    let xt : Fin 4 → ℝ := Fin.cons 0 x
    x ⬝ᵥ (sellingGramMatrix ρ *ᵥ x) =
      ρ 0 * (xt 0 - xt 1) ^ 2 + ρ 1 * (xt 0 - xt 2) ^ 2 + ρ 2 * (xt 0 - xt 3) ^ 2 +
      ρ 3 * (xt 1 - xt 2) ^ 2 + ρ 4 * (xt 1 - xt 3) ^ 2 + ρ 5 * (xt 2 - xt 3) ^ 2 := by
  have hc1 : (Fin.cons 0 x : Fin 4 → ℝ) 1 = x 0 := rfl
  have hc2 : (Fin.cons 0 x : Fin 4 → ℝ) 2 = x 1 := rfl
  have hc3 : (Fin.cons 0 x : Fin 4 → ℝ) 3 = x 2 := rfl
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.cons_zero, hc1, hc2, hc3,
    sellingGramMatrix_zero_zero, sellingGramMatrix_zero_one, sellingGramMatrix_zero_two,
    sellingGramMatrix_one_zero, sellingGramMatrix_one_one, sellingGramMatrix_one_two,
    sellingGramMatrix_two_zero, sellingGramMatrix_two_one, sellingGramMatrix_two_two]
  ring

/-- Squared norm of a real linear combination of `(v 1, v 2, v 3)` in a superbase `v` expressed
via the Selling Gram matrix. -/
theorem IsSuperbase.norm_sq_sum_eq_dotProduct_sellingGramMatrix {L : Submodule ℤ E}
    {v : Fin 4 → E} (hv : IsSuperbase L v) (x : Fin 3 → ℝ) :
    ‖∑ a : Fin 3, x a • v a.succ‖ ^ 2 = x ⬝ᵥ (sellingGramMatrix (sellingParams v) *ᵥ x) := by
  have hgram := hv.gram_eq_sellingGramMatrix
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hconv : ∀ a b : Fin 3, ⟪v a.succ, v b.succ⟫ = sellingGramMatrix (sellingParams v) a b :=
    fun a b ↦ congrFun (congrFun hgram a) b
  simp_rw [hconv, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- If all six Selling parameters `ρ k` are nonnegative and `sellingDet ρ > 0`, then
`sellingGramMatrix ρ` is positive definite. -/
theorem posDef_sellingGramMatrix {ρ : Fin 6 → ℝ} (hρ : ∀ k : Fin 6, 0 ≤ ρ k)
    (hdet : 0 < sellingDet ρ) : (sellingGramMatrix ρ).PosDef := by
  have hpsd : (sellingGramMatrix ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_sellingGramMatrix ρ, fun x ↦ ?_⟩
    simpa only [star_trivial] using by
      rw [dotProduct_mulVec_sellingGramMatrix]
      have hc1 : (Fin.cons 0 x : Fin 4 → ℝ) 1 = x 0 := rfl
      have hc2 : (Fin.cons 0 x : Fin 4 → ℝ) 2 = x 1 := rfl
      have hc3 : (Fin.cons 0 x : Fin 4 → ℝ) 3 = x 2 := rfl
      have h0 : 0 ≤ ρ 0 * (0 - x 0) ^ 2 := mul_nonneg (hρ 0) (sq_nonneg _)
      have h1 : 0 ≤ ρ 1 * (0 - x 1) ^ 2 := mul_nonneg (hρ 1) (sq_nonneg _)
      have h2 : 0 ≤ ρ 2 * (0 - x 2) ^ 2 := mul_nonneg (hρ 2) (sq_nonneg _)
      have h3 : 0 ≤ ρ 3 * (x 0 - x 1) ^ 2 := mul_nonneg (hρ 3) (sq_nonneg _)
      have h4 : 0 ≤ ρ 4 * (x 0 - x 2) ^ 2 := mul_nonneg (hρ 4) (sq_nonneg _)
      have h5 : 0 ≤ ρ 5 * (x 1 - x 2) ^ 2 := mul_nonneg (hρ 5) (sq_nonneg _)
      simp only [Fin.cons_zero, hc1, hc2, hc3]
      linarith
  exact hpsd.posDef_iff_det_ne_zero.mpr (by rw [← sellingDet_def]; exact hdet.ne')

end SellingAlgebra

/-! ## Coset Minimality Modulo `2 • L` and Selling Potential Change -/

section CosetMinimalityAndStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary lemma: for integers `a, b, c, d` with `c, d ∈ {0, 1}` and `a - b ≡ c - d (mod 2)`,
`(c - d : ℝ)^2 ≤ (a - b : ℝ)^2`. -/
private lemma sq_sub_le_sq_sub_of_mod_two {a b c d : ℤ} (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (hmod : (a - b) % 2 = (c - d) % 2) : ((c - d : ℤ) : ℝ) ^ 2 ≤ ((a - b : ℤ) : ℝ) ^ 2 := by
  have hint : (c - d) ^ 2 ≤ (a - b) ^ 2 := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · nlinarith
    · have hne : a - b ≠ 0 := fun h ↦ by simp [h] at hmod
      nlinarith [Int.one_le_abs hne, sq_abs (a - b)]
    · have hne : a - b ≠ 0 := fun h ↦ by simp [h] at hmod
      nlinarith [Int.one_le_abs hne, sq_abs (a - b)]
    · nlinarith
  exact_mod_cast hint

/-- **Coset minimality mod `2 • L`**: for an obtuse superbase `v` of `L`, every partial sum
`∑ i ∈ S, v i` (`S : Finset (Fin 4)`) is a shortest vector in its coset modulo `2 • L`. -/
theorem IsObtuseSuperbase.norm_sq_sum_le_add_two_smul {L : Submodule ℤ E} {v : Fin 4 → E}
    (hv : IsObtuseSuperbase L v) (S : Finset (Fin 4)) {y : E} (hy : y ∈ L) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ ‖(∑ i ∈ S, v i) + (2 : ℤ) • y‖ ^ 2 := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hv.1.2.2.symm ▸ hy)
  let s : Fin 4 → ℤ := fun i ↦ if i ∈ S then 1 else 0
  have hsumS : ∑ i ∈ S, v i = ∑ a : Fin 3, (s a.succ - s 0) • v a.succ := by
    have hsum0 : ∑ i : Fin 4, s 0 • v i = 0 := by rw [← Finset.smul_sum, hv.1.1, smul_zero]
    have h1 : ∑ i ∈ S, v i = ∑ i : Fin 4, s i • v i := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [s, hi]
      · exact fun i _ hi ↦ by simp [s, hi]
    calc ∑ i ∈ S, v i = (∑ i : Fin 4, s i • v i) - ∑ i : Fin 4, s 0 • v i := by
          rw [h1, hsum0, sub_zero]
      _ = ∑ i : Fin 4, (s i - s 0) • v i := by rw [← Finset.sum_sub_distrib]; simp_rw [sub_smul]
      _ = ∑ a : Fin 3, (s a.succ - s 0) • v a.succ := by rw [Fin.sum_univ_succ]; simp
  let x : Fin 3 → ℤ := fun a ↦ s a.succ - s 0
  let w : Fin 3 → ℤ := fun a ↦ x a + 2 * z a
  have hvecS : ∑ i ∈ S, v i = ∑ a : Fin 3, (x a : ℝ) • v a.succ := by
    rw [hsumS]
    exact Finset.sum_congr rfl fun a _ ↦ (Int.cast_smul_eq_zsmul ℝ (x a) (v a.succ)).symm
  have hvecW : (∑ i ∈ S, v i) + (2 : ℤ) • y = ∑ a : Fin 3, (w a : ℝ) • v a.succ := by
    rw [hsumS, ← hz, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul, ← add_smul, Int.cast_smul_eq_zsmul]
  rw [hvecW, hvecS, hv.1.norm_sq_sum_eq_dotProduct_sellingGramMatrix,
    hv.1.norm_sq_sum_eq_dotProduct_sellingGramMatrix,
    dotProduct_mulVec_sellingGramMatrix, dotProduct_mulVec_sellingGramMatrix]
  let xr : Fin 4 → ℝ := Fin.cons 0 (fun a : Fin 3 ↦ (x a : ℝ))
  let wr : Fin 4 → ℝ := Fin.cons 0 (fun a : Fin 3 ↦ (w a : ℝ))
  let wt : Fin 4 → ℤ := Fin.cons 0 w
  have hs01 : ∀ i : Fin 4, s i = 0 ∨ s i = 1 := fun i ↦ by by_cases hi : i ∈ S <;> simp [s, hi]
  have hx_diff : ∀ i j : Fin 4, (xr i - xr j) ^ 2 = ((s i - s j : ℤ) : ℝ) ^ 2 := by
    intro i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp [xr]
    · simp only [xr, Fin.cons_zero, Fin.cons_succ, x, Int.cast_sub]; ring
    · simp only [xr, Fin.cons_zero, Fin.cons_succ, x, Int.cast_sub]; ring
    · simp only [xr, Fin.cons_succ, x, Int.cast_sub]; ring
  have hw_diff : ∀ i j : Fin 4, (wr i - wr j) ^ 2 = ((wt i - wt j : ℤ) : ℝ) ^ 2 := by
    intro i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;> simp [wr, wt]
  have hmod : ∀ i j : Fin 4, (wt i - wt j) % 2 = (s i - s j) % 2 := by
    intro i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
      simp [wt, w, x] <;> omega
  have hterm : ∀ i j : Fin 4, (xr i - xr j) ^ 2 ≤ (wr i - wr j) ^ 2 := fun i j ↦ by
    rw [hx_diff, hw_diff]
    exact sq_sub_le_sq_sub_of_mod_two (hs01 i) (hs01 j) (hmod i j)
  let ρ := sellingParams v
  have hρ := hv.sellingParams_nonneg
  change ρ 0 * (xr 0 - xr 1) ^ 2 + ρ 1 * (xr 0 - xr 2) ^ 2 + ρ 2 * (xr 0 - xr 3) ^ 2 +
      ρ 3 * (xr 1 - xr 2) ^ 2 + ρ 4 * (xr 1 - xr 3) ^ 2 + ρ 5 * (xr 2 - xr 3) ^ 2 ≤
    ρ 0 * (wr 0 - wr 1) ^ 2 + ρ 1 * (wr 0 - wr 2) ^ 2 + ρ 2 * (wr 0 - wr 3) ^ 2 +
      ρ 3 * (wr 1 - wr 2) ^ 2 + ρ 4 * (wr 1 - wr 3) ^ 2 + ρ 5 * (wr 2 - wr 3) ^ 2
  linarith [mul_le_mul_of_nonneg_left (hterm 0 1) (hρ 0),
    mul_le_mul_of_nonneg_left (hterm 0 2) (hρ 1), mul_le_mul_of_nonneg_left (hterm 0 3) (hρ 2),
    mul_le_mul_of_nonneg_left (hterm 1 2) (hρ 3), mul_le_mul_of_nonneg_left (hterm 1 3) (hρ 4),
    mul_le_mul_of_nonneg_left (hterm 2 3) (hρ 5)]

/-- Exact potential change under a Selling reduction step:
`∑ a, ‖sellingStep σ v a‖^2 = (∑ a, ‖v a‖^2) - 2 * ⟪v (σ 0), v (σ 1)⟫`. -/
theorem IsSuperbase.sum_norm_sq_sellingStep {L : Submodule ℤ E} {v : Fin 4 → E}
    (hv : IsSuperbase L v) (σ : Equiv.Perm (Fin 4)) :
    (∑ a : Fin 4, ‖ZLattice.sellingStep σ v a‖ ^ 2) =
      (∑ a : Fin 4, ‖v a‖ ^ 2) - 2 * ⟪v (σ 0), v (σ 1)⟫ := by
  have hsum : v (σ 2) + v (σ 3) = -(v (σ 0) + v (σ 1)) := by
    have h := (Equiv.sum_comp σ v).trans hv.1
    rw [Fin.sum_univ_four] at h
    exact eq_neg_of_add_eq_zero_left (by
      calc (v (σ 2) + v (σ 3)) + (v (σ 0) + v (σ 1))
          = v (σ 0) + v (σ 1) + v (σ 2) + v (σ 3) := by abel
        _ = 0 := h)
  rw [← Equiv.sum_comp σ (fun a ↦ ‖ZLattice.sellingStep σ v a‖ ^ 2),
    ← Equiv.sum_comp σ (fun a ↦ ‖v a‖ ^ 2)]
  simp only [Fin.sum_univ_four, sellingStep_apply_zero, sellingStep_apply_one,
    sellingStep_apply_two, sellingStep_apply_three, norm_neg, norm_add_sq_real]
  have hinner : ⟪v (σ 2), v (σ 0)⟫ + ⟪v (σ 3), v (σ 0)⟫ =
      -(‖v (σ 0)‖ ^ 2 + ⟪v (σ 0), v (σ 1)⟫) := by
    rw [← inner_add_left, hsum, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm (v (σ 1)) (v (σ 0))]
  linarith

end CosetMinimalityAndStep

/-! ## Voronoi's Obtuse Superbase Existence Theorem -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Voronoi's Obtuse Superbase Existence Theorem**: every full discrete `ℤ`-lattice `L` in a
3-dimensional real inner product space admits an obtuse superbase. -/
theorem exists_isObtuseSuperbase (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 3) : ∃ v : Fin 4 → E, IsObtuseSuperbase L v := by
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 3 := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hdim]
  let b : Basis (Fin 3) ℤ L := (Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcard)
  let v₀ : Fin 4 → E := Fin.cons (-(∑ a : Fin 3, (b a : E))) (fun a ↦ (b a : E))
  have hv₀ : IsSuperbase L v₀ := by
    rw [isSuperbase_iff]
    refine ⟨by simp [v₀, Fin.sum_univ_succ], fun i ↦
      Fin.cases (L.neg_mem (L.sum_mem fun a _ ↦ (b a).2)) (fun a ↦ (b a).2) i,
      le_antisymm (Submodule.span_le.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ (b a).2) fun x hx ↦ ?_⟩
    have hval : ∑ a : Fin 3, (b.repr ⟨x, hx⟩ a) • (b a : E) = x := by
      have hrepr : (∑ a : Fin 3, (b.repr ⟨x, hx⟩ a) • b a : L) = ⟨x, hx⟩ := b.sum_repr ⟨x, hx⟩
      have hcoe := congrArg (L.subtype : L → E) hrepr
      simpa only [map_sum, map_zsmul, Submodule.coe_subtype] using hcoe
    rw [← hval]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  set R : ℝ := ∑ a : Fin 4, ‖v₀ a‖ ^ 2
  set S : Set (Fin 4 → E) := {v : Fin 4 → E | IsSuperbase L v ∧ ∑ a : Fin 4, ‖v a‖ ^ 2 ≤ R}
  have hball_fin : (Metric.closedBall (0 : E) (Real.sqrt R) ∩ (L : Set E)).Finite :=
    L.toAddSubgroup.finite_inter Metric.isBounded_closedBall
  have hS_fin : S.Finite :=
    (Set.Finite.pi fun _ : Fin 4 ↦ hball_fin).subset fun v ⟨hv, hle⟩ a _ ↦ by
      refine ⟨?_, hv.2.1 a⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have ha_sq : ‖v a‖ ^ 2 ≤ R :=
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ a)).trans hle
      exact (Real.sqrt_sq (norm_nonneg (v a))).symm.trans_le (Real.sqrt_le_sqrt ha_sq)
  obtain ⟨v, ⟨hv, hvR⟩, hmin⟩ := S.exists_min_image (fun w : Fin 4 → E ↦ ∑ a : Fin 4, ‖w a‖ ^ 2)
    hS_fin ⟨v₀, hv₀, le_rfl⟩
  refine ⟨v, hv, fun i j hij ↦ ?_⟩
  by_contra! hpos
  have hcompl : Fintype.card ({k : Fin 4 // k ≠ i ∧ k ≠ j}) = 2 := by
    have : (Finset.univ.filter fun k : Fin 4 ↦ k ≠ i ∧ k ≠ j).card = 2 := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    simpa [Fintype.card_subtype] using this
  let e2 : Fin 2 ≃ {k : Fin 4 // k ≠ i ∧ k ≠ j} := (Fintype.equivFinOfCardEq hcompl).symm
  let k : Fin 4 := (e2 0).1
  let l : Fin 4 := (e2 1).1
  have hki : k ≠ i := (e2 0).2.1
  have hkj : k ≠ j := (e2 0).2.2
  have hli : l ≠ i := (e2 1).2.1
  have hlj : l ≠ j := (e2 1).2.2
  have hkl : k ≠ l := fun h ↦ absurd (e2.injective (Subtype.ext h)) (by decide)
  let f : Fin 4 → Fin 4 := ![i, j, k, l]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij hab).elim
    · exact (hki hab.symm).elim
    · exact (hli hab.symm).elim
    · exact (hij hab.symm).elim
    · rfl
    · exact (hkj hab.symm).elim
    · exact (hlj hab.symm).elim
    · exact (hki hab).elim
    · exact (hkj hab).elim
    · rfl
    · exact (hkl hab).elim
    · exact (hli hab).elim
    · exact (hlj hab).elim
    · exact (hkl hab.symm).elim
    · rfl
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hstep_sum := hv.sum_norm_sq_sellingStep σ
  change (∑ a : Fin 4, ‖sellingStep σ v a‖ ^ 2) = (∑ a : Fin 4, ‖v a‖ ^ 2) - 2 * ⟪v i, v j⟫
    at hstep_sum
  have hlt : (∑ a : Fin 4, ‖sellingStep σ v a‖ ^ 2) < ∑ a : Fin 4, ‖v a‖ ^ 2 := by linarith
  exact hlt.not_ge (hmin (sellingStep σ v) ⟨hv.sellingStep σ, hlt.le.trans hvR⟩)

end Existence

end ZLattice

/-! ## Matrix-Lattice Corollary for `EuclideanSpace ℝ (Fin 3)` -/

namespace Matrix

/-- **Matrix-lattice form of Voronoi's theorem**: for every invertible $3 \times 3$ real matrix `A`,
there exists a unimodular integer matrix `P` (`IsUnit P.det`) such that the columns of
`A * P.map Int.cast` form the last three vectors `(v 1, v 2, v 3)` of an obtuse superbase of
`A.euclideanColLattice`. -/
theorem exists_isObtuseSuperbase_euclideanColLattice {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.det ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, IsUnit P.det ∧
      ZLattice.IsObtuseSuperbase A.euclideanColLattice
        (Fin.cons (-(∑ a : Fin 3, WithLp.toLp 2 ((A * P.map Int.cast).col a)))
          (fun a : Fin 3 ↦ WithLp.toLp 2 ((A * P.map Int.cast).col a))) := by
  have : DiscreteTopology A.euclideanColLattice := discreteTopology_euclideanColLattice hA
  have : IsZLattice ℝ A.euclideanColLattice := isZLattice_euclideanColLattice hA
  obtain ⟨v, hv⟩ := ZLattice.exists_isObtuseSuperbase A.euclideanColLattice (by simp)
  choose z hz using fun a : Fin 3 ↦ (mem_euclideanColLattice_iff A (v a.succ)).mp (hv.1.2.1 a.succ)
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ z j i
  have hAP_col : ∀ a : Fin 3, WithLp.toLp 2 ((A * P.map Int.cast).col a) = v a.succ := fun a ↦ by
    rw [← hz a]; ext i; simp [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
  have hcol_mem : ∀ j : Fin 3, WithLp.toLp 2 (A.col j) ∈ A.euclideanColLattice := fun j ↦ by
    rw [euclideanColLattice_def]; exact Submodule.subset_span ⟨j, rfl⟩
  choose q hq using fun j : Fin 3 ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hv.1.2.2.symm ▸ hcol_mem j)
  let Q : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ q j i
  have hPQ_real : (A * (P * Q).map (Int.cast : ℤ → ℝ)) = A := by
    ext i j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) (hq j)
    have hsum_eq : (∑ a : Fin 3, q j a • v a.succ) i =
        (A * (P * Q).map (Int.cast : ℤ → ℝ)) i j := by
      simp_rw [← hAP_col]
      have hlhs :
          (∑ a : Fin 3, q j a • WithLp.toLp 2 ((A * P.map (Int.cast : ℤ → ℝ)).col a)) i =
          ∑ a : Fin 3, (q j a : ℝ) * ∑ k : Fin 3, A i k * (z a k : ℝ) := by
        simp [Matrix.mul_apply, P]
      have hrhs : (A * (P * Q).map (Int.cast : ℤ → ℝ)) i j =
          ∑ k : Fin 3, A i k * ∑ a : Fin 3, (z a k : ℝ) * (q j a : ℝ) := by
        simp [Matrix.mul_apply, P, Q]
      rw [hlhs, hrhs]
      calc ∑ a : Fin 3, (q j a : ℝ) * ∑ k : Fin 3, A i k * (z a k : ℝ)
          = ∑ a : Fin 3, ∑ k : Fin 3, A i k * ((z a k : ℝ) * (q j a : ℝ)) :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin 3, ∑ a : Fin 3, A i k * ((z a k : ℝ) * (q j a : ℝ)) := Finset.sum_comm
        _ = ∑ k : Fin 3, A i k * ∑ a : Fin 3, (z a k : ℝ) * (q j a : ℝ) :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
    simpa [hsum_eq] using hj
  have hPQ : P * Q = 1 := by
    have hunitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    have hreal : (P * Q).map (Int.cast : ℤ → ℝ) = 1 :=
      hunitA.mul_left_cancel (by simpa using hPQ_real)
    ext i j
    have hij := congrFun (congrFun hreal i) j
    by_cases h : i = j
    · subst h; simpa using hij
    · simpa [h] using hij
  have hPunit : IsUnit P.det :=
    isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [← Matrix.det_mul, hPQ, Matrix.det_one]⟩
  have hv_eq : Fin.cons (-(∑ a : Fin 3, WithLp.toLp 2 ((A * P.map Int.cast).col a)))
      (fun a : Fin 3 ↦ WithLp.toLp 2 ((A * P.map Int.cast).col a)) = v := by
    funext i
    refine Fin.cases ?_ (fun a ↦ by simp [hAP_col]) i
    simp only [Fin.cons_zero, hAP_col]
    have hsum : v 0 + ∑ a : Fin 3, v a.succ = 0 := by simpa [Fin.sum_univ_succ] using hv.1.1
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  exact ⟨P, hPunit, hv_eq ▸ hv⟩

end Matrix

/-! ## BCC Selling Uniqueness -/

namespace ZLattice

section BCCUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper integer quadratic form `Q(a, b, d) = a² + b² + d² + (a-b)² + (a-d)² + (b-d)²`. -/
private def bccQuad (a b d : ℤ) : ℤ :=
  a ^ 2 + b ^ 2 + d ^ 2 + (a - b) ^ 2 + (a - d) ^ 2 + (b - d) ^ 2

private lemma int_cases_abs_le_one {x : ℤ} (hx : |x| ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  omega

private lemma int_cases_abs_le_two {x : ℤ} (hx : |x| ≤ 2) :
    x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  omega

private lemma bccQuad_odd_ge_three {a b d : ℤ} (hodd : (a + b + d) % 2 = 1) :
    3 ≤ bccQuad a b d := by
  unfold bccQuad
  by_cases ha : 2 ≤ |a|
  · have : 4 ≤ a ^ 2 := by nlinarith [sq_abs a]
    nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
  · by_cases hb : 2 ≤ |b|
    · have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b]
      nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    · by_cases hd : 2 ≤ |d|
      · have : 4 ≤ d ^ 2 := by nlinarith [sq_abs d]
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b), sq_nonneg (a - d),
          sq_nonneg (b - d)]
      · rcases int_cases_abs_le_one (x := a) (by omega) with rfl | rfl | rfl <;>
          rcases int_cases_abs_le_one (x := b) (by omega) with rfl | rfl | rfl <;>
          rcases int_cases_abs_le_one (x := d) (by omega) with rfl | rfl | rfl <;> omega

private lemma bccQuad_eq_three_iff {a b d : ℤ} :
    bccQuad a b d = 3 ↔
      (a, b, d) = (1, 0, 0) ∨ (a, b, d) = (-1, 0, 0) ∨
      (a, b, d) = (0, 1, 0) ∨ (a, b, d) = (0, -1, 0) ∨
      (a, b, d) = (0, 0, 1) ∨ (a, b, d) = (0, 0, -1) ∨
      (a, b, d) = (1, 1, 1) ∨ (a, b, d) = (-1, -1, -1) := by
  unfold bccQuad
  constructor
  · intro h
    have ha : |a| ≤ 1 := by
      by_contra! hgt
      have : 4 ≤ a ^ 2 := by nlinarith [sq_abs a]
      nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    have hb : |b| ≤ 1 := by
      by_contra! hgt
      have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b]
      nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    have hd : |d| ≤ 1 := by
      by_contra! hgt
      have : 4 ≤ d ^ 2 := by nlinarith [sq_abs d]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    rcases int_cases_abs_le_one ha with rfl | rfl | rfl <;>
      rcases int_cases_abs_le_one hb with rfl | rfl | rfl <;>
      rcases int_cases_abs_le_one hd with rfl | rfl | rfl <;> simp at h ⊢
  · rintro (h | h | h | h | h | h | h | h) <;>
      obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp h <;> norm_num

private lemma bccQuad_even_ge_four {a b d : ℤ}
    (heven : (a + b + d) % 2 = 0) (hne : ¬ (a % 2 = 0 ∧ b % 2 = 0 ∧ d % 2 = 0)) :
    4 ≤ bccQuad a b d := by
  unfold bccQuad
  by_cases ha : 2 ≤ |a|
  · have : 4 ≤ a ^ 2 := by nlinarith [sq_abs a]
    nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
  · by_cases hb : 2 ≤ |b|
    · have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b]
      nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    · by_cases hd : 2 ≤ |d|
      · have : 4 ≤ d ^ 2 := by nlinarith [sq_abs d]
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b), sq_nonneg (a - d),
          sq_nonneg (b - d)]
      · rcases int_cases_abs_le_one (x := a) (by omega) with rfl | rfl | rfl <;>
          rcases int_cases_abs_le_one (x := b) (by omega) with rfl | rfl | rfl <;>
          rcases int_cases_abs_le_one (x := d) (by omega) with rfl | rfl | rfl <;> omega

private lemma bccQuad_eq_four_iff {a b d : ℤ} :
    bccQuad a b d = 4 ↔
      (a, b, d) = (1, 1, 0) ∨ (a, b, d) = (-1, -1, 0) ∨
      (a, b, d) = (1, 0, 1) ∨ (a, b, d) = (-1, 0, -1) ∨
      (a, b, d) = (0, 1, 1) ∨ (a, b, d) = (0, -1, -1) := by
  unfold bccQuad
  constructor
  · intro h
    have ha : |a| ≤ 2 := by
      by_contra! hgt
      have : 9 ≤ a ^ 2 := by nlinarith [sq_abs a]
      nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    have hb : |b| ≤ 2 := by
      by_contra! hgt
      have : 9 ≤ b ^ 2 := by nlinarith [sq_abs b]
      nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    have hd : |d| ≤ 2 := by
      by_contra! hgt
      have : 9 ≤ d ^ 2 := by nlinarith [sq_abs d]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    rcases int_cases_abs_le_two ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases int_cases_abs_le_two hb with rfl | rfl | rfl | rfl | rfl <;>
      rcases int_cases_abs_le_two hd with rfl | rfl | rfl | rfl | rfl <;> simp at h ⊢
  · rintro (h | h | h | h | h | h) <;>
      obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp h <;> norm_num

private lemma bccQuad_le_zero_imp {a b d : ℤ} (h : bccQuad a b d ≤ 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  unfold bccQuad at h
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d,
      sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]

omit [InnerProductSpace ℝ E] in
/-- Auxiliary: if `u` and `w` are superbases of `L` with `u` linearly independent over `ℤ`,
then the $3 \times 3$ change-of-basis matrix `Z` from `(u 1, u 2, u 3)` to `(w 1, w 2, w 3)` has
nonzero determinant `Z.det ≠ 0`. -/
private lemma det_coordMatrix_ne_zero {L : Submodule ℤ E} {u w : Fin 4 → E}
    (hu : IsSuperbase L u) (hw : IsSuperbase L w)
    (hu_linind : ∀ z : Fin 3 → ℤ, (∑ a : Fin 3, z a • u a.succ) = 0 → z = 0)
    (z : Fin 4 → Fin 3 → ℤ) (hz : ∀ i : Fin 4, ∑ a : Fin 3, z i a • u a.succ = w i) :
    (Matrix.of fun a j : Fin 3 ↦ z j.succ a).det ≠ 0 := by
  let Z : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun a j ↦ z j.succ a
  have hsurj : ∀ k : Fin 3, ∃ q : Fin 3 → ℤ, Z *ᵥ q = Pi.single k 1 := fun k ↦ by
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hw.2.2.symm ▸ hu.2.1 k.succ)
    refine ⟨q, ?_⟩
    have hcomb : ∑ a : Fin 3, ((Z *ᵥ q) a - (Pi.single k 1 : Fin 3 → ℤ) a) • u a.succ = 0 := by
      have h1 : ∑ j : Fin 3, q j • w j.succ = ∑ a : Fin 3, (Z *ᵥ q) a • u a.succ := by
        calc ∑ j : Fin 3, q j • w j.succ
            = ∑ j : Fin 3, q j • ∑ a : Fin 3, z j.succ a • u a.succ :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hz j.succ]
          _ = ∑ j : Fin 3, ∑ a : Fin 3, (z j.succ a * q j) • u a.succ :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [Finset.smul_sum]
                  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, mul_smul]
          _ = ∑ a : Fin 3, ∑ j : Fin 3, (z j.succ a * q j) • u a.succ := Finset.sum_comm
          _ = ∑ a : Fin 3, (Z *ᵥ q) a • u a.succ :=
                Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_smul]; rfl
      have h2 : ∑ a : Fin 3, ((Pi.single k 1 : Fin 3 → ℤ) a) • u a.succ = u k.succ := by
        simp [Pi.single_apply]
      rw [Finset.sum_congr rfl fun a _ ↦ sub_smul _ _ _, Finset.sum_sub_distrib, ← h1, hq, h2,
        sub_self]
    ext a
    exact sub_eq_zero.mp (congrFun (hu_linind _ hcomb) a)
  choose q hq using hsurj
  let Q : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun a k ↦ q k a
  have hZQ : Z * Q = 1 := by
    ext a k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrFun (hq k) a
  intro hdet0
  have h1 : Z.det * Q.det = 1 := by rw [← Matrix.det_mul, hZQ, Matrix.det_one]
  rw [hdet0, zero_mul] at h1
  exact zero_ne_one h1

/-- Auxiliary: if `z : Fin 4 → Fin 3 → ℤ` sums to `0` and has `z i = 0`,
then `det(z 1, z 2, z 3) = 0`. -/
private lemma det_coordMatrix_eq_zero_of_zero {z : Fin 4 → Fin 3 → ℤ}
    (hz_sum : ∀ a : Fin 3, ∑ i : Fin 4, z i a = 0) {i : Fin 4} (hi : z i = 0) :
    (Matrix.of fun a j : Fin 3 ↦ z j.succ a).det = 0 := by
  have hsucc0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hsucc1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hsucc0, hsucc1, hsucc2]
  fin_cases i
  · have h0 := hz_sum 0; have h1 := hz_sum 1; have h2 := hz_sum 2
    rw [Fin.sum_univ_four] at h0 h1 h2
    have c0 : z 0 0 = 0 := congrFun hi 0
    have c1 : z 0 1 = 0 := congrFun hi 1
    have c2 : z 0 2 = 0 := congrFun hi 2
    have e0 : z 3 0 = -(z 1 0 + z 2 0) := by omega
    have e1 : z 3 1 = -(z 1 1 + z 2 1) := by omega
    have e2 : z 3 2 = -(z 1 2 + z 2 2) := by omega
    rw [e0, e1, e2]; ring
  · have c0 : z 1 0 = 0 := congrFun hi 0
    have c1 : z 1 1 = 0 := congrFun hi 1
    have c2 : z 1 2 = 0 := congrFun hi 2
    rw [c0, c1, c2]; ring
  · have c0 : z 2 0 = 0 := congrFun hi 0
    have c1 : z 2 1 = 0 := congrFun hi 1
    have c2 : z 2 2 = 0 := congrFun hi 2
    rw [c0, c1, c2]; ring
  · have c0 : z 3 0 = 0 := congrFun hi 0
    have c1 : z 3 1 = 0 := congrFun hi 1
    have c2 : z 3 2 = 0 := congrFun hi 2
    rw [c0, c1, c2]; ring

/-- Auxiliary: if `z : Fin 4 → Fin 3 → ℤ` sums to `0` and has `z i + z j = 0` for `i ≠ j`,
then `det(z 1, z 2, z 3) = 0`. -/
private lemma det_coordMatrix_eq_zero_of_add_eq_zero {z : Fin 4 → Fin 3 → ℤ}
    (hz_sum : ∀ a : Fin 3, ∑ i : Fin 4, z i a = 0) {i j : Fin 4} (hij : i ≠ j)
    (hadd : ∀ a : Fin 3, z i a + z j a = 0) :
    (Matrix.of fun a k : Fin 3 ↦ z k.succ a).det = 0 := by
  have hsucc0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hsucc1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hsucc0, hsucc1, hsucc2]
  have s0 := hz_sum 0; have s1 := hz_sum 1; have s2 := hz_sum 2
  rw [Fin.sum_univ_four] at s0 s1 s2
  have hpair : (∀ a : Fin 3, z 2 a = -z 1 a) ∨ (∀ a : Fin 3, z 3 a = -z 1 a) ∨
      (∀ a : Fin 3, z 3 a = -z 2 a) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · right; right; intro a; have ha := hz_sum a; rw [Fin.sum_univ_four] at ha
      have h' := hadd a; change z 0 a + z 1 a = 0 at h'; omega
    · right; left; intro a; have ha := hz_sum a; rw [Fin.sum_univ_four] at ha
      have h' := hadd a; change z 0 a + z 2 a = 0 at h'; omega
    · left; intro a; have ha := hz_sum a; rw [Fin.sum_univ_four] at ha
      have h' := hadd a; change z 0 a + z 3 a = 0 at h'; omega
    · right; right; intro a; have ha := hz_sum a; rw [Fin.sum_univ_four] at ha
      have h' := hadd a; change z 1 a + z 0 a = 0 at h'; omega
    · exact (hij rfl).elim
    · left; intro a; have h' := hadd a; change z 1 a + z 2 a = 0 at h'; omega
    · right; left; intro a; have h' := hadd a; change z 1 a + z 3 a = 0 at h'; omega
    · right; left; intro a; have ha := hz_sum a; rw [Fin.sum_univ_four] at ha
      have h' := hadd a; change z 2 a + z 0 a = 0 at h'; omega
    · left; intro a; have h' := hadd a; change z 2 a + z 1 a = 0 at h'; omega
    · exact (hij rfl).elim
    · right; right; intro a; have h' := hadd a; change z 2 a + z 3 a = 0 at h'; omega
    · left; intro a; have ha := hz_sum a; rw [Fin.sum_univ_four] at ha
      have h' := hadd a; change z 3 a + z 0 a = 0 at h'; omega
    · right; left; intro a; have h' := hadd a; change z 3 a + z 1 a = 0 at h'; omega
    · right; right; intro a; have h' := hadd a; change z 3 a + z 2 a = 0 at h'; omega
    · exact (hij rfl).elim
  rcases hpair with hp | hp | hp
  · rw [hp 0, hp 1, hp 2]; ring
  · rw [hp 0, hp 1, hp 2]; ring
  · rw [hp 0, hp 1, hp 2]; ring

/-- Auxiliary: coset representative in `{0, 1}³` for an even-sum parity triple. -/
private lemma exists_bcc_coset_rep_even {a b d : ℤ} (hev : (a + b + d) % 2 = 0) :
    ∃ r : Fin 3 → ℤ,
      r 0 % 2 = a % 2 ∧ r 1 % 2 = b % 2 ∧ r 2 % 2 = d % 2 ∧ bccQuad (r 0) (r 1) (r 2) ≤ 4 := by
  have h0 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h1 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨![0, 0, 0], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · omega
  · omega
  · exact ⟨![0, 1, 1], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · omega
  · exact ⟨![1, 0, 1], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · exact ⟨![1, 1, 0], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · omega

private lemma exists_bcc_coset_rep_odd {a b d : ℤ} (hodd : (a + b + d) % 2 = 1) :
    ∃ r : Fin 3 → ℤ,
      r 0 % 2 = a % 2 ∧ r 1 % 2 = b % 2 ∧ r 2 % 2 = d % 2 ∧ bccQuad (r 0) (r 1) (r 2) = 3 := by
  have h0 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h1 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · exact ⟨![0, 0, 1], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · exact ⟨![0, 1, 0], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · omega
  · exact ⟨![1, 0, 0], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩
  · omega
  · omega
  · exact ⟨![1, 1, 1], by simp [h0], by simp [h1], by simp [h2], by simp [bccQuad]⟩

/-- Auxiliary combinatorial check: if `x, y ∈ ℤ³` both satisfy `bccQuad = 4` and
`bccQuad (x + y) ≤ 4`, then `x + y = 0`. -/
private lemma bccQuad_four_add_le_four_imp_zero {x0 x1 x2 y0 y1 y2 : ℤ}
    (hx : bccQuad x0 x1 x2 = 4) (hy : bccQuad y0 y1 y2 = 4)
    (hxy : bccQuad (x0 + y0) (x1 + y1) (x2 + y2) ≤ 4) :
    x0 + y0 = 0 ∧ x1 + y1 = 0 ∧ x2 + y2 = 0 := by
  rcases bccQuad_eq_four_iff.mp hx with h0 | h0 | h0 | h0 | h0 | h0 <;>
    obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp h0 <;>
    (rcases bccQuad_eq_four_iff.mp hy with h1 | h1 | h1 | h1 | h1 | h1 <;>
      obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp h1 <;>
      simp [bccQuad] at hxy ⊢)

/-- Auxiliary combinatorial check: if `x, y ∈ ℤ³` both satisfy `bccQuad = 3` and
`0 < bccQuad (x + y) ≤ 6`, then `bccQuad (x + y) = 4`. -/
private lemma bccQuad_three_add_eq_four {x0 x1 x2 y0 y1 y2 : ℤ}
    (hx : bccQuad x0 x1 x2 = 3) (hy : bccQuad y0 y1 y2 = 3)
    (hpos : 0 < bccQuad (x0 + y0) (x1 + y1) (x2 + y2))
    (hle : bccQuad (x0 + y0) (x1 + y1) (x2 + y2) ≤ 6) :
    bccQuad (x0 + y0) (x1 + y1) (x2 + y2) = 4 := by
  rcases bccQuad_eq_three_iff.mp hx with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp h0 <;>
    (rcases bccQuad_eq_three_iff.mp hy with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp h1 <;>
      simp [bccQuad] at hpos hle ⊢)

/-- **BCC Selling uniqueness**: if a `ℤ`-submodule `L` admits an obtuse superbase `u` with all six
Selling parameters equal to a positive constant `c > 0`, then every obtuse superbase `w` of `L`
also has all six Selling parameters equal to `c`. -/
theorem IsObtuseSuperbase.sellingParams_eq_const_of_exists {L : Submodule ℤ E}
    {u w : Fin 4 → E} (hu : IsObtuseSuperbase L u) (hw : IsObtuseSuperbase L w)
    {c : ℝ} (hc : 0 < c) (huc : ∀ k : Fin 6, sellingParams u k = c) :
    ∀ k : Fin 6, sellingParams w k = c := by
  have hu_norm_sq : ∀ z : Fin 3 → ℤ,
      ‖∑ a : Fin 3, z a • u a.succ‖ ^ 2 = c * (bccQuad (z 0) (z 1) (z 2) : ℝ) := fun z ↦ by
    have heq : ∑ a : Fin 3, z a • u a.succ = ∑ a : Fin 3, (z a : ℝ) • u a.succ :=
      Finset.sum_congr rfl fun a _ ↦ (Int.cast_smul_eq_zsmul ℝ (z a) (u a.succ)).symm
    have hc1 : (Fin.cons 0 (fun a : Fin 3 ↦ (z a : ℝ)) : Fin 4 → ℝ) 1 = (z 0 : ℝ) := rfl
    have hc2 : (Fin.cons 0 (fun a : Fin 3 ↦ (z a : ℝ)) : Fin 4 → ℝ) 2 = (z 1 : ℝ) := rfl
    have hc3 : (Fin.cons 0 (fun a : Fin 3 ↦ (z a : ℝ)) : Fin 4 → ℝ) 3 = (z 2 : ℝ) := rfl
    rw [heq, hu.1.norm_sq_sum_eq_dotProduct_sellingGramMatrix, dotProduct_mulVec_sellingGramMatrix]
    simp only [huc, Fin.cons_zero, hc1, hc2, hc3, bccQuad, Int.cast_add, Int.cast_pow, Int.cast_sub]
    ring
  have hu_linind : ∀ z : Fin 3 → ℤ, (∑ a : Fin 3, z a • u a.succ) = 0 → z = 0 := fun z hz ↦ by
    have h0 : ‖∑ a : Fin 3, z a • u a.succ‖ ^ 2 = 0 := by rw [hz, norm_zero, sq, mul_zero]
    rw [hu_norm_sq] at h0
    have hq0 : bccQuad (z 0) (z 1) (z 2) = 0 :=
      Int.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc.ne')
    obtain ⟨h0, h1, h2⟩ := bccQuad_le_zero_imp hq0.le
    ext a; fin_cases a <;> simp [h0, h1, h2]
  choose z hz using fun i : Fin 4 ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hu.1.2.2.symm ▸ hw.1.2.1 i)
  have hdet_ne : (Matrix.of fun a j : Fin 3 ↦ z j.succ a).det ≠ 0 :=
    det_coordMatrix_ne_zero hu.1 hw.1 hu_linind z hz
  have hz_sum : ∀ a : Fin 3, ∑ i : Fin 4, z i a = 0 := fun a ↦ by
    have h0 : ∑ b : Fin 3, (∑ i : Fin 4, z i b) • u b.succ = 0 := by
      calc ∑ b : Fin 3, (∑ i : Fin 4, z i b) • u b.succ
          = ∑ b : Fin 3, ∑ i : Fin 4, z i b • u b.succ :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_smul
        _ = ∑ i : Fin 4, ∑ b : Fin 3, z i b • u b.succ := Finset.sum_comm
        _ = ∑ i : Fin 4, w i := Finset.sum_congr rfl fun i _ ↦ hz i
        _ = 0 := hw.1.1
    exact congrFun (hu_linind _ h0) a
  have hmin_quad : ∀ S : Finset (Fin 4), ∀ r : Fin 3 → ℤ,
      (∀ a : Fin 3, r a % 2 = (∑ i ∈ S, z i a) % 2) →
      bccQuad (∑ i ∈ S, z i 0) (∑ i ∈ S, z i 1) (∑ i ∈ S, z i 2) ≤
        bccQuad (r 0) (r 1) (r 2) := fun S r hr ↦ by
    choose t ht using fun a : Fin 3 ↦
      (⟨(r a - ∑ i ∈ S, z i a) / 2, by have := hr a; omega⟩ : ∃ t : ℤ, r a - ∑ i ∈ S, z i a = 2 * t)
    let y : E := ∑ a : Fin 3, t a • u a.succ
    have hyL : y ∈ L := L.sum_mem fun a _ ↦ L.smul_mem _ (hu.1.2.1 a.succ)
    have hsumS : ∑ i ∈ S, w i = ∑ a : Fin 3, (∑ i ∈ S, z i a) • u a.succ := by
      calc ∑ i ∈ S, w i = ∑ i ∈ S, ∑ a : Fin 3, z i a • u a.succ :=
            Finset.sum_congr rfl fun i _ ↦ (hz i).symm
        _ = ∑ a : Fin 3, ∑ i ∈ S, z i a • u a.succ := Finset.sum_comm
        _ = ∑ a : Fin 3, (∑ i ∈ S, z i a) • u a.succ :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_smul.symm
    have hadd : (∑ i ∈ S, w i) + (2 : ℤ) • y = ∑ a : Fin 3, r a • u a.succ := by
      rw [hsumS, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, ← add_smul]
      congr 1; linarith [ht a]
    have hle := hw.norm_sq_sum_le_add_two_smul S hyL
    rw [hadd, hsumS, hu_norm_sq, hu_norm_sq] at hle
    exact_mod_cast le_of_mul_le_mul_left hle hc
  have hz_not_even : ∀ i : Fin 4, ¬ (z i 0 % 2 = 0 ∧ z i 1 % 2 = 0 ∧ z i 2 % 2 = 0) := fun i h ↦ by
    have hle := hmin_quad {i} 0 (fun a ↦ by fin_cases a <;> simp [h.1, h.2.1, h.2.2])
    simp only [Finset.sum_singleton, Pi.zero_apply] at hle
    have hle0 : bccQuad (z i 0) (z i 1) (z i 2) ≤ 0 := hle.trans_eq (by simp [bccQuad])
    obtain ⟨h0, h1, h2⟩ := bccQuad_le_zero_imp hle0
    have hzi0 : z i = 0 := by ext a; fin_cases a <;> simp [h0, h1, h2]
    exact hdet_ne (det_coordMatrix_eq_zero_of_zero hz_sum hzi0)
  have hparity_odd : ∀ i : Fin 4, (z i 0 + z i 1 + z i 2) % 2 = 1 := by
    by_contra! hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hi₀_even : (z i₀ 0 + z i₀ 1 + z i₀ 2) % 2 = 0 := by omega
    have hex_second_even : ∃ i₁ : Fin 4, i₁ ≠ i₀ ∧ (z i₁ 0 + z i₁ 1 + z i₁ 2) % 2 = 0 := by
      have htot : ((z 0 0 + z 0 1 + z 0 2) + (z 1 0 + z 1 1 + z 1 2) +
          (z 2 0 + z 2 1 + z 2 2) + (z 3 0 + z 3 1 + z 3 2)) % 2 = 0 := by
        have s0 := hz_sum 0; have s1 := hz_sum 1; have s2 := hz_sum 2
        rw [Fin.sum_univ_four] at s0 s1 s2; omega
      by_contra! hall
      have hodd_other : ∀ k : Fin 4, k ≠ i₀ → (z k 0 + z k 1 + z k 2) % 2 = 1 := fun k hk ↦ by
        have := hall k hk; omega
      fin_cases i₀
      · have h0 : (z 0 0 + z 0 1 + z 0 2) % 2 = 0 := hi₀_even
        have h1 := hodd_other 1 (by decide); have h2 := hodd_other 2 (by decide)
        have h3 := hodd_other 3 (by decide); omega
      · have h1 : (z 1 0 + z 1 1 + z 1 2) % 2 = 0 := hi₀_even
        have h0 := hodd_other 0 (by decide); have h2 := hodd_other 2 (by decide)
        have h3 := hodd_other 3 (by decide); omega
      · have h2 : (z 2 0 + z 2 1 + z 2 2) % 2 = 0 := hi₀_even
        have h0 := hodd_other 0 (by decide); have h1 := hodd_other 1 (by decide)
        have h3 := hodd_other 3 (by decide); omega
      · have h3 : (z 3 0 + z 3 1 + z 3 2) % 2 = 0 := hi₀_even
        have h0 := hodd_other 0 (by decide); have h1 := hodd_other 1 (by decide)
        have h2 := hodd_other 2 (by decide); omega
    obtain ⟨i₁, hi₁_ne, hi₁_even⟩ := hex_second_even
    have heven_eq4 : ∀ i : Fin 4, (z i 0 + z i 1 + z i 2) % 2 = 0 →
        bccQuad (z i 0) (z i 1) (z i 2) = 4 := fun i hev ↦ by
      obtain ⟨r, hr0, hr1, hr2, hr4⟩ := exists_bcc_coset_rep_even hev
      have hle := (hmin_quad {i} r (fun a ↦ by fin_cases a <;> simp [hr0, hr1, hr2])).trans hr4
      simp only [Finset.sum_singleton] at hle
      exact le_antisymm hle (bccQuad_even_ge_four hev (hz_not_even i))
    obtain ⟨r, hr0, hr1, hr2, hr4⟩ :=
      exists_bcc_coset_rep_even (a := z i₀ 0 + z i₁ 0) (b := z i₀ 1 + z i₁ 1)
        (d := z i₀ 2 + z i₁ 2) (by omega)
    have hbound := (hmin_quad {i₀, i₁} r (fun a ↦ by
      rw [Finset.sum_pair hi₁_ne.symm]; fin_cases a <;> assumption)).trans hr4
    rw [Finset.sum_pair hi₁_ne.symm, Finset.sum_pair hi₁_ne.symm,
      Finset.sum_pair hi₁_ne.symm] at hbound
    have h3 := bccQuad_four_add_le_four_imp_zero (heven_eq4 i₀ hi₀_even) (heven_eq4 i₁ hi₁_even)
      hbound
    have hzero : ∀ a : Fin 3, z i₀ a + z i₁ a = 0 := fun a ↦ by
      fin_cases a <;> simp [h3.1, h3.2.1, h3.2.2]
    exact hdet_ne (det_coordMatrix_eq_zero_of_add_eq_zero hz_sum hi₁_ne.symm hzero)
  have hw_classify : ∀ i : Fin 4, bccQuad (z i 0) (z i 1) (z i 2) = 3 := fun i ↦ by
    obtain ⟨r, hr0, hr1, hr2, hr3⟩ := exists_bcc_coset_rep_odd (hparity_odd i)
    have hle := hmin_quad {i} r (fun a ↦ by fin_cases a <;> simp [hr0, hr1, hr2])
    simp only [Finset.sum_singleton, hr3] at hle
    exact le_antisymm hle (bccQuad_odd_ge_three (hparity_odd i))
  have hinner_u : ∀ i j : Fin 4, i ≠ j → ⟪w i, w j⟫ = -c := fun i j hij ↦ by
    have hnorm_i : ‖w i‖ ^ 2 = 3 * c := by
      rw [← hz i, hu_norm_sq, hw_classify i]; push_cast; ring
    have hnorm_j : ‖w j‖ ^ 2 = 3 * c := by
      rw [← hz j, hu_norm_sq, hw_classify j]; push_cast; ring
    have hwij : w i + w j = ∑ a : Fin 3, (z i a + z j a) • u a.succ := by
      rw [← hz i, ← hz j, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ (add_smul ..).symm
    have hsum_inner : ⟪w i, w j⟫ = (‖w i + w j‖ ^ 2 - ‖w i‖ ^ 2 - ‖w j‖ ^ 2) / 2 := by
      rw [norm_add_sq_real]; ring
    have hwij_ne : w i + w j ≠ 0 := fun h0 ↦
      hdet_ne (det_coordMatrix_eq_zero_of_add_eq_zero hz_sum hij fun a ↦
        congrFun (hu_linind _ (hwij.symm.trans h0)) a)
    have hnorm_pos : 0 < bccQuad (z i 0 + z j 0) (z i 1 + z j 1) (z i 2 + z j 2) := by
      have hpos : (0 : ℝ) < ‖w i + w j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwij_ne)
      rw [hwij, hu_norm_sq] at hpos
      exact_mod_cast pos_of_mul_pos_right hpos hc.le
    have hnorm_le : bccQuad (z i 0 + z j 0) (z i 1 + z j 1) (z i 2 + z j 2) ≤ 6 := by
      have hle : ‖w i + w j‖ ^ 2 ≤ 6 * c := by
        have := hw.2 i j hij; rw [hsum_inner, hnorm_i, hnorm_j] at this; linarith
      rw [hwij, hu_norm_sq] at hle
      have hle' : (bccQuad (z i 0 + z j 0) (z i 1 + z j 1) (z i 2 + z j 2) : ℝ) ≤ (6 : ℤ) :=
        le_of_mul_le_mul_left (by push_cast; linarith) hc
      exact Int.cast_le.mp hle'
    have hq4 := bccQuad_three_add_eq_four (hw_classify i) (hw_classify j) hnorm_pos hnorm_le
    rw [hsum_inner, hnorm_i, hnorm_j, hwij, hu_norm_sq, hq4]
    push_cast; ring
  intro k
  fin_cases k
  · change sellingParams w 0 = c; rw [sellingParams_zero, hinner_u 0 1 (by decide)]; ring
  · change sellingParams w 1 = c; rw [sellingParams_one, hinner_u 0 2 (by decide)]; ring
  · change sellingParams w 2 = c; rw [sellingParams_two, hinner_u 0 3 (by decide)]; ring
  · change sellingParams w 3 = c; rw [sellingParams_three, hinner_u 1 2 (by decide)]; ring
  · change sellingParams w 4 = c; rw [sellingParams_four, hinner_u 1 3 (by decide)]; ring
  · change sellingParams w 5 = c; rw [sellingParams_five, hinner_u 2 3 (by decide)]; ring

end BCCUniqueness

/-! ## Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The canonical obtuse superbase `(-(e₀ + e₁ + e₂), e₀, e₁, e₂)` of the standard cubic lattice
`(1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice = ℤ³`. -/
noncomputable def stdCubicSuperbase : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons (WithLp.toLp 2 ![-1, -1, -1])
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

/-- Definitional unfolding of `ZLattice.stdCubicSuperbase`. -/
theorem stdCubicSuperbase_def :
    stdCubicSuperbase =
      Fin.cons (WithLp.toLp 2 ![-1, -1, -1])
        ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]] := (rfl)

/-- Positive witness: `stdCubicSuperbase` is an obtuse superbase of the standard integer lattice
`(1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice`. -/
theorem isObtuseSuperbase_stdCubicSuperbase :
    IsObtuseSuperbase (1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice stdCubicSuperbase := by
  have hsuper :
      IsSuperbase (1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice stdCubicSuperbase := by
    rw [isSuperbase_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext a
      fin_cases a <;> simp [stdCubicSuperbase, Fin.sum_univ_four]
    · intro i
      rw [Matrix.mem_euclideanColLattice_iff]
      fin_cases i
      · exact ⟨![-1, -1, -1], by ext a; fin_cases a <;> simp [stdCubicSuperbase]⟩
      · exact ⟨![1, 0, 0], by ext a; fin_cases a <;> simp [stdCubicSuperbase]⟩
      · exact ⟨![0, 1, 0], by ext a; fin_cases a <;> simp [stdCubicSuperbase]⟩
      · exact ⟨![0, 0, 1], by ext a; fin_cases a <;> simp [stdCubicSuperbase]⟩
    · refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
      · rintro _ ⟨a, rfl⟩
        change stdCubicSuperbase a.succ ∈ (1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice
        rw [Matrix.mem_euclideanColLattice_iff]
        fin_cases a
        · exact ⟨![1, 0, 0], by ext b; fin_cases b <;> simp [stdCubicSuperbase]⟩
        · exact ⟨![0, 1, 0], by ext b; fin_cases b <;> simp [stdCubicSuperbase]⟩
        · exact ⟨![0, 0, 1], by ext b; fin_cases b <;> simp [stdCubicSuperbase]⟩
      · obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff _ _).mp hx
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨z, by ext a; fin_cases a <;> simp [stdCubicSuperbase, Fin.sum_univ_three]⟩
  rw [isObtuseSuperbase_iff_sellingParams_nonneg]
  refine ⟨hsuper, fun k ↦ ?_⟩
  fin_cases k <;>
    simp [sellingParams, stdCubicSuperbase, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]

/-- The canonical obtuse superbase of the body-centered cubic (BCC) lattice `D₃*` with vectors
`(-1, -1, -1)`, `(1, 1, -1)`, `(1, -1, 1)`, `(-1, 1, 1)` and equal Selling parameters `ρ k = 1`. -/
noncomputable def bccSuperbase : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![-1, -1, -1], WithLp.toLp 2 ![1, 1, -1],
    WithLp.toLp 2 ![1, -1, 1], WithLp.toLp 2 ![-1, 1, 1]]

/-- Definitional unfolding of `ZLattice.bccSuperbase`. -/
theorem bccSuperbase_def :
    bccSuperbase =
      ![WithLp.toLp 2 ![-1, -1, -1], WithLp.toLp 2 ![1, 1, -1],
        WithLp.toLp 2 ![1, -1, 1], WithLp.toLp 2 ![-1, 1, 1]] := (rfl)

/-- Every Selling parameter of `bccSuperbase` equals `1`. -/
@[simp, grind =]
theorem sellingParams_bccSuperbase (k : Fin 6) : sellingParams bccSuperbase k = 1 := by
  fin_cases k <;>
    simp [sellingParams, bccSuperbase, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]

/-- Positive BCC witness: `bccSuperbase` is an obtuse superbase of its generated lattice with all
six Selling parameters equal to `1`. -/
theorem isObtuseSuperbase_bccSuperbase :
    IsObtuseSuperbase (Submodule.span ℤ (Set.range fun a : Fin 3 ↦ bccSuperbase a.succ))
      bccSuperbase := by
  rw [isObtuseSuperbase_iff_sellingParams_nonneg]
  refine ⟨⟨?_, ?_, rfl⟩, fun k ↦ by rw [sellingParams_bccSuperbase]; norm_num⟩
  · ext a
    fin_cases a <;> simp [bccSuperbase, Fin.sum_univ_four]
  · intro i
    fin_cases i
    · change bccSuperbase 0 ∈ Submodule.span ℤ (Set.range fun a : Fin 3 ↦ bccSuperbase a.succ)
      have h0 : bccSuperbase 0 = -(bccSuperbase 1 + bccSuperbase 2 + bccSuperbase 3) := by
        ext a
        fin_cases a <;> simp [bccSuperbase]
      rw [h0]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.subset_span ⟨2, rfl⟩))
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩

/-- A sheared superbase of `(1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice = ℤ³` that is
**not** obtuse: `(-(2 e₀ + e₁ + e₂), e₀, e₀ + e₁, e₂)` has `⟪v 1, v 2⟫ = 1 > 0`. -/
noncomputable def nonObtuseCubicSuperbase : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons (WithLp.toLp 2 ![-2, -1, -1])
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

/-- Definitional unfolding of `ZLattice.nonObtuseCubicSuperbase`. -/
theorem nonObtuseCubicSuperbase_def :
    nonObtuseCubicSuperbase =
      Fin.cons (WithLp.toLp 2 ![-2, -1, -1])
        ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, 1]] := (rfl)

/-- `nonObtuseCubicSuperbase` is a valid superbase of the standard integer lattice
`(1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice`. -/
theorem isSuperbase_nonObtuseCubicSuperbase :
    IsSuperbase (1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice nonObtuseCubicSuperbase := by
  rw [isSuperbase_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext a
    fin_cases a <;> simp [nonObtuseCubicSuperbase, Fin.sum_univ_four]; norm_num
  · intro i
    rw [Matrix.mem_euclideanColLattice_iff]
    fin_cases i
    · exact ⟨![-2, -1, -1], by ext a; fin_cases a <;> simp [nonObtuseCubicSuperbase]⟩
    · exact ⟨![1, 0, 0], by ext a; fin_cases a <;> simp [nonObtuseCubicSuperbase]⟩
    · exact ⟨![1, 1, 0], by ext a; fin_cases a <;> simp [nonObtuseCubicSuperbase]⟩
    · exact ⟨![0, 0, 1], by ext a; fin_cases a <;> simp [nonObtuseCubicSuperbase]⟩
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨a, rfl⟩
      change nonObtuseCubicSuperbase a.succ ∈ (1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice
      rw [Matrix.mem_euclideanColLattice_iff]
      fin_cases a
      · exact ⟨![1, 0, 0], by ext b; fin_cases b <;> simp [nonObtuseCubicSuperbase]⟩
      · exact ⟨![1, 1, 0], by ext b; fin_cases b <;> simp [nonObtuseCubicSuperbase]⟩
      · exact ⟨![0, 0, 1], by ext b; fin_cases b <;> simp [nonObtuseCubicSuperbase]⟩
    · obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff _ _).mp hx
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨![z 0 - z 1, z 1, z 2], by
        ext a; fin_cases a <;> simp [nonObtuseCubicSuperbase, Fin.sum_univ_three]⟩

/-- Negative witness: `nonObtuseCubicSuperbase` is not an obtuse superbase of
`(1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice`, since `⟪v 1, v 2⟫ = 1 > 0`. -/
theorem not_isObtuseSuperbase_nonObtuseCubicSuperbase :
    ¬ IsObtuseSuperbase (1 : Matrix (Fin 3) (Fin 3) ℝ).euclideanColLattice
      nonObtuseCubicSuperbase := by
  intro h
  have h12 : ⟪nonObtuseCubicSuperbase 1, nonObtuseCubicSuperbase 2⟫ ≤ 0 := h.2 1 2 (by decide)
  have heq : ⟪nonObtuseCubicSuperbase 1, nonObtuseCubicSuperbase 2⟫ = 1 := by
    simp [nonObtuseCubicSuperbase, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
  linarith

end Witnesses

end ZLattice
