module

public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.BraidFan
public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.Vertices

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Minkowski Additivity, Facet Characterization, and Relative-Interior Inclusion

Minkowski-sum and scaling calculus, the Edmonds–Postnikov–Aguiar–Ardila bijection between
generalized permutahedra and normalized supermodular set functions, affine hull, full-dimensionality
and relative-interior characterization, relative-interior inclusion criteria, canonical models, and
sharpness witnesses for `PaperLib.GeneralizedPermutahedron`:

- **Minkowski additivity & scaling**: `basePolyhedron_add`, `basePolyhedron_smul`, and
  `basePolyhedron_finsetSum` commute Minkowski sums and nonnegative scalings with `basePolyhedron`;
  `IsGeneralizedPermutahedron` is closed under addition, nonnegative scaling, and singletons; a
  `Fin 3` witness shows strict inclusion `G_{z₁} + G_{z₂} ⊂ G_{z₁ + z₂}` without supermodularity.
- **Edmonds–Postnikov–Aguiar–Ardila bijection**: `gpSetFn P S = sInf ((fun v ↦ ∑ e ∈ S, v e) '' P)`
  is attained on every generalized permutahedron `P`, recovers `z` on `basePolyhedron z`, respects
  Minkowski sums and nonnegative scaling, is normalized and supermodular, and reconstructs
  `P = basePolyhedron (gpSetFn P)`.
- **Affine hull, full-dimensionality & relative interior**: `v ↦ ∑ e ∈ S, v e` is constant on
  `basePolyhedron z` iff `z S + z Sᶜ = z Finset.univ`; on nonempty `V`, full-dimensionality
  `Module.finrank ℝ (vectorSpan ℝ (basePolyhedron z)) = Fintype.card V - 1` is equivalent to
  `affineSpan ℝ (basePolyhedron z) = constantSumHyperplane (z Finset.univ)` and to strict splits
  `z S + z Sᶜ < z Finset.univ`; `v ∈ intrinsicInterior ℝ (basePolyhedron z)` iff
  `v ∈ basePolyhedron z` and `z S < ∑ e ∈ S, v e` on every non-tight nonempty proper split.
- **Inclusion criteria, canonical models & sharpness**: general and full-dimensional inclusion
  equivalences plus automatic full-dimensionality under `zB S < zA S`; base-polyhedron models for
  `permutohedron n` and scaled face simplices `c • simplex T`; the strict witness
  `2 / (n * (n + 1)) • permutohedron n ⊂ intrinsicInterior ℝ (simplex Finset.univ)` (`2 ≤ n`); and
  `Fin 2` sharpness counterexamples.

## Main declarations

- `PaperLib.GeneralizedPermutahedron.isSupermodular_sum_smul`,
  `PaperLib.GeneralizedPermutahedron.isSupermodular_subsetIndicator`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_sum_eq_singleton`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_add`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedronBody_add`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_smul`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_finsetSum`,
  `PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_add`,
  `PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_smul`,
  `PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_singleton`,
  `PaperLib.GeneralizedPermutahedron.exists_nonSupermodular_basePolyhedron_add_ssubset`.
- `PaperLib.GeneralizedPermutahedron.gpSetFn`,
  `PaperLib.GeneralizedPermutahedron.gpSetFn_empty`,
  `PaperLib.GeneralizedPermutahedron.isLeast_sum_of_isGeneralizedPermutahedron`,
  `PaperLib.GeneralizedPermutahedron.gpSetFn_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.gpSetFn_add`,
  `PaperLib.GeneralizedPermutahedron.gpSetFn_smul`,
  `PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron.isSupermodular_gpSetFn`,
  `PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron.eq_basePolyhedron_gpSetFn`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_inj`,
  `PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_iff_exists_basePolyhedron`.
- `PaperLib.GeneralizedPermutahedron.constantSumHyperplane`,
  `PaperLib.GeneralizedPermutahedron.vectorSpan_basePolyhedron_le_orthogonal_linealitySpan`,
  `PaperLib.GeneralizedPermutahedron.sum_eq_const_on_basePolyhedron_iff`,
  `PaperLib.GeneralizedPermutahedron.finrank_vectorSpan_basePolyhedron_eq_sub_one_iff`,
  `PaperLib.GeneralizedPermutahedron.affineSpan_basePolyhedron_eq_constantSumHyperplane_iff`,
  `PaperLib.GeneralizedPermutahedron.mem_intrinsicInterior_basePolyhedron_iff`.
- `PaperLib.GeneralizedPermutahedron.basePolyhedron_subset_intrinsicInterior_iff`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_subset_intrinsicInterior_of_lt`,
  `PaperLib.GeneralizedPermutahedron.finrank_vectorSpan_basePolyhedron_eq_sub_one_of_lt`,
  `PaperLib.GeneralizedPermutahedron.basePolyhedron_subset_intrinsicInterior_iff_of_fullDim`.
- `PaperLib.GeneralizedPermutahedron.permutohedron_eq_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.finrank_vectorSpan_permutohedron`,
  `PaperLib.GeneralizedPermutahedron.simplex`,
  `PaperLib.GeneralizedPermutahedron.smul_simplex_eq_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.finsetSum_smul_simplex_eq_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.scaled_permutohedron_ssubset_intrinsicInterior_simplex`,
  `PaperLib.GeneralizedPermutahedron.exists_subset_intrinsicInterior_not_lt_of_not_fullDim`,
  `PaperLib.GeneralizedPermutahedron.exists_not_subset_intrinsicInterior_of_tight_splits_lt`.

## References

- J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*, Combinatorial
  Optimization - Eureka, You Shrink! (2003), DOI: 10.1007/3-540-36478-1_2
- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  DOI: 10.1093/imrn/rnn153
- M. Aguiar and F. Ardila, *Hopf Monoids and Generalized Permutahedra*, Mem. Amer. Math. Soc.
  (2023), DOI: 10.1090/memo/1437
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: 10.1515/9781400873173
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.GeneralizedPermutahedron

/-! ### 1. Minkowski additivity, nonnegative scaling, and supermodular closure -/

section SupermodularClosure

/-- Finite nonnegative linear combinations of supermodular lattice functions are supermodular. -/
theorem isSupermodular_sum_smul {ι R K L : Type*} [Lattice L] [Zero R] [Preorder R]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] [DistribSMul R K] [PosSMulMono R K]
    (s : Finset ι) {c : ι → R} {z : ι → L → K}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, IsSupermodular (z i)) :
    IsSupermodular (fun a ↦ ∑ i ∈ s, c i • z i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSupermodular_const (0 : K)
  | @insert j t hj ih =>
    rw [show (fun a ↦ ∑ i ∈ insert j t, c i • z i a) =
        fun a ↦ c j • z j a + ∑ i ∈ t, c i • z i a from funext fun _ ↦ Finset.sum_insert hj]
    exact ((hz j (Finset.mem_insert_self j t)).smul (hc j (Finset.mem_insert_self j t))).add
      (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)))

/-- For any `T : Finset V` and `0 ≤ c`, `S ↦ if T ⊆ S then c else 0` is supermodular. -/
theorem isSupermodular_subsetIndicator {V : Type*} [DecidableEq V] (T : Finset V) {c : ℝ}
    (hc : 0 ≤ c) :
    IsSupermodular (fun S : Finset V ↦ if T ⊆ S then c else 0) := by
  intro A B
  change (if T ⊆ A then c else 0) + (if T ⊆ B then c else 0) ≤
    (if T ⊆ A ∪ B then c else 0) + (if T ⊆ A ∩ B then c else 0)
  by_cases hA : T ⊆ A <;> by_cases hB : T ⊆ B
  · simp [hA, hB, hA.trans Finset.subset_union_left, Finset.subset_inter hA hB]
  · have hI : ¬ T ⊆ A ∩ B := fun h ↦ hB (h.trans Finset.inter_subset_right)
    simp [hA, hB, hA.trans Finset.subset_union_left, hI]
  · have hI : ¬ T ⊆ A ∩ B := fun h ↦ hA (h.trans Finset.inter_subset_left)
    simp [hA, hB, hB.trans Finset.subset_union_right, hI]
  · have hI : ¬ T ⊆ A ∩ B := fun h ↦ hA (h.trans Finset.inter_subset_left)
    simp only [hA, hB, hI, ↓reduceIte, add_zero]; split_ifs <;> linarith

end SupermodularClosure

private lemma continuous_subsetSum {V : Type*} (S : Finset V) :
    Continuous (fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) :=
  continuous_finsetSum S fun e _ ↦ (EuclideanSpace.proj e).continuous

section MinkowskiBasic

variable {V : Type*} [Fintype V]

private lemma compl_nonempty_of_ne_univ [DecidableEq V] {S : Finset V} (hSnu : S ≠ Finset.univ) :
    Sᶜ.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hSnu (by simpa using congrArg compl h)

private lemma compl_ne_univ_of_nonempty [DecidableEq V] {S : Finset V} (hSne : S.Nonempty) :
    Sᶜ ≠ Finset.univ :=
  fun h ↦ hSne.ne_empty (by simpa using congrArg compl h)

/-- The base polyhedron of the modular coordinate-sum function `S ↦ ∑ e ∈ S, v e` is `{v}`. -/
theorem basePolyhedron_sum_eq_singleton (v : EuclideanSpace ℝ V) :
    basePolyhedron (fun S : Finset V ↦ ∑ e ∈ S, v e) = {v} := by
  classical
  ext x; simp only [mem_basePolyhedron_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨htot, hS⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, fun _ ↦ le_rfl⟩⟩
  have hge (e : V) : 0 ≤ x e - v e := by
    have he := hS {e}; simp only [Finset.sum_singleton] at he; linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hge e).mp
    (by rw [Finset.sum_sub_distrib, htot, sub_self])
  ext e; linarith [hzero e (Finset.mem_univ e)]

/-- The base polyhedron of the identically zero set function is `{0}`. -/
@[simp]
theorem basePolyhedron_zero :
    basePolyhedron (fun _ : Finset V ↦ (0 : ℝ)) = {(0 : EuclideanSpace ℝ V)} := by
  simpa using basePolyhedron_sum_eq_singleton (0 : EuclideanSpace ℝ V)

/-- Unconditional Minkowski inclusion `G_{z₁} + G_{z₂} ⊆ G_{z₁ + z₂}` without supermodularity. -/
theorem basePolyhedron_add_subset (z₁ z₂ : Finset V → ℝ) :
    basePolyhedron z₁ + basePolyhedron z₂ ⊆ basePolyhedron (fun S ↦ z₁ S + z₂ S) := by
  rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [mem_basePolyhedron_iff] at hv₁ hv₂ ⊢
  refine ⟨by simp [Finset.sum_add_distrib, hv₁.1, hv₂.1], fun S ↦ ?_⟩
  simp only [PiLp.add_apply, Finset.sum_add_distrib]; exact add_le_add (hv₁.2 S) (hv₂.2 S)

/-- Every singleton `{v}` in `EuclideanSpace ℝ V` is a generalized permutahedron. -/
theorem isGeneralizedPermutahedron_singleton (v : EuclideanSpace ℝ V) :
    IsGeneralizedPermutahedron ({v} : Set (EuclideanSpace ℝ V)) := by
  classical
  rw [← basePolyhedron_sum_eq_singleton v]
  exact isGeneralizedPermutahedron_basePolyhedron (by simp) (isSupermodular_finsetSum fun e ↦ v e)

end MinkowskiBasic

section MinkowskiSupermodular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Minkowski additivity** of supermodular base polyhedra: for normalized supermodular set
functions `z₁, z₂ : Finset V → ℝ`, `G_{z₁} + G_{z₂} = G_{z₁ + z₂}`. -/
theorem basePolyhedron_add {z₁ z₂ : Finset V → ℝ}
    (h0₁ : z₁ ∅ = 0) (hz₁ : IsSupermodular z₁) (h0₂ : z₂ ∅ = 0) (hz₂ : IsSupermodular z₂) :
    basePolyhedron z₁ + basePolyhedron z₂ = basePolyhedron (fun S ↦ z₁ S + z₂ S) := by
  refine Subset.antisymm (basePolyhedron_add_subset z₁ z₂) ?_
  rw [basePolyhedron_eq_convexHull_greedyVertex (by simp [h0₁, h0₂]) (hz₁.add hz₂)]
  refine convexHull_min ?_ ((convex_basePolyhedron z₁).add (convex_basePolyhedron z₂))
  rintro _ ⟨σ, rfl⟩; dsimp only
  rw [show greedyVertex σ (fun S ↦ z₁ S + z₂ S) = greedyVertex σ z₁ + greedyVertex σ z₂ from
    greedyVertex_add σ z₁ z₂]
  exact Set.add_mem_add (greedyVertex_mem_basePolyhedron σ h0₁ hz₁)
    (greedyVertex_mem_basePolyhedron σ h0₂ hz₂)

/-- `ConvexBody` form of Minkowski additivity for supermodular base polyhedra. -/
theorem basePolyhedronBody_add {z₁ z₂ : Finset V → ℝ}
    (h0₁ : z₁ ∅ = 0) (hz₁ : IsSupermodular z₁) (h0₂ : z₂ ∅ = 0) (hz₂ : IsSupermodular z₂) :
    basePolyhedronBody h0₁ hz₁ + basePolyhedronBody h0₂ hz₂ =
      basePolyhedronBody (z := fun S ↦ z₁ S + z₂ S) (by simp [h0₁, h0₂]) (hz₁.add hz₂) :=
  ConvexBody.ext (by
    rw [ConvexBody.coe_add, coe_basePolyhedronBody, coe_basePolyhedronBody, coe_basePolyhedronBody,
      basePolyhedron_add h0₁ hz₁ h0₂ hz₂])

/-- Support-function additivity for Minkowski sums of supermodular base polyhedra. -/
theorem innerSupportFun_basePolyhedron_add {z₁ z₂ : Finset V → ℝ}
    (h0₁ : z₁ ∅ = 0) (hz₁ : IsSupermodular z₁) (h0₂ : z₂ ∅ = 0) (hz₂ : IsSupermodular z₂)
    (y : EuclideanSpace ℝ V) :
    (basePolyhedronBody (z := fun S ↦ z₁ S + z₂ S) (by simp [h0₁, h0₂])
        (hz₁.add hz₂)).innerSupportFun y =
      (basePolyhedronBody h0₁ hz₁).innerSupportFun y +
        (basePolyhedronBody h0₂ hz₂).innerSupportFun y := by
  rw [← basePolyhedronBody_add h0₁ hz₁ h0₂ hz₂]
  simp only [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add]

/-- **Nonnegative scaling** of supermodular base polyhedra: for normalized supermodular
`z : Finset V → ℝ` and `0 ≤ c`, `c • G_z = G_{c • z}`. -/
theorem basePolyhedron_smul {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z)
    {c : ℝ} (hc : 0 ≤ c) :
    c • basePolyhedron z = basePolyhedron (fun S ↦ c * z S) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_basePolyhedron_iff] at hv ⊢
    exact ⟨by simp [← Finset.mul_sum, hv.1], fun S ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv.2 S) hc⟩
  · have hzc : IsSupermodular (fun S ↦ c * z S) := hz.smul hc
    rw [basePolyhedron_eq_convexHull_greedyVertex (by simp [h0]) hzc]
    refine convexHull_min ?_ ((convex_basePolyhedron z).smul c)
    rintro _ ⟨σ, rfl⟩; dsimp only
    rw [show greedyVertex σ (fun S ↦ c * z S) = c • greedyVertex σ z from greedyVertex_smul σ c z]
    exact Set.smul_mem_smul_set (greedyVertex_mem_basePolyhedron σ h0 hz)

/-- **Finite weighted Minkowski sums** of supermodular base polyhedra commute with `basePolyhedron`
for nonnegative weights. -/
theorem basePolyhedron_finsetSum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {z : ι → Finset V → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (h0 : ∀ i ∈ s, z i ∅ = 0) (hz : ∀ i ∈ s, IsSupermodular (z i)) :
    ∑ i ∈ s, c i • basePolyhedron (z i) = basePolyhedron (fun S ↦ ∑ i ∈ s, c i * z i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, basePolyhedron_zero]; rfl
  | @insert j t hj ih =>
    have hcj := hc j (Finset.mem_insert_self j t)
    have h0j := h0 j (Finset.mem_insert_self j t)
    have hzj := hz j (Finset.mem_insert_self j t)
    have hct : ∀ i ∈ t, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have h0t : ∀ i ∈ t, z i ∅ = 0 := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hzt : ∀ i ∈ t, IsSupermodular (z i) := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have hzj' : IsSupermodular (fun S ↦ c j * z j S) := hzj.smul hcj
    have h0t' : (fun S ↦ ∑ i ∈ t, c i * z i S) ∅ = 0 := by
      dsimp only; exact Finset.sum_eq_zero fun i hi ↦ by rw [h0t i hi, mul_zero]
    have hzt' : IsSupermodular (fun S ↦ ∑ i ∈ t, c i * z i S) := isSupermodular_sum_smul t hct hzt
    rw [Finset.sum_insert hj, ih hct h0t hzt, basePolyhedron_smul h0j hzj hcj,
      basePolyhedron_add (by simp [h0j]) hzj' h0t' hzt']
    congr 1; funext S; rw [Finset.sum_insert hj]

/-- **Failure of Minkowski additivity without supermodularity**: on `Fin 3`, there exist normalized
set functions `z₁, z₂` with `z₂` supermodular, `z₁` non-supermodular, and both `G_{z₁}`, `G_{z₂}`
nonempty such that `G_{z₁} + G_{z₂} ⊂ G_{z₁ + z₂}` strictly. -/
theorem exists_nonSupermodular_basePolyhedron_add_ssubset :
    ∃ z₁ z₂ : Finset (Fin 3) → ℝ,
      z₁ ∅ = 0 ∧ z₂ ∅ = 0 ∧ ¬ IsSupermodular z₁ ∧ IsSupermodular z₂ ∧
        (basePolyhedron z₁).Nonempty ∧ (basePolyhedron z₂).Nonempty ∧
        basePolyhedron z₁ + basePolyhedron z₂ ⊂ basePolyhedron (fun S ↦ z₁ S + z₂ S) := by
  let f₁ : Finset (Fin 3) → ℕ := fun S ↦
    if ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆ S ∨ ({(0 : Fin 3), 2} : Finset (Fin 3)) ⊆ S then 1
    else 0
  let f₂ : Finset (Fin 3) → ℕ := fun S ↦ if ({(1 : Fin 3), 2} : Finset (Fin 3)) ⊆ S then 1 else 0
  let z₁ : Finset (Fin 3) → ℝ := fun S ↦ (f₁ S : ℝ)
  let z₂ : Finset (Fin 3) → ℝ := fun S ↦ (f₂ S : ℝ)
  have hz₁0 : z₁ ∅ = 0 := by simp [z₁, f₁]
  have hz₂0 : z₂ ∅ = 0 := by simp [z₂, f₂]
  have hnsup₁ : ¬ IsSupermodular z₁ := fun h ↦ by
    have hAB := h ({(0 : Fin 3), 1} : Finset (Fin 3)) ({(0 : Fin 3), 2} : Finset (Fin 3))
    have hnat : f₁ ({0, 1} ⊔ {0, 2}) + f₁ ({0, 1} ⊓ {0, 2}) < f₁ {0, 1} + f₁ {0, 2} := by decide
    have hcast : z₁ ({0, 1} ⊔ {0, 2}) + z₁ ({0, 1} ⊓ {0, 2}) < z₁ {0, 1} + z₁ {0, 2} := by
      dsimp only [z₁]; exact_mod_cast hnat
    linarith
  have hsup₂ : IsSupermodular z₂ :=
    (show z₂ = fun S ↦ if ({(1 : Fin 3), 2} : Finset (Fin 3)) ⊆ S then (1 : ℝ) else 0 from
      funext fun S ↦ by simp only [z₂, f₂]; split_ifs <;> simp) ▸
      isSupermodular_subsetIndicator {(1 : Fin 3), 2} zero_le_one
  have hne₁ : (basePolyhedron z₁).Nonempty := by
    let v : Fin 3 → ℕ := ![1, 0, 0]
    have htot : ∑ i : Fin 3, v i = f₁ Finset.univ := by decide
    have hsub : ∀ S : Finset (Fin 3), f₁ S ≤ ∑ i ∈ S, v i := by decide
    exact ⟨WithLp.toLp 2 (fun i ↦ (v i : ℝ)), by dsimp only [z₁]; exact_mod_cast htot,
      fun S ↦ by dsimp only [z₁]; exact_mod_cast hsub S⟩
  refine ⟨z₁, z₂, hz₁0, hz₂0, hnsup₁, hsup₂, hne₁, nonempty_basePolyhedron hz₂0 hsup₂,
    ssubset_iff_subset_ne.mpr ⟨basePolyhedron_add_subset z₁ z₂, fun heq ↦ ?_⟩⟩
  let wn : Fin 3 → ℕ := ![0, 1, 1]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ (wn i : ℝ))
  have hw_mem : w ∈ basePolyhedron (fun S ↦ z₁ S + z₂ S) := by
    have htot : ∑ i : Fin 3, wn i = f₁ Finset.univ + f₂ Finset.univ := by decide
    have hsub : ∀ S : Finset (Fin 3), f₁ S + f₂ S ≤ ∑ i ∈ S, wn i := by decide
    exact ⟨by dsimp only [w, z₁, z₂]; exact_mod_cast htot,
      fun S ↦ by dsimp only [w, z₁, z₂]; exact_mod_cast hsub S⟩
  rw [← heq] at hw_mem; rcases hw_mem with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
  rw [mem_basePolyhedron_iff] at hv₁ hv₂
  have htot : v₁ 0 + v₁ 1 + v₁ 2 = 1 := by
    have h := hv₁.1; rw [Fin.sum_univ_three] at h; simpa [z₁, f₁] using h
  have h01 : 1 ≤ v₁ 0 + v₁ 1 := by
    have h := hv₁.2 {(0 : Fin 3), 1}; rw [Finset.sum_pair (by decide)] at h; simpa [z₁, f₁] using h
  have h02 : 1 ≤ v₁ 0 + v₁ 2 := by
    have h := hv₁.2 {(0 : Fin 3), 2}; rw [Finset.sum_pair (by decide)] at h; simpa [z₁, f₁] using h
  have _h1 : 0 ≤ v₁ 1 := by simpa [z₁, show f₁ {1} = 0 by decide] using hv₁.2 {1}
  have _h2 : 0 ≤ v₁ 2 := by simpa [z₁, show f₁ {2} = 0 by decide] using hv₁.2 {2}
  have h0 : 0 ≤ v₂ 0 := by simpa [z₂, show f₂ {0} = 0 by decide] using hv₂.2 {0}
  have hw0 : v₁ 0 + v₂ 0 = 0 := by
    simpa [w, wn] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hv12
  linarith

end MinkowskiSupermodular

/-! ### 2. Edmonds–Postnikov–Aguiar–Ardila facet characterization and bijection -/

section FacetCharacterization

/-- Supporting set function `z_P(S) = inf {∑ e ∈ S, v e | v ∈ P}` of `P ⊆ EuclideanSpace ℝ V`. -/
@[expose] noncomputable def gpSetFn {V : Type*} (P : Set (EuclideanSpace ℝ V)) (S : Finset V) :
    ℝ :=
  sInf ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) '' P)

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.gpSetFn`. -/
theorem gpSetFn_def {V : Type*} (P : Set (EuclideanSpace ℝ V)) (S : Finset V) :
    gpSetFn P S = sInf ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) '' P) := rfl

/-- On any nonempty subset `P ⊆ EuclideanSpace ℝ V`, `gpSetFn P ∅ = 0`. -/
theorem gpSetFn_empty {V : Type*} {P : Set (EuclideanSpace ℝ V)} (hP : P.Nonempty) :
    gpSetFn P ∅ = 0 := by
  rw [gpSetFn_def]
  have himg : ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ (∅ : Finset V), v e) '' P) = {0} := by
    ext r; simp only [Finset.sum_empty, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hP.some, hP.some_mem, hr.symm⟩⟩
  rw [himg, csInf_singleton]

/-- On `{v}`, `gpSetFn {v}` is the modular coordinate-sum function `S ↦ ∑ e ∈ S, v e`. -/
@[simp, grind =]
theorem gpSetFn_singleton {V : Type*} (v : EuclideanSpace ℝ V) (S : Finset V) :
    gpSetFn {v} S = ∑ e ∈ S, v e := by
  rw [gpSetFn_def, Set.image_singleton, csInf_singleton]

variable {V : Type*} [Fintype V]

/-- On any generalized permutahedron `P`, `v ↦ ∑ e ∈ S, v e` attains its minimum `gpSetFn P S`. -/
theorem isLeast_sum_of_isGeneralizedPermutahedron {P : Set (EuclideanSpace ℝ V)}
    (hP : IsGeneralizedPermutahedron P) (S : Finset V) :
    IsLeast ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) '' P) (gpSetFn P S) := by
  obtain ⟨m, hm⟩ := (hP.isPolytope.isCompact.image (continuous_subsetSum S)).exists_isLeast
    (hP.nonempty.image _)
  rwa [gpSetFn_def, hm.csInf_eq]

private lemma sum_chainPrefix_eq_gpSetFn_of_weylChamber_subset {P : Set (EuclideanSpace ℝ V)}
    {n : ℕ} {σ : Fin n ≃ V} {w : EuclideanSpace ℝ V} (hwP : w ∈ P)
    (hw : weylChamber σ ⊆ Convex.normalCone P {w}) (k : Fin (n + 1)) :
    ∑ e ∈ chainPrefix σ k, w e = gpSetFn P (chainPrefix σ k) := by
  have hmem := hw (neg_indicatorVec_chainPrefix_mem_weylChamber σ k)
  have hleast : IsLeast ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ chainPrefix σ k, v e) '' P)
      (∑ e ∈ chainPrefix σ k, w e) :=
    ⟨⟨w, hwP, rfl⟩, fun _ ⟨v, hvP, hv⟩ ↦ hv ▸ by
      simpa only [inner_neg_right, inner_indicatorVec_right, neg_le_neg_iff] using
        (Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hwP)).mp
          hmem w rfl v hvP⟩
  exact hleast.csInf_eq.symm

/-- For every generalized permutahedron `P`, its supporting set function `gpSetFn P` is
supermodular. -/
theorem IsGeneralizedPermutahedron.isSupermodular_gpSetFn [DecidableEq V]
    {P : Set (EuclideanSpace ℝ V)} (hP : IsGeneralizedPermutahedron P) :
    IsSupermodular (gpSetFn P) := by
  intro S T
  obtain ⟨σ, hkI, hkU, hI, hU⟩ :=
    exists_equiv_chainPrefix_pair_eq
      (Finset.inter_subset_left.trans Finset.subset_union_left : S ∩ T ⊆ S ∪ T)
  obtain ⟨w, hwP, hw⟩ := hP.2.2 σ
  have hSU : ∑ e ∈ S ∪ T, w e = gpSetFn P (S ∪ T) :=
    hU ▸ sum_chainPrefix_eq_gpSetFn_of_weylChamber_subset hwP hw ⟨(S ∪ T).card, hkU⟩
  have hSI : ∑ e ∈ S ∩ T, w e = gpSetFn P (S ∩ T) :=
    hI ▸ sum_chainPrefix_eq_gpSetFn_of_weylChamber_subset hwP hw ⟨(S ∩ T).card, hkI⟩
  have hS := (isLeast_sum_of_isGeneralizedPermutahedron hP S).2 ⟨w, hwP, rfl⟩
  have hT := (isLeast_sum_of_isGeneralizedPermutahedron hP T).2 ⟨w, hwP, rfl⟩
  have hmod : (∑ e ∈ S, w e) + (∑ e ∈ T, w e) = (∑ e ∈ S ∪ T, w e) + (∑ e ∈ S ∩ T, w e) :=
    (Finset.sum_union_inter (f := fun e ↦ w e)).symm
  change gpSetFn P S + gpSetFn P T ≤ gpSetFn P (S ∪ T) + gpSetFn P (S ∩ T); linarith

/-- **Edmonds–Postnikov–Aguiar–Ardila facet presentation**: every generalized permutahedron `P`
coincides with `basePolyhedron (gpSetFn P)`. -/
theorem IsGeneralizedPermutahedron.eq_basePolyhedron_gpSetFn {P : Set (EuclideanSpace ℝ V)}
    (hP : IsGeneralizedPermutahedron P) :
    P = basePolyhedron (gpSetFn P) := by
  classical
  refine Subset.antisymm ?_ ?_
  · intro v hvP
    refine ⟨?_, fun S ↦ (isLeast_sum_of_isGeneralizedPermutahedron hP S).2 ⟨v, hvP, rfl⟩⟩
    obtain ⟨c, hc⟩ := hP.exists_sum_eq
    have himg :
        ((fun x : EuclideanSpace ℝ V ↦ ∑ e ∈ (Finset.univ : Finset V), x e) '' P) = {c} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hr⟩ ↦ hr.symm.trans (hc x hx),
        fun hr ↦ ⟨v, hvP, (hc v hvP).trans hr.symm⟩⟩
    rw [gpSetFn_def, himg, csInf_singleton, hc v hvP]
  · rw [basePolyhedron_eq_convexHull_greedyVertex (gpSetFn_empty hP.nonempty)
      hP.isSupermodular_gpSetFn]
    refine convexHull_min ?_ hP.isPolytope.convex
    rintro _ ⟨σ, rfl⟩
    obtain ⟨w, hwP, hw⟩ := hP.2.2 σ
    have hweq : greedyVertex σ (gpSetFn P) = w := by
      ext v; obtain ⟨k, rfl⟩ := σ.surjective v
      rw [greedyVertex_apply_sigma,
        ← sum_chainPrefix_eq_gpSetFn_of_weylChamber_subset hwP hw k.succ,
        ← sum_chainPrefix_eq_gpSetFn_of_weylChamber_subset hwP hw k.castSucc,
        chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ k)]; ring
    dsimp only; rwa [hweq]

/-- `gpSetFn` recovers the defining set function `z` of a normalized supermodular base polyhedron
`basePolyhedron z`. -/
theorem gpSetFn_basePolyhedron [DecidableEq V] {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    gpSetFn (basePolyhedron z) = z :=
  funext fun S ↦ (isLeast_sum_basePolyhedron h0 hz S).csInf_eq

/-- Uniqueness of the normalized supermodular set function representing a generalized permutahedron.
-/
theorem basePolyhedron_inj [DecidableEq V] {z₁ z₂ : Finset V → ℝ}
    (h0₁ : z₁ ∅ = 0) (hz₁ : IsSupermodular z₁) (h0₂ : z₂ ∅ = 0) (hz₂ : IsSupermodular z₂)
    (heq : basePolyhedron z₁ = basePolyhedron z₂) : z₁ = z₂ := by
  rw [← gpSetFn_basePolyhedron h0₁ hz₁, ← gpSetFn_basePolyhedron h0₂ hz₂, heq]

/-- **Edmonds–Postnikov–Aguiar–Ardila characterization**: `P ⊆ EuclideanSpace ℝ V` is a
generalized permutahedron if and only if `P = basePolyhedron z` for some normalized supermodular
set function `z : Finset V → ℝ`. -/
theorem isGeneralizedPermutahedron_iff_exists_basePolyhedron [DecidableEq V]
    {P : Set (EuclideanSpace ℝ V)} :
    IsGeneralizedPermutahedron P ↔
      ∃ z : Finset V → ℝ, IsSupermodular z ∧ z ∅ = 0 ∧ P = basePolyhedron z :=
  ⟨fun hP ↦ ⟨gpSetFn P, hP.isSupermodular_gpSetFn, gpSetFn_empty hP.nonempty,
    hP.eq_basePolyhedron_gpSetFn⟩,
   fun ⟨_, hz, h0, hP⟩ ↦ hP ▸ isGeneralizedPermutahedron_basePolyhedron h0 hz⟩

/-- The Minkowski sum of two generalized permutahedra is a generalized permutahedron. -/
theorem isGeneralizedPermutahedron_add {P₁ P₂ : Set (EuclideanSpace ℝ V)}
    (hP₁ : IsGeneralizedPermutahedron P₁) (hP₂ : IsGeneralizedPermutahedron P₂) :
    IsGeneralizedPermutahedron (P₁ + P₂) := by
  classical
  rw [hP₁.eq_basePolyhedron_gpSetFn, hP₂.eq_basePolyhedron_gpSetFn,
    basePolyhedron_add (gpSetFn_empty hP₁.nonempty) hP₁.isSupermodular_gpSetFn
      (gpSetFn_empty hP₂.nonempty) hP₂.isSupermodular_gpSetFn]
  exact isGeneralizedPermutahedron_basePolyhedron
    (by simp [gpSetFn_empty hP₁.nonempty, gpSetFn_empty hP₂.nonempty])
    (hP₁.isSupermodular_gpSetFn.add hP₂.isSupermodular_gpSetFn)

/-- Any nonnegative scalar multiple of a generalized permutahedron is a generalized permutahedron.
-/
theorem isGeneralizedPermutahedron_smul {P : Set (EuclideanSpace ℝ V)}
    (hP : IsGeneralizedPermutahedron P) {c : ℝ} (hc : 0 ≤ c) :
    IsGeneralizedPermutahedron (c • P) := by
  classical
  rw [hP.eq_basePolyhedron_gpSetFn,
    basePolyhedron_smul (gpSetFn_empty hP.nonempty) hP.isSupermodular_gpSetFn hc]
  exact isGeneralizedPermutahedron_basePolyhedron
    (by simp [gpSetFn_empty hP.nonempty]) (hP.isSupermodular_gpSetFn.smul hc)

/-- Additivity of `gpSetFn` under Minkowski sums of generalized permutahedra. -/
theorem gpSetFn_add {P₁ P₂ : Set (EuclideanSpace ℝ V)}
    (hP₁ : IsGeneralizedPermutahedron P₁) (hP₂ : IsGeneralizedPermutahedron P₂) (S : Finset V) :
    gpSetFn (P₁ + P₂) S = gpSetFn P₁ S + gpSetFn P₂ S := by
  classical
  conv_lhs =>
    rw [hP₁.eq_basePolyhedron_gpSetFn, hP₂.eq_basePolyhedron_gpSetFn,
      basePolyhedron_add (gpSetFn_empty hP₁.nonempty) hP₁.isSupermodular_gpSetFn
        (gpSetFn_empty hP₂.nonempty) hP₂.isSupermodular_gpSetFn,
      gpSetFn_basePolyhedron (by simp [gpSetFn_empty hP₁.nonempty, gpSetFn_empty hP₂.nonempty])
        (hP₁.isSupermodular_gpSetFn.add hP₂.isSupermodular_gpSetFn)]

/-- Positive homogeneity of `gpSetFn` under nonnegative scaling of generalized permutahedra. -/
theorem gpSetFn_smul {P : Set (EuclideanSpace ℝ V)}
    (hP : IsGeneralizedPermutahedron P) {c : ℝ} (hc : 0 ≤ c) (S : Finset V) :
    gpSetFn (c • P) S = c * gpSetFn P S := by
  classical
  have hsc : IsSupermodular (fun T ↦ c * gpSetFn P T) := hP.isSupermodular_gpSetFn.smul hc
  conv_lhs =>
    rw [hP.eq_basePolyhedron_gpSetFn,
      basePolyhedron_smul (gpSetFn_empty hP.nonempty) hP.isSupermodular_gpSetFn hc,
      gpSetFn_basePolyhedron (by simp [gpSetFn_empty hP.nonempty]) hsc]

end FacetCharacterization

/-! ### 3. Affine hull, full-dimensionality, and relative interior -/

section AffineHyperplane

variable {V : Type*} [Fintype V]

/-- Constant-sum hyperplane `{v ∈ EuclideanSpace ℝ V | ∑ e, v e = c}` orthogonal to `allOnes V`. -/
@[expose] def constantSumHyperplane (c : ℝ) : Set (EuclideanSpace ℝ V) :=
  {v : EuclideanSpace ℝ V | ∑ e : V, v e = c}

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.constantSumHyperplane`. -/
theorem constantSumHyperplane_def (c : ℝ) :
    constantSumHyperplane (V := V) c = {v : EuclideanSpace ℝ V | ∑ e : V, v e = c} := rfl

/-- Membership characterization for `PaperLib.GeneralizedPermutahedron.constantSumHyperplane`. -/
@[simp, grind =]
theorem mem_constantSumHyperplane_iff {c : ℝ} {v : EuclideanSpace ℝ V} :
    v ∈ constantSumHyperplane c ↔ ∑ e : V, v e = c := Iff.rfl

/-- Membership in `(linealitySpan V)ᗮ` is equivalent to having zero coordinate sum. -/
theorem mem_orthogonal_linealitySpan_iff {w : EuclideanSpace ℝ V} :
    w ∈ (linealitySpan V)ᗮ ↔ ∑ e : V, w e = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ by
      simpa [inner_allOnes_left] using h (allOnes V) (mem_linealitySpan_iff.mpr ⟨1, one_smul _ _⟩),
    fun hsum u hu ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_linealitySpan_iff.mp hu
  rw [real_inner_smul_left, inner_allOnes_left, hsum, mul_zero]

/-- The direction subspace `vectorSpan ℝ (basePolyhedron z)` is contained in `(linealitySpan V)ᗮ`.
-/
theorem vectorSpan_basePolyhedron_le_orthogonal_linealitySpan (z : Finset V → ℝ) :
    vectorSpan ℝ (basePolyhedron z) ≤ (linealitySpan V)ᗮ := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  change v₁ - v₂ ∈ (linealitySpan V)ᗮ
  rw [mem_orthogonal_linealitySpan_iff]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, (mem_basePolyhedron_iff.mp hv₁).1,
    (mem_basePolyhedron_iff.mp hv₂).1, sub_self]

/-- On a nonempty finite ground set `V`, `(linealitySpan V)ᗮ` has dimension `Fintype.card V - 1`.
-/
theorem finrank_orthogonal_linealitySpan [Nonempty V] :
    Module.finrank ℝ (linealitySpan V)ᗮ = Fintype.card V - 1 := by
  have hall_ne : allOnes V ≠ 0 := fun h ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h0 := congrArg (fun x : EuclideanSpace ℝ V ↦ x v₀) h; simp at h0
  have hlin : Module.finrank ℝ (linealitySpan V) = 1 := by
    rw [linealitySpan_def]; exact finrank_span_singleton hall_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (linealitySpan V)
  rw [hlin, finrank_euclideanSpace] at hadd; omega

private lemma finrank_vectorSpan_eq_sub_one_iff_eq_orthogonal [Nonempty V] (z : Finset V → ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (basePolyhedron z)) = Fintype.card V - 1 ↔
      vectorSpan ℝ (basePolyhedron z) = (linealitySpan V)ᗮ :=
  ⟨fun hdim ↦ Submodule.eq_of_le_of_finrank_eq
    (vectorSpan_basePolyhedron_le_orthogonal_linealitySpan z)
    (by rw [hdim, finrank_orthogonal_linealitySpan]),
   fun hvec ↦ by rw [hvec, finrank_orthogonal_linealitySpan]⟩

end AffineHyperplane

private lemma eventually_strict_subsetSum {V : Type*} [Finite V] {P : Finset V → Prop}
    {z : Finset V → ℝ} {v : EuclideanSpace ℝ V} (hv : ∀ S, P S → z S < ∑ e ∈ S, v e) :
    ∀ᶠ y in nhds v, ∀ S, P S → z S < ∑ e ∈ S, y e := by
  rw [Filter.eventually_all]; intro S
  by_cases hS : P S
  · filter_upwards [(isOpen_lt continuous_const (continuous_subsetSum S)).mem_nhds (hv S hS)]
      with y hy _; exact hy
  · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hS h)

section AffineAndRelativeInterior

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For normalized supermodular `z`, complementary subset values satisfy
`z S + z Sᶜ ≤ z Finset.univ`. -/
theorem IsSupermodular.add_compl_le_univ {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) (S : Finset V) :
    z S + z Sᶜ ≤ z Finset.univ := by
  simpa [Finset.union_compl] using hz.add_le_union_of_disjoint h0 disjoint_compl_right

/-- For normalized supermodular `z`, the maximum of `v ↦ ∑ e ∈ S, v e` over `basePolyhedron z` is
`z Finset.univ - z Sᶜ`. -/
theorem isGreatest_sum_basePolyhedron {z : Finset V → ℝ} (h0 : z ∅ = 0) (hz : IsSupermodular z)
    (S : Finset V) :
    IsGreatest ((fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) '' basePolyhedron z)
      (z Finset.univ - z Sᶜ) := by
  obtain ⟨v, hvG, hv⟩ := (isLeast_sum_basePolyhedron h0 hz Sᶜ).1
  refine ⟨⟨v, hvG, ?_⟩, fun _ ⟨u, huG, hu⟩ ↦ hu ▸ ?_⟩
  · have := Finset.sum_add_sum_compl S (fun e ↦ v e); dsimp only at hv ⊢; linarith [hvG.1]
  · have := Finset.sum_add_sum_compl S (fun e ↦ u e); linarith [huG.1, huG.2 Sᶜ]

/-- For normalized supermodular `z`, `∑ e ∈ S, v e = z S` for all `v ∈ basePolyhedron z` if and
only if `z S + z Sᶜ = z Finset.univ`. -/
theorem forall_sum_eq_on_basePolyhedron_iff {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) (S : Finset V) :
    (∀ v ∈ basePolyhedron z, ∑ e ∈ S, v e = z S) ↔ z S + z Sᶜ = z Finset.univ := by
  refine ⟨fun hall ↦ ?_, fun heq v hvG ↦
    by linarith [hvG.2 S, (isGreatest_sum_basePolyhedron h0 hz S).2 ⟨v, hvG, rfl⟩]⟩
  obtain ⟨v, hvG, hv⟩ := (isGreatest_sum_basePolyhedron h0 hz S).1
  dsimp only at hv; linarith [hall v hvG]

/-- For normalized supermodular `z`, `v ↦ ∑ e ∈ S, v e` is constant on `basePolyhedron z` if and
only if `z S + z Sᶜ = z Finset.univ`. -/
theorem sum_eq_const_on_basePolyhedron_iff {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) (S : Finset V) :
    (∃ c : ℝ, ∀ v ∈ basePolyhedron z, ∑ e ∈ S, v e = c) ↔ z S + z Sᶜ = z Finset.univ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun heq ↦ ⟨z S, (forall_sum_eq_on_basePolyhedron_iff h0 hz S).mpr heq⟩⟩
  obtain ⟨v₁, hv₁G, hv₁⟩ := (isLeast_sum_basePolyhedron h0 hz S).1
  obtain ⟨v₂, hv₂G, hv₂⟩ := (isGreatest_sum_basePolyhedron h0 hz S).1
  dsimp only at hv₁ hv₂; linarith [hc v₁ hv₁G, hc v₂ hv₂G]

private lemma linearMap_const_on_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {L : E →ₗ[ℝ] ℝ} {c : ℝ} (hs : s.Nonempty) (hL : ∀ x ∈ s, L x = c)
    {y : E} (hy : y ∈ affineSpan ℝ s) : L y = c := by
  obtain ⟨x₀, hx₀⟩ := hs
  have hker : vectorSpan ℝ s ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩; change L (a - b) = 0; rw [map_sub, hL a ha, hL b hb, sub_self]
  have hzero : L (y - x₀) = 0 := hker (by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ s hx₀))
  rwa [map_sub, hL x₀ hx₀, sub_eq_zero] at hzero

private lemma affineSpan_basePolyhedron_eq_iff_vectorSpan {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    (affineSpan ℝ (basePolyhedron z) : Set (EuclideanSpace ℝ V)) =
        constantSumHyperplane (z Finset.univ) ↔
      vectorSpan ℝ (basePolyhedron z) = (linealitySpan V)ᗮ := by
  obtain ⟨v₀, hv₀⟩ := nonempty_basePolyhedron h0 hz
  have hv₀_aff : v₀ ∈ affineSpan ℝ (basePolyhedron z) := subset_affineSpan ℝ _ hv₀
  refine ⟨fun haff ↦ le_antisymm (vectorSpan_basePolyhedron_le_orthogonal_linealitySpan z)
      fun w hw ↦ ?_, fun hvec ↦ ?_⟩
  · have hv₀w : v₀ + w ∈ constantSumHyperplane (z Finset.univ) := by
      rw [mem_constantSumHyperplane_iff]
      simp [Finset.sum_add_distrib, hv₀.1, mem_orthogonal_linealitySpan_iff.mp hw]
    rw [← haff] at hv₀w
    simpa [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hv₀w hv₀_aff
  · ext x
    rw [SetLike.mem_coe, mem_constantSumHyperplane_iff,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hv₀_aff, direction_affineSpan, hvec,
      vsub_eq_sub, mem_orthogonal_linealitySpan_iff]
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hv₀.1, sub_eq_zero]

/-- **Relative-interior characterization**: for normalized supermodular `z : Finset V → ℝ` on any
finite ground set `V`, `v ∈ intrinsicInterior ℝ (basePolyhedron z)` iff `v ∈ basePolyhedron z` and
`z S < ∑ e ∈ S, v e` for every nonempty proper subset `S` with `z S + z Sᶜ < z Finset.univ`. -/
theorem mem_intrinsicInterior_basePolyhedron_iff {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) {v : EuclideanSpace ℝ V} :
    v ∈ intrinsicInterior ℝ (basePolyhedron z) ↔
      v ∈ basePolyhedron z ∧
        ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → z S + z Sᶜ < z Finset.univ →
          z S < ∑ e ∈ S, v e := by
  constructor
  · intro hv
    have hvG : v ∈ basePolyhedron z := intrinsicInterior_subset hv
    refine ⟨hvG, fun S _ _ hSlt ↦ lt_of_le_of_ne (hvG.2 S) fun heq ↦ ?_⟩
    let g : EuclideanSpace ℝ V →ᵃ[ℝ] ℝ :=
      (innerSL ℝ (indicatorVec S)).toLinearMap.toAffineMap - AffineMap.const ℝ _ (z S)
    have hg (y : EuclideanSpace ℝ V) : g y = (∑ e ∈ S, y e) - z S := by simp [g]
    have hall : ∀ y ∈ basePolyhedron z, ∑ e ∈ S, y e = z S := fun y hy ↦ by
      have hgy := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (fun u hu ↦ by rw [hg]; exact sub_nonneg.mpr (hu.2 S)) hv (by rw [hg]; linarith) hy
      rwa [hg, sub_eq_zero] at hgy
    linarith [(forall_sum_eq_on_basePolyhedron_iff h0 hz S).mp hall]
  · rintro ⟨hvG, hstrict⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hvG, ?_⟩
    have hev := eventually_strict_subsetSum
      (P := fun S ↦ S.Nonempty ∧ S ≠ Finset.univ ∧ z S + z Sᶜ < z Finset.univ)
      (fun S hS ↦ hstrict S hS.1 hS.2.1 hS.2.2)
    filter_upwards [hev] with y hy hy_aff
    have htot : ∑ e : V, y e = z Finset.univ := by
      let L : EuclideanSpace ℝ V →ₗ[ℝ] ℝ := (innerSL ℝ (allOnes V)).toLinearMap
      simpa [L] using linearMap_const_on_affineSpan (L := L) (c := z Finset.univ)
        (nonempty_basePolyhedron h0 hz) (fun x hx ↦ by simp [L, hx.1]) hy_aff
    refine ⟨htot, fun S ↦ ?_⟩
    by_cases hSe : S = ∅
    · subst hSe; simp [h0]
    · by_cases hSu : S = Finset.univ
      · subst hSu; exact htot.ge
      · rcases eq_or_lt_of_le (hz.add_compl_le_univ h0 S) with heq | hlt
        · let L : EuclideanSpace ℝ V →ₗ[ℝ] ℝ := (innerSL ℝ (indicatorVec S)).toLinearMap
          exact (show ∑ e ∈ S, y e = z S by
            simpa [L] using linearMap_const_on_affineSpan (L := L) (c := z S)
              (nonempty_basePolyhedron h0 hz) (fun x hx ↦ by
                simpa [L] using (forall_sum_eq_on_basePolyhedron_iff h0 hz S).mpr heq x hx)
              hy_aff).ge
        · exact (hy S ⟨Finset.nonempty_iff_ne_empty.mpr hSe, hSu, hlt⟩).le

/-- Existence of a point in `basePolyhedron z` satisfying all nonempty proper subset inequalities
strictly is equivalent to `z S + z Sᶜ < z Finset.univ` for all nonempty proper `S`. -/
theorem exists_strict_mem_basePolyhedron_iff {z : Finset V → ℝ} (h0 : z ∅ = 0)
    (hz : IsSupermodular z) :
    (∃ v ∈ basePolyhedron z,
        ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → z S < ∑ e ∈ S, v e) ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → z S + z Sᶜ < z Finset.univ := by
  refine ⟨fun ⟨v, hvG, hv⟩ S hSne hSnu ↦ ?_, fun hsplit ↦ ?_⟩
  · have := Finset.sum_add_sum_compl S (fun e ↦ v e); linarith [hv S hSne hSnu, hvG.2 Sᶜ, hvG.1]
  · obtain ⟨v, hvri⟩ := (nonempty_basePolyhedron h0 hz).intrinsicInterior (convex_basePolyhedron z)
    obtain ⟨hvG, hstrict⟩ := (mem_intrinsicInterior_basePolyhedron_iff h0 hz).mp hvri
    exact ⟨v, hvG, fun S hSne hSnu ↦ hstrict S hSne hSnu (hsplit S hSne hSnu)⟩

/-- **Full-dimensionality criterion**: on a nonempty finite ground set `V`,
`Module.finrank ℝ (vectorSpan ℝ (basePolyhedron z)) = Fintype.card V - 1` if and only if
`z S + z Sᶜ < z Finset.univ` for every nonempty proper subset `S`. -/
theorem finrank_vectorSpan_basePolyhedron_eq_sub_one_iff [Nonempty V] {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    Module.finrank ℝ (vectorSpan ℝ (basePolyhedron z)) = Fintype.card V - 1 ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → z S + z Sᶜ < z Finset.univ := by
  rw [finrank_vectorSpan_eq_sub_one_iff_eq_orthogonal z]
  constructor
  · intro hvec S hSne hSnu
    refine lt_of_le_of_ne (hz.add_compl_le_univ h0 S) fun heq ↦ ?_
    obtain ⟨a, ha⟩ := hSne; obtain ⟨b, hb⟩ := compl_nonempty_of_ne_univ hSnu
    let w : EuclideanSpace ℝ V := indicatorVec ({a} : Finset V) - indicatorVec ({b} : Finset V)
    have hw_vec : w ∈ vectorSpan ℝ (basePolyhedron z) := by
      rw [hvec, mem_orthogonal_linealitySpan_iff]
      simp [w, Finset.sum_sub_distrib, ← inner_indicatorVec_left]
    let L : EuclideanSpace ℝ V →ₗ[ℝ] ℝ := (innerSL ℝ (indicatorVec S)).toLinearMap
    have hker : vectorSpan ℝ (basePolyhedron z) ≤ LinearMap.ker L := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      have hall := (forall_sum_eq_on_basePolyhedron_iff h0 hz S).mpr heq
      change L (v₁ - v₂) = 0; simp [L, Finset.sum_sub_distrib, hall v₁ hv₁, hall v₂ hv₂]
    have hLw : L w = 0 := hker hw_vec
    have hLw1 : L w = 1 := by
      simp only [L, w, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right,
        inner_indicatorVec_right, Finset.sum_singleton, indicatorVec_apply_of_mem ha,
        indicatorVec_apply_of_notMem (Finset.mem_compl.mp hb), sub_zero]
    linarith
  · intro hsplit
    obtain ⟨vstar, hvstarG, hvstar⟩ := (exists_strict_mem_basePolyhedron_iff h0 hz).mpr hsplit
    refine le_antisymm (vectorSpan_basePolyhedron_le_orthogonal_linealitySpan z) fun w hw ↦ ?_
    have hwsum : ∑ e : V, w e = 0 := mem_orthogonal_linealitySpan_iff.mp hw
    have hcont : Continuous (fun t : ℝ ↦ vstar + t • w) := by fun_prop
    have htend : Filter.Tendsto (fun t : ℝ ↦ vstar + t • w) (nhds (0 : ℝ)) (nhds vstar) :=
      hcont.tendsto' 0 vstar (by simp)
    have hev := htend.eventually (eventually_strict_subsetSum
      (P := fun S ↦ S.Nonempty ∧ S ≠ Finset.univ) (fun S hS ↦ hvstar S hS.1 hS.2))
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := ε / 2
    have ht_pos : 0 < t := half_pos hεpos
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith
    have hmem : vstar + t • w ∈ basePolyhedron z := by
      refine ⟨by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hvstarG.1, hwsum], fun S ↦ ?_⟩
      by_cases hSe : S = ∅
      · subst hSe; simp [h0]
      · by_cases hSu : S = Finset.univ
        · subst hSu; simp [Finset.sum_add_distrib, ← Finset.mul_sum, hvstarG.1, hwsum]
        · exact (hε ht_dist S ⟨Finset.nonempty_iff_ne_empty.mpr hSe, hSu⟩).le
    have hw' := (vectorSpan ℝ (basePolyhedron z)).smul_mem t⁻¹
      (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem hvstarG)
    rwa [inv_smul_smul₀ ht_pos.ne'] at hw'

/-- On a nonempty finite ground set `V`, `affineSpan ℝ (basePolyhedron z)` equals
`constantSumHyperplane (z Finset.univ)` if and only if `z S + z Sᶜ < z Finset.univ` for every
nonempty proper subset `S`. -/
theorem affineSpan_basePolyhedron_eq_constantSumHyperplane_iff [Nonempty V] {z : Finset V → ℝ}
    (h0 : z ∅ = 0) (hz : IsSupermodular z) :
    (affineSpan ℝ (basePolyhedron z) : Set (EuclideanSpace ℝ V)) =
        constantSumHyperplane (z Finset.univ) ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → z S + z Sᶜ < z Finset.univ := by
  rw [affineSpan_basePolyhedron_eq_iff_vectorSpan h0 hz,
    ← finrank_vectorSpan_eq_sub_one_iff_eq_orthogonal z,
    finrank_vectorSpan_basePolyhedron_eq_sub_one_iff h0 hz]

end AffineAndRelativeInterior

/-! ### 4. Relative-interior inclusion criterion -/

section RelativeInteriorInclusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General relative-interior inclusion equivalence**: without assuming full-dimensionality of
`basePolyhedron zB`, `basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB)` holds iff
`zB S ≤ zA S` for all `S` and `zB S < zA S` on every nonempty proper split with
`zB S + zB Sᶜ < zB Finset.univ`. -/
theorem basePolyhedron_subset_intrinsicInterior_iff {zA zB : Finset V → ℝ}
    (h0A : zA ∅ = 0) (hzA : IsSupermodular zA) (h0B : zB ∅ = 0) (hzB : IsSupermodular zB)
    (huniv : zA Finset.univ = zB Finset.univ) :
    basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB) ↔
      (∀ S : Finset V, zB S ≤ zA S) ∧
        ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → zB S + zB Sᶜ < zB Finset.univ →
          zB S < zA S := by
  refine ⟨fun hsub ↦ ⟨fun S ↦ ?_, fun S hSne hSnu hsplit ↦ ?_⟩, fun ⟨hle, hlt⟩ v hvA ↦ ?_⟩
  · obtain ⟨v, hvA, hv⟩ := (isLeast_sum_basePolyhedron h0A hzA S).1
    dsimp only at hv; linarith [(intrinsicInterior_subset (hsub hvA)).2 S]
  · obtain ⟨v, hvA, hv⟩ := (isLeast_sum_basePolyhedron h0A hzA S).1
    dsimp only at hv
    linarith [((mem_intrinsicInterior_basePolyhedron_iff h0B hzB).mp (hsub hvA)).2
      S hSne hSnu hsplit]
  · rw [mem_intrinsicInterior_basePolyhedron_iff h0B hzB]
    exact ⟨⟨hvA.1.trans huniv, fun S ↦ (hle S).trans (hvA.2 S)⟩,
      fun S hSne hSnu hsplit ↦ lt_of_lt_of_le (hlt S hSne hSnu hsplit) (hvA.2 S)⟩

/-- Strict domination `zB S < zA S` on all nonempty proper subsets together with supermodularity of
`zA` forces `zB S + zB Sᶜ < zB Finset.univ` on all nonempty proper subsets. -/
theorem add_compl_lt_univ_of_lt {zA zB : Finset V → ℝ} (h0A : zA ∅ = 0)
    (hzA : IsSupermodular zA) (huniv : zA Finset.univ = zB Finset.univ)
    (hlt : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → zB S < zA S) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → zB S + zB Sᶜ < zB Finset.univ :=
  fun S hSne hSnu ↦ by
    linarith [hlt S hSne hSnu,
      hlt Sᶜ (compl_nonempty_of_ne_univ hSnu) (compl_ne_univ_of_nonempty hSne),
      hzA.add_compl_le_univ h0A S]

/-- **Relative-interior inclusion (sufficiency)**: if `zA, zB` are normalized supermodular with
`zA Finset.univ = zB Finset.univ` and `zB S < zA S` for every nonempty proper subset `S`, then
`basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB)`. -/
theorem basePolyhedron_subset_intrinsicInterior_of_lt {zA zB : Finset V → ℝ}
    (h0A : zA ∅ = 0) (hzA : IsSupermodular zA) (h0B : zB ∅ = 0) (hzB : IsSupermodular zB)
    (huniv : zA Finset.univ = zB Finset.univ)
    (hlt : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → zB S < zA S) :
    basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB) := by
  rw [basePolyhedron_subset_intrinsicInterior_iff h0A hzA h0B hzB huniv]
  refine ⟨fun S ↦ ?_, fun S hSne hSnu _ ↦ hlt S hSne hSnu⟩
  by_cases hSe : S = ∅
  · subst hSe; simp [h0A, h0B]
  · by_cases hSu : S = Finset.univ
    · subst hSu; exact huniv.ge
    · exact (hlt S (Finset.nonempty_iff_ne_empty.mpr hSe) hSu).le

/-- **Automatic full-dimensionality**: on a nonempty finite ground set `V`, strict domination
`zB S < zA S` on all nonempty proper subsets forces `basePolyhedron zB` to have maximal dimension
`Fintype.card V - 1`. -/
theorem finrank_vectorSpan_basePolyhedron_eq_sub_one_of_lt [Nonempty V] {zA zB : Finset V → ℝ}
    (h0A : zA ∅ = 0) (hzA : IsSupermodular zA) (h0B : zB ∅ = 0) (hzB : IsSupermodular zB)
    (huniv : zA Finset.univ = zB Finset.univ)
    (hlt : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → zB S < zA S) :
    Module.finrank ℝ (vectorSpan ℝ (basePolyhedron zB)) = Fintype.card V - 1 :=
  (finrank_vectorSpan_basePolyhedron_eq_sub_one_iff h0B hzB).mpr
    (add_compl_lt_univ_of_lt h0A hzA huniv hlt)

/-- **Full-dimensional relative-interior inclusion equivalence**: when `Nonempty V` and
`Module.finrank ℝ (vectorSpan ℝ (basePolyhedron zB)) = Fintype.card V - 1`,
`basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB)` holds iff `zB S < zA S` for every
nonempty proper subset `S`. -/
theorem basePolyhedron_subset_intrinsicInterior_iff_of_fullDim [Nonempty V] {zA zB : Finset V → ℝ}
    (h0A : zA ∅ = 0) (hzA : IsSupermodular zA) (h0B : zB ∅ = 0) (hzB : IsSupermodular zB)
    (huniv : zA Finset.univ = zB Finset.univ)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (basePolyhedron zB)) = Fintype.card V - 1) :
    basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB) ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → zB S < zA S :=
  ⟨fun hsub S hSne hSnu ↦ ((basePolyhedron_subset_intrinsicInterior_iff h0A hzA h0B hzB huniv).mp
      hsub).2 S hSne hSnu
      ((finrank_vectorSpan_basePolyhedron_eq_sub_one_iff h0B hzB).mp hdim S hSne hSnu),
    basePolyhedron_subset_intrinsicInterior_of_lt h0A hzA h0B hzB huniv⟩

end RelativeInteriorInclusion

/-! ### 5. Canonical models and sharpness witnesses -/

section CanonicalModelsAndSharpness

/-- The cardinality set function `S ↦ |S|(|S| + 1) / 2` is supermodular on `Finset V`. -/
theorem isSupermodular_card_mul_succ_div_two {V : Type*} [DecidableEq V] :
    IsSupermodular (fun S : Finset V ↦ (S.card * (S.card + 1) : ℝ) / 2) := by
  intro A B
  change ((A.card : ℝ) * ((A.card : ℝ) + 1)) / 2 + ((B.card : ℝ) * ((B.card : ℝ) + 1)) / 2 ≤
    (((A ∪ B).card : ℝ) * (((A ∪ B).card : ℝ) + 1)) / 2 +
      (((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) + 1)) / 2
  have hA : ((A \ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter A B
  have hB : ((B \ A).card : ℝ) + ((A ∩ B).card : ℝ) = (B.card : ℝ) := by
    rw [Finset.inter_comm]; exact_mod_cast Finset.card_sdiff_add_card_inter B A
  have hU : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have _ha : (0 : ℝ) ≤ ((A \ B).card : ℝ) := Nat.cast_nonneg _
  have _hb : (0 : ℝ) ≤ ((B \ A).card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Standard permutohedron presentation**: `permutohedron n` coincides with the supermodular base
polyhedron of `S ↦ (S.card * (S.card + 1) : ℝ) / 2`. -/
theorem permutohedron_eq_basePolyhedron (n : ℕ) :
    permutohedron n =
      basePolyhedron (fun S : Finset (Fin n) ↦ (S.card * (S.card + 1) : ℝ) / 2) := by
  let z : Finset (Fin n) → ℝ := fun S ↦ (S.card * (S.card + 1) : ℝ) / 2
  rw [permutohedron_def, basePolyhedron_eq_convexHull_greedyVertex (z := z) (by simp [z])
    isSupermodular_card_mul_succ_div_two]
  congr 1
  have hgv (σ : Fin (Fintype.card (Fin n)) ≃ Fin n) :
      greedyVertex σ z = permVertex (σ.symm.trans (finCongr (Fintype.card_fin n))) := by
    ext i; obtain ⟨k, rfl⟩ := σ.surjective i
    rw [greedyVertex_apply_sigma, permVertex_apply]
    simp only [z, card_chainPrefix, Fin.val_succ, Fin.val_castSucc, Equiv.trans_apply,
      Equiv.symm_apply_apply, finCongr_apply, Fin.val_cast]
    push_cast; ring
  ext v; simp only [Set.mem_range]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨(finCongr (Fintype.card_fin n)).trans τ.symm, ?_⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨_, hσ ▸ (hgv σ).symm⟩⟩
  rw [hgv, ← hτ]; congr 1

/-- The standard permutohedron `permutohedron n` is a generalized permutahedron. -/
theorem isGeneralizedPermutahedron_permutohedron (n : ℕ) :
    IsGeneralizedPermutahedron (permutohedron n) :=
  permutohedron_eq_basePolyhedron n ▸
    isGeneralizedPermutahedron_basePolyhedron (by simp) isSupermodular_card_mul_succ_div_two

/-- For `0 < n`, the standard permutohedron `permutohedron n` has affine dimension `n - 1`. -/
theorem finrank_vectorSpan_permutohedron {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (vectorSpan ℝ (permutohedron n)) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [permutohedron_eq_basePolyhedron n]
  simpa only [Fintype.card_fin] using (finrank_vectorSpan_basePolyhedron_eq_sub_one_iff (V := Fin n)
    (by simp) isSupermodular_card_mul_succ_div_two).mpr fun S hSne hSnu ↦ by
      have hSc : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
        have h := Finset.card_add_card_compl S; rw [Fintype.card_fin] at h; exact_mod_cast h
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have hScpos : (0 : ℝ) < (Sᶜ.card : ℝ) :=
        Nat.cast_pos.mpr (compl_nonempty_of_ne_univ hSnu).card_pos
      have huniv : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
      rw [huniv]; nlinarith

/-- The standard face simplex `Δ_T = conv {indicatorVec {e} | e ∈ T}` in `EuclideanSpace ℝ V`. -/
@[expose] noncomputable def simplex {V : Type*} (T : Finset V) : Set (EuclideanSpace ℝ V) :=
  convexHull ℝ ((fun e : V ↦ indicatorVec ({e} : Finset V)) '' (T : Set V))

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.simplex`. -/
theorem simplex_def {V : Type*} (T : Finset V) :
    simplex T = convexHull ℝ ((fun e : V ↦ indicatorVec ({e} : Finset V)) '' (T : Set V)) := rfl

/-- The face simplex of the empty set is empty. -/
@[simp]
theorem simplex_empty {V : Type*} : simplex (∅ : Finset V) = ∅ := by simp [simplex_def]

/-- Each unit basis vector `indicatorVec {e}` with `e ∈ T` belongs to `simplex T`. -/
theorem indicatorVec_singleton_mem_simplex {V : Type*} {T : Finset V} {e : V} (he : e ∈ T) :
    indicatorVec ({e} : Finset V) ∈ simplex T :=
  subset_convexHull ℝ _ ⟨e, he, rfl⟩

/-- **Scaled face simplex presentation**: for nonempty `T : Finset V` and `0 ≤ c`,
`c • simplex T = basePolyhedron (fun S ↦ if T ⊆ S then c else 0)`. -/
theorem smul_simplex_eq_basePolyhedron {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset V} (hT : T.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    c • simplex T = basePolyhedron (fun S : Finset V ↦ if T ⊆ S then c else 0) := by
  let z : Finset V → ℝ := fun S ↦ if T ⊆ S then c else 0
  have h0 : z ∅ = 0 := by simp [z, hT.ne_empty]
  rw [simplex_def, ← convexHull_smul,
    basePolyhedron_eq_convexHull_greedyVertex h0 (isSupermodular_subsetIndicator T hc)]
  congr 1
  have hgv_max (σ : Fin (Fintype.card V) ≃ V) (k₀ : Fin (Fintype.card V)) (hk₀T : σ k₀ ∈ T)
      (hk₀max : ∀ e ∈ T, (σ.symm e).val ≤ k₀.val) :
      greedyVertex σ z = c • indicatorVec ({σ k₀} : Finset V) := by
    have hsub_iff (j : Fin (Fintype.card V + 1)) : T ⊆ chainPrefix σ j ↔ k₀.val < j.val :=
      ⟨fun hsub ↦ by simpa using mem_chainPrefix_iff.mp (hsub hk₀T),
       fun hlt e he ↦ mem_chainPrefix_iff.mpr (lt_of_le_of_lt (hk₀max e he) hlt)⟩
    ext v; obtain ⟨i, rfl⟩ := σ.surjective v
    rw [greedyVertex_apply_sigma, PiLp.smul_apply, smul_eq_mul, indicatorVec_apply]
    simp only [z, hsub_iff, Fin.val_succ, Fin.val_castSucc, Finset.mem_singleton,
      σ.injective.eq_iff]
    by_cases hik : i = k₀
    · subst hik; simp
    · rcases lt_or_gt_of_ne hik with hlt | hgt
      · have h1 : ¬ k₀.val < i.val + 1 := by omega
        have h2 : ¬ k₀.val < i.val := by omega
        simp [hik, h1, h2]
      · have h1 : k₀.val < i.val + 1 := by omega
        simp [hik, h1, hgt]
  ext v; simp only [Set.mem_smul_set, Set.mem_image, Finset.mem_coe, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨e, heT, rfl⟩, rfl⟩
    obtain ⟨σ, hk, hpref⟩ := exists_equiv_chainPrefix_eq (Finset.univ.erase e)
    have hcard : (Finset.univ.erase e).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
    have hnot : e ∉ chainPrefix σ ⟨(Finset.univ.erase e).card, hk⟩ := by
      rw [hpref]; exact Finset.notMem_erase e Finset.univ
    rw [mem_chainPrefix_iff, not_lt] at hnot
    have hlast : (σ.symm e).val = Fintype.card V - 1 := by
      have := (σ.symm e).isLt; dsimp only at hnot; omega
    refine ⟨σ, ?_⟩
    simpa using hgv_max σ (σ.symm e) (by simpa using heT) fun x _ ↦ by
      have := (σ.symm x).isLt; omega
  · rintro ⟨σ, rfl⟩
    let idx : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ σ i ∈ T
    have hidx_ne : idx.Nonempty := by
      obtain ⟨e, he⟩ := hT
      exact ⟨σ.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩⟩
    let k₀ := idx.max' hidx_ne
    have hk₀T : σ k₀ ∈ T := (Finset.mem_filter.mp (Finset.max'_mem idx hidx_ne)).2
    have hk₀max : ∀ e ∈ T, (σ.symm e).val ≤ k₀.val := fun e he ↦
      Fin.le_iff_val_le_val.mp (Finset.le_max' idx (σ.symm e)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩))
    exact ⟨indicatorVec ({σ k₀} : Finset V), ⟨σ k₀, hk₀T, rfl⟩, (hgv_max σ k₀ hk₀T hk₀max).symm⟩

/-- Unscaled face simplex presentation: for nonempty `T : Finset V`,
`simplex T = basePolyhedron (fun S ↦ if T ⊆ S then 1 else 0)`. -/
theorem simplex_eq_basePolyhedron {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset V} (hT : T.Nonempty) :
    simplex T = basePolyhedron (fun S : Finset V ↦ if T ⊆ S then (1 : ℝ) else 0) := by
  simpa only [one_smul] using smul_simplex_eq_basePolyhedron hT zero_le_one

/-- Every nonempty face simplex `simplex T` is a generalized permutahedron. -/
theorem isGeneralizedPermutahedron_simplex {V : Type*} [Fintype V] {T : Finset V}
    (hT : T.Nonempty) :
    IsGeneralizedPermutahedron (simplex T) := by
  classical
  rw [simplex_eq_basePolyhedron hT]
  exact isGeneralizedPermutahedron_basePolyhedron (by simp [hT.ne_empty])
    (isSupermodular_subsetIndicator T zero_le_one)

/-- **Y-generalized permutahedra**: any nonnegative Minkowski combination of nonempty face
simplices `∑ T, c T • simplex T` equals `basePolyhedron (fun S ↦ ∑ T ⊆ S, c T)`. -/
theorem finsetSum_smul_simplex_eq_basePolyhedron {V : Type*} [Fintype V]
    {c : Finset V → ℝ} (hc : ∀ T : Finset V, T.Nonempty → 0 ≤ c T) :
    ∑ T ∈ Finset.univ.filter Finset.Nonempty, c T • simplex T =
      basePolyhedron (fun S : Finset V ↦ ∑ T ∈ S.powerset.filter Finset.Nonempty, c T) := by
  classical
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [simplex_eq_basePolyhedron (Finset.mem_filter.mp hT).2],
    basePolyhedron_finsetSum (Finset.univ.filter Finset.Nonempty)
      (fun T hT ↦ hc T (Finset.mem_filter.mp hT).2)
      (fun T hT ↦ by simp [(Finset.mem_filter.mp hT).2.ne_empty])
      (fun T _ ↦ isSupermodular_subsetIndicator T zero_le_one)]
  congr 1; funext S
  have hfilter : (Finset.univ.filter Finset.Nonempty).filter (fun T : Finset V ↦ T ⊆ S) =
      S.powerset.filter Finset.Nonempty := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact and_comm
  calc
    ∑ T ∈ Finset.univ.filter Finset.Nonempty, c T * (if T ⊆ S then (1 : ℝ) else 0)
      = ∑ T ∈ Finset.univ.filter Finset.Nonempty, if T ⊆ S then c T else 0 :=
          Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> ring
    _ = ∑ T ∈ (Finset.univ.filter Finset.Nonempty).filter (fun T : Finset V ↦ T ⊆ S), c T :=
          (Finset.sum_filter _ _).symm
    _ = ∑ T ∈ S.powerset.filter Finset.Nonempty, c T := by rw [hfilter]

/-- For `0 < n`, the full simplex `simplex (Finset.univ : Finset (Fin n))` has affine dimension
`n - 1`. -/
theorem finrank_vectorSpan_simplex_univ {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (vectorSpan ℝ (simplex (Finset.univ : Finset (Fin n)))) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hTne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rw [simplex_eq_basePolyhedron hTne]
  simpa only [Fintype.card_fin] using (finrank_vectorSpan_basePolyhedron_eq_sub_one_iff (V := Fin n)
    (by simp [hTne.ne_empty]) (isSupermodular_subsetIndicator Finset.univ zero_le_one)).mpr
    fun S hSne hSnu ↦ by
      simp [Finset.univ_subset_iff, hSnu, compl_ne_univ_of_nonempty hSne]

/-- **Strict relative-interior witness**: for `2 ≤ n`, the scaled permutohedron
`2 / (n * (n + 1)) • permutohedron n` lies strictly inside the relative interior of the standard
simplex `simplex (Finset.univ : Finset (Fin n))`. -/
theorem scaled_permutohedron_ssubset_intrinsicInterior_simplex {n : ℕ} (hn : 2 ≤ n) :
    ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) • permutohedron n ⊂
      intrinsicInterior ℝ (simplex (Finset.univ : Finset (Fin n))) := by
  have hn_pos : 0 < n := by omega
  have _hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let α : ℝ := (2 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  let zA : Finset (Fin n) → ℝ := fun S ↦ α * ((S.card * (S.card + 1) : ℝ) / 2)
  let zB : Finset (Fin n) → ℝ := fun S ↦ if (Finset.univ : Finset (Fin n)) ⊆ S then 1 else 0
  have h0A : zA ∅ = 0 := by simp [zA]
  have hzA : IsSupermodular zA := isSupermodular_card_mul_succ_div_two.smul hα_pos.le
  have hTne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  have h0B : zB ∅ = 0 := by simp [zB, Finset.univ_subset_iff, hTne.ne_empty.symm]
  have hzB : IsSupermodular zB := isSupermodular_subsetIndicator Finset.univ zero_le_one
  have hPA : α • permutohedron n = basePolyhedron zA := by
    rw [permutohedron_eq_basePolyhedron n,
      basePolyhedron_smul (by simp) isSupermodular_card_mul_succ_div_two hα_pos.le]
  have hPB : simplex (Finset.univ : Finset (Fin n)) = basePolyhedron zB :=
    simplex_eq_basePolyhedron hTne
  have huniv : zA Finset.univ = zB Finset.univ := by
    simp only [zA, zB, Finset.card_univ, Fintype.card_fin, Finset.Subset.rfl, ↓reduceIte, α]
    field_simp
  have hsub : α • permutohedron n ⊆
      intrinsicInterior ℝ (simplex (Finset.univ : Finset (Fin n))) := by
    rw [hPA, hPB]
    refine basePolyhedron_subset_intrinsicInterior_of_lt h0A hzA h0B hzB huniv fun S hSne hSnu ↦ ?_
    have _hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    simp only [zB, Finset.univ_subset_iff, hSnu, ↓reduceIte, zA]; positivity
  refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h0_mem : indicatorVec {i₀} ∈ basePolyhedron zB :=
    hPB ▸ indicatorVec_singleton_mem_simplex (Finset.mem_univ i₀)
  obtain ⟨u, hu⟩ := (nonempty_basePolyhedron h0B hzB).intrinsicInterior (convex_basePolyhedron zB)
  have hu_pos : 0 ≤ u i₁ := by
    have := (intrinsicInterior_subset hu).2 {i₁}
    have hnot : ({i₁} : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h; simp at hc; omega
    simpa [zB, Finset.univ_subset_iff, hnot] using this
  have hzA_pos : 0 < zA {i₁} := by simp only [zA, Finset.card_singleton]; positivity
  let t : ℝ := min (1 / 2) (zA {i₁} / (2 * (u i₁ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hri : t • u + (1 - t) • indicatorVec {i₀} ∈ basePolyhedron zA := by
    have h := Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_basePolyhedron zB) hu (subset_intrinsicClosure h0_mem)
      ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, rfl⟩
    rwa [← hPB, ← heq, hPA] at h
  have hge : zA {i₁} ≤ t * u i₁ := by
    have h := (mem_basePolyhedron_iff.mp hri).2 {i₁}
    have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
    simpa [hne] using h
  have htle : t ≤ zA {i₁} / (2 * (u i₁ + 1)) := min_le_right _ _
  have hmul : t * (2 * (u i₁ + 1)) ≤ zA {i₁} :=
    (mul_le_mul_of_nonneg_right htle (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  nlinarith

/-- **Sharpness of full-dimensionality**: on `Fin 2`, `zA = zB = 0` yields
`basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB)` with
`Module.finrank ℝ (vectorSpan ℝ (basePolyhedron zB)) < Fintype.card (Fin 2) - 1`, yet strict
inequality `zB S < zA S` fails on nonempty proper subsets. -/
theorem exists_subset_intrinsicInterior_not_lt_of_not_fullDim :
    ∃ zA zB : Finset (Fin 2) → ℝ,
      IsSupermodular zA ∧ zA ∅ = 0 ∧ IsSupermodular zB ∧ zB ∅ = 0 ∧
        zA Finset.univ = zB Finset.univ ∧
        Module.finrank ℝ (vectorSpan ℝ (basePolyhedron zB)) < Fintype.card (Fin 2) - 1 ∧
        basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB) ∧
        ¬ ∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ → zB S < zA S := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, isSupermodular_const 0, rfl, isSupermodular_const 0, rfl, rfl,
    by rw [basePolyhedron_zero, vectorSpan_singleton, finrank_bot]; norm_num,
    by rw [basePolyhedron_zero, intrinsicInterior_singleton], fun h ↦
      lt_irrefl (0 : ℝ) (h ({(0 : Fin 2)} : Finset (Fin 2)) (Finset.singleton_nonempty 0)
        (by decide))⟩

/-- **Sharpness of tight-split inequalities**: on `Fin 2`, `zB = 0` and the modular set function
for `(1, -1)` satisfy `zB S < zA S` vacuously on all non-tight splits `zB S + zB Sᶜ < zB univ`,
yet `basePolyhedron zA ⊈ intrinsicInterior ℝ (basePolyhedron zB)`. -/
theorem exists_not_subset_intrinsicInterior_of_tight_splits_lt :
    ∃ zA zB : Finset (Fin 2) → ℝ,
      IsSupermodular zA ∧ zA ∅ = 0 ∧ IsSupermodular zB ∧ zB ∅ = 0 ∧
        zA Finset.univ = zB Finset.univ ∧
        (∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ → zB S + zB Sᶜ < zB Finset.univ →
          zB S < zA S) ∧
        ¬ basePolyhedron zA ⊆ intrinsicInterior ℝ (basePolyhedron zB) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  refine ⟨fun S ↦ ∑ e ∈ S, v e, fun _ ↦ 0, isSupermodular_finsetSum (fun e ↦ v e), by simp,
    isSupermodular_const 0, rfl, by simp [v, Fin.sum_univ_two], fun _ _ _ h ↦ by linarith, ?_⟩
  rw [basePolyhedron_sum_eq_singleton v, basePolyhedron_zero, intrinsicInterior_singleton]
  intro hsub
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
    (Set.mem_singleton_iff.mp (hsub (Set.mem_singleton v)))
  simp [v] at h0

end CanonicalModelsAndSharpness

end PaperLib.GeneralizedPermutahedron
