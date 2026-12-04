module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Geometry.Convex.Tverberg

/-!
# Barycentric Radon, Carathéodory, Helly, Tverberg, and Kirchberger Theorems

This module develops a unified barycentric and combinatorial API for the classical theorems of
finite-dimensional convexity over ordered fields and over `ℝ`, proved exclusively under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Barycentric affine-dependence splitting and Radon's theorem**:
   - `IsRadonPartition` for finite disjoint nonempty index sets whose images have intersecting
     convex hulls, with symmetry, monotonicity, and affine-equivalence transport.
   - `radonSplit_of_affineDependence`, explicitly splitting any nontrivial zero-sum affine
     dependence into positive and negative weight supports with an explicit common barycentric
     point.
   - `radonTheorem_affineDependent_partition` and `radonTheorem_card_dAddTwo_partition`,
     together with the full characterization `exists_isRadonPartition_iff_not_affineIndependent`,
     simplex sharpness (`not_isRadonPartition_stdSimplexVertices`), and a concrete 4-point
     planar witness in `Fin 2 → ℚ`.
2. **Carathéodory's theorem, Bárány's colorful Carathéodory, and Tverberg's theorem**:
   - `IsConvexCombinationOfCardLe` with monotonicity and affine-equivalence transport.
   - `caratheodory_convexHull_dAddOne_points` and `caratheodory_pos_barycentric_combination`,
     plus simplex-barycenter sharpness (`not_isConvexCombinationOfCardLe_barycenter_stdSimplex`).
   - `colorfulCaratheodory_barany` (with explicit rainbow barycentric weights) and
     `tverberg_partition_convexHull` over `ℝ`.
3. **Helly's finite and compact intersection theorems**:
   - `hellyTheorem_finiteConvex_intersection` and `hellyTheorem_compactConvex_intersection`,
     generalized to arbitrary (possibly infinite-dimensional) vector spaces via the finite
     affine-hull dimension `Module.finrank 𝕜 (vectorSpan 𝕜 (⋃ ..., F i))`.
   - General-dimension sharpness family `hellySharpnessFamily` of `d + 1` convex half-spaces in
     `Fin d → 𝕜` where every `d` intersect while all `d + 1` have empty intersection.
4. **Kirchberger's separation theorem**:
   - `IsStrictlyHyperplaneSeparable` for subsets of a real vector space, with symmetry,
     monotonicity, linear-equivalence transport, and convex-hull disjointness.
   - `kirchberger_linearSeparation_dAddTwo` for finite sets in finite-dimensional real vector
     spaces, plus concrete planar positive and sharpness witnesses in `Fin 2 → ℝ`.
-/

public section

namespace LinearAlgebra.RadonPluckerIngleton

open scoped BigOperators

/-! ## Section 1: Barycentric Affine-Dependence Splitting and Radon's Theorem -/

section RadonDefs

/-- Two finite index subsets `A` and `B` form a **Radon partition** for a point family `f : ι → E`
over an ordered semiring `𝕜` if `A` and `B` are disjoint and nonempty, and the convex hulls of
`f '' A` and `f '' B` intersect. -/
def IsRadonPartition (𝕜 : Type*) {ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (f : ι → E) (A B : Finset ι) : Prop :=
  Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
    (convexHull 𝕜 (f '' (A : Set ι)) ∩ convexHull 𝕜 (f '' (B : Set ι))).Nonempty

theorem isRadonPartition_def (𝕜 : Type*) {ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (f : ι → E) (A B : Finset ι) :
    IsRadonPartition 𝕜 f A B =
      (Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
        (convexHull 𝕜 (f '' (A : Set ι)) ∩ convexHull 𝕜 (f '' (B : Set ι))).Nonempty) := by
  unfold IsRadonPartition
  rfl

theorem isRadonPartition_iff {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι} :
    IsRadonPartition 𝕜 f A B ↔
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
        (convexHull 𝕜 (f '' (A : Set ι)) ∩ convexHull 𝕜 (f '' (B : Set ι))).Nonempty := by
  unfold IsRadonPartition
  exact Iff.rfl

theorem IsRadonPartition.disjoint {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι}
    (h : IsRadonPartition 𝕜 f A B) : Disjoint A B :=
  h.1

theorem IsRadonPartition.nonempty_left {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι}
    (h : IsRadonPartition 𝕜 f A B) : A.Nonempty :=
  h.2.1

theorem IsRadonPartition.nonempty_right {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι}
    (h : IsRadonPartition 𝕜 f A B) : B.Nonempty :=
  h.2.2.1

theorem IsRadonPartition.inter_nonempty {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι}
    (h : IsRadonPartition 𝕜 f A B) :
    (convexHull 𝕜 (f '' (A : Set ι)) ∩ convexHull 𝕜 (f '' (B : Set ι))).Nonempty :=
  h.2.2.2

theorem IsRadonPartition.symm {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι}
    (h : IsRadonPartition 𝕜 f A B) : IsRadonPartition 𝕜 f B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, Set.inter_comm _ _ ▸ h.2.2.2⟩

theorem isRadonPartition_comm {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B : Finset ι} :
    IsRadonPartition 𝕜 f A B ↔ IsRadonPartition 𝕜 f B A :=
  ⟨IsRadonPartition.symm, IsRadonPartition.symm⟩

theorem IsRadonPartition.mono {𝕜 ι E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {f : ι → E} {A B A' B' : Finset ι}
    (h : IsRadonPartition 𝕜 f A B) (hA : A ⊆ A') (hB : B ⊆ B') (hdisj : Disjoint A' B') :
    IsRadonPartition 𝕜 f A' B' := by
  refine ⟨hdisj, h.2.1.mono hA, h.2.2.1.mono hB, ?_⟩
  obtain ⟨x, hxA, hxB⟩ := h.2.2.2
  exact ⟨x, convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hA)) hxA,
    convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hB)) hxB⟩

theorem IsRadonPartition.map_affineMap {𝕜 ι E F : Type*}
    [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {f : ι → E} {A B : Finset ι} (g : E →ᵃ[𝕜] F) (h : IsRadonPartition 𝕜 f A B) :
    IsRadonPartition 𝕜 (g ∘ f) A B := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  obtain ⟨x, hxA, hxB⟩ := h.2.2.2
  refine ⟨g x, ?_, ?_⟩
  · rw [Set.image_comp, ← g.image_convexHull]
    exact Set.mem_image_of_mem g hxA
  · rw [Set.image_comp, ← g.image_convexHull]
    exact Set.mem_image_of_mem g hxB

@[simp]
theorem isRadonPartition_map_affineEquiv_iff {𝕜 ι E F : Type*}
    [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {f : ι → E} {A B : Finset ι} (e : E ≃ᵃ[𝕜] F) :
    IsRadonPartition 𝕜 (e ∘ f) A B ↔ IsRadonPartition 𝕜 f A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_affineMap e.toAffineMap⟩
  have hcomp : e.symm.toAffineMap ∘ (e ∘ f) = f := by
    ext i
    exact e.symm_apply_apply (f i)
  simpa only [hcomp] using h.map_affineMap e.symm.toAffineMap

end RadonDefs

section RadonTheorems

variable {ι 𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Explicit barycentric splitting of a nontrivial zero-sum affine dependence: partitioning the
support `s` into its positive-weight subset `A = {i ∈ s | 0 < w i}` and negative-weight subset
`B = {i ∈ s | w i < 0}` produces a Radon partition together with the explicit common barycentric
point `S⁻¹ • ∑ i ∈ A, w i • f i = S⁻¹ • ∑ i ∈ B, (-w i) • f i` where `S = ∑ i ∈ A, w i > 0`. -/
theorem radonSplit_of_affineDependence {s : Finset ι} {w : ι → 𝕜} {f : ι → E}
    (hw_sum : ∑ i ∈ s, w i = 0) (hw_vec : ∑ i ∈ s, w i • f i = 0)
    (hw_ne : ∃ i ∈ s, w i ≠ 0) :
    let A : Finset ι := s.filter (fun i ↦ 0 < w i)
    let B : Finset ι := s.filter (fun i ↦ w i < 0)
    let S : 𝕜 := ∑ i ∈ A, w i
    0 < S ∧
      (∑ i ∈ B, -w i = S) ∧
      IsRadonPartition 𝕜 f A B ∧
      (S⁻¹ • ∑ i ∈ A, w i • f i = S⁻¹ • ∑ i ∈ B, (-w i) • f i) ∧
      (S⁻¹ • ∑ i ∈ A, w i • f i) ∈
        convexHull 𝕜 (f '' (A : Set ι)) ∩ convexHull 𝕜 (f '' (B : Set ι)) := by
  classical
  intro A B S
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ hpos hneg ↦ hpos.not_gt hneg
  have hsum_AB : ∑ i ∈ A, w i + ∑ i ∈ B, w i = 0 := by
    have hsplit : ∑ i ∈ s, w i = ∑ i ∈ A ∪ B, w i := by
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ s)
        (Finset.filter_subset _ s)) fun i his hiAB ↦ ?_
      simp only [A, B, Finset.mem_union, Finset.mem_filter, his, true_and, not_or, not_lt] at hiAB
      exact le_antisymm hiAB.1 hiAB.2
    rw [Finset.sum_union hdisj] at hsplit
    exact hsplit.symm.trans hw_sum
  have hvec_AB : ∑ i ∈ A, w i • f i + ∑ i ∈ B, w i • f i = 0 := by
    have hsplit : ∑ i ∈ s, w i • f i = ∑ i ∈ A ∪ B, w i • f i := by
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ s)
        (Finset.filter_subset _ s)) fun i his hiAB ↦ ?_
      simp only [A, B, Finset.mem_union, Finset.mem_filter, his, true_and, not_or, not_lt] at hiAB
      have hwi : w i = 0 := le_antisymm hiAB.1 hiAB.2
      rw [hwi, zero_smul]
    rw [Finset.sum_union hdisj] at hsplit
    exact hsplit.symm.trans hw_vec
  have hA_ne : A.Nonempty := by
    by_contra hA_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    have hB_sum : ∑ i ∈ B, w i = 0 := by simpa [hA_empty] using hsum_AB
    have hB_empty : B = ∅ := by
      by_contra hB_ne
      have hB_neg : ∑ i ∈ B, w i < 0 :=
        Finset.sum_neg (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (Finset.nonempty_iff_ne_empty.mpr hB_ne)
      exact hB_neg.ne hB_sum
    obtain ⟨i₀, hi₀s, hi₀ne⟩ := hw_ne
    rcases lt_or_gt_of_ne hi₀ne with hlt | hgt
    · have hmem : i₀ ∈ B := Finset.mem_filter.mpr ⟨hi₀s, hlt⟩
      simp [hB_empty] at hmem
    · have hmem : i₀ ∈ A := Finset.mem_filter.mpr ⟨hi₀s, hgt⟩
      simp [hA_empty] at hmem
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2) hA_ne
  have hB_sum_neg : ∑ i ∈ B, -w i = S := by
    rw [Finset.sum_neg_distrib, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_right hsum_AB
  have hB_ne : B.Nonempty := by
    by_contra hB_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hB_empty
    have hS0 : S = 0 := by simpa [hB_empty] using hB_sum_neg.symm
    exact hS_pos.ne' hS0
  have hvec_eq : ∑ i ∈ A, w i • f i = ∑ i ∈ B, (-w i) • f i := by
    have hneg : ∑ i ∈ B, (-w i) • f i = -(∑ i ∈ B, w i • f i) := by
      simp only [neg_smul, Finset.sum_neg_distrib]
    rw [hneg, eq_neg_iff_add_eq_zero]
    exact hvec_AB
  have hp_eq : S⁻¹ • ∑ i ∈ A, w i • f i = S⁻¹ • ∑ i ∈ B, (-w i) • f i :=
    congrArg (S⁻¹ • ·) hvec_eq
  have hpA : S⁻¹ • ∑ i ∈ A, w i • f i ∈ convexHull 𝕜 (f '' (A : Set ι)) := by
    have hcm : A.centerMass w f = S⁻¹ • ∑ i ∈ A, w i • f i := rfl
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull A (fun i hi ↦ (Finset.mem_filter.mp hi).2.le) hS_pos
      (fun _ hi ↦ Set.mem_image_of_mem f hi)
  have hpB : S⁻¹ • ∑ i ∈ A, w i • f i ∈ convexHull 𝕜 (f '' (B : Set ι)) := by
    rw [hp_eq]
    have hcm : B.centerMass (fun i ↦ -w i) f = S⁻¹ • ∑ i ∈ B, (-w i) • f i := by
      simp only [Finset.centerMass, hB_sum_neg]
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull B
      (fun i hi ↦ neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
      (by rwa [hB_sum_neg]) (fun _ hi ↦ Set.mem_image_of_mem f hi)
  exact ⟨hS_pos, hB_sum_neg, ⟨hdisj, hA_ne, hB_ne, ⟨_, hpA, hpB⟩⟩, hp_eq, ⟨hpA, hpB⟩⟩

/-- **Radon's theorem (affine-dependence form)**: every affinely dependent family `f : ι → E`
over a linearly ordered field `𝕜` admits a finite Radon partition `IsRadonPartition 𝕜 f A B`. -/
theorem radonTheorem_affineDependent_partition {f : ι → E} (hdep : ¬ AffineIndependent 𝕜 f) :
    ∃ A B : Finset ι, IsRadonPartition 𝕜 f A B := by
  rw [affineIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨s, w, hw_sum, hw_vec, i₀, hi₀, hw_ne⟩ := hdep
  have hsplit := radonSplit_of_affineDependence (f := f) hw_sum hw_vec ⟨i₀, hi₀, hw_ne⟩
  exact ⟨s.filter (fun i ↦ 0 < w i), s.filter (fun i ↦ w i < 0), hsplit.2.2.1⟩

/-- **Radon's theorem (cardinality form)**: any family of at least `Module.finrank 𝕜 E + 2` points
in a finite-dimensional vector space `E` over a linearly ordered field `𝕜` admits a Radon
partition. -/
theorem radonTheorem_card_dAddTwo_partition [FiniteDimensional 𝕜 E] [Fintype ι]
    (hcard : Module.finrank 𝕜 E + 2 ≤ Fintype.card ι) (f : ι → E) :
    ∃ A B : Finset ι, IsRadonPartition 𝕜 f A B := by
  apply radonTheorem_affineDependent_partition
  intro hind
  have hle : Fintype.card ι ≤ Module.finrank 𝕜 E + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  omega

/-- Internal helper: any point in `convexHull 𝕜 (f '' A)` is a convex combination of `f i`
for `i ∈ A` with nonnegative weights summing to `1`. -/
private lemma exists_finset_convex_weights_of_mem_convexHull_image {f : ι → E} {A : Finset ι}
    {x : E} (hx : x ∈ convexHull 𝕜 (f '' (A : Set ι))) :
    ∃ u : ι → 𝕜, (∀ i ∈ A, 0 ≤ u i) ∧ ∑ i ∈ A, u i = 1 ∧ ∑ i ∈ A, u i • f i = x := by
  classical
  rw [convexHull_eq] at hx
  obtain ⟨ι₀, t, w, z, hw_nn, hw_sum, hz_mem, h_eq⟩ := hx
  have hidx : ∀ a : t, ∃ i ∈ A, f i = z a.1 := fun a ↦ by
    obtain ⟨i, hi, hfi⟩ := hz_mem a.1 a.2
    exact ⟨i, hi, hfi⟩
  choose g hg_mem hg_eq using hidx
  let u : ι → 𝕜 := fun i ↦ ∑ a ∈ t.attach with g a = i, w a.1
  refine ⟨u, fun i _ ↦ Finset.sum_nonneg fun a _ ↦ hw_nn a.1 a.2, ?_, ?_⟩
  · have h1 : ∑ i ∈ A, u i = ∑ a ∈ t.attach, w a.1 :=
      Finset.sum_fiberwise_of_maps_to (fun a _ ↦ hg_mem a) _
    rw [h1, Finset.sum_attach t w, hw_sum]
  · have h1 : ∑ i ∈ A, u i • f i = ∑ a ∈ t.attach, w a.1 • f (g a) := by
      simp only [u, Finset.sum_smul]
      have hcongr : ∀ i ∈ A, ∑ a ∈ t.attach with g a = i, w a.1 • f i =
          ∑ a ∈ t.attach with g a = i, w a.1 • f (g a) :=
        fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hcongr]
      exact Finset.sum_fiberwise_of_maps_to (fun a _ ↦ hg_mem a) _
    rw [h1, Finset.sum_congr rfl fun a _ ↦ by rw [hg_eq a],
      Finset.sum_attach t (fun a ↦ w a • z a)]
    simpa [Finset.centerMass, hw_sum] using h_eq

/-- No affinely independent family admits a Radon partition. -/
theorem not_isRadonPartition_of_affineIndependent {f : ι → E} (hind : AffineIndependent 𝕜 f)
    (A B : Finset ι) : ¬ IsRadonPartition 𝕜 f A B := by
  classical
  rintro ⟨hdisj, -, -, x, hxA, hxB⟩
  obtain ⟨u, -, hu_sum, hu_vec⟩ := exists_finset_convex_weights_of_mem_convexHull_image hxA
  obtain ⟨v, -, hv_sum, hv_vec⟩ := exists_finset_convex_weights_of_mem_convexHull_image hxB
  let w : ι → 𝕜 := fun i ↦ if i ∈ A then u i else -v i
  have hw_sum : ∑ i ∈ A ∪ B, w i = 0 := by
    rw [Finset.sum_union hdisj]
    have hA : ∑ i ∈ A, w i = ∑ i ∈ A, u i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    have hB : ∑ i ∈ B, w i = -∑ j ∈ B, v j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_right.mp hdisj hj)
    rw [hA, hB, hu_sum, hv_sum, add_neg_cancel]
  have hw_vec : ∑ i ∈ A ∪ B, w i • f i = 0 := by
    rw [Finset.sum_union hdisj]
    have hA : ∑ i ∈ A, w i • f i = ∑ i ∈ A, u i • f i :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [w, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hB : ∑ i ∈ B, w i • f i = -∑ j ∈ B, v j • f j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [w, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_right.mp hdisj hj),
          neg_smul]
    rw [hA, hB, hu_vec, hv_vec, add_neg_cancel]
  have hw_zero := (affineIndependent_iff.mp hind) (A ∪ B) w hw_sum hw_vec
  have hu_zero : ∑ i ∈ A, u i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hwi : w i = 0 := hw_zero i (Finset.mem_union_left B hi)
    rwa [show w i = u i from ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hwi
  exact one_ne_zero (hu_sum.symm.trans hu_zero)

/-- Exact characterization of affine dependence via Radon partitions over any linearly ordered
field `𝕜`. -/
theorem exists_isRadonPartition_iff_not_affineIndependent {f : ι → E} :
    (∃ A B : Finset ι, IsRadonPartition 𝕜 f A B) ↔ ¬ AffineIndependent 𝕜 f :=
  ⟨fun ⟨A, B, h⟩ hind ↦ not_isRadonPartition_of_affineIndependent hind A B h,
    radonTheorem_affineDependent_partition⟩

end RadonTheorems

section RadonWitnesses

/-- The `d + 1` vertices of the standard `d`-simplex in `Fin d → 𝕜`: vertex `Fin.last d` is `0`,
and vertex `Fin.castSucc j` is the `j`-th standard basis vector `Pi.single j 1`. -/
def stdSimplexVertices (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (d : ℕ) :
    Fin (d + 1) → (Fin d → 𝕜) :=
  Fin.lastCases 0 (fun j ↦ Pi.single j 1)

theorem stdSimplexVertices_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (d : ℕ) :
    stdSimplexVertices 𝕜 d = Fin.lastCases 0 (fun j ↦ Pi.single j 1) := by
  unfold stdSimplexVertices
  rfl

@[simp]
theorem stdSimplexVertices_last (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (d : ℕ) :
    stdSimplexVertices 𝕜 d (Fin.last d) = 0 := by
  unfold stdSimplexVertices
  exact Fin.lastCases_last

@[simp]
theorem stdSimplexVertices_castSucc (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {d : ℕ} (j : Fin d) :
    stdSimplexVertices 𝕜 d (Fin.castSucc j) = Pi.single j 1 := by
  unfold stdSimplexVertices
  exact Fin.lastCases_castSucc j

/-- The `d + 1` vertices of the standard `d`-simplex in `Fin d → 𝕜` are affinely independent
over any ring `𝕜`. -/
theorem affineIndependent_stdSimplexVertices (𝕜 : Type*) [Ring 𝕜] (d : ℕ) :
    AffineIndependent 𝕜 (stdSimplexVertices 𝕜 d) := by
  rw [affineIndependent_iff]
  intro s w hw_sum hw_vec i hi
  have hcast : ∀ j : Fin d, Fin.castSucc j ∈ s → w (Fin.castSucc j) = 0 := by
    intro j hj
    have hcoord := congrFun hw_vec j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [← Finset.add_sum_erase _ _ hj] at hcoord
    have hrest : ∑ k ∈ s.erase (Fin.castSucc j), w k * stdSimplexVertices 𝕜 d k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ Fin.castSucc j := (Finset.mem_erase.mp hk).1
      refine Fin.lastCases ?_ (fun m hm ↦ ?_) k hne
      · simp
      · have hjm : j ≠ m := fun h ↦ hm (congrArg Fin.castSucc h.symm)
        simp [Pi.single_eq_of_ne hjm]
    rw [hrest, add_zero, stdSimplexVertices_castSucc, Pi.single_eq_same, mul_one] at hcoord
    exact hcoord
  refine Fin.lastCases ?_ (fun j hj ↦ hcast j hj) i hi
  intro hlast
  rw [← Finset.add_sum_erase _ _ hlast] at hw_sum
  have hrest : ∑ k ∈ s.erase (Fin.last d), w k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ Fin.last d := (Finset.mem_erase.mp hk).1
    have hks : k ∈ s := Finset.mem_of_mem_erase hk
    refine Fin.lastCases (fun h _ ↦ absurd rfl h) (fun m _ hm ↦ hcast m hm) k hne hks
  rwa [hrest, add_zero] at hw_sum

/-- **Radon sharpness witness**: the `d + 1` vertices of the standard `d`-simplex in `Fin d → 𝕜`
admit no Radon partition, showing that `Module.finrank 𝕜 E + 2` is tight. -/
theorem not_isRadonPartition_stdSimplexVertices {𝕜 : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (d : ℕ) (A B : Finset (Fin (d + 1))) :
    ¬ IsRadonPartition 𝕜 (stdSimplexVertices 𝕜 d) A B :=
  not_isRadonPartition_of_affineIndependent (affineIndependent_stdSimplexVertices 𝕜 d) A B

/-- Four vertices of the unit square in `Fin 2 → ℚ`, ordered as `(0,0), (1,1), (1,0), (0,1)`. -/
def squareRadonPoints : Fin 4 → (Fin 2 → ℚ)
  | ⟨0, _⟩ => ![0, 0]
  | ⟨1, _⟩ => ![1, 1]
  | ⟨2, _⟩ => ![1, 0]
  | ⟨3, _⟩ => ![0, 1]

@[simp]
theorem squareRadonPoints_zero : squareRadonPoints 0 = fun _ ↦ (0 : ℚ) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem squareRadonPoints_one : squareRadonPoints 1 = fun _ ↦ (1 : ℚ) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem squareRadonPoints_two : squareRadonPoints 2 = Pi.single 0 (1 : ℚ) := by
  ext i; fin_cases i <;> simp [squareRadonPoints]

@[simp]
theorem squareRadonPoints_three : squareRadonPoints 3 = Pi.single 1 (1 : ℚ) := by
  ext i; fin_cases i <;> simp [squareRadonPoints]

/-- Concrete positive Radon witness in `Fin 2 → ℚ`: the diagonals `{0, 1}` and `{2, 3}` of the
unit square form a Radon partition meeting at `(1/2, 1/2)`. -/
theorem isRadonPartition_squareRadonPoints :
    IsRadonPartition ℚ squareRadonPoints ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
  refine ⟨by decide, ⟨0, by decide⟩, ⟨2, by decide⟩, fun _ ↦ (1 / 2 : ℚ), ?_, ?_⟩
  · have hmem0 :
        squareRadonPoints 0 ∈ convexHull ℚ (squareRadonPoints '' ({0, 1} : Finset (Fin 4))) :=
      subset_convexHull ℚ _ ⟨0, by decide, rfl⟩
    have hmem1 :
        squareRadonPoints 1 ∈ convexHull ℚ (squareRadonPoints '' ({0, 1} : Finset (Fin 4))) :=
      subset_convexHull ℚ _ ⟨1, by decide, rfl⟩
    have hmid : ((1 / 2 : ℚ) • squareRadonPoints 0 + (1 / 2 : ℚ) • squareRadonPoints 1) =
        fun _ ↦ (1 / 2 : ℚ) := by
      ext i; fin_cases i <;> norm_num [squareRadonPoints]
    rw [← hmid]
    exact convex_convexHull ℚ _ hmem0 hmem1 (by norm_num) (by norm_num) (by norm_num)
  · have hmem2 :
        squareRadonPoints 2 ∈ convexHull ℚ (squareRadonPoints '' ({2, 3} : Finset (Fin 4))) :=
      subset_convexHull ℚ _ ⟨2, by decide, rfl⟩
    have hmem3 :
        squareRadonPoints 3 ∈ convexHull ℚ (squareRadonPoints '' ({2, 3} : Finset (Fin 4))) :=
      subset_convexHull ℚ _ ⟨3, by decide, rfl⟩
    have hmid : ((1 / 2 : ℚ) • squareRadonPoints 2 + (1 / 2 : ℚ) • squareRadonPoints 3) =
        fun _ ↦ (1 / 2 : ℚ) := by
      ext i; fin_cases i <;> norm_num [squareRadonPoints]
    rw [← hmid]
    exact convex_convexHull ℚ _ hmem2 hmem3 (by norm_num) (by norm_num) (by norm_num)

end RadonWitnesses

/-! ## Section 2: Carathéodory's Theorem, Bárány's Colorful Carathéodory, and Tverberg's Theorem -/

section CaratheodoryDefs

/-- A point `x` is a **convex combination of at most `m` points of `S`** if there exists a finite
subset `T ⊆ S` of cardinality `T.card ≤ m` with `x ∈ convexHull 𝕜 (T : Set E)`. -/
def IsConvexCombinationOfCardLe (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (S : Set E) (m : ℕ) (x : E) : Prop :=
  ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧ x ∈ convexHull 𝕜 (T : Set E)

theorem isConvexCombinationOfCardLe_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (S : Set E) (m : ℕ) (x : E) :
    IsConvexCombinationOfCardLe 𝕜 S m x =
      (∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧ x ∈ convexHull 𝕜 (T : Set E)) := by
  unfold IsConvexCombinationOfCardLe
  rfl

theorem isConvexCombinationOfCardLe_iff {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {S : Set E} {m : ℕ} {x : E} :
    IsConvexCombinationOfCardLe 𝕜 S m x ↔
      ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧ x ∈ convexHull 𝕜 (T : Set E) := by
  unfold IsConvexCombinationOfCardLe
  exact Iff.rfl

theorem IsConvexCombinationOfCardLe.mem_convexHull {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {S : Set E} {m : ℕ} {x : E}
    (h : IsConvexCombinationOfCardLe 𝕜 S m x) : x ∈ convexHull 𝕜 S := by
  obtain ⟨T, hTS, -, hxT⟩ := h
  exact convexHull_mono hTS hxT

theorem IsConvexCombinationOfCardLe.mono_set {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {S S' : Set E} {m : ℕ} {x : E}
    (hSS' : S ⊆ S') (h : IsConvexCombinationOfCardLe 𝕜 S m x) :
    IsConvexCombinationOfCardLe 𝕜 S' m x := by
  obtain ⟨T, hTS, hcard, hxT⟩ := h
  exact ⟨T, hTS.trans hSS', hcard, hxT⟩

theorem IsConvexCombinationOfCardLe.mono_card {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {S : Set E} {m n : ℕ} {x : E}
    (hmn : m ≤ n) (h : IsConvexCombinationOfCardLe 𝕜 S m x) :
    IsConvexCombinationOfCardLe 𝕜 S n x := by
  obtain ⟨T, hTS, hcard, hxT⟩ := h
  exact ⟨T, hTS, hcard.trans hmn, hxT⟩

theorem IsConvexCombinationOfCardLe.of_mem {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {S : Set E} {m : ℕ} {x : E}
    (hx : x ∈ S) (hm : 1 ≤ m) : IsConvexCombinationOfCardLe 𝕜 S m x :=
  ⟨{x}, by simpa using hx, by simpa using hm,
    subset_convexHull 𝕜 (({x} : Finset E) : Set E) (by simp)⟩

@[simp]
theorem not_isConvexCombinationOfCardLe_zero {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (S : Set E) (x : E) :
    ¬ IsConvexCombinationOfCardLe 𝕜 S 0 x := by
  rintro ⟨T, -, hcard, hxT⟩
  have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  simp [hT] at hxT

theorem IsConvexCombinationOfCardLe.map_affineMap {𝕜 E F : Type*}
    [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {S : Set E} {m : ℕ} {x : E} (g : E →ᵃ[𝕜] F) (h : IsConvexCombinationOfCardLe 𝕜 S m x) :
    IsConvexCombinationOfCardLe 𝕜 (g '' S) m (g x) := by
  classical
  obtain ⟨T, hTS, hcard, hxT⟩ := h
  refine ⟨T.image g, ?_, Finset.card_image_le.trans hcard, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono hTS
  · rw [Finset.coe_image, ← g.image_convexHull]
    exact Set.mem_image_of_mem g hxT

@[simp]
theorem isConvexCombinationOfCardLe_map_affineEquiv_iff {𝕜 E F : Type*}
    [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {S : Set E} {m : ℕ} {x : E} (e : E ≃ᵃ[𝕜] F) :
    IsConvexCombinationOfCardLe 𝕜 (e '' S) m (e x) ↔ IsConvexCombinationOfCardLe 𝕜 S m x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_affineMap e.toAffineMap⟩
  have hS : e.symm '' (e '' S) = S := by
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ (e.symm_apply_apply z ▸ hzy) ▸ hz,
      fun hy ↦ ⟨e y, ⟨y, hy, rfl⟩, e.symm_apply_apply y⟩⟩
  simpa only [AffineEquiv.coe_toAffineMap, hS, e.symm_apply_apply] using
    h.map_affineMap e.symm.toAffineMap

end CaratheodoryDefs

section CaratheodoryTheorems

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Carathéodory's theorem**: in a finite-dimensional vector space `E` over a linearly ordered
field `𝕜`, every point `x ∈ convexHull 𝕜 S` belongs to the convex hull of an affinely independent
finite subset `T ⊆ S` with `T.card ≤ Module.finrank 𝕜 E + 1`. -/
theorem caratheodory_convexHull_dAddOne_points {S : Set E} {x : E} (hx : x ∈ convexHull 𝕜 S) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ Module.finrank 𝕜 E + 1 ∧
      AffineIndependent 𝕜 ((↑) : T → E) ∧ x ∈ convexHull 𝕜 (T : Set E) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨T, hTS, hT_aff, hxT⟩ := hx
  have hT_card : T.card ≤ Module.finrank 𝕜 E + 1 := by
    have h1 : Fintype.card T ≤ Module.finrank 𝕜 E + 1 :=
      hT_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Fintype.card_coe] using h1
  exact ⟨T, hTS, hT_card, hT_aff, hxT⟩

/-- Carathéodory characterization of membership in the convex hull. -/
theorem mem_convexHull_iff_isConvexCombinationOfCardLe_finrank_succ {S : Set E} {x : E} :
    x ∈ convexHull 𝕜 S ↔ IsConvexCombinationOfCardLe 𝕜 S (Module.finrank 𝕜 E + 1) x := by
  refine ⟨fun hx ↦ ?_, IsConvexCombinationOfCardLe.mem_convexHull⟩
  obtain ⟨T, hTS, hcard, -, hxT⟩ := caratheodory_convexHull_dAddOne_points hx
  exact ⟨T, hTS, hcard, hxT⟩

/-- **Carathéodory's theorem (explicit positive barycentric weights)**: every `x ∈ convexHull 𝕜 S`
is a strictly positive convex combination of an affinely independent finite subset `T ⊆ S` of
cardinality at most `Module.finrank 𝕜 E + 1`. -/
theorem caratheodory_pos_barycentric_combination {S : Set E} {x : E} (hx : x ∈ convexHull 𝕜 S) :
    ∃ (T : Finset E) (w : E → 𝕜),
      (T : Set E) ⊆ S ∧ T.card ≤ Module.finrank 𝕜 E + 1 ∧
      AffineIndependent 𝕜 ((↑) : T → E) ∧
      (∀ y ∈ T, 0 < w y) ∧ ∑ y ∈ T, w y = 1 ∧ ∑ y ∈ T, w y • y = x := by
  classical
  obtain ⟨ι, hι_fin, z, w₀, hz_sub, hz_aff, hw₀_pos, hw₀_sum, hw₀_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let T : Finset E := Finset.univ.image z
  have hz_inj : Function.Injective z := hz_aff.injective
  let e : ι ≃ T :=
    { toFun := fun i ↦ ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      left_inv := fun i ↦ hz_inj (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem z (Finset.mem_univ i)))).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  have hT_sub : (T : Set E) ⊆ S := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hz_sub (Set.mem_range_self i)
  have hT_card : T.card ≤ Module.finrank 𝕜 E + 1 := by
    have hcard_eq : T.card = Fintype.card ι := by
      rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ]
    rw [hcard_eq]
    exact hz_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hT_aff : AffineIndependent 𝕜 ((↑) : T → E) := by
    have hcomp : (((↑) : T → E) ∘ e) = z := by ext i; rfl
    exact (affineIndependent_equiv e).mp (hcomp.symm ▸ hz_aff)
  let w : E → 𝕜 := fun y ↦ if hy : y ∈ T then w₀ (e.symm ⟨y, hy⟩) else 0
  have hw_val : ∀ i : ι, w (z i) = w₀ i := fun i ↦ by
    have hzi : z i ∈ T := Finset.mem_image_of_mem z (Finset.mem_univ i)
    change (if hy : z i ∈ T then w₀ (e.symm ⟨z i, hy⟩) else 0) = w₀ i
    split_ifs
    exact congrArg w₀ (e.symm_apply_apply i)
  have hw_pos : ∀ y ∈ T, 0 < w y := fun y hy ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [hw_val i]
    exact hw₀_pos i
  have hw_sum : ∑ y ∈ T, w y = 1 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hz_inj h)]
    simpa [hw_val] using hw₀_sum
  have hw_vec : ∑ y ∈ T, w y • y = x := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hz_inj h)]
    simpa [hw_val] using hw₀_eq
  exact ⟨T, w, hT_sub, hT_card, hT_aff, hw_pos, hw_sum, hw_vec⟩

end CaratheodoryTheorems

section CaratheodoryWitnesses

/-- The barycenter of the standard `d`-simplex in `Fin d → 𝕜`. -/
def stdSimplexBarycenter (𝕜 : Type*) [Field 𝕜] (d : ℕ) : Fin d → 𝕜 :=
  ((d + 1 : 𝕜)⁻¹) • ∑ i : Fin (d + 1), stdSimplexVertices 𝕜 d i

theorem stdSimplexBarycenter_def (𝕜 : Type*) [Field 𝕜] (d : ℕ) :
    stdSimplexBarycenter 𝕜 d = ((d + 1 : 𝕜)⁻¹) • ∑ i : Fin (d + 1), stdSimplexVertices 𝕜 d i := by
  unfold stdSimplexBarycenter
  rfl

/-- The barycenter of the standard `d`-simplex belongs to the convex hull of its `d + 1`
vertices. -/
theorem stdSimplexBarycenter_mem_convexHull (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (d : ℕ) :
    stdSimplexBarycenter 𝕜 d ∈ convexHull 𝕜 (Set.range (stdSimplexVertices 𝕜 d)) := by
  have hd_pos : (0 : 𝕜) < (d + 1 : 𝕜) := by positivity
  let w : Fin (d + 1) → 𝕜 := fun _ ↦ (d + 1 : 𝕜)⁻¹
  have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
    simp [w, hd_pos.ne']
  have hcm : (Finset.univ : Finset (Fin (d + 1))).centerMass w (stdSimplexVertices 𝕜 d) =
      stdSimplexBarycenter 𝕜 d := by
    simp only [Finset.centerMass, hw_sum, inv_one, one_smul, stdSimplexBarycenter_def, w,
      Finset.smul_sum]
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull _ (fun _ _ ↦ inv_nonneg.mpr hd_pos.le)
    (by rw [hw_sum]; exact zero_lt_one) (fun i _ ↦ Set.mem_range_self i)

/-- **Carathéodory sharpness witness**: the barycenter of the standard `d`-simplex in `Fin d → 𝕜`
cannot be written as a convex combination of at most `d` vertices of the simplex. -/
theorem not_isConvexCombinationOfCardLe_barycenter_stdSimplex (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (d : ℕ) :
    ¬ IsConvexCombinationOfCardLe 𝕜 (Set.range (stdSimplexVertices 𝕜 d)) d
      (stdSimplexBarycenter 𝕜 d) := by
  classical
  rintro ⟨T, hT_sub, hT_card, hxT⟩
  have hv_aff : AffineIndependent 𝕜 (stdSimplexVertices 𝕜 d) :=
    affineIndependent_stdSimplexVertices 𝕜 d
  have hv_inj : Function.Injective (stdSimplexVertices 𝕜 d) := hv_aff.injective
  let I : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ stdSimplexVertices 𝕜 d i ∈ T)
  have hI_img : I.image (stdSimplexVertices 𝕜 d) = T := by
    ext y
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hy ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hT_sub hy
    exact ⟨i, hy, rfl⟩
  have hI_card : I.card ≤ d := by
    rw [← Finset.card_image_of_injective I hv_inj, hI_img]
    exact hT_card
  obtain ⟨i₀, -, hi₀_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show I.card < (Finset.univ : Finset (Fin (d + 1))).card by simp; omega)
  have hxI : stdSimplexBarycenter 𝕜 d ∈ convexHull 𝕜 (stdSimplexVertices 𝕜 d '' (I : Set _)) := by
    rwa [← Finset.coe_image, hI_img]
  obtain ⟨u, -, hu_sum, hu_vec⟩ := exists_finset_convex_weights_of_mem_convexHull_image hxI
  have hd_pos : (0 : 𝕜) < (d + 1 : 𝕜) := by positivity
  let c : Fin (d + 1) → 𝕜 := fun i ↦ (if i ∈ I then u i else 0) - (d + 1 : 𝕜)⁻¹
  have hc_sum : ∑ i : Fin (d + 1), c i = 0 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, hu_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_inv_cancel₀ hd_pos.ne', sub_self]
  have hc_vec : ∑ i : Fin (d + 1), c i • stdSimplexVertices 𝕜 d i = 0 := by
    simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.univ_inter, hu_vec, ← Finset.smul_sum, ← stdSimplexBarycenter_def, sub_self]
  have hc_zero := (affineIndependent_iff.mp hv_aff) Finset.univ c hc_sum hc_vec i₀
    (Finset.mem_univ i₀)
  have hi₀_val : c i₀ = -(d + 1 : 𝕜)⁻¹ := by
    simp [c, hi₀_notMem]
  rw [hi₀_val, neg_eq_zero, inv_eq_zero] at hc_zero
  exact hd_pos.ne' hc_zero

end CaratheodoryWitnesses

section ColorfulAndTverberg

/-- **Bárány's colorful Carathéodory theorem (with explicit rainbow weights)**: in a
finite-dimensional real vector space `E`, if `x` belongs to the convex hulls of
`Module.finrank ℝ E + 1` color classes `S 0, …, S d`, then there exist a rainbow selection
`z i ∈ S i` and nonnegative barycentric weights `w i` summing to `1` such that
`∑ i, w i • z i = x` and `x ∈ convexHull ℝ (Set.range z)`. -/
theorem colorfulCaratheodory_barany {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S : Fin (Module.finrank ℝ E + 1) → Set E} {x : E}
    (hx : ∀ i, x ∈ convexHull ℝ (S i)) :
    ∃ (z : Fin (Module.finrank ℝ E + 1) → E)
      (w : Fin (Module.finrank ℝ E + 1) → ℝ),
      (∀ i, z i ∈ S i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i • z i = x) ∧ x ∈ convexHull ℝ (Set.range z) := by
  obtain ⟨z, hz_mem, hzx⟩ := Convex.colorful_caratheodory hx
  have hzx' : x ∈ convexHull ℝ (z '' (Finset.univ : Finset (Fin (Module.finrank ℝ E + 1)))) := by
    simpa [Finset.coe_univ, Set.image_univ] using hzx
  obtain ⟨w, hw_nn, hw_sum, hw_vec⟩ :=
    exists_finset_convex_weights_of_mem_convexHull_image hzx'
  exact ⟨z, w, hz_mem, fun i ↦ hw_nn i (Finset.mem_univ i), hw_sum, hw_vec, hzx⟩

/-- **Tverberg's partition theorem (finset-partition form)**: in a finite-dimensional real vector
space `E`, any finite family `f : ι → E` of at least `(r - 1) * (Module.finrank ℝ E + 1) + 1`
points (`r ≥ 1`) can be partitioned into `r` pairwise disjoint nonempty finite subsets whose
image convex hulls share a common point. -/
theorem tverberg_partition_convexHull {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hcard : (r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ Fintype.card ι) (f : ι → E) :
    ∃ P : Fin r → Finset ι,
      Pairwise (Function.onFun Disjoint P) ∧
      (∀ k, (P k).Nonempty) ∧
      (⋃ k, (P k : Set ι)) = Set.univ ∧
      (⋂ k, convexHull ℝ (f '' (P k : Set ι))).Nonempty := by
  classical
  obtain ⟨Q, hdisj, hne, hunion, hinter⟩ := Convex.tverberg_partition hr hcard f
  refine ⟨fun k ↦ (Q k).toFinset, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Finset.disjoint_coe.mp (by simpa only [Set.coe_toFinset] using hdisj hab)
  · intro k
    obtain ⟨i, hi⟩ := hne k
    exact ⟨i, Set.mem_toFinset.mpr hi⟩
  · simpa only [Set.coe_toFinset] using hunion
  · simpa only [Set.coe_toFinset] using hinter

end ColorfulAndTverberg

/-! ## Section 3: Helly's Finite and Compact Intersection Theorems -/

section HellyTheorems

variable {ι 𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- **Helly's theorem (affine-hull finite-family form)**: in an arbitrary (possibly
infinite-dimensional) vector space `E` over a linearly ordered field `𝕜`, if `F` is a family of
convex sets indexed by a finset `s` whose direction subspace `W = vectorSpan 𝕜 (⋃ i ∈ s, F i)` is
finite-dimensional, and every subfamily `I ⊆ s` of size at most `Module.finrank 𝕜 W + 1` has
nonempty intersection, then `⋂ i ∈ s, F i` is nonempty. -/
theorem hellyTheorem_finiteConvex_intersection {F : ι → Set E} {s : Finset ι}
    [FiniteDimensional 𝕜 (vectorSpan 𝕜 (⋃ i ∈ s, F i))]
    (hconv : ∀ i ∈ s, Convex 𝕜 (F i))
    (hinter : ∀ I ⊆ s,
      I.card ≤ Module.finrank 𝕜 (vectorSpan 𝕜 (⋃ i ∈ s, F i)) + 1 →
        (⋂ i ∈ I, F i).Nonempty) :
    (⋂ i ∈ s, F i).Nonempty := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    let W : Submodule 𝕜 E := vectorSpan 𝕜 (⋃ i ∈ s, F i)
    obtain ⟨p₀, hp₀_mem⟩ := hinter {i₀} (Finset.singleton_subset_iff.mpr hi₀) (by simp)
    have hp₀F : p₀ ∈ F i₀ := by simpa using hp₀_mem
    let G : ι → Set W := fun i ↦ {v : W | p₀ + (v : E) ∈ F i}
    have hG_conv : ∀ i ∈ s, Convex 𝕜 (G i) := by
      intro i hi v₁ hv₁ v₂ hv₂ a b ha hb hab
      change p₀ + (a • (v₁ : E) + b • (v₂ : E)) ∈ F i
      have hlin : p₀ + (a • (v₁ : E) + b • (v₂ : E)) =
          a • (p₀ + (v₁ : E)) + b • (p₀ + (v₂ : E)) := by
        calc p₀ + (a • (v₁ : E) + b • (v₂ : E))
            = (a + b) • p₀ + (a • (v₁ : E) + b • (v₂ : E)) := by rw [hab, one_smul]
          _ = a • (p₀ + (v₁ : E)) + b • (p₀ + (v₂ : E)) := by
              simp only [add_smul, smul_add]; abel
      rw [hlin]
      exact hconv i hi hv₁ hv₂ ha hb hab
    have hG_inter : ∀ I ⊆ s, I.card ≤ Module.finrank 𝕜 W + 1 → (⋂ i ∈ I, G i).Nonempty := by
      intro I hIs hIcard
      by_cases hI : I.Nonempty
      · obtain ⟨j, hjI⟩ := hI
        obtain ⟨y, hy⟩ := hinter I hIs hIcard
        have hyj : y ∈ F j := Set.mem_iInter₂.mp hy j hjI
        have hyU : y ∈ ⋃ i ∈ s, F i := Set.mem_biUnion (hIs hjI) hyj
        have hp₀U : p₀ ∈ ⋃ i ∈ s, F i := Set.mem_biUnion hi₀ hp₀F
        have hsub : y - p₀ ∈ W := vsub_mem_vectorSpan 𝕜 hyU hp₀U
        refine ⟨⟨y - p₀, hsub⟩, Set.mem_iInter₂.mpr fun i hiI ↦ ?_⟩
        change p₀ + (y - p₀) ∈ F i
        rw [add_sub_cancel]
        exact Set.mem_iInter₂.mp hy i hiI
      · rw [Finset.not_nonempty_iff_eq_empty] at hI
        subst hI
        exact ⟨0, by simp⟩
    obtain ⟨v, hv⟩ := Convex.helly_theorem' hG_conv hG_inter
    exact ⟨p₀ + (v : E), Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hv i hi⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact ⟨0, by simp⟩

/-- **Helly's theorem (affine-hull compact-convex infinite-family form)**: if an arbitrary family
of compact convex sets in a Hausdorff topological vector space `E` has finite-dimensional direction
subspace `W = vectorSpan 𝕜 (⋃ i, F i)` and every finite subfamily of size at most
`Module.finrank 𝕜 W + 1` has nonempty intersection, then the entire family has nonempty
intersection. -/
theorem hellyTheorem_compactConvex_intersection [TopologicalSpace E] [T2Space E]
    {F : ι → Set E} [FiniteDimensional 𝕜 (vectorSpan 𝕜 (⋃ i, F i))]
    (hconv : ∀ i, Convex 𝕜 (F i)) (hcomp : ∀ i, IsCompact (F i))
    (hinter : ∀ I : Finset ι,
      I.card ≤ Module.finrank 𝕜 (vectorSpan 𝕜 (⋃ i, F i)) + 1 →
        (⋂ i ∈ I, F i).Nonempty) :
    (⋂ i, F i).Nonempty := by
  classical
  by_cases hι : IsEmpty ι
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ hι.elim i⟩
  · rw [not_isEmpty_iff] at hι
    obtain ⟨i₀⟩ := hι
    have hfin : ∀ t : Finset ι, ((F i₀) ∩ ⋂ i ∈ t, F i).Nonempty := by
      intro t
      let s := insert i₀ t
      have hle : vectorSpan 𝕜 (⋃ i ∈ s, F i) ≤ vectorSpan 𝕜 (⋃ i, F i) :=
        vectorSpan_mono 𝕜 (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion F i)
      have : FiniteDimensional 𝕜 ↥(vectorSpan 𝕜 (⋃ i ∈ s, F i)) :=
        FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      have hrank : Module.finrank 𝕜 (vectorSpan 𝕜 (⋃ i ∈ s, F i)) ≤
          Module.finrank 𝕜 (vectorSpan 𝕜 (⋃ i, F i)) :=
        Submodule.finrank_mono hle
      obtain ⟨x, hx⟩ := hellyTheorem_finiteConvex_intersection (F := F) (s := s)
        (fun i _ ↦ hconv i)
          (fun I _ hIcard ↦ hinter I (hIcard.trans (Nat.add_le_add_right hrank 1)))
      refine ⟨x, Set.mem_iInter₂.mp hx i₀ (Finset.mem_insert_self i₀ t),
        Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (Finset.mem_insert_of_mem hi)⟩
    have hne : (F i₀ ∩ ⋂ i, F i).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨t, ht⟩ := (hcomp i₀).elim_finite_subfamily_closed F (fun i ↦ (hcomp i).isClosed)
        (Set.disjoint_iff_inter_eq_empty.mpr hemp)
      obtain ⟨x, hx⟩ := hfin t
      exact Set.disjoint_left.mp ht hx.1 hx.2
    obtain ⟨x, -, hx⟩ := hne
    exact ⟨x, hx⟩

end HellyTheorems

section HellySharpness

/-- A concrete family of `d + 1` closed convex half-spaces in `Fin d → 𝕜`: the first `d` sets
require `0 ≤ x j` for `j : Fin d`, while the last set requires `∑ j, x j ≤ -1`. -/
def hellySharpnessFamily (𝕜 : Type*) [Ring 𝕜] [PartialOrder 𝕜] (d : ℕ) :
    Fin (d + 1) → Set (Fin d → 𝕜) :=
  Fin.lastCases {x : Fin d → 𝕜 | ∑ j : Fin d, x j ≤ -1}
    (fun j ↦ {x : Fin d → 𝕜 | 0 ≤ x j})

theorem hellySharpnessFamily_def (𝕜 : Type*) [Ring 𝕜] [PartialOrder 𝕜] (d : ℕ) :
    hellySharpnessFamily 𝕜 d =
      Fin.lastCases {x : Fin d → 𝕜 | ∑ j : Fin d, x j ≤ -1}
        (fun j ↦ {x : Fin d → 𝕜 | 0 ≤ x j}) := by
  unfold hellySharpnessFamily
  rfl

@[simp]
theorem hellySharpnessFamily_last (𝕜 : Type*) [Ring 𝕜] [PartialOrder 𝕜] (d : ℕ) :
    hellySharpnessFamily 𝕜 d (Fin.last d) = {x : Fin d → 𝕜 | ∑ j : Fin d, x j ≤ -1} := by
  unfold hellySharpnessFamily
  exact Fin.lastCases_last

@[simp]
theorem hellySharpnessFamily_castSucc (𝕜 : Type*) [Ring 𝕜] [PartialOrder 𝕜] {d : ℕ} (j : Fin d) :
    hellySharpnessFamily 𝕜 d (Fin.castSucc j) = {x : Fin d → 𝕜 | 0 ≤ x j} := by
  unfold hellySharpnessFamily
  exact Fin.lastCases_castSucc j

/-- Every member of `hellySharpnessFamily 𝕜 d` is convex. -/
theorem convex_hellySharpnessFamily {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (d : ℕ) (i : Fin (d + 1)) : Convex 𝕜 (hellySharpnessFamily 𝕜 d i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [hellySharpnessFamily_last]
    intro x hx y hy a b ha hb hab
    change ∑ j : Fin d, (a * x j + b * y j) ≤ -1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hx' : a * ∑ j : Fin d, x j ≤ a * (-1) := mul_le_mul_of_nonneg_left hx ha
    have hy' : b * ∑ j : Fin d, y j ≤ b * (-1) := mul_le_mul_of_nonneg_left hy hb
    calc a * ∑ j : Fin d, x j + b * ∑ j : Fin d, y j
        ≤ a * (-1) + b * (-1) := add_le_add hx' hy'
      _ = -(a + b) := by ring
      _ = -1 := by rw [hab]
  · rw [hellySharpnessFamily_castSucc]
    intro x hx y hy a b ha hb _
    change (0 : 𝕜) ≤ a * x j + b * y j
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- **Helly sharpness witness (all `d + 1` sets)**: the total intersection of
`hellySharpnessFamily 𝕜 d` is empty. -/
theorem iInter_hellySharpnessFamily_eq_empty {𝕜 : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (d : ℕ) :
    (⋂ i : Fin (d + 1), hellySharpnessFamily 𝕜 d i) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hnonneg : ∀ j : Fin d, 0 ≤ x j := fun j ↦ by
    have hxj := hx (Fin.castSucc j)
    rw [hellySharpnessFamily_castSucc] at hxj
    exact hxj
  have hsum_nn : (0 : 𝕜) ≤ ∑ j : Fin d, x j := Finset.sum_nonneg fun j _ ↦ hnonneg j
  have hsum_le : ∑ j : Fin d, x j ≤ -1 := by
    have hxl := hx (Fin.last d)
    rw [hellySharpnessFamily_last] at hxl
    exact hxl
  have h0_le : (0 : 𝕜) ≤ -1 := hsum_nn.trans hsum_le
  exact not_lt_of_ge h0_le (neg_lt_zero.mpr zero_lt_one)

/-- **Helly sharpness witness (every `d` sets intersect)**: every subfamily `I` of
`hellySharpnessFamily 𝕜 d` with `I.card ≤ d` has nonempty intersection. -/
theorem biInter_hellySharpnessFamily_nonempty_of_card_le {𝕜 : Type*}
    [Ring 𝕜] [PartialOrder 𝕜] (d : ℕ)
    {I : Finset (Fin (d + 1))} (hcard : I.card ≤ d) :
    (⋂ i ∈ I, hellySharpnessFamily 𝕜 d i).Nonempty := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show I.card < (Finset.univ : Finset (Fin (d + 1))).card by simp; omega)
  refine Fin.lastCases ?_ (fun j₀ hj₀ ↦ ?_) i₀ hi₀
  · intro hlast
    refine ⟨0, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    have hne : i ≠ Fin.last d := fun h ↦ hlast (h ▸ hi)
    refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) i hne
    simp
  · let x : Fin d → 𝕜 := Pi.single j₀ (-1 : 𝕜)
    refine ⟨x, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    have hne : i ≠ Fin.castSucc j₀ := fun h ↦ hj₀ (h ▸ hi)
    refine Fin.lastCases ?_ (fun j hj ↦ ?_) i hne
    · intro _
      rw [hellySharpnessFamily_last]
      change ∑ j : Fin d, x j ≤ -1
      simp [x]
    · rw [hellySharpnessFamily_castSucc]
      have hjj₀ : j ≠ j₀ := fun h ↦ hj (congrArg Fin.castSucc h)
      change (0 : 𝕜) ≤ x j
      simp [x, Pi.single_eq_of_ne hjj₀]

end HellySharpness

/-! ## Section 4: Kirchberger's Separation Theorem -/

section KirchbergerDefs

/-- Two subsets `P` and `Q` of a real vector space `E` are **strictly hyperplane-separable** if
there exist a real linear functional `φ : E →ₗ[ℝ] ℝ` and a scalar `c : ℝ` such that `φ p < c`
for all `p ∈ P` and `c < φ q` for all `q ∈ Q`. -/
def IsStrictlyHyperplaneSeparable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P Q : Set E) : Prop :=
  ∃ (φ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ p ∈ P, φ p < c) ∧ (∀ q ∈ Q, c < φ q)

theorem isStrictlyHyperplaneSeparable_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P Q : Set E) :
    IsStrictlyHyperplaneSeparable P Q =
      (∃ (φ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ p ∈ P, φ p < c) ∧ (∀ q ∈ Q, c < φ q)) := by
  unfold IsStrictlyHyperplaneSeparable
  rfl

theorem isStrictlyHyperplaneSeparable_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : Set E} :
    IsStrictlyHyperplaneSeparable P Q ↔
      ∃ (φ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ p ∈ P, φ p < c) ∧ (∀ q ∈ Q, c < φ q) := by
  unfold IsStrictlyHyperplaneSeparable
  exact Iff.rfl

theorem IsStrictlyHyperplaneSeparable.symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : Set E} (h : IsStrictlyHyperplaneSeparable P Q) :
    IsStrictlyHyperplaneSeparable Q P := by
  obtain ⟨φ, c, hP, hQ⟩ := h
  refine ⟨-φ, -c, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using hQ q hq
  · simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using hP p hp

theorem isStrictlyHyperplaneSeparable_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : Set E} :
    IsStrictlyHyperplaneSeparable P Q ↔ IsStrictlyHyperplaneSeparable Q P :=
  ⟨IsStrictlyHyperplaneSeparable.symm, IsStrictlyHyperplaneSeparable.symm⟩

theorem IsStrictlyHyperplaneSeparable.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P P' Q Q' : Set E} (hP : P' ⊆ P) (hQ : Q' ⊆ Q) (h : IsStrictlyHyperplaneSeparable P Q) :
    IsStrictlyHyperplaneSeparable P' Q' := by
  obtain ⟨φ, c, hPc, hcQ⟩ := h
  exact ⟨φ, c, fun p hp ↦ hPc p (hP hp), fun q hq ↦ hcQ q (hQ hq)⟩

@[simp]
theorem isStrictlyHyperplaneSeparable_empty_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Set E) : IsStrictlyHyperplaneSeparable (∅ : Set E) Q :=
  ⟨0, -1, fun _ h ↦ False.elim h, fun _ _ ↦ by norm_num⟩

@[simp]
theorem isStrictlyHyperplaneSeparable_empty_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Set E) : IsStrictlyHyperplaneSeparable P (∅ : Set E) :=
  (isStrictlyHyperplaneSeparable_empty_left P).symm

theorem IsStrictlyHyperplaneSeparable.map_linearEquiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {P Q : Set E} (e : E ≃ₗ[ℝ] F) (h : IsStrictlyHyperplaneSeparable P Q) :
    IsStrictlyHyperplaneSeparable (e '' P) (e '' Q) := by
  obtain ⟨φ, c, hP, hQ⟩ := h
  refine ⟨φ.comp e.symm.toLinearMap, c, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply] using hP p hp
  · rintro _ ⟨q, hq, rfl⟩
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply] using hQ q hq

@[simp]
theorem isStrictlyHyperplaneSeparable_map_linearEquiv_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {P Q : Set E} (e : E ≃ₗ[ℝ] F) :
    IsStrictlyHyperplaneSeparable (e '' P) (e '' Q) ↔ IsStrictlyHyperplaneSeparable P Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have hP : e.symm '' (e '' P) = P := by
    ext x
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ (e.symm_apply_apply y ▸ hyx) ▸ hy,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  have hQ : e.symm '' (e '' Q) = Q := by
    ext x
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ (e.symm_apply_apply y ▸ hyx) ▸ hy,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  simpa only [hP, hQ] using h.map_linearEquiv e.symm

/-- Strictly hyperplane-separable sets have disjoint convex hulls. -/
theorem IsStrictlyHyperplaneSeparable.disjoint_convexHull {E : Type*}
    [AddCommGroup E] [Module ℝ E] {P Q : Set E} (h : IsStrictlyHyperplaneSeparable P Q) :
    Disjoint (convexHull ℝ P) (convexHull ℝ Q) := by
  obtain ⟨φ, c, hP, hQ⟩ := h
  rw [Set.disjoint_left]
  intro x hxP hxQ
  have hP_sub : P ⊆ φ ⁻¹' Set.Iio c := fun p hp ↦ Set.mem_preimage.mpr (Set.mem_Iio.mpr (hP p hp))
  have hQ_sub : Q ⊆ φ ⁻¹' Set.Ioi c := fun q hq ↦ Set.mem_preimage.mpr (Set.mem_Ioi.mpr (hQ q hq))
  have hlt : φ x < c :=
    Set.mem_Iio.mp <| Set.mem_preimage.mp <|
      convexHull_min hP_sub ((convex_Iio c).linear_preimage φ) hxP
  have hgt : c < φ x :=
    Set.mem_Ioi.mp <| Set.mem_preimage.mp <|
      convexHull_min hQ_sub ((convex_Ioi c).linear_preimage φ) hxQ
  linarith

end KirchbergerDefs

section KirchbergerTheorems

/-- For finite subsets `P, Q` of a finite-dimensional real vector space `E`, strict hyperplane
separation is equivalent to disjointness of convex hulls. -/
theorem isStrictlyHyperplaneSeparable_finset_iff_disjoint_convexHull {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (P Q : Finset E) :
    IsStrictlyHyperplaneSeparable (P : Set E) (Q : Set E) ↔
      Disjoint (convexHull ℝ (P : Set E)) (convexHull ℝ (Q : Set E)) := by
  refine ⟨IsStrictlyHyperplaneSeparable.disjoint_convexHull, fun hdisj ↦ ?_⟩
  let d := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  let P' : Set (EuclideanSpace ℝ (Fin d)) := e '' (P : Set E)
  let Q' : Set (EuclideanSpace ℝ (Fin d)) := e '' (Q : Set E)
  have hP'_comp : IsCompact (convexHull ℝ P') := (P.finite_toSet.image e).isCompact_convexHull ℝ
  have hQ'_comp : IsCompact (convexHull ℝ Q') := (Q.finite_toSet.image e).isCompact_convexHull ℝ
  have hdisj' : Disjoint (convexHull ℝ P') (convexHull ℝ Q') := by
    rw [Set.disjoint_left]
    intro y hyP hyQ
    have hyP' : y ∈ e.toLinearMap '' convexHull ℝ (P : Set E) := by
      rwa [LinearMap.image_convexHull]
    have hyQ' : y ∈ e.toLinearMap '' convexHull ℝ (Q : Set E) := by
      rwa [LinearMap.image_convexHull]
    obtain ⟨x₁, hx₁, rfl⟩ := hyP'
    obtain ⟨x₂, hx₂, hxeq⟩ := hyQ'
    have hx12 : x₁ = x₂ := e.injective hxeq.symm
    exact Set.disjoint_left.mp hdisj hx₁ (hx12 ▸ hx₂)
  obtain ⟨f, u, v, hPu, huv, hvQ⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ P') hP'_comp (convex_convexHull ℝ Q') hQ'_comp.isClosed hdisj'
  refine ⟨f.toLinearMap.comp e.toLinearMap, (u + v) / 2, ?_, ?_⟩
  · intro p hp
    have hfp : f (e p) < u := hPu (e p) (subset_convexHull ℝ P' ⟨p, hp, rfl⟩)
    change f (e p) < (u + v) / 2
    linarith
  · intro q hq
    have hfq : v < f (e q) := hvQ (e q) (subset_convexHull ℝ Q' ⟨q, hq, rfl⟩)
    change (u + v) / 2 < f (e q)
    linarith

/-- **Kirchberger's separation theorem**: two finite sets `P, Q` in a finite-dimensional real
vector space `E` are strictly hyperplane-separable if and only if every pair of subsets
`P₀ ⊆ P`, `Q₀ ⊆ Q` with `P₀.card + Q₀.card ≤ Module.finrank ℝ E + 2` is strictly
hyperplane-separable. -/
theorem kirchberger_linearSeparation_dAddTwo {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (P Q : Finset E) :
    IsStrictlyHyperplaneSeparable (P : Set E) (Q : Set E) ↔
      ∀ P₀ ⊆ P, ∀ Q₀ ⊆ Q, P₀.card + Q₀.card ≤ Module.finrank ℝ E + 2 →
        IsStrictlyHyperplaneSeparable (P₀ : Set E) (Q₀ : Set E) := by
  refine ⟨fun h P₀ hP₀ Q₀ hQ₀ _ ↦
      h.mono (Finset.coe_subset.mpr hP₀) (Finset.coe_subset.mpr hQ₀),
    fun hlocal ↦ ?_⟩
  rw [isStrictlyHyperplaneSeparable_finset_iff_disjoint_convexHull,
    Convex.kirchberger_disjoint_convexHull]
  intro P₀ Q₀ hP₀ hQ₀ hcard
  exact (hlocal P₀ (Finset.coe_subset.mp hP₀) Q₀
    (Finset.coe_subset.mp hQ₀) hcard).disjoint_convexHull

end KirchbergerTheorems

section KirchbergerWitnesses

/-- Concrete planar positive separation witness in `Fin 2 → ℝ`: the vertical segment endpoints
`{(0, 0), (0, 1)}` and `{(2, 0), (2, 1)}` are strictly separated by `x ↦ x 0` at `c = 1`. -/
theorem isStrictlyHyperplaneSeparable_planar_witness :
    IsStrictlyHyperplaneSeparable
      ({(0 : Fin 2 → ℝ), Pi.single 1 (1 : ℝ)} : Set (Fin 2 → ℝ))
      ({Pi.single 0 (2 : ℝ), fun _ ↦ (2 : ℝ)} : Set (Fin 2 → ℝ)) := by
  refine ⟨LinearMap.proj (R := ℝ) (0 : Fin 2), 1, ?_, ?_⟩
  · rintro p (rfl | rfl) <;> simp
  · rintro q (rfl | rfl) <;> norm_num

/-- Three triangle vertices `(0, 0), (3, 0), (0, 3)` in `Fin 2 → ℝ` for the planar Kirchberger
sharpness witness. -/
noncomputable def kirchbergerPlanarTriangle : Finset (Fin 2 → ℝ) :=
  {![(0 : ℝ), 0], ![(3 : ℝ), 0], ![(0 : ℝ), 3]}

/-- The interior centroid `(1, 1)` of `kirchbergerPlanarTriangle` in `Fin 2 → ℝ`. -/
noncomputable def kirchbergerPlanarCenter : Finset (Fin 2 → ℝ) :=
  {![(1 : ℝ), 1]}

theorem kirchbergerPlanarTriangle_def :
    (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ)) =
      {(0 : Fin 2 → ℝ), Pi.single 0 (3 : ℝ), Pi.single 1 (3 : ℝ)} := by
  have h0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext i; fin_cases i <;> rfl
  have h1 : ![(3 : ℝ), 0] = Pi.single 0 (3 : ℝ) := by ext i; fin_cases i <;> simp
  have h2 : ![(0 : ℝ), 3] = Pi.single 1 (3 : ℝ) := by ext i; fin_cases i <;> simp
  simp [kirchbergerPlanarTriangle, h0, h1, h2]

theorem kirchbergerPlanarCenter_def :
    (kirchbergerPlanarCenter : Set (Fin 2 → ℝ)) = {fun _ : Fin 2 ↦ (1 : ℝ)} := by
  have h1 : ![(1 : ℝ), 1] = fun _ : Fin 2 ↦ (1 : ℝ) := by ext i; fin_cases i <;> rfl
  simp [kirchbergerPlanarCenter, h1]

/-- **Kirchberger sharpness witness in `ℝ²`**: the 3 triangle vertices `P = {(0,0), (3,0), (0,3)}`
and the interior point `Q = {(1,1)}` satisfy `|P| + |Q| = 4 = finrank ℝ (Fin 2 → ℝ) + 2`, are NOT
strictly hyperplane-separable, yet every pair of subsets `P₀ ⊆ P`, `Q₀ ⊆ Q` with
`P₀.card + Q₀.card ≤ 3` is strictly hyperplane-separable. -/
theorem kirchberger_planar_sharpness_witness :
    kirchbergerPlanarTriangle.card + kirchbergerPlanarCenter.card = 4 ∧
    ¬ IsStrictlyHyperplaneSeparable (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ))
        (kirchbergerPlanarCenter : Set (Fin 2 → ℝ)) ∧
    ∀ P₀ ⊆ kirchbergerPlanarTriangle, ∀ Q₀ ⊆ kirchbergerPlanarCenter,
      P₀.card + Q₀.card ≤ 3 →
      IsStrictlyHyperplaneSeparable (P₀ : Set (Fin 2 → ℝ)) (Q₀ : Set (Fin 2 → ℝ)) := by
  let v0 : Fin 2 → ℝ := ![(0 : ℝ), 0]
  let v1 : Fin 2 → ℝ := ![(3 : ℝ), 0]
  let v2 : Fin 2 → ℝ := ![(0 : ℝ), 3]
  let vc : Fin 2 → ℝ := ![(1 : ℝ), 1]
  have h01 : v0 ≠ v1 := fun h ↦ by
    have := congrFun h 0; norm_num [v0, v1] at this
  have h02 : v0 ≠ v2 := fun h ↦ by
    have := congrFun h 1; norm_num [v0, v2] at this
  have h12 : v1 ≠ v2 := fun h ↦ by
    have := congrFun h 0; norm_num [v1, v2] at this
  have hP_card : kirchbergerPlanarTriangle.card = 3 := by
    change ({v0, v1, v2} : Finset (Fin 2 → ℝ)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hQ_card : kirchbergerPlanarCenter.card = 1 := Finset.card_singleton _
  refine ⟨by omega, ?_, ?_⟩
  · intro hsep
    have hdisj := hsep.disjoint_convexHull
    have hvc_Q : vc ∈ convexHull ℝ (kirchbergerPlanarCenter : Set (Fin 2 → ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self vc))
    have hvc_P : vc ∈ convexHull ℝ (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ)) := by
      have hv0 : v0 ∈ convexHull ℝ (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp [kirchbergerPlanarTriangle, v0]))
      have hv1 : v1 ∈ convexHull ℝ (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp [kirchbergerPlanarTriangle, v1]))
      have hv2 : v2 ∈ convexHull ℝ (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp [kirchbergerPlanarTriangle, v2]))
      have hmid12 : ((1 / 2 : ℝ) • v1 + (1 / 2 : ℝ) • v2) ∈
          convexHull ℝ (kirchbergerPlanarTriangle : Set (Fin 2 → ℝ)) :=
        convex_convexHull ℝ _ hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
      have hcomb :
          ((1 / 3 : ℝ) • v0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • v1 + (1 / 2 : ℝ) • v2)) = vc := by
        ext i; fin_cases i <;> norm_num [v0, v1, v2, vc]
      rw [← hcomb]
      exact convex_convexHull ℝ _ hv0 hmid12 (by norm_num) (by norm_num) (by norm_num)
    exact Set.disjoint_left.mp hdisj hvc_P hvc_Q
  · intro P₀ hP₀ Q₀ hQ₀ hcard
    by_cases hQ_empty : Q₀ = ∅
    · subst hQ_empty
      simp
    · have hQ_eq : Q₀ = {vc} := by
        rcases Finset.subset_singleton_iff.mp hQ₀ with h | h
        · exact absurd h hQ_empty
        · exact h
      have hP₀_lt : P₀.card < kirchbergerPlanarTriangle.card := by
        have hQ1 : Q₀.card = 1 := by simp [hQ_eq]
        omega
      have hnot_all : ¬ (v0 ∈ P₀ ∧ v1 ∈ P₀ ∧ v2 ∈ P₀) := by
        rintro ⟨hv0, hv1, hv2⟩
        have hsub : kirchbergerPlanarTriangle ⊆ P₀ := by
          intro x hx
          simp only [kirchbergerPlanarTriangle, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hv0
          · exact hv1
          · exact hv2
        exact hP₀_lt.not_ge (Finset.card_le_card hsub)
      by_cases hv0 : v0 ∈ P₀
      · by_cases hv1 : v1 ∈ P₀
        · have hv2 : v2 ∉ P₀ := fun h ↦ hnot_all ⟨hv0, hv1, h⟩
          refine ⟨LinearMap.proj (R := ℝ) (1 : Fin 2), 1 / 2, ?_, ?_⟩
          · intro p hp
            have hp' := hP₀ hp
            simp only [kirchbergerPlanarTriangle, Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases hp' with rfl | rfl | rfl
            · norm_num [v0]
            · norm_num [v1]
            · exact absurd hp hv2
          · intro q hq
            have hqc : q = vc := by simpa [hQ_eq] using hq
            subst hqc
            norm_num [vc]
        · refine ⟨LinearMap.proj (R := ℝ) (0 : Fin 2), 1 / 2, ?_, ?_⟩
          · intro p hp
            have hp' := hP₀ hp
            simp only [kirchbergerPlanarTriangle, Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases hp' with rfl | rfl | rfl
            · norm_num [v0]
            · exact absurd hp hv1
            · norm_num [v2]
          · intro q hq
            have hqc : q = vc := by simpa [hQ_eq] using hq
            subst hqc
            norm_num [vc]
      · let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
          -(LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
        refine ⟨φ, -(5 / 2 : ℝ), ?_, ?_⟩
        · intro p hp
          have hp' := hP₀ hp
          simp only [kirchbergerPlanarTriangle, Finset.mem_insert, Finset.mem_singleton] at hp'
          rcases hp' with rfl | rfl | rfl
          · exact absurd hp hv0
          · norm_num [φ, v1]
          · norm_num [φ, v2]
        · intro q hq
          have hqc : q = vc := by simpa [hQ_eq] using hq
          subst hqc
          norm_num [φ, vc]

end KirchbergerWitnesses

end LinearAlgebra.RadonPluckerIngleton
