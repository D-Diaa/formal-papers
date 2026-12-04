module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Relative Interiors of Simplices and Simplicial Complex Partitions

This module defines the algebraic relative interior `Geometry.simplexRelint` of a finite set of
vertices in a module over a linearly ordered ring `𝕜` as the set of strictly positive convex
combinations of its elements, and develops the resulting canonical decomposition of an affine
independent simplex and of any geometric simplicial complex `Geometry.SimplicialComplex 𝕜 E`.

## Main declarations

- `Geometry.simplexRelint`, `Geometry.simplexRelint_def`, `Geometry.mem_simplexRelint_iff`,
  `Geometry.simplexRelint_empty`, `Geometry.simplexRelint_singleton`,
  `Geometry.convex_simplexRelint`, `Geometry.barycentric_weights_eq_on`.
- `Geometry.simplexRelint_subset_convexHull`, `Geometry.centroid_mem_simplexRelint`,
  `Geometry.simplexRelint_nonempty_iff`,
  `Geometry.existsUnique_subset_mem_simplexRelint`,
  `Geometry.convexHull_eq_biUnion_simplexRelint`,
  `Geometry.disjoint_simplexRelint_of_ne`.
- `Geometry.SimplicialComplex.existsUnique_face_mem_simplexRelint`,
  `Geometry.SimplicialComplex.simplicialPartition`,
  `Geometry.SimplicialComplex.simplicialPartition_def`,
  `Geometry.SimplicialComplex.mem_simplicialPartition_iff`,
  `Geometry.SimplicialComplex.sUnion_simplicialPartition_eq_space`,
  `Geometry.SimplicialComplex.pairwiseDisjoint_simplicialPartition`,
  `Geometry.SimplicialComplex.disjoint_simplexRelint_of_ne`.
- `Geometry.segment_mem_simplexRelint`, `Geometry.closure_simplexRelint_eq_convexHull`,
  `Geometry.SimplicialComplex.face_subset_iff_simplexRelint_subset_closure`,
  `Geometry.SimplicialComplex.face_subset_iff_simplexRelint_inter_closure_nonempty`.
- `Geometry.triangleSimplicialComplex_partition_witness`: non-degenerate witness on a 2-simplex
  in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Finset Set Filter Topology

namespace Geometry

section OrderedRing

variable {𝕜 : Type*} {E : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

variable (𝕜) in
/-- The algebraic relative interior (open simplex) of a finite vertex set `s`, consisting of all
strictly positive convex combinations of elements of `s`. -/
@[expose] def simplexRelint (s : Finset E) : Set E :=
  {x : E | ∃ w : E → 𝕜, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}

omit [IsStrictOrderedRing 𝕜] in
theorem simplexRelint_def (s : Finset E) :
    simplexRelint 𝕜 s =
      {x : E | ∃ w : E → 𝕜, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x} :=
  rfl

omit [IsStrictOrderedRing 𝕜] in
@[simp]
theorem mem_simplexRelint_iff {s : Finset E} {x : E} :
    x ∈ simplexRelint 𝕜 s ↔
      ∃ w : E → 𝕜, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x :=
  Iff.rfl

variable (𝕜) in
@[simp]
theorem simplexRelint_empty : simplexRelint 𝕜 (∅ : Finset E) = ∅ := by
  ext x
  simp

variable (𝕜) in
@[simp]
theorem simplexRelint_singleton (v : E) : simplexRelint 𝕜 ({v} : Finset E) = {v} := by
  ext x
  simp only [mem_simplexRelint_iff, Finset.mem_singleton, forall_eq, Finset.sum_singleton,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, -, hw1, rfl⟩
    rw [hw1, one_smul]
  · rintro rfl
    exact ⟨fun _ => 1, zero_lt_one, rfl, one_smul 𝕜 x⟩

variable (𝕜) in
theorem convex_simplexRelint (s : Finset E) : Convex 𝕜 (simplexRelint 𝕜 s) := by
  rintro x ⟨wx, hwx0, hwx1, rfl⟩ y ⟨wy, hwy0, hwy1, rfl⟩ a b ha hb hab
  refine ⟨fun v => a * wx v + b * wy v, fun v hv => ?_, ?_, ?_⟩
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by simpa [ha0] using hab
      simpa [ha0, hb1] using hwy0 v hv
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hwx0 v hv))
        (mul_nonneg hb (hwy0 v hv).le)
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwx1, hwy1, mul_one, hab]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Uniqueness of barycentric coordinates on an affine independent finite vertex set `s`. -/
theorem barycentric_weights_eq_on {s : Finset E}
    (hind : AffineIndependent 𝕜 ((↑) : s → E)) {w₁ w₂ : E → 𝕜}
    (hsum₁ : ∑ v ∈ s, w₁ v = 1) (hsum₂ : ∑ v ∈ s, w₂ v = 1)
    (heq : ∑ v ∈ s, w₁ v • v = ∑ v ∈ s, w₂ v • v) :
    ∀ v ∈ s, w₁ v = w₂ v := by
  have hd_sum : ∑ v ∈ s, (w₁ v - w₂ v) = 0 := by
    rw [Finset.sum_sub_distrib, hsum₁, hsum₂, sub_self]
  have hd_lin : ∑ v ∈ s, (w₁ v - w₂ v) • v = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
  have hzero := hind.eq_zero_of_sum_eq_zero_subtype hd_sum hd_lin
  intro v hv
  exact sub_eq_zero.mp (hzero v hv)

end OrderedRing

section OrderedField

variable {𝕜 : Type*} {E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

variable (𝕜) in
theorem simplexRelint_subset_convexHull (s : Finset E) :
    simplexRelint 𝕜 s ⊆ convexHull 𝕜 (s : Set E) := by
  rintro x ⟨w, hw0, hw1, rfl⟩
  exact (convex_convexHull 𝕜 (s : Set E)).sum_mem
    (fun v hv => (hw0 v hv).le) hw1 (fun v hv => subset_convexHull 𝕜 (s : Set E) hv)

variable (𝕜) in
/-- The centroid of a nonempty finite vertex set lies in its algebraic relative interior. -/
theorem centroid_mem_simplexRelint {s : Finset E} (hs : s.Nonempty) :
    s.centroid 𝕜 id ∈ simplexRelint 𝕜 s := by
  refine ⟨s.centroidWeights 𝕜, fun v _ => ?_, s.sum_centroidWeights_eq_one_of_nonempty 𝕜 hs, ?_⟩
  · simp only [Finset.centroidWeights_apply, inv_pos, Nat.cast_pos]
    exact hs.card_pos
  · rw [s.centroid_eq_centerMass hs id,
      s.centerMass_eq_of_sum_1 id (s.sum_centroidWeights_eq_one_of_nonempty 𝕜 hs)]
    rfl

variable (𝕜) in
@[simp]
theorem simplexRelint_nonempty_iff {s : Finset E} :
    (simplexRelint 𝕜 s).Nonempty ↔ s.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hs => ⟨s.centroid 𝕜 id, centroid_mem_simplexRelint 𝕜 hs⟩⟩
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  simp at hx

/-- Every point in the convex hull of an affine independent finite set `s` lies in the relative
interior of a unique subset `t ⊆ s`. -/
theorem existsUnique_subset_mem_simplexRelint {s : Finset E}
    (hind : AffineIndependent 𝕜 ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull 𝕜 (s : Set E)) :
    ∃! t : Finset E, t ⊆ s ∧ x ∈ simplexRelint 𝕜 t := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  let t₀ : Finset E := {v ∈ s | 0 < w v}
  have ht₀_sub : t₀ ⊆ s := Finset.filter_subset _ _
  have hw_zero_off : ∀ v ∈ s, v ∉ t₀ → w v = 0 := by
    intro v hvs hvt
    have hnotpos : ¬0 < w v := by
      simpa [t₀, hvs] using hvt
    exact le_antisymm (not_lt.mp hnotpos) (hw0 v hvs)
  have ht₀_mem : x ∈ simplexRelint 𝕜 t₀ := by
    refine ⟨w, fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
    · rw [Finset.sum_subset ht₀_sub hw_zero_off, hw1]
    · rw [Finset.sum_subset ht₀_sub (fun v hvs hvt => by rw [hw_zero_off v hvs hvt, zero_smul]),
        hwx]
  refine ⟨t₀, ⟨ht₀_sub, ht₀_mem⟩, ?_⟩
  rintro t ⟨hts, w', hw'0, hw'1, hw'x⟩
  let wExt : E → 𝕜 := fun v => if v ∈ t then w' v else 0
  have hExt_sum : ∑ v ∈ s, wExt v = 1 := by
    rw [← Finset.sum_subset hts (fun v _ hvt => by simp [wExt, hvt])]
    simpa [wExt] using hw'1
  have hExt_lin : ∑ v ∈ s, wExt v • v = x := by
    rw [← Finset.sum_subset hts (fun v _ hvt => by simp [wExt, hvt])]
    simpa [wExt] using hw'x
  have hagree := barycentric_weights_eq_on hind hExt_sum hw1 (hExt_lin.trans hwx.symm)
  ext v
  simp only [t₀, Finset.mem_filter]
  refine ⟨fun hvt => ⟨hts hvt, ?_⟩, fun ⟨hvs, hwv⟩ => ?_⟩
  · have h1 := hagree v (hts hvt)
    have h2 : wExt v = w' v := by simp [wExt, hvt]
    rw [← h1, h2]
    exact hw'0 v hvt
  · by_contra hvt
    have h1 := hagree v hvs
    simp only [wExt, hvt, ↓reduceIte] at h1
    exact hwv.ne h1

/-- An affine independent simplex is the disjoint union of the relative interiors of its nonempty
faces. -/
theorem convexHull_eq_biUnion_simplexRelint {s : Finset E}
    (hind : AffineIndependent 𝕜 ((↑) : s → E)) :
    convexHull 𝕜 (s : Set E) =
      ⋃ (t : Finset E) (_ : t ⊆ s) (_ : t.Nonempty), simplexRelint 𝕜 t := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨t, ⟨hts, hxt⟩, -⟩ := existsUnique_subset_mem_simplexRelint hind hx
    have ht_ne : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp at hxt
    exact ⟨t, hts, ht_ne, hxt⟩
  · rintro ⟨t, hts, -, hxt⟩
    exact convexHull_mono (Finset.coe_subset.mpr hts) (simplexRelint_subset_convexHull 𝕜 t hxt)

/-- Distinct faces of an affine independent simplex have disjoint relative interiors. -/
theorem disjoint_simplexRelint_of_ne {s t₁ t₂ : Finset E}
    (hind : AffineIndependent 𝕜 ((↑) : s → E)) (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s) (hne : t₁ ≠ t₂) :
    Disjoint (simplexRelint 𝕜 t₁) (simplexRelint 𝕜 t₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hxs : x ∈ convexHull 𝕜 (s : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr ht₁) (simplexRelint_subset_convexHull 𝕜 t₁ hx₁)
  exact hne ((existsUnique_subset_mem_simplexRelint hind hxs).unique ⟨ht₁, hx₁⟩ ⟨ht₂, hx₂⟩)

namespace SimplicialComplex

/-- Every point in the underlying space of a simplicial complex lies in the relative interior of a
unique face. -/
theorem existsUnique_face_mem_simplexRelint (K : SimplicialComplex 𝕜 E) {x : E}
    (hx : x ∈ K.space) :
    ∃! s : Finset E, s ∈ K.faces ∧ x ∈ simplexRelint 𝕜 s := by
  classical
  obtain ⟨s₀, hs₀, hxs₀⟩ := K.mem_space_iff.mp hx
  obtain ⟨s, ⟨hss₀, hxs⟩, -⟩ := existsUnique_subset_mem_simplexRelint (K.indep hs₀) hxs₀
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hxs
  refine ⟨s, ⟨K.down_closed hs₀ hss₀ hs_ne, hxs⟩, ?_⟩
  rintro t ⟨ht, hxt⟩
  have hxs_hull : x ∈ convexHull 𝕜 (s : Set E) := simplexRelint_subset_convexHull 𝕜 s hxs
  have hxt_hull : x ∈ convexHull 𝕜 (t : Set E) := simplexRelint_subset_convexHull 𝕜 t hxt
  have hx_inter : x ∈ convexHull 𝕜 ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull (K.down_closed hs₀ hss₀ hs_ne) ht]
    exact ⟨hxs_hull, hxt_hull⟩
  have hind_inter : AffineIndependent 𝕜 ((↑) : (s ∩ t : Finset E) → E) :=
    (K.indep (K.down_closed hs₀ hss₀ hs_ne)).comp_embedding
      ⟨fun v => ⟨v.1, Finset.inter_subset_left v.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  obtain ⟨u, ⟨hu_inter, hxu⟩, -⟩ := existsUnique_subset_mem_simplexRelint hind_inter hx_inter
  have hus : u = s :=
    (existsUnique_subset_mem_simplexRelint (K.indep (K.down_closed hs₀ hss₀ hs_ne)) hxs_hull).unique
      ⟨Finset.Subset.trans hu_inter Finset.inter_subset_left, hxu⟩ ⟨Finset.Subset.refl s, hxs⟩
  have hut : u = t :=
    (existsUnique_subset_mem_simplexRelint (K.indep ht) hxt_hull).unique
      ⟨Finset.Subset.trans hu_inter Finset.inter_subset_right, hxu⟩ ⟨Finset.Subset.refl t, hxt⟩
  exact hut.symm.trans hus

/-- The canonical partition of `K.space` into the relative interiors of the faces of `K`. -/
@[expose] def simplicialPartition (K : SimplicialComplex 𝕜 E) : Set (Set E) :=
  (fun s => simplexRelint 𝕜 s) '' K.faces

omit [IsStrictOrderedRing 𝕜] in
theorem simplicialPartition_def (K : SimplicialComplex 𝕜 E) :
    K.simplicialPartition = (fun s => simplexRelint 𝕜 s) '' K.faces :=
  rfl

omit [IsStrictOrderedRing 𝕜] in
@[simp]
theorem mem_simplicialPartition_iff (K : SimplicialComplex 𝕜 E) {U : Set E} :
    U ∈ K.simplicialPartition ↔ ∃ s ∈ K.faces, simplexRelint 𝕜 s = U :=
  Iff.rfl

@[simp]
theorem sUnion_simplicialPartition_eq_space (K : SimplicialComplex 𝕜 E) :
    ⋃₀ K.simplicialPartition = K.space := by
  ext x
  simp only [Set.mem_sUnion, mem_simplicialPartition_iff, exists_exists_and_eq_and]
  refine ⟨fun ⟨s, hs, hxs⟩ =>
    K.convexHull_subset_space hs (simplexRelint_subset_convexHull 𝕜 s hxs), fun hx => ?_⟩
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := K.existsUnique_face_mem_simplexRelint hx
  exact ⟨s, hs, hxs⟩

theorem disjoint_simplexRelint_of_ne (K : SimplicialComplex 𝕜 E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) :
    Disjoint (simplexRelint 𝕜 s) (simplexRelint 𝕜 t) := by
  rw [Set.disjoint_left]
  intro x hxs hxt
  have hx : x ∈ K.space := K.convexHull_subset_space hs (simplexRelint_subset_convexHull 𝕜 s hxs)
  exact hne ((K.existsUnique_face_mem_simplexRelint hx).unique ⟨hs, hxs⟩ ⟨ht, hxt⟩)

theorem pairwiseDisjoint_simplicialPartition (K : SimplicialComplex 𝕜 E) :
    K.simplicialPartition.PairwiseDisjoint id := by
  rintro U ⟨s, hs, rfl⟩ V ⟨t, ht, rfl⟩ hne
  exact K.disjoint_simplexRelint_of_ne hs ht (fun hst => hne (congrArg (simplexRelint 𝕜) hst))

end SimplicialComplex

end OrderedField

section RealNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half-open line segments joining a point in `simplexRelint ℝ s` to a point in
`convexHull ℝ (s : Set E)` remain in `simplexRelint ℝ s`. -/
theorem segment_mem_simplexRelint {s : Finset E} {x y : E}
    (hx : x ∈ simplexRelint ℝ s) (hy : y ∈ convexHull ℝ (s : Set E))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ simplexRelint ℝ s := by
  obtain ⟨wx, hwx0, hwx1, rfl⟩ := hx
  obtain ⟨wy, hwy0, hwy1, rfl⟩ := Finset.mem_convexHull'.mp hy
  refine ⟨fun v => (1 - t) * wx v + t * wy v, fun v hv => ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) (hwx0 v hv))
      (mul_nonneg ht0 (hwy0 v hv))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwx1, hwy1, mul_one, sub_add_cancel]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- The topological closure of the relative interior of a simplex equals its convex hull. -/
theorem closure_simplexRelint_eq_convexHull (s : Finset E) :
    closure (simplexRelint ℝ s) = convexHull ℝ (s : Set E) := by
  refine Subset.antisymm
    (closure_minimal (simplexRelint_subset_convexHull ℝ s) (s.finite_toSet.isClosed_convexHull ℝ))
    (fun y hy => ?_)
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hy
  let x := s.centroid ℝ id
  have hx : x ∈ simplexRelint ℝ s := centroid_mem_simplexRelint ℝ hs
  let f : ℝ → E := fun t => (1 - t) • x + t • y
  have hf_cont : Continuous f := by fun_prop
  have hf_mem : ∀ᶠ t in 𝓝[<] (1 : ℝ), f t ∈ simplexRelint ℝ s := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    exact segment_mem_simplexRelint hx hy ht.1.le ht.2
  have hf_tendsto : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) :=
    hf_cont.continuousWithinAt.tendsto
  have h1 : f 1 ∈ closure (simplexRelint ℝ s) := mem_closure_of_tendsto hf_tendsto hf_mem
  simpa [f] using h1

namespace SimplicialComplex

/-- In a real simplicial complex, face containment is equivalent to containment of the relative
interior of the smaller face inside the closure of the relative interior of the larger face. -/
theorem face_subset_iff_simplexRelint_subset_closure (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    s ⊆ t ↔ simplexRelint ℝ s ⊆ closure (simplexRelint ℝ t) := by
  refine ⟨fun hst => ?_, fun hsub => ?_⟩
  · rw [closure_simplexRelint_eq_convexHull]
    exact (simplexRelint_subset_convexHull ℝ s).trans (convexHull_mono (Finset.coe_subset.mpr hst))
  · rw [closure_simplexRelint_eq_convexHull] at hsub
    have hcl : closure (simplexRelint ℝ s) ⊆ convexHull ℝ (t : Set E) :=
      closure_minimal hsub (t.finite_toSet.isClosed_convexHull ℝ)
    rw [closure_simplexRelint_eq_convexHull] at hcl
    exact (K.face_subset_face_iff hs ht).mp hcl

/-- In a real simplicial complex, face containment is equivalent to nonempty intersection of the
relative interior of `s` with the closure of the relative interior of `t`. -/
theorem face_subset_iff_simplexRelint_inter_closure_nonempty (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    s ⊆ t ↔ (simplexRelint ℝ s ∩ closure (simplexRelint ℝ t)).Nonempty := by
  refine ⟨fun hst => ?_, fun ⟨x, hxs, hxt⟩ => ?_⟩
  · have hsub := (K.face_subset_iff_simplexRelint_subset_closure hs ht).mp hst
    have hne : (simplexRelint ℝ s).Nonempty :=
      (simplexRelint_nonempty_iff ℝ).mpr (K.nonempty_of_mem_faces hs)
    rwa [Set.inter_eq_left.mpr hsub]
  · rw [closure_simplexRelint_eq_convexHull] at hxt
    obtain ⟨u, ⟨hut, hxu⟩, -⟩ := existsUnique_subset_mem_simplexRelint (K.indep ht) hxt
    have hu_ne : u.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp at hxu
    have hsu : s = u := by
      have hx_space : x ∈ K.space :=
        K.convexHull_subset_space hs (simplexRelint_subset_convexHull ℝ s hxs)
      exact (K.existsUnique_face_mem_simplexRelint hx_space).unique
        ⟨hs, hxs⟩ ⟨K.down_closed ht hut hu_ne, hxu⟩
    exact hsu ▸ hut

end SimplicialComplex

/-- Non-degenerate witness on the standard 2-simplex in `EuclideanSpace ℝ (Fin 2)`: its barycenter
lies in the relative interior of the 2-simplex, is disjoint from the relative interiors of all
proper faces, and lies in the closure of the relative interior of the 2-simplex. -/
theorem triangleSimplicialComplex_partition_witness :
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
    let σ : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂}
    let e : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁}
    let bary : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂
    σ.card = 3 ∧
      bary ∈ simplexRelint ℝ σ ∧
      bary ∉ simplexRelint ℝ e ∧
      bary ∈ closure (simplexRelint ℝ σ) := by
  intro v₀ v₁ v₂ σ e bary
  have hv01 : v₀ ≠ v₁ := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) h
    norm_num [v₀, v₁] at this
  have hv02 : v₀ ≠ v₂ := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) h
    norm_num [v₀, v₂] at this
  have hv12 : v₁ ≠ v₂ := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) h
    norm_num [v₁, v₂] at this
  have hcard : σ.card = 3 := by
    simp [σ, hv01, hv02, hv12]
  have hind : AffineIndependent ℝ ((↑) : σ → EuclideanSpace ℝ (Fin 2)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_lin
    let S : Finset σ := {⟨v₀, by simp [σ]⟩, ⟨v₁, by simp [σ]⟩, ⟨v₂, by simp [σ]⟩}
    have hS : S = Finset.univ := by
      ext ⟨x, hx⟩
      simp only [S, σ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        Finset.mem_univ, iff_true] at hx ⊢
      exact hx
    have hsum_expand : ∑ i : σ, w i =
        w ⟨v₀, by simp [σ]⟩ + (w ⟨v₁, by simp [σ]⟩ + w ⟨v₂, by simp [σ]⟩) := by
      rw [← hS]
      simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Subtype.mk.injEq, hv01, hv02, hv12, or_self, not_false_eq_true]
    have hlin_expand : ∑ i : σ, w i • (i : EuclideanSpace ℝ (Fin 2)) =
        w ⟨v₀, by simp [σ]⟩ • v₀ + (w ⟨v₁, by simp [σ]⟩ • v₁ + w ⟨v₂, by simp [σ]⟩ • v₂) := by
      rw [← hS]
      simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Subtype.mk.injEq, hv01, hv02, hv12, or_self, not_false_eq_true]
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum
      (0 : EuclideanSpace ℝ (Fin 2)), Finset.weightedVSubOfPoint_apply] at hw_lin
    simp only [vsub_eq_sub, sub_zero] at hw_lin
    rw [hsum_expand] at hw_sum
    rw [hlin_expand] at hw_lin
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) hw_lin
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) hw_lin
    change w ⟨v₀, _⟩ * 0 + (w ⟨v₁, _⟩ * 1 + w ⟨v₂, _⟩ * 0) = 0 at h0
    change w ⟨v₀, _⟩ * 0 + (w ⟨v₁, _⟩ * 0 + w ⟨v₂, _⟩ * 1) = 0 at h1
    have hw1 : w ⟨v₁, by simp [σ]⟩ = 0 := by linarith
    have hw2 : w ⟨v₂, by simp [σ]⟩ = 0 := by linarith
    have hw0 : w ⟨v₀, by simp [σ]⟩ = 0 := by linarith
    intro i
    rcases i with ⟨x, hxσ⟩
    simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hxσ
    rcases hxσ with rfl | rfl | rfl
    · exact hw0
    · exact hw1
    · exact hw2
  have hbary_mem : bary ∈ simplexRelint ℝ σ := by
    refine ⟨fun _ => (1 / 3 : ℝ), fun _ _ => by norm_num, ?_, ?_⟩
    · simp [σ, hv01, hv02, hv12]
    · simp [σ, bary, hv01, hv02, hv12, add_assoc]
  have hbary_not_e : bary ∉ simplexRelint ℝ e := by
    have hdisj : Disjoint (simplexRelint ℝ σ) (simplexRelint ℝ e) :=
      disjoint_simplexRelint_of_ne hind (Finset.Subset.refl σ) (by simp [σ, e])
        (by
          intro h
          have : v₂ ∈ e := h ▸ (by simp [σ] : v₂ ∈ σ)
          simp [e, hv02.symm, hv12.symm] at this)
    exact Set.disjoint_left.mp hdisj hbary_mem
  refine ⟨hcard, hbary_mem, hbary_not_e, ?_⟩
  rw [closure_simplexRelint_eq_convexHull]
  exact simplexRelint_subset_convexHull ℝ σ hbary_mem

end RealNormed

end Geometry
