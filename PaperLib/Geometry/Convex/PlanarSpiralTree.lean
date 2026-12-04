module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Planar Spiral Slit-Segment Trees and Iterated Convex-Hull Nesting

This module formalizes sequential spiral merge processes on finite planar point sets
$V_0 \subseteq \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), proving convex-hull nesting, singleton
hull-slit intersections, non-consecutive slit disjointness, combinatorial tree structure of the
slit incidence graph, and constructive existence of complete spiral merge traces:

1. **Single planar spiral merge step (`Convex.PlanarSpiralStep`, `Convex.CoalescedSpiralStep`)**:
   - Replaces an exposed boundary pair `(prevMerge, nextVert)` of `V` by an open-segment merge point
     `mergedVert ∈ openSegment ℝ prevMerge nextVert` (or replaces all vertices of `V` on an exposed
     boundary segment in `CoalescedSpiralStep` when collinearities occur).
   - Proves strict convex-hull nesting `convexHull ℝ V' ⊂ convexHull ℝ V`, exact singleton
     intersection `slitSegment ∩ convexHull ℝ V' = {mergedVert}`, and cardinality reduction
     `V'.card + 1 = V.card`.
2. **Iterated planar spiral traces (`Convex.PlanarSpiralTrace`, `Convex.CoalescedSpiralTrace`)**:
   - Proves monotone nesting `i ≤ j → T.hull j ⊆ T.hull i`, consecutive endpoint sharing
     `T.slit i ∩ T.slit j = {(T.step i).mergedVert}` when `i.1 + 1 = j.1`, non-consecutive
     disjointness `Disjoint (T.slit i) (T.slit j)` when `i.1 + 1 < j.1`, and `SimpleGraph.IsTree`
     on the slit intersection graph `T.slitGraph`.
3. **Constructive existence for general-position and arbitrary finite planar sets**:
   - `Convex.exists_planarSpiralTrace_of_generalPosition`: every general-position `V₀` (`2 ≤ #V₀`,
     no three collinear points) admits a complete `(V₀.card - 1)`-step `PlanarSpiralTrace` leaving
     a singleton.
   - `Convex.exists_coalescedSpiralTrace`: every finite `V₀` (`2 ≤ #V₀`, allowing arbitrary
     collinearities) admits a complete `CoalescedSpiralTrace` whose slit intersection graph is a
     combinatorial tree.

## Main declarations

- `Convex.IsPlanarGeneralPosition`, `Convex.PlanarSpiralStep`, `Convex.PlanarSpiralTrace`
- `Convex.PlanarSpiralStep.convexHull_subset`,
  `Convex.PlanarSpiralStep.slitSegment_inter_hull_next`,
  `Convex.PlanarSpiralStep.card_next_add_one`
- `Convex.PlanarSpiralTrace.hull_antitone`, `Convex.PlanarSpiralTrace.slit_inter_consecutive`,
  `Convex.PlanarSpiralTrace.disjoint_slit_of_lt`, `Convex.PlanarSpiralTrace.isTree_slitGraph`
- `Convex.CoalescedSpiralStep`, `Convex.CoalescedSpiralTrace`,
  `Convex.exists_planarSpiralTrace_of_generalPosition`, `Convex.exists_coalescedSpiralTrace`
-/

public section

open Set BigOperators
open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. General Position and Single Planar Spiral Merge Steps -/

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin 2)` is in **planar general position** if no three distinct
points of `S` are collinear over `ℝ`. -/
def IsPlanarGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ ⦃a b c : EuclideanSpace ℝ (Fin 2)⦄, a ∈ S → b ∈ S → c ∈ S →
    a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))

theorem isPlanarGeneralPosition_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneralPosition S =
      (∀ ⦃a b c : EuclideanSpace ℝ (Fin 2)⦄, a ∈ S → b ∈ S → c ∈ S →
        a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rfl

@[simp, grind =]
theorem isPlanarGeneralPosition_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarGeneralPosition S ↔
      ∀ ⦃a b c : EuclideanSpace ℝ (Fin 2)⦄, a ∈ S → b ∈ S → c ∈ S →
        a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Data of one **planar spiral merge step** transforming `V` into `V'` by replacing two distinct
exposed boundary vertices `prevMerge, nextVert ∈ V` with an interior merge point
`mergedVert ∈ openSegment ℝ prevMerge nextVert`. -/
structure PlanarSpiralStep (V V' : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- First merged boundary vertex $m_{i-1} \in V$. -/
  prevMerge : EuclideanSpace ℝ (Fin 2)
  /-- Next boundary vertex $v_{i+1} \in V$. -/
  nextVert : EuclideanSpace ℝ (Fin 2)
  /-- Distinctness $m_{i-1} \neq v_{i+1}$. -/
  endpoints_ne : prevMerge ≠ nextVert
  /-- Membership $m_{i-1} \in V$. -/
  prevMerge_mem : prevMerge ∈ V
  /-- Membership $v_{i+1} \in V$. -/
  nextVert_mem : nextVert ∈ V
  /-- Newly created merge point $m_i$ strictly between `prevMerge` and `nextVert`. -/
  mergedVert : EuclideanSpace ℝ (Fin 2)
  /-- `mergedVert` lies in `openSegment ℝ prevMerge nextVert`. -/
  mergedVert_mem_openSegment : mergedVert ∈ openSegment ℝ prevMerge nextVert
  /-- Outward normal vector exposing the edge `segment ℝ prevMerge nextVert` on `V`. -/
  exposingNormal : EuclideanSpace ℝ (Fin 2)
  /-- Supporting inner-product level along `segment ℝ prevMerge nextVert`. -/
  exposingLevel : ℝ
  /-- `prevMerge` achieves `exposingLevel`. -/
  inner_prevMerge : ⟪exposingNormal, prevMerge⟫ = exposingLevel
  /-- `nextVert` achieves `exposingLevel`. -/
  inner_nextVert : ⟪exposingNormal, nextVert⟫ = exposingLevel
  /-- Every other point of `V` has strictly smaller inner product with `exposingNormal`. -/
  inner_lt_of_other :
    ∀ w ∈ V, w ≠ prevMerge → w ≠ nextVert → ⟪exposingNormal, w⟫ < exposingLevel
  /-- Updated vertex set `V' = (V \ {prevMerge, nextVert}) ∪ {mergedVert}`. -/
  nextSet_eq : V' = insert mergedVert ((V.erase prevMerge).erase nextVert)

namespace PlanarSpiralStep

variable {V V' : Finset (EuclideanSpace ℝ (Fin 2))}

/-- Closed Euclidean slit segment `segment ℝ s.prevMerge s.nextVert` of step `s`. -/
def slitSegment (s : PlanarSpiralStep V V') : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ s.prevMerge s.nextVert

theorem slitSegment_def (s : PlanarSpiralStep V V') :
    s.slitSegment = segment ℝ s.prevMerge s.nextVert := by
  rfl

theorem prevMerge_mem_slitSegment (s : PlanarSpiralStep V V') :
    s.prevMerge ∈ s.slitSegment :=
  left_mem_segment ℝ s.prevMerge s.nextVert

theorem nextVert_mem_slitSegment (s : PlanarSpiralStep V V') :
    s.nextVert ∈ s.slitSegment :=
  right_mem_segment ℝ s.prevMerge s.nextVert

theorem mergedVert_mem_slitSegment (s : PlanarSpiralStep V V') :
    s.mergedVert ∈ s.slitSegment :=
  openSegment_subset_segment ℝ s.prevMerge s.nextVert s.mergedVert_mem_openSegment

theorem mergedVert_mem_next (s : PlanarSpiralStep V V') : s.mergedVert ∈ V' :=
  (Finset.ext_iff.mp s.nextSet_eq s.mergedVert).mpr (Finset.mem_insert_self _ _)

theorem mergedVert_ne_prevMerge (s : PlanarSpiralStep V V') :
    s.mergedVert ≠ s.prevMerge := by
  rcases s.mergedVert_mem_openSegment with ⟨a, b, _, hb, hab, heq⟩
  intro h
  have hsub : b • (s.nextVert - s.prevMerge) = 0 := by
    have h1 : a • s.prevMerge + b • s.nextVert - (a + b) • s.prevMerge = 0 := by
      rw [heq, h, hab, one_smul, sub_self]
    calc b • (s.nextVert - s.prevMerge)
      _ = a • s.prevMerge + b • s.nextVert - (a + b) • s.prevMerge := by
          rw [smul_sub, add_smul]; abel
      _ = 0 := h1
  rcases smul_eq_zero.mp hsub with hb0 | hdiff
  · linarith
  · exact s.endpoints_ne (sub_eq_zero.mp hdiff).symm

theorem mergedVert_ne_nextVert (s : PlanarSpiralStep V V') :
    s.mergedVert ≠ s.nextVert := by
  rcases s.mergedVert_mem_openSegment with ⟨a, b, ha, _, hab, heq⟩
  intro h
  have hsub : a • (s.prevMerge - s.nextVert) = 0 := by
    have h1 : a • s.prevMerge + b • s.nextVert - (a + b) • s.nextVert = 0 := by
      rw [heq, h, hab, one_smul, sub_self]
    calc a • (s.prevMerge - s.nextVert)
      _ = a • s.prevMerge + b • s.nextVert - (a + b) • s.nextVert := by
          rw [smul_sub, add_smul]; abel
      _ = 0 := h1
  rcases smul_eq_zero.mp hsub with ha0 | hdiff
  · linarith
  · exact s.endpoints_ne (sub_eq_zero.mp hdiff)

theorem inner_eq_on_slitSegment (s : PlanarSpiralStep V V') {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ s.slitSegment) :
    ⟪s.exposingNormal, x⟫ = s.exposingLevel := by
  rcases hx with ⟨a, b, _, _, hab, rfl⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    s.inner_prevMerge, s.inner_nextVert, ← add_mul, hab, one_mul]

theorem inner_mergedVert (s : PlanarSpiralStep V V') :
    ⟪s.exposingNormal, s.mergedVert⟫ = s.exposingLevel :=
  s.inner_eq_on_slitSegment s.mergedVert_mem_slitSegment

theorem mergedVert_notMem_erased (s : PlanarSpiralStep V V') :
    s.mergedVert ∉ (V.erase s.prevMerge).erase s.nextVert := by
  intro hmem
  have hne2 : s.mergedVert ≠ s.nextVert := Finset.ne_of_mem_erase hmem
  have hmem1 : s.mergedVert ∈ V.erase s.prevMerge := Finset.mem_of_mem_erase hmem
  have hne1 : s.mergedVert ≠ s.prevMerge := Finset.ne_of_mem_erase hmem1
  have hV : s.mergedVert ∈ V := Finset.mem_of_mem_erase hmem1
  have hlt := s.inner_lt_of_other s.mergedVert hV hne1 hne2
  linarith [s.inner_mergedVert]

/-- Exact cardinality reduction `V'.card + 1 = V.card` across a planar spiral step. -/
theorem card_next_add_one (s : PlanarSpiralStep V V') : V'.card + 1 = V.card := by
  have hcard_eq : V'.card = (insert s.mergedVert ((V.erase s.prevMerge).erase s.nextVert)).card :=
    congrArg Finset.card s.nextSet_eq
  rw [hcard_eq, Finset.card_insert_of_notMem s.mergedVert_notMem_erased]
  have hnext_er : s.nextVert ∈ V.erase s.prevMerge :=
    Finset.mem_erase.mpr ⟨s.endpoints_ne.symm, s.nextVert_mem⟩
  rw [Finset.card_erase_of_mem hnext_er, Finset.card_erase_of_mem s.prevMerge_mem]
  have hge2 : 2 ≤ V.card := by
    have hsub : ({s.prevMerge, s.nextVert} : Finset _) ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact s.prevMerge_mem
      · rw [Finset.mem_singleton.mp hx']; exact s.nextVert_mem
    simpa [Finset.card_pair s.endpoints_ne] using Finset.card_le_card hsub
  omega

/-- Every point of `s.slitSegment` belongs to `convexHull ℝ (V : Set _)`. -/
theorem slitSegment_subset_convexHull (s : PlanarSpiralStep V V') :
    s.slitSegment ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [s.slitSegment_def]
  exact (convex_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).segment_subset
    (subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) s.prevMerge_mem)
    (subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) s.nextVert_mem)

/-- Convex-hull nesting `convexHull ℝ V' ⊆ convexHull ℝ V`. -/
theorem convexHull_subset (s : PlanarSpiralStep V V') :
    convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro u hu
  have hu' : u ∈ insert s.mergedVert ((V.erase s.prevMerge).erase s.nextVert) :=
    (Finset.ext_iff.mp s.nextSet_eq u).mp hu
  rcases Finset.mem_insert.mp hu' with rfl | her
  · exact s.slitSegment_subset_convexHull s.mergedVert_mem_slitSegment
  · exact subset_convexHull ℝ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase her))

/-- For every `x ∈ convexHull ℝ V'`, `⟪s.exposingNormal, x⟫ ≤ s.exposingLevel`, with equality iff
`x = s.mergedVert`. -/
theorem inner_le_and_eq_iff_on_convexHull_next (s : PlanarSpiralStep V V')
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin 2)))) :
    ⟪s.exposingNormal, x⟫ ≤ s.exposingLevel ∧
      (⟪s.exposingNormal, x⟫ = s.exposingLevel ↔ x = s.mergedVert) := by
  rw [_root_.convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcm⟩
  have hx_eq : ∑ i ∈ t, w i • z i = x := by
    simpa [Finset.centerMass, hw_sum] using hcm
  have hz_le : ∀ i ∈ t, ⟪s.exposingNormal, z i⟫ ≤ s.exposingLevel := by
    intro i hi
    have hzi : z i ∈ insert s.mergedVert ((V.erase s.prevMerge).erase s.nextVert) :=
      (Finset.ext_iff.mp s.nextSet_eq (z i)).mp (hz_mem i hi)
    rcases Finset.mem_insert.mp hzi with heq | her
    · rw [heq, s.inner_mergedVert]
    · have hne2 := Finset.ne_of_mem_erase her
      have her1 := Finset.mem_of_mem_erase her
      exact (s.inner_lt_of_other _ (Finset.mem_of_mem_erase her1)
        (Finset.ne_of_mem_erase her1) hne2).le
  have hinner_x : ⟪s.exposingNormal, x⟫ = ∑ i ∈ t, w i * ⟪s.exposingNormal, z i⟫ := by
    rw [← hx_eq, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hle : ⟪s.exposingNormal, x⟫ ≤ s.exposingLevel := by
    rw [hinner_x]
    calc ∑ i ∈ t, w i * ⟪s.exposingNormal, z i⟫
      _ ≤ ∑ i ∈ t, w i * s.exposingLevel :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hz_le i hi) (hw_nn i hi)
      _ = (∑ i ∈ t, w i) * s.exposingLevel := (Finset.sum_mul _ _ _).symm
      _ = s.exposingLevel := by rw [hw_sum, one_mul]
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hxm ↦ by rw [hxm, s.inner_mergedVert]⟩⟩
  have h_all_eq : ∀ i ∈ t, 0 < w i → z i = s.mergedVert := by
    intro i hi hwi
    by_contra hne
    have hzi : z i ∈ insert s.mergedVert ((V.erase s.prevMerge).erase s.nextVert) :=
      (Finset.ext_iff.mp s.nextSet_eq (z i)).mp (hz_mem i hi)
    rcases Finset.mem_insert.mp hzi with hzm | her
    · exact hne hzm
    · have hlt_i : ⟪s.exposingNormal, z i⟫ < s.exposingLevel :=
        s.inner_lt_of_other _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase her))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase her)) (Finset.ne_of_mem_erase her)
      have hsum_lt : ∑ j ∈ t, w j * ⟪s.exposingNormal, z j⟫ <
          ∑ j ∈ t, w j * s.exposingLevel :=
        Finset.sum_lt_sum
          (fun j hj ↦ mul_le_mul_of_nonneg_left (hz_le j hj) (hw_nn j hj))
          ⟨i, hi, mul_lt_mul_of_pos_left hlt_i hwi⟩
      rw [← Finset.sum_mul, hw_sum, one_mul, ← hinner_x] at hsum_lt
      linarith
  rw [← hx_eq]
  calc ∑ i ∈ t, w i • z i
    _ = ∑ i ∈ t, w i • s.mergedVert := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases eq_or_lt_of_le (hw_nn i hi) with hw0 | hw_pos
        · rw [← hw0, zero_smul, zero_smul]
        · rw [h_all_eq i hi hw_pos]
    _ = (∑ i ∈ t, w i) • s.mergedVert := Finset.sum_smul.symm
    _ = s.mergedVert := by rw [hw_sum, one_smul]

theorem prevMerge_notMem_convexHull_next (s : PlanarSpiralStep V V') :
    s.prevMerge ∉ convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem
  have heq := (s.inner_le_and_eq_iff_on_convexHull_next hmem).2.mp s.inner_prevMerge
  exact s.mergedVert_ne_prevMerge heq.symm

theorem nextVert_notMem_convexHull_next (s : PlanarSpiralStep V V') :
    s.nextVert ∉ convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem
  have heq := (s.inner_le_and_eq_iff_on_convexHull_next hmem).2.mp s.inner_nextVert
  exact s.mergedVert_ne_nextVert heq.symm

/-- Strict convex-hull nesting `convexHull ℝ V' ⊂ convexHull ℝ V`. -/
theorem convexHull_ssubset (s : PlanarSpiralStep V V') :
    convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin 2))) ⊂
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
  ssubset_iff_subset_ne.mpr ⟨s.convexHull_subset, fun heq ↦
    s.prevMerge_notMem_convexHull_next (heq ▸ subset_convexHull ℝ _ s.prevMerge_mem)⟩

/-- Exact singleton intersection `s.slitSegment ∩ convexHull ℝ V' = {s.mergedVert}`. -/
theorem slitSegment_inter_hull_next (s : PlanarSpiralStep V V') :
    s.slitSegment ∩ convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin 2))) = {s.mergedVert} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hseg, hhull⟩
    exact (s.inner_le_and_eq_iff_on_convexHull_next hhull).2.mp (s.inner_eq_on_slitSegment hseg)
  · rintro rfl
    exact ⟨s.mergedVert_mem_slitSegment, subset_convexHull ℝ _ s.mergedVert_mem_next⟩

end PlanarSpiralStep

/-! ### 2. Iterated Planar Spiral Traces and Combinatorial Slit Tree -/

/-- A `k`-step **planar spiral merge trace** starting from `V₀`: a sequence of vertex sets
`vertSet 0 = V₀, …, vertSet k` connected by `PlanarSpiralStep`s in which step `j` (`j = i + 1`)
starts at `(step i).mergedVert`. -/
structure PlanarSpiralTrace (V₀ : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) where
  /-- Sequence of remaining unmerged vertex sets $V_0, \dots, V_k$. -/
  vertSet : Fin (k + 1) → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Initial set equals `V₀`. -/
  vertSet_zero : vertSet 0 = V₀
  /-- Spiral merge step from `vertSet i.castSucc` to `vertSet i.succ`. -/
  step : ∀ i : Fin k, PlanarSpiralStep (vertSet i.castSucc) (vertSet i.succ)
  /-- Sequential chaining: each step after the first starts from the preceding merge point. -/
  consecutive_merge : ∀ (i j : Fin k), i.1 + 1 = j.1 → (step j).prevMerge = (step i).mergedVert

namespace PlanarSpiralTrace

variable {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (T : PlanarSpiralTrace V₀ k)

/-- Convex hull $H_m = \mathrm{conv}_{\mathbb{R}}(V_m)$ at index `m : Fin (k + 1)`. -/
def hull (m : Fin (k + 1)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (T.vertSet m : Set (EuclideanSpace ℝ (Fin 2)))

/-- Strict one-step convex-hull nesting `T.hull i.succ ⊂ T.hull i.castSucc`. -/
theorem hull_ssubset (i : Fin k) : T.hull i.succ ⊂ T.hull i.castSucc :=
  (T.step i).convexHull_ssubset

/-- Slit segment $s_i$ of the `i`-th merge step (`i : Fin k`). -/
def slit (i : Fin k) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (T.step i).slitSegment

/-- Full planar slit trace $\Lambda = \bigcup_{i < k} s_i$. -/
def slitUnion : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin k, T.slit i

/-- Antitone nesting `m₁ ≤ m₂ → T.hull m₂ ⊆ T.hull m₁` of the convex hulls. -/
theorem hull_antitone : Antitone T.hull := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  have haux : ∀ (d : ℕ) (hb' : a.1 + d < k + 1),
      T.hull ⟨a.1 + d, hb'⟩ ⊆ T.hull a := by
    intro d
    induction d with
    | zero =>
      intro hb'
      have heq : (⟨a.1 + 0, hb'⟩ : Fin (k + 1)) = a := by ext; simp
      rw [heq]
    | succ d ih =>
      intro hb'
      have had : a.1 + d < k := by omega
      let idx : Fin k := ⟨a.1 + d, had⟩
      have hsucc : idx.succ = ⟨a.1 + (d + 1), hb'⟩ := by ext; dsimp [idx]; omega
      have hcast : idx.castSucc = ⟨a.1 + d, by omega⟩ := by ext; rfl
      have hstep_sub : T.hull idx.succ ⊆ T.hull idx.castSucc := (T.step idx).convexHull_subset
      rw [hsucc, hcast] at hstep_sub
      exact hstep_sub.trans (ih (by omega))
  have hb_eq : b = ⟨a.1 + d, by omega⟩ := by ext; exact hd
  rw [hb_eq]
  exact haux d (by omega)

/-- Exact vertex-count law `(T.vertSet m).card + m.1 = V₀.card`. -/
theorem card_vertSet_add (m : Fin (k + 1)) :
    (T.vertSet m).card + m.1 = V₀.card := by
  rcases m with ⟨m, hm⟩
  induction m with
  | zero =>
    change (T.vertSet 0).card + 0 = V₀.card
    rw [T.vertSet_zero, add_zero]
  | succ m ih =>
    let hm_lt : m < k + 1 := Nat.lt_of_succ_lt hm
    let idx : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hsucc : idx.succ = ⟨m + 1, hm⟩ := rfl
    have hcast : idx.castSucc = ⟨m, hm_lt⟩ := rfl
    have hcard := (T.step idx).card_next_add_one
    rw [hsucc, hcast] at hcard
    have hih := ih hm_lt
    change (T.vertSet ⟨m, hm_lt⟩).card + m = V₀.card at hih
    change (T.vertSet ⟨m + 1, hm⟩).card + (m + 1) = V₀.card
    omega

/-- Singleton intersection `T.slit i ∩ T.hull i.succ = {(T.step i).mergedVert}`. -/
theorem slit_inter_hull_succ (i : Fin k) :
    T.slit i ∩ T.hull i.succ = {(T.step i).mergedVert} :=
  (T.step i).slitSegment_inter_hull_next

/-- Consecutive slits intersect solely at the shared merge vertex:
`T.slit i ∩ T.slit j = {(T.step i).mergedVert}` when `i.1 + 1 = j.1`. -/
theorem slit_inter_consecutive {i j : Fin k} (hij : i.1 + 1 = j.1) :
    T.slit i ∩ T.slit j = {(T.step i).mergedVert} := by
  have hj_cast : j.castSucc = i.succ := by ext; exact hij.symm
  have hslit_sub : T.slit j ⊆ T.hull i.succ := by
    rw [← hj_cast]
    exact (T.step j).slitSegment_subset_convexHull
  apply Subset.antisymm
  · exact (inter_subset_inter_right _ hslit_sub).trans (T.slit_inter_hull_succ i).subset
  · rw [singleton_subset_iff]
    refine ⟨(T.step i).mergedVert_mem_slitSegment, ?_⟩
    rw [← T.consecutive_merge i j hij]
    exact (T.step j).prevMerge_mem_slitSegment

/-- Non-consecutive slits are pairwise disjoint (`i.1 + 1 < j.1 → Disjoint (T.slit i) (T.slit j)`).
-/
theorem disjoint_slit_of_lt {i j : Fin k} (hij : i.1 + 1 < j.1) :
    Disjoint (T.slit i) (T.slit j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  let i1 : Fin k := ⟨i.1 + 1, lt_trans hij j.2⟩
  have hi1 : i.1 + 1 = i1.1 := rfl
  have hle : i1.succ ≤ j.castSucc := by
    change i.1 + 1 + 1 ≤ j.1
    omega
  have hx_hull_j : x ∈ T.hull j.castSucc := (T.step j).slitSegment_subset_convexHull hxj
  have hx_hull_i1 : x ∈ T.hull i1.succ := T.hull_antitone hle hx_hull_j
  have hi_le : i.succ ≤ i1.succ := by change i.1 + 1 ≤ i.1 + 1 + 1; omega
  have hx_eq : x = (T.step i).mergedVert :=
    mem_singleton_iff.mp ((T.slit_inter_hull_succ i).subset ⟨hxi, T.hull_antitone hi_le hx_hull_i1⟩)
  rw [hx_eq, ← T.consecutive_merge i i1 hi1] at hx_hull_i1
  exact (T.step i1).prevMerge_notMem_convexHull_next hx_hull_i1

/-- Intersection graph of the `k` slit segments of `T`. -/
def slitGraph : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (T.slit i ∩ T.slit j).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two slit segments are adjacent in `T.slitGraph` iff their indices are consecutive. -/
theorem slitGraph_adj_iff {i j : Fin k} :
    T.slitGraph.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  constructor
  · rintro ⟨hne, hne_inter⟩
    have hval_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · by_cases hcons : i.1 + 1 = j.1
      · exact Or.inl hcons
      · exfalso
        exact Set.disjoint_iff_inter_eq_empty.mp
          (T.disjoint_slit_of_lt (by omega)) |>.subset hne_inter.some_mem
    · by_cases hcons : j.1 + 1 = i.1
      · exact Or.inr hcons
      · exfalso
        rw [inter_comm] at hne_inter
        exact Set.disjoint_iff_inter_eq_empty.mp
          (T.disjoint_slit_of_lt (by omega)) |>.subset hne_inter.some_mem
  · rintro (h1 | h2)
    · refine ⟨fun h ↦ by subst h; omega, ?_⟩
      rw [T.slit_inter_consecutive h1]
      exact singleton_nonempty _
    · refine ⟨fun h ↦ by subst h; omega, ?_⟩
      rw [inter_comm, T.slit_inter_consecutive h2]
      exact singleton_nonempty _

/-- `T.slitGraph` coincides with the linear path graph `SimpleGraph.pathGraph k`. -/
theorem slitGraph_eq_pathGraph : T.slitGraph = SimpleGraph.pathGraph k := by
  ext i j
  exact T.slitGraph_adj_iff.trans SimpleGraph.pathGraph_adj.symm

/-- When `0 < k`, the slit intersection graph `T.slitGraph` is a combinatorial tree. -/
theorem isTree_slitGraph (hk : 0 < k) : T.slitGraph.IsTree := by
  rw [T.slitGraph_eq_pathGraph]
  exact SimpleGraph.isTree_pathGraph.mpr hk.ne'

end PlanarSpiralTrace

/-! ### 3. Coalesced Collinear Spiral Traces and Constructive Existence -/

/-- A **coalesced planar spiral step** allowing collinear vertices along the exposed boundary
segment `segment ℝ prevMerge nextVert`: all points of `V` maximizing `⟪exposingNormal, ·⟫` lie on
`segment ℝ prevMerge nextVert` and are simultaneously replaced by `mergedVert`. -/
structure CoalescedSpiralStep (V V' : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- First endpoint $m_{i-1} \in V$ of the exposed boundary segment. -/
  prevMerge : EuclideanSpace ℝ (Fin 2)
  /-- Farthest collinear vertex $v_{\max} \in V$ along the exposed boundary edge. -/
  nextVert : EuclideanSpace ℝ (Fin 2)
  /-- Distinctness $m_{i-1} \neq v_{\max}$. -/
  endpoints_ne : prevMerge ≠ nextVert
  /-- Membership $m_{i-1} \in V$. -/
  prevMerge_mem : prevMerge ∈ V
  /-- Membership $v_{\max} \in V$. -/
  nextVert_mem : nextVert ∈ V
  /-- Newly placed merge vertex strictly inside `openSegment ℝ prevMerge nextVert`. -/
  mergedVert : EuclideanSpace ℝ (Fin 2)
  /-- Open-segment membership of `mergedVert`. -/
  mergedVert_mem_openSegment : mergedVert ∈ openSegment ℝ prevMerge nextVert
  /-- Outward normal vector exposing the boundary line. -/
  exposingNormal : EuclideanSpace ℝ (Fin 2)
  /-- Supporting level along the boundary line. -/
  exposingLevel : ℝ
  /-- `prevMerge` lies on the supporting line. -/
  inner_prevMerge : ⟪exposingNormal, prevMerge⟫ = exposingLevel
  /-- `nextVert` lies on the supporting line. -/
  inner_nextVert : ⟪exposingNormal, nextVert⟫ = exposingLevel
  /-- Every point of `V` has inner product `≤ exposingLevel`, and those achieving equality lie on
  `segment ℝ prevMerge nextVert`. -/
  exposed_collinear : ∀ w ∈ V, ⟪exposingNormal, w⟫ ≤ exposingLevel ∧
    (⟪exposingNormal, w⟫ = exposingLevel → w ∈ segment ℝ prevMerge nextVert)
  /-- Updated set removes all points of `V` on `segment ℝ prevMerge nextVert` and inserts
  `mergedVert`. -/
  nextSet_eq :
    V' = insert mergedVert (V.filter fun w ↦ ⟪exposingNormal, w⟫ < exposingLevel)

/-- A `k`-step **coalesced planar spiral trace** for arbitrary finite planar vertex sets (with or
without collinearities). -/
structure CoalescedSpiralTrace (V₀ : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) where
  /-- Sequence of active vertex sets $V_0, \dots, V_k$. -/
  vertSet : Fin (k + 1) → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Initial set equals `V₀`. -/
  vertSet_zero : vertSet 0 = V₀
  /-- Coalesced spiral merge steps. -/
  step : ∀ i : Fin k, CoalescedSpiralStep (vertSet i.castSucc) (vertSet i.succ)
  /-- Sequential merge chaining `(step j).prevMerge = (step i).mergedVert` when `i + 1 = j`. -/
  consecutive_merge : ∀ (i j : Fin k), i.1 + 1 = j.1 → (step j).prevMerge = (step i).mergedVert

namespace CoalescedSpiralTrace

variable {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (T : CoalescedSpiralTrace V₀ k)

/-- Convex hull $H_m = \mathrm{conv}_{\mathbb{R}}(V_m)$ at index `m`. -/
def hull (m : Fin (k + 1)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (T.vertSet m : Set (EuclideanSpace ℝ (Fin 2)))

/-- Slit segment $s_i$ at step `i`. -/
def slit (i : Fin k) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (T.step i).prevMerge (T.step i).nextVert

/-- Slit intersection graph of a coalesced planar spiral trace. -/
def slitGraph : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (T.slit i ∩ T.slit j).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma step_hull_subset (i : Fin k) :
    T.hull i.succ ⊆ T.hull i.castSucc := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro u hu
  have hu' : u ∈ insert (T.step i).mergedVert
      ((T.vertSet i.castSucc).filter
        fun w ↦ ⟪(T.step i).exposingNormal, w⟫ < (T.step i).exposingLevel) :=
    (Finset.ext_iff.mp (T.step i).nextSet_eq u).mp hu
  rcases Finset.mem_insert.mp hu' with rfl | hfilt
  · exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (T.step i).prevMerge_mem)
      (subset_convexHull ℝ _ (T.step i).nextVert_mem)
      (openSegment_subset_segment ℝ _ _ (T.step i).mergedVert_mem_openSegment)
  · exact subset_convexHull ℝ _ (Finset.mem_filter.mp hfilt).1

private lemma step_inner_mergedVert (i : Fin k) :
    ⟪(T.step i).exposingNormal, (T.step i).mergedVert⟫ = (T.step i).exposingLevel := by
  rcases openSegment_subset_segment ℝ _ _ (T.step i).mergedVert_mem_openSegment with
    ⟨a, b, _, _, hab, heq⟩
  rw [← heq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    (T.step i).inner_prevMerge, (T.step i).inner_nextVert, ← add_mul, hab, one_mul]

private lemma step_hull_succ_inter_level (i : Fin k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.hull i.succ) :
    ⟪(T.step i).exposingNormal, x⟫ ≤ (T.step i).exposingLevel ∧
      (⟪(T.step i).exposingNormal, x⟫ = (T.step i).exposingLevel ↔
        x = (T.step i).mergedVert) := by
  let s := T.step i
  change x ∈ convexHull ℝ (T.vertSet i.succ : Set (EuclideanSpace ℝ (Fin 2))) at hx
  rw [_root_.convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcm⟩
  have hx_eq : ∑ r ∈ t, w r • z r = x := by
    simpa [Finset.centerMass, hw_sum] using hcm
  have hz_le : ∀ r ∈ t, ⟪s.exposingNormal, z r⟫ ≤ s.exposingLevel := by
    intro r hr
    have hzr := (Finset.ext_iff.mp s.nextSet_eq (z r)).mp (hz_mem r hr)
    rcases Finset.mem_insert.mp hzr with heq | hf
    · rw [heq, T.step_inner_mergedVert i]
    · exact (Finset.mem_filter.mp hf).2.le
  have hinner_x : ⟪s.exposingNormal, x⟫ = ∑ r ∈ t, w r * ⟪s.exposingNormal, z r⟫ := by
    rw [← hx_eq, inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_right _ _ _
  have hle : ⟪s.exposingNormal, x⟫ ≤ s.exposingLevel := by
    rw [hinner_x]
    calc ∑ r ∈ t, w r * ⟪s.exposingNormal, z r⟫
      _ ≤ ∑ r ∈ t, w r * s.exposingLevel :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hz_le r hr) (hw_nn r hr)
      _ = (∑ r ∈ t, w r) * s.exposingLevel := (Finset.sum_mul _ _ _).symm
      _ = s.exposingLevel := by rw [hw_sum, one_mul]
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hxm ↦ by rw [hxm, T.step_inner_mergedVert i]⟩⟩
  have h_all : ∀ r ∈ t, 0 < w r → z r = s.mergedVert := by
    intro r hr hwr
    by_contra hne
    have hzr := (Finset.ext_iff.mp s.nextSet_eq (z r)).mp (hz_mem r hr)
    rcases Finset.mem_insert.mp hzr with hzm | hf
    · exact hne hzm
    · have hlt_r := (Finset.mem_filter.mp hf).2
      have hsum_lt : ∑ q ∈ t, w q * ⟪s.exposingNormal, z q⟫ <
          ∑ q ∈ t, w q * s.exposingLevel :=
        Finset.sum_lt_sum
          (fun q hq ↦ mul_le_mul_of_nonneg_left (hz_le q hq) (hw_nn q hq))
          ⟨r, hr, mul_lt_mul_of_pos_left hlt_r hwr⟩
      rw [← Finset.sum_mul, hw_sum, one_mul, ← hinner_x] at hsum_lt
      linarith
  rw [← hx_eq]
  calc ∑ r ∈ t, w r • z r
    _ = ∑ r ∈ t, w r • s.mergedVert := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rcases eq_or_lt_of_le (hw_nn r hr) with hw0 | hwp
        · rw [← hw0, zero_smul, zero_smul]
        · rw [h_all r hr hwp]
    _ = (∑ r ∈ t, w r) • s.mergedVert := Finset.sum_smul.symm
    _ = s.mergedVert := by rw [hw_sum, one_smul]

theorem hull_antitone : Antitone T.hull := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  have haux : ∀ (d : ℕ) (hb' : a.1 + d < k + 1),
      T.hull ⟨a.1 + d, hb'⟩ ⊆ T.hull a := by
    intro d
    induction d with
    | zero =>
      intro hb'
      have heq : (⟨a.1 + 0, hb'⟩ : Fin (k + 1)) = a := by ext; simp
      rw [heq]
    | succ d ih =>
      intro hb'
      let idx : Fin k := ⟨a.1 + d, by omega⟩
      have hsucc : idx.succ = ⟨a.1 + (d + 1), hb'⟩ := by ext; dsimp [idx]; omega
      have hcast : idx.castSucc = ⟨a.1 + d, by omega⟩ := by ext; rfl
      have hs := T.step_hull_subset idx
      rw [hsucc, hcast] at hs
      exact hs.trans (ih (by omega))
  have hb_eq : b = ⟨a.1 + d, by omega⟩ := by ext; exact hd
  rw [hb_eq]
  exact haux d (by omega)

theorem slit_inter_hull_succ (i : Fin k) :
    T.slit i ∩ T.hull i.succ = {(T.step i).mergedVert} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hseg, hhull⟩
    rcases hseg with ⟨a, b, _, _, hab, rfl⟩
    have hin : ⟪(T.step i).exposingNormal,
        a • (T.step i).prevMerge + b • (T.step i).nextVert⟫ = (T.step i).exposingLevel := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        (T.step i).inner_prevMerge, (T.step i).inner_nextVert, ← add_mul, hab, one_mul]
    exact (T.step_hull_succ_inter_level i hhull).2.mp hin
  · rintro rfl
    refine ⟨openSegment_subset_segment ℝ _ _ (T.step i).mergedVert_mem_openSegment, ?_⟩
    refine subset_convexHull ℝ _ ?_
    exact (Finset.ext_iff.mp (T.step i).nextSet_eq (T.step i).mergedVert).mpr
      (Finset.mem_insert_self _ _)

/-- Strict one-step convex-hull nesting `T.hull i.succ ⊂ T.hull i.castSucc` for coalesced traces. -/
theorem hull_ssubset (i : Fin k) : T.hull i.succ ⊂ T.hull i.castSucc := by
  refine ssubset_iff_subset_ne.mpr ⟨T.step_hull_subset i, fun heq ↦ ?_⟩
  have hpm_in : (T.step i).prevMerge ∈ T.slit i ∩ T.hull i.succ := by
    rw [heq]
    exact ⟨left_mem_segment ℝ _ _, subset_convexHull ℝ _ (T.step i).prevMerge_mem⟩
  rw [T.slit_inter_hull_succ i, mem_singleton_iff] at hpm_in
  rcases (T.step i).mergedVert_mem_openSegment with ⟨a, b, _, hb, hab, hm_eq⟩
  have hzero : b • ((T.step i).nextVert - (T.step i).prevMerge) = 0 := by
    calc b • ((T.step i).nextVert - (T.step i).prevMerge)
      _ = (a • (T.step i).prevMerge + b • (T.step i).nextVert) -
            (a + b) • (T.step i).prevMerge := by module
      _ = (T.step i).mergedVert - (1 : ℝ) • (T.step i).prevMerge := by rw [hm_eq, hab]
      _ = 0 := by rw [one_smul, hpm_in, sub_self]
  rcases smul_eq_zero.mp hzero with hb0 | hdiff
  · exact hb.ne' hb0
  · exact (T.step i).endpoints_ne (sub_eq_zero.mp hdiff).symm

/-- When `0 < k`, the slit intersection graph of any `CoalescedSpiralTrace` is a tree. -/
theorem isTree_slitGraph (hk : 0 < k) : T.slitGraph.IsTree := by
  have heq_path : T.slitGraph = SimpleGraph.pathGraph k := by
    ext i j
    rw [SimpleGraph.pathGraph_adj]
    have hcons_inter : ∀ {a b : Fin k}, a.1 + 1 = b.1 →
        T.slit a ∩ T.slit b = {(T.step a).mergedVert} := by
      intro a b hab
      have hb_cast : b.castSucc = a.succ := by ext; exact hab.symm
      have hslit_b : T.slit b ⊆ T.hull a.succ := by
        rw [← hb_cast]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (T.step b).prevMerge_mem)
          (subset_convexHull ℝ _ (T.step b).nextVert_mem)
      apply Subset.antisymm
      · exact (inter_subset_inter_right _ hslit_b).trans (T.slit_inter_hull_succ a).subset
      · rw [singleton_subset_iff]
        refine ⟨openSegment_subset_segment ℝ _ _ (T.step a).mergedVert_mem_openSegment, ?_⟩
        rw [← T.consecutive_merge a b hab]
        exact left_mem_segment ℝ _ _
    have hdisj : ∀ {a b : Fin k}, a.1 + 1 < b.1 → Disjoint (T.slit a) (T.slit b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      let a1 : Fin k := ⟨a.1 + 1, lt_trans hab b.2⟩
      have ha1 : a.1 + 1 = a1.1 := rfl
      have hle : a1.succ ≤ b.castSucc := by change a.1 + 1 + 1 ≤ b.1; omega
      have hxb_hull : x ∈ T.hull b.castSucc :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (T.step b).prevMerge_mem)
          (subset_convexHull ℝ _ (T.step b).nextVert_mem) hxb
      have hx_a1 : x ∈ T.hull a1.succ := T.hull_antitone hle hxb_hull
      have ha_le : a.succ ≤ a1.succ := by change a.1 + 1 ≤ a.1 + 1 + 1; omega
      have hx_eq : x = (T.step a).mergedVert :=
        mem_singleton_iff.mp
          ((T.slit_inter_hull_succ a).subset ⟨hxa, T.hull_antitone ha_le hx_a1⟩)
      rw [hx_eq, ← T.consecutive_merge a a1 ha1] at hx_a1
      have hpm_eq := (T.step_hull_succ_inter_level a1 hx_a1).2.mp (T.step a1).inner_prevMerge
      rcases (T.step a1).mergedVert_mem_openSegment with ⟨u, v, _, hv, huv, hm_eq⟩
      have hzero : v • ((T.step a1).nextVert - (T.step a1).prevMerge) = 0 := by
        calc v • ((T.step a1).nextVert - (T.step a1).prevMerge)
          _ = u • (T.step a1).prevMerge + v • (T.step a1).nextVert -
                (u + v) • (T.step a1).prevMerge := by rw [smul_sub, add_smul]; abel
          _ = 0 := by rw [hm_eq, ← hpm_eq, huv, one_smul, sub_self]
      rcases smul_eq_zero.mp hzero with hv0 | hdiff
      · linarith
      · exact (T.step a1).endpoints_ne (sub_eq_zero.mp hdiff).symm
    constructor
    · rintro ⟨hne, hne_inter⟩
      have hval_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · by_cases hc : i.1 + 1 = j.1
        · exact Or.inl hc
        · exfalso
          exact Set.disjoint_iff_inter_eq_empty.mp (hdisj (by omega)) |>.subset hne_inter.some_mem
      · by_cases hc : j.1 + 1 = i.1
        · exact Or.inr hc
        · exfalso
          rw [inter_comm] at hne_inter
          exact Set.disjoint_iff_inter_eq_empty.mp (hdisj (by omega)) |>.subset hne_inter.some_mem
    · rintro (h1 | h2)
      · exact ⟨fun h ↦ by subst h; omega, by rw [hcons_inter h1]; exact singleton_nonempty _⟩
      · exact ⟨fun h ↦ by subst h; omega,
          by rw [inter_comm, hcons_inter h2]; exact singleton_nonempty _⟩
  rw [heq_path]
  exact SimpleGraph.isTree_pathGraph.mpr hk.ne'

end CoalescedSpiralTrace

/-! ### 4. Constructive Existence of Planar Spiral Merge Traces -/

private def rot90 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-u 1, u 0]

private lemma inner_rot90_self (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, rot90 u⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, rot90]
  ring

private lemma eq_zero_of_inner_and_rot90_eq_zero {u x : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h1 : ⟪u, x⟫ = 0) (h2 : ⟪rot90 u, x⟫ = 0) : x = 0 := by
  have hnorm : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h0
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine hu ?_
    ext i
    fin_cases i <;> assumption
  rw [PiLp.inner_apply] at h1 h2
  simp only [Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial, rot90,
     Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  ext i
  fin_cases i
  · dsimp
    have hmul : (u 0 ^ 2 + u 1 ^ 2) * x 0 = 0 := by
      linear_combination u 0 * h1 - u 1 * h2
    exact (mul_eq_zero.mp hmul).resolve_left hnorm
  · dsimp
    have hmul : (u 0 ^ 2 + u 1 ^ 2) * x 1 = 0 := by
      linear_combination u 1 * h1 + u 0 * h2
    exact (mul_eq_zero.mp hmul).resolve_left hnorm

/-- Given a finite planar set `V` (`2 ≤ V.card`), a point `m ∈ V`, and a nonzero vector `u`
strictly exposing `{m}` (`∀ w ∈ V.erase m, ⟪u, w⟫ < ⟪u, m⟫`), rotating the supporting line at `m`
finds an exposed boundary segment `segment ℝ m v` containing all maximizers of the rotated normal
`n` on `V`. -/
private lemma exists_exposed_boundary_edge {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {m : EuclideanSpace ℝ (Fin 2)} (hm : m ∈ V) (hcard : 2 ≤ V.card)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hexp : ∀ w ∈ V.erase m, ⟪u, w⟫ < ⟪u, m⟫) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (n : EuclideanSpace ℝ (Fin 2)),
      v ∈ V ∧ v ≠ m ∧ n ≠ 0 ∧ ⟪n, v⟫ = ⟪n, m⟫ ∧
      (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, m⟫ ∧
        (⟪n, w⟫ = ⟪n, m⟫ → w ∈ segment ℝ m v)) := by
  have her_ne : (V.erase m).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := Finset.card_erase_of_mem hm
    rw [hemp, Finset.card_empty] at hc
    omega
  let slope : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ⟪rot90 u, w - m⟫ / (⟪u, m⟫ - ⟪u, w⟫)
  obtain ⟨v₀, hv₀_er, hmax_slope⟩ := (V.erase m).exists_max_image slope her_ne
  let μ := slope v₀
  let n : EuclideanSpace ℝ (Fin 2) := μ • u + rot90 u
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hinner_r : ⟪rot90 u, n⟫ = 0 := by rw [hn0, inner_zero_right]
    have hru0 : ⟪rot90 u, u⟫ = 0 := by rw [real_inner_comm, inner_rot90_self]
    rw [inner_add_right, real_inner_smul_right, hru0, mul_zero, zero_add,
      real_inner_self_eq_norm_sq] at hinner_r
    have hrot0 : rot90 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hinner_r)
    have hu0 : u 0 = 0 := by simpa [rot90] using congrArg (fun v ↦ v 1) hrot0
    have hu1 : u 1 = 0 := by simpa [rot90] using congrArg (fun v ↦ v 0) hrot0
    refine hu ?_
    ext i
    fin_cases i <;> assumption
  have hden_pos : ∀ w ∈ V.erase m, 0 < ⟪u, m⟫ - ⟪u, w⟫ := fun w hw ↦ sub_pos.mpr (hexp w hw)
  have hn_diff : ∀ w ∈ V.erase m,
      ⟪n, w⟫ - ⟪n, m⟫ = (⟪u, m⟫ - ⟪u, w⟫) * (slope w - μ) := by
    intro w hw
    have hd : ⟪u, m⟫ - ⟪u, w⟫ ≠ 0 := (hden_pos w hw).ne'
    have h1 : ⟪n, w⟫ - ⟪n, m⟫ = μ * ⟪u, w - m⟫ + ⟪rot90 u, w - m⟫ := by
      dsimp [n]
      rw [← inner_sub_right, inner_add_left, real_inner_smul_left]
    rw [h1]
    have h2 : ⟪u, w - m⟫ = -(⟪u, m⟫ - ⟪u, w⟫) := by rw [inner_sub_right]; ring
    rw [h2]
    dsimp [slope]
    rw [mul_sub, mul_div_cancel₀ _ hd]
    ring
  let Lset := (V.erase m).filter fun w ↦ ⟪n, w⟫ = ⟪n, m⟫
  have hv₀_L : v₀ ∈ Lset := by
    refine Finset.mem_filter.mpr ⟨hv₀_er, ?_⟩
    have := hn_diff v₀ hv₀_er
    change ⟪n, v₀⟫ - ⟪n, m⟫ = (⟪u, m⟫ - ⟪u, v₀⟫) * (μ - μ) at this
    linarith
  obtain ⟨v, hv_L, hmax_dist⟩ := Lset.exists_max_image (fun w ↦ ⟪u, m⟫ - ⟪u, w⟫) ⟨v₀, hv₀_L⟩
  have hv_er : v ∈ V.erase m := (Finset.mem_filter.mp hv_L).1
  have hv_eq : ⟪n, v⟫ = ⟪n, m⟫ := (Finset.mem_filter.mp hv_L).2
  refine ⟨v, n, Finset.mem_of_mem_erase hv_er, Finset.ne_of_mem_erase hv_er, hn_ne, hv_eq, ?_⟩
  intro w hw
  by_cases hwm : w = m
  · subst hwm
    exact ⟨le_rfl, fun _ ↦ left_mem_segment ℝ w v⟩
  · have hw_er : w ∈ V.erase m := Finset.mem_erase.mpr ⟨hwm, hw⟩
    have hle_slope : slope w ≤ μ := hmax_slope w hw_er
    have hdiff_w := hn_diff w hw_er
    have hle_n : ⟪n, w⟫ ≤ ⟪n, m⟫ := by
      nlinarith [hden_pos w hw_er]
    refine ⟨hle_n, fun heq_w ↦ ?_⟩
    have hw_L : w ∈ Lset := Finset.mem_filter.mpr ⟨hw_er, heq_w⟩
    have h_ratio_le : ⟪u, m⟫ - ⟪u, w⟫ ≤ ⟪u, m⟫ - ⟪u, v⟫ := hmax_dist w hw_L
    have hden_v_pos : 0 < ⟪u, m⟫ - ⟪u, v⟫ := hden_pos v hv_er
    have hden_w_pos : 0 < ⟪u, m⟫ - ⟪u, w⟫ := hden_pos w hw_er
    let t : ℝ := (⟪u, m⟫ - ⟪u, w⟫) / (⟪u, m⟫ - ⟪u, v⟫)
    have ht0 : 0 ≤ t := div_nonneg hden_w_pos.le hden_v_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_v_pos).mpr h_ratio_le
    let z := w - ((1 - t) • m + t • v)
    have hzu : ⟪u, z⟫ = 0 := by
      dsimp [z]
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have ht_mul : t * (⟪u, m⟫ - ⟪u, v⟫) = ⟪u, m⟫ - ⟪u, w⟫ :=
        div_mul_cancel₀ _ hden_v_pos.ne'
      linarith
    have hz_rot : ⟪rot90 u, z⟫ = 0 := by
      have hsw : slope w = μ := by
        rw [heq_w, sub_self] at hdiff_w
        rcases mul_eq_zero.mp hdiff_w.symm with hd0 | hs0
        · linarith
        · exact sub_eq_zero.mp hs0
      have hsv : slope v = μ := by
        have hdv := hn_diff v hv_er
        rw [hv_eq, sub_self] at hdv
        rcases mul_eq_zero.mp hdv.symm with hd0 | hs0
        · linarith
        · exact sub_eq_zero.mp hs0
      have hrw : ⟪rot90 u, w - m⟫ = μ * (⟪u, m⟫ - ⟪u, w⟫) :=
        (div_eq_iff hden_w_pos.ne').mp hsw
      have hrv : ⟪rot90 u, v - m⟫ = μ * (⟪u, m⟫ - ⟪u, v⟫) :=
        (div_eq_iff hden_v_pos.ne').mp hsv
      have hzr_eq : z = (w - m) - t • (v - m) := by dsimp [z]; module
      rw [hzr_eq, inner_sub_right, real_inner_smul_right, hrw, hrv]
      have ht_mul : t * (⟪u, m⟫ - ⟪u, v⟫) = ⟪u, m⟫ - ⟪u, w⟫ :=
        div_mul_cancel₀ _ hden_v_pos.ne'
      linear_combination -μ * ht_mul
    have hz0 : z = 0 := eq_zero_of_inner_and_rot90_eq_zero hu hzu hz_rot
    have hw_comb : (1 - t) • m + t • v = w := (sub_eq_zero.mp hz0).symm
    exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, hw_comb⟩

/-- Existence of an initial strictly-exposing direction `u ≠ 0` and extreme point `m ∈ V` for any
nonempty finite planar set `V`. -/
private lemma exists_initial_exposed_vertex {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : V.Nonempty) :
    ∃ (m : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
      m ∈ V ∧ u ≠ 0 ∧ ∀ w ∈ V.erase m, ⟪u, w⟫ < ⟪u, m⟫ := by
  obtain ⟨m₀, hm₀, hmax0⟩ := V.exists_max_image (fun p ↦ p 0) hne
  let Tset := V.filter fun p ↦ p 0 = m₀ 0
  obtain ⟨m, hm_T, hmax1⟩ := Tset.exists_max_image (fun p ↦ p 1)
    ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, rfl⟩⟩
  have hmV : m ∈ V := (Finset.mem_filter.mp hm_T).1
  have hm0_eq : m 0 = m₀ 0 := (Finset.mem_filter.mp hm_T).2
  let Slt := V.filter fun w ↦ w 0 < m 0
  by_cases hSlt : Slt.Nonempty
  · let ratio : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (m 0 - w 0) / (2 * (|w 1 - m 1| + 1))
    obtain ⟨w_min, hw_min, hmin_r⟩ := Slt.exists_min_image ratio hSlt
    let ε := ratio w_min
    have hε_pos : 0 < ε := by
      have hlt : w_min 0 < m 0 := (Finset.mem_filter.mp hw_min).2
      dsimp [ε, ratio]
      exact div_pos (sub_pos.mpr hlt) (by positivity)
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, ε]
    have hu_ne : u ≠ 0 := by
      intro h0
      have : u 0 = 0 := by rw [h0]; simp
      simp [u] at this
    refine ⟨m, u, hmV, hu_ne, fun w hw ↦ ?_⟩
    have hwV : w ∈ V := Finset.mem_of_mem_erase hw
    have hwm : w ≠ m := Finset.ne_of_mem_erase hw
    have hw0_le : w 0 ≤ m 0 := hm0_eq ▸ hmax0 w hwV
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial, u,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases eq_or_lt_of_le hw0_le with hw0_eq | hw0_lt
    · have hw_T : w ∈ Tset := Finset.mem_filter.mpr ⟨hwV, hw0_eq.trans hm0_eq⟩
      have hw1_le : w 1 ≤ m 1 := hmax1 w hw_T
      have hw1_lt : w 1 < m 1 := lt_of_le_of_ne hw1_le fun h1 ↦ hwm <| by
        ext i; fin_cases i <;> assumption
      nlinarith
    · have hw_Slt : w ∈ Slt := Finset.mem_filter.mpr ⟨hwV, hw0_lt⟩
      have hε_le : ε ≤ ratio w := hmin_r w hw_Slt
      have hden_pos : 0 < 2 * (|w 1 - m 1| + 1) := by positivity
      have hmul : ε * (2 * (|w 1 - m 1| + 1)) ≤ m 0 - w 0 :=
        (le_div_iff₀ hden_pos).mp hε_le
      have habs := le_abs_self (w 1 - m 1)
      nlinarith
  · let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hu_ne : u ≠ 0 := by
      intro h0
      have : u 1 = 0 := by rw [h0]; simp
      simp [u] at this
    refine ⟨m, u, hmV, hu_ne, fun w hw ↦ ?_⟩
    have hwV : w ∈ V := Finset.mem_of_mem_erase hw
    have hwm : w ≠ m := Finset.ne_of_mem_erase hw
    have hw0_le : w 0 ≤ m 0 := hm0_eq ▸ hmax0 w hwV
    have hw0_eq : w 0 = m 0 := by
      rcases eq_or_lt_of_le hw0_le with heq | hlt
      · exact heq
      · exfalso; exact hSlt ⟨w, Finset.mem_filter.mpr ⟨hwV, hlt⟩⟩
    have hw_T : w ∈ Tset := Finset.mem_filter.mpr ⟨hwV, hw0_eq.trans hm0_eq⟩
    have hw1_lt : w 1 < m 1 := lt_of_le_of_ne (hmax1 w hw_T) fun h1 ↦ hwm <| by
      ext i; fin_cases i <;> assumption
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial, u,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- **Constructive existence of a coalesced planar spiral trace (unrestricted finite sets)**:
every finite subset `V₀ ⊆ ℝ²` with `2 ≤ V₀.card` (allowing arbitrary collinearities) admits a
complete `CoalescedSpiralTrace` of positive length `0 < k ≤ V₀.card - 1` terminating at a singleton
`vertSet (Fin.last k)` whose slit intersection graph is a combinatorial tree. -/
theorem exists_coalescedSpiralTrace (V₀ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : 2 ≤ V₀.card) :
    ∃ (k : ℕ) (_ : 0 < k) (T : CoalescedSpiralTrace V₀ k),
      k ≤ V₀.card - 1 ∧ (T.vertSet (Fin.last k)).card = 1 ∧ T.slitGraph.IsTree := by
  obtain ⟨m₀, u₀, hm₀, hu₀, hexp₀⟩ := exists_initial_exposed_vertex
    (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hcard))
  suffices ∀ (N : ℕ) (V : Finset (EuclideanSpace ℝ (Fin 2)))
      (m : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
      V.card ≤ N → 2 ≤ V.card → m ∈ V → u ≠ 0 →
      (∀ w ∈ V.erase m, ⟪u, w⟫ < ⟪u, m⟫) →
      ∃ (k : ℕ) (hk : 0 < k) (T : CoalescedSpiralTrace V k),
        (T.step ⟨0, hk⟩).prevMerge = m ∧
        k ≤ V.card - 1 ∧ (T.vertSet (Fin.last k)).card = 1 by
    obtain ⟨k, hk, T, _, hkle, hlast⟩ := this V₀.card V₀ m₀ u₀ le_rfl hcard hm₀ hu₀ hexp₀
    exact ⟨k, hk, T, hkle, hlast, T.isTree_slitGraph hk⟩
  intro N
  induction N with
  | zero => intro V _ _ _ hN h2; omega
  | succ N ih =>
    intro V m u hVN h2 hm hu hexp
    obtain ⟨v, n, hvV, hvm, hn_ne, hnv, hcol⟩ := exists_exposed_boundary_edge hm h2 hu hexp
    let m₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • v
    have hm₁_open : m₁ ∈ openSegment ℝ m v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm₁_level : ⟪n, m₁⟫ = ⟪n, m⟫ := by
      dsimp [m₁]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hnv]
      ring
    let V₁ := insert m₁ (V.filter fun w ↦ ⟪n, w⟫ < ⟪n, m⟫)
    let step₀ : CoalescedSpiralStep V V₁ :=
      { prevMerge := m
        nextVert := v
        endpoints_ne := hvm.symm
        prevMerge_mem := hm
        nextVert_mem := hvV
        mergedVert := m₁
        mergedVert_mem_openSegment := hm₁_open
        exposingNormal := n
        exposingLevel := ⟪n, m⟫
        inner_prevMerge := rfl
        inner_nextVert := hnv
        exposed_collinear := hcol
        nextSet_eq := rfl }
    have hm₁_not_filt : m₁ ∉ V.filter fun w ↦ ⟪n, w⟫ < ⟪n, m⟫ := by
      intro hf
      linarith [(Finset.mem_filter.mp hf).2, hm₁_level]
    have hfilt_sub : (V.filter fun w ↦ ⟪n, w⟫ < ⟪n, m⟫) ⊆ (V.erase m).erase v := by
      intro w hw
      have hw1 := Finset.mem_filter.mp hw
      refine Finset.mem_erase.mpr ⟨fun h ↦ by rw [h, hnv] at hw1; exact lt_irrefl _ hw1.2,
        Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hw1; exact lt_irrefl _ hw1.2, hw1.1⟩⟩
    have hV₁_card_lt : V₁.card + 1 ≤ V.card := by
      have hc1 : V₁.card = (V.filter fun w ↦ ⟪n, w⟫ < ⟪n, m⟫).card + 1 :=
        Finset.card_insert_of_notMem hm₁_not_filt
      have hc2 := Finset.card_le_card hfilt_sub
      have hv_er : v ∈ V.erase m := Finset.mem_erase.mpr ⟨hvm, hvV⟩
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hm] at hc2
      omega
    by_cases hV₁_one : V₁.card = 1
    · let vs : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2))
        | ⟨0, _⟩ => V
        | ⟨_ + 1, _⟩ => V₁
      let T : CoalescedSpiralTrace V 1 :=
        { vertSet := vs
          vertSet_zero := rfl
          step := fun
            | ⟨0, _⟩ => step₀
          consecutive_merge := fun i j hij ↦ by
            rcases i with ⟨i, hi⟩
            rcases j with ⟨j, hj⟩
            omega }
      refine ⟨1, zero_lt_one, T, rfl, by omega, hV₁_one⟩
    · have hV₁_ge2 : 2 ≤ V₁.card := by
        have hpos : 0 < V₁.card := Finset.card_pos.mpr ⟨m₁, Finset.mem_insert_self _ _⟩
        omega
      have hexp₁ : ∀ w ∈ V₁.erase m₁, ⟪n, w⟫ < ⟪n, m₁⟫ := by
        intro w hw
        have hw_ne : w ≠ m₁ := Finset.ne_of_mem_erase hw
        have hw_V₁ : w ∈ V₁ := Finset.mem_of_mem_erase hw
        rcases Finset.mem_insert.mp hw_V₁ with rfl | hf
        · exact absurd rfl hw_ne
        · rw [hm₁_level]; exact (Finset.mem_filter.mp hf).2
      obtain ⟨k', hk', T', hprev', hk'le, hlast'⟩ :=
        ih V₁ m₁ n (by omega) hV₁_ge2 (Finset.mem_insert_self _ _) hn_ne hexp₁
      let vs : Fin (k' + 2) → Finset (EuclideanSpace ℝ (Fin 2))
        | ⟨0, _⟩ => V
        | ⟨r + 1, hr⟩ => T'.vertSet ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      have hvs1 : vs ⟨1, Nat.succ_lt_succ (Nat.succ_pos k')⟩ = V₁ := T'.vertSet_zero
      let step₀' : CoalescedSpiralStep V (vs ⟨1, Nat.succ_lt_succ (Nat.succ_pos k')⟩) :=
        { step₀ with nextSet_eq := hvs1.trans step₀.nextSet_eq }
      let T : CoalescedSpiralTrace V (k' + 1) :=
        { vertSet := vs
          vertSet_zero := rfl
          step := fun
            | ⟨0, _⟩ => step₀'
            | ⟨r + 1, hr⟩ => T'.step ⟨r, Nat.lt_of_succ_lt_succ hr⟩
          consecutive_merge := fun i j hij ↦ by
            rcases i with ⟨_ | r, hi⟩ <;> rcases j with ⟨_ | s, hj⟩
            · omega
            · have hs0 : s = 0 := by change 0 + 1 = s + 1 at hij; omega
              subst hs0
              exact hprev'
            · change (r + 1) + 1 = 0 at hij; omega
            · change (r + 1) + 1 = s + 1 at hij
              exact T'.consecutive_merge ⟨r, Nat.lt_of_succ_lt_succ hi⟩
                ⟨s, Nat.lt_of_succ_lt_succ hj⟩ (by change r + 1 = s; omega) }
      refine ⟨k' + 1, Nat.succ_pos k', T, rfl, by omega, hlast'⟩

private lemma not_collinear_insert_openSegment {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {m v : EuclideanSpace ℝ (Fin 2)} (hmv : m ≠ v)
    {n : EuclideanSpace ℝ (Fin 2)} (hmn : ⟪n, v⟫ = ⟪n, m⟫)
    (hlt : ∀ w ∈ V, w ≠ m → w ≠ v → ⟪n, w⟫ < ⟪n, m⟫)
    (hgp : IsPlanarGeneralPosition (V : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ m' ∈ openSegment ℝ m v,
      IsPlanarGeneralPosition
        ((insert m' ((V.erase m).erase v) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  let R := (V.erase m).erase v
  let param : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • m + t • v
  have hfinite_bad :
      {t : ℝ | ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧
        Collinear ℝ ({param t, a, b} : Set (EuclideanSpace ℝ (Fin 2)))}.Finite := by
    let pairs : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := R ×ˢ R
    suffices ∀ p ∈ pairs,
        {t : ℝ | p.1 ≠ p.2 ∧
          Collinear ℝ ({param t, p.1, p.2} : Set (EuclideanSpace ℝ (Fin 2)))}.Subsingleton by
      have hunion : {t : ℝ | ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧
          Collinear ℝ ({param t, a, b} : Set (EuclideanSpace ℝ (Fin 2)))} =
          ⋃ p ∈ (pairs : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
            {t : ℝ | p.1 ≠ p.2 ∧
              Collinear ℝ ({param t, p.1, p.2} : Set (EuclideanSpace ℝ (Fin 2)))} := by
        ext t
        simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_coe, pairs, Finset.mem_product,
          Prod.exists]
        tauto
      rw [hunion]
      exact pairs.finite_toSet.biUnion fun p hp ↦ (this p hp).finite
    rintro ⟨a, b⟩ hp t₁ ⟨hab, hc₁⟩ t₂ ⟨_, hc₂⟩
    by_contra ht12
    have hspan1 : param t₁ ∈ affineSpan ℝ ({a, b} : Set _) :=
      hc₁.mem_affineSpan_of_mem_of_ne
        (mem_insert_of_mem _ (mem_insert _ _))
        (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
        (mem_insert _ _) hab
    have hspan2 : param t₂ ∈ affineSpan ℝ ({a, b} : Set _) :=
      hc₂.mem_affineSpan_of_mem_of_ne
        (mem_insert_of_mem _ (mem_insert _ _))
        (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
        (mem_insert _ _) hab
    have hm_line : m ∈ affineSpan ℝ ({param t₁, param t₂} : Set _) := by
      have hdt : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht12)
      have hcomb : AffineMap.lineMap (param t₁) (param t₂) (-t₁ / (t₂ - t₁)) = m := by
        rw [AffineMap.lineMap_apply_module]
        dsimp [param]
        have h1 : (1 - -t₁ / (t₂ - t₁)) * (1 - t₁) + (-t₁ / (t₂ - t₁)) * (1 - t₂) = 1 := by
          field_simp [hdt]; ring
        have h2 : (1 - -t₁ / (t₂ - t₁)) * t₁ + (-t₁ / (t₂ - t₁)) * t₂ = 0 := by
          field_simp [hdt]; ring
        calc (1 - -t₁ / (t₂ - t₁)) • ((1 - t₁) • m + t₁ • v) +
              (-t₁ / (t₂ - t₁)) • ((1 - t₂) • m + t₂ • v)
          _ = ((1 - -t₁ / (t₂ - t₁)) * (1 - t₁) + (-t₁ / (t₂ - t₁)) * (1 - t₂)) • m +
              ((1 - -t₁ / (t₂ - t₁)) * t₁ + (-t₁ / (t₂ - t₁)) * t₂) • v := by module
          _ = m := by rw [h1, h2, one_smul, zero_smul, add_zero]
      rw [← hcomb]
      exact AffineMap.lineMap_mem _
        (subset_affineSpan ℝ _ (mem_insert _ _))
        (subset_affineSpan ℝ _ (mem_insert_of_mem _ (mem_singleton _)))
    have hv_line : v ∈ affineSpan ℝ ({param t₁, param t₂} : Set _) := by
      have hdt : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht12)
      have hcomb : AffineMap.lineMap (param t₁) (param t₂) ((1 - t₁) / (t₂ - t₁)) = v := by
        rw [AffineMap.lineMap_apply_module]
        dsimp [param]
        have h1 : (1 - (1 - t₁) / (t₂ - t₁)) * (1 - t₁) +
            ((1 - t₁) / (t₂ - t₁)) * (1 - t₂) = 0 := by
          field_simp [hdt]; ring
        have h2 : (1 - (1 - t₁) / (t₂ - t₁)) * t₁ + ((1 - t₁) / (t₂ - t₁)) * t₂ = 1 := by
          field_simp [hdt]; ring
        calc (1 - (1 - t₁) / (t₂ - t₁)) • ((1 - t₁) • m + t₁ • v) +
              ((1 - t₁) / (t₂ - t₁)) • ((1 - t₂) • m + t₂ • v)
          _ = ((1 - (1 - t₁) / (t₂ - t₁)) * (1 - t₁) + ((1 - t₁) / (t₂ - t₁)) * (1 - t₂)) • m +
              ((1 - (1 - t₁) / (t₂ - t₁)) * t₁ + ((1 - t₁) / (t₂ - t₁)) * t₂) • v := by module
          _ = v := by rw [h1, h2, zero_smul, one_smul, zero_add]
      rw [← hcomb]
      exact AffineMap.lineMap_mem _
        (subset_affineSpan ℝ _ (mem_insert _ _))
        (subset_affineSpan ℝ _ (mem_insert_of_mem _ (mem_singleton _)))
    have hsub_ab : affineSpan ℝ ({param t₁, param t₂} : Set _) ≤ affineSpan ℝ ({a, b} : Set _) :=
      affineSpan_le.mpr fun x hx ↦ by
        rcases mem_insert_iff.mp hx with rfl | hx'
        · exact hspan1
        · rw [mem_singleton_iff.mp hx']; exact hspan2
    have hm_ab : m ∈ affineSpan ℝ ({a, b} : Set _) := hsub_ab hm_line
    have hv_ab : v ∈ affineSpan ℝ ({a, b} : Set _) := hsub_ab hv_line
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm_ab hv_ab
    rcases hm_ab with ⟨r₁, hr₁⟩
    rcases hv_ab with ⟨r₂, hr₂⟩
    rw [AffineMap.lineMap_apply_module] at hr₁ hr₂
    have hin1 : (1 - r₁) * ⟪n, a⟫ + r₁ * ⟪n, b⟫ = ⟪n, m⟫ := by
      have := congrArg (⟪n, ·⟫) hr₁
      simpa [inner_add_right, real_inner_smul_right] using this
    have hin2 : (1 - r₂) * ⟪n, a⟫ + r₂ * ⟪n, b⟫ = ⟪n, m⟫ := by
      have := congrArg (⟪n, ·⟫) hr₂
      simpa [inner_add_right, real_inner_smul_right, hmn] using this
    have haR : a ∈ R := (Finset.mem_product.mp hp).1
    have hlt_a : ⟪n, a⟫ < ⟪n, m⟫ :=
      hlt a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haR))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase haR)) (Finset.ne_of_mem_erase haR)
    have hr_ne : r₁ ≠ r₂ := by
      intro hrr
      subst hrr
      exact hmv (hr₁.symm.trans hr₂)
    have hab_eq : ⟪n, a⟫ = ⟪n, b⟫ := by
      have hdiff : (r₁ - r₂) * (⟪n, b⟫ - ⟪n, a⟫) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hr0 | h0
      · exact absurd (sub_eq_zero.mp hr0) hr_ne
      · linarith
    rw [← hab_eq] at hin1
    linarith
  have hinf : (Ioo (0 : ℝ) 1).Infinite := Ioo_infinite zero_lt_one
  obtain ⟨t₀, ht₀_mem, ht₀_not_bad⟩ := (hinf.sdiff hfinite_bad).nonempty
  refine ⟨param t₀, ⟨1 - t₀, t₀, sub_pos.mpr ht₀_mem.2, ht₀_mem.1, by ring, rfl⟩, ?_⟩
  rw [isPlanarGeneralPosition_iff]
  intro x y z hx hy hz hxy hxz hyz hcol
  have hx' : x = param t₀ ∨ x ∈ R := Finset.mem_insert.mp hx
  have hy' : y = param t₀ ∨ y ∈ R := Finset.mem_insert.mp hy
  have hz' : z = param t₀ ∨ z ∈ R := Finset.mem_insert.mp hz
  rcases hx' with rfl | hxR
  · have hyR : y ∈ R := hy'.resolve_left hxy.symm
    have hzR : z ∈ R := hz'.resolve_left hxz.symm
    exact ht₀_not_bad ⟨y, hyR, z, hzR, hyz, hcol⟩
  · rcases hy' with rfl | hyR
    · have hzR : z ∈ R := hz'.resolve_left hyz.symm
      have hperm : ({x, param t₀, z} : Set _) = {param t₀, x, z} := by
        ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      rw [hperm] at hcol
      exact ht₀_not_bad ⟨x, hxR, z, hzR, hxz, hcol⟩
    · rcases hz' with rfl | hzR
      · have hperm : ({x, y, param t₀} : Set _) = {param t₀, x, y} := by
          ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
        rw [hperm] at hcol
        exact ht₀_not_bad ⟨x, hxR, y, hyR, hxy, hcol⟩
      · exact isPlanarGeneralPosition_iff.mp hgp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzR))
          hxy hxz hyz hcol

/-- **Constructive existence of a general-position planar spiral trace (`V₀.card - 1` steps)**:
for every finite planar set `V₀` in general position with `2 ≤ V₀.card`, there exists a full
`(V₀.card - 1)`-step `PlanarSpiralTrace` reducing `V₀` to a singleton whose slit intersection graph
is a combinatorial tree. -/
theorem exists_planarSpiralTrace_of_generalPosition
    (V₀ : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 2 ≤ V₀.card)
    (hgp : IsPlanarGeneralPosition (V₀ : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ T : PlanarSpiralTrace V₀ (V₀.card - 1),
      (T.vertSet (Fin.last (V₀.card - 1))).card = 1 ∧ T.slitGraph.IsTree := by
  obtain ⟨m₀, u₀, hm₀, hu₀, hexp₀⟩ := exists_initial_exposed_vertex
    (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hcard))
  suffices ∀ (k : ℕ) (V : Finset (EuclideanSpace ℝ (Fin 2)))
      (m : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
      V.card = k + 2 → m ∈ V → u ≠ 0 →
      (∀ w ∈ V.erase m, ⟪u, w⟫ < ⟪u, m⟫) →
      IsPlanarGeneralPosition (V : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ T : PlanarSpiralTrace V (k + 1),
        (T.step ⟨0, Nat.succ_pos k⟩).prevMerge = m by
    have hV₀_eq : V₀.card = (V₀.card - 2) + 2 := by omega
    obtain ⟨T, _⟩ := this (V₀.card - 2) V₀ m₀ u₀ hV₀_eq hm₀ hu₀ hexp₀ hgp
    have hk_eq : (V₀.card - 2) + 1 = V₀.card - 1 := by omega
    rw [hk_eq] at T
    have hlast := T.card_vertSet_add (Fin.last (V₀.card - 1))
    rw [Fin.val_last] at hlast
    exact ⟨T, by omega, T.isTree_slitGraph (by omega)⟩
  intro k
  induction k with
  | zero =>
    intro V m u hV2 hm hu hexp _
    obtain ⟨v, n, hvV, hvm, _, hnv, _⟩ :=
      exists_exposed_boundary_edge hm (by omega) hu hexp
    have hother : ∀ w ∈ V, w ≠ m → w ≠ v → ⟪n, w⟫ < ⟪n, m⟫ := by
      intro w hw hwm hwv
      have her1 : (V.erase m).card = 1 := by rw [Finset.card_erase_of_mem hm, hV2]
      have hv_er : v ∈ V.erase m := Finset.mem_erase.mpr ⟨hvm, hvV⟩
      have hw_er : w ∈ V.erase m := Finset.mem_erase.mpr ⟨hwm, hw⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp her1
      rw [hz] at hv_er hw_er
      exact absurd (Finset.mem_singleton.mp hw_er |>.trans (Finset.mem_singleton.mp hv_er).symm) hwv
    let m₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • v
    let V₁ := insert m₁ ((V.erase m).erase v)
    let step₀ : PlanarSpiralStep V V₁ :=
      { prevMerge := m
        nextVert := v
        endpoints_ne := hvm.symm
        prevMerge_mem := hm
        nextVert_mem := hvV
        mergedVert := m₁
        mergedVert_mem_openSegment :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        exposingNormal := n
        exposingLevel := ⟪n, m⟫
        inner_prevMerge := rfl
        inner_nextVert := hnv
        inner_lt_of_other := hother
        nextSet_eq := rfl }
    let vs : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2))
      | ⟨0, _⟩ => V
      | ⟨_ + 1, _⟩ => V₁
    refine ⟨{
      vertSet := vs
      vertSet_zero := rfl
      step := fun
        | ⟨0, _⟩ => step₀
      consecutive_merge := fun i j hij ↦ by
        rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        omega }, rfl⟩
  | succ k ih =>
    intro V m u hVk hm hu hexp hgpV
    obtain ⟨v, n, hvV, hvm, hn_ne, hnv, hcol⟩ :=
      exists_exposed_boundary_edge hm (by omega) hu hexp
    have hother : ∀ w ∈ V, w ≠ m → w ≠ v → ⟪n, w⟫ < ⟪n, m⟫ := by
      intro w hw hwm hwv
      rcases lt_or_eq_of_le (hcol w hw).1 with hlt | heq
      · exact hlt
      · exfalso
        rcases (hcol w hw).2 heq with ⟨a, b, _, _, hab, hw_eq⟩
        have hw_span : w ∈ affineSpan ℝ ({m, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
          have hlm : AffineMap.lineMap m v b = w := by
            rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
            exact hw_eq
          rw [← hlm]
          exact AffineMap.lineMap_mem_affineSpan_pair b m v
        have hcol3 : Collinear ℝ ({w, m, v} : Set (EuclideanSpace ℝ (Fin 2))) :=
          collinear_insert_of_mem_affineSpan_pair hw_span
        exact isPlanarGeneralPosition_iff.mp hgpV hw hm hvV hwm hwv hvm.symm hcol3
    obtain ⟨m₁, hm₁_open, hgp₁⟩ :=
      not_collinear_insert_openSegment hvm.symm hnv hother hgpV
    let V₁ := insert m₁ ((V.erase m).erase v)
    let step₀ : PlanarSpiralStep V V₁ :=
      { prevMerge := m
        nextVert := v
        endpoints_ne := hvm.symm
        prevMerge_mem := hm
        nextVert_mem := hvV
        mergedVert := m₁
        mergedVert_mem_openSegment := hm₁_open
        exposingNormal := n
        exposingLevel := ⟪n, m⟫
        inner_prevMerge := rfl
        inner_nextVert := hnv
        inner_lt_of_other := hother
        nextSet_eq := rfl }
    have hcard₁ : V₁.card = k + 2 := by
      have hc := step₀.card_next_add_one
      omega
    have hexp₁ : ∀ w ∈ V₁.erase m₁, ⟪n, w⟫ < ⟪n, m₁⟫ := by
      intro w hw
      have hw_ne : w ≠ m₁ := Finset.ne_of_mem_erase hw
      have hw_V₁ : w ∈ V₁ := Finset.mem_of_mem_erase hw
      rw [step₀.inner_mergedVert]
      rcases Finset.mem_insert.mp hw_V₁ with rfl | her
      · exact absurd rfl hw_ne
      · exact hother w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase her))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase her)) (Finset.ne_of_mem_erase her)
    obtain ⟨T', hprev'⟩ :=
      ih V₁ m₁ n hcard₁ (Finset.mem_insert_self _ _) hn_ne hexp₁ hgp₁
    let vs : Fin (k + 3) → Finset (EuclideanSpace ℝ (Fin 2))
      | ⟨0, _⟩ => V
      | ⟨r + 1, hr⟩ => T'.vertSet ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    have hvs1 : vs ⟨1, Nat.succ_lt_succ (Nat.succ_pos (k + 1))⟩ = V₁ := T'.vertSet_zero
    let step₀' : PlanarSpiralStep V (vs ⟨1, Nat.succ_lt_succ (Nat.succ_pos (k + 1))⟩) :=
      { step₀ with nextSet_eq := hvs1.trans step₀.nextSet_eq }
    let T : PlanarSpiralTrace V (k + 2) :=
      { vertSet := vs
        vertSet_zero := rfl
        step := fun
          | ⟨0, _⟩ => step₀'
          | ⟨r + 1, hr⟩ => T'.step ⟨r, Nat.lt_of_succ_lt_succ hr⟩
        consecutive_merge := fun i j hij ↦ by
          rcases i with ⟨_ | r, hi⟩ <;> rcases j with ⟨_ | s, hj⟩
          · omega
          · have hs0 : s = 0 := by change 0 + 1 = s + 1 at hij; omega
            subst hs0
            exact hprev'
          · change (r + 1) + 1 = 0 at hij; omega
          · change (r + 1) + 1 = s + 1 at hij
            exact T'.consecutive_merge ⟨r, Nat.lt_of_succ_lt_succ hi⟩
              ⟨s, Nat.lt_of_succ_lt_succ hj⟩ (by change r + 1 = s; omega) }
    exact ⟨T, rfl⟩

end Convex
