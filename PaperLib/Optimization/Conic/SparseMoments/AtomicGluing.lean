module

public import PaperLib.Optimization.Conic.SparseMoments.Cliques
public import PaperLib.Optimization.Conic.SparseMoments.FlatUniqueness

/-!
# Atomic Measure Gluing under the Running Intersection Property

This module develops the constructive inductive assembly of finitely atomic representing measures
across a clique cover satisfying the running intersection property in namespace
`PaperLib.Optimization.SparseMoments`:

1. **Pairwise atomic overlap partition and triple-sum assembly**: for two finite atomic measures
   `atomicMeasure ν u` on `S₁ → ℝ` and `atomicMeasure lam z` on `S₂ → ℝ` with matching marginals on
   the overlap `S₁ ∩ S₂`, we partition atoms into overlap fibers `overlapLeftFiber` and
   `overlapRightFiber` over `overlapImage`, prove overlap weight conservation
   (`sum_overlapRightFiber_eq_overlapFiberWeight`) and nonemptiness (`overlapRightFiber_nonempty`),
   package compatible pairs `CompatibleAtomPair`, define the triple-sum glued measure
   `atomicGluePairMeasure`, equate it with an atomic measure over `CompatibleAtomPair`
   (`atomicGluePairMeasure_eq_atomicMeasure_compatiblePair`), and establish
   `exists_atomic_gluing_pair` (including `max s r ≤ count`, atom injectivity, strict positivity
   of weights, both marginal identities, and exact glued range characterization).
2. **Inductive atomic assembly under running intersection and support maximality**: by induction on
   cumulative clique unions `partialCliqueUnion`, `exists_atomic_gluing_rip` constructs a global
   atomic measure on `σ → ℝ` matching all clique marginals with `∀ i, r i ≤ count` and support
   equal to the fiber product `{x : σ → ℝ | ∀ i, globalProj (Δ i) x ∈ Set.range (z i)}`.
   Moreover, `maximal_atomic_gluing_support` and `range_subset_of_atomic_gluing_max` establish that
   this constructed measure has maximal support among all measures (and all atomic measures) with
   those clique marginals.

## Main definitions

- `PaperLib.Optimization.SparseMoments.overlapImage`: distinct overlap projections of left-side
  atoms.
- `PaperLib.Optimization.SparseMoments.overlapLeftFiber`,
  `PaperLib.Optimization.SparseMoments.overlapRightFiber`: overlap fiber index sets.
- `PaperLib.Optimization.SparseMoments.overlapFiberWeight`: total left-side weight on an overlap
  atom.
- `PaperLib.Optimization.SparseMoments.CompatibleAtomPair`: pairs of left and right atom indices
  agreeing on the overlap.
- `PaperLib.Optimization.SparseMoments.atomicGluePairMeasure`: constructive triple-sum pairwise
  glued atomic measure.

## Main results

- `PaperLib.Optimization.SparseMoments.overlapFiberWeight_pos`,
  `PaperLib.Optimization.SparseMoments.sum_overlapRightFiber_eq_overlapFiberWeight`,
  `PaperLib.Optimization.SparseMoments.overlapRightFiber_nonempty`,
  `PaperLib.Optimization.SparseMoments.mem_overlapImage_of_right`,
  `PaperLib.Optimization.SparseMoments.overlapLeftFiber_nonempty_of_right`.
- `PaperLib.Optimization.SparseMoments.atomicGluePairMeasure_eq_atomicMeasure_compatiblePair`,
  `PaperLib.Optimization.SparseMoments.map_subsetProj_left_atomicGluePairMeasure`,
  `PaperLib.Optimization.SparseMoments.map_subsetProj_right_atomicGluePairMeasure`,
  `PaperLib.Optimization.SparseMoments.exists_atomic_gluing_pair`.
- `PaperLib.Optimization.SparseMoments.HasRunningIntersection.of_marginalConsistent`,
  `PaperLib.Optimization.SparseMoments.exists_atomic_gluing_rip`,
  `PaperLib.Optimization.SparseMoments.maximal_atomic_gluing_support`,
  `PaperLib.Optimization.SparseMoments.range_subset_of_atomic_gluing_max`.

## References

- H. Waki, S. Kim, M. Kojima, and M. Muramatsu, *Sums of Squares and Semidefinite Program
  Relaxations for Polynomial Optimization Problems with Structured Sparsity*, SIAM Journal on
  Optimization (2006), DOI `10.1137/050623802`.
- J. B. Lasserre, *Convergent SDP-Relaxations in Polynomial Optimization with Sparsity*, SIAM
  Journal on Optimization (2006), DOI `10.1137/05064504x`.
- M. Laurent, *Sums of Squares, Moment Matrices and Optimization Over Polynomials*, The IMA Volumes
  in Mathematics and its Applications (2008), DOI `10.1007/978-0-387-09686-5_7`.
- M. Marshall, *Positive Polynomials and Sums of Squares*, American Mathematical Society (2008),
  DOI `10.1090/surv/146`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, World Scientific (2009),
  DOI `10.1142/p665`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.Optimization.SparseMoments

/-! ### 1. Pairwise Atomic Overlap Partition and Triple-Sum Assembly -/

section PairwiseOverlap

variable {σ : Type*} [DecidableEq σ]

/-- Finite set of distinct projections of the atoms `u : Fin s → (S₁ → ℝ)` onto the clique
overlap `S₁ ∩ S₂`. -/
noncomputable def overlapImage (S₁ S₂ : Finset σ) {s : ℕ} (u : Fin s → (S₁ → ℝ)) :
    Finset (↥(S₁ ∩ S₂) → ℝ) :=
  @Finset.image (Fin s) (↥(S₁ ∩ S₂) → ℝ) (Classical.decEq _)
    (fun k ↦ subsetProj Finset.inter_subset_left (u k)) Finset.univ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.overlapImage`. -/
theorem overlapImage_def (S₁ S₂ : Finset σ) {s : ℕ} (u : Fin s → (S₁ → ℝ)) :
    overlapImage S₁ S₂ u =
      @Finset.image (Fin s) (↥(S₁ ∩ S₂) → ℝ) (Classical.decEq _)
        (fun k ↦ subsetProj Finset.inter_subset_left (u k)) Finset.univ := by rfl

/-- Characterization of membership in `PaperLib.Optimization.SparseMoments.overlapImage`. -/
@[grind =]
theorem mem_overlapImage_iff {S₁ S₂ : Finset σ} {s : ℕ} {u : Fin s → (S₁ → ℝ)}
    {v : ↥(S₁ ∩ S₂) → ℝ} :
    v ∈ overlapImage S₁ S₂ u ↔ ∃ k : Fin s, subsetProj Finset.inter_subset_left (u k) = v := by
  rw [overlapImage_def]
  simp only [@Finset.mem_image _ _ (Classical.decEq _), Finset.mem_univ, true_and]

/-- Fiber of indices `k : Fin s` whose atom `u k` projects to `v` on the overlap `S₁ ∩ S₂`. -/
noncomputable def overlapLeftFiber (S₁ S₂ : Finset σ) {s : ℕ} (u : Fin s → (S₁ → ℝ))
    (v : ↥(S₁ ∩ S₂) → ℝ) : Finset (Fin s) :=
  @Finset.filter (Fin s) (fun k ↦ subsetProj Finset.inter_subset_left (u k) = v)
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.overlapLeftFiber`. -/
theorem overlapLeftFiber_def (S₁ S₂ : Finset σ) {s : ℕ} (u : Fin s → (S₁ → ℝ))
    (v : ↥(S₁ ∩ S₂) → ℝ) :
    overlapLeftFiber S₁ S₂ u v =
      @Finset.filter (Fin s) (fun k ↦ subsetProj Finset.inter_subset_left (u k) = v)
        (Classical.decPred _) Finset.univ := by rfl

/-- Characterization of membership in `PaperLib.Optimization.SparseMoments.overlapLeftFiber`. -/
@[simp, grind =]
theorem mem_overlapLeftFiber_iff {S₁ S₂ : Finset σ} {s : ℕ} {u : Fin s → (S₁ → ℝ)}
    {v : ↥(S₁ ∩ S₂) → ℝ} {k : Fin s} :
    k ∈ overlapLeftFiber S₁ S₂ u v ↔ subsetProj Finset.inter_subset_left (u k) = v := by
  rw [overlapLeftFiber_def]
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]

/-- Fiber of indices `l : Fin r` whose atom `z l` projects to `v` on the overlap `S₁ ∩ S₂`. -/
noncomputable def overlapRightFiber (S₁ S₂ : Finset σ) {r : ℕ} (z : Fin r → (S₂ → ℝ))
    (v : ↥(S₁ ∩ S₂) → ℝ) : Finset (Fin r) :=
  @Finset.filter (Fin r) (fun l ↦ subsetProj Finset.inter_subset_right (z l) = v)
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.overlapRightFiber`. -/
theorem overlapRightFiber_def (S₁ S₂ : Finset σ) {r : ℕ} (z : Fin r → (S₂ → ℝ))
    (v : ↥(S₁ ∩ S₂) → ℝ) :
    overlapRightFiber S₁ S₂ z v =
      @Finset.filter (Fin r) (fun l ↦ subsetProj Finset.inter_subset_right (z l) = v)
        (Classical.decPred _) Finset.univ := by rfl

/-- Characterization of membership in `PaperLib.Optimization.SparseMoments.overlapRightFiber`. -/
@[simp, grind =]
theorem mem_overlapRightFiber_iff {S₁ S₂ : Finset σ} {r : ℕ} {z : Fin r → (S₂ → ℝ)}
    {v : ↥(S₁ ∩ S₂) → ℝ} {l : Fin r} :
    l ∈ overlapRightFiber S₁ S₂ z v ↔ subsetProj Finset.inter_subset_right (z l) = v := by
  rw [overlapRightFiber_def]
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]

/-- Total left-side weight `∑ k ∈ overlapLeftFiber S₁ S₂ u v, ν k` carried by the overlap atom
`v : ↥(S₁ ∩ S₂) → ℝ`. -/
noncomputable def overlapFiberWeight (S₁ S₂ : Finset σ) {s : ℕ} (u : Fin s → (S₁ → ℝ))
    (ν : Fin s → ℝ) (v : ↥(S₁ ∩ S₂) → ℝ) : ℝ :=
  ∑ k ∈ overlapLeftFiber S₁ S₂ u v, ν k

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.overlapFiberWeight`. -/
theorem overlapFiberWeight_def (S₁ S₂ : Finset σ) {s : ℕ} (u : Fin s → (S₁ → ℝ))
    (ν : Fin s → ℝ) (v : ↥(S₁ ∩ S₂) → ℝ) :
    overlapFiberWeight S₁ S₂ u ν v = ∑ k ∈ overlapLeftFiber S₁ S₂ u v, ν k := by rfl

/-- Nonnegativity of `PaperLib.Optimization.SparseMoments.overlapFiberWeight` when all weights
`ν k` are nonnegative. -/
theorem overlapFiberWeight_nonneg {S₁ S₂ : Finset σ} {s : ℕ} (u : Fin s → (S₁ → ℝ))
    {ν : Fin s → ℝ} (hν : ∀ k, 0 ≤ ν k) (v : ↥(S₁ ∩ S₂) → ℝ) :
    0 ≤ overlapFiberWeight S₁ S₂ u ν v := by
  rw [overlapFiberWeight_def]
  exact Finset.sum_nonneg fun k _ ↦ hν k

/-- Strict positivity of `PaperLib.Optimization.SparseMoments.overlapFiberWeight` on
`overlapImage` when all weights `ν k` are strictly positive. -/
theorem overlapFiberWeight_pos {S₁ S₂ : Finset σ} {s : ℕ} {u : Fin s → (S₁ → ℝ)}
    {ν : Fin s → ℝ} (hν : ∀ k, 0 < ν k) {v : ↥(S₁ ∩ S₂) → ℝ}
    (hv : v ∈ overlapImage S₁ S₂ u) :
    0 < overlapFiberWeight S₁ S₂ u ν v := by
  obtain ⟨k, hk⟩ := mem_overlapImage_iff.mp hv
  rw [overlapFiberWeight_def]
  exact Finset.sum_pos (fun k' _ ↦ hν k') ⟨k, mem_overlapLeftFiber_iff.mpr hk⟩

private lemma map_atomicMeasure_apply_singleton {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (pts : ι → α) {g : α → β} (hg : Measurable g)
    (v : β) (s : Finset ι) (hs : ∀ i, i ∈ s ↔ g (pts i) = v) :
    ((atomicMeasure w pts).map g) {v} = ENNReal.ofReal (∑ i ∈ s, w i) := by
  rw [atomicMeasure_map w pts hg,
    atomicMeasure_apply w (g ∘ pts) (measurableSet_singleton v)]
  have hfilter :
      ∑ i : ι, ENNReal.ofReal (w i) * ({v} : Set β).indicator 1 ((g ∘ pts) i) =
        ∑ i ∈ s, ENNReal.ofReal (w i) := by
    calc
      ∑ i : ι, ENNReal.ofReal (w i) * ({v} : Set β).indicator 1 ((g ∘ pts) i)
          = ∑ i ∈ s, ENNReal.ofReal (w i) * ({v} : Set β).indicator 1 ((g ∘ pts) i) := by
            refine (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_).symm
            have hne : g (pts i) ≠ v := fun h ↦ his ((hs i).mpr h)
            simp [hne]
      _ = ∑ i ∈ s, ENNReal.ofReal (w i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hgi : g (pts i) = v := (hs i).mp hi
            simp [hgi]
  rw [hfilter, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i]

/-- When the `S₁ ∩ S₂`-marginals of `atomicMeasure ν u` and `atomicMeasure lam z` coincide, the
right-fiber weight sum over `overlapRightFiber S₁ S₂ z v` equals `overlapFiberWeight S₁ S₂ u ν v`
for every `v : ↥(S₁ ∩ S₂) → ℝ`. -/
theorem sum_overlapRightFiber_eq_overlapFiberWeight {S₁ S₂ : Finset σ} {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} {ν : Fin s → ℝ} (hν : ∀ k, 0 ≤ ν k)
    {z : Fin r → (S₂ → ℝ)} {lam : Fin r → ℝ} (hlam : ∀ l, 0 ≤ lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right))
    (v : ↥(S₁ ∩ S₂) → ℝ) :
    ∑ l ∈ overlapRightFiber S₁ S₂ z v, lam l = overlapFiberWeight S₁ S₂ u ν v := by
  have hpt := congrArg (fun μ : Measure (↥(S₁ ∩ S₂) → ℝ) ↦ μ {v}) hmatch
  rw [map_atomicMeasure_apply_singleton hν u (measurable_subsetProj Finset.inter_subset_left) v
      (overlapLeftFiber S₁ S₂ u v) (fun _ ↦ mem_overlapLeftFiber_iff),
    map_atomicMeasure_apply_singleton hlam z (measurable_subsetProj Finset.inter_subset_right) v
      (overlapRightFiber S₁ S₂ z v) (fun _ ↦ mem_overlapRightFiber_iff),
    ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun k _ ↦ hν k)
      (Finset.sum_nonneg fun l _ ↦ hlam l)] at hpt
  exact hpt.symm

/-- For every overlap projection `v ∈ overlapImage S₁ S₂ u`, the right fiber
`overlapRightFiber S₁ S₂ z v` is nonempty under matching overlap marginals. -/
theorem overlapRightFiber_nonempty {S₁ S₂ : Finset σ} {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} {ν : Fin s → ℝ} (hν : ∀ k, 0 < ν k)
    {z : Fin r → (S₂ → ℝ)} {lam : Fin r → ℝ} (hlam : ∀ l, 0 ≤ lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right))
    {v : ↥(S₁ ∩ S₂) → ℝ} (hv : v ∈ overlapImage S₁ S₂ u) :
    (overlapRightFiber S₁ S₂ z v).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum := sum_overlapRightFiber_eq_overlapFiberWeight (fun k ↦ (hν k).le) hlam hmatch v
  rw [hemp, Finset.sum_empty] at hsum
  exact (overlapFiberWeight_pos hν hv).ne hsum

/-- Every right-side atom projection `subsetProj Finset.inter_subset_right (z l)` belongs to
`overlapImage S₁ S₂ u` when weights are strictly positive and overlap marginals match. -/
theorem mem_overlapImage_of_right {S₁ S₂ : Finset σ} {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} {ν : Fin s → ℝ} (hν : ∀ k, 0 ≤ ν k)
    {z : Fin r → (S₂ → ℝ)} {lam : Fin r → ℝ} (hlam : ∀ l, 0 < lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right))
    (l : Fin r) :
    subsetProj Finset.inter_subset_right (z l) ∈ overlapImage S₁ S₂ u := by
  let v : ↥(S₁ ∩ S₂) → ℝ := subsetProj Finset.inter_subset_right (z l)
  have hsum := sum_overlapRightFiber_eq_overlapFiberWeight hν (fun j ↦ (hlam j).le) hmatch v
  have hpos_r : 0 < ∑ j ∈ overlapRightFiber S₁ S₂ z v, lam j :=
    Finset.sum_pos (fun j _ ↦ hlam j) ⟨l, mem_overlapRightFiber_iff.mpr rfl⟩
  rw [hsum, overlapFiberWeight_def] at hpos_r
  have hne : (overlapLeftFiber S₁ S₂ u v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos_r
  obtain ⟨k, hk⟩ := hne
  exact mem_overlapImage_iff.mpr ⟨k, mem_overlapLeftFiber_iff.mp hk⟩

/-- For every right-side index `l : Fin r`, the left fiber at
`subsetProj Finset.inter_subset_right (z l)` is nonempty when weights are strictly positive and
overlap marginals match. -/
theorem overlapLeftFiber_nonempty_of_right {S₁ S₂ : Finset σ} {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} {ν : Fin s → ℝ} (hν : ∀ k, 0 ≤ ν k)
    {z : Fin r → (S₂ → ℝ)} {lam : Fin r → ℝ} (hlam : ∀ l, 0 < lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right))
    (l : Fin r) :
    (overlapLeftFiber S₁ S₂ u (subsetProj Finset.inter_subset_right (z l))).Nonempty := by
  obtain ⟨k, hk⟩ := mem_overlapImage_iff.mp (mem_overlapImage_of_right hν hlam hmatch l)
  exact ⟨k, mem_overlapLeftFiber_iff.mpr hk⟩

/-- Pair of atom indices `(left, right) : Fin s × Fin r` whose atoms `u left` and `z right` agree
on the overlap `S₁ ∩ S₂`. -/
@[ext]
structure CompatibleAtomPair (S₁ S₂ : Finset σ) {s r : ℕ}
    (u : Fin s → (S₁ → ℝ)) (z : Fin r → (S₂ → ℝ)) where
  /-- Left-side atom index in `Fin s`. -/
  left : Fin s
  /-- Right-side atom index in `Fin r`. -/
  right : Fin r
  /-- Overlap compatibility: `u left` and `z right` restrict identically to `S₁ ∩ S₂`. -/
  proj_eq :
    subsetProj Finset.inter_subset_left (u left) =
      subsetProj Finset.inter_subset_right (z right)

/-- Finiteness of `PaperLib.Optimization.SparseMoments.CompatibleAtomPair`. -/
noncomputable instance instFintypeCompatibleAtomPair (S₁ S₂ : Finset σ) {s r : ℕ}
    (u : Fin s → (S₁ → ℝ)) (z : Fin r → (S₂ → ℝ)) :
    Fintype (CompatibleAtomPair S₁ S₂ u z) := by
  classical
  exact Fintype.ofEquiv
    {p : Fin s × Fin r //
      subsetProj Finset.inter_subset_left (u p.1) =
        subsetProj Finset.inter_subset_right (z p.2)}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun p ↦ ⟨(p.left, p.right), p.proj_eq⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

/-- Triple-sum atomic gluing measure on `↥(S₁ ∪ S₂) → ℝ` matching `atomicMeasure ν u` on `S₁`
and `atomicMeasure lam z` on `S₂`. -/
noncomputable def atomicGluePairMeasure (S₁ S₂ : Finset σ) {s r : ℕ}
    (u : Fin s → (S₁ → ℝ)) (ν : Fin s → ℝ)
    (z : Fin r → (S₂ → ℝ)) (lam : Fin r → ℝ) : Measure (↥(S₁ ∪ S₂) → ℝ) :=
  ∑ v ∈ overlapImage S₁ S₂ u,
    ∑ k ∈ overlapLeftFiber S₁ S₂ u v,
      ∑ l ∈ overlapRightFiber S₁ S₂ z v,
        ENNReal.ofReal (ν k * lam l / overlapFiberWeight S₁ S₂ u ν v) •
          Measure.dirac (glueVec S₁ S₂ (u k) (z l))

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.atomicGluePairMeasure`. -/
theorem atomicGluePairMeasure_def (S₁ S₂ : Finset σ) {s r : ℕ}
    (u : Fin s → (S₁ → ℝ)) (ν : Fin s → ℝ)
    (z : Fin r → (S₂ → ℝ)) (lam : Fin r → ℝ) :
    atomicGluePairMeasure S₁ S₂ u ν z lam =
      ∑ v ∈ overlapImage S₁ S₂ u,
        ∑ k ∈ overlapLeftFiber S₁ S₂ u v,
          ∑ l ∈ overlapRightFiber S₁ S₂ z v,
            ENNReal.ofReal (ν k * lam l / overlapFiberWeight S₁ S₂ u ν v) •
              Measure.dirac (glueVec S₁ S₂ (u k) (z l)) := by rfl

/-- Reindexing of the triple-sum measure `atomicGluePairMeasure S₁ S₂ u ν z lam` as a single
`atomicMeasure` indexed by `CompatibleAtomPair S₁ S₂ u z`. -/
theorem atomicGluePairMeasure_eq_atomicMeasure_compatiblePair (S₁ S₂ : Finset σ) {s r : ℕ}
    (u : Fin s → (S₁ → ℝ)) (ν : Fin s → ℝ)
    (z : Fin r → (S₂ → ℝ)) (lam : Fin r → ℝ) :
    atomicGluePairMeasure S₁ S₂ u ν z lam =
      atomicMeasure
        (fun p : CompatibleAtomPair S₁ S₂ u z ↦
          ν p.left * lam p.right /
            overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left)))
        (fun p : CompatibleAtomPair S₁ S₂ u z ↦ glueVec S₁ S₂ (u p.left) (z p.right)) := by
  classical
  rw [atomicGluePairMeasure_def, atomicMeasure_def]
  let g : CompatibleAtomPair S₁ S₂ u z → (↥(S₁ ∩ S₂) → ℝ) :=
    fun p ↦ subsetProj Finset.inter_subset_left (u p.left)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (CompatibleAtomPair S₁ S₂ u z)),
      g p ∈ overlapImage S₁ S₂ u :=
    fun p _ ↦ mem_overlapImage_iff.mpr ⟨p.left, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ (p.left, p.right)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine Finset.mem_product.mpr ⟨mem_overlapLeftFiber_iff.mpr hp.2, ?_⟩
    exact mem_overlapRightFiber_iff.mpr (p.proj_eq.symm.trans hp.2)
  · intro p₁ _ p₂ _ heq
    exact CompatibleAtomPair.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · intro kl hkl
    rcases Finset.mem_product.mp hkl with ⟨hk, hl⟩
    have hk' := mem_overlapLeftFiber_iff.mp hk
    have hl' := mem_overlapRightFiber_iff.mp hl
    refine ⟨⟨kl.1, kl.2, hk'.trans hl'.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    change ENNReal.ofReal (ν p.left * lam p.right / overlapFiberWeight S₁ S₂ u ν (g p)) •
        Measure.dirac (glueVec S₁ S₂ (u p.left) (z p.right)) =
      ENNReal.ofReal (ν p.left * lam p.right / overlapFiberWeight S₁ S₂ u ν v) •
        Measure.dirac (glueVec S₁ S₂ (u p.left) (z p.right))
    rw [hp.2]

private lemma finset_sum_smul_measure {ι α : Type*} [MeasurableSpace α] (t : Finset ι)
    (c : ι → ℝ≥0∞) (μ : Measure α) :
    (∑ i ∈ t, c i • μ) = (∑ i ∈ t, c i) • μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext A _
    simp [add_mul]

/-- The `S₁`-marginal of `atomicGluePairMeasure S₁ S₂ u ν z lam` recovers `atomicMeasure ν u`. -/
theorem map_subsetProj_left_atomicGluePairMeasure {S₁ S₂ : Finset σ} {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} {ν : Fin s → ℝ} (hν : ∀ k, 0 < ν k)
    {z : Fin r → (S₂ → ℝ)} {lam : Fin r → ℝ} (hlam : ∀ l, 0 ≤ lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right)) :
    (atomicGluePairMeasure S₁ S₂ u ν z lam).map (subsetProj Finset.subset_union_left) =
      atomicMeasure ν u := by
  classical
  have hmeas := measurable_subsetProj (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
  rw [atomicGluePairMeasure_eq_atomicMeasure_compatiblePair, atomicMeasure_map _ _ hmeas,
    atomicMeasure_def, atomicMeasure_def]
  have hproj :
      (∑ p : CompatibleAtomPair S₁ S₂ u z,
        ENNReal.ofReal (ν p.left * lam p.right /
          overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
          Measure.dirac ((subsetProj Finset.subset_union_left ∘
            fun q : CompatibleAtomPair S₁ S₂ u z ↦ glueVec S₁ S₂ (u q.left) (z q.right)) p)) =
      ∑ p : CompatibleAtomPair S₁ S₂ u z,
        ENNReal.ofReal (ν p.left * lam p.right /
          overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
          Measure.dirac (u p.left) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [Function.comp_apply, subsetProj_glueVec_left]
  rw [hproj, ← Finset.sum_fiberwise (Finset.univ : Finset (CompatibleAtomPair S₁ S₂ u z))
    (fun p ↦ p.left)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let v : ↥(S₁ ∩ S₂) → ℝ := subsetProj Finset.inter_subset_left (u k)
  have hbij :
      (∑ p ∈ Finset.univ.filter (fun p : CompatibleAtomPair S₁ S₂ u z ↦ p.left = k),
        ENNReal.ofReal (ν p.left * lam p.right /
          overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
          Measure.dirac (u p.left)) =
      ∑ l ∈ overlapRightFiber S₁ S₂ z v,
        ENNReal.ofReal (ν k * lam l / overlapFiberWeight S₁ S₂ u ν v) • Measure.dirac (u k) := by
    refine Finset.sum_bij (fun p _ ↦ p.right) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp
      exact mem_overlapRightFiber_iff.mpr (p.proj_eq.symm.trans (hp.2 ▸ rfl))
    · intro p₁ hp₁ p₂ hp₂ hl; rw [Finset.mem_filter] at hp₁ hp₂
      exact CompatibleAtomPair.ext (hp₁.2.trans hp₂.2.symm) hl
    · intro l hl
      exact ⟨⟨k, l, (mem_overlapRightFiber_iff.mp hl).symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp; rw [Finset.mem_filter] at hp; rw [hp.2]
  rw [hbij, finset_sum_smul_measure]
  have hθ : 0 < overlapFiberWeight S₁ S₂ u ν v :=
    overlapFiberWeight_pos hν (mem_overlapImage_iff.mpr ⟨k, rfl⟩)
  have hsum_w :
      (∑ l ∈ overlapRightFiber S₁ S₂ z v,
        ENNReal.ofReal (ν k * lam l / overlapFiberWeight S₁ S₂ u ν v)) =
      ENNReal.ofReal (ν k) := by
    rw [← ENNReal.ofReal_sum_of_nonneg
      fun l _ ↦ div_nonneg (mul_nonneg (hν k).le (hlam l)) hθ.le]
    congr 1
    calc ∑ l ∈ overlapRightFiber S₁ S₂ z v, ν k * lam l / overlapFiberWeight S₁ S₂ u ν v
        = (ν k / overlapFiberWeight S₁ S₂ u ν v) * ∑ l ∈ overlapRightFiber S₁ S₂ z v, lam l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ν k := by
            rw [sum_overlapRightFiber_eq_overlapFiberWeight (fun j ↦ (hν j).le) hlam hmatch v,
              div_mul_cancel₀ (ν k) hθ.ne']
  rw [hsum_w]

/-- The `S₂`-marginal of `atomicGluePairMeasure S₁ S₂ u ν z lam` recovers `atomicMeasure lam z`. -/
theorem map_subsetProj_right_atomicGluePairMeasure {S₁ S₂ : Finset σ} {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} {ν : Fin s → ℝ} (hν : ∀ k, 0 < ν k)
    {z : Fin r → (S₂ → ℝ)} {lam : Fin r → ℝ} (hlam : ∀ l, 0 < lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right)) :
    (atomicGluePairMeasure S₁ S₂ u ν z lam).map (subsetProj Finset.subset_union_right) =
      atomicMeasure lam z := by
  classical
  have hmeas := measurable_subsetProj (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
  rw [atomicGluePairMeasure_eq_atomicMeasure_compatiblePair, atomicMeasure_map _ _ hmeas,
    atomicMeasure_def, atomicMeasure_def]
  have hproj :
      (∑ p : CompatibleAtomPair S₁ S₂ u z,
        ENNReal.ofReal (ν p.left * lam p.right /
          overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
          Measure.dirac ((subsetProj Finset.subset_union_right ∘
            fun q : CompatibleAtomPair S₁ S₂ u z ↦ glueVec S₁ S₂ (u q.left) (z q.right)) p)) =
      ∑ p : CompatibleAtomPair S₁ S₂ u z,
        ENNReal.ofReal (ν p.left * lam p.right /
          overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
          Measure.dirac (z p.right) :=
    Finset.sum_congr rfl fun p _ ↦ by
      simp only [Function.comp_apply, subsetProj_glueVec_right p.proj_eq]
  rw [hproj, ← Finset.sum_fiberwise (Finset.univ : Finset (CompatibleAtomPair S₁ S₂ u z))
    (fun p ↦ p.right)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let v : ↥(S₁ ∩ S₂) → ℝ := subsetProj Finset.inter_subset_right (z l)
  have hbij :
      (∑ p ∈ Finset.univ.filter (fun p : CompatibleAtomPair S₁ S₂ u z ↦ p.right = l),
        ENNReal.ofReal (ν p.left * lam p.right /
          overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
          Measure.dirac (z p.right)) =
      ∑ k ∈ overlapLeftFiber S₁ S₂ u v,
        ENNReal.ofReal (ν k * lam l / overlapFiberWeight S₁ S₂ u ν v) • Measure.dirac (z l) := by
    refine Finset.sum_bij (fun p _ ↦ p.left) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp
      exact mem_overlapLeftFiber_iff.mpr (p.proj_eq.trans (hp.2 ▸ rfl))
    · intro p₁ hp₁ p₂ hp₂ hk; rw [Finset.mem_filter] at hp₁ hp₂
      exact CompatibleAtomPair.ext hk (hp₁.2.trans hp₂.2.symm)
    · intro k hk
      exact ⟨⟨k, l, mem_overlapLeftFiber_iff.mp hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp; rw [Finset.mem_filter] at hp; rw [p.proj_eq, hp.2]
  rw [hbij, finset_sum_smul_measure]
  have hθ : 0 < overlapFiberWeight S₁ S₂ u ν v :=
    overlapFiberWeight_pos hν (mem_overlapImage_of_right (fun k ↦ (hν k).le) hlam hmatch l)
  have hsum_w :
      (∑ k ∈ overlapLeftFiber S₁ S₂ u v,
        ENNReal.ofReal (ν k * lam l / overlapFiberWeight S₁ S₂ u ν v)) =
      ENNReal.ofReal (lam l) := by
    rw [← ENNReal.ofReal_sum_of_nonneg
      fun k _ ↦ div_nonneg (mul_nonneg (hν k).le (hlam l).le) hθ.le]
    congr 1
    calc ∑ k ∈ overlapLeftFiber S₁ S₂ u v, ν k * lam l / overlapFiberWeight S₁ S₂ u ν v
        = (lam l / overlapFiberWeight S₁ S₂ u ν v) * ∑ k ∈ overlapLeftFiber S₁ S₂ u v, ν k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = lam l := by rw [← overlapFiberWeight_def, div_mul_cancel₀ (lam l) hθ.ne']
  rw [hsum_w]

/-- **Pairwise atomic gluing**: given injective positive-weight atomic measures `atomicMeasure ν u`
on `S₁ → ℝ` and `atomicMeasure lam z` on `S₂ → ℝ` whose `S₁ ∩ S₂`-marginals match, there exist
`count ≥ max s r` pairwise distinct atoms on `↥(S₁ ∪ S₂) → ℝ` with strictly positive weights whose
atomic measure equals `atomicGluePairMeasure S₁ S₂ u ν z lam`, projects to `atomicMeasure ν u` and
`atomicMeasure lam z`, and has range equal to the exact fiber product of `Set.range u` and
`Set.range z`. -/
theorem exists_atomic_gluing_pair (S₁ S₂ : Finset σ) {s r : ℕ}
    {u : Fin s → (S₁ → ℝ)} (hu : Function.Injective u)
    {ν : Fin s → ℝ} (hν : ∀ k, 0 < ν k)
    {z : Fin r → (S₂ → ℝ)} (hz : Function.Injective z)
    {lam : Fin r → ℝ} (hlam : ∀ l, 0 < lam l)
    (hmatch :
      (atomicMeasure ν u).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure lam z).map (subsetProj Finset.inter_subset_right)) :
    ∃ (count : ℕ) (atoms : Fin count → (↥(S₁ ∪ S₂) → ℝ)) (weights : Fin count → ℝ),
      max s r ≤ count ∧
      Function.Injective atoms ∧
      (∀ a, 0 < weights a) ∧
      atomicMeasure weights atoms = atomicGluePairMeasure S₁ S₂ u ν z lam ∧
      (atomicMeasure weights atoms).map (subsetProj Finset.subset_union_left) =
        atomicMeasure ν u ∧
      (atomicMeasure weights atoms).map (subsetProj Finset.subset_union_right) =
        atomicMeasure lam z ∧
      Set.range atoms =
        {w | subsetProj Finset.subset_union_left w ∈ Set.range u ∧
          subsetProj Finset.subset_union_right w ∈ Set.range z} := by
  let count := Fintype.card (CompatibleAtomPair S₁ S₂ u z)
  let e : CompatibleAtomPair S₁ S₂ u z ≃ Fin count :=
    Fintype.equivFin (CompatibleAtomPair S₁ S₂ u z)
  let atoms : Fin count → (↥(S₁ ∪ S₂) → ℝ) :=
    fun a ↦ glueVec S₁ S₂ (u (e.symm a).left) (z (e.symm a).right)
  let weights : Fin count → ℝ := fun a ↦
    ν (e.symm a).left * lam (e.symm a).right /
      overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u (e.symm a).left))
  have hs_le : s ≤ count := by
    let injL : Fin s → CompatibleAtomPair S₁ S₂ u z := fun k ↦
      let hne := overlapRightFiber_nonempty hν (fun l ↦ (hlam l).le) hmatch
        (mem_overlapImage_iff.mpr ⟨k, rfl⟩)
      ⟨k, hne.choose, (mem_overlapRightFiber_iff.mp hne.choose_spec).symm⟩
    have hinjL : Function.Injective injL := fun k₁ k₂ h ↦
      congrArg (fun p : CompatibleAtomPair S₁ S₂ u z ↦ p.left) h
    simpa [count] using Fintype.card_le_of_injective injL hinjL
  have hr_le : r ≤ count := by
    let injR : Fin r → CompatibleAtomPair S₁ S₂ u z := fun l ↦
      have himg : subsetProj Finset.inter_subset_right (z l) ∈ overlapImage S₁ S₂ u :=
        mem_overlapImage_of_right (fun k ↦ (hν k).le) hlam hmatch l
      let k := (mem_overlapImage_iff.mp himg).choose
      ⟨k, l, (mem_overlapImage_iff.mp himg).choose_spec⟩
    have hinjR : Function.Injective injR := fun l₁ l₂ h ↦
      congrArg (fun p : CompatibleAtomPair S₁ S₂ u z ↦ p.right) h
    simpa [count] using Fintype.card_le_of_injective injR hinjR
  have hatoms_inj : Function.Injective atoms := by
    intro a₁ a₂ ha
    have hL := congrArg (subsetProj Finset.subset_union_left) ha
    have hR := congrArg (subsetProj Finset.subset_union_right) ha
    simp only [atoms, subsetProj_glueVec_left, subsetProj_glueVec_right (e.symm a₁).proj_eq,
      subsetProj_glueVec_right (e.symm a₂).proj_eq] at hL hR
    exact e.symm.injective (CompatibleAtomPair.ext (hu hL) (hz hR))
  have hweights_pos : ∀ a, 0 < weights a := fun a ↦
    div_pos (mul_pos (hν _) (hlam _))
      (overlapFiberWeight_pos hν (mem_overlapImage_iff.mpr ⟨(e.symm a).left, rfl⟩))
  have hmeas_eq : atomicMeasure weights atoms = atomicGluePairMeasure S₁ S₂ u ν z lam := by
    rw [atomicGluePairMeasure_eq_atomicMeasure_compatiblePair, atomicMeasure_def, atomicMeasure_def]
    exact e.symm.sum_comp (fun p : CompatibleAtomPair S₁ S₂ u z ↦
      ENNReal.ofReal (ν p.left * lam p.right /
        overlapFiberWeight S₁ S₂ u ν (subsetProj Finset.inter_subset_left (u p.left))) •
        Measure.dirac (glueVec S₁ S₂ (u p.left) (z p.right)))
  have hmapL := hmeas_eq ▸ map_subsetProj_left_atomicGluePairMeasure
    hν (fun l ↦ (hlam l).le) hmatch
  have hmapR := hmeas_eq ▸ map_subsetProj_right_atomicGluePairMeasure hν hlam hmatch
  have hrange :
      Set.range atoms =
        {w | subsetProj Finset.subset_union_left w ∈ Set.range u ∧
          subsetProj Finset.subset_union_right w ∈ Set.range z} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨(e.symm a).left, ?_⟩, ⟨(e.symm a).right, ?_⟩⟩
      · exact (subsetProj_glueVec_left S₁ S₂ _ _).symm
      · exact (subsetProj_glueVec_right (e.symm a).proj_eq).symm
    · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      have hkl : subsetProj Finset.inter_subset_left (u k) =
          subsetProj Finset.inter_subset_right (z l) := by
        rw [hk, hl, subsetProj_comp, subsetProj_comp]
      refine ⟨e ⟨k, l, hkl⟩, ?_⟩
      dsimp only [atoms]
      rw [Equiv.symm_apply_apply]
      exact (eq_glueVec_of_subsetProj hk.symm hl.symm).symm
  exact ⟨count, atoms, weights, max_le hs_le hr_le, hatoms_inj, hweights_pos,
    hmeas_eq, hmapL, hmapR, hrange⟩

end PairwiseOverlap

/-! ### 2. Inductive Atomic Assembly under Running Intersection and Maximal Support -/

section InductiveGluing

variable {σ : Type*}

/-- Marginal-consistent predecessor witnesses imply `HasRunningIntersection`. -/
theorem HasRunningIntersection.of_marginalConsistent [DecidableEq σ] {m : ℕ}
    {Δ : Fin m → Finset σ} {r : Fin m → ℕ}
    {z : ∀ i : Fin m, Fin (r i) → (Δ i → ℝ)} {lam : ∀ i : Fin m, Fin (r i) → ℝ}
    (hcons : ∀ i : Fin m, 0 < i.1 → ∃ j : Fin m, j < i ∧
      Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j ∧
      (atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure (lam j) (z j)).map (subsetProj Finset.inter_subset_right)) :
    HasRunningIntersection Δ := by
  rw [hasRunningIntersection_iff]
  intro i hi
  obtain ⟨j, hj, hsub, _⟩ := hcons i hi
  exact ⟨j, hj, hsub⟩

private lemma partialCliqueUnion_zero_of_pos [DecidableEq σ] {m : ℕ} (hm : 0 < m)
    (Δ : Fin m → Finset σ) :
    partialCliqueUnion Δ ⟨0, hm⟩ = Δ ⟨0, hm⟩ := by
  have : NeZero m := ⟨hm.ne'⟩
  simp

private lemma exists_atomic_gluing_prefix [DecidableEq σ] {m : ℕ} (Δ : Fin m → Finset σ)
    {r : Fin m → ℕ} {z : ∀ i : Fin m, Fin (r i) → (Δ i → ℝ)}
    (hz : ∀ i, Function.Injective (z i))
    {lam : ∀ i : Fin m, Fin (r i) → ℝ} (hlam : ∀ i l, 0 < lam i l)
    (hcons : ∀ i : Fin m, 0 < i.1 → ∃ j : Fin m, j < i ∧
      Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j ∧
      (atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure (lam j) (z j)).map (subsetProj Finset.inter_subset_right)) :
    ∀ (k : ℕ) (hk : k < m),
      ∃ (count : ℕ) (atoms : Fin count → (partialCliqueUnion Δ ⟨k, hk⟩ → ℝ))
        (weights : Fin count → ℝ),
        (∀ (i : Fin m), i.1 ≤ k → r i ≤ count) ∧
        Function.Injective atoms ∧
        (∀ a, 0 < weights a) ∧
        (∀ (i : Fin m) (hi : i.1 ≤ k),
          (atomicMeasure weights atoms).map (subsetProj (subset_partialCliqueUnion_of_le Δ hi)) =
            atomicMeasure (lam i) (z i)) ∧
        Set.range atoms =
          {w : partialCliqueUnion Δ ⟨k, hk⟩ → ℝ |
            ∀ (i : Fin m) (hi : i.1 ≤ k),
              subsetProj (subset_partialCliqueUnion_of_le Δ hi) w ∈ Set.range (z i)} := by
  intro k
  induction k with
  | zero =>
    intro hm
    let i₀ : Fin m := ⟨0, hm⟩
    have hU0 : partialCliqueUnion Δ i₀ = Δ i₀ := partialCliqueUnion_zero_of_pos hm Δ
    let atoms : Fin (r i₀) → (partialCliqueUnion Δ i₀ → ℝ) :=
      fun a ↦ subsetProj hU0.subset (z i₀ a)
    refine ⟨r i₀, atoms, lam i₀, ?_, ?_, hlam i₀, ?_, ?_⟩
    · intro i hi; rw [show i = i₀ from Fin.ext (Nat.le_zero.mp hi)]
    · intro a₁ a₂ ha
      have ha' := congrArg (subsetProj hU0.symm.subset) ha
      simp only [atoms, subsetProj_comp, subsetProj_id] at ha'
      exact hz i₀ ha'
    · intro i hi
      obtain rfl : i = i₀ := Fin.ext (Nat.le_zero.mp hi)
      rw [atomicMeasure_map (lam i₀) atoms (measurable_subsetProj _)]
      congr 1
      ext a t
      simp [atoms, subsetProj_apply]
    · ext w; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, fun hw ↦ ?_⟩
      · rintro ⟨a, rfl⟩ i hi
        obtain rfl : i = i₀ := Fin.ext (Nat.le_zero.mp hi)
        exact ⟨a, by ext t; simp [atoms, subsetProj_apply]⟩
      · obtain ⟨a, ha⟩ := hw i₀ le_rfl
        exact ⟨a, funext fun t ↦ by
          simpa [atoms, subsetProj_apply] using congrFun ha ⟨t.1, hU0.subset t.2⟩⟩
  | succ k ih =>
    intro hk1
    have hk : k < m := Nat.lt_of_succ_lt hk1
    obtain ⟨count_prev, atoms_prev, weights_prev, hr_prev, hatoms_prev_inj, hweights_prev_pos,
        hmarg_prev, hrange_prev⟩ := ih hk
    let iPrev : Fin m := ⟨k, hk⟩
    let i : Fin m := ⟨k + 1, hk1⟩
    let UPrev := partialCliqueUnion Δ iPrev
    let UNext := partialCliqueUnion Δ i
    have hUNext : UNext = UPrev ∪ Δ i := partialCliqueUnion_succ Δ (i := iPrev) hk1
    have hUPrev_Iio : UPrev = (Finset.Iio i).biUnion Δ :=
      partialCliqueUnion_pred_eq_biUnion_Iio Δ (i := i) (Nat.succ_pos k)
    obtain ⟨j, hj_lt, hinter_sub, hmatch_ij⟩ := hcons i (Nat.succ_pos k)
    have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp hj_lt
    have hsub_inter_j : UPrev ∩ Δ i ⊆ Δ j := fun x hx ↦ by
      rw [Finset.mem_inter, hUPrev_Iio] at hx
      exact hinter_sub (Finset.mem_inter.mpr ⟨hx.2, hx.1⟩)
    have hsub_j_UPrev : Δ j ⊆ UPrev := subset_partialCliqueUnion_of_le Δ hj_le
    have hsub_inter_ij : UPrev ∩ Δ i ⊆ Δ i ∩ Δ j :=
      Finset.subset_inter Finset.inter_subset_right hsub_inter_j
    have hmatch_prev :
        (atomicMeasure weights_prev atoms_prev).map (subsetProj Finset.inter_subset_left) =
          (atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_right) := by
      calc (atomicMeasure weights_prev atoms_prev).map
              (subsetProj (Finset.inter_subset_left (s₁ := UPrev) (s₂ := Δ i)))
          = (atomicMeasure (lam j) (z j)).map (subsetProj hsub_inter_j) := by
            rw [← hmarg_prev j hj_le,
              map_subsetProj_comp (atomicMeasure weights_prev atoms_prev) hsub_inter_j hsub_j_UPrev]
        _ = ((atomicMeasure (lam j) (z j)).map (subsetProj Finset.inter_subset_right)).map
              (subsetProj hsub_inter_ij) := by
            rw [map_subsetProj_comp (atomicMeasure (lam j) (z j)) hsub_inter_ij
              Finset.inter_subset_right]
        _ = ((atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_left)).map
              (subsetProj hsub_inter_ij) := by rw [hmatch_ij]
        _ = (atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_right) := by
            rw [map_subsetProj_comp (atomicMeasure (lam i) (z i)) hsub_inter_ij
              Finset.inter_subset_left]
    obtain ⟨count_pair, atoms_pair, weights_pair, hmax_pair, hatoms_pair_inj, hweights_pair_pos,
        _, hmapL_pair, hmapR_pair, hrange_pair⟩ :=
      exists_atomic_gluing_pair UPrev (Δ i) hatoms_prev_inj hweights_prev_pos
        (hz i) (hlam i) hmatch_prev
    let atoms_next : Fin count_pair → (UNext → ℝ) :=
      fun a ↦ subsetProj hUNext.subset (atoms_pair a)
    refine ⟨count_pair, atoms_next, weights_pair, ?_, ?_, hweights_pair_pos, ?_, ?_⟩
    · intro i' hi'
      rcases Nat.lt_or_eq_of_le hi' with hlt | heq
      · exact (hr_prev i' (Nat.lt_succ_iff.mp hlt)).trans (le_trans (le_max_left _ _) hmax_pair)
      · rw [show i' = i from Fin.ext heq]; exact le_trans (le_max_right _ _) hmax_pair
    · intro a₁ a₂ ha
      have ha' := congrArg (subsetProj hUNext.symm.subset) ha
      simp only [atoms_next, subsetProj_comp, subsetProj_id] at ha'
      exact hatoms_pair_inj ha'
    · intro i' hi'
      have hcast : atomicMeasure weights_pair atoms_next =
          (atomicMeasure weights_pair atoms_pair).map (subsetProj hUNext.subset) :=
        (atomicMeasure_map weights_pair atoms_pair (measurable_subsetProj _)).symm
      rw [hcast, map_subsetProj_comp]
      rcases Nat.lt_or_eq_of_le hi' with hlt | heq
      · have hi'le : i'.1 ≤ k := Nat.lt_succ_iff.mp hlt
        rw [← map_subsetProj_comp (atomicMeasure weights_pair atoms_pair)
          (subset_partialCliqueUnion_of_le Δ hi'le) Finset.subset_union_left,
          hmapL_pair, hmarg_prev i' hi'le]
      · obtain rfl : i' = i := Fin.ext heq; exact hmapR_pair
    · ext w; simp only [Set.mem_range, Set.mem_ofPred_eq]
      let w' : ↥(UPrev ∪ Δ i) → ℝ := subsetProj hUNext.symm.subset w
      have hw_iff : (∃ a, atoms_next a = w) ↔ w' ∈ Set.range atoms_pair :=
        ⟨fun ⟨a, h⟩ ↦ ⟨a, funext fun t ↦ by
            simpa [w', atoms_next, subsetProj_apply] using
              congrFun h ⟨t.1, hUNext.symm.subset t.2⟩⟩,
          fun ⟨a, ha⟩ ↦ ⟨a, funext fun t ↦ by
            simpa [w', atoms_next, subsetProj_apply] using congrFun ha ⟨t.1, hUNext.subset t.2⟩⟩⟩
      rw [hw_iff, hrange_pair]
      simp only [Set.mem_ofPred_eq, hrange_prev, Set.mem_range]
      refine ⟨fun ⟨hwL, hwR⟩ i' hi' ↦ ?_, fun hw_all ↦ ⟨fun i' hi' ↦ ?_, ?_⟩⟩
      · rcases Nat.lt_or_eq_of_le hi' with hlt | heq
        · simpa [w', subsetProj_comp] using hwL i' (Nat.lt_succ_iff.mp hlt)
        · obtain rfl : i' = i := Fin.ext heq; simpa [w', subsetProj_comp] using hwR
      · simpa [w', subsetProj_comp] using hw_all i' (Nat.le_trans hi' (Nat.le_succ k))
      · simpa [w', subsetProj_comp] using hw_all i le_rfl

/-- **Inductive atomic assembly under running intersection**: given a clique cover `Δ` of
`[Fintype σ]` (`0 < m`), injective positive-weight local atomic measures
`atomicMeasure (lam i) (z i)` on each clique `Δ i`, and running-intersection-compatible pairwise
overlap matching `hcons`, there exist `count : ℕ` with `∀ i, r i ≤ count`, pairwise distinct
global atoms `atoms : Fin count → σ → ℝ`, and strictly positive weights `weights : Fin count → ℝ`
such that `atomicMeasure weights atoms` projects to `atomicMeasure (lam i) (z i)` on every clique
`Δ i`, and `Set.range atoms` equals the full fiber product
`{x : σ → ℝ | ∀ i, globalProj (Δ i) x ∈ Set.range (z i)}`. -/
theorem exists_atomic_gluing_rip [Fintype σ] [DecidableEq σ] {m : ℕ} (hm : 0 < m)
    (Δ : Fin m → Finset σ) (hcov : IsCliqueCover Δ)
    {r : Fin m → ℕ} {z : ∀ i : Fin m, Fin (r i) → (Δ i → ℝ)}
    (hz : ∀ i, Function.Injective (z i))
    {lam : ∀ i : Fin m, Fin (r i) → ℝ} (hlam : ∀ i l, 0 < lam i l)
    (hcons : ∀ i : Fin m, 0 < i.1 → ∃ j : Fin m, j < i ∧
      Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j ∧
      (atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure (lam j) (z j)).map (subsetProj Finset.inter_subset_right)) :
    ∃ (count : ℕ) (atoms : Fin count → σ → ℝ) (weights : Fin count → ℝ),
      (∀ i : Fin m, r i ≤ count) ∧
      Function.Injective atoms ∧
      (∀ a, 0 < weights a) ∧
      (∀ i : Fin m, (atomicMeasure weights atoms).map (globalProj (Δ i)) =
        atomicMeasure (lam i) (z i)) ∧
      Set.range atoms = {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ Set.range (z i)} := by
  have hk_last : m - 1 < m := Nat.sub_lt hm zero_lt_one
  obtain ⟨count, atoms_last, weights, hcount, hatoms_last_inj, hweights_pos, hmarg_last,
      hrange_last⟩ :=
    exists_atomic_gluing_prefix Δ hz hlam hcons (m - 1) hk_last
  let last : Fin m := ⟨m - 1, hk_last⟩
  have hlast_univ : partialCliqueUnion Δ last = Finset.univ :=
    partialCliqueUnion_last_eq_univ hcov hm
  let liftUniv : (partialCliqueUnion Δ last → ℝ) → (σ → ℝ) :=
    fun w s ↦ w ⟨s, hlast_univ.symm ▸ Finset.mem_univ s⟩
  have hmeas_lift : Measurable liftUniv :=
    measurable_pi_iff.mpr fun s ↦
      measurable_pi_apply (⟨s, hlast_univ.symm ▸ Finset.mem_univ s⟩ : partialCliqueUnion Δ last)
  let atoms : Fin count → σ → ℝ := fun a ↦ liftUniv (atoms_last a)
  have hatoms_inj : Function.Injective atoms := fun _ _ ha ↦
    hatoms_last_inj (funext fun t ↦ congrFun ha t.1)
  have hle_last : ∀ i : Fin m, i.1 ≤ m - 1 := fun i ↦ Nat.le_sub_one_of_lt i.isLt
  have hproj_lift : ∀ i : Fin m,
      globalProj (Δ i) ∘ liftUniv =
        subsetProj (subset_partialCliqueUnion_of_le Δ (hle_last i)) := fun i ↦
    funext fun w ↦ funext fun t ↦ by simp [liftUniv, globalProj_apply, subsetProj_apply]
  have hmarg : ∀ i : Fin m,
      (atomicMeasure weights atoms).map (globalProj (Δ i)) = atomicMeasure (lam i) (z i) := by
    intro i
    rw [show atomicMeasure weights atoms = (atomicMeasure weights atoms_last).map liftUniv from
      (atomicMeasure_map weights atoms_last hmeas_lift).symm,
      Measure.map_map (measurable_globalProj (Δ i)) hmeas_lift, hproj_lift i]
    exact hmarg_last i (hle_last i)
  have hrange :
      Set.range atoms = {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ Set.range (z i)} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩ i
      have ha_mem : atoms_last a ∈ Set.range atoms_last := ⟨a, rfl⟩
      rw [hrange_last] at ha_mem
      have h := ha_mem i (hle_last i)
      rwa [← hproj_lift i] at h
    · intro hx
      let w : partialCliqueUnion Δ last → ℝ := globalProj (partialCliqueUnion Δ last) x
      have hw_mem : w ∈ Set.range atoms_last := by
        rw [hrange_last]
        intro i hi
        have hproj : subsetProj (subset_partialCliqueUnion_of_le Δ hi) w = globalProj (Δ i) x := by
          ext t
          simp [w, subsetProj_apply, globalProj_apply]
        rw [hproj]
        exact hx i
      obtain ⟨a, ha⟩ := hw_mem
      refine ⟨a, ?_⟩
      ext s
      have hs := congrFun ha ⟨s, hlast_univ.symm ▸ Finset.mem_univ s⟩
      simpa [atoms, liftUniv, w, globalProj_apply] using hs
  exact ⟨count, atoms, weights, fun i ↦ hcount i (hle_last i), hatoms_inj, hweights_pos,
    hmarg, hrange⟩

/-- **Maximality of support (measure-null complement)**: any measure `μ'` on `σ → ℝ` whose
clique marginals equal `atomicMeasure (lam i) (z i)` assigns measure zero to the complement of
the glued atom set `Set.range atoms`. -/
theorem maximal_atomic_gluing_support {m count : ℕ} {Δ : Fin m → Finset σ}
    {r : Fin m → ℕ} {z : ∀ i : Fin m, Fin (r i) → (Δ i → ℝ)}
    {lam : ∀ i : Fin m, Fin (r i) → ℝ} {atoms : Fin count → σ → ℝ}
    (hrange : Set.range atoms = {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ Set.range (z i)})
    {μ' : Measure (σ → ℝ)}
    (hμ' : ∀ i : Fin m, μ'.map (globalProj (Δ i)) = atomicMeasure (lam i) (z i)) :
    μ' (Set.range atoms)ᶜ = 0 := by
  have hcompl : (Set.range atoms)ᶜ =
      ⋃ i : Fin m, (globalProj (Δ i)) ⁻¹' (Set.range (z i))ᶜ := by
    ext x
    simp [hrange]
  rw [hcompl, measure_iUnion_null_iff]
  intro i
  have hmeas_set : MeasurableSet (Set.range (z i))ᶜ :=
    (Set.finite_range (z i)).measurableSet.compl
  rw [← Measure.map_apply (measurable_globalProj (Δ i)) hmeas_set, hμ' i]
  exact atomicMeasure_compl_range_eq_zero (lam i) (z i)

/-- **Maximality of support for atomic representing measures**: any positive-weight atomic measure
`atomicMeasure w' pts'` on `σ → ℝ` having the same clique marginals as the glued measure satisfies
`Set.range pts' ⊆ Set.range atoms`. -/
theorem range_subset_of_atomic_gluing_max {m count : ℕ} {Δ : Fin m → Finset σ}
    {r : Fin m → ℕ} {z : ∀ i : Fin m, Fin (r i) → (Δ i → ℝ)}
    {lam : ∀ i : Fin m, Fin (r i) → ℝ} {atoms : Fin count → σ → ℝ}
    (hrange : Set.range atoms = {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ Set.range (z i)})
    {ι : Type*} [Fintype ι] {w' : ι → ℝ} (hw' : ∀ b, 0 < w' b) {pts' : ι → σ → ℝ}
    (hμ' : ∀ i : Fin m, (atomicMeasure w' pts').map (globalProj (Δ i)) =
      atomicMeasure (lam i) (z i)) :
    Set.range pts' ⊆ Set.range atoms := by
  rintro _ ⟨b, rfl⟩
  rw [hrange]
  intro i
  by_contra hnot
  have hmap := hμ' i
  rw [atomicMeasure_map w' pts' (measurable_globalProj (Δ i))] at hmap
  let y : Δ i → ℝ := globalProj (Δ i) (pts' b)
  have hpt := congrArg (fun μ : Measure (Δ i → ℝ) ↦ μ {y}) hmap
  have hmeas_y : MeasurableSet ({y} : Set (Δ i → ℝ)) := measurableSet_singleton y
  have hlhs_pos : 0 < atomicMeasure w' (globalProj (Δ i) ∘ pts') {y} := by
    rw [atomicMeasure_apply w' (globalProj (Δ i) ∘ pts') hmeas_y]
    have hsingle : ENNReal.ofReal (w' b) ≤
        ∑ j : ι, ENNReal.ofReal (w' j) * ({y} : Set (Δ i → ℝ)).indicator 1
          ((globalProj (Δ i) ∘ pts') j) := by
      have hterm : ENNReal.ofReal (w' b) =
          ENNReal.ofReal (w' b) * ({y} : Set (Δ i → ℝ)).indicator 1
            ((globalProj (Δ i) ∘ pts') b) := by
        simp [y]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun j ↦ ENNReal.ofReal (w' j) *
          ({y} : Set (Δ i → ℝ)).indicator 1 ((globalProj (Δ i) ∘ pts') j))
        (fun _ _ ↦ zero_le) (Finset.mem_univ b)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hw' b)) hsingle
  have hrhs_zero : atomicMeasure (lam i) (z i) {y} = 0 := by
    have hsub : ({y} : Set (Δ i → ℝ)) ⊆ (Set.range (z i))ᶜ :=
      Set.singleton_subset_iff.mpr hnot
    exact measure_mono_null hsub (atomicMeasure_compl_range_eq_zero (lam i) (z i))
  rw [hpt, hrhs_zero] at hlhs_pos
  exact lt_irrefl 0 hlhs_pos

end InductiveGluing

/-! ### 3. Concrete `Fin 3` Witness -/

section Witness

private lemma fin3_vec_eq_of_coords {x : Fin 3 → ℝ} {a b c : ℝ}
    (h0 : x 0 = a) (h1 : x 1 = b) (h2 : x 2 = c) :
    x = ![a, b, c] := by
  ext s
  fin_cases s <;> simp [h0, h1, h2]

/-- Concrete `Fin 3` witness of `exists_atomic_gluing_rip` for the 2-clique chain
`Δ = ![{0, 1}, {1, 2}]` with clique atoms `{(1, 0), (-1, 0)}` and `{(0, 1), (0, -1)}` and
weights `[1/2, 1/2]`: recovers `count = 4` (`2 ≤ count`), injective atoms with positive weights
whose marginals recover both clique measures, and `Set.range atoms` equal to the four points
`{![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1]}`. -/
private theorem exists_atomic_gluing_fin3_chain_witness :
    let Δ : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
    let z : ∀ i : Fin 2, Fin 2 → (Δ i → ℝ) := fun i ↦ match i with
      | ⟨0, _⟩ => ![globalProj (Δ 0) ![1, 0, 0], globalProj (Δ 0) ![-1, 0, 0]]
      | ⟨1, _⟩ => ![globalProj (Δ 1) ![0, 0, 1], globalProj (Δ 1) ![0, 0, -1]]
    let lam : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    ∃ (count : ℕ) (atoms : Fin count → Fin 3 → ℝ) (weights : Fin count → ℝ),
      count = 4 ∧
      2 ≤ count ∧
      Function.Injective atoms ∧
      (∀ a, 0 < weights a) ∧
      (∀ i : Fin 2, (atomicMeasure weights atoms).map (globalProj (Δ i)) =
        atomicMeasure (lam i) (z i)) ∧
      Set.range atoms = {![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1]} := by
  intro Δ z lam
  have hcov : IsCliqueCover Δ := by
    rw [isCliqueCover_iff]
    decide
  have hz : ∀ i : Fin 2, Function.Injective (z i) := by
    intro i a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b
    · rfl
    · have h0 := congrFun hab ⟨0, by decide⟩; simp [z, globalProj_apply] at h0; norm_num at h0
    · have h0 := congrFun hab ⟨0, by decide⟩; simp [z, globalProj_apply] at h0; norm_num at h0
    · rfl
    · rfl
    · have h2 := congrFun hab ⟨2, by decide⟩; simp [z, globalProj_apply] at h2; norm_num at h2
    · have h2 := congrFun hab ⟨2, by decide⟩; simp [z, globalProj_apply] at h2; norm_num at h2
    · rfl
  have hlam : ∀ i l, 0 < lam i l := fun _ l ↦ by fin_cases l <;> norm_num [lam]
  have hcons : ∀ i : Fin 2, 0 < i.1 → ∃ j : Fin 2, j < i ∧
      Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j ∧
      (atomicMeasure (lam i) (z i)).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure (lam j) (z j)).map (subsetProj Finset.inter_subset_right) := by
    intro i hi; fin_cases i
    · exact absurd hi (by decide)
    · refine ⟨0, by decide, by decide, ?_⟩
      rw [atomicMeasure_map (lam 1) (z 1) (measurable_subsetProj _),
        atomicMeasure_map (lam 0) (z 0) (measurable_subsetProj _)]
      have hsub10 : ∀ s ∈ Δ 1 ∩ Δ 0, s = 1 := by decide
      have hz1 : ∀ l : Fin 2,
          (subsetProj (Finset.inter_subset_left (s₁ := Δ 1) (s₂ := Δ 0)) ∘ z 1) l =
            fun _ : ↥(Δ 1 ∩ Δ 0) ↦ (0 : ℝ) := fun l ↦ by
        ext ⟨s, hs⟩; obtain rfl := hsub10 s hs
        fin_cases l <;> simp [z, subsetProj_apply, globalProj_apply]
      have hz0 : ∀ k : Fin 2,
          (subsetProj (Finset.inter_subset_right (s₁ := Δ 1) (s₂ := Δ 0)) ∘ z 0) k =
            fun _ : ↥(Δ 1 ∩ Δ 0) ↦ (0 : ℝ) := fun k ↦ by
        ext ⟨s, hs⟩; obtain rfl := hsub10 s hs
        fin_cases k <;> simp [z, subsetProj_apply, globalProj_apply]
      rw [atomicMeasure_def, atomicMeasure_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hz1 k, hz0 k]
  obtain ⟨count, atoms, weights, hcount, hatoms_inj, hweights_pos, hmarg, hrange⟩ :=
    exists_atomic_gluing_rip (by decide : 0 < 2) Δ hcov hz hlam hcons
  have hrange_eq :
      Set.range atoms = {![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1]} := by
    rw [hrange]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases hx 0 with ⟨k, hk⟩; rcases hx 1 with ⟨l, hl⟩
      have h0 : x 0 = 1 ∨ x 0 = -1 := by
        fin_cases k
        · exact Or.inl (by simpa [z, globalProj_apply] using (congrFun hk ⟨0, by decide⟩).symm)
        · exact Or.inr (by simpa [z, globalProj_apply] using (congrFun hk ⟨0, by decide⟩).symm)
      have h1 : x 1 = 0 := by
        fin_cases k <;> simpa [z, globalProj_apply] using (congrFun hk ⟨1, by decide⟩).symm
      have h2 : x 2 = 1 ∨ x 2 = -1 := by
        fin_cases l
        · exact Or.inl (by simpa [z, globalProj_apply] using (congrFun hl ⟨2, by decide⟩).symm)
        · exact Or.inr (by simpa [z, globalProj_apply] using (congrFun hl ⟨2, by decide⟩).symm)
      rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
      · exact Or.inl (fin3_vec_eq_of_coords h0 h1 h2)
      · exact Or.inr (Or.inl (fin3_vec_eq_of_coords h0 h1 h2))
      · exact Or.inr (Or.inr (Or.inl (fin3_vec_eq_of_coords h0 h1 h2)))
      · exact Or.inr (Or.inr (Or.inr (fin3_vec_eq_of_coords h0 h1 h2)))
    · have hΔ0 : ∀ s ∈ Δ 0, s = 0 ∨ s = 1 := by decide
      have hΔ1 : ∀ s ∈ Δ 1, s = 1 ∨ s = 2 := by decide
      have hproj0 : ∀ a b c : ℝ,
          globalProj (Δ 0) ![a, 0, c] = globalProj (Δ 0) ![a, 0, b] := fun a b c ↦ by
        ext ⟨s, hs⟩; rcases hΔ0 s hs with rfl | rfl <;> simp [globalProj_apply]
      have hproj1 : ∀ a b c : ℝ,
          globalProj (Δ 1) ![a, 0, c] = globalProj (Δ 1) ![b, 0, c] := fun a b c ↦ by
        ext ⟨s, hs⟩; rcases hΔ1 s hs with rfl | rfl <;> simp [globalProj_apply]
      rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i
      · exact ⟨0, by simpa [z] using (hproj0 1 0 1).symm⟩
      · exact ⟨0, by simpa [z] using (hproj1 1 0 1).symm⟩
      · exact ⟨0, by simpa [z] using (hproj0 1 0 (-1)).symm⟩
      · exact ⟨1, by simpa [z] using (hproj1 1 0 (-1)).symm⟩
      · exact ⟨1, by simpa [z] using (hproj0 (-1) 0 1).symm⟩
      · exact ⟨0, by simpa [z] using (hproj1 (-1) 0 1).symm⟩
      · exact ⟨1, by simpa [z] using (hproj0 (-1) 0 (-1)).symm⟩
      · exact ⟨1, by simpa [z] using (hproj1 (-1) 0 (-1)).symm⟩
  have hcount_eq : count = 4 := by
    classical
    let p₁ : Fin 3 → ℝ := ![1, 0, 1]
    let p₂ : Fin 3 → ℝ := ![1, 0, -1]
    let p₃ : Fin 3 → ℝ := ![-1, 0, 1]
    let p₄ : Fin 3 → ℝ := ![-1, 0, -1]
    let S : Finset (Fin 3 → ℝ) := {p₁, p₂, p₃, p₄}
    have hS_eq : Finset.univ.image atoms = S := by
      apply Finset.coe_injective; push_cast; rw [Set.image_univ, hrange_eq]
      simp [S, p₁, p₂, p₃, p₄]
    have hcard_img : (Finset.univ.image atoms).card = count := by
      rw [Finset.card_image_of_injective Finset.univ hatoms_inj, Finset.card_fin]
    have h12 : p₁ ≠ p₂ := fun h ↦ by have h2 := congrFun h 2; norm_num [p₁, p₂] at h2
    have h13 : p₁ ≠ p₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₃] at h0
    have h14 : p₁ ≠ p₄ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₄] at h0
    have h23 : p₂ ≠ p₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₂, p₃] at h0
    have h24 : p₂ ≠ p₄ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₂, p₄] at h0
    have h34 : p₃ ≠ p₄ := fun h ↦ by have h2 := congrFun h 2; norm_num [p₃, p₄] at h2
    rw [← hcard_img, hS_eq]
    simp [S, h12, h13, h14, h23, h24, h34]
  exact ⟨count, atoms, weights, hcount_eq, hcount 0, hatoms_inj, hweights_pos, hmarg, hrange_eq⟩

end Witness

end PaperLib.Optimization.SparseMoments
