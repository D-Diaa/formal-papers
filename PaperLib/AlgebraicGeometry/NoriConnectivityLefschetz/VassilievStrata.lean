/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.LocusDimension
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Vassiliev Filtration Strata and Simplex Continuity

This module constructs the canonical Vassiliev filtration on the singular convex-hull resolution
over `HomogTupleSpace N d` together with its pullbacks to `V = BaseFib h × RestHyp N d` and the
base-point slice `H = RestHyp N d`, and establishes the geometric, Carathéodory, and continuity
properties needed for the Vassiliev induction:

1. `PaperLib.AlgebraicGeometry.vassilievRank`, `PaperLib.AlgebraicGeometry.vassilievVerDeg`:
   Vassiliev filtration cutoff `R = 2(N - h) + 2` and Hermitian Veronese degree `M = 2 R`.
2. `PaperLib.AlgebraicGeometry.veroneseSimplex`, `PaperLib.AlgebraicGeometry.veroneseBaseSimplex`,
   `PaperLib.AlgebraicGeometry.vassilievLocus`, `PaperLib.AlgebraicGeometry.vassilievHull`,
   `PaperLib.AlgebraicGeometry.vassilievMid`, `PaperLib.AlgebraicGeometry.vassilievZeroSlice`,
   `PaperLib.AlgebraicGeometry.vassilievBadSlice`: canonical Vassiliev filtration strata over
   `HomogTupleSpace N d × VerAmb N M`, closedness, norm bounds, Carathéodory finiteness, convex
   fibers, unique simplex vertices (`PaperLib.AlgebraicGeometry.simplexVertices`), and continuity
   of `canonicalOrderTwoPoly` coefficients on `veroneseSimplex N M s \ veroneseBaseSimplex N M s`.
3. `PaperLib.AlgebraicGeometry.splitVeroneseMap`, `PaperLib.AlgebraicGeometry.sliceVeroneseMap`,
   `PaperLib.AlgebraicGeometry.vassilievLocusV`, `PaperLib.AlgebraicGeometry.vassilievLocusH`,
   `PaperLib.AlgebraicGeometry.vassilievHullV`, `PaperLib.AlgebraicGeometry.vassilievHullH`,
   `PaperLib.AlgebraicGeometry.vassilievMidV`, `PaperLib.AlgebraicGeometry.vassilievMidH`,
   `PaperLib.AlgebraicGeometry.vassilievZeroH`, `PaperLib.AlgebraicGeometry.vassilievBadH`,
   `PaperLib.AlgebraicGeometry.vassilievZeroRawV`, `PaperLib.AlgebraicGeometry.vassilievZeroV`,
   `PaperLib.AlgebraicGeometry.vassilievBadV`: split and base-slice pullback loci together with
   the sheared zero-section loci.

## Main declarations

* `PaperLib.AlgebraicGeometry.vassilievRank`, `PaperLib.AlgebraicGeometry.vassilievVerDeg`:
  Vassiliev filtration cutoff and Hermitian Veronese degree.
* `PaperLib.AlgebraicGeometry.veroneseSimplex`, `PaperLib.AlgebraicGeometry.veroneseBaseSimplex`,
  `PaperLib.AlgebraicGeometry.vassilievLocus`, `PaperLib.AlgebraicGeometry.vassilievHull`,
  `PaperLib.AlgebraicGeometry.mem_veroneseBaseSimplex_iff`,
  `PaperLib.AlgebraicGeometry.mem_vassilievHull_iff`,
  `PaperLib.AlgebraicGeometry.vassilievMid`, `PaperLib.AlgebraicGeometry.vassilievZeroSlice`,
  `PaperLib.AlgebraicGeometry.vassilievBadSlice`: canonical Vassiliev filtration strata over
  `HomogTupleSpace N d × VerAmb N M` and their membership characterizations.
* `PaperLib.AlgebraicGeometry.exists_caratheodory_of_mem_vassilievHull`,
  `PaperLib.AlgebraicGeometry.vassilievHull_fiber_convex`,
  `PaperLib.AlgebraicGeometry.simplexVertices`,
  `PaperLib.AlgebraicGeometry.continuousOn_coeff_canonicalOrderTwoPoly_simplexVertices`,
  `PaperLib.AlgebraicGeometry.vassilievMid_sdiff_subset`: Carathéodory finiteness, convex fibers,
  unique simplex vertices, shear continuity, and difference inclusion.
* `PaperLib.AlgebraicGeometry.splitVeroneseMap`, `PaperLib.AlgebraicGeometry.sliceVeroneseMap`,
  `PaperLib.AlgebraicGeometry.vassilievLocusV`, `PaperLib.AlgebraicGeometry.vassilievLocusH`,
  `PaperLib.AlgebraicGeometry.vassilievHullV`, `PaperLib.AlgebraicGeometry.vassilievHullH`,
  `PaperLib.AlgebraicGeometry.vassilievMidV`, `PaperLib.AlgebraicGeometry.vassilievMidH`,
  `PaperLib.AlgebraicGeometry.vassilievZeroH`, `PaperLib.AlgebraicGeometry.vassilievBadH`,
  `PaperLib.AlgebraicGeometry.vassilievZeroRawV`, `PaperLib.AlgebraicGeometry.vassilievZeroV`,
  `PaperLib.AlgebraicGeometry.vassilievBadV`,
  `PaperLib.AlgebraicGeometry.mem_vassilievBadV_zero_iff`:
  split and slice pullbacks and sheared zero-section loci.
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicGeometry
open scoped Matrix

namespace PaperLib.AlgebraicGeometry

/-! ### Section 1: Vassiliev Degree Parameters -/

section VassilievParams

/-- Filtration cutoff `R = 2(N - h) + 2` for the Vassiliev resolution. -/
def vassilievRank (N h : ℕ) : ℕ :=
  2 * (N - h) + 2

/-- Hermitian Veronese degree `M = 2 R` guaranteeing general position for `2 R ≤ M + 1`. -/
def vassilievVerDeg (N h : ℕ) : ℕ :=
  2 * vassilievRank N h

/-- Definitional formula `vassilievRank N h = 2 * (N - h) + 2`. -/
lemma vassilievRank_eq (N h : ℕ) : vassilievRank N h = 2 * (N - h) + 2 := by rfl

/-- Definitional formula `vassilievVerDeg N h = 2 * vassilievRank N h`. -/
lemma vassilievVerDeg_eq (N h : ℕ) : vassilievVerDeg N h = 2 * vassilievRank N h := by rfl

end VassilievParams

/-! ### Section 2: Vassiliev Filtration Strata, Carathéodory, and Continuity -/

section VassilievSets

/-- Scoped zero instance on `HomogTupleSpace N d`. -/
scoped instance instZeroHomogTupleSpace {N h : ℕ} {d : Fin h → ℕ} :
    Zero (HomogTupleSpace N d) :=
  ⟨fun _ ↦ 0⟩

/-- Standard `(k - 1)`-simplex in `Fin k → ℝ`. -/
private def stdSimplexSet (k : ℕ) : Set (Fin k → ℝ) :=
  { w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 }

private lemma isCompact_stdSimplexSet (k : ℕ) : IsCompact (stdSimplexSet k) := by
  have hset : stdSimplexSet k =
      (⋂ a : Fin k, { w : Fin k → ℝ | 0 ≤ w a }) ∩ { w : Fin k → ℝ | ∑ a : Fin k, w a = 1 } := by
    ext w; simp [stdSimplexSet]
  have hcl : IsClosed (stdSimplexSet k) := by
    rw [hset]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a) continuous_const)
  have hsub : stdSimplexSet k ⊆ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
    intro w ⟨hw0, hwsum⟩ a _
    refine ⟨hw0 a, ?_⟩
    rw [← hwsum]
    exact Finset.single_le_sum (fun b _ ↦ hw0 b) (Finset.mem_univ a)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub

/-- Zero tuple `0 : HomogTupleSpace N d` is singular at every point when `1 ≤ h`. -/
lemma isSingularAt_zero {N h : ℕ} {d : Fin h → ℕ} (hh : 1 ≤ h)
    (p : (projectiveSpace ℂ N).Analytification ℂ) :
    isSingularAt (0 : HomogTupleSpace N d) p := by
  change isSingularAt (fun _ ↦ 0 : HomogTupleSpace N d) p
  exact isSingularAt_zeroTuple hh p

/-- Singularity at `basePoint N` forces `F ∈ baseZeroHyperplane N d`. -/
lemma mem_baseZeroHyperplane_of_isSingularAt_basePoint {N h : ℕ} {d : Fin h → ℕ}
    {F : HomogTupleSpace N d} (hsing : isSingularAt F (basePoint N)) :
    F ∈ baseZeroHyperplane N d := by
  rw [basePoint_eq_projPointOfVec,
    isSingularAt_projPointOfVec_iff _ (baseVec_ne_zero N)] at hsing
  exact (mem_baseZeroHyperplane_iff F).2 hsing.1

/-- `tupleOfSplit (0, x) = 0` in `HomogTupleSpace N d` if and only if `x = 0`. -/
lemma tupleOfSplit_zero_eq_zero_iff {N h : ℕ} {d : Fin h → ℕ} (x : RestHyp N d) :
    tupleOfSplit (0, x) = (0 : HomogTupleSpace N d) ↔ x = 0 := by
  have h0 : tupleSplitHomeo N d (0 : HomogTupleSpace N d) = (0, 0) := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
    · rw [tupleSplitHomeo_fst_apply]
      change (0 : MvPolynomial (Fin (N + 1)) ℂ).coeff (Finsupp.single 0 (d j)) = 0
      simp
    · rw [tupleSplitHomeo_snd_apply]
      change (0 : MvPolynomial (Fin (N + 1)) ℂ).coeff r.1.2.1 = 0
      simp
  rw [← (tupleSplitHomeo N d).injective.eq_iff, tupleSplitHomeo_tupleOfSplit, h0, Prod.mk.injEq]
  exact and_iff_right rfl

/-- Image of the `k`-fold Veronese simplex in `VerAmb N M` (empty when `k = 0`). -/
def veroneseSimplex (N M k : ℕ) : Set (VerAmb N M) :=
  { y | ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ y = ∑ a, w a • veroneseEmbed N M (p a) }

/-- Sub-locus of `veroneseSimplex N M s` where at least one vertex is `basePoint N`. -/
def veroneseBaseSimplex (N M s : ℕ) : Set (VerAmb N M) :=
  { y | ∃ (p : Fin s → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin s → ℝ),
    (∃ a₀, p a₀ = basePoint N) ∧
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ y = ∑ a, w a • veroneseEmbed N M (p a) }

/-- `k`-th canonical Vassiliev filtration locus over `HomogTupleSpace N d`. -/
def vassilievLocus (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (HomogTupleSpace N d × VerAmb N M) :=
  { q | ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
    (∀ a, isSingularAt q.1 (p a)) ∧
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) }

/-- Full canonical singular convex-hull resolution locus over `HomogTupleSpace N d`. -/
def vassilievHull (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    Set (HomogTupleSpace N d × VerAmb N M) :=
  { q | q.2 ∈ convexHull ℝ (veroneseEmbed N M '' { p | isSingularAt q.1 p }) }

/-- Characterization of membership in `veroneseSimplex N M k`. -/
lemma mem_veroneseSimplex_iff {N M k : ℕ} {y : VerAmb N M} :
    y ∈ veroneseSimplex N M k ↔
      ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ y = ∑ a, w a • veroneseEmbed N M (p a) := by
  rfl

/-- Characterization of membership in `veroneseBaseSimplex N M s`. -/
lemma mem_veroneseBaseSimplex_iff {N M s : ℕ} {y : VerAmb N M} :
    y ∈ veroneseBaseSimplex N M s ↔
      ∃ (p : Fin s → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin s → ℝ),
        (∃ a₀, p a₀ = basePoint N) ∧
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ y = ∑ a, w a • veroneseEmbed N M (p a) := by
  rfl

/-- Characterization of membership in `vassilievLocus N d M k`. -/
lemma mem_vassilievLocus_iff {N h M k : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} :
    q ∈ vassilievLocus N d M k ↔
      ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
        (∀ a, isSingularAt q.1 (p a)) ∧
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) := by
  rfl

/-- Characterization of membership in `vassilievHull N d M`. -/
lemma mem_vassilievHull_iff {N h M : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} :
    q ∈ vassilievHull N d M ↔
      q.2 ∈ convexHull ℝ (veroneseEmbed N M '' { p | isSingularAt q.1 p }) := by
  rfl

/-- The `0`-th Veronese simplex `veroneseSimplex N M 0` is empty. -/
lemma veroneseSimplex_zero (N M : ℕ) : veroneseSimplex N M 0 = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, hsum, _⟩
  simp at hsum

/-- The `0`-th canonical Vassiliev locus `vassilievLocus N d M 0` is empty. -/
lemma vassilievLocus_zero (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    vassilievLocus N d M 0 = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, _, hsum, _⟩
  simp at hsum

/-- `veroneseBaseSimplex N M s` is nonempty whenever `1 ≤ s`. -/
lemma veroneseBaseSimplex_nonempty {N M s : ℕ} (hs : 1 ≤ s) :
    (veroneseBaseSimplex N M s).Nonempty := by
  let a₀ : Fin s := ⟨0, hs⟩
  refine ⟨veroneseEmbed N M (basePoint N), fun _ ↦ basePoint N,
    fun a ↦ if a = a₀ then 1 else 0, ⟨a₀, rfl⟩,
    fun a ↦ by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩

/-- `veroneseBaseSimplex N M s` is contained in `veroneseSimplex N M s`. -/
lemma veroneseBaseSimplex_subset_veroneseSimplex (N M s : ℕ) :
    veroneseBaseSimplex N M s ⊆ veroneseSimplex N M s := by
  rintro y ⟨p, w, _, hw0, hwsum, hy⟩
  exact ⟨p, w, hw0, hwsum, hy⟩

/-- Inclusion `veroneseSimplex N M k ⊆ veroneseBaseSimplex N M (k + 1)` via zero weight. -/
lemma veroneseSimplex_subset_veroneseBaseSimplex_succ (N M k : ℕ) :
    veroneseSimplex N M k ⊆ veroneseBaseSimplex N M (k + 1) := by
  rintro y ⟨p, w, hw0, hwsum, hy⟩
  refine ⟨Fin.cons (basePoint N) p, Fin.cons 0 w, ⟨0, rfl⟩,
    Fin.cases le_rfl hw0, ?_, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; exact hwsum
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]; exact hy

/-- Inclusion `vassilievLocus N d M k ⊆ vassilievLocus N d M (k + 1)`. -/
lemma vassilievLocus_subset_succ (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    vassilievLocus N d M k ⊆ vassilievLocus N d M (k + 1) := by
  cases k with
  | zero => rw [vassilievLocus_zero]; exact Set.empty_subset _
  | succ k' =>
    rintro q ⟨p, w, hsing, hw0, hwsum, hy⟩
    refine ⟨Fin.cons (p 0) p, Fin.cons 0 w, Fin.cases (hsing 0) hsing, Fin.cases le_rfl hw0, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; exact hwsum
    · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]; exact hy

/-- Monotonicity of `vassilievLocus N d M k` in the filtration index `k`. -/
lemma vassilievLocus_mono {N h M k₁ k₂ : ℕ} {d : Fin h → ℕ} (hle : k₁ ≤ k₂) :
    vassilievLocus N d M k₁ ⊆ vassilievLocus N d M k₂ := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (vassilievLocus_subset_succ N d M _)

/-- Every point of `veroneseSimplex N M k` has norm at most `1`. -/
lemma norm_le_one_of_mem_veroneseSimplex {N M k : ℕ} {y : VerAmb N M}
    (hy : y ∈ veroneseSimplex N M k) : ‖y‖ ≤ 1 := by
  obtain ⟨p, w, hw0, hwsum, rfl⟩ := hy
  calc ‖∑ a, w a • veroneseEmbed N M (p a)‖
      ≤ ∑ a, ‖w a • veroneseEmbed N M (p a)‖ := norm_sum_le _ _
    _ = ∑ a, w a * ‖veroneseEmbed N M (p a)‖ :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 a)]
    _ ≤ ∑ a, w a * 1 :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (norm_veroneseEmbed_le_one N M (p a)) (hw0 a)
    _ = 1 := by simp [hwsum]

/-- Second coordinate of any point in `vassilievLocus N d M k` lies in `veroneseSimplex N M k`. -/
lemma snd_mem_veroneseSimplex_of_mem_vassilievLocus {N h M k : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} (hq : q ∈ vassilievLocus N d M k) :
    q.2 ∈ veroneseSimplex N M k := by
  obtain ⟨p, w, _, hw0, hwsum, hy⟩ := hq
  exact ⟨p, w, hw0, hwsum, hy⟩

/-- Every point in `vassilievLocus N d M k` satisfies `‖q.2‖ ≤ 1`. -/
lemma norm_snd_le_one_of_mem_vassilievLocus {N h M k : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} (hq : q ∈ vassilievLocus N d M k) :
    ‖q.2‖ ≤ 1 :=
  norm_le_one_of_mem_veroneseSimplex (snd_mem_veroneseSimplex_of_mem_vassilievLocus hq)

/-- Helper: Veronese barycenter map on the compact parameter space `(Fin k → ℙ^N) × Δ^{k-1}`. -/
private def veroneseBaryMap (N M k : ℕ) :
    (Fin k → (projectiveSpace ℂ N).Analytification ℂ) × ↥(stdSimplexSet k) → VerAmb N M :=
  fun z ↦ ∑ a, z.2.1 a • veroneseEmbed N M (z.1 a)

private lemma continuous_veroneseBaryMap (N M k : ℕ) : Continuous (veroneseBaryMap N M k) :=
  continuous_finsetSum _ fun a _ ↦
    ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_veroneseEmbed N M).comp ((continuous_apply a).comp continuous_fst))

/-- `veroneseSimplex N M k` is closed in `VerAmb N M`. -/
lemma isClosed_veroneseSimplex (N M k : ℕ) : IsClosed (veroneseSimplex N M k) := by
  have : CompactSpace ↥(stdSimplexSet k) := isCompact_iff_compactSpace.1 (isCompact_stdSimplexSet k)
  have heq : veroneseSimplex N M k = Set.range (veroneseBaryMap N M k) := by
    ext y
    constructor
    · rintro ⟨p, w, hw0, hwsum, rfl⟩; exact ⟨(p, ⟨w, hw0, hwsum⟩), rfl⟩
    · rintro ⟨⟨p, ⟨w, hw0, hwsum⟩⟩, rfl⟩; exact ⟨p, w, hw0, hwsum, rfl⟩
  rw [heq]
  exact (isCompact_range (continuous_veroneseBaryMap N M k)).isClosed

/-- `veroneseBaseSimplex N M s` is closed in `VerAmb N M`. -/
lemma isClosed_veroneseBaseSimplex (N M s : ℕ) : IsClosed (veroneseBaseSimplex N M s) := by
  have : CompactSpace ↥(stdSimplexSet s) := isCompact_iff_compactSpace.1 (isCompact_stdSimplexSet s)
  let K : Set ((Fin s → (projectiveSpace ℂ N).Analytification ℂ) × ↥(stdSimplexSet s)) :=
    (⋃ a₀ : Fin s, (fun p : Fin s → (projectiveSpace ℂ N).Analytification ℂ ↦ p a₀) ⁻¹'
      {basePoint N}) ×ˢ Set.univ
  have hK_cl : IsClosed K :=
    (isClosed_iUnion_of_finite fun a₀ ↦ isClosed_singleton.preimage (continuous_apply a₀)).prod
      isClosed_univ
  have heq : veroneseBaseSimplex N M s = veroneseBaryMap N M s '' K := by
    ext y
    constructor
    · rintro ⟨p, w, ⟨a₀, ha₀⟩, hw0, hwsum, rfl⟩
      exact ⟨(p, ⟨w, hw0, hwsum⟩), ⟨Set.mem_iUnion.2 ⟨a₀, ha₀⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨p, ⟨w, hw0, hwsum⟩⟩, ⟨hp, _⟩, rfl⟩
      obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.1 hp
      exact ⟨p, w, ⟨a₀, ha₀⟩, hw0, hwsum, rfl⟩
  rw [heq]
  exact (hK_cl.isCompact.image (continuous_veroneseBaryMap N M s)).isClosed

/-- `vassilievLocus N d M k` is closed in `HomogTupleSpace N d × VerAmb N M`. -/
lemma isClosed_vassilievLocus (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    IsClosed (vassilievLocus N d M k) := by
  have : CompactSpace ↥(stdSimplexSet k) := isCompact_iff_compactSpace.1 (isCompact_stdSimplexSet k)
  let Z := (Fin k → (projectiveSpace ℂ N).Analytification ℂ) × ↥(stdSimplexSet k)
  let F : Set (HomogTupleSpace N d × Z) :=
    ⋂ a : Fin k,
      (fun u : HomogTupleSpace N d × Z ↦ (u.1, u.2.1 a)) ⁻¹'
        { q : HomogTupleSpace N d × (projectiveSpace ℂ N).Analytification ℂ |
          isSingularAt q.1 q.2 }
  have hF_cl : IsClosed F :=
    isClosed_iInter fun a ↦ isClosed_singularIncidence.preimage
      (continuous_fst.prodMk ((continuous_apply a).comp (continuous_fst.comp continuous_snd)))
  have hprop : IsProperMap (Prod.map (id : HomogTupleSpace N d → HomogTupleSpace N d)
      (veroneseBaryMap N M k)) :=
    isProperMap_id.prodMap (continuous_veroneseBaryMap N M k).isProperMap
  have heq : vassilievLocus N d M k =
      Prod.map id (veroneseBaryMap N M k) '' F := by
    ext ⟨T, y⟩
    constructor
    · rintro ⟨p, w, hsing, hw0, hwsum, rfl⟩
      refine ⟨(T, (p, ⟨w, hw0, hwsum⟩)), ?_, rfl⟩
      exact Set.mem_iInter.2 fun a ↦ hsing a
    · rintro ⟨⟨T', ⟨p, ⟨w, hw0, hwsum⟩⟩⟩, hmem, hEq⟩
      have hT : T' = T := congrArg Prod.fst hEq
      have hy : veroneseBaryMap N M k (p, ⟨w, hw0, hwsum⟩) = y := congrArg Prod.snd hEq
      subst hT
      exact ⟨p, w, fun a ↦ Set.mem_iInter.1 hmem a, hw0, hwsum, hy.symm⟩
  rw [heq]
  exact hprop.isClosedMap F hF_cl

/-- Compresses any weighted sum `∑ a : Fin k, w a • veroneseEmbed N M (p a)` (`w ≥ 0`, `∑ w = 1`)
to an injective vertex tuple with positive weights and vertex set contained in `Set.range p`. -/
private lemma compress_veronese_sum {N M k : ℕ}
    (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a, w a = 1) :
    ∃ (t : ℕ) (_ : t ≤ k) (q : Fin t → (projectiveSpace ℂ N).Analytification ℂ)
      (u : Fin t → ℝ),
      Function.Injective q ∧ (∀ b, 0 < u b) ∧ (∑ b, u b = 1) ∧
      (∀ b, q b ∈ Set.range p) ∧
      ∑ b, u b • veroneseEmbed N M (q b) = ∑ a, w a • veroneseEmbed N M (p a) := by
  classical
  let img : Finset ((projectiveSpace ℂ N).Analytification ℂ) := Finset.image p Finset.univ
  let wt : (projectiveSpace ℂ N).Analytification ℂ → ℝ := fun x ↦
    ∑ a ∈ Finset.univ.filter (fun a ↦ p a = x), w a
  let S : Finset ((projectiveSpace ℂ N).Analytification ℂ) := img.filter (fun x ↦ 0 < wt x)
  have hScard : S.card ≤ k :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, hScard, fun b ↦ (e b).1, fun b ↦ wt (e b).1,
    Subtype.val_injective.comp e.injective, fun b ↦ (Finset.mem_filter.1 (e b).2).2, ?_, ?_, ?_⟩
  · have hpart : ∑ x ∈ img, wt x = ∑ a : Fin k, w a :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (fun a _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ a)) w
    have hwt0 : ∀ x ∈ img, x ∉ S → wt x = 0 := fun x hx hnot ↦ by
      have hle : wt x ≤ 0 := not_lt.1 fun hpos ↦ hnot (Finset.mem_filter.2 ⟨hx, hpos⟩)
      have hge : 0 ≤ wt x := Finset.sum_nonneg fun a _ ↦ hw0 a
      exact le_antisymm hle hge
    rw [Equiv.sum_comp e (fun x : ↥S ↦ wt x.1), Finset.sum_coe_sort S wt,
      Finset.sum_subset (Finset.filter_subset _ _) hwt0, hpart, hwsum]
  · intro b
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (e b).2).1
    exact ⟨a, ha⟩
  · have hpart : ∑ x ∈ img, wt x • veroneseEmbed N M x =
        ∑ a : Fin k, w a • veroneseEmbed N M (p a) := by
      have h1 : ∀ x ∈ img, wt x • veroneseEmbed N M x =
          ∑ a ∈ Finset.univ.filter (fun a ↦ p a = x), w a • veroneseEmbed N M (p a) := by
        intro x _
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.1 ha).2]
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_fiberwise_of_maps_to
        (fun a _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ a)) _
    have hwt0 : ∀ x ∈ img, x ∉ S → wt x • veroneseEmbed N M x = 0 := fun x hx hnot ↦ by
      have hle : wt x ≤ 0 := not_lt.1 fun hpos ↦ hnot (Finset.mem_filter.2 ⟨hx, hpos⟩)
      have hge : 0 ≤ wt x := Finset.sum_nonneg fun a _ ↦ hw0 a
      rw [le_antisymm hle hge, zero_smul]
    rw [Equiv.sum_comp e (fun x : ↥S ↦ wt x.1 • veroneseEmbed N M x.1),
      Finset.sum_coe_sort S (fun x ↦ wt x • veroneseEmbed N M x),
      Finset.sum_subset (Finset.filter_subset _ _) hwt0, hpart]

/-- Carathéodory theorem for `vassilievHull`: every point is represented by `t ≤ finrank E + 1`
distinct singular points with strictly positive weights. -/
lemma exists_caratheodory_of_mem_vassilievHull {N h M : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} (hq : q ∈ vassilievHull N d M) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ Module.finrank ℝ (VerAmb N M) + 1)
      (p : Fin t → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin t → ℝ),
      Function.Injective p ∧ (∀ a, isSingularAt q.1 (p a)) ∧
      (∀ a, 0 < w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) := by
  classical
  obtain ⟨ι, _, z, u, hz_sub, haff, hu_pos, husum, huz⟩ := eq_pos_convex_span_of_mem_convexHull hq
  let t := Fintype.card ι
  have ht_le : t ≤ Module.finrank ℝ (VerAmb N M) + 1 :=
    haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have h0 : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp at husum
  let e : Fin t ≃ ι := (Fintype.equivFin ι).symm
  have hp_ex : ∀ a : Fin t, ∃ p : (projectiveSpace ℂ N).Analytification ℂ,
      isSingularAt q.1 p ∧ veroneseEmbed N M p = z (e a) := fun a ↦ by
    obtain ⟨p, hp, hpeq⟩ := hz_sub ⟨e a, rfl⟩
    exact ⟨p, hp, hpeq⟩
  choose p hpsing hpemb using hp_ex
  refine ⟨t, ht_pos, ht_le, p, fun a ↦ u (e a), ?_, hpsing, fun a ↦ hu_pos (e a), ?_, ?_⟩
  · intro a b hab
    have hz_eq : z (e a) = z (e b) := by rw [← hpemb a, ← hpemb b, hab]
    exact e.injective (haff.injective hz_eq)
  · rw [Equiv.sum_comp e u]; exact husum
  · rw [← huz, ← Equiv.sum_comp e (fun i ↦ u i • z i)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hpemb a]

/-- `vassilievHull N d M` coincides with the `(finrank ℝ (VerAmb N M) + 1)`-st Vassiliev locus. -/
lemma vassilievHull_eq_vassilievLocus_top (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    vassilievHull N d M = vassilievLocus N d M (Module.finrank ℝ (VerAmb N M) + 1) := by
  ext q
  constructor
  · intro hq
    obtain ⟨t, _, ht_le, p, w, _, hsing, hwpos, hwsum, hy⟩ :=
      exists_caratheodory_of_mem_vassilievHull hq
    exact vassilievLocus_mono ht_le ⟨p, w, hsing, fun a ↦ (hwpos a).le, hwsum, hy⟩
  · rintro ⟨p, w, hsing, hw0, hwsum, hy⟩
    change q.2 ∈ convexHull ℝ (veroneseEmbed N M '' { x | isSingularAt q.1 x })
    rw [hy]
    exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hw0 a) hwsum fun a _ ↦
      subset_convexHull ℝ _ ⟨p a, hsing a, rfl⟩

/-- `vassilievHull N d M` is closed in `HomogTupleSpace N d × VerAmb N M`. -/
lemma isClosed_vassilievHull (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    IsClosed (vassilievHull N d M) := by
  rw [vassilievHull_eq_vassilievLocus_top]; exact isClosed_vassilievLocus N d M _

/-- Inclusion `vassilievLocus N d M k ⊆ vassilievHull N d M`. -/
lemma vassilievLocus_subset_vassilievHull (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    vassilievLocus N d M k ⊆ vassilievHull N d M := by
  rintro q ⟨p, w, hsing, hw0, hwsum, hy⟩
  change q.2 ∈ convexHull ℝ (veroneseEmbed N M '' { x | isSingularAt q.1 x })
  rw [hy]
  exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hw0 a) hwsum fun a _ ↦
    subset_convexHull ℝ _ ⟨p a, hsing a, rfl⟩

/-- Every point in `vassilievHull N d M` satisfies `‖q.2‖ ≤ 1`. -/
lemma norm_snd_le_one_of_mem_vassilievHull {N h M : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} (hq : q ∈ vassilievHull N d M) :
    ‖q.2‖ ≤ 1 := by
  rw [vassilievHull_eq_vassilievLocus_top] at hq
  exact norm_snd_le_one_of_mem_vassilievLocus hq

/-- Convex fiber characterization of `vassilievHull` outside
`smoothCompleteIntersectionLocus N d`. -/
lemma vassilievHull_fiber_convex {N h M : ℕ} {d : Fin h → ℕ} (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j)
    {F : HomogTupleSpace N d} (hF : F ∉ smoothCompleteIntersectionLocus N d) :
    ({ y : ↥(Metric.closedBall (0 : VerAmb N M) 2) | (F, y.1) ∈ vassilievHull N d M }).Nonempty ∧
    Convex ℝ (Subtype.val ''
      { y : ↥(Metric.closedBall (0 : VerAmb N M) 2) | (F, y.1) ∈ vassilievHull N d M }) := by
  have hsing_ex : ∃ p, isSingularAt F p := by
    rw [mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt hN hd] at hF
    push Not at hF
    exact hF
  have hImg_eq : Subtype.val ''
      { y : ↥(Metric.closedBall (0 : VerAmb N M) 2) | (F, y.1) ∈ vassilievHull N d M } =
      convexHull ℝ (veroneseEmbed N M '' { p | isSingularAt F p }) := by
    ext y
    constructor
    · rintro ⟨⟨y', _⟩, hy', rfl⟩; exact hy'
    · intro hy
      have hnorm : ‖y‖ ≤ 1 := norm_snd_le_one_of_mem_vassilievHull (q := (F, y)) hy
      exact ⟨⟨y, mem_closedBall_zero_iff.2 (by linarith)⟩, hy, rfl⟩
  refine ⟨?_, hImg_eq.symm ▸ convex_convexHull ℝ _⟩
  obtain ⟨p, hp⟩ := hsing_ex
  refine ⟨⟨veroneseEmbed N M p, mem_closedBall_zero_iff.2
    (le_trans (norm_veroneseEmbed_le_one N M p) (by norm_num))⟩, ?_⟩
  exact subset_convexHull ℝ _ ⟨p, hp, rfl⟩

/-- First coordinate of any point in `vassilievHull N d M` lies outside
`smoothCompleteIntersectionLocus N d`. -/
lemma fst_notMem_smoothCompleteIntersectionLocus_of_mem_vassilievHull
    {N h M : ℕ} {d : Fin h → ℕ} (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j)
    {q : HomogTupleSpace N d × VerAmb N M} (hq : q ∈ vassilievHull N d M) :
    q.1 ∉ smoothCompleteIntersectionLocus N d := by
  obtain ⟨t, ht1, _, p, _, _, hsing, _, _, _⟩ := exists_caratheodory_of_mem_vassilievHull hq
  rw [mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt hN hd]
  exact fun hnot ↦ hnot ⟨p ⟨0, ht1⟩, hsing ⟨0, ht1⟩⟩

/-- For `y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s`, every `s`-point representation
has strictly positive weights, injective vertices, and avoids `basePoint N`. -/
lemma veroneseSimplex_sdiff_rep_props {N M s : ℕ} {y : VerAmb N M}
    (hy_not : y ∉ veroneseBaseSimplex N M s)
    {p : Fin s → (projectiveSpace ℂ N).Analytification ℂ} {w : Fin s → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a, w a = 1)
    (hy : y = ∑ a, w a • veroneseEmbed N M (p a)) :
    (∀ a, 0 < w a) ∧ Function.Injective p ∧ (∀ a, p a ≠ basePoint N) := by
  classical
  have hne_base : ∀ a, p a ≠ basePoint N := fun a hpa ↦
    hy_not ⟨p, w, ⟨a, hpa⟩, hw0, hwsum, hy⟩
  have hw_pos : ∀ a, 0 < w a := fun a ↦ by
    refine lt_of_le_of_ne (hw0 a) (fun h0 ↦ hy_not ?_)
    refine ⟨Function.update p a (basePoint N), w, ⟨a, by simp⟩, hw0, hwsum, ?_⟩
    rw [hy]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b = a
    · subst hba; rw [← h0, zero_smul, zero_smul]
    · rw [Function.update_of_ne hba]
  have hp_inj : Function.Injective p := fun a b hab ↦ by
    by_contra hne
    apply hy_not
    let w' : Fin s → ℝ := fun c ↦ if c = a then w a + w b else if c = b then 0 else w c
    refine ⟨Function.update p b (basePoint N), w', ⟨b, by simp⟩, ?_, ?_, ?_⟩
    · intro c; dsimp only [w']; split_ifs
      · exact add_nonneg (hw0 a) (hw0 b)
      · exact le_rfl
      · exact hw0 c
    · have hsum_eq : ∑ c : Fin s, w' c = ∑ c : Fin s, w c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ hb_mem]
        have hwa : w' a = w a + w b := by simp [w']
        have hwb : w' b = 0 := by simp [w', Ne.symm hne]
        have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, w' c =
            ∑ c ∈ (Finset.univ.erase a).erase b, w c :=
          Finset.sum_congr rfl fun c hc ↦ by
            have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
            have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
            simp [w', hca, hcb]
        rw [hwa, hwb, hrest]; ring
      rw [hsum_eq, hwsum]
    · rw [hy]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ hb_mem]
      have hwa : w' a = w a + w b := by simp [w']
      have hwb : w' b = 0 := by simp [w', Ne.symm hne]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase b,
            w' c • veroneseEmbed N M (Function.update p b (basePoint N) c) =
          ∑ c ∈ (Finset.univ.erase a).erase b, w c • veroneseEmbed N M (p c) :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
          have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
          simp [w', hca, hcb]
      rw [hwa, hwb, zero_smul, zero_add, Function.update_of_ne hne, hrest, hab, add_smul, add_assoc]
  exact ⟨hw_pos, hp_inj, hne_base⟩

/-- Canonical vertex finset of `y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s` (empty
outside that set). When `2 * s ≤ M + 1`, this vertex finset is uniquely determined by `y`. -/
def simplexVertices (N M s : ℕ) (y : VerAmb N M) :
    Finset ((projectiveSpace ℂ N).Analytification ℂ) := by
  classical
  exact if h : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s then
    Finset.image (Classical.choose h.1) Finset.univ
  else ∅

/-- Membership in `simplexVertices N M s y` matches the vertex range of any representation. -/
lemma mem_simplexVertices_iff {N M s : ℕ} (hs : 2 * s ≤ M + 1) {y : VerAmb N M}
    (hy : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s)
    {p : Fin s → (projectiveSpace ℂ N).Analytification ℂ} {w : Fin s → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a, w a = 1)
    (heq : y = ∑ a, w a • veroneseEmbed N M (p a))
    (x : (projectiveSpace ℂ N).Analytification ℂ) :
    x ∈ simplexVertices N M s y ↔ ∃ a : Fin s, p a = x := by
  have hdef : x ∈ simplexVertices N M s y ↔ ∃ a : Fin s, Classical.choose hy.1 a = x := by
    unfold simplexVertices
    simp [hy]
  rw [hdef]
  let p₀ := Classical.choose hy.1
  obtain ⟨w₀, hw₀0, hw₀sum, hy₀⟩ := Classical.choose_spec hy.1
  obtain ⟨hw₀pos, hp₀inj, _⟩ := veroneseSimplex_sdiff_rep_props hy.2 hw₀0 hw₀sum hy₀
  obtain ⟨hwpos, hpinj, _⟩ := veroneseSimplex_sdiff_rep_props hy.2 hw0 hwsum heq
  have hrange := veroneseEmbed_simplex_vertices_unique (by omega : s + s ≤ M + 1)
    hp₀inj hpinj hw₀pos hwpos (hy₀.symm.trans heq)
  exact Set.ext_iff.1 hrange x

/-- `simplexVertices N M s y` equals `Finset.image p Finset.univ` for any representation `p`. -/
lemma simplexVertices_eq_image {N M s : ℕ} (hs : 2 * s ≤ M + 1)
    [DecidableEq ((projectiveSpace ℂ N).Analytification ℂ)] {y : VerAmb N M}
    (hy : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s)
    {p : Fin s → (projectiveSpace ℂ N).Analytification ℂ} {w : Fin s → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a, w a = 1)
    (heq : y = ∑ a, w a • veroneseEmbed N M (p a)) :
    simplexVertices N M s y = Finset.image p Finset.univ := by
  ext x
  rw [mem_simplexVertices_iff hs hy hw0 hwsum heq, Finset.mem_image]
  simp

/-- `simplexVertices N M s y` has cardinality `s` away from `veroneseBaseSimplex N M s`. -/
lemma card_simplexVertices {N M s : ℕ} (hs : 2 * s ≤ M + 1) {y : VerAmb N M}
    (hy : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s) :
    (simplexVertices N M s y).card = s := by
  classical
  obtain ⟨p, w, hw0, hwsum, heq⟩ := hy.1
  obtain ⟨_, hpinj, _⟩ := veroneseSimplex_sdiff_rep_props hy.2 hw0 hwsum heq
  rw [simplexVertices_eq_image hs hy hw0 hwsum heq, Finset.card_image_of_injective _ hpinj,
    Finset.card_fin]

/-- `basePoint N` does not belong to `simplexVertices N M s y` away from `veroneseBaseSimplex`. -/
lemma basePoint_notMem_simplexVertices {N M s : ℕ} (hs : 2 * s ≤ M + 1) {y : VerAmb N M}
    (hy : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s) :
    basePoint N ∉ simplexVertices N M s y := by
  classical
  obtain ⟨p, w, hw0, hwsum, heq⟩ := hy.1
  obtain ⟨_, _, hne⟩ := veroneseSimplex_sdiff_rep_props hy.2 hw0 hwsum heq
  rw [simplexVertices_eq_image hs hy hw0 hwsum heq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact hne

/-- Over `y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s` (`2 * s ≤ M + 1`), membership in
`vassilievLocus N d M s` is equivalent to being singular at every point of `simplexVertices y`. -/
lemma mem_vassilievLocus_iff_forall_simplexVertices {N h M s : ℕ} {d : Fin h → ℕ}
    (hs : 2 * s ≤ M + 1) {F : HomogTupleSpace N d} {y : VerAmb N M}
    (hy : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s) :
    (F, y) ∈ vassilievLocus N d M s ↔
      ∀ q ∈ simplexVertices N M s y, isSingularAt F q := by
  classical
  constructor
  · rintro ⟨p, w, hsing, hw0, hwsum, heq⟩ q hq
    rw [simplexVertices_eq_image hs hy hw0 hwsum heq] at hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hq
    exact hsing a
  · intro hall
    obtain ⟨p, w, hw0, hwsum, heq⟩ := hy.1
    refine ⟨p, w, fun a ↦ hall (p a) ?_, hw0, hwsum, heq⟩
    rw [simplexVertices_eq_image hs hy hw0 hwsum heq]
    exact Finset.mem_image_of_mem p (Finset.mem_univ a)

/-- Helper: continuity of monomial coefficients of a product of polynomials. -/
private lemma continuousOn_coeff_mul {X : Type*} [TopologicalSpace X] {N : ℕ} {S : Set X}
    {P Q : X → MvPolynomial (Fin (N + 1)) ℂ}
    (hP : ∀ m, ContinuousOn (fun x ↦ (P x).coeff m) S)
    (hQ : ∀ m, ContinuousOn (fun x ↦ (Q x).coeff m) S)
    (m : Fin (N + 1) →₀ ℕ) :
    ContinuousOn (fun x ↦ (P x * Q x).coeff m) S := by
  have heq : (fun x ↦ (P x * Q x).coeff m) =
      fun x ↦ ∑ ab ∈ Finset.antidiagonal m, (P x).coeff ab.1 * (Q x).coeff ab.2 :=
    funext fun x ↦ MvPolynomial.coeff_mul (P x) (Q x) m
  rw [heq]
  exact continuousOn_finsetSum _ fun ab _ ↦ (hP ab.1).mul (hQ ab.2)

private lemma continuousOn_coeff_finset_prod {X ι : Type*} [TopologicalSpace X] {N : ℕ}
    {S : Set X} (t : Finset ι) {P : ι → X → MvPolynomial (Fin (N + 1)) ℂ}
    (hP : ∀ i ∈ t, ∀ m, ContinuousOn (fun x ↦ (P i x).coeff m) S) :
    ∀ m, ContinuousOn (fun x ↦ (∏ i ∈ t, P i x).coeff m) S := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro m
    simp only [Finset.prod_empty]
    exact continuousOn_const
  | insert a t ha ih =>
    intro m
    have hprod : (fun x ↦ (∏ i ∈ insert a t, P i x).coeff m) =
        fun x ↦ (P a x * ∏ i ∈ t, P i x).coeff m :=
      funext fun x ↦ by rw [Finset.prod_insert ha]
    rw [hprod]
    exact continuousOn_coeff_mul (hP a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) m

/-- Continuity of `y ↦ (canonicalOrderTwoPoly D (simplexVertices N M s y)).coeff m` on
`veroneseSimplex N M s \ veroneseBaseSimplex N M s` when `2 * s ≤ M + 1`. -/
theorem continuousOn_coeff_canonicalOrderTwoPoly_simplexVertices {N M s : ℕ}
    (hs : 2 * s ≤ M + 1) (D : ℕ) (m : Fin (N + 1) →₀ ℕ) :
    ContinuousOn
      (fun y : VerAmb N M ↦ (canonicalOrderTwoPoly D (simplexVertices N M s y)).coeff m)
      (veroneseSimplex N M s \ veroneseBaseSimplex N M s) := by
  classical
  have : CompactSpace ↥(stdSimplexSet s) := isCompact_iff_compactSpace.1 (isCompact_stdSimplexSet s)
  let U := veroneseSimplex N M s \ veroneseBaseSimplex N M s
  let π := veroneseBaryMap N M s
  have hπ_cont : Continuous π := continuous_veroneseBaryMap N M s
  have hπ_cl : IsClosedMap π := hπ_cont.isClosedMap
  let S := π ⁻¹' U
  let f : VerAmb N M → ℂ := fun y ↦ (canonicalOrderTwoPoly D (simplexVertices N M s y)).coeff m
  let ft : (Fin s → (projectiveSpace ℂ N).Analytification ℂ) × ↥(stdSimplexSet s) → ℂ :=
    fun z ↦ (MvPolynomial.X 0 ^ (D - 2 * s) * (∏ a : Fin s, baseLinearForm (z.1 a)) ^ 2).coeff m
  have hft_eq : ∀ z ∈ S, ft z = f (π z) := fun z hz ↦ by
    have hz_mem : π z ∈ U := hz
    obtain ⟨_, hpinj, _⟩ := veroneseSimplex_sdiff_rep_props hz_mem.2 z.2.2.1 z.2.2.2 rfl
    have hv_eq := simplexVertices_eq_image hs hz_mem z.2.2.1 z.2.2.2 rfl
    have hcard : (simplexVertices N M s (π z)).card = s := by
      rw [hv_eq, Finset.card_image_of_injective _ hpinj, Finset.card_fin]
    have hprod : ∏ q ∈ simplexVertices N M s (π z), baseLinearForm q =
        ∏ a : Fin s, baseLinearForm (z.1 a) := by
      rw [hv_eq, Finset.prod_image (g := z.1) (fun a _ b _ h ↦ hpinj h)]
    dsimp only [f, ft]
    rw [canonicalOrderTwoPoly_eq, hcard, hprod]
  have hft_cont : ContinuousOn ft S := by
    have hbase : ∀ a : Fin s, ∀ n,
        ContinuousOn (fun z : (Fin s → (projectiveSpace ℂ N).Analytification ℂ) ×
          ↥(stdSimplexSet s) ↦ (baseLinearForm (z.1 a)).coeff n) S := fun a n ↦ by
      refine (continuousOn_coeff_baseLinearForm n).comp
        (((continuous_apply a).comp continuous_fst).continuousOn) fun z hz ↦ ?_
      exact (veroneseSimplex_sdiff_rep_props hz.2 z.2.2.1 z.2.2.2 rfl).2.2 a
    have hprod_cont := continuousOn_coeff_finset_prod Finset.univ (fun a _ ↦ hbase a)
    have hsq_cont : ∀ n, ContinuousOn (fun z : (Fin s → (projectiveSpace ℂ N).Analytification ℂ) ×
        ↥(stdSimplexSet s) ↦ ((∏ a : Fin s, baseLinearForm (z.1 a)) ^ 2).coeff n) S := fun n ↦ by
      simpa only [sq] using continuousOn_coeff_mul hprod_cont hprod_cont n
    exact continuousOn_coeff_mul (fun _ ↦ continuousOn_const) hsq_cont m
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro F hF
  have hT_clS : IsClosed ((Subtype.val : ↥S → _) ⁻¹' (ft ⁻¹' F)) :=
    hF.preimage (continuousOn_iff_continuous_domRestrict.1 hft_cont)
  obtain ⟨K, hK_cl, hK_eq⟩ := isClosed_induced_iff.1 hT_clS
  let T : Set _ := S ∩ ft ⁻¹' F
  have hTK : K ∩ S = T := by
    ext z
    constructor
    · rintro ⟨hzK, hzS⟩
      have h1 : (⟨z, hzS⟩ : ↥S) ∈ (Subtype.val : ↥S → _) ⁻¹' K := hzK
      rw [hK_eq] at h1
      exact ⟨hzS, h1⟩
    · rintro ⟨hzS, hzF⟩
      have h1 : (⟨z, hzS⟩ : ↥S) ∈ (Subtype.val : ↥S → _) ⁻¹' (ft ⁻¹' F) := hzF
      rw [← hK_eq] at h1
      exact ⟨h1, hzS⟩
  let C : Set (VerAmb N M) := π '' K
  have hC_cl : IsClosed C := hπ_cl K hK_cl
  have hpre : Set.domRestrict U f ⁻¹' F = (Subtype.val : ↥U → VerAmb N M) ⁻¹' C := by
    ext ⟨y, hyU⟩
    constructor
    · intro hyF
      obtain ⟨p, w, hw0, hwsum, rfl⟩ := hyU.1
      let z := (p, (⟨w, hw0, hwsum⟩ : ↥(stdSimplexSet s)))
      have hzS : z ∈ S := hyU
      have hzF : ft z ∈ F := by rw [hft_eq z hzS]; exact hyF
      have hzK : z ∈ K := (hTK.ge ⟨hzS, hzF⟩).1
      exact ⟨z, hzK, rfl⟩
    · rintro ⟨z, hzK, hzy⟩
      dsimp only at hzy
      have hzS : z ∈ S := by change π z ∈ U; rwa [hzy]
      have hzF : ft z ∈ F := (hTK.le ⟨hzK, hzS⟩).2
      change f y ∈ F
      rw [← hzy, ← hft_eq z hzS]
      exact hzF
  rw [hpre]
  exact hC_cl.preimage continuous_subtype_val

/-- Canonical mid-stratum: `vassilievLocus N d M (k + 1)` restricted to
`veroneseBaseSimplex N M (k + 1)`. -/
def vassilievMid (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (HomogTupleSpace N d × VerAmb N M) :=
  vassilievLocus N d M (k + 1) ∩ (Set.univ ×ˢ veroneseBaseSimplex N M (k + 1))

/-- Canonical zero-section slice `{0} ×ˢ veroneseSimplex N M s` in
`HomogTupleSpace N d × VerAmb N M`. -/
def vassilievZeroSlice (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    Set (HomogTupleSpace N d × VerAmb N M) :=
  ({0} : Set (HomogTupleSpace N d)) ×ˢ veroneseSimplex N M s

/-- Canonical bad closed sub-locus inside `vassilievLocus N d M (k + 1)`. -/
def vassilievBadSlice (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (HomogTupleSpace N d × VerAmb N M) :=
  vassilievMid N d M k ∪ vassilievZeroSlice N d M (k + 1)

/-- Membership characterization for `vassilievMid N d M k`. -/
lemma mem_vassilievMid_iff {N h M k : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} :
    q ∈ vassilievMid N d M k ↔
      q ∈ vassilievLocus N d M (k + 1) ∧ q.2 ∈ veroneseBaseSimplex N M (k + 1) := by
  simp [vassilievMid]

/-- Membership characterization for `vassilievZeroSlice N d M s`. -/
lemma mem_vassilievZeroSlice_iff {N h M s : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} :
    q ∈ vassilievZeroSlice N d M s ↔ q.1 = 0 ∧ q.2 ∈ veroneseSimplex N M s := by
  simp [vassilievZeroSlice]

/-- Membership characterization for `vassilievBadSlice N d M k`. -/
lemma mem_vassilievBadSlice_iff {N h M k : ℕ} {d : Fin h → ℕ}
    {q : HomogTupleSpace N d × VerAmb N M} :
    q ∈ vassilievBadSlice N d M k ↔
      q ∈ vassilievMid N d M k ∨ q ∈ vassilievZeroSlice N d M (k + 1) := by
  rfl

/-- `vassilievZeroSlice N d M s` is closed. -/
lemma isClosed_vassilievZeroSlice (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    IsClosed (vassilievZeroSlice N d M s) :=
  isClosed_singleton.prod (isClosed_veroneseSimplex N M s)

/-- `vassilievBadSlice N d M k` is closed. -/
lemma isClosed_vassilievBadSlice (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    IsClosed (vassilievBadSlice N d M k) :=
  ((isClosed_vassilievLocus N d M (k + 1)).inter
    (isClosed_univ.prod (isClosed_veroneseBaseSimplex N M (k + 1)))).union
      (isClosed_vassilievZeroSlice N d M (k + 1))

/-- Inclusion `vassilievZeroSlice N d M s ⊆ vassilievLocus N d M s` when `1 ≤ h`. -/
lemma vassilievZeroSlice_subset_vassilievLocus {N h M s : ℕ} {d : Fin h → ℕ} (hh : 1 ≤ h) :
    vassilievZeroSlice N d M s ⊆ vassilievLocus N d M s := by
  rintro ⟨F, y⟩ ⟨hF, p, w, hw0, hwsum, hy⟩
  rw [Set.mem_singleton_iff] at hF
  subst hF
  exact ⟨p, w, fun a ↦ isSingularAt_zero hh (p a), hw0, hwsum, hy⟩

/-- Inclusion `vassilievLocus N d M k ⊆ vassilievBadSlice N d M k`. -/
lemma vassilievLocus_subset_vassilievBadSlice (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    vassilievLocus N d M k ⊆ vassilievBadSlice N d M k := fun _ hq ↦
  Or.inl ⟨vassilievLocus_subset_succ N d M k hq, ⟨trivial,
    veroneseSimplex_subset_veroneseBaseSimplex_succ N M k
      (snd_mem_veroneseSimplex_of_mem_vassilievLocus hq)⟩⟩

/-- Inclusion `vassilievBadSlice N d M k ⊆ vassilievLocus N d M (k + 1)` when `1 ≤ h`. -/
lemma vassilievBadSlice_subset_vassilievLocus_succ {N h M k : ℕ} {d : Fin h → ℕ} (hh : 1 ≤ h) :
    vassilievBadSlice N d M k ⊆ vassilievLocus N d M (k + 1) := by
  rintro q (hq | hq)
  · exact hq.1
  · exact vassilievZeroSlice_subset_vassilievLocus hh hq

/-- Key difference inclusion for `vassilievMid`: every point `(F, y)` of
`vassilievMid N d M k \ vassilievLocus N d M k` satisfies `F ∈ baseZeroHyperplane N d` and
`((tupleSplitHomeo N d F).2, y) ∈ singHullHInA N d M (k + 1)`. -/
lemma vassilievMid_sdiff_subset {N h M k : ℕ} {d : Fin h → ℕ} (hs : 2 * (k + 1) ≤ M + 1) :
    vassilievMid N d M k \ vassilievLocus N d M k ⊆
      { q : HomogTupleSpace N d × VerAmb N M |
        q.1 ∈ baseZeroHyperplane N d ∧
          ((tupleSplitHomeo N d q.1).2, q.2) ∈ singHullHInA N d M (k + 1) } := by
  classical
  rintro ⟨F, y⟩
    ⟨⟨⟨p, w, hsing, hw0, hwsum, hy⟩, -, ⟨p', w', ⟨b₀, hb₀⟩, hw'0, hw'sum, hy'⟩⟩, hnot⟩
  have hw_pos : ∀ i : Fin (k + 1), 0 < w i := fun i ↦ by
    refine lt_of_le_of_ne (hw0 i) (fun h0 ↦ ?_)
    cases k with
    | zero =>
      have h1 : ∑ j : Fin 1, w j = 0 := by simp [Fin.eq_zero i ▸ h0.symm]
      linarith
    | succ k' =>
      apply hnot
      refine ⟨p ∘ i.succAbove, w ∘ i.succAbove, fun j ↦ hsing _, fun j ↦ hw0 _, ?_, ?_⟩
      · dsimp only [Function.comp_apply]
        rw [← zero_add (∑ j, w (i.succAbove j)), h0, ← Fin.sum_univ_succAbove w i]; exact hwsum
      · dsimp only [Function.comp_apply]
        rw [← zero_add (∑ j, w (i.succAbove j) • veroneseEmbed N M (p (i.succAbove j))),
          ← zero_smul ℝ (veroneseEmbed N M (p i)), h0,
          ← Fin.sum_univ_succAbove (fun j ↦ w j • veroneseEmbed N M (p j)) i]
        exact hy
  have hp_inj : Function.Injective p := fun i₁ i₂ heq ↦ by
    by_contra hne
    cases k with
    | zero => exact hne (Fin.ext (by omega))
    | succ k' =>
      apply hnot
      let w₁ : Fin (k' + 2) → ℝ := fun c ↦ if c = i₁ then w i₁ + w i₂ else w c
      refine ⟨p ∘ i₂.succAbove, w₁ ∘ i₂.succAbove, fun j ↦ hsing _, ?_, ?_, ?_⟩
      · intro j; dsimp only [Function.comp_apply, w₁]
        split_ifs
        · exact add_nonneg (hw0 i₁) (hw0 i₂)
        · exact hw0 _
      · have hsum1 : ∑ j : Fin (k' + 1), w₁ (i₂.succAbove j) = ∑ c : Fin (k' + 2), w c := by
          have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ :=
            Finset.mem_erase.2 ⟨hne, Finset.mem_univ i₁⟩
          have hsub : ∑ c ∈ Finset.univ.erase i₂, w₁ c =
              ∑ j : Fin (k' + 1), w₁ (i₂.succAbove j) := by
            have h1 := Fin.sum_univ_succAbove w₁ i₂
            have h2 := Finset.add_sum_erase Finset.univ w₁ (Finset.mem_univ i₂)
            exact add_left_cancel (h2.trans h1)
          rw [← hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
            ← Finset.add_sum_erase _ _ hi₁_mem, ← Finset.add_sum_erase _ _ hi₁_mem]
          have h1 : w₁ i₁ = w i₁ + w i₂ := by simp [w₁]
          have hrest : ∑ c ∈ (Finset.univ.erase i₂).erase i₁, w₁ c =
              ∑ c ∈ (Finset.univ.erase i₂).erase i₁, w c :=
            Finset.sum_congr rfl fun c hc ↦ by
              have hc1 : c ≠ i₁ := (Finset.mem_erase.1 hc).1
              simp [w₁, hc1]
          rw [h1, hrest]; ring
        dsimp only [Function.comp_apply]
        rw [hsum1, hwsum]
      · have hsum2 :
            ∑ j : Fin (k' + 1), w₁ (i₂.succAbove j) • veroneseEmbed N M (p (i₂.succAbove j)) =
              ∑ c : Fin (k' + 2), w c • veroneseEmbed N M (p c) := by
          have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ :=
            Finset.mem_erase.2 ⟨hne, Finset.mem_univ i₁⟩
          have hsub : ∑ c ∈ Finset.univ.erase i₂, w₁ c • veroneseEmbed N M (p c) =
              ∑ j : Fin (k' + 1), w₁ (i₂.succAbove j) • veroneseEmbed N M (p (i₂.succAbove j)) := by
            have h1 := Fin.sum_univ_succAbove (fun c ↦ w₁ c • veroneseEmbed N M (p c)) i₂
            have h2 := Finset.add_sum_erase Finset.univ (fun c ↦ w₁ c • veroneseEmbed N M (p c))
              (Finset.mem_univ i₂)
            exact add_left_cancel (h2.trans h1)
          rw [← hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
            ← Finset.add_sum_erase _ _ hi₁_mem, ← Finset.add_sum_erase _ _ hi₁_mem]
          have h1 : w₁ i₁ = w i₁ + w i₂ := by simp [w₁]
          have hrest : ∑ c ∈ (Finset.univ.erase i₂).erase i₁, w₁ c • veroneseEmbed N M (p c) =
              ∑ c ∈ (Finset.univ.erase i₂).erase i₁, w c • veroneseEmbed N M (p c) :=
            Finset.sum_congr rfl fun c hc ↦ by
              have hc1 : c ≠ i₁ := (Finset.mem_erase.1 hc).1
              simp [w₁, hc1]
          rw [h1, hrest, heq, add_smul, add_comm (w i₁ • _), add_assoc]
        dsimp only [Function.comp_apply]
        rw [hsum2, ← hy]
  obtain ⟨t, ht_le, q', u', hq'_inj, hu'_pos, _, hq'_range, hq'_sum⟩ :=
    compress_veronese_sum p' w' hw'0 hw'sum
  have hrange_eq := veroneseEmbed_simplex_vertices_unique (by omega : (k + 1) + t ≤ M + 1)
    hp_inj hq'_inj hw_pos hu'_pos (hy.symm.trans (hy'.trans hq'_sum.symm))
  have hsub_img : Finset.image q' Finset.univ ⊆ Finset.image p' Finset.univ := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨c, hc⟩ := hq'_range b
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩
  have hcard_q' : (Finset.image q' Finset.univ).card = k + 1 := by
    have hfin_eq : Finset.image p Finset.univ = Finset.image q' Finset.univ := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.1 hrange_eq z
    rw [← hfin_eq, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hcard_p' : (Finset.image p' Finset.univ).card ≤ k + 1 :=
    Finset.card_image_le.trans (by simp)
  have himg_eq : Finset.image q' Finset.univ = Finset.image p' Finset.univ :=
    Finset.eq_of_subset_of_card_le hsub_img (by omega)
  have hbase_mem : basePoint N ∈ Set.range p := by
    rw [hrange_eq]
    have h1 : basePoint N ∈ Finset.image q' Finset.univ := by
      rw [himg_eq]; exact Finset.mem_image.2 ⟨b₀, Finset.mem_univ b₀, hb₀⟩
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h1
    exact ⟨b, hb⟩
  obtain ⟨a₀, ha₀⟩ := hbase_mem
  have hFbase : F ∈ baseZeroHyperplane N d :=
    mem_baseZeroHyperplane_of_isSingularAt_basePoint (ha₀ ▸ hsing a₀)
  have hfst0 : (tupleSplitHomeo N d F).1 = 0 :=
    (tupleSplitHomeo_fst_eq_zero_iff F).2 hFbase
  have hF_eq : tupleOfSplit (0, (tupleSplitHomeo N d F).2) = F := by
    have hp : ((0 : BaseFib h), (tupleSplitHomeo N d F).2) = tupleSplitHomeo N d F :=
      Prod.ext hfst0.symm rfl
    rw [hp, tupleOfSplit_tupleSplitHomeo]
  refine ⟨hFbase, mem_singHullHInA_iff.2 ⟨p, w, hp_inj, ⟨a₀, ha₀⟩, fun a ↦ ?_, hw0, hwsum, hy⟩⟩
  rw [hF_eq]
  exact hsing a

/-- Split-coordinate pullback map `(BaseFib h × RestHyp N d) × VerAmb N M →
HomogTupleSpace N d × VerAmb N M`. -/
@[expose] def splitVeroneseMap (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    (BaseFib h × RestHyp N d) × VerAmb N M → HomogTupleSpace N d × VerAmb N M :=
  Prod.map tupleOfSplit id

/-- `splitVeroneseMap N d M` is continuous. -/
@[fun_prop]
lemma continuous_splitVeroneseMap (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    Continuous (splitVeroneseMap N d M) :=
  ((tupleSplitHomeo N d).symm.continuous.congr fun v ↦
    tupleSplitHomeo_symm_apply v).prodMap continuous_id

/-- Slice pullback map `RestHyp N d × VerAmb N M → HomogTupleSpace N d × VerAmb N M`. -/
@[expose] def sliceVeroneseMap (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    RestHyp N d × VerAmb N M → HomogTupleSpace N d × VerAmb N M :=
  Prod.map (fun x ↦ tupleOfSplit (0, x)) id

/-- `sliceVeroneseMap N d M` is continuous. -/
@[fun_prop]
lemma continuous_sliceVeroneseMap (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    Continuous (sliceVeroneseMap N d M) := by
  have hcont : Continuous (fun x : RestHyp N d ↦ tupleOfSplit (0, x)) :=
    ((tupleSplitHomeo N d).symm.continuous.congr fun v ↦
      tupleSplitHomeo_symm_apply v).comp (continuous_const.prodMk continuous_id)
  exact hcont.prodMap continuous_id

/-- `k`-th Vassiliev filtration locus over `V = BaseFib h × RestHyp N d`. -/
@[expose] def vassilievLocusV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  splitVeroneseMap N d M ⁻¹' vassilievLocus N d M k

/-- `k`-th Vassiliev filtration locus over `H = RestHyp N d`. -/
@[expose] def vassilievLocusH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  sliceVeroneseMap N d M ⁻¹' vassilievLocus N d M k

/-- Full singular convex-hull resolution locus over `V = BaseFib h × RestHyp N d`. -/
@[expose] def vassilievHullV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  splitVeroneseMap N d M ⁻¹' vassilievHull N d M

/-- Full singular convex-hull resolution locus over `H = RestHyp N d`. -/
@[expose] def vassilievHullH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  sliceVeroneseMap N d M ⁻¹' vassilievHull N d M

/-- Mid-stratum over `V`: `vassilievLocusV (k + 1)` restricted to `veroneseBaseSimplex (k + 1)`. -/
@[expose] def vassilievMidV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  splitVeroneseMap N d M ⁻¹' vassilievMid N d M k

/-- Mid-stratum over `H`: `vassilievLocusH (k + 1)` restricted to `veroneseBaseSimplex (k + 1)`. -/
@[expose] def vassilievMidH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  sliceVeroneseMap N d M ⁻¹' vassilievMid N d M k

/-- Zero-section locus `{0} ×ˢ veroneseSimplex N M s` in `H × VerAmb N M`. -/
@[expose] def vassilievZeroH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  sliceVeroneseMap N d M ⁻¹' vassilievZeroSlice N d M s

/-- Membership characterization for `vassilievZeroH N d M s`. -/
lemma mem_vassilievZeroH_iff {N h M s : ℕ} {d : Fin h → ℕ} {q : RestHyp N d × VerAmb N M} :
    q ∈ vassilievZeroH N d M s ↔ q.1 = 0 ∧ q.2 ∈ veroneseSimplex N M s := by
  change (tupleOfSplit (0, q.1), q.2) ∈ vassilievZeroSlice N d M s ↔ _
  rw [mem_vassilievZeroSlice_iff, tupleOfSplit_zero_eq_zero_iff]

/-- Total bad closed sub-locus inside `vassilievLocusH N d M (k + 1)`. -/
@[expose] def vassilievBadH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  sliceVeroneseMap N d M ⁻¹' vassilievBadSlice N d M k

/-- Unclosed sheared zero-section graph over `veroneseSimplex N M s \ veroneseBaseSimplex N M s`. -/
def vassilievZeroRawV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  { q | q.2 ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s ∧
    q.1.2 = orderTwoShear d (simplexVertices N M s q.2) q.1.1 }

/-- Closed sheared zero-section locus `closure (vassilievZeroRawV N d M s)`. -/
def vassilievZeroV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  closure (vassilievZeroRawV N d M s)

/-- Total bad closed sub-locus inside `vassilievLocusV N d M (k + 1)`. -/
def vassilievBadV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  vassilievMidV N d M k ∪ vassilievZeroV N d M (k + 1)

/-- Membership characterization for `vassilievZeroRawV N d M s`. -/
lemma mem_vassilievZeroRawV_iff {N h M s : ℕ} {d : Fin h → ℕ}
    {q : (BaseFib h × RestHyp N d) × VerAmb N M} :
    q ∈ vassilievZeroRawV N d M s ↔
      q.2 ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s ∧
        q.1.2 = orderTwoShear d (simplexVertices N M s q.2) q.1.1 := by
  rfl

/-- Definitional identity `vassilievZeroV N d M s = closure (vassilievZeroRawV N d M s)`. -/
lemma vassilievZeroV_eq_closure (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    vassilievZeroV N d M s = closure (vassilievZeroRawV N d M s) := by rfl

/-- The `0`-th sheared zero-section locus `vassilievZeroV N d M 0` is empty. -/
@[simp]
lemma vassilievZeroV_zero (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M : ℕ) :
    vassilievZeroV N d M 0 = ∅ := by
  have hempty : vassilievZeroRawV N d M 0 = ∅ := by
    ext q; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, _⟩
    rw [veroneseSimplex_zero] at h1; exact h1.1
  rw [vassilievZeroV_eq_closure, hempty, closure_empty]

/-- Membership characterization for `vassilievBadV N d M k`. -/
lemma mem_vassilievBadV_iff {N h M k : ℕ} {d : Fin h → ℕ}
    {q : (BaseFib h × RestHyp N d) × VerAmb N M} :
    q ∈ vassilievBadV N d M k ↔
      q ∈ vassilievMidV N d M k ∨ q ∈ vassilievZeroV N d M (k + 1) := by rfl

/-- `vassilievZeroV N d M s` is closed. -/
lemma isClosed_vassilievZeroV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    IsClosed (vassilievZeroV N d M s) :=
  isClosed_closure

/-- `vassilievBadV N d M k` is closed. -/
lemma isClosed_vassilievBadV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    IsClosed (vassilievBadV N d M k) :=
  (((isClosed_vassilievLocus N d M (k + 1)).inter
    (isClosed_univ.prod (isClosed_veroneseBaseSimplex N M (k + 1)))).preimage
      (continuous_splitVeroneseMap N d M)).union (isClosed_vassilievZeroV N d M (k + 1))

/-- Inclusion `vassilievZeroV N d M s ⊆ vassilievLocusV N d M s` under degree bounds. -/
lemma vassilievZeroV_subset_vassilievLocusV {N h M s : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hs : 2 * s ≤ M + 1) (hd : ∀ j, 2 * s ≤ d j) :
    vassilievZeroV N d M s ⊆ vassilievLocusV N d M s := by
  refine closure_minimal ?_
    ((isClosed_vassilievLocus N d M s).preimage (continuous_splitVeroneseMap N d M))
  rintro ⟨⟨a, x⟩, y⟩ ⟨hy, hx⟩
  change (tupleOfSplit (a, x), y) ∈ vassilievLocus N d M s
  rw [mem_vassilievLocus_iff_forall_simplexVertices hs hy]
  intro q hq
  have hcard := card_simplexVertices hs hy
  have hhd : ∀ j, 2 * (simplexVertices N M s y).card ≤ d j := fun j ↦ by rw [hcard]; exact hd j
  have hqb : q ≠ basePoint N := fun h ↦ basePoint_notMem_simplexVertices hs hy (h ▸ hq)
  dsimp only at hx
  have h1 : ((a, x) : BaseFib h × RestHyp N d) =
      (0 + a, 0 + orderTwoShear d (simplexVertices N M s y) a) := by
    rw [zero_add, zero_add, hx]
  rw [h1, isSingularAt_add_orderTwoShear_iff hhd 0 a 0 hq hqb,
    (tupleOfSplit_zero_eq_zero_iff (0 : RestHyp N d)).2 rfl]
  exact isSingularAt_zero hh q

/-- Inclusion `vassilievLocusV N d M k ⊆ vassilievBadV N d M k`. -/
lemma vassilievLocusV_subset_vassilievBadV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    vassilievLocusV N d M k ⊆ vassilievBadV N d M k := fun _ hq ↦
  Or.inl ⟨vassilievLocus_subset_succ N d M k hq, ⟨trivial,
    veroneseSimplex_subset_veroneseBaseSimplex_succ N M k
      (snd_mem_veroneseSimplex_of_mem_vassilievLocus hq)⟩⟩

/-- Inclusion `vassilievBadV N d M k ⊆ vassilievLocusV N d M (k + 1)` under degree bounds. -/
lemma vassilievBadV_subset_vassilievLocusV_succ {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j) :
    vassilievBadV N d M k ⊆ vassilievLocusV N d M (k + 1) := by
  rintro q (hq | hq)
  · exact hq.1
  · exact vassilievZeroV_subset_vassilievLocusV hh hs hd hq

/-- Away from `veroneseBaseSimplex N M s`, `vassilievZeroV N d M s` equals `vassilievZeroRawV`. -/
lemma mem_vassilievZeroV_iff_of_notMem_base {N h M s : ℕ} {d : Fin h → ℕ}
    (hs : 2 * s ≤ M + 1) {v : BaseFib h × RestHyp N d} {y : VerAmb N M}
    (hy_not : y ∉ veroneseBaseSimplex N M s) :
    (v, y) ∈ vassilievZeroV N d M s ↔ (v, y) ∈ vassilievZeroRawV N d M s := by
  refine ⟨fun hmem ↦ ?_, fun hraw ↦ subset_closure hraw⟩
  have hsub_simplex : vassilievZeroV N d M s ⊆ Set.univ ×ˢ veroneseSimplex N M s :=
    closure_minimal (fun q hq ↦ ⟨trivial, hq.1.1⟩)
      (isClosed_univ.prod (isClosed_veroneseSimplex N M s))
  have hy_mem : y ∈ veroneseSimplex N M s \ veroneseBaseSimplex N M s :=
    ⟨(hsub_simplex hmem).2, hy_not⟩
  refine ⟨hy_mem, ?_⟩
  let U : Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
    Set.univ ×ˢ (veroneseSimplex N M s \ veroneseBaseSimplex N M s)
  let G : (BaseFib h × RestHyp N d) × VerAmb N M → RestHyp N d :=
    fun q ↦ q.1.2 - orderTwoShear d (simplexVertices N M s q.2) q.1.1
  have hG_cont : ContinuousOn G U := by
    refine continuousOn_pi.2 fun r ↦ ?_
    have h1 : ContinuousOn (fun q : (BaseFib h × RestHyp N d) × VerAmb N M ↦ q.1.2 r) U :=
      ((continuous_apply r).comp (continuous_snd.comp continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun q : (BaseFib h × RestHyp N d) × VerAmb N M ↦ q.1.1 r.1.1) U :=
      ((continuous_apply r.1.1).comp (continuous_fst.comp continuous_fst)).continuousOn
    have h3 : ContinuousOn (fun q : (BaseFib h × RestHyp N d) × VerAmb N M ↦
        (canonicalOrderTwoPoly (d r.1.1) (simplexVertices N M s q.2)).coeff r.1.2.1) U :=
      (continuousOn_coeff_canonicalOrderTwoPoly_simplexVertices hs (d r.1.1) r.1.2.1).comp
        continuousOn_snd (fun q hq ↦ hq.2)
    exact (h1.sub (h2.mul h3)).congr fun q _ ↦ by
      simp only [G, Pi.sub_apply, Pi.mul_apply, orderTwoShear_apply]
  have hEq0 : G (v, y) = 0 := by
    have hmem_clU : (⟨(v, y), ⟨trivial, hy_mem⟩⟩ : ↥U) ∈
        closure ((Subtype.val : ↥U → _) ⁻¹' vassilievZeroRawV N d M s) := by
      rw [vassilievZeroV_eq_closure] at hmem
      rw [Metric.mem_closure_iff] at hmem ⊢
      intro ε hε
      obtain ⟨q, hq, hdist⟩ := hmem ε hε
      exact ⟨⟨q, ⟨trivial, hq.1⟩⟩, hq, hdist⟩
    have hcl0 : IsClosed ((Set.domRestrict U G) ⁻¹' {0}) :=
      isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.1 hG_cont)
    have hsub0 : (Subtype.val : ↥U → _) ⁻¹' vassilievZeroRawV N d M s ⊆
        (Set.domRestrict U G) ⁻¹' {0} := fun q hq ↦ by
      change G q.1 = 0
      dsimp only [G]; rw [hq.2, sub_self]
    exact closure_minimal hsub0 hcl0 hmem_clU
  exact sub_eq_zero.1 hEq0

/-- Exact zero-section slice of `vassilievBadV`:
`((0, x), y) ∈ vassilievBadV ↔ (x, y) ∈ vassilievBadH`. -/
lemma mem_vassilievBadV_zero_iff {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j)
    (x : RestHyp N d) (y : VerAmb N M) :
    ((0, x), y) ∈ vassilievBadV N d M k ↔ (x, y) ∈ vassilievBadH N d M k := by
  constructor
  · rintro (hmid | hzero)
    · exact Or.inl hmid
    · by_cases hyb : y ∈ veroneseBaseSimplex N M (k + 1)
      · exact Or.inl ⟨vassilievZeroV_subset_vassilievLocusV hh hs hd hzero, trivial, hyb⟩
      · obtain ⟨hyU, hx⟩ := (mem_vassilievZeroV_iff_of_notMem_base hs hyb).1 hzero
        dsimp only at hx
        refine Or.inr (mem_vassilievZeroH_iff.2 ⟨?_, hyU.1⟩)
        ext r; simp [hx]
  · rintro (hmid | hzero)
    · exact Or.inl hmid
    · obtain ⟨hx0, hy⟩ := mem_vassilievZeroH_iff.1 hzero
      dsimp only at hx0 hy
      subst hx0
      by_cases hyb : y ∈ veroneseBaseSimplex N M (k + 1)
      · exact Or.inl ⟨vassilievZeroSlice_subset_vassilievLocus hh hzero, trivial, hyb⟩
      · refine Or.inr (subset_closure ⟨⟨hy, hyb⟩, ?_⟩)
        ext r; simp

end VassilievSets

end PaperLib.AlgebraicGeometry

end
