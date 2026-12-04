module

public import PaperLib.Optimization.Conic.SparseMoments.Cliques
public import PaperLib.Optimization.SumOfSquares.PolynomialOptimization
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Lasserre's Sparse Putinar Positivstellensatz

This module develops Lasserre's correlatively sparse Putinar Positivstellensatz for multivariate
real polynomial optimization over clique-structured basic closed semialgebraic sets under the
running intersection property (`PaperLib.Optimization.SparseMoments.HasRunningIntersection`), proved
under standard Lean axioms.

1. **Chain sparsity specialization**: `HasChainRunningIntersection` and `HasChainSparsity`
   (built on `PaperLib.Optimization.SparseMoments.IsCliqueCover`), together with the implications
   `HasChainRunningIntersection.hasRunningIntersection` and
   `HasChainSparsity.hasRunningIntersection` into
   `PaperLib.Optimization.SparseMoments.HasRunningIntersection`.
2. **Archimedean ideal–quadratic-module Putinar theorem**:
   `isQuadraticModule_idealAddQuadraticModule`, `basicClosedSet_idealAddQuadraticModule`,
   `mem_idealAddQuadraticModule_of_forall_eval_pos`,
   `isArchimedeanQuadraticModule_idealAddQuadraticModule_of_ball`, and finite-degree extraction
   `exists_isDegreeBoundedIdealQMMem_of_mem_idealAddQuadraticModule`.
3. **Continuous and polynomial separation on compact sets**:
   `exists_continuous_separator_of_compact_sum_pos` via a finite metric partition of unity on
   overlapping compact projections, and `exists_mvPolynomial_near_continuousMap` via the
   Stone–Weierstrass theorem.
4. **Lasserre's sparse Putinar Positivstellensatz**: `sparsePolyBasicSet`,
   `exists_sparse_putinar_decomp` (by induction on the number of cliques using RIP, continuous
   separation, Stone–Weierstrass approximation, and Putinar's Positivstellensatz), and its
   degree-bounded corollary `exists_sparse_degreeBounded_decomp`.
5. **Non-vacuity and sharpness**: a concrete two-clique chain witness on `Fin 3`
   (`sparse_putinar_chain_two_cliques_witness`) and a one-clique hyperbola-sector sharpness
   result showing failure of the archimedean property despite compactness
   (`not_isArchimedean_hyperbolaSector_sharpness`).

## Main declarations

- `Optimization.SumOfSquares.HasChainRunningIntersection`,
  `Optimization.SumOfSquares.HasChainSparsity`,
  `Optimization.SumOfSquares.HasChainRunningIntersection.hasRunningIntersection`,
  `Optimization.SumOfSquares.HasChainSparsity.hasRunningIntersection`.
- `Optimization.SumOfSquares.isQuadraticModule_idealAddQuadraticModule`,
  `Optimization.SumOfSquares.basicClosedSet_idealAddQuadraticModule`,
  `Optimization.SumOfSquares.mem_idealAddQuadraticModule_of_forall_eval_pos`,
  `Optimization.SumOfSquares.isArchimedeanQuadraticModule_idealAddQuadraticModule_of_ball`,
  `Optimization.SumOfSquares.exists_isDegreeBoundedIdealQMMem_of_mem_idealAddQuadraticModule`.
- `Optimization.SumOfSquares.exists_continuous_separator_of_compact_sum_pos`,
  `Optimization.SumOfSquares.exists_mvPolynomial_near_continuousMap`.
- `Optimization.SumOfSquares.sparsePolyBasicSet`,
  `Optimization.SumOfSquares.exists_sparse_putinar_decomp`,
  `Optimization.SumOfSquares.exists_sparse_degreeBounded_decomp`.
- `Optimization.SumOfSquares.sparse_putinar_chain_two_cliques_witness`,
  `Optimization.SumOfSquares.not_isArchimedean_hyperbolaSector_sharpness`.
-/

public section

open Set MvPolynomial PaperLib.Optimization.SparseMoments

namespace Optimization.SumOfSquares

/-! ### 1. Chain Sparsity Definitions -/

/-- The chain running intersection property: for every `k > 0`, the intersection of `cliques k`
with the union of all earlier cliques equals its intersection with the immediate predecessor
`cliques (k - 1)`. -/
def HasChainRunningIntersection {σ : Type*} [DecidableEq σ] {N : ℕ}
    (cliques : Fin N → Finset σ) : Prop :=
  ∀ (k : Fin N) (hk : 0 < k.1),
    ((Finset.Iio k).biUnion cliques) ∩ cliques k =
      cliques ⟨k.1 - 1, by omega⟩ ∩ cliques k

/-- Definitional unfolding of `Optimization.SumOfSquares.HasChainRunningIntersection`. -/
theorem hasChainRunningIntersection_def {σ : Type*} [DecidableEq σ] {N : ℕ}
    (cliques : Fin N → Finset σ) :
    HasChainRunningIntersection cliques =
      (∀ (k : Fin N) (hk : 0 < k.1),
        ((Finset.Iio k).biUnion cliques) ∩ cliques k =
          cliques ⟨k.1 - 1, by omega⟩ ∩ cliques k) := by
  rfl

@[simp, grind =]
theorem hasChainRunningIntersection_iff {σ : Type*} [DecidableEq σ] {N : ℕ}
    {cliques : Fin N → Finset σ} :
    HasChainRunningIntersection cliques ↔
      ∀ (k : Fin N) (hk : 0 < k.1),
        ((Finset.Iio k).biUnion cliques) ∩ cliques k =
          cliques ⟨k.1 - 1, by omega⟩ ∩ cliques k := by
  rfl

/-- Chain sparsity for a family of cliques covering a finite variable set `σ`: the cliques form a
clique cover (`PaperLib.Optimization.SparseMoments.IsCliqueCover`) and satisfy
`HasChainRunningIntersection`. -/
def HasChainSparsity {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    (cliques : Fin N → Finset σ) : Prop :=
  IsCliqueCover cliques ∧ HasChainRunningIntersection cliques

/-- Definitional unfolding of `Optimization.SumOfSquares.HasChainSparsity`. -/
theorem hasChainSparsity_def {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    (cliques : Fin N → Finset σ) :
    HasChainSparsity cliques =
      (IsCliqueCover cliques ∧ HasChainRunningIntersection cliques) := by
  rfl

@[simp, grind =]
theorem hasChainSparsity_iff {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    {cliques : Fin N → Finset σ} :
    HasChainSparsity cliques ↔
      IsCliqueCover cliques ∧ HasChainRunningIntersection cliques := by
  rfl

/-- Chain running intersection implies `PaperLib.Optimization.SparseMoments.HasRunningIntersection`
by choosing the immediate predecessor `p = k - 1`. -/
theorem HasChainRunningIntersection.hasRunningIntersection {σ : Type*} [DecidableEq σ] {N : ℕ}
    {cliques : Fin N → Finset σ} (h : HasChainRunningIntersection cliques) :
    HasRunningIntersection cliques := by
  rw [PaperLib.Optimization.SparseMoments.hasRunningIntersection_iff]
  intro k hk
  refine ⟨⟨k.1 - 1, by omega⟩, Nat.sub_lt hk zero_lt_one, ?_⟩
  rw [Finset.inter_comm, h k hk]
  exact Finset.inter_subset_left

/-- Chain sparsity implies `PaperLib.Optimization.SparseMoments.HasRunningIntersection`. -/
theorem HasChainSparsity.hasRunningIntersection {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    {cliques : Fin N → Finset σ} (h : HasChainSparsity cliques) :
    HasRunningIntersection cliques :=
  h.2.hasRunningIntersection

/-! ### 2. Archimedean Ideal–Quadratic-Module Putinar Lemma -/

/-- The ideal–quadratic-module sum `Ideal(eqs) + QM[ineqs]` is a quadratic module in any
commutative ring. -/
theorem isQuadraticModule_idealAddQuadraticModule {R : Type*} [CommRing R] (eqs ineqs : Set R) :
    (idealAddQuadraticModule eqs ineqs).IsQuadraticModule := by
  rw [AddSubmonoid.isQuadraticModule_iff]
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ineqs
  refine ⟨?_, ?_⟩
  · exact mem_idealAddQuadraticModule_iff.2
      ⟨0, Ideal.zero_mem _, 1, hqm.one_mem, zero_add 1⟩
  · intro a x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_idealAddQuadraticModule_iff.1 hx
    refine mem_idealAddQuadraticModule_iff.2
      ⟨a ^ 2 * u, Ideal.mul_mem_left _ _ hu, a ^ 2 * v, hqm.sq_mul_mem a hv, ?_⟩
    ring

/-- The basic closed semialgebraic locus of `idealAddQuadraticModule eqs ineqs` coincides with
`polyBasicSet eqs ineqs`. -/
theorem basicClosedSet_idealAddQuadraticModule {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) :
    MvPolynomial.basicClosedSet
        (idealAddQuadraticModule eqs ineqs : Set (MvPolynomial σ ℝ)) =
      polyBasicSet eqs ineqs := by
  ext x
  simp only [MvPolynomial.mem_basicClosedSet_iff, mem_polyBasicSet_iff, SetLike.mem_coe]
  constructor
  · intro hx
    refine ⟨fun p hp ↦ le_antisymm ?_ ?_, fun q hq ↦ ?_⟩
    · have hneg : -p ∈ idealAddQuadraticModule eqs ineqs :=
        mem_idealAddQuadraticModule_iff.2
          ⟨-p, (Ideal.span eqs).neg_mem (Ideal.subset_span hp), 0, zero_mem _, add_zero (-p)⟩
      have hval := hx (-p) hneg
      rw [map_neg, neg_nonneg] at hval
      exact hval
    · exact hx p (mem_idealAddQuadraticModule_iff.2
        ⟨p, Ideal.subset_span hp, 0, zero_mem _, add_zero p⟩)
    · exact hx q (mem_idealAddQuadraticModule_iff.2
        ⟨0, Ideal.zero_mem _, q, AddSubmonoid.subset_quadraticModuleClosure ineqs hq, zero_add q⟩)
  · intro hx f hf
    exact eval_nonneg_of_mem_idealAddQuadraticModule hf (mem_polyBasicSet_iff.2 hx)

/-- Putinar's Positivstellensatz for an archimedean ideal–quadratic-module cone: every polynomial
strictly positive on `polyBasicSet eqs ineqs` belongs to `idealAddQuadraticModule eqs ineqs`. -/
theorem mem_idealAddQuadraticModule_of_forall_eval_pos {σ : Type*} [Finite σ]
    {eqs ineqs : Set (MvPolynomial σ ℝ)}
    (harch : (idealAddQuadraticModule eqs ineqs).IsArchimedeanQuadraticModule)
    {f : MvPolynomial σ ℝ}
    (hf : ∀ x ∈ polyBasicSet eqs ineqs, 0 < MvPolynomial.eval x f) :
    f ∈ idealAddQuadraticModule eqs ineqs := by
  refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch ?_
  rwa [basicClosedSet_idealAddQuadraticModule]

/-- Ball-containment criterion for the archimedean property of `idealAddQuadraticModule eqs ineqs`:
if `C R - ∑ i, X i ^ 2` belongs to `idealAddQuadraticModule eqs ineqs`, then the cone is
archimedean. -/
theorem isArchimedeanQuadraticModule_idealAddQuadraticModule_of_ball {σ : Type*} [Fintype σ]
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {R : ℝ}
    (hball : MvPolynomial.C R - ∑ i : σ, (MvPolynomial.X i : MvPolynomial σ ℝ) ^ 2 ∈
      idealAddQuadraticModule eqs ineqs) :
    (idealAddQuadraticModule eqs ineqs).IsArchimedeanQuadraticModule := by
  have hqm := isQuadraticModule_idealAddQuadraticModule eqs ineqs
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  refine ⟨hqm, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨N, ?_⟩
  have hdiff_nonneg : 0 ≤ (N : ℝ) - R := sub_nonneg.2 hN
  have hsq : (C (Real.sqrt ((N : ℝ) - R)) : MvPolynomial σ ℝ) ^ 2 = C ((N : ℝ) - R) := by
    rw [← map_pow, Real.sq_sqrt hdiff_nonneg]
  have hconst_mem : (C ((N : ℝ) - R) : MvPolynomial σ ℝ) ∈ idealAddQuadraticModule eqs ineqs := by
    rw [← hsq]
    exact hqm.sq_mem _
  have hsum := (idealAddQuadraticModule eqs ineqs).add_mem hconst_mem hball
  convert hsum using 1
  rw [map_sub, map_natCast]
  ring

private lemma isDegreeBoundedIdealQMMem_mono {σ : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    (hp : IsDegreeBoundedIdealQMMem k₁ eqs ineqs p) :
    IsDegreeBoundedIdealQMMem k₂ eqs ineqs p := by
  rw [isDegreeBoundedIdealQMMem_def] at hp ⊢
  obtain ⟨l₁, h₁, r₁, l₂, h₂, σ₂, σ₀, hσ₀, hr₁, hσ₂, rfl⟩ := hp
  refine ⟨l₁, h₁, r₁, l₂, h₂, σ₂, σ₀, hσ₀.mono hk, ?_, ?_, rfl⟩
  · intro a
    have ⟨hd1, hd2⟩ := hr₁ a
    exact ⟨by omega, by omega⟩
  · intro b
    have ⟨hd1, hd2⟩ := hσ₂ b
    exact ⟨by omega, hd2.mono (by omega)⟩

private lemma isDegreeBoundedIdealQMMem_add {σ : Type*} {k : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {p q : MvPolynomial σ ℝ}
    (hp : IsDegreeBoundedIdealQMMem k eqs ineqs p)
    (hq : IsDegreeBoundedIdealQMMem k eqs ineqs q) :
    IsDegreeBoundedIdealQMMem k eqs ineqs (p + q) := by
  rw [isDegreeBoundedIdealQMMem_def] at hp hq ⊢
  obtain ⟨l₁, h₁, r₁, l₂, h₂, σ₂, σ₀, hσ₀, hr₁, hσ₂, rfl⟩ := hp
  obtain ⟨l₁', h₁', r₁', l₂', h₂', σ₂', σ₀', hσ₀', hr₁', hσ₂', rfl⟩ := hq
  refine ⟨l₁ + l₁', Fin.append h₁ h₁', Fin.append r₁ r₁',
    l₂ + l₂', Fin.append h₂ h₂', Fin.append σ₂ σ₂', σ₀ + σ₀',
    hσ₀.add hσ₀', ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simpa [Fin.append_left] using hr₁ i
    · simpa [Fin.append_right] using hr₁' j
  · intro b
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
    · simpa [Fin.append_left] using hσ₂ i
    · simpa [Fin.append_right] using hσ₂' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

private lemma exists_fin_sum_of_mem_ideal_span {R : Type*} [CommRing R] {S : Set R} {a : R}
    (ha : a ∈ Ideal.span S) :
    ∃ (l : ℕ) (h : Fin l → S) (r : Fin l → R), a = ∑ i, r i * (h i).1 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · intro x hx
    exact ⟨1, fun _ ↦ ⟨x, hx⟩, fun _ ↦ 1, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro x y _ _ ⟨l₁, h₁, r₁, rfl⟩ ⟨l₂, h₂, r₂, rfl⟩
    refine ⟨l₁ + l₂, Fin.append h₁ h₂, Fin.append r₁ r₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  · rintro c x _ ⟨l, h, r, rfl⟩
    refine ⟨l, h, fun i ↦ c * r i, ?_⟩
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_isDegreeBoundedIdealQMMem_of_mem_ideal_span {σ : Type*}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {a : MvPolynomial σ ℝ} (ha : a ∈ Ideal.span eqs) :
    ∃ k : ℕ, IsDegreeBoundedIdealQMMem k eqs ineqs a := by
  obtain ⟨l, h, r, rfl⟩ := exists_fin_sum_of_mem_ideal_span ha
  let k : ℕ := Finset.univ.sup fun i : Fin l ↦ polyHalfDegree (h i).1 + (r i).totalDegree
  refine ⟨k, ?_⟩
  rw [isDegreeBoundedIdealQMMem_def]
  refine ⟨l, h, r, 0, Fin.elim0, Fin.elim0, 0, isBoundedDegreeSOS_zero k, ?_,
    fun b ↦ Fin.elim0 b, by simp⟩
  intro i
  have hle : polyHalfDegree (h i).1 + (r i).totalDegree ≤ k :=
    Finset.le_sup (f := fun i : Fin l ↦ polyHalfDegree (h i).1 + (r i).totalDegree)
      (Finset.mem_univ i)
  have hdeg := totalDegree_le_two_mul_polyHalfDegree (h i).1
  exact ⟨by omega, by omega⟩

private lemma exists_isDegreeBoundedIdealQMMem_of_mem_quadraticModuleClosure {σ : Type*}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {b : MvPolynomial σ ℝ}
    (hb : b ∈ AddSubmonoid.quadraticModuleClosure ineqs) :
    ∃ k : ℕ, IsDegreeBoundedIdealQMMem k eqs ineqs b := by
  rw [AddSubmonoid.quadraticModuleClosure_def] at hb
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hb
  · rintro y (⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩)
    · refine ⟨a.totalDegree, ?_⟩
      rw [isDegreeBoundedIdealQMMem_def]
      exact ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, a ^ 2,
        isBoundedDegreeSOS_sq le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    · refine ⟨a.totalDegree + polyHalfDegree g, ?_⟩
      rw [isDegreeBoundedIdealQMMem_def]
      refine ⟨0, Fin.elim0, Fin.elim0, 1, fun _ ↦ ⟨g, hg⟩, fun _ ↦ a ^ 2, 0,
        isBoundedDegreeSOS_zero _, fun i ↦ Fin.elim0 i, fun _ ↦ ?_, by simp⟩
      dsimp only
      have hdeg := totalDegree_le_two_mul_polyHalfDegree g
      refine ⟨by omega, isBoundedDegreeSOS_sq (by omega)⟩
  · refine ⟨0, ?_⟩
    rw [isDegreeBoundedIdealQMMem_def]
    exact ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, 0,
      isBoundedDegreeSOS_zero 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  · rintro x y _ _ ⟨k₁, hx⟩ ⟨k₂, hy⟩
    exact ⟨max k₁ k₂, isDegreeBoundedIdealQMMem_add
      (isDegreeBoundedIdealQMMem_mono (le_max_left k₁ k₂) hx)
      (isDegreeBoundedIdealQMMem_mono (le_max_right k₁ k₂) hy)⟩

/-- Every element of `idealAddQuadraticModule eqs ineqs` admits a degree-`2k` certificate for all
sufficiently large relaxation orders `k ≥ k₀`. -/
theorem exists_isDegreeBoundedIdealQMMem_of_mem_idealAddQuadraticModule {σ : Type*}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    (hp : p ∈ idealAddQuadraticModule eqs ineqs) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsDegreeBoundedIdealQMMem k eqs ineqs p := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_idealAddQuadraticModule_iff.1 hp
  obtain ⟨k₁, hk₁⟩ := exists_isDegreeBoundedIdealQMMem_of_mem_ideal_span (ineqs := ineqs) ha
  obtain ⟨k₂, hk₂⟩ := exists_isDegreeBoundedIdealQMMem_of_mem_quadraticModuleClosure (eqs := eqs) hb
  refine ⟨max k₁ k₂, fun k hk ↦ isDegreeBoundedIdealQMMem_add
    (isDegreeBoundedIdealQMMem_mono (le_trans (le_max_left k₁ k₂) hk) hk₁)
    (isDegreeBoundedIdealQMMem_mono (le_trans (le_max_right k₁ k₂) hk) hk₂)⟩

/-! ### 3. Elementary Continuous and Polynomial Separation on Compact Sets -/

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  revert hg
  refine Finset.induction_on s (fun _ ↦ by simpa using continuous_const) ?_
  intro a t ha ih hg
  have h1 : Continuous (g a) := hg a (Finset.mem_insert_self a t)
  have h2 : Continuous (fun x ↦ ∑ i ∈ t, g i x) :=
    ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
  have heq : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x := by
    ext x
    exact Finset.sum_insert ha
  rw [heq]
  exact h1.add h2

private lemma exists_local_separator_ball
    {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [MetricSpace γ]
    {K₁ : Set α} {K₂ : Set β} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {π₁ : α → γ} {π₂ : β → γ} (hπ₁ : Continuous π₁) (hπ₂ : Continuous π₂)
    {F₁ : α → ℝ} {F₂ : β → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hpos : ∀ a ∈ K₁, ∀ b ∈ K₂, π₁ a = π₂ b → 0 < F₁ a + F₂ b)
    (w : γ) :
    ∃ (c : ℝ) (r : ℝ), 0 < r ∧
      (∀ a ∈ K₁, π₁ a ∈ Metric.ball w r → c < F₁ a) ∧
      (∀ b ∈ K₂, π₂ b ∈ Metric.ball w r → 0 < F₂ b + c) := by
  have hA_comp : IsCompact (K₁ ∩ π₁ ⁻¹' {w}) :=
    hK₁.inter_right (isClosed_singleton.preimage hπ₁)
  have hB_comp : IsCompact (K₂ ∩ π₂ ⁻¹' {w}) :=
    hK₂.inter_right (isClosed_singleton.preimage hπ₂)
  have hc_exists : ∃ c : ℝ,
      (∀ a ∈ K₁, π₁ a = w → c < F₁ a) ∧ (∀ b ∈ K₂, π₂ b = w → 0 < F₂ b + c) := by
    by_cases hA : (K₁ ∩ π₁ ⁻¹' {w}).Nonempty
    · obtain ⟨a₀, ha₀, hmin₁⟩ := hA_comp.exists_isMinOn hA hF₁.continuousOn
      by_cases hB : (K₂ ∩ π₂ ⁻¹' {w}).Nonempty
      · obtain ⟨b₀, hb₀, hmin₂⟩ := hB_comp.exists_isMinOn hB hF₂.continuousOn
        refine ⟨(F₁ a₀ - F₂ b₀) / 2, fun a ha hπa ↦ ?_, fun b hb hπb ↦ ?_⟩
        · have h1 : F₁ a₀ ≤ F₁ a := hmin₁ ⟨ha, hπa⟩
          have h2 : 0 < F₁ a₀ + F₂ b₀ := hpos a₀ ha₀.1 b₀ hb₀.1 (ha₀.2.trans hb₀.2.symm)
          linarith
        · have h1 : F₂ b₀ ≤ F₂ b := hmin₂ ⟨hb, hπb⟩
          have h2 : 0 < F₁ a₀ + F₂ b₀ := hpos a₀ ha₀.1 b₀ hb₀.1 (ha₀.2.trans hb₀.2.symm)
          linarith
      · refine ⟨F₁ a₀ - 1, fun a ha hπa ↦ ?_, fun b hb hπb ↦ ?_⟩
        · have h1 : F₁ a₀ ≤ F₁ a := hmin₁ ⟨ha, hπa⟩
          linarith
        · exact absurd ⟨b, hb, hπb⟩ hB
    · by_cases hB : (K₂ ∩ π₂ ⁻¹' {w}).Nonempty
      · obtain ⟨b₀, hb₀, hmin₂⟩ := hB_comp.exists_isMinOn hB hF₂.continuousOn
        refine ⟨1 - F₂ b₀, fun a ha hπa ↦ ?_, fun b hb hπb ↦ ?_⟩
        · exact absurd ⟨a, ha, hπa⟩ hA
        · have h1 : F₂ b₀ ≤ F₂ b := hmin₂ ⟨hb, hπb⟩
          linarith
      · exact ⟨0, fun a ha hπa ↦ absurd ⟨a, ha, hπa⟩ hA,
          fun b hb hπb ↦ absurd ⟨b, hb, hπb⟩ hB⟩
  obtain ⟨c, hc₁, hc₂⟩ := hc_exists
  have hS₁_closed : IsClosed (π₁ '' (K₁ ∩ {a | F₁ a ≤ c})) :=
    ((hK₁.inter_right (isClosed_le hF₁ continuous_const)).image hπ₁).isClosed
  have hw₁ : w ∉ π₁ '' (K₁ ∩ {a | F₁ a ≤ c}) := by
    rintro ⟨a, ⟨ha, hle⟩, hπa⟩
    exact absurd (hc₁ a ha hπa) (not_lt.2 hle)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.isOpen_iff.1 hS₁_closed.isOpen_compl w hw₁
  have hS₂_closed : IsClosed (π₂ '' (K₂ ∩ {b | F₂ b + c ≤ 0})) :=
    ((hK₂.inter_right (isClosed_le (hF₂.add continuous_const) continuous_const)).image
      hπ₂).isClosed
  have hw₂ : w ∉ π₂ '' (K₂ ∩ {b | F₂ b + c ≤ 0}) := by
    rintro ⟨b, ⟨hb, hle⟩, hπb⟩
    exact absurd (hc₂ b hb hπb) (not_lt.2 hle)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    Metric.isOpen_iff.1 hS₂_closed.isOpen_compl w hw₂
  refine ⟨c, min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun a ha hball ↦ ?_, fun b hb hball ↦ ?_⟩
  · by_contra hle
    have hmem : π₁ a ∈ Metric.ball w r₁ :=
      Metric.ball_subset_ball (min_le_left r₁ r₂) hball
    exact hr₁_sub hmem ⟨a, ⟨ha, not_lt.1 hle⟩, rfl⟩
  · by_contra hle
    have hmem : π₂ b ∈ Metric.ball w r₂ :=
      Metric.ball_subset_ball (min_le_right r₁ r₂) hball
    exact hr₂_sub hmem ⟨b, ⟨hb, not_lt.1 hle⟩, rfl⟩

/-- Continuous separation on overlapping compact projections: if `F₁ a + F₂ b > 0` whenever
`a ∈ K₁`, `b ∈ K₂`, and `π₁ a = π₂ b`, then there is a continuous function `h : C(W, ℝ)` on any
compact `W` containing `π₁ '' K₁ ∪ π₂ '' K₂` such that `h (π₁ a) < F₁ a` on `K₁` and
`0 < F₂ b + h (π₂ b)` on `K₂`. -/
theorem exists_continuous_separator_of_compact_sum_pos
    {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [MetricSpace γ]
    {K₁ : Set α} {K₂ : Set β} {W : Set γ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hW : IsCompact W)
    {π₁ : α → γ} {π₂ : β → γ} (hπ₁ : Continuous π₁) (hπ₂ : Continuous π₂)
    (hK₁W : Set.MapsTo π₁ K₁ W) (hK₂W : Set.MapsTo π₂ K₂ W)
    {F₁ : α → ℝ} {F₂ : β → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hpos : ∀ a ∈ K₁, ∀ b ∈ K₂, π₁ a = π₂ b → 0 < F₁ a + F₂ b) :
    ∃ h : C(W, ℝ),
      (∀ a (ha : a ∈ K₁), h ⟨π₁ a, hK₁W ha⟩ < F₁ a) ∧
      (∀ b (hb : b ∈ K₂), 0 < F₂ b + h ⟨π₂ b, hK₂W hb⟩) := by
  classical
  have hloc : ∀ w : γ, ∃ cr : ℝ × ℝ, 0 < cr.2 ∧
      (∀ a ∈ K₁, π₁ a ∈ Metric.ball w cr.2 → cr.1 < F₁ a) ∧
      (∀ b ∈ K₂, π₂ b ∈ Metric.ball w cr.2 → 0 < F₂ b + cr.1) := by
    intro w
    obtain ⟨c, r, hr, h1, h2⟩ :=
      exists_local_separator_ball hK₁ hK₂ hπ₁ hπ₂ hF₁ hF₂ hpos w
    exact ⟨(c, r), hr, h1, h2⟩
  choose cr hcr_pos hcr₁ hcr₂ using hloc
  let c : γ → ℝ := fun w ↦ (cr w).1
  let r : γ → ℝ := fun w ↦ (cr w).2
  have hcov : W ⊆ ⋃ w : γ, Metric.ball w (r w) :=
    fun w _ ↦ Set.mem_iUnion.2 ⟨w, Metric.mem_ball_self (hcr_pos w)⟩
  obtain ⟨T, hT_cov⟩ := hW.elim_finite_subcover (fun w : γ ↦ Metric.ball w (r w))
    (fun w ↦ Metric.isOpen_ball) hcov
  let φ : γ → γ → ℝ := fun t x ↦ max 0 (r t - dist x t)
  have hφ_cont : ∀ t, Continuous (φ t) := fun t ↦
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hφ_nonneg : ∀ t x, 0 ≤ φ t x := fun t x ↦ le_max_left _ _
  have hφ_pos_iff : ∀ t x, 0 < φ t x ↔ x ∈ Metric.ball t (r t) := by
    intro t x
    simp only [φ, lt_max_iff, lt_self_iff_false, false_or, sub_pos, Metric.mem_ball]
  have hdenom_pos : ∀ w : W, 0 < ∑ t ∈ T, φ t w.1 := by
    intro w
    have hw : w.1 ∈ ⋃ t ∈ T, Metric.ball t (r t) := hT_cov w.2
    simp only [Set.mem_iUnion] at hw
    obtain ⟨t₀, ht₀, hball⟩ := hw
    exact Finset.sum_pos' (fun t _ ↦ hφ_nonneg t w.1)
      ⟨t₀, ht₀, (hφ_pos_iff t₀ w.1).2 hball⟩
  let h : C(W, ℝ) :=
    ⟨fun w ↦ (∑ t ∈ T, φ t w.1 * c t) / (∑ t ∈ T, φ t w.1),
      (continuous_sum_finset T (fun t (w : W) ↦ φ t w.1 * c t) fun t _ ↦
        ((hφ_cont t).comp continuous_subtype_val).mul continuous_const).div
        (continuous_sum_finset T (fun t (w : W) ↦ φ t w.1) fun t _ ↦
          (hφ_cont t).comp continuous_subtype_val)
        (fun w ↦ ne_of_gt (hdenom_pos w))⟩
  refine ⟨h, ?_, ?_⟩
  · intro a ha
    have hden : 0 < ∑ t ∈ T, φ t (π₁ a) := hdenom_pos ⟨π₁ a, hK₁W ha⟩
    change (∑ t ∈ T, φ t (π₁ a) * c t) / (∑ t ∈ T, φ t (π₁ a)) < F₁ a
    rw [div_lt_iff₀ hden, Finset.mul_sum]
    have hw : π₁ a ∈ ⋃ t ∈ T, Metric.ball t (r t) := hT_cov (hK₁W ha)
    simp only [Set.mem_iUnion] at hw
    obtain ⟨t₀, ht₀, hball₀⟩ := hw
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, ht₀, ?_⟩
    · by_cases hball : π₁ a ∈ Metric.ball t (r t)
      · have hpos_φ : 0 < φ t (π₁ a) := (hφ_pos_iff t (π₁ a)).2 hball
        have hlt : c t < F₁ a := hcr₁ t a ha hball
        nlinarith
      · have hzero : φ t (π₁ a) = 0 :=
          le_antisymm (not_lt.1 (fun hlt ↦ hball ((hφ_pos_iff t (π₁ a)).1 hlt)))
            (hφ_nonneg t (π₁ a))
        simp [hzero]
    · have hpos_φ : 0 < φ t₀ (π₁ a) := (hφ_pos_iff t₀ (π₁ a)).2 hball₀
      have hlt : c t₀ < F₁ a := hcr₁ t₀ a ha hball₀
      nlinarith
  · intro b hb
    have hden : 0 < ∑ t ∈ T, φ t (π₂ b) := hdenom_pos ⟨π₂ b, hK₂W hb⟩
    have hlt_neg : -F₂ b < h ⟨π₂ b, hK₂W hb⟩ := by
      change -F₂ b < (∑ t ∈ T, φ t (π₂ b) * c t) / (∑ t ∈ T, φ t (π₂ b))
      rw [lt_div_iff₀ hden, Finset.mul_sum]
      have hw : π₂ b ∈ ⋃ t ∈ T, Metric.ball t (r t) := hT_cov (hK₂W hb)
      simp only [Set.mem_iUnion] at hw
      obtain ⟨t₀, ht₀, hball₀⟩ := hw
      refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, ht₀, ?_⟩
      · by_cases hball : π₂ b ∈ Metric.ball t (r t)
        · have hpos_φ : 0 < φ t (π₂ b) := (hφ_pos_iff t (π₂ b)).2 hball
          have hlt : 0 < F₂ b + c t := hcr₂ t b hb hball
          nlinarith
        · have hzero : φ t (π₂ b) = 0 :=
            le_antisymm (not_lt.1 (fun hlt ↦ hball ((hφ_pos_iff t (π₂ b)).1 hlt)))
              (hφ_nonneg t (π₂ b))
          simp [hzero]
      · have hpos_φ : 0 < φ t₀ (π₂ b) := (hφ_pos_iff t₀ (π₂ b)).2 hball₀
        have hlt : 0 < F₂ b + c t₀ := hcr₂ t₀ b hb hball₀
        nlinarith
    linarith

/-- Stone–Weierstrass polynomial approximation on a compact subset `W ⊆ (ι → ℝ)`: every
continuous function `h : C(W, ℝ)` is uniformly approximated within `ε > 0` by a multivariate
polynomial `p : MvPolynomial ι ℝ`. -/
theorem exists_mvPolynomial_near_continuousMap {ι : Type*}
    {W : Set (ι → ℝ)} (hW : IsCompact W) (h : C(W, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, ∀ w : W, |MvPolynomial.eval w.1 p - h w| < ε := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let coord : ι → C(W, ℝ) := fun i ↦
    ⟨fun w : W ↦ w.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let Φ : MvPolynomial ι ℝ →ₐ[ℝ] C(W, ℝ) := MvPolynomial.aeval coord
  have hΦ_eval : ∀ (p : MvPolynomial ι ℝ) (w : W), Φ p w = MvPolynomial.eval w.1 p := by
    intro p w
    have hcomp : (ContinuousMap.evalAlgHom ℝ ℝ w).comp Φ = MvPolynomial.aeval w.1 := by
      ext i
      simp [Φ, coord]
    have h1 := AlgHom.congr_fun hcomp p
    simpa [MvPolynomial.coe_aeval_eq_eval] using h1
  have hsep : Φ.range.SeparatesPoints := by
    intro w₁ w₂ hne
    have hval : w₁.1 ≠ w₂.1 := fun heq ↦ hne (Subtype.ext heq)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hval
    refine ⟨⇑(Φ (X i)), ⟨Φ (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
    simpa [Φ, coord] using hi
  obtain ⟨⟨g, ⟨p, rfl⟩⟩, hdist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      Φ.range hsep h ε hε
  refine ⟨p, fun w ↦ ?_⟩
  calc |MvPolynomial.eval w.1 p - h w|
      = |(Φ p - h) w| := by rw [ContinuousMap.sub_apply, hΦ_eval]
    _ = ‖(Φ p - h) w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Φ p - h‖ := ContinuousMap.norm_coe_le_norm (Φ p - h) w
    _ < ε := hdist

/-! ### 4. Lasserre's (2006) Sparse Putinar Positivstellensatz -/

/-- The sparse basic closed semialgebraic locus cut out by per-clique equalities `eqs k` and
inequalities `ineqs k` on the coordinate projections `z ↦ (fun i : cliques k ↦ z i.1)`. -/
def sparsePolyBasicSet {σ : Type*} {N : ℕ} (cliques : Fin N → Finset σ)
    (eqs ineqs : ∀ k : Fin N, Set (MvPolynomial (cliques k) ℝ)) : Set (σ → ℝ) :=
  {z | ∀ k : Fin N, (fun i : cliques k ↦ z i.1) ∈ polyBasicSet (eqs k) (ineqs k)}

/-- Definitional unfolding of `Optimization.SumOfSquares.sparsePolyBasicSet`. -/
theorem sparsePolyBasicSet_def {σ : Type*} {N : ℕ} (cliques : Fin N → Finset σ)
    (eqs ineqs : ∀ k : Fin N, Set (MvPolynomial (cliques k) ℝ)) :
    sparsePolyBasicSet cliques eqs ineqs =
      {z | ∀ k : Fin N, (fun i : cliques k ↦ z i.1) ∈ polyBasicSet (eqs k) (ineqs k)} := by
  rfl

@[simp, grind =]
theorem mem_sparsePolyBasicSet_iff {σ : Type*} {N : ℕ} {cliques : Fin N → Finset σ}
    {eqs ineqs : ∀ k : Fin N, Set (MvPolynomial (cliques k) ℝ)} {z : σ → ℝ} :
    z ∈ sparsePolyBasicSet cliques eqs ineqs ↔
      ∀ k : Fin N, (fun i : cliques k ↦ z i.1) ∈ polyBasicSet (eqs k) (ineqs k) := by
  rfl

private lemma hasRunningIntersection_castSucc {σ : Type*} [DecidableEq σ] {m : ℕ}
    {cliques : Fin (m + 2) → Finset σ} (hrip : HasRunningIntersection cliques) :
    HasRunningIntersection (fun j : Fin (m + 1) ↦ cliques j.castSucc) := by
  rw [PaperLib.Optimization.SparseMoments.hasRunningIntersection_iff] at hrip ⊢
  intro k hk
  obtain ⟨p, hpk, hsub⟩ := hrip k.castSucc hk
  have hp_lt : p.1 < m + 1 := lt_trans hpk k.2
  refine ⟨⟨p.1, hp_lt⟩, hpk, ?_⟩
  intro x hx
  have hx' : x ∈ cliques k.castSucc ∩ (Finset.Iio k.castSucc).biUnion cliques := by
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Iio] at hx ⊢
    obtain ⟨hxk, ⟨j, hjk, hxj⟩⟩ := hx
    exact ⟨hxk, ⟨j.castSucc, hjk, hxj⟩⟩
  exact hsub hx'

private lemma isCompact_union_cliques_set {σ : Type*} [DecidableEq σ] {m : ℕ}
    (cliques' : Fin (m + 1) → Finset σ)
    (eqs' ineqs' : ∀ j : Fin (m + 1), Set (MvPolynomial (cliques' j) ℝ))
    (harch' : ∀ j : Fin (m + 1),
      (idealAddQuadraticModule (eqs' j) (ineqs' j)).IsArchimedeanQuadraticModule) :
    let A : Finset σ := Finset.univ.biUnion cliques'
    IsCompact {a : A → ℝ | ∀ j : Fin (m + 1),
      (fun i : cliques' j ↦
        a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩) ∈
        polyBasicSet (eqs' j) (ineqs' j)} := by
  classical
  intro A
  let K₁ : Set (A → ℝ) := {a | ∀ j : Fin (m + 1),
    (fun i : cliques' j ↦
      a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩) ∈
      polyBasicSet (eqs' j) (ineqs' j)}
  have hclosed : IsClosed K₁ := by
    have hEq : K₁ = ⋂ j : Fin (m + 1),
        (fun a : A → ℝ ↦ fun i : cliques' j ↦
          a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩) ⁻¹'
          polyBasicSet (eqs' j) (ineqs' j) := by
      ext a
      simp [K₁]
    rw [hEq]
    refine isClosed_iInter fun j ↦ (isClosed_polyBasicSet (eqs' j) (ineqs' j)).preimage ?_
    exact continuous_pi fun i ↦ continuous_apply _
  have hbdd_coord : ∀ i : A, ∃ M : ℝ, ∀ a ∈ K₁, a i ∈ Set.Icc (-M) M := by
    intro i
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.1 i.2
    have hcomp_j : IsCompact (polyBasicSet (eqs' j) (ineqs' j)) := by
      rw [← basicClosedSet_idealAddQuadraticModule]
      exact (harch' j).isCompact_basicClosedSet
    have hcomp_img : IsCompact ((fun x : cliques' j → ℝ ↦ x ⟨i.1, hij⟩) ''
        polyBasicSet (eqs' j) (ineqs' j)) :=
      hcomp_j.image (continuous_apply (⟨i.1, hij⟩ : cliques' j))
    obtain ⟨M, hM⟩ := hcomp_img.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨M, fun a ha ↦ ?_⟩
    have hmem : a i ∈ Metric.closedBall (0 : ℝ) M :=
      hM (Set.mem_image_of_mem (fun x : cliques' j → ℝ ↦ x ⟨i.1, hij⟩) (ha j))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    exact hmem
  choose M hM using hbdd_coord
  have hbox : IsCompact (Set.pi Set.univ fun i : A ↦ Set.Icc (-M i) (M i)) :=
    isCompact_univ_pi fun i ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun a ha i _ ↦ hM i a ha

private lemma exists_pos_lower_bound_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {g : K → ℝ} (hg : Continuous g) (hpos : ∀ x : K, 0 < g x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : K, m ≤ g x := by
  by_cases hne : K.Nonempty
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hne.to_subtype
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
    exact ⟨g x₀, hpos x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩
  · refine ⟨1, zero_lt_one, fun x ↦ False.elim (hne ⟨x.1, x.2⟩)⟩

private lemma sum_update_sub {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    {α : ι → Type*} [∀ j, Sub (α j)] (φ : ∀ j : ι, α j → M)
    (hφ_sub : ∀ j x y, φ j (x - y) = φ j x - φ j y) (f : ∀ j, α j) (p : ι) (d : α p) :
    ∑ j : ι, φ j (Function.update f p (f p - d) j) = (∑ j : ι, φ j (f j)) - φ p d := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ φ j (Function.update f p (f p - d) j))
    (Finset.mem_univ p)
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ φ j (f j)) (Finset.mem_univ p)
  have hrest : ∑ j ∈ Finset.univ.erase p, φ j (Function.update f p (f p - d) j) =
      ∑ j ∈ Finset.univ.erase p, φ j (f j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← h1, ← h2, Function.update_self, hφ_sub, hrest]
  abel

private lemma exists_sparse_separator_poly {σ : Type*} [DecidableEq σ] {m : ℕ}
    (cliques : Fin (m + 2) → Finset σ)
    (eqs ineqs : ∀ k : Fin (m + 2), Set (MvPolynomial (cliques k) ℝ))
    (harch : ∀ k : Fin (m + 2),
      (idealAddQuadraticModule (eqs k) (ineqs k)).IsArchimedeanQuadraticModule)
    (f : ∀ k : Fin (m + 2), MvPolynomial (cliques k) ℝ)
    (hpos : ∀ z ∈ sparsePolyBasicSet cliques eqs ineqs,
      0 < ∑ k : Fin (m + 2), MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k)) :
    let A : Finset σ := Finset.univ.biUnion fun j : Fin (m + 1) ↦ cliques j.castSucc
    let S : Finset σ := A ∩ cliques (Fin.last (m + 1))
    ∃ pS : MvPolynomial S ℝ,
      (∀ z ∈ sparsePolyBasicSet (fun j : Fin (m + 1) ↦ cliques j.castSucc)
          (fun j ↦ eqs j.castSucc) (fun j ↦ ineqs j.castSucc),
        0 < (∑ j : Fin (m + 1),
            MvPolynomial.eval (fun i : cliques j.castSucc ↦ z i.1) (f j.castSucc)) -
          MvPolynomial.eval (fun s : S ↦ z s.1) pS) ∧
      (∀ b ∈ polyBasicSet (eqs (Fin.last (m + 1))) (ineqs (Fin.last (m + 1))),
        0 < MvPolynomial.eval b (f (Fin.last (m + 1))) +
          MvPolynomial.eval (fun s : S ↦ b ⟨s.1, Finset.inter_subset_right s.2⟩) pS) := by
  intro A S
  let K₁ : Set (A → ℝ) := {a | ∀ j : Fin (m + 1),
    (fun i : cliques j.castSucc ↦
      a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩) ∈
      polyBasicSet (eqs j.castSucc) (ineqs j.castSucc)}
  let K₂ : Set (cliques (Fin.last (m + 1)) → ℝ) :=
    polyBasicSet (eqs (Fin.last (m + 1))) (ineqs (Fin.last (m + 1)))
  have hK₁ : IsCompact K₁ :=
    isCompact_union_cliques_set (fun j : Fin (m + 1) ↦ cliques j.castSucc)
      (fun j ↦ eqs j.castSucc) (fun j ↦ ineqs j.castSucc) (fun j ↦ harch j.castSucc)
  have hK₂ : IsCompact K₂ := by
    dsimp only [K₂]
    rw [← basicClosedSet_idealAddQuadraticModule]
    exact (harch (Fin.last (m + 1))).isCompact_basicClosedSet
  let π₁ : (A → ℝ) → (S → ℝ) := fun a s ↦ a ⟨s.1, Finset.inter_subset_left s.2⟩
  let π₂ : (cliques (Fin.last (m + 1)) → ℝ) → (S → ℝ) :=
    fun b s ↦ b ⟨s.1, Finset.inter_subset_right s.2⟩
  have hπ₁ : Continuous π₁ := continuous_pi fun _ ↦ continuous_apply _
  have hπ₂ : Continuous π₂ := continuous_pi fun _ ↦ continuous_apply _
  let W : Set (S → ℝ) := π₁ '' K₁ ∪ π₂ '' K₂
  have hW : IsCompact W := (hK₁.image hπ₁).union (hK₂.image hπ₂)
  have hK₁W : Set.MapsTo π₁ K₁ W := fun a ha ↦ Or.inl ⟨a, ha, rfl⟩
  have hK₂W : Set.MapsTo π₂ K₂ W := fun b hb ↦ Or.inr ⟨b, hb, rfl⟩
  let F₁ : (A → ℝ) → ℝ := fun a ↦
    ∑ j : Fin (m + 1),
      MvPolynomial.eval
        (fun i : cliques j.castSucc ↦ a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩)
        (f j.castSucc)
  let F₂ : (cliques (Fin.last (m + 1)) → ℝ) → ℝ :=
    fun b ↦ MvPolynomial.eval b (f (Fin.last (m + 1)))
  have hF₁ : Continuous F₁ :=
    continuous_sum_finset (Finset.univ : Finset (Fin (m + 1)))
      (fun (j : Fin (m + 1)) (a : A → ℝ) ↦ MvPolynomial.eval
        (fun i : cliques j.castSucc ↦ a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩)
        (f j.castSucc))
      fun j _ ↦ (MvPolynomial.continuous_eval (f j.castSucc)).comp
        (continuous_pi fun _ ↦ continuous_apply _)
  have hF₂ : Continuous F₂ := MvPolynomial.continuous_eval (f (Fin.last (m + 1)))
  have hpos_AB : ∀ a ∈ K₁, ∀ b ∈ K₂, π₁ a = π₂ b → 0 < F₁ a + F₂ b := by
    intro a ha b hb hab
    let z : σ → ℝ := fun i ↦
      if hiA : i ∈ A then a ⟨i, hiA⟩
      else if hiB : i ∈ cliques (Fin.last (m + 1)) then b ⟨i, hiB⟩
      else 0
    have hzA : ∀ j : Fin (m + 1),
        (fun i : cliques j.castSucc ↦ z i.1) =
          fun i : cliques j.castSucc ↦
            a ⟨i.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩⟩ := by
      intro j
      ext i
      have hiA : i.1 ∈ A := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, i.2⟩
      simp [z, hiA]
    have hzB : (fun i : cliques (Fin.last (m + 1)) ↦ z i.1) = b := by
      ext i
      by_cases hiA : i.1 ∈ A
      · have hiS : i.1 ∈ S := Finset.mem_inter.2 ⟨hiA, i.2⟩
        have hEq := congr_fun hab ⟨i.1, hiS⟩
        simpa [z, hiA, π₁, π₂] using hEq
      · simp [z, hiA, i.2]
    have hz_mem : z ∈ sparsePolyBasicSet cliques eqs ineqs := by
      intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · show (fun i : cliques (Fin.last (m + 1)) ↦ z i.1) ∈
          polyBasicSet (eqs (Fin.last (m + 1))) (ineqs (Fin.last (m + 1)))
        rw [hzB]
        exact hb
      · show (fun i : cliques j.castSucc ↦ z i.1) ∈
          polyBasicSet (eqs j.castSucc) (ineqs j.castSucc)
        rw [hzA j]
        exact ha j
    have hval := hpos z hz_mem
    rw [Fin.sum_univ_castSucc] at hval
    have hsum_A : ∑ j : Fin (m + 1),
        MvPolynomial.eval (fun i : cliques j.castSucc ↦ z i.1) (f j.castSucc) = F₁ a :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (fun x ↦ MvPolynomial.eval x _) (hzA j)
    have hterm_B : MvPolynomial.eval (fun i : cliques (Fin.last (m + 1)) ↦ z i.1)
        (f (Fin.last (m + 1))) = F₂ b :=
      congrArg (fun x ↦ MvPolynomial.eval x _) hzB
    rw [hsum_A, hterm_B] at hval
    exact hval
  obtain ⟨h, hh₁, hh₂⟩ := exists_continuous_separator_of_compact_sum_pos
    hK₁ hK₂ hW hπ₁ hπ₂ hK₁W hK₂W hF₁ hF₂ hpos_AB
  have hcont_g₁ : Continuous (fun a : K₁ ↦ F₁ a.1 - h ⟨π₁ a.1, hK₁W a.2⟩) :=
    (hF₁.comp continuous_subtype_val).sub
      (h.continuous.comp (Continuous.subtype_mk (hπ₁.comp continuous_subtype_val) _))
  have hcont_g₂ : Continuous (fun b : K₂ ↦ F₂ b.1 + h ⟨π₂ b.1, hK₂W b.2⟩) :=
    (hF₂.comp continuous_subtype_val).add
      (h.continuous.comp (Continuous.subtype_mk (hπ₂.comp continuous_subtype_val) _))
  obtain ⟨m₁, hm₁_pos, hm₁⟩ :=
    exists_pos_lower_bound_on_compact hK₁ hcont_g₁ (fun a ↦ sub_pos.2 (hh₁ a.1 a.2))
  obtain ⟨m₂, hm₂_pos, hm₂⟩ :=
    exists_pos_lower_bound_on_compact hK₂ hcont_g₂ (fun b ↦ hh₂ b.1 b.2)
  obtain ⟨pS, hpS⟩ := exists_mvPolynomial_near_continuousMap hW h (lt_min hm₁_pos hm₂_pos)
  refine ⟨pS, fun z hz ↦ ?_, fun b hb ↦ ?_⟩
  · let a : A → ℝ := fun i ↦ z i.1
    have ha : a ∈ K₁ := fun j ↦ hz j
    have hbound : MvPolynomial.eval (π₁ a) pS - h ⟨π₁ a, hK₁W ha⟩ < min m₁ m₂ :=
      (abs_lt.1 (hpS ⟨π₁ a, hK₁W ha⟩)).2
    have hle : min m₁ m₂ ≤ F₁ a - h ⟨π₁ a, hK₁W ha⟩ := le_trans (min_le_left m₁ m₂) (hm₁ ⟨a, ha⟩)
    have hgt : 0 < F₁ a - MvPolynomial.eval (π₁ a) pS := by linarith
    have hF₁_eq : F₁ a =
        ∑ j : Fin (m + 1), MvPolynomial.eval (fun i : cliques j.castSucc ↦ z i.1) (f j.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (fun x ↦ MvPolynomial.eval x (f j.castSucc)) (funext fun _ ↦ rfl)
    have hπ₁_eq : π₁ a = fun s : S ↦ z s.1 := funext fun _ ↦ rfl
    rw [hF₁_eq, hπ₁_eq] at hgt
    exact hgt
  · have hbound : -(min m₁ m₂) < MvPolynomial.eval (π₂ b) pS - h ⟨π₂ b, hK₂W hb⟩ :=
      (abs_lt.1 (hpS ⟨π₂ b, hK₂W hb⟩)).1
    have hle : min m₁ m₂ ≤ F₂ b + h ⟨π₂ b, hK₂W hb⟩ := le_trans (min_le_right m₁ m₂) (hm₂ ⟨b, hb⟩)
    have hgt : 0 < F₂ b + MvPolynomial.eval (π₂ b) pS := by linarith
    exact hgt

private lemma exists_sparse_putinar_decomp_aux {σ : Type*} [DecidableEq σ] :
    ∀ (n : ℕ) {cliques : Fin (n + 1) → Finset σ}
      (_hrip : HasRunningIntersection cliques)
      {eqs ineqs : ∀ k : Fin (n + 1), Set (MvPolynomial (cliques k) ℝ)}
      (_harch : ∀ k : Fin (n + 1),
        (idealAddQuadraticModule (eqs k) (ineqs k)).IsArchimedeanQuadraticModule)
      (f : ∀ k : Fin (n + 1), MvPolynomial (cliques k) ℝ)
      (_hpos : ∀ z ∈ sparsePolyBasicSet cliques eqs ineqs,
        0 < ∑ k : Fin (n + 1), MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k)),
      ∃ q : ∀ k : Fin (n + 1), MvPolynomial (cliques k) ℝ,
        (∀ k, q k ∈ idealAddQuadraticModule (eqs k) (ineqs k)) ∧
        ∑ k : Fin (n + 1), MvPolynomial.rename Subtype.val (f k) =
          ∑ k : Fin (n + 1), MvPolynomial.rename Subtype.val (q k)
  | 0, cliques, _, eqs, ineqs, harch, f, hpos => by
    refine ⟨f, ?_, rfl⟩
    intro k
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    refine mem_idealAddQuadraticModule_of_forall_eval_pos (harch 0) fun x hx ↦ ?_
    let z : σ → ℝ := fun i ↦ if hi : i ∈ cliques 0 then x ⟨i, hi⟩ else 0
    have hz_eq : (fun i : cliques 0 ↦ z i.1) = x := by ext i; simp [z, i.2]
    have hz_mem : z ∈ sparsePolyBasicSet cliques eqs ineqs := by
      intro j
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      rwa [hz_eq]
    simpa [hz_eq] using hpos z hz_mem
  | m + 1, cliques, hrip, eqs, ineqs, harch, f, hpos => by
    let last : Fin (m + 2) := Fin.last (m + 1)
    let A : Finset σ := Finset.univ.biUnion fun j : Fin (m + 1) ↦ cliques j.castSucc
    let S : Finset σ := A ∩ cliques last
    have hA_eq : (Finset.Iio last).biUnion cliques = A := by
      ext x
      simp only [A, last, Finset.mem_biUnion, Finset.mem_Iio, Finset.mem_univ, true_and,
        Fin.lt_def, Fin.val_last]
      exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨⟨j.1, hj⟩, hxj⟩, fun ⟨j, hxj⟩ ↦ ⟨j.castSucc, j.2, hxj⟩⟩
    obtain ⟨p_big, hp_lt, hS_sub_big⟩ :=
      (PaperLib.Optimization.SparseMoments.hasRunningIntersection_iff.1 hrip) last
        (by simp [last])
    rw [hA_eq, Finset.inter_comm] at hS_sub_big
    let p : Fin (m + 1) := ⟨p_big.1, hp_lt⟩
    have hSp : S ⊆ cliques p.castSucc := by
      have hp_cast : p.castSucc = p_big := Fin.ext rfl
      simpa [hp_cast] using hS_sub_big
    have hSB : S ⊆ cliques last := Finset.inter_subset_right
    obtain ⟨pS, hpS₁, hpS₂⟩ := exists_sparse_separator_poly cliques eqs ineqs harch f hpos
    let pInP : MvPolynomial (cliques p.castSucc) ℝ :=
      MvPolynomial.rename (fun s : S ↦ ⟨s.1, hSp s.2⟩) pS
    let pInLast : MvPolynomial (cliques last) ℝ :=
      MvPolynomial.rename (fun s : S ↦ ⟨s.1, hSB s.2⟩) pS
    have hrename_eq :
        MvPolynomial.rename Subtype.val pInP = MvPolynomial.rename Subtype.val pInLast := by
      simp only [pInP, pInLast, MvPolynomial.rename_rename]
      rfl
    let f' : ∀ j : Fin (m + 1), MvPolynomial (cliques j.castSucc) ℝ :=
      Function.update (fun j ↦ f j.castSucc) p (f p.castSucc - pInP)
    have hpos' : ∀ z ∈ sparsePolyBasicSet (fun j : Fin (m + 1) ↦ cliques j.castSucc)
        (fun j ↦ eqs j.castSucc) (fun j ↦ ineqs j.castSucc),
        0 < ∑ j : Fin (m + 1), MvPolynomial.eval (fun i : cliques j.castSucc ↦ z i.1) (f' j) := by
      intro z hz
      have hup := sum_update_sub
        (fun j (g : MvPolynomial (cliques j.castSucc) ℝ) ↦
          MvPolynomial.eval (fun i : cliques j.castSucc ↦ z i.1) g)
        (fun _ x y ↦ map_sub _ x y) (fun j ↦ f j.castSucc) p pInP
      rw [hup]
      have heval_p : MvPolynomial.eval (fun i : cliques p.castSucc ↦ z i.1) pInP =
          MvPolynomial.eval (fun s : S ↦ z s.1) pS := by
        simp only [pInP, MvPolynomial.eval_rename]
        rfl
      rw [heval_p]
      exact hpS₁ z hz
    obtain ⟨q', hq'_mem, hq'_eq⟩ :=
      exists_sparse_putinar_decomp_aux m (hasRunningIntersection_castSucc hrip)
        (fun j ↦ harch j.castSucc) f' hpos'
    let fLast' : MvPolynomial (cliques last) ℝ := f last + pInLast
    have hfLast'_mem : fLast' ∈ idealAddQuadraticModule (eqs last) (ineqs last) := by
      refine mem_idealAddQuadraticModule_of_forall_eval_pos (harch last) fun b hb ↦ ?_
      have heval : MvPolynomial.eval b fLast' =
          MvPolynomial.eval b (f last) +
            MvPolynomial.eval (fun s : S ↦ b ⟨s.1, Finset.inter_subset_right s.2⟩) pS := by
        simp only [fLast', pInLast, map_add, MvPolynomial.eval_rename]
        rfl
      rw [heval]
      exact hpS₂ b hb
    let q : ∀ k : Fin (m + 2), MvPolynomial (cliques k) ℝ := Fin.lastCases fLast' q'
    refine ⟨q, fun k ↦ Fin.lastCases (by simpa [q] using hfLast'_mem)
      (fun j ↦ by simpa [q] using hq'_mem j) k, ?_⟩
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hq_cast : ∑ j : Fin (m + 1), MvPolynomial.rename Subtype.val (q j.castSucc) =
        ∑ j : Fin (m + 1), MvPolynomial.rename Subtype.val (q' j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [q]
    have hq_last : MvPolynomial.rename Subtype.val (q last) =
        MvPolynomial.rename Subtype.val (f last) + MvPolynomial.rename Subtype.val pInLast := by
      simp [q, last, fLast', map_add]
    have hf'_sum : ∑ j : Fin (m + 1), MvPolynomial.rename Subtype.val (f' j) =
        (∑ j : Fin (m + 1), MvPolynomial.rename Subtype.val (f j.castSucc)) -
          MvPolynomial.rename Subtype.val pInP :=
      sum_update_sub
        (fun j (g : MvPolynomial (cliques j.castSucc) ℝ) ↦ MvPolynomial.rename Subtype.val g)
        (fun _ x y ↦ map_sub _ x y) (fun j ↦ f j.castSucc) p pInP
    change (∑ j : Fin (m + 1), MvPolynomial.rename Subtype.val (f j.castSucc)) +
        MvPolynomial.rename Subtype.val (f last) =
      (∑ j : Fin (m + 1), MvPolynomial.rename Subtype.val (q j.castSucc)) +
        MvPolynomial.rename Subtype.val (q last)
    rw [hq_cast, ← hq'_eq, hf'_sum, hq_last, hrename_eq]
    abel

/-- **Lasserre's (2006) Sparse Putinar Positivstellensatz**: if a nonempty ordered family of
variable cliques satisfies the running intersection property, each clique's ideal–quadratic-module
cone is archimedean, and a clique-decomposed polynomial `∑ k, f k` is strictly positive on
`sparsePolyBasicSet cliques eqs ineqs`, then `∑ k, f k` equals a sum `∑ k, q k` with each
`q k ∈ idealAddQuadraticModule (eqs k) (ineqs k)`. -/
theorem exists_sparse_putinar_decomp {σ : Type*} [DecidableEq σ]
    {N : ℕ} (hN : 0 < N) {cliques : Fin N → Finset σ}
    (hrip : HasRunningIntersection cliques)
    {eqs ineqs : ∀ k : Fin N, Set (MvPolynomial (cliques k) ℝ)}
    (harch : ∀ k : Fin N,
      (idealAddQuadraticModule (eqs k) (ineqs k)).IsArchimedeanQuadraticModule)
    (f : ∀ k : Fin N, MvPolynomial (cliques k) ℝ)
    (hpos : ∀ z ∈ sparsePolyBasicSet cliques eqs ineqs,
      0 < ∑ k : Fin N, MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k)) :
    ∃ q : ∀ k : Fin N, MvPolynomial (cliques k) ℝ,
      (∀ k, q k ∈ idealAddQuadraticModule (eqs k) (ineqs k)) ∧
      ∑ k : Fin N, MvPolynomial.rename Subtype.val (f k) =
        ∑ k : Fin N, MvPolynomial.rename Subtype.val (q k) := by
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ n => exact exists_sparse_putinar_decomp_aux n hrip harch f hpos

/-- Degree-bounded sparse Putinar Positivstellensatz: under the hypotheses of
`exists_sparse_putinar_decomp`, there exists a finite relaxation order `k₀` such that for every
`k ≥ k₀`, `∑ j, f j` admits a sparse degree-`2k` ideal–quadratic-module decomposition. -/
theorem exists_sparse_degreeBounded_decomp {σ : Type*} [DecidableEq σ]
    {N : ℕ} (hN : 0 < N) {cliques : Fin N → Finset σ}
    (hrip : HasRunningIntersection cliques)
    {eqs ineqs : ∀ k : Fin N, Set (MvPolynomial (cliques k) ℝ)}
    (harch : ∀ k : Fin N,
      (idealAddQuadraticModule (eqs k) (ineqs k)).IsArchimedeanQuadraticModule)
    (f : ∀ k : Fin N, MvPolynomial (cliques k) ℝ)
    (hpos : ∀ z ∈ sparsePolyBasicSet cliques eqs ineqs,
      0 < ∑ k : Fin N, MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ q : ∀ j : Fin N, MvPolynomial (cliques j) ℝ,
        (∀ j, IsDegreeBoundedIdealQMMem k (eqs j) (ineqs j) (q j)) ∧
        ∑ j : Fin N, MvPolynomial.rename Subtype.val (f j) =
          ∑ j : Fin N, MvPolynomial.rename Subtype.val (q j) := by
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_sparse_putinar_decomp hN hrip harch f hpos
  have hk_each : ∀ j : Fin N, ∃ k_j : ℕ, ∀ k ≥ k_j,
      IsDegreeBoundedIdealQMMem k (eqs j) (ineqs j) (q j) :=
    fun j ↦ exists_isDegreeBoundedIdealQMMem_of_mem_idealAddQuadraticModule (hq_mem j)
  choose k_j hk_j using hk_each
  refine ⟨Finset.univ.sup k_j, fun k hk ↦ ⟨q, fun j ↦ ?_, hq_eq⟩⟩
  exact hk_j j k (le_trans (Finset.le_sup (f := k_j) (Finset.mem_univ j)) hk)

/-! ### 5. Non-Vacuity and Sharpness -/

/-- Non-vacuity witness on a two-clique chain `I₀ = {0, 1}`, `I₁ = {1, 2}` over `Fin 3` with
unit-box constraints `1 - x_i^2 ≥ 0` and strictly positive objective `∑ k, (1 + ∑_{i ∈ I_k} x_i^2)`,
exercising `HasChainSparsity`, `HasRunningIntersection`, archimedeanity, nonemptiness, and
`exists_sparse_putinar_decomp`. -/
theorem sparse_putinar_chain_two_cliques_witness :
    let cliques : Fin 2 → Finset (Fin 3) := fun k ↦
      if k = 0 then ({0, 1} : Finset (Fin 3)) else ({1, 2} : Finset (Fin 3))
    let eqs : ∀ k : Fin 2, Set (MvPolynomial (cliques k) ℝ) := fun _ ↦ ∅
    let ineqs : ∀ k : Fin 2, Set (MvPolynomial (cliques k) ℝ) :=
      fun k ↦ Set.range fun i : cliques k ↦ (1 : MvPolynomial (cliques k) ℝ) - X i ^ 2
    let f : ∀ k : Fin 2, MvPolynomial (cliques k) ℝ :=
      fun k ↦ 1 + ∑ i : cliques k, X i ^ 2
    HasChainSparsity cliques ∧
      HasRunningIntersection cliques ∧
      (sparsePolyBasicSet cliques eqs ineqs).Nonempty ∧
      (∀ k : Fin 2,
        (idealAddQuadraticModule (eqs k) (ineqs k)).IsArchimedeanQuadraticModule) ∧
      ∃ q : ∀ k : Fin 2, MvPolynomial (cliques k) ℝ,
        (∀ k, q k ∈ idealAddQuadraticModule (eqs k) (ineqs k)) ∧
        ∑ k : Fin 2, MvPolynomial.rename Subtype.val (f k) =
          ∑ k : Fin 2, MvPolynomial.rename Subtype.val (q k) := by
  intro cliques eqs ineqs f
  have hchain : HasChainSparsity cliques := by
    rw [hasChainSparsity_iff, PaperLib.Optimization.SparseMoments.isCliqueCover_iff,
      hasChainRunningIntersection_iff]
    dsimp only [cliques]
    decide
  have hrip : HasRunningIntersection cliques := hchain.hasRunningIntersection
  have hne : (sparsePolyBasicSet cliques eqs ineqs).Nonempty := by
    refine ⟨0, fun k ↦ mem_polyBasicSet_iff.2 ⟨fun _ hp ↦ False.elim hp, ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    simp
  have harch : ∀ k : Fin 2,
      (idealAddQuadraticModule (eqs k) (ineqs k)).IsArchimedeanQuadraticModule := by
    intro k
    refine isArchimedeanQuadraticModule_idealAddQuadraticModule_of_ball (R := 2) ?_
    have hcard : (cliques k).card = 2 := by
      fin_cases k <;> decide
    have hsum_mem : ∑ i : cliques k, ((1 : MvPolynomial (cliques k) ℝ) - X i ^ 2) ∈
        idealAddQuadraticModule (eqs k) (ineqs k) := by
      refine AddSubmonoid.sum_mem _ fun i _ ↦ mem_idealAddQuadraticModule_iff.2
        ⟨0, Ideal.zero_mem _, 1 - X i ^ 2,
          AddSubmonoid.subset_quadraticModuleClosure (ineqs k) ⟨i, rfl⟩, zero_add _⟩
    convert hsum_mem using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard]
    simp [map_ofNat]
  have hpos : ∀ z ∈ sparsePolyBasicSet cliques eqs ineqs,
      0 < ∑ k : Fin 2, MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k) := by
    intro z _
    have hterm : ∀ k : Fin 2,
        1 ≤ MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k) := by
      intro k
      have hsq : 0 ≤ ∑ i : cliques k, z i.1 ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i.1)
      have heval : MvPolynomial.eval (fun i : cliques k ↦ z i.1) (f k) =
          1 + ∑ i : cliques k, z i.1 ^ 2 := by
        simp [f]
      linarith
    have h0 := hterm 0
    have h1 := hterm 1
    rw [Fin.sum_univ_two]
    linarith
  exact ⟨hchain, hrip, hne, harch, exists_sparse_putinar_decomp (by decide) hrip harch f hpos⟩

/-- Sharpness of the archimedean hypothesis: on a single clique covering `Fin 2` equipped with
the hyperbola-sector inequalities `x₀ ≥ 1/2`, `x₁ ≥ 1/2`, `1 - x₀ x₁ ≥ 0`, the sparse basic
semialgebraic locus is nonempty and compact, yet the clique's ideal–quadratic-module cone fails
to be archimedean. -/
theorem not_isArchimedean_hyperbolaSector_sharpness :
    let cliques : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let e : Fin 2 ≃ cliques 0 := (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _).symm
    let eqs : ∀ k : Fin 1, Set (MvPolynomial (cliques k) ℝ) := fun _ ↦ ∅
    let ineqs : ∀ k : Fin 1, Set (MvPolynomial (cliques k) ℝ) :=
      fun _ ↦ (MvPolynomial.rename e) '' MvPolynomial.hyperbolaSectorSet
    (sparsePolyBasicSet cliques eqs ineqs).Nonempty ∧
      IsCompact (sparsePolyBasicSet cliques eqs ineqs) ∧
      ¬ (idealAddQuadraticModule (eqs 0) (ineqs 0)).IsArchimedeanQuadraticModule := by
  intro cliques e eqs ineqs
  have hhyp := MvPolynomial.isCompact_and_not_isArchimedeanQuadraticModule_hyperbolaSectorSet
  have hset_eq : sparsePolyBasicSet cliques eqs ineqs =
      MvPolynomial.basicClosedSet MvPolynomial.hyperbolaSectorSet := by
    ext z
    simp only [mem_sparsePolyBasicSet_iff, mem_polyBasicSet_iff,
      MvPolynomial.mem_basicClosedSet_iff, eqs, ineqs, Set.mem_empty_iff_false, false_imp_iff,
      implies_true, true_and, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h g hg
      have h0 := h 0 g hg
      rw [MvPolynomial.eval_rename] at h0
      exact h0
    · intro h k g hg
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      rw [MvPolynomial.eval_rename]
      exact h g hg
  refine ⟨hset_eq.symm ▸ hhyp.1, hset_eq.symm ▸ hhyp.2.1, ?_⟩
  intro harch
  have hqm_eq : idealAddQuadraticModule (eqs 0) (ineqs 0) =
      AddSubmonoid.quadraticModuleClosure (ineqs 0) := by
    rw [idealAddQuadraticModule_def]
    simp [eqs]
  rw [hqm_eq, AddSubmonoid.isArchimedeanQuadraticModule_iff] at harch
  obtain ⟨N, hN⟩ := harch.2 (X (e 0))
  have hmap_mem : ∀ p ∈ AddSubmonoid.quadraticModuleClosure (ineqs 0),
      MvPolynomial.rename e.symm p ∈
        AddSubmonoid.quadraticModuleClosure MvPolynomial.hyperbolaSectorSet := by
    intro p hp
    rw [AddSubmonoid.quadraticModuleClosure_def] at hp
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
      MvPolynomial.hyperbolaSectorSet
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hp
    · rintro y (⟨a, rfl⟩ | ⟨a, g, ⟨g₀, hg₀, rfl⟩, rfl⟩)
      · rw [map_pow]
        exact hqm.sq_mem _
      · rw [map_mul, map_pow, MvPolynomial.rename_rename]
        have he_id : e.symm ∘ e = id := by ext i; simp
        rw [he_id, MvPolynomial.rename_id]
        exact hqm.sq_mul_mem _
          (AddSubmonoid.subset_quadraticModuleClosure MvPolynomial.hyperbolaSectorSet hg₀)
    · rw [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
  have hcontra := hmap_mem _ hN
  rw [map_sub, map_natCast, MvPolynomial.rename_X, Equiv.symm_apply_apply] at hcontra
  exact MvPolynomial.nat_sub_X_notMem_quadraticModuleClosure_hyperbolaSectorSet N hcontra

end Optimization.SumOfSquares
