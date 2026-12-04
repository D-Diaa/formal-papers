module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Explicit Affine Single-Double-Point Model of the `n`-Skeleton of `Δ^{2n+2}`

This module constructs an explicit simplex-wise affine map from the geometric realization of the
`n`-skeleton `((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n)` of the
`(2 * n + 2)`-simplex into `EuclideanSpace ℝ (Fin (2 * n))` (`n ≥ 1`), having a unique transverse
double point located in the open interiors of a prescribed pair of disjoint `n`-simplices.

As an immediate corollary, every proper subcomplex of the `n`-skeleton of `Δ^{2n+2}` admits a
simplex-wise affine topological embedding into `ℝ^{2n}` (Grünbaum's critical embeddability
property).

## Main declarations

- `AlgebraicTopology.simplexSingleDoublePointVertex`,
  `AlgebraicTopology.simplexSingleDoublePointVertex_def`,
  `AlgebraicTopology.simplexSingleDoublePointMap`,
  `AlgebraicTopology.simplexSingleDoublePointMap_def`,
  `AlgebraicTopology.continuous_simplexSingleDoublePointMap`,
  `AlgebraicTopology.simplexModelPosFace`, `AlgebraicTopology.simplexModelNegFace`:
  explicit vertex placement and continuous simplex-wise affine map on the `n`-skeleton of
  `Δ^{2n+2}` together with its two intersecting `n`-faces.
- `AlgebraicTopology.affineIndependent_simplexSingleDoublePointVertex_of_card_le`,
  `AlgebraicTopology.exists_unique_doublePoint_simplexSingleDoublePointMap`,
  `AlgebraicTopology.exists_affine_singleDoublePoint_simplexSkeleton`,
  `AlgebraicTopology.exists_affine_isEmbedding_of_lt_simplexSkeleton`,
  `AlgebraicTopology.exists_isEmbedding_of_lt_simplexSkeleton`:
  general-position affine independence of every subset of at most `2 * n + 1` vertices, uniqueness
  and transversality of the double-point pair, relabeling to any pair of disjoint `n`-simplices,
  and affine embeddability of every proper subcomplex into `ℝ^{2n}`.
-/

public section

noncomputable section

open AbstractSimplicialComplex Finset Module Set Topology

namespace AlgebraicTopology

/-! ### 1. General private helpers for simplex-wise affine maps -/

section AffineHelpers

private lemma continuous_affineExtension {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (p : ι → E) :
    Continuous (fun x : K.Realization ↦ ∑ i : ι, x.1 i • p i) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp K.continuous_realization_coe).smul continuous_const

private lemma affineExtension_vertex {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : ι → E) (v : ι) :
    (∑ i : ι, (K.vertex v).1 i • p i) = p v := by
  classical
  simp [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]

private lemma affineExtension_comp_simplicialMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (e : ι ≃ κ)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ i, f i = e i) (p : κ → E) (x : K.Realization) :
    (∑ j : κ, (f.realizationMap x).1 j • p j) = ∑ i : ι, x.1 i • p (e i) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hf_eq : (f : ι → κ) = e := funext hf
  rw [hf_eq]
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  rw [← Finsupp.equivMapDomain_eq_mapDomain (f := e), Finsupp.equivMapDomain_apply]
  simp

private lemma isEmbedding_of_avoid_unique_doublePoint {ι : Type*} [Finite ι]
    {K N : AbstractSimplicialComplex ι} (hN : N ≤ K)
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (φ : K.Realization → E) (hφ : Continuous φ)
    {x₀ y₀ : K.Realization} (hx₀ : x₀.1.support ∉ N)
    (huniq : ∀ x y : K.Realization, x ≠ y → φ x = φ y →
      (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) :
    Topology.IsEmbedding (φ ∘ AbstractSimplicialComplex.realizationMap hN) := by
  have hcont : Continuous (φ ∘ AbstractSimplicialComplex.realizationMap hN) :=
    hφ.comp (AbstractSimplicialComplex.continuous_realizationMap hN)
  have hinj : Function.Injective (φ ∘ AbstractSimplicialComplex.realizationMap hN) := by
    intro a b hab
    by_contra hne
    have hne' : AbstractSimplicialComplex.realizationMap hN a ≠
        AbstractSimplicialComplex.realizationMap hN b :=
      fun h ↦ hne (AbstractSimplicialComplex.realizationMap_injective hN h)
    rcases huniq _ _ hne' hab with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact hx₀ ((by rw [← ha, AbstractSimplicialComplex.realizationMap_val] :
        x₀.1.support = a.1.support) ▸ N.support_mem a)
    · exact hx₀ ((by rw [← hb, AbstractSimplicialComplex.realizationMap_val] :
        x₀.1.support = b.1.support) ▸ N.support_mem b)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

end AffineHelpers

/-! ### 2. Single-double-point affine model of the `n`-skeleton of `Δ^{2n+2}` -/

section SimplexSkeletonModel

/-- Explicit vertex placement `Fin (2 * n + 3) → ℝ^{2n}` whose affine extension to the
`n`-skeleton of `Δ^{2n+2}` has a unique transverse double point (for `n ≥ 1`). -/
def simplexSingleDoublePointVertex (n : ℕ) (k : Fin (2 * n + 3)) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  if h0 : k.1 = 0 then 0
  else if h1 : k.1 < 2 * n + 1 then
    EuclideanSpace.single ⟨k.1 - 1, by omega⟩ 1
  else if k.1 = 2 * n + 1 then
    ∑ i : Fin (2 * n), (1 / (2 * n + 1 : ℝ)) • EuclideanSpace.single i 1
  else
    ∑ i : Fin (2 * n),
      ((2 : ℝ) ^ ((i : ℕ) + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) • EuclideanSpace.single i 1

/-- Definitional unfolding of `AlgebraicTopology.simplexSingleDoublePointVertex`. -/
theorem simplexSingleDoublePointVertex_def (n : ℕ) (k : Fin (2 * n + 3)) :
    simplexSingleDoublePointVertex n k =
      if h0 : k.1 = 0 then 0
      else if h1 : k.1 < 2 * n + 1 then
        EuclideanSpace.single ⟨k.1 - 1, by omega⟩ 1
      else if k.1 = 2 * n + 1 then
        ∑ i : Fin (2 * n), (1 / (2 * n + 1 : ℝ)) • EuclideanSpace.single i 1
      else
        ∑ i : Fin (2 * n),
          ((2 : ℝ) ^ ((i : ℕ) + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) •
            EuclideanSpace.single i 1 := by
  rfl

/-- Evaluation of `simplexSingleDoublePointVertex` at vertex `0`. -/
@[simp]
theorem simplexSingleDoublePointVertex_zero (n : ℕ) :
    simplexSingleDoublePointVertex n 0 = 0 := by
  simp [simplexSingleDoublePointVertex]

/-- Evaluation of `simplexSingleDoublePointVertex` at a basis vertex `i + 1` (`i : Fin (2 * n)`). -/
@[simp]
theorem simplexSingleDoublePointVertex_succ (n : ℕ) (i : Fin (2 * n)) :
    simplexSingleDoublePointVertex n ⟨i.1 + 1, by omega⟩ = EuclideanSpace.single i 1 := by
  have h1 : i.1 + 1 < 2 * n + 1 := by omega
  simp [simplexSingleDoublePointVertex, h1]

/-- Evaluation of `simplexSingleDoublePointVertex` at the penultimate vertex `2 * n + 1`. -/
@[simp]
theorem simplexSingleDoublePointVertex_penultimate (n : ℕ) :
    simplexSingleDoublePointVertex n ⟨2 * n + 1, by omega⟩ =
      ∑ i : Fin (2 * n), (1 / (2 * n + 1 : ℝ)) • EuclideanSpace.single i 1 := by
  simp [simplexSingleDoublePointVertex]

/-- Evaluation of `simplexSingleDoublePointVertex` at the last vertex `2 * n + 2`. -/
@[simp]
theorem simplexSingleDoublePointVertex_last (n : ℕ) :
    simplexSingleDoublePointVertex n ⟨2 * n + 2, by omega⟩ =
      ∑ i : Fin (2 * n),
        ((2 : ℝ) ^ ((i : ℕ) + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) • EuclideanSpace.single i 1 := by
  have h1 : ¬ (2 * n + 2 < 2 * n + 1) := by omega
  simp [simplexSingleDoublePointVertex, h1]

private lemma ofLp_sum_single {d : ℕ} (f : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, f i • EuclideanSpace.single i (1 : ℝ)).ofLp j = f j := by
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Coordinate evaluation of `simplexSingleDoublePointVertex` at vertex `0`. -/
theorem simplexSingleDoublePointVertex_zero_apply (n : ℕ) (j : Fin (2 * n)) :
    (simplexSingleDoublePointVertex n 0).ofLp j = 0 := by
  simp

/-- Coordinate evaluation of `simplexSingleDoublePointVertex` at vertex `i + 1`. -/
theorem simplexSingleDoublePointVertex_succ_apply (n : ℕ) (i j : Fin (2 * n)) :
    (simplexSingleDoublePointVertex n ⟨i.1 + 1, by omega⟩).ofLp j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single]

/-- Coordinate evaluation of `simplexSingleDoublePointVertex` at vertex `2 * n + 1`. -/
theorem simplexSingleDoublePointVertex_penultimate_apply (n : ℕ) (j : Fin (2 * n)) :
    (simplexSingleDoublePointVertex n ⟨2 * n + 1, by omega⟩).ofLp j = 1 / (2 * n + 1 : ℝ) := by
  rw [simplexSingleDoublePointVertex_penultimate, ofLp_sum_single]

/-- Coordinate evaluation of `simplexSingleDoublePointVertex` at vertex `2 * n + 2`. -/
theorem simplexSingleDoublePointVertex_last_apply (n : ℕ) (j : Fin (2 * n)) :
    (simplexSingleDoublePointVertex n ⟨2 * n + 2, by omega⟩).ofLp j =
      (2 : ℝ) ^ ((j : ℕ) + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1) := by
  rw [simplexSingleDoublePointVertex_last, ofLp_sum_single]

/-- Simplex-wise affine extension of `simplexSingleDoublePointVertex n` to the geometric
realization of the `n`-skeleton of `Δ^{2n+2}`. -/
def simplexSingleDoublePointMap (n : ℕ) :
    ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
      EuclideanSpace ℝ (Fin (2 * n)) :=
  fun x ↦ ∑ i : Fin (2 * n + 3), x.1 i • simplexSingleDoublePointVertex n i

/-- Definitional unfolding of `AlgebraicTopology.simplexSingleDoublePointMap`. -/
theorem simplexSingleDoublePointMap_def (n : ℕ)
    (x : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization) :
    simplexSingleDoublePointMap n x =
      ∑ i : Fin (2 * n + 3), x.1 i • simplexSingleDoublePointVertex n i := by
  rfl

/-- Continuity of `AlgebraicTopology.simplexSingleDoublePointMap`. -/
theorem continuous_simplexSingleDoublePointMap (n : ℕ) :
    Continuous (simplexSingleDoublePointMap n) :=
  continuous_affineExtension (simplexSingleDoublePointVertex n)

/-- Action of `AlgebraicTopology.simplexSingleDoublePointMap` on vertices. -/
@[simp]
theorem simplexSingleDoublePointMap_vertex (n : ℕ) (k : Fin (2 * n + 3)) :
    simplexSingleDoublePointMap n
        (((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).vertex k) =
      simplexSingleDoublePointVertex n k :=
  affineExtension_vertex (simplexSingleDoublePointVertex n) k

/-- The positive intersecting `n`-face `{n + 1, ..., 2n, 2n + 1}` of `Δ^{2n+2}`. -/
def simplexModelPosFace (n : ℕ) : Finset (Fin (2 * n + 3)) :=
  Finset.univ.filter fun k ↦ n + 1 ≤ k.1 ∧ k.1 ≤ 2 * n + 1

/-- Definitional unfolding of `AlgebraicTopology.simplexModelPosFace`. -/
theorem simplexModelPosFace_def (n : ℕ) :
    simplexModelPosFace n = Finset.univ.filter fun k ↦ n + 1 ≤ k.1 ∧ k.1 ≤ 2 * n + 1 := by
  rfl

/-- Membership characterization of `AlgebraicTopology.simplexModelPosFace`. -/
@[simp]
theorem mem_simplexModelPosFace {n : ℕ} {k : Fin (2 * n + 3)} :
    k ∈ simplexModelPosFace n ↔ n + 1 ≤ k.1 ∧ k.1 ≤ 2 * n + 1 := by
  simp [simplexModelPosFace]

/-- The negative intersecting `n`-face `{0, ..., n - 1, 2n + 2}` of `Δ^{2n+2}`. -/
def simplexModelNegFace (n : ℕ) : Finset (Fin (2 * n + 3)) :=
  Finset.univ.filter fun k ↦ k.1 < n ∨ k.1 = 2 * n + 2

/-- Definitional unfolding of `AlgebraicTopology.simplexModelNegFace`. -/
theorem simplexModelNegFace_def (n : ℕ) :
    simplexModelNegFace n = Finset.univ.filter fun k ↦ k.1 < n ∨ k.1 = 2 * n + 2 := by
  rfl

/-- Membership characterization of `AlgebraicTopology.simplexModelNegFace`. -/
@[simp]
theorem mem_simplexModelNegFace {n : ℕ} {k : Fin (2 * n + 3)} :
    k ∈ simplexModelNegFace n ↔ k.1 < n ∨ k.1 = 2 * n + 2 := by
  simp [simplexModelNegFace]

private lemma card_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ k.1 < m).card = m := by
  let f : Fin m → Fin N := fun i ↦ ⟨i.1, by omega⟩
  have hEq : (Finset.univ.filter fun k : Fin N ↦ k.1 < m) = Finset.univ.image f := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    exact ⟨fun h ↦ ⟨⟨k.1, h⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  have hfinj : Function.Injective f := fun a b h ↦ by
    have := congrArg Fin.val h; exact Fin.ext this
  rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_or_last {N m : ℕ} (hm : m < N) :
    (Finset.univ.filter fun k : Fin (N + 1) ↦ k.1 < m ∨ k.1 = N).card = m + 1 := by
  have hEq : (Finset.univ.filter fun k : Fin (N + 1) ↦ k.1 < m ∨ k.1 = N) =
      insert ⟨N, Nat.lt_succ_self N⟩ (Finset.univ.filter fun k : Fin (N + 1) ↦ k.1 < m) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    tauto
  have hnot : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) ∉
      (Finset.univ.filter fun k : Fin (N + 1) ↦ k.1 < m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hEq, Finset.card_insert_of_notMem hnot, card_filter_lt (by omega)]

/-- Cardinality of `AlgebraicTopology.simplexModelPosFace`. -/
theorem card_simplexModelPosFace (n : ℕ) : (simplexModelPosFace n).card = n + 1 := by
  let f : Fin (n + 1) → Fin (2 * n + 3) := fun i ↦ ⟨n + 1 + i.1, by omega⟩
  have hEq : simplexModelPosFace n = Finset.univ.image f := by
    ext k
    simp only [mem_simplexModelPosFace, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k.1 - (n + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      dsimp; omega
  rw [hEq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val hab; dsimp [f] at this; omega)), Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `AlgebraicTopology.simplexModelNegFace`. -/
theorem card_simplexModelNegFace (n : ℕ) : (simplexModelNegFace n).card = n + 1 :=
  card_filter_lt_or_last (N := 2 * n + 2) (m := n) (by omega)

/-- Disjointness of `simplexModelPosFace n` and `simplexModelNegFace n`. -/
theorem disjoint_simplexModelPosFace_negFace (n : ℕ) :
    Disjoint (simplexModelPosFace n) (simplexModelNegFace n) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  simp only [mem_simplexModelPosFace, mem_simplexModelNegFace] at h1 h2
  omega

private lemma geom_sum_two_pow (m : ℕ) :
    ∑ i : Fin m, (2 : ℝ) ^ (i : ℕ) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma two_pow_sub_one_pos (m : ℕ) (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  linarith [show (2 : ℝ) ^ 1 = 2 by norm_num]

private lemma simplex_coord_sum {n : ℕ} (c : Fin (2 * n + 3) → ℝ) (i : Fin (2 * n)) :
    (∑ k : Fin (2 * n + 3), c k • simplexSingleDoublePointVertex n k).ofLp i =
      c ⟨i.1 + 1, by omega⟩ + c ⟨2 * n + 1, by omega⟩ * (1 / (2 * n + 1 : ℝ)) +
        c ⟨2 * n + 2, by omega⟩ * ((2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) := by
  have hsum : (∑ k : Fin (2 * n + 3), c k • simplexSingleDoublePointVertex n k).ofLp i =
      ∑ k : Fin (2 * n + 3), c k * (simplexSingleDoublePointVertex n k).ofLp i := by simp
  rw [hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : (simplexSingleDoublePointVertex n ((0 : Fin (2 * n + 1)).castSucc.castSucc)).ofLp i =
      0 := simplexSingleDoublePointVertex_zero_apply n i
  have hpen : (simplexSingleDoublePointVertex n (Fin.last (2 * n + 1)).castSucc).ofLp i =
      1 / (2 * n + 1 : ℝ) := simplexSingleDoublePointVertex_penultimate_apply n i
  have hlast : (simplexSingleDoublePointVertex n (Fin.last (2 * n + 2))).ofLp i =
      (2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1) :=
    simplexSingleDoublePointVertex_last_apply n i
  have hmid : ∑ x : Fin (2 * n),
      c x.succ.castSucc.castSucc *
        (simplexSingleDoublePointVertex n x.succ.castSucc.castSucc).ofLp i =
      c ⟨i.1 + 1, by omega⟩ := by
    calc ∑ x : Fin (2 * n),
          c x.succ.castSucc.castSucc *
            (simplexSingleDoublePointVertex n x.succ.castSucc.castSucc).ofLp i
        = ∑ x : Fin (2 * n), c ⟨x.1 + 1, by omega⟩ * (if i = x then 1 else 0) :=
          Finset.sum_congr rfl fun x _ ↦
            congrArg (c ⟨x.1 + 1, by omega⟩ * ·) (simplexSingleDoublePointVertex_succ_apply n x i)
      _ = ∑ x : Fin (2 * n), if x = i then c ⟨x.1 + 1, by omega⟩ else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            by_cases hxi : x = i
            · subst hxi; simp
            · simp [hxi, Ne.symm hxi]
      _ = c ⟨i.1 + 1, by omega⟩ := by simp
  rw [h0, mul_zero, zero_add, hmid, hpen, hlast]
  rfl

/-- Exact parameterization of every affine relation on `simplexSingleDoublePointVertex n`. -/
private lemma simplex_affineRelation_formula {n : ℕ} (c : Fin (2 * n + 3) → ℝ)
    (hsum : ∑ k : Fin (2 * n + 3), c k = 0)
    (hvec : ∑ k : Fin (2 * n + 3), c k • simplexSingleDoublePointVertex n k = 0)
    (j : Fin (2 * n + 3)) (hj : j.1 < 2 * n + 1) :
    c j = (-c ⟨2 * n + 1, by omega⟩) / (2 * n + 1 : ℝ) +
      (-c ⟨2 * n + 2, by omega⟩) * (2 : ℝ) ^ j.1 / ((2 : ℝ) ^ (2 * n + 1) - 1) := by
  set α : ℝ := -c ⟨2 * n + 1, by omega⟩
  set β : ℝ := -c ⟨2 * n + 2, by omega⟩
  have hcoord : ∀ i : Fin (2 * n),
      c ⟨i.1 + 1, by omega⟩ =
        α / (2 * n + 1 : ℝ) + β * (2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1) := fun i ↦ by
    have hi0 : (∑ k : Fin (2 * n + 3), c k • simplexSingleDoublePointVertex n k).ofLp i = 0 := by
      rw [hvec]; rfl
    rw [simplex_coord_sum] at hi0
    dsimp only [α, β]
    have hmul1 : c ⟨2 * n + 1, by omega⟩ * (1 / (2 * n + 1 : ℝ)) =
        c ⟨2 * n + 1, by omega⟩ / (2 * n + 1 : ℝ) := by ring
    have hmul2 : c ⟨2 * n + 2, by omega⟩ *
        ((2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) =
        c ⟨2 * n + 2, by omega⟩ * (2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1) := by ring
    rw [hmul1, hmul2] at hi0
    have hneg1 : (-c ⟨2 * n + 1, by omega⟩) / (2 * n + 1 : ℝ) =
        -(c ⟨2 * n + 1, by omega⟩ / (2 * n + 1 : ℝ)) := by ring
    have hneg2 : (-c ⟨2 * n + 2, by omega⟩) * (2 : ℝ) ^ (i.1 + 1) /
        ((2 : ℝ) ^ (2 * n + 1) - 1) =
        -(c ⟨2 * n + 2, by omega⟩ * (2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) := by ring
    linarith
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hsum
    have hmid_sum : ∑ i : Fin (2 * n), c i.succ.castSucc.castSucc =
        (2 * n : ℝ) * (α / (2 * n + 1 : ℝ)) +
          β * ((2 : ℝ) ^ (2 * n + 1) - 2) / ((2 : ℝ) ^ (2 * n + 1) - 1) := by
      calc ∑ i : Fin (2 * n), c i.succ.castSucc.castSucc
          = ∑ i : Fin (2 * n),
              (α / (2 * n + 1 : ℝ) +
                β * (2 : ℝ) ^ (i.1 + 1) / ((2 : ℝ) ^ (2 * n + 1) - 1)) :=
            Finset.sum_congr rfl fun i _ ↦ hcoord i
        _ = (2 * n : ℝ) * (α / (2 * n + 1 : ℝ)) +
              (β / ((2 : ℝ) ^ (2 * n + 1) - 1)) * (2 * ∑ i : Fin (2 * n), (2 : ℝ) ^ (i : ℕ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            congr 1; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
        _ = (2 * n : ℝ) * (α / (2 * n + 1 : ℝ)) +
              β * ((2 : ℝ) ^ (2 * n + 1) - 2) / ((2 : ℝ) ^ (2 * n + 1) - 1) := by
            rw [geom_sum_two_pow, pow_succ']; ring
    rw [hmid_sum] at hsum
    have hden1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    have hden2 : (2 : ℝ) ^ (2 * n + 1) - 1 ≠ 0 := (two_pow_sub_one_pos (2 * n + 1) (by omega)).ne'
    have hpen_eq : c (Fin.last (2 * n + 1)).castSucc = -α := by
      change c ⟨2 * n + 1, by omega⟩ = -(-c ⟨2 * n + 1, by omega⟩); ring
    have hlast_eq : c (Fin.last (2 * n + 2)) = -β := by
      change c ⟨2 * n + 2, by omega⟩ = -(-c ⟨2 * n + 2, by omega⟩); ring
    rw [hpen_eq, hlast_eq] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one]
    have h1 : α / (2 * n + 1 : ℝ) + (2 * n : ℝ) * (α / (2 * n + 1 : ℝ)) - α = 0 := by
      field_simp [hden1]; ring
    have h2 : β / ((2 : ℝ) ^ (2 * n + 1) - 1) +
        β * ((2 : ℝ) ^ (2 * n + 1) - 2) / ((2 : ℝ) ^ (2 * n + 1) - 1) - β = 0 := by
      field_simp [hden2]; ring
    linarith [show c ((0 : Fin (2 * n + 1)).castSucc.castSucc) = c 0 from rfl]
  · have hi : j.1 - 1 < 2 * n := by omega
    rw [show j = ⟨(⟨j.1 - 1, hi⟩ : Fin (2 * n)).1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.1)] using hcoord ⟨j.1 - 1, hi⟩

/-- Every subset of at most `2 * n + 1` vertices of `simplexSingleDoublePointVertex n` is affinely
independent in `ℝ^{2n}`. -/
theorem affineIndependent_simplexSingleDoublePointVertex_of_card_le {n : ℕ}
    {T : Finset (Fin (2 * n + 3))} (hT : T.card ≤ 2 * n + 1) :
    AffineIndependent ℝ (fun a : T ↦ simplexSingleDoublePointVertex n a.1) := by
  rw [affineIndependent_iff]
  intro s w hsum hwsum
  let c : Fin (2 * n + 3) → ℝ :=
    fun k ↦ if h : k ∈ T then (if ⟨k, h⟩ ∈ s then w ⟨k, h⟩ else 0) else 0
  have hc_out : ∀ k, k ∉ T → c k = 0 := fun k hk ↦ by simp [c, hk]
  have hc_sum : ∑ k : Fin (2 * n + 3), c k = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun k _ hk ↦ hc_out k hk),
      ← Finset.sum_coe_sort T]
    have : ∑ a : T, c a.1 = ∑ a : T, if a ∈ s then w a else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by simp [c, a.2]
    rw [this, Finset.sum_ite_mem, Finset.univ_inter]; exact hsum
  have hc_vec : ∑ k : Fin (2 * n + 3), c k • simplexSingleDoublePointVertex n k = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun k _ hk ↦ by simp [hc_out k hk]),
      ← Finset.sum_coe_sort T]
    have : ∑ a : T, c a.1 • simplexSingleDoublePointVertex n a.1 =
        ∑ a : T, (if a ∈ s then w a else 0) • simplexSingleDoublePointVertex n a.1 :=
      Finset.sum_congr rfl fun a _ ↦ by simp [c, a.2]
    rw [this]; simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hwsum
  have hcomp_card : 1 < Tᶜ.card := by
    have := Finset.card_add_card_compl T; rw [Fintype.card_fin] at this; omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hk_ne⟩ := Finset.one_lt_card.mp hcomp_card
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ hk₂ k₁ hk₁ hk_ne.symm
      (by have : k₁.1 ≠ k₂.1 := fun h ↦ hk_ne (Fin.ext h); omega)
  have hc1 : c k₁ = 0 := hc_out k₁ (Finset.mem_compl.mp hk₁)
  have hc2 : c k₂ = 0 := hc_out k₂ (Finset.mem_compl.mp hk₂)
  set α : ℝ := -c ⟨2 * n + 1, by omega⟩
  set β : ℝ := -c ⟨2 * n + 2, by omega⟩
  have hden1 : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1) - 1 := two_pow_sub_one_pos (2 * n + 1) (by omega)
  have hαβ : α = 0 ∧ β = 0 := by
    by_cases h2last : k₂.1 = 2 * n + 2
    · have hβ0 : β = 0 := by simp [β, show (⟨2 * n + 2, by omega⟩ : Fin (2 * n + 3)) = k₂ from
        Fin.ext h2last.symm, hc2]
      by_cases h1pen : k₁.1 = 2 * n + 1
      · exact ⟨by simp [α, show (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 3)) = k₁ from
          Fin.ext h1pen.symm, hc1], hβ0⟩
      · have hf1 := simplex_affineRelation_formula c hc_sum hc_vec k₁ (by omega)
        rw [hc1, show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
          show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hβ0, zero_mul, zero_div, add_zero] at hf1
        exact ⟨(div_eq_zero_iff.mp hf1.symm).resolve_right hden1.ne', hβ0⟩
    · by_cases h2pen : k₂.1 = 2 * n + 1
      · have hα0 : α = 0 := by simp [α, show (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 3)) = k₂ from
          Fin.ext h2pen.symm, hc2]
        have hf1 := simplex_affineRelation_formula c hc_sum hc_vec k₁ (by omega)
        rw [hc1, show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
          show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hα0, zero_div, zero_add] at hf1
        have hmul0 := (div_eq_zero_iff.mp hf1.symm).resolve_right hden2.ne'
        exact ⟨hα0, (mul_eq_zero.mp hmul0).resolve_right (by positivity)⟩
      · have hf1 := simplex_affineRelation_formula c hc_sum hc_vec k₁ (by omega)
        have hf2 := simplex_affineRelation_formula c hc_sum hc_vec k₂ (by omega)
        rw [hc1, show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
          show -c ⟨2 * n + 2, by omega⟩ = β from rfl] at hf1
        rw [hc2, show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
          show -c ⟨2 * n + 2, by omega⟩ = β from rfl] at hf2
        have hdiff : β * ((2 : ℝ) ^ k₂.1 - (2 : ℝ) ^ k₁.1) / ((2 : ℝ) ^ (2 * n + 1) - 1) = 0 := by
          linarith [show β * ((2 : ℝ) ^ k₂.1 - (2 : ℝ) ^ k₁.1) / ((2 : ℝ) ^ (2 * n + 1) - 1) =
            β * (2 : ℝ) ^ k₂.1 / ((2 : ℝ) ^ (2 * n + 1) - 1) -
              β * (2 : ℝ) ^ k₁.1 / ((2 : ℝ) ^ (2 * n + 1) - 1) by ring]
        have hpow_lt : (2 : ℝ) ^ k₁.1 < (2 : ℝ) ^ k₂.1 := pow_lt_pow_right₀ (by norm_num) hlt
        have hβ0 : β = 0 :=
          (mul_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right hden2.ne')).resolve_right
            (sub_pos.mpr hpow_lt).ne'
        rw [hβ0, zero_mul, zero_div, add_zero] at hf1
        exact ⟨(div_eq_zero_iff.mp hf1.symm).resolve_right hden1.ne', hβ0⟩
  intro a ha
  have hca : c a.1 = 0 := by
    by_cases h1 : a.1.1 < 2 * n + 1
    · rw [simplex_affineRelation_formula c hc_sum hc_vec a.1 h1,
        show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
        show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hαβ.1, hαβ.2]; simp
    · by_cases h2 : a.1.1 = 2 * n + 1
      · rw [show a.1 = ⟨2 * n + 1, by omega⟩ from Fin.ext h2]; linarith [hαβ.1]
      · have h3 : a.1.1 = 2 * n + 2 := by have := a.1.2; omega
        rw [show a.1 = ⟨2 * n + 2, by omega⟩ from Fin.ext h3]; linarith [hαβ.2]
  simpa [c, a.2, ha] using hca

/-- The explicit double-point pair of `simplexSingleDoublePointMap n` is unique and transverse,
with supports equal to `simplexModelPosFace n` and `simplexModelNegFace n`. -/
theorem exists_unique_doublePoint_simplexSingleDoublePointMap {n : ℕ} (hn : 1 ≤ n) :
    ∃ x₀ y₀ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization,
      x₀.1.support = simplexModelPosFace n ∧
      y₀.1.support = simplexModelNegFace n ∧
      simplexSingleDoublePointMap n x₀ = simplexSingleDoublePointMap n y₀ ∧
      (∀ x y, x ≠ y →
        simplexSingleDoublePointMap n x = simplexSingleDoublePointMap n y →
        (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧
      vectorSpan ℝ (Set.range fun a : simplexModelPosFace n ↦
          simplexSingleDoublePointVertex n a.1) ⊔
        vectorSpan ℝ (Set.range fun b : simplexModelNegFace n ↦
          simplexSingleDoublePointVertex n b.1) = ⊤ := by
  let K := (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1) - 1 := two_pow_sub_one_pos (2 * n + 1) (by omega)
  let c0 : Fin (2 * n + 3) → ℝ := fun k ↦
    if k.1 < 2 * n + 1 then ((2 : ℝ) ^ k.1 - (2 : ℝ) ^ n) / ((2 : ℝ) ^ (2 * n + 1) - 1)
    else if k.1 = 2 * n + 1 then (2 * n + 1 : ℝ) * (2 : ℝ) ^ n / ((2 : ℝ) ^ (2 * n + 1) - 1)
    else -1
  have hc0_pos : ∀ k, k ∈ simplexModelPosFace n → 0 < c0 k := fun k hk ↦ by
    rw [mem_simplexModelPosFace] at hk
    by_cases h1 : k.1 < 2 * n + 1
    · simp only [c0, h1, ↓reduceIte]
      exact div_pos (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))) hden2
    · have h2 : k.1 = 2 * n + 1 := by omega
      simp only [c0, h2, lt_irrefl, ↓reduceIte]
      exact div_pos (by positivity) hden2
  have hc0_neg : ∀ k, k ∈ simplexModelNegFace n → c0 k < 0 := fun k hk ↦ by
    rw [mem_simplexModelNegFace] at hk
    rcases hk with h1 | h2
    · have hlt : k.1 < 2 * n + 1 := by omega
      simp only [c0, hlt, ↓reduceIte]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_pow_right₀ (by norm_num) h1)) hden2
    · have h1 : ¬ (k.1 < 2 * n + 1) := by omega
      have hne : k.1 ≠ 2 * n + 1 := by omega
      simp only [c0, h1, hne, ↓reduceIte]; norm_num
  have hc0_mid : c0 ⟨n, by omega⟩ = 0 := by
    have h1 : n < 2 * n + 1 := by omega
    simp only [c0, h1, ↓reduceIte, sub_self, zero_div]
  have hc0_sum : ∑ k : Fin (2 * n + 3), c0 k = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hleft : ∑ j : Fin (2 * n + 1), c0 j.castSucc.castSucc =
        (((2 : ℝ) ^ (2 * n + 1) - 1) - (2 * n + 1 : ℝ) * (2 : ℝ) ^ n) /
          ((2 : ℝ) ^ (2 * n + 1) - 1) := by
      calc ∑ j : Fin (2 * n + 1), c0 j.castSucc.castSucc
          = ∑ j : Fin (2 * n + 1),
              ((2 : ℝ) ^ (j : ℕ) - (2 : ℝ) ^ n) / ((2 : ℝ) ^ (2 * n + 1) - 1) :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [c0, Fin.val_castSucc, j.2, ↓reduceIte]
        _ = (∑ j : Fin (2 * n + 1), ((2 : ℝ) ^ (j : ℕ) - (2 : ℝ) ^ n)) /
              ((2 : ℝ) ^ (2 * n + 1) - 1) := by rw [Finset.sum_div]
        _ = _ := by
            rw [Finset.sum_sub_distrib, geom_sum_two_pow, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one]
    have hpen : c0 (Fin.last (2 * n + 1)).castSucc =
        (2 * n + 1 : ℝ) * (2 : ℝ) ^ n / ((2 : ℝ) ^ (2 * n + 1) - 1) := by simp [c0]
    have hlast : c0 (Fin.last (2 * n + 2)) = -1 := by simp [c0]
    rw [hleft, hpen, hlast]; field_simp [hden2.ne']; ring
  have hc0_vec : ∑ k : Fin (2 * n + 3), c0 k • simplexSingleDoublePointVertex n k = 0 := by
    ext i
    rw [simplex_coord_sum]
    have hlt : i.1 + 1 < 2 * n + 1 := by omega
    have h1 : ¬ (2 * n + 2 < 2 * n + 1) := by omega
    have hden1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    simp only [c0, hlt, h1, lt_irrefl, ↓reduceIte,
      show 2 * n + 2 ≠ 2 * n + 1 by omega, PiLp.zero_apply]
    field_simp [hden1, hden2.ne']; ring
  let S : ℝ := ∑ k ∈ simplexModelPosFace n, c0 k
  have hS_pos : 0 < S := Finset.sum_pos hc0_pos (by
    rw [← Finset.card_pos, card_simplexModelPosFace]; omega)
  have hS_neg : ∑ k ∈ simplexModelNegFace n, (-c0 k) = S := by
    have hpart : (Finset.univ : Finset (Fin (2 * n + 3))) =
        insert ⟨n, by omega⟩ (simplexModelPosFace n ∪ simplexModelNegFace n) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        mem_simplexModelPosFace, mem_simplexModelNegFace, Fin.ext_iff, true_iff]; omega
    have hnotmem : (⟨n, by omega⟩ : Fin (2 * n + 3)) ∉
        simplexModelPosFace n ∪ simplexModelNegFace n := by
      simp only [Finset.mem_union, mem_simplexModelPosFace, mem_simplexModelNegFace]; omega
    have hsplit : ∑ k : Fin (2 * n + 3), c0 k =
        c0 ⟨n, by omega⟩ + (∑ k ∈ simplexModelPosFace n, c0 k) +
          ∑ k ∈ simplexModelNegFace n, c0 k := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hnotmem, Finset.sum_union (disjoint_simplexModelPosFace_negFace n)]
      ring
    rw [hc0_sum, hc0_mid, zero_add] at hsplit
    rw [Finset.sum_neg_distrib]; linarith
  let fx₀ : Fin (2 * n + 3) →₀ ℝ := Finsupp.onFinset (simplexModelPosFace n)
    (fun k ↦ if k ∈ simplexModelPosFace n then c0 k / S else 0)
    (fun k hk ↦ by by_contra h; simp [h] at hk)
  let fy₀ : Fin (2 * n + 3) →₀ ℝ := Finsupp.onFinset (simplexModelNegFace n)
    (fun k ↦ if k ∈ simplexModelNegFace n then (-c0 k) / S else 0)
    (fun k hk ↦ by by_contra h; simp [h] at hk)
  have hfx₀_supp : fx₀.support = simplexModelPosFace n := by
    ext k; rw [Finsupp.mem_support_iff]
    by_cases hk : k ∈ simplexModelPosFace n
    · simp only [fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte, iff_true]
      exact (div_pos (hc0_pos k hk) hS_pos).ne'
    · simp only [fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte, ne_eq, not_true_eq_false]
  have hfy₀_supp : fy₀.support = simplexModelNegFace n := by
    ext k; rw [Finsupp.mem_support_iff]
    by_cases hk : k ∈ simplexModelNegFace n
    · simp only [fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte, iff_true]
      exact (div_pos (neg_pos.mpr (hc0_neg k hk)) hS_pos).ne'
    · simp only [fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte, ne_eq, not_true_eq_false]
  have hfx₀_sum : fx₀.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      ← Finset.sum_subset (Finset.subset_univ (simplexModelPosFace n))
        (fun k _ hk ↦ by simp only [fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte])]
    calc ∑ k ∈ simplexModelPosFace n, fx₀ k
        = ∑ k ∈ simplexModelPosFace n, c0 k / S :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte]
      _ = S / S := by rw [← Finset.sum_div]
      _ = 1 := div_self hS_pos.ne'
  have hfy₀_sum : fy₀.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      ← Finset.sum_subset (Finset.subset_univ (simplexModelNegFace n))
        (fun k _ hk ↦ by simp only [fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte])]
    calc ∑ k ∈ simplexModelNegFace n, fy₀ k
        = ∑ k ∈ simplexModelNegFace n, (-c0 k) / S :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte]
      _ = S / S := by rw [← Finset.sum_div, hS_neg]
      _ = 1 := div_self hS_pos.ne'
  have hpos_mem : simplexModelPosFace n ∈ K := by
    rw [AbstractSimplicialComplex.mem_skeleton]
    exact ⟨by change (simplexModelPosFace n).Nonempty
              rw [← Finset.card_pos, card_simplexModelPosFace]; omega,
      (card_simplexModelPosFace n).le⟩
  have hneg_mem : simplexModelNegFace n ∈ K := by
    rw [AbstractSimplicialComplex.mem_skeleton]
    exact ⟨by change (simplexModelNegFace n).Nonempty
              rw [← Finset.card_pos, card_simplexModelNegFace]; omega,
      (card_simplexModelNegFace n).le⟩
  let x₀ : K.Realization := ⟨fx₀, by
    rw [mem_realization_iff]; refine ⟨simplexModelPosFace n, hpos_mem, ?_⟩
    convert (mem_standardSimplex_iff (σ := simplexModelPosFace n) (x := fx₀)).mpr ?_
    · ext u; simp
    · refine ⟨fun k ↦ ?_, hfx₀_sum, hfx₀_supp.le⟩
      by_cases hk : k ∈ simplexModelPosFace n
      · simp only [fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte]
        exact (div_pos (hc0_pos k hk) hS_pos).le
      · simp only [fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte, le_refl]⟩
  let y₀ : K.Realization := ⟨fy₀, by
    rw [mem_realization_iff]; refine ⟨simplexModelNegFace n, hneg_mem, ?_⟩
    convert (mem_standardSimplex_iff (σ := simplexModelNegFace n) (x := fy₀)).mpr ?_
    · ext u; simp
    · refine ⟨fun k ↦ ?_, hfy₀_sum, hfy₀_supp.le⟩
      by_cases hk : k ∈ simplexModelNegFace n
      · simp only [fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte]
        exact (div_pos (neg_pos.mpr (hc0_neg k hk)) hS_pos).le
      · simp only [fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte, le_refl]⟩
  have hdiff0 : ∀ k : Fin (2 * n + 3), x₀.1 k - y₀.1 k = c0 k / S := fun k ↦ by
    by_cases hp : k ∈ simplexModelPosFace n
    · have hnotn := Finset.disjoint_left.mp (disjoint_simplexModelPosFace_negFace n) hp
      simp only [x₀, y₀, fx₀, fy₀, Finsupp.onFinset_apply, hp, hnotn, ↓reduceIte, sub_zero]
    · by_cases hn' : k ∈ simplexModelNegFace n
      · simp only [x₀, y₀, fx₀, fy₀, Finsupp.onFinset_apply, hp, hn', ↓reduceIte, zero_sub,
          neg_div, neg_neg]
      · have hk_mid : k = ⟨n, by omega⟩ := by
          simp only [mem_simplexModelPosFace, mem_simplexModelNegFace] at hp hn'
          have := k.2; exact Fin.ext (by dsimp; omega)
        subst hk_mid
        simp only [x₀, y₀, fx₀, fy₀, Finsupp.onFinset_apply, hp, hn', ↓reduceIte, sub_self,
          hc0_mid, zero_div]
  have hmap_eq : simplexSingleDoublePointMap n x₀ = simplexSingleDoublePointMap n y₀ := by
    rw [← sub_eq_zero, simplexSingleDoublePointMap_def, simplexSingleDoublePointMap_def,
      ← Finset.sum_sub_distrib]
    calc ∑ k : Fin (2 * n + 3),
            (x₀.1 k • simplexSingleDoublePointVertex n k -
              y₀.1 k • simplexSingleDoublePointVertex n k)
        = ∑ k : Fin (2 * n + 3), (c0 k / S) • simplexSingleDoublePointVertex n k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul, hdiff0 k]
      _ = S⁻¹ • ∑ k : Fin (2 * n + 3), c0 k • simplexSingleDoublePointVertex n k := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]
      _ = 0 := by rw [hc0_vec, smul_zero]
  have huniq : ∀ x y : K.Realization, x ≠ y →
      simplexSingleDoublePointMap n x = simplexSingleDoublePointMap n y →
      (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀) := by
    intro x y hne heq
    -- Reduce by symmetry to `0 ≤ -(x(2n+2) - y(2n+2))`.
    let lastV : Fin (2 * n + 3) := ⟨2 * n + 2, by omega⟩
    wlog hβ_nonneg : 0 ≤ -(x.1 lastV - y.1 lastV) generalizing x y
    · rcases this y x hne.symm heq.symm (by linarith) with ⟨hy, hx⟩ | ⟨hy, hx⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl ⟨hx, hy⟩
    left
    let c : Fin (2 * n + 3) → ℝ := fun k ↦ x.1 k - y.1 k
    have hc_ne : ∃ k, c k ≠ 0 := by
      by_contra h; push Not at h
      exact hne (Subtype.ext (Finsupp.ext fun k ↦ sub_eq_zero.mp (h k)))
    have hc_sum : ∑ k : Fin (2 * n + 3), c k = 0 := by
      have hx1 : ∑ k : Fin (2 * n + 3), x.1 k = 1 := by
        simpa [Finsupp.sum_fintype] using Realization.sum_eq_one K x
      have hy1 : ∑ k : Fin (2 * n + 3), y.1 k = 1 := by
        simpa [Finsupp.sum_fintype] using Realization.sum_eq_one K y
      simp only [c, Finset.sum_sub_distrib, hx1, hy1, sub_self]
    have hc_vec : ∑ k : Fin (2 * n + 3), c k • simplexSingleDoublePointVertex n k = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq
    let P : Finset (Fin (2 * n + 3)) := Finset.univ.filter fun k ↦ 0 < c k
    let N : Finset (Fin (2 * n + 3)) := Finset.univ.filter fun k ↦ c k < 0
    have hP_sub : P ⊆ x.1.support := fun k hk ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, c] at hk
      rw [Finsupp.mem_support_iff]; linarith [Realization.nonneg K y k]
    have hN_sub : N ⊆ y.1.support := fun k hk ↦ by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, c] at hk
      rw [Finsupp.mem_support_iff]; linarith [Realization.nonneg K x k]
    have hP_le : P.card ≤ n + 1 :=
      (Finset.card_le_card hP_sub).trans
        ((AbstractSimplicialComplex.mem_skeleton.mp (K.support_mem x)).2)
    have hN_le : N.card ≤ n + 1 :=
      (Finset.card_le_card hN_sub).trans
        ((AbstractSimplicialComplex.mem_skeleton.mp (K.support_mem y)).2)
    have hPN_disj : Disjoint P N := by
      rw [Finset.disjoint_left]; intro k hp hnk
      simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at hp hnk; linarith
    have hsupp_card : 2 * n + 2 ≤ (P ∪ N).card := by
      by_contra hlt; push Not at hlt
      have hind := affineIndependent_simplexSingleDoublePointVertex_of_card_le (n := n)
        (T := P ∪ N) (by omega)
      rw [affineIndependent_iff] at hind
      have hcs : ∀ k, k ∉ P ∪ N → c k = 0 := fun k hk ↦ by
        simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_lt] at hk
        linarith
      have h1 : ∑ a : ↥(P ∪ N), c a.1 = 0 := by
        rw [Finset.sum_coe_sort (P ∪ N) c,
          Finset.sum_subset (Finset.subset_univ (P ∪ N)) (fun k _ hk ↦ hcs k hk)]
        exact hc_sum
      have h2 : ∑ a : ↥(P ∪ N), c a.1 • simplexSingleDoublePointVertex n a.1 = 0 := by
        rw [Finset.sum_coe_sort (P ∪ N) (fun k ↦ c k • simplexSingleDoublePointVertex n k),
          Finset.sum_subset (Finset.subset_univ (P ∪ N)) (fun k _ hk ↦ by simp [hcs k hk])]
        exact hc_vec
      obtain ⟨k, hck⟩ := hc_ne
      have hk_mem : k ∈ P ∪ N := by
        simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_or_gt_of_ne hck.symm
      exact hck (hind Finset.univ (fun a ↦ c a.1) h1 h2 ⟨k, hk_mem⟩ (Finset.mem_univ _))
    have hPN_card : P.card = n + 1 ∧ N.card = n + 1 := by
      rw [Finset.card_union_of_disjoint hPN_disj] at hsupp_card; omega
    have hP_eq_supp : P = x.1.support :=
      Finset.eq_of_subset_of_card_le hP_sub
        (by have := (AbstractSimplicialComplex.mem_skeleton.mp (K.support_mem x)).2; omega)
    have hN_eq_supp : N = y.1.support :=
      Finset.eq_of_subset_of_card_le hN_sub
        (by have := (AbstractSimplicialComplex.mem_skeleton.mp (K.support_mem y)).2; omega)
    have hcompl_card : (P ∪ N)ᶜ.card = 1 := by
      have h1 := Finset.card_add_card_compl (P ∪ N)
      rw [Fintype.card_fin, Finset.card_union_of_disjoint hPN_disj] at h1; omega
    obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hc_k₀ : c k₀ = 0 := by
      have hk₀ : k₀ ∉ P ∪ N := Finset.mem_compl.mp (hk₀_eq ▸ Finset.mem_singleton_self k₀)
      simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hk₀
      linarith
    set α : ℝ := -c ⟨2 * n + 1, by omega⟩
    set β : ℝ := -c ⟨2 * n + 2, by omega⟩
    have hcard_low : (Finset.univ.filter fun k : Fin (2 * n + 3) ↦ k.1 < 2 * n + 1).card =
        2 * n + 1 := card_filter_lt (by omega)
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have hα_ne : α ≠ 0 := by
        intro hα0; obtain ⟨k, hck⟩ := hc_ne
        by_cases hk : k.1 < 2 * n + 1
        · rw [simplex_affineRelation_formula c hc_sum hc_vec k hk,
            show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
            show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hα0, hβ0] at hck; simp at hck
        · by_cases hk1 : k.1 = 2 * n + 1
          · exact hck (by rw [show k = ⟨2 * n + 1, by omega⟩ from Fin.ext hk1]; linarith)
          · have hk2 : k.1 = 2 * n + 2 := by have := k.2; omega
            exact hck (by rw [show k = ⟨2 * n + 2, by omega⟩ from Fin.ext hk2]; linarith)
      have hden1 : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
      rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
      · have hsub : (Finset.univ.filter fun k : Fin (2 * n + 3) ↦ k.1 < 2 * n + 1) ⊆ N :=
          fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [simplex_affineRelation_formula c hc_sum hc_vec k hk,
              show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
              show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hβ0, zero_mul, zero_div, add_zero]
            exact div_neg_of_neg_of_pos hα_neg hden1
        have := Finset.card_le_card hsub; omega
      · have hsub : (Finset.univ.filter fun k : Fin (2 * n + 3) ↦ k.1 < 2 * n + 1) ⊆ P :=
          fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [simplex_affineRelation_formula c hc_sum hc_vec k hk,
              show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
              show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hβ0, zero_mul, zero_div, add_zero]
            exact div_pos hα_pos hden1
        have := Finset.card_le_card hsub; omega
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg hβ_ne.symm
    have hα_ne : α ≠ 0 := by
      intro hα0
      have hsub : (Finset.univ.filter fun k : Fin (2 * n + 3) ↦ k.1 < 2 * n + 1) ⊆ P :=
        fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [simplex_affineRelation_formula c hc_sum hc_vec k hk,
            show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
            show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hα0, zero_div, zero_add]
          exact div_pos (mul_pos hβ_pos (by positivity)) hden2
      have := Finset.card_le_card hsub; omega
    have hk₀_lt : k₀.1 < 2 * n + 1 := by
      by_contra hge
      by_cases h1 : k₀.1 = 2 * n + 1
      · exact hα_ne (by simp [α, show (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 3)) = k₀ from
          Fin.ext h1.symm, hc_k₀])
      · have h2 : 2 * n + 2 = k₀.1 := by have := k₀.2; omega
        exact hβ_ne (by simp [β, show (⟨2 * n + 2, by omega⟩ : Fin (2 * n + 3)) = k₀ from
          Fin.ext h2, hc_k₀])
    have hα_rel : α / (2 * n + 1 : ℝ) = -β * (2 : ℝ) ^ k₀.1 / ((2 : ℝ) ^ (2 * n + 1) - 1) := by
      have hf := simplex_affineRelation_formula c hc_sum hc_vec k₀ hk₀_lt
      rw [hc_k₀, show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
        show -c ⟨2 * n + 2, by omega⟩ = β from rfl] at hf
      linarith [show -β * (2 : ℝ) ^ k₀.1 / ((2 : ℝ) ^ (2 * n + 1) - 1) =
        -(β * (2 : ℝ) ^ k₀.1 / ((2 : ℝ) ^ (2 * n + 1) - 1)) by ring]
    have hc_j : ∀ j : Fin (2 * n + 3), j.1 < 2 * n + 1 →
        c j = β * ((2 : ℝ) ^ j.1 - (2 : ℝ) ^ k₀.1) / ((2 : ℝ) ^ (2 * n + 1) - 1) := fun j hj ↦ by
      rw [simplex_affineRelation_formula c hc_sum hc_vec j hj,
        show -c ⟨2 * n + 1, by omega⟩ = α from rfl,
        show -c ⟨2 * n + 2, by omega⟩ = β from rfl, hα_rel]; ring
    have hα_val : -α = β * ((2 * n + 1 : ℝ) * (2 : ℝ) ^ k₀.1) / ((2 : ℝ) ^ (2 * n + 1) - 1) := by
      have hden1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
      have := congrArg (fun r ↦ -(2 * n + 1 : ℝ) * r) hα_rel
      field_simp [hden1] at this ⊢; linarith
    have hN_eq : N = Finset.univ.filter fun k : Fin (2 * n + 3) ↦ k.1 < k₀.1 ∨ k.1 = 2 * n + 2 := by
      ext k; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k.1 < 2 * n + 1
      · rw [hc_j k hk]
        constructor
        · intro hlt; left
          have hnum : β * ((2 : ℝ) ^ k.1 - (2 : ℝ) ^ k₀.1) < 0 := by
            by_contra hge; push Not at hge; exact not_le_of_gt hlt (div_nonneg hge hden2.le)
          have hpow : (2 : ℝ) ^ k.1 < (2 : ℝ) ^ k₀.1 := by nlinarith
          by_contra hge; push Not at hge
          exact not_le_of_gt hpow (pow_le_pow_right₀ (by norm_num) hge)
        · rintro (hlt | hlast)
          · exact div_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg hβ_pos (sub_neg.mpr (pow_lt_pow_right₀ (by norm_num) hlt)))
              hden2
          · omega
      · by_cases hk1 : k.1 = 2 * n + 1
        · have hc_pos : 0 < c k := by
            rw [show k = ⟨2 * n + 1, by omega⟩ from Fin.ext hk1,
              show c ⟨2 * n + 1, by omega⟩ = -α by simp [α], hα_val]
            exact div_pos (mul_pos hβ_pos (by positivity)) hden2
          exact ⟨fun h ↦ by linarith, by rintro (h | h) <;> omega⟩
        · have hk2 : k.1 = 2 * n + 2 := by have := k.2; omega
          have hc_neg : c k < 0 := by
            rw [show k = ⟨2 * n + 2, by omega⟩ from Fin.ext hk2,
              show c ⟨2 * n + 2, by omega⟩ = -β by simp [β]]; linarith
          exact ⟨fun _ ↦ Or.inr hk2, fun _ ↦ hc_neg⟩
    have hk₀_eq_n : k₀.1 = n := by
      have hcard_N := card_filter_lt_or_last (N := 2 * n + 2) (m := k₀.1) (by omega)
      rw [hN_eq, hcard_N] at hPN_card; omega
    have hc_eq : ∀ k : Fin (2 * n + 3), c k = β * c0 k := fun k ↦ by
      by_cases hk : k.1 < 2 * n + 1
      · rw [hc_j k hk, hk₀_eq_n]; simp only [c0, hk, ↓reduceIte]; ring
      · by_cases hk1 : k.1 = 2 * n + 1
        · rw [show k = ⟨2 * n + 1, by omega⟩ from Fin.ext hk1,
            show c ⟨2 * n + 1, by omega⟩ = -α by simp [α], hα_val, hk₀_eq_n]
          simp only [c0, show ¬ (2 * n + 1 < 2 * n + 1) by omega, ↓reduceIte]; ring
        · have hk2 : k.1 = 2 * n + 2 := by have := k.2; omega
          rw [show k = ⟨2 * n + 2, by omega⟩ from Fin.ext hk2,
            show c ⟨2 * n + 2, by omega⟩ = -β by simp [β]]
          simp only [c0, show ¬ (2 * n + 2 < 2 * n + 1) by omega,
            show 2 * n + 2 ≠ 2 * n + 1 by omega, ↓reduceIte]; ring
    have hN_is_neg : N = simplexModelNegFace n := by rw [hN_eq, hk₀_eq_n]; rfl
    have hP_is_pos : P = simplexModelPosFace n := by
      ext k; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hc_eq]
      constructor
      · intro hpos; by_contra hnotp
        by_cases hneg : k ∈ simplexModelNegFace n
        · linarith [mul_neg_of_pos_of_neg hβ_pos (hc0_neg k hneg)]
        · have hk_mid : k = ⟨n, by omega⟩ := by
            simp only [mem_simplexModelPosFace, mem_simplexModelNegFace] at hnotp hneg
            have := k.2; exact Fin.ext (by dsimp; omega)
          rw [hk_mid, hc0_mid, mul_zero] at hpos; linarith
      · intro hp; exact mul_pos hβ_pos (hc0_pos k hp)
    have hβ_eq : β = S⁻¹ := by
      have hx1 : ∑ k ∈ x.1.support, x.1 k = 1 := by
        simpa [Finsupp.sum] using Realization.sum_eq_one K x
      rw [← hP_eq_supp, hP_is_pos] at hx1
      have hsum_x : ∑ k ∈ simplexModelPosFace n, x.1 k = β * S := by
        calc ∑ k ∈ simplexModelPosFace n, x.1 k
            = ∑ k ∈ simplexModelPosFace n, c k := Finset.sum_congr rfl fun k hk ↦ by
              have hy0 : y.1 k = 0 := by
                rw [← Finsupp.notMem_support_iff, ← hN_eq_supp, hN_is_neg]
                exact Finset.disjoint_left.mp (disjoint_simplexModelPosFace_negFace n) hk
              simp [c, hy0]
          _ = ∑ k ∈ simplexModelPosFace n, β * c0 k := Finset.sum_congr rfl fun k _ ↦ hc_eq k
          _ = β * S := by rw [← Finset.mul_sum]
      have hβS : β * S = 1 := by linarith
      simpa [mul_assoc, mul_inv_cancel₀ hS_pos.ne'] using congrArg (· * S⁻¹) hβS
    constructor
    · apply Subtype.ext; ext k
      by_cases hk : k ∈ simplexModelPosFace n
      · have hy0 : y.1 k = 0 := by
          rw [← Finsupp.notMem_support_iff, ← hN_eq_supp, hN_is_neg]
          exact Finset.disjoint_left.mp (disjoint_simplexModelPosFace_negFace n) hk
        have hxk : x.1 k = c k := by simp [c, hy0]
        rw [hxk, hc_eq k, hβ_eq]
        simp only [x₀, fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte, div_eq_inv_mul]
      · have hx0 : x.1 k = 0 := by
          rw [← Finsupp.notMem_support_iff, ← hP_eq_supp, hP_is_pos]; exact hk
        simp only [hx0, x₀, fx₀, Finsupp.onFinset_apply, hk, ↓reduceIte]
    · apply Subtype.ext; ext k
      by_cases hk : k ∈ simplexModelNegFace n
      · have hx0 : x.1 k = 0 := by
          rw [← Finsupp.notMem_support_iff, ← hP_eq_supp, hP_is_pos]
          exact Finset.disjoint_right.mp (disjoint_simplexModelPosFace_negFace n) hk
        have hyk : y.1 k = -c k := by simp [c, hx0]
        rw [hyk, hc_eq k, hβ_eq]
        simp only [y₀, fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte, div_eq_inv_mul]
        ring
      · have hy0 : y.1 k = 0 := by
          rw [← Finsupp.notMem_support_iff, ← hN_eq_supp, hN_is_neg]; exact hk
        simp only [hy0, y₀, fy₀, Finsupp.onFinset_apply, hk, ↓reduceIte]
  -- Transversality via the `(2n + 1)`-element affinely independent subset of `Pos ∪ Neg`.
  have htrans :
      vectorSpan ℝ (Set.range fun a : simplexModelPosFace n ↦
          simplexSingleDoublePointVertex n a.1) ⊔
        vectorSpan ℝ (Set.range fun b : simplexModelNegFace n ↦
          simplexSingleDoublePointVertex n b.1) = ⊤ := by
    let V₁ := vectorSpan ℝ (Set.range fun a : simplexModelPosFace n ↦
      simplexSingleDoublePointVertex n a.1)
    let V₂ := vectorSpan ℝ (Set.range fun b : simplexModelNegFace n ↦
      simplexSingleDoublePointVertex n b.1)
    let z := simplexSingleDoublePointMap n x₀
    have hz₁ : z ∈ affineSpan ℝ (Set.range fun a : simplexModelPosFace n ↦
        simplexSingleDoublePointVertex n a.1) := by
      have hw1 : ∑ a : simplexModelPosFace n, x₀.1 a.1 = 1 := by
        rw [Finset.sum_coe_sort (simplexModelPosFace n) (fun k ↦ x₀.1 k)]
        simpa [Finsupp.sum, x₀, hfx₀_supp] using hfx₀_sum
      have hcomb : z = Finset.univ.affineCombination ℝ
          (fun a : simplexModelPosFace n ↦ simplexSingleDoublePointVertex n a.1)
          (fun a ↦ x₀.1 a.1) := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
          Finset.sum_coe_sort (simplexModelPosFace n)
            (fun k ↦ x₀.1 k • simplexSingleDoublePointVertex n k)]
        dsimp only [z]; rw [simplexSingleDoublePointMap_def]
        exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          have : x₀.1 k = 0 := by
            rw [← Finsupp.notMem_support_iff, show x₀.1.support = _ from hfx₀_supp]; exact hk
          simp [this]).symm
      rw [hcomb]
      exact affineCombination_mem_affineSpan hw1
        (fun a : simplexModelPosFace n ↦ simplexSingleDoublePointVertex n a.1)
    have hz₂ : z ∈ affineSpan ℝ (Set.range fun b : simplexModelNegFace n ↦
        simplexSingleDoublePointVertex n b.1) := by
      have hw1 : ∑ b : simplexModelNegFace n, y₀.1 b.1 = 1 := by
        rw [Finset.sum_coe_sort (simplexModelNegFace n) (fun k ↦ y₀.1 k)]
        simpa [Finsupp.sum, y₀, hfy₀_supp] using hfy₀_sum
      have hcomb : z = Finset.univ.affineCombination ℝ
          (fun b : simplexModelNegFace n ↦ simplexSingleDoublePointVertex n b.1)
          (fun b ↦ y₀.1 b.1) := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
          Finset.sum_coe_sort (simplexModelNegFace n)
            (fun k ↦ y₀.1 k • simplexSingleDoublePointVertex n k)]
        dsimp only [z]; rw [hmap_eq, simplexSingleDoublePointMap_def]
        exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          have : y₀.1 k = 0 := by
            rw [← Finsupp.notMem_support_iff, show y₀.1.support = _ from hfy₀_supp]; exact hk
          simp [this]).symm
      rw [hcomb]
      exact affineCombination_mem_affineSpan hw1
        (fun b : simplexModelNegFace n ↦ simplexSingleDoublePointVertex n b.1)
    let T : Finset (Fin (2 * n + 3)) :=
      (simplexModelPosFace n ∪ simplexModelNegFace n).erase ⟨2 * n + 2, by omega⟩
    have hT_sub : T ⊆ simplexModelPosFace n ∪ simplexModelNegFace n := Finset.erase_subset _ _
    have hT_card : T.card = 2 * n + 1 := by
      have hmem : (⟨2 * n + 2, by omega⟩ : Fin (2 * n + 3)) ∈
          simplexModelPosFace n ∪ simplexModelNegFace n :=
        Finset.mem_union_right _ (by simp [mem_simplexModelNegFace])
      rw [Finset.card_erase_of_mem hmem,
        Finset.card_union_of_disjoint (disjoint_simplexModelPosFace_negFace n),
        card_simplexModelPosFace, card_simplexModelNegFace]; omega
    have hT_ind := affineIndependent_simplexSingleDoublePointVertex_of_card_le hT_card.le
    have hT_span :
        vectorSpan ℝ (Set.range fun a : T ↦ simplexSingleDoublePointVertex n a.1) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hfr := (affineIndependent_iff_finrank_vectorSpan_eq
        (k := ℝ) (p := fun a : T ↦ simplexSingleDoublePointVertex n a.1) (n := 2 * n)
        (by rw [Fintype.card_coe, hT_card])).mp hT_ind
      rw [hfr, finrank_euclideanSpace_fin]
    have hT_le : vectorSpan ℝ (Set.range fun a : T ↦ simplexSingleDoublePointVertex n a.1) ≤
        V₁ ⊔ V₂ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, ⟨a, rfl⟩, q, ⟨b, rfl⟩, rfl⟩
      have hmem_z : ∀ k ∈ simplexModelPosFace n ∪ simplexModelNegFace n,
          simplexSingleDoublePointVertex n k -ᵥ z ∈ V₁ ⊔ V₂ := fun k hk ↦ by
        rcases Finset.mem_union.mp hk with hp | hn'
        · apply Submodule.mem_sup_left
          change simplexSingleDoublePointVertex n k -ᵥ z ∈
            vectorSpan ℝ (Set.range fun a : simplexModelPosFace n ↦
              simplexSingleDoublePointVertex n a.1)
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨⟨k, hp⟩, rfl⟩) hz₁
        · apply Submodule.mem_sup_right
          change simplexSingleDoublePointVertex n k -ᵥ z ∈
            vectorSpan ℝ (Set.range fun b : simplexModelNegFace n ↦
              simplexSingleDoublePointVertex n b.1)
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨⟨k, hn'⟩, rfl⟩) hz₂
      change simplexSingleDoublePointVertex n a.1 -ᵥ simplexSingleDoublePointVertex n b.1 ∈ V₁ ⊔ V₂
      rw [show simplexSingleDoublePointVertex n a.1 -ᵥ simplexSingleDoublePointVertex n b.1 =
        (simplexSingleDoublePointVertex n a.1 -ᵥ z) - (simplexSingleDoublePointVertex n b.1 -ᵥ z) by
          simp [vsub_eq_sub]]
      exact Submodule.sub_mem _ (hmem_z a.1 (hT_sub a.2)) (hmem_z b.1 (hT_sub b.2))
    exact top_unique (hT_span ▸ hT_le)
  exact ⟨x₀, y₀, hfx₀_supp, hfy₀_supp, hmap_eq, huniq, htrans⟩

/-- Relabeled affine single-double-point model of the `n`-skeleton of `Δ^{2n+2}` for any prescribed
pair of disjoint `n`-simplices `s, s'`. -/
theorem exists_affine_singleDoublePoint_simplexSkeleton {n : ℕ} (hn : 1 ≤ n)
    {s s' : Finset (Fin (2 * n + 3))} (hs : s.card = n + 1) (hs' : s'.card = n + 1)
    (hdisj : Disjoint s s') :
    ∃ (p : Fin (2 * n + 3) → EuclideanSpace ℝ (Fin (2 * n)))
      (φ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
        EuclideanSpace ℝ (Fin (2 * n))),
      (∀ x, φ x = ∑ i : Fin (2 * n + 3), x.1 i • p i) ∧
      Continuous φ ∧
      (∀ τ ∈ (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n,
        AffineIndependent ℝ (fun a : τ ↦ p a.1)) ∧
      ∃ x₀ y₀,
        x₀.1.support = s ∧
        y₀.1.support = s' ∧
        φ x₀ = φ y₀ ∧
        (∀ x y, x ≠ y → φ x = φ y → (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧
        vectorSpan ℝ (Set.range fun a : s ↦ p a.1) ⊔
          vectorSpan ℝ (Set.range fun b : s' ↦ p b.1) = ⊤ := by
  let A := simplexModelPosFace n
  let B := simplexModelNegFace n
  have hAB_disj : Disjoint A B := disjoint_simplexModelPosFace_negFace n
  have e₁ : ↥s ≃ ↥A := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hs, card_simplexModelPosFace])
  have e₂ : ↥s' ≃ ↥B := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hs', card_simplexModelNegFace])
  have e₃ : ↥(s ∪ s')ᶜ ≃ ↥(A ∪ B)ᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_add_card_compl (s ∪ s')
    have h2 := Finset.card_add_card_compl (A ∪ B)
    rw [Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hs, hs'] at h1
    rw [Fintype.card_fin, Finset.card_union_of_disjoint hAB_disj, card_simplexModelPosFace,
      card_simplexModelNegFace] at h2
    omega)
  let toFun : Fin (2 * n + 3) → Fin (2 * n + 3) := fun k ↦
    if h1 : k ∈ s then (e₁ ⟨k, h1⟩).1
    else if h2 : k ∈ s' then (e₂ ⟨k, h2⟩).1
    else (e₃ ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).1
  let invFun : Fin (2 * n + 3) → Fin (2 * n + 3) := fun k ↦
    if h1 : k ∈ A then (e₁.symm ⟨k, h1⟩).1
    else if h2 : k ∈ B then (e₂.symm ⟨k, h2⟩).1
    else (e₃.symm ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun k ↦ by
    by_cases h1 : k ∈ s
    · simp only [toFun, invFun, h1, ↓reduceDIte, (e₁ ⟨k, h1⟩).2, Subtype.coe_eta,
        Equiv.symm_apply_apply]
    · by_cases h2 : k ∈ s'
      · have hnotA : (e₂ ⟨k, h2⟩).1 ∉ A := Finset.disjoint_right.mp hAB_disj (e₂ ⟨k, h2⟩).2
        simp only [toFun, invFun, h1, h2, hnotA, ↓reduceDIte, (e₂ ⟨k, h2⟩).2, Subtype.coe_eta,
          Equiv.symm_apply_apply]
      · have hc := (e₃ ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).2
        have hnotA : (e₃ ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).1 ∉ A := fun ha ↦
          Finset.mem_compl.mp hc (Finset.mem_union_left _ ha)
        have hnotB : (e₃ ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).1 ∉ B := fun hb ↦
          Finset.mem_compl.mp hc (Finset.mem_union_right _ hb)
        simp only [toFun, invFun, h1, h2, hnotA, hnotB, ↓reduceDIte, Subtype.coe_eta,
          Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := fun k ↦ by
    by_cases h1 : k ∈ A
    · simp only [toFun, invFun, h1, ↓reduceDIte, (e₁.symm ⟨k, h1⟩).2, Subtype.coe_eta,
        Equiv.apply_symm_apply]
    · by_cases h2 : k ∈ B
      · have hnots : (e₂.symm ⟨k, h2⟩).1 ∉ s := Finset.disjoint_right.mp hdisj (e₂.symm ⟨k, h2⟩).2
        simp only [toFun, invFun, h1, h2, hnots, ↓reduceDIte, (e₂.symm ⟨k, h2⟩).2,
          Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hc := (e₃.symm ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).2
        have hnots : (e₃.symm ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).1 ∉ s := fun ha ↦
          Finset.mem_compl.mp hc (Finset.mem_union_left _ ha)
        have hnots' : (e₃.symm ⟨k, Finset.mem_compl.mpr (by simp [h1, h2])⟩).1 ∉ s' := fun hb ↦
          Finset.mem_compl.mp hc (Finset.mem_union_right _ hb)
        simp only [toFun, invFun, h1, h2, hnots, hnots', ↓reduceDIte, Subtype.coe_eta,
          Equiv.apply_symm_apply]
  let e : Fin (2 * n + 3) ≃ Fin (2 * n + 3) := ⟨toFun, invFun, hleft, hright⟩
  have he_s : s.image e = A := by
    ext k; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨a, ha, rfl⟩; simp only [e, Equiv.coe_fn_mk, toFun, ha, ↓reduceDIte]
              exact (e₁ ⟨a, ha⟩).2,
      fun hk ↦ ⟨(e₁.symm ⟨k, hk⟩).1, (e₁.symm ⟨k, hk⟩).2, by
        simp only [e, Equiv.coe_fn_mk, toFun, (e₁.symm ⟨k, hk⟩).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.apply_symm_apply]⟩⟩
  have he_s' : s'.image e = B := by
    ext k; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hna : a ∉ s := Finset.disjoint_right.mp hdisj ha
      simp only [e, Equiv.coe_fn_mk, toFun, hna, ha, ↓reduceDIte]; exact (e₂ ⟨a, ha⟩).2
    · intro hk
      have hna : (e₂.symm ⟨k, hk⟩).1 ∉ s := Finset.disjoint_right.mp hdisj (e₂.symm ⟨k, hk⟩).2
      exact ⟨(e₂.symm ⟨k, hk⟩).1, (e₂.symm ⟨k, hk⟩).2, by
        simp only [e, Equiv.coe_fn_mk, toFun, hna, (e₂.symm ⟨k, hk⟩).2, ↓reduceDIte,
          Subtype.coe_eta, Equiv.apply_symm_apply]⟩
  let K := (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n
  let f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    ⟨e, fun {σ} hσ ↦ by
      rw [AbstractSimplicialComplex.skeleton_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_skeleton] at hσ ⊢
      exact ⟨hσ.1.image _, (Finset.card_image_le).trans hσ.2⟩⟩
  let g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    ⟨e.symm, fun {σ} hσ ↦ by
      rw [AbstractSimplicialComplex.skeleton_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_skeleton] at hσ ⊢
      exact ⟨hσ.1.image _, (Finset.card_image_le).trans hσ.2⟩⟩
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply PreAbstractSimplicialComplex.SimplicialMap.ext
    funext i
    change g.comp f i = PreAbstractSimplicialComplex.SimplicialMap.id _ i
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply]
    exact e.symm_apply_apply i
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply PreAbstractSimplicialComplex.SimplicialMap.ext
    funext i
    change f.comp g i = PreAbstractSimplicialComplex.SimplicialMap.id _ i
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply]
    exact e.apply_symm_apply i
  let H := PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph f g hgf hfg
  let p : Fin (2 * n + 3) → EuclideanSpace ℝ (Fin (2 * n)) :=
    fun i ↦ simplexSingleDoublePointVertex n (e i)
  let φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n)) :=
    fun x ↦ ∑ i : Fin (2 * n + 3), x.1 i • p i
  have hφ_comp : ∀ x : K.Realization, φ x = simplexSingleDoublePointMap n (H x) := fun x ↦ by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
      simplexSingleDoublePointMap_def]
    exact (affineExtension_comp_simplicialMap e f (fun _ ↦ rfl) _ x).symm
  obtain ⟨xStar, yStar, hxStar_supp, hyStar_supp, hxyStar_eq, huniqStar, htransStar⟩ :=
    exists_unique_doublePoint_simplexSingleDoublePointMap hn
  refine ⟨p, φ, fun _ ↦ rfl, continuous_affineExtension p, ?_, H.symm xStar, H.symm yStar,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have hcard : (τ.image e).card ≤ 2 * n + 1 := by
      have h1 := (AbstractSimplicialComplex.mem_skeleton.mp hτ).2
      have h2 := Finset.card_image_le (f := e) (s := τ); omega
    have hind := affineIndependent_simplexSingleDoublePointVertex_of_card_le hcard
    let emb : ↥τ ↪ ↥(τ.image e) :=
      ⟨fun a ↦ ⟨e a.1, Finset.mem_image_of_mem e a.2⟩,
        fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab))⟩
    exact hind.comp_embedding emb
  · have hs_eq : (H.symm xStar).1.support.image e = A := by
      have hsupp : (H (H.symm xStar)).1.support = (H.symm xStar).1.support.image e := by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]
        simp [f]
      rw [H.apply_symm_apply] at hsupp
      exact hsupp.symm.trans hxStar_supp
    exact Finset.image_injective e.injective (hs_eq.trans he_s.symm)
  · have hs'_eq : (H.symm yStar).1.support.image e = B := by
      have hsupp : (H (H.symm yStar)).1.support = (H.symm yStar).1.support.image e := by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]
        simp [f]
      rw [H.apply_symm_apply] at hsupp
      exact hsupp.symm.trans hyStar_supp
    exact Finset.image_injective e.injective (hs'_eq.trans he_s'.symm)
  · rw [hφ_comp, hφ_comp, H.apply_symm_apply, H.apply_symm_apply, hxyStar_eq]
  · intro x y hne heq
    rw [hφ_comp, hφ_comp] at heq
    rcases huniqStar (H x) (H y) (fun h ↦ hne (H.injective h)) heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; exact ⟨H.injective (by simp [hx]), H.injective (by simp [hy])⟩
    · right; exact ⟨H.injective (by simp [hx]), H.injective (by simp [hy])⟩
  · have hrange_s : (Set.range fun a : s ↦ p a.1) =
        Set.range fun a : A ↦ simplexSingleDoublePointVertex n a.1 := by
      ext v; simp only [Set.mem_range, Subtype.exists, p]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨e a, he_s ▸ Finset.mem_image_of_mem e ha, rfl⟩,
        by rintro ⟨b, hb, rfl⟩; rw [← he_s] at hb
           obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a, ha, rfl⟩⟩
    have hrange_s' : (Set.range fun b : s' ↦ p b.1) =
        Set.range fun b : B ↦ simplexSingleDoublePointVertex n b.1 := by
      ext v; simp only [Set.mem_range, Subtype.exists, p]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨e a, he_s' ▸ Finset.mem_image_of_mem e ha, rfl⟩,
        by rintro ⟨b, hb, rfl⟩; rw [← he_s'] at hb
           obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a, ha, rfl⟩⟩
    rw [hrange_s, hrange_s']; exact htransStar

/-- Grünbaum embeddability for the `n`-skeleton of `Δ^{2n+2}`: every proper subcomplex admits a
simplex-wise affine topological embedding into `ℝ^{2n}`. -/
theorem exists_affine_isEmbedding_of_lt_simplexSkeleton {n : ℕ} (hn : 1 ≤ n)
    {N : AbstractSimplicialComplex (Fin (2 * n + 3))}
    (hN : N < (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) :
    ∃ (p : Fin (2 * n + 3) → EuclideanSpace ℝ (Fin (2 * n)))
      (f : N.Realization → EuclideanSpace ℝ (Fin (2 * n))),
      (∀ x, f x = ∑ i : Fin (2 * n + 3), x.1 i • p i) ∧ Topology.IsEmbedding f := by
  let K := (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n
  have hle : N ≤ K := le_of_lt hN
  have hne : ∃ τ ∈ K, τ ∉ N := by
    by_contra hall; push Not at hall; exact (ne_of_lt hN) (le_antisymm hle hall)
  obtain ⟨τ, hτK, hτN⟩ := hne
  have hτ_card : τ.card ≤ n + 1 := (AbstractSimplicialComplex.mem_skeleton.mp hτK).2
  have hcompl : n + 1 - τ.card ≤ τᶜ.card := by
    have := Finset.card_add_card_compl τ; rw [Fintype.card_fin] at this; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcompl
  let s : Finset (Fin (2 * n + 3)) := τ ∪ t
  have hτt_disj : Disjoint τ t := Disjoint.mono_right ht_sub disjoint_compl_right
  have hs_card : s.card = n + 1 := by
    rw [Finset.card_union_of_disjoint hτt_disj, ht_card]; omega
  have hs_notN : s ∉ N := fun hsN ↦
    hτN ((N.isRelLowerSet_faces hsN).2 Finset.subset_union_left (K.isRelLowerSet_faces hτK).1)
  have hs_compl : n + 1 ≤ sᶜ.card := by
    have := Finset.card_add_card_compl s; rw [Fintype.card_fin] at this; omega
  obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_compl
  have hdisj : Disjoint s s' := Disjoint.mono_right hs'_sub disjoint_compl_right
  obtain ⟨p, φ, hφ_aff, hφ_cont, _, x₀, y₀, hx₀_supp, _, _, huniq, _⟩ :=
    exists_affine_singleDoublePoint_simplexSkeleton hn hs_card hs'_card hdisj
  refine ⟨p, φ ∘ AbstractSimplicialComplex.realizationMap hle, fun x ↦ ?_,
    isEmbedding_of_avoid_unique_doublePoint hle φ hφ_cont (hx₀_supp ▸ hs_notN) huniq⟩
  simp [hφ_aff, AbstractSimplicialComplex.realizationMap_val]

/-- Every proper subcomplex of the `n`-skeleton of `Δ^{2n+2}` (`n ≥ 1`) embeds topologically into
`ℝ^{2n}`. -/
theorem exists_isEmbedding_of_lt_simplexSkeleton {n : ℕ} (hn : 1 ≤ n)
    {N : AbstractSimplicialComplex (Fin (2 * n + 3))}
    (hN : N < (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n) :
    ∃ f : N.Realization → EuclideanSpace ℝ (Fin (2 * n)), Topology.IsEmbedding f := by
  obtain ⟨_, f, _, hf⟩ := exists_affine_isEmbedding_of_lt_simplexSkeleton hn hN
  exact ⟨f, hf⟩

end SimplexSkeletonModel

end AlgebraicTopology
