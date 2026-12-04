/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Polyhedral Active-Set Vertex Decompositions and Blended Pairwise Conditional Gradient Steps

Minkowski–Weyl polyhedrality of finite convex hulls, explicit convex vertex decompositions
`PaperLib.Optimization.VertexDecomposition`, active-set pairwise and Frank–Wolfe weight updates,
vertex Frank–Wolfe gap bridged to `TauCeti.frankWolfeGap`, extremal BPCG triples `(a, s, w)`,
exact-line-search BPCG step relation `PaperLib.Optimization.IsBPCGStepOn`, localized
coordinate-free `L`-Lipschitz gradient predicate `PaperLib.Optimization.HasLipschitzGradOn`, and
conic Carathéodory directional scaling on finite vertex sets.

## Main definitions

* `PaperLib.Optimization.VertexDecomposition`, `PaperLib.Optimization.VertexDecomposition.point`,
  `PaperLib.Optimization.VertexDecomposition.support`,
  `PaperLib.Optimization.VertexDecomposition.singleton`,
  `PaperLib.Optimization.VertexDecomposition.pairwiseUpdate`,
  `PaperLib.Optimization.VertexDecomposition.fwUpdate`: explicit convex vertex decompositions on
  `V : Finset E` with active support and pairwise / Frank–Wolfe update combinators.
* `PaperLib.Optimization.bpcgGap`, `PaperLib.Optimization.IsBPCGTriple`,
  `PaperLib.Optimization.bpcgDir`, `PaperLib.Optimization.IsBPCGStepOn`,
  `PaperLib.Optimization.HasLipschitzGradOn`: vertex Frank–Wolfe gap, extremal BPCG vertex triples
  `(a, s, w)`, BPCG search directions, exact-line-search BPCG steps on arbitrary domains
  `D : Set E`, and localized `L`-Lipschitz gradients on subsets `C₀ : Set E`.

## Main results

* `PaperLib.Optimization.isConvexPolyhedron_convexHull_finset`: every finite convex hull
  `convexHull ℝ (V : Set E)` in a finite-dimensional real inner product space is a
  `TauCeti.IsConvexPolyhedron`.
* `PaperLib.Optimization.bpcgGap_eq_frankWolfeGap`: equivalence between the vertex Frank–Wolfe gap
  `bpcgGap` and `TauCeti.frankWolfeGap` on `convexHull ℝ (V : Set E)`.
* `PaperLib.Optimization.exists_isBPCGStepOn_of_isClosed_sublevel` and
  `PaperLib.Optimization.exists_isBPCGStepOn_of_convexHull_subset`: existence of exact-line-search
  BPCG steps on closed sublevel sets and convex-hull supersets.
* `PaperLib.Optimization.exists_bpcg_directional_scaling`: polyhedral directional scaling
  inequality `δ * ⟪g, d.point - y⟫ ≤ ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫` proved via
  Carathéodory conic support reduction.

## References

* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly **3** (1956), no. 1–2, 95–110, `doi:10.1002/nav.3800030109`.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series, Princeton University Press,
  1970, `doi:10.1515/9781400873173`.
* A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, Society for
  Industrial and Applied Mathematics, 2017, `doi:10.1137/1.9781611974997`.
* Y. Nesterov, *Lectures on Convex Optimization*, Springer Optimization and Its Applications,
  Springer, 2018, `doi:10.1007/978-3-319-91578-4`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped RealInnerProductSpace Topology Pointwise

namespace PaperLib.Optimization

/-! ### 1. Polyhedrality of Finite Convex Hulls -/

section PolytopePolyhedron

/-- **Minkowski–Weyl polyhedrality of finite convex hulls.** In any finite-dimensional real inner
product space `E`, the convex hull `convexHull ℝ (V : Set E)` of a finite vertex set `V : Finset E`
is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_convexHull_finset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Finset E) :
    TauCeti.IsConvexPolyhedron (convexHull ℝ (V : Set E)) := by
  classical
  let s : Finset (E × ℝ) := V.image (fun v ↦ (v, (1 : ℝ)))
  have hs_nonneg : ∀ z ∈ s, (0 : ℝ) ≤ z.2 := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact zero_le_one
  have hzero : Finset.zeroSliceGenerators s = ∅ := by
    ext x
    simp only [Finset.mem_zeroSliceGenerators, Finset.notMem_empty, iff_false, not_exists]
    rintro p ⟨hp, hp0, _⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    norm_num at hp0
  have hpos : Finset.positiveSliceGenerators s = V := by
    ext x
    simp only [Finset.mem_positiveSliceGenerators, s, Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨v, hv, rfl⟩, _, hx⟩
      simp only [inv_one, one_smul] at hx
      rwa [← hx]
    · intro hx
      exact ⟨(x, 1), ⟨x, hx, rfl⟩, zero_lt_one, by simp⟩
  have hslice : {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (s : Set (E × ℝ))} =
      convexHull ℝ (V : Set E) := by
    rw [Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg, hpos, hzero]
    simp
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (s : Set (E × ℝ))
  have hCfg : C.FG := ⟨s, rfl⟩
  have hdual : C.DualFG (LinearMap.id : Module.Dual ℝ (E × ℝ) →ₗ[ℝ] Module.Dual ℝ (E × ℝ)) :=
    hCfg.cone_dualFG
  obtain ⟨t, ht⟩ := hdual
  let a : t → E := fun i ↦
    (InnerProductSpace.toDual ℝ E).symm
      (LinearMap.toContinuousLinearMap (-i.1.comp (LinearMap.inl ℝ E ℝ)))
  let b : t → ℝ := fun i ↦ i.1 (0, 1)
  have heq : convexHull ℝ (V : Set E) = {x : E | ∀ i : t, ⟪a i, x⟫ ≤ b i} := by
    rw [← hslice]
    ext x
    change (x, (1 : ℝ)) ∈ C ↔ ∀ i : t, ⟪a i, x⟫ ≤ b i
    rw [← ht]
    simp only [PointedCone.mem_dual, SetLike.mem_coe, LinearMap.id_apply]
    refine ⟨fun h i ↦ ?_, fun h f hf ↦ ?_⟩
    · have hi : 0 ≤ i.1 (x, 1) := h i.2
      have hdecomp : i.1 (x, 1) = i.1 (x, 0) + i.1 (0, 1) := by
        rw [← map_add]; simp
      have ha : ⟪a i, x⟫ = -i.1 (x, 0) := by
        simp [a]
      linarith
    · have hi := h ⟨f, hf⟩
      have hdecomp : f (x, 1) = f (x, 0) + f (0, 1) := by
        rw [← map_add]; simp
      have ha : ⟪a ⟨f, hf⟩, x⟫ = -f (x, 0) := by
        simp [a]
      linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_halfspaceInter a b

end PolytopePolyhedron

/-! ### 2. Active-Set Vertex Decompositions, Gap, and BPCG Steps -/

section VertexDecompositions

section General

section PureType

variable {E : Type*}

/-- Convex vertex decomposition on a finite vertex set `V : Finset E`: a nonnegative weight
function `weight : E → ℝ` vanishing outside `V` and summing to `1` over `V`. -/
@[ext]
structure VertexDecomposition (V : Finset E) where
  /-- Vertex weights `λ : E → ℝ`. -/
  weight : E → ℝ
  /-- Nonnegativity of all vertex weights. -/
  nonneg : ∀ v : E, 0 ≤ weight v
  /-- Weights vanish outside `V`. -/
  support_subset : ∀ v : E, v ∉ V → weight v = 0
  /-- Total weight over `V` equals `1`. -/
  sum_eq_one : ∑ v ∈ V, weight v = 1

namespace VertexDecomposition

/-- Active vertex support `{v ∈ V | 0 < d.weight v}` of a vertex decomposition `d`. -/
def support {V : Finset E} (d : VertexDecomposition V) : Finset E := by
  classical
  exact V.filter fun v ↦ 0 < d.weight v

/-- Definitional unfolding of `PaperLib.Optimization.VertexDecomposition.support`. -/
theorem support_def {V : Finset E} (d : VertexDecomposition V) :
    d.support = @Finset.filter E (fun v ↦ 0 < d.weight v) (Classical.decPred _) V := by rfl

/-- Membership characterization for `PaperLib.Optimization.VertexDecomposition.support`. -/
@[simp, grind =]
theorem mem_support_iff {V : Finset E} {d : VertexDecomposition V} {v : E} :
    v ∈ d.support ↔ v ∈ V ∧ 0 < d.weight v := by
  classical
  simp [support]

/-- Active support elements lie in `V`. -/
theorem support_subset_vertices {V : Finset E} (d : VertexDecomposition V) :
    d.support ⊆ V := fun _ hv ↦ (mem_support_iff.mp hv).1

/-- Every vertex decomposition has nonempty active support. -/
theorem support_nonempty {V : Finset E} (d : VertexDecomposition V) : d.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ v ∈ V, d.weight v = 0 := fun v hv ↦ by
    have hnot : ¬ 0 < d.weight v := fun hpos ↦ by
      have : v ∈ d.support := mem_support_iff.mpr ⟨hv, hpos⟩
      simp [h] at this
    exact le_antisymm (not_lt.mp hnot) (d.nonneg v)
  have hsum : ∑ v ∈ V, d.weight v = 0 := Finset.sum_eq_zero hzero
  linarith [d.sum_eq_one]

/-- Every vertex decomposition has active support cardinality at least `1`. -/
theorem one_le_card_support {V : Finset E} (d : VertexDecomposition V) : 1 ≤ d.support.card :=
  Finset.card_pos.mpr d.support_nonempty

/-- Inhabiting any `VertexDecomposition V` implies `V` is nonempty. -/
theorem nonempty_vertices {V : Finset E} (d : VertexDecomposition V) : V.Nonempty :=
  let ⟨v, hv⟩ := d.support_nonempty
  ⟨v, (mem_support_iff.mp hv).1⟩

/-- The weights of a vertex decomposition sum to `1` over its active support `d.support`. -/
theorem sum_support_eq_one {V : Finset E} (d : VertexDecomposition V) :
    ∑ v ∈ d.support, d.weight v = 1 := by
  rw [← d.sum_eq_one]
  refine Finset.sum_subset d.support_subset_vertices fun v hv hns ↦ ?_
  have hnot : ¬ 0 < d.weight v := fun hpos ↦ hns (mem_support_iff.mpr ⟨hv, hpos⟩)
  exact le_antisymm (not_lt.mp hnot) (d.nonneg v)

/-- Singleton vertex decomposition at a vertex `v₀ ∈ V`. -/
def singleton {V : Finset E} {v₀ : E} (hv₀ : v₀ ∈ V) : VertexDecomposition V where
  weight := by classical exact fun v ↦ if v = v₀ then 1 else 0
  nonneg v := by classical split_ifs <;> norm_num
  support_subset v hv := by
    classical
    split_ifs with h
    · exact absurd (h ▸ hv₀) hv
    · rfl
  sum_eq_one := by classical simp [hv₀]

/-- Weight evaluation for `VertexDecomposition.singleton`. -/
@[simp, grind =]
theorem singleton_weight_apply {V : Finset E} {v₀ : E} (hv₀ : v₀ ∈ V) (v : E) :
    (singleton hv₀).weight v = by classical exact if v = v₀ then 1 else 0 := by rfl

/-- Active support of a singleton decomposition is `{v₀}`. -/
@[simp, grind =]
theorem support_singleton {V : Finset E} {v₀ : E} (hv₀ : v₀ ∈ V) :
    (singleton hv₀).support = {v₀} := by
  classical
  ext v
  simp only [mem_support_iff, singleton_weight_apply, Finset.mem_singleton]
  by_cases hv : v = v₀
  · subst hv; simp [hv₀]
  · simp [hv]

/-- Pairwise weight update `λ' = λ - γ (e_a - e_s)` along away vertex `a ∈ d.support` and
local Frank–Wolfe vertex `s ∈ d.support` with step size `γ ∈ [0, d.weight a]`. -/
def pairwiseUpdate {V : Finset E} (d : VertexDecomposition V) {a s : E}
    (ha : a ∈ d.support) (hs : s ∈ d.support) {γ : ℝ} (hγ : γ ∈ Icc 0 (d.weight a)) :
    VertexDecomposition V where
  weight := by
    classical
    exact fun v ↦ d.weight v - (if v = a then γ else 0) + (if v = s then γ else 0)
  nonneg v := by
    classical
    by_cases hva : v = a <;> by_cases hvs : v = s
    · subst hva; subst hvs; simp [d.nonneg v]
    · subst hva; simp [hvs, hγ.2]
    · subst hvs; simp [hva, add_nonneg (d.nonneg v) hγ.1]
    · simp [hva, hvs, d.nonneg v]
  support_subset v hv := by
    classical
    have haV : a ∈ V := (mem_support_iff.mp ha).1
    have hsV : s ∈ V := (mem_support_iff.mp hs).1
    have hva : v ≠ a := fun h ↦ hv (h ▸ haV)
    have hvs : v ≠ s := fun h ↦ hv (h ▸ hsV)
    simp [hva, hvs, d.support_subset v hv]
  sum_eq_one := by
    classical
    have haV : a ∈ V := (mem_support_iff.mp ha).1
    have hsV : s ∈ V := (mem_support_iff.mp hs).1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', haV, hsV,
      ↓reduceIte, d.sum_eq_one]
    ring

/-- Weight formula for `VertexDecomposition.pairwiseUpdate`. -/
@[simp, grind =]
theorem pairwiseUpdate_weight_apply {V : Finset E} (d : VertexDecomposition V) {a s : E}
    (ha : a ∈ d.support) (hs : s ∈ d.support) {γ : ℝ} (hγ : γ ∈ Icc 0 (d.weight a)) (v : E) :
    (d.pairwiseUpdate ha hs hγ).weight v =
      d.weight v - (by classical exact if v = a then γ else 0) +
        (by classical exact if v = s then γ else 0) := by
  classical
  rfl

/-- Pairwise updates never enlarge the active support:
`(d.pairwiseUpdate ha hs hγ).support ⊆ d.support`. -/
theorem support_pairwiseUpdate_subset {V : Finset E} (d : VertexDecomposition V) {a s : E}
    (ha : a ∈ d.support) (hs : s ∈ d.support) {γ : ℝ} (hγ : γ ∈ Icc 0 (d.weight a)) :
    (d.pairwiseUpdate ha hs hγ).support ⊆ d.support := by
  classical
  intro v hv
  rw [mem_support_iff] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have hwt := hv.2
  rw [pairwiseUpdate_weight_apply] at hwt
  by_contra hle
  push Not at hle
  have hw0 : d.weight v = 0 := le_antisymm hle (d.nonneg v)
  have hvs : v ≠ s := fun h ↦ absurd (h ▸ (mem_support_iff.mp hs).2) hle.not_gt
  have hva : v ≠ a := fun h ↦ absurd (h ▸ (mem_support_iff.mp ha).2) hle.not_gt
  simp [hw0, hva, hvs] at hwt

/-- Pairwise drop step: when `a ≠ s` and `γ = d.weight a`, `a` leaves the active support, so
`(d.pairwiseUpdate ha hs hγ).support ⊆ d.support.erase a`. -/
theorem support_pairwiseUpdate_drop_subset {V : Finset E} (d : VertexDecomposition V) {a s : E}
    (ha : a ∈ d.support) (hs : s ∈ d.support) {γ : ℝ} (hγ : γ ∈ Icc 0 (d.weight a))
    (hne : a ≠ s) (hdrop : γ = d.weight a) :
    ∀ v ∈ (d.pairwiseUpdate ha hs hγ).support, v ∈ d.support ∧ v ≠ a := by
  intro v hv
  refine ⟨d.support_pairwiseUpdate_subset ha hs hγ hv, ?_⟩
  rintro rfl
  have hwt := (mem_support_iff.mp hv).2
  rw [pairwiseUpdate_weight_apply] at hwt
  classical
  simp only [↓reduceIte, hne, hdrop] at hwt
  linarith

/-- Cardinality decrease on a pairwise drop step:
`(d.pairwiseUpdate ha hs hγ).support.card + 1 ≤ d.support.card`. -/
theorem card_support_pairwiseUpdate_drop {V : Finset E} (d : VertexDecomposition V) {a s : E}
    (ha : a ∈ d.support) (hs : s ∈ d.support) {γ : ℝ} (hγ : γ ∈ Icc 0 (d.weight a))
    (hne : a ≠ s) (hdrop : γ = d.weight a) :
    (d.pairwiseUpdate ha hs hγ).support.card + 1 ≤ d.support.card := by
  classical
  have hsub : (d.pairwiseUpdate ha hs hγ).support ⊆ d.support.erase a := fun v hv ↦
    Finset.mem_erase.mpr
      ⟨(d.support_pairwiseUpdate_drop_subset ha hs hγ hne hdrop v hv).2,
       (d.support_pairwiseUpdate_drop_subset ha hs hγ hne hdrop v hv).1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ha] at hcard
  have hpos : 1 ≤ d.support.card := d.one_le_card_support
  omega

/-- Frank–Wolfe weight update `λ' = (1 - γ) • λ + γ • e_w` toward a vertex `w ∈ V` with step size
`γ ∈ [0, 1]`. -/
def fwUpdate {V : Finset E} (d : VertexDecomposition V) {w : E} (hw : w ∈ V)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) : VertexDecomposition V where
  weight := by
    classical
    exact fun v ↦ (1 - γ) * d.weight v + (if v = w then γ else 0)
  nonneg v := by
    classical
    have h1 : 0 ≤ (1 - γ) * d.weight v := mul_nonneg (sub_nonneg.mpr hγ.2) (d.nonneg v)
    split_ifs
    · exact add_nonneg h1 hγ.1
    · linarith
  support_subset v hv := by
    classical
    have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
    simp [hvw, d.support_subset v hv]
  sum_eq_one := by
    classical
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, d.sum_eq_one, mul_one,
      Finset.sum_ite_eq', hw, ↓reduceIte]
    ring

/-- Weight formula for `VertexDecomposition.fwUpdate`. -/
@[simp, grind =]
theorem fwUpdate_weight_apply {V : Finset E} (d : VertexDecomposition V) {w : E} (hw : w ∈ V)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (v : E) :
    (d.fwUpdate hw hγ).weight v =
      (1 - γ) * d.weight v + (by classical exact if v = w then γ else 0) := by
  classical
  rfl

/-- A Frank–Wolfe update inserts at most one vertex into the active support: every `v` in
`(d.fwUpdate hw hγ).support` either equals `w` or lies in `d.support`. -/
theorem mem_support_fwUpdate_or {V : Finset E} (d : VertexDecomposition V) {w : E} (hw : w ∈ V)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {v : E} (hv : v ∈ (d.fwUpdate hw hγ).support) :
    v = w ∨ v ∈ d.support := by
  classical
  rw [mem_support_iff] at hv
  have hwt := hv.2
  rw [fwUpdate_weight_apply] at hwt
  by_cases hvw : v = w
  · exact Or.inl hvw
  · refine Or.inr (mem_support_iff.mpr ⟨hv.1, ?_⟩)
    simp only [hvw, ↓reduceIte, add_zero] at hwt
    exact pos_of_mul_pos_right hwt (sub_nonneg.mpr hγ.2)

/-- Cardinality bound for a Frank–Wolfe update:
`(d.fwUpdate hw hγ).support.card ≤ d.support.card + 1`. -/
theorem card_support_fwUpdate_le {V : Finset E} (d : VertexDecomposition V) {w : E} (hw : w ∈ V)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    (d.fwUpdate hw hγ).support.card ≤ d.support.card + 1 := by
  classical
  have hsub : (d.fwUpdate hw hγ).support ⊆ insert w d.support := fun v hv ↦ by
    rcases d.mem_support_fwUpdate_or hw hγ hv with rfl | hmem
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hmem
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Full step (`γ = 1`) Frank–Wolfe update reduces to `singleton hw`. -/
theorem fwUpdate_one {V : Finset E} (d : VertexDecomposition V) {w : E} (hw : w ∈ V) :
    d.fwUpdate hw (right_mem_Icc.mpr zero_le_one) = singleton hw := by
  classical
  ext v
  simp only [fwUpdate_weight_apply, sub_self, zero_mul, zero_add, singleton_weight_apply]

end VertexDecomposition

end PureType

section ModuleBPCG

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace VertexDecomposition

/-- Barycenter `∑ v ∈ V, d.weight v • v` represented by a vertex decomposition `d`. -/
def point {V : Finset E} (d : VertexDecomposition V) : E :=
  ∑ v ∈ V, d.weight v • v

/-- Definitional unfolding of `PaperLib.Optimization.VertexDecomposition.point`. -/
theorem point_def {V : Finset E} (d : VertexDecomposition V) :
    d.point = ∑ v ∈ V, d.weight v • v := by rfl

/-- `d.point` equals the sum over the active support `d.support`. -/
theorem point_eq_sum_support {V : Finset E} (d : VertexDecomposition V) :
    d.point = ∑ v ∈ d.support, d.weight v • v := by
  rw [point_def]
  refine (Finset.sum_subset d.support_subset_vertices fun v hv hns ↦ ?_).symm
  have hnot : ¬ 0 < d.weight v := fun hpos ↦ hns (mem_support_iff.mpr ⟨hv, hpos⟩)
  have hw0 : d.weight v = 0 := le_antisymm (not_lt.mp hnot) (d.nonneg v)
  simp [hw0]

/-- Every represented point `d.point` lies in `convexHull ℝ (d.support : Set E)`. -/
theorem point_mem_convexHull_support {V : Finset E} (d : VertexDecomposition V) :
    d.point ∈ convexHull ℝ (d.support : Set E) := by
  rw [point_eq_sum_support, Finset.mem_convexHull']
  exact ⟨d.weight, fun v _ ↦ d.nonneg v, d.sum_support_eq_one, rfl⟩

/-- Every represented point `d.point` lies in `convexHull ℝ (V : Set E)`. -/
theorem point_mem_convexHull {V : Finset E} (d : VertexDecomposition V) :
    d.point ∈ convexHull ℝ (V : Set E) :=
  convexHull_mono (Finset.coe_subset.mpr d.support_subset_vertices)
    d.point_mem_convexHull_support

/-- Represented point of a singleton decomposition is the vertex itself. -/
@[simp, grind =]
theorem point_singleton {V : Finset E} {v₀ : E} (hv₀ : v₀ ∈ V) :
    (singleton hv₀).point = v₀ := by
  classical
  simp [point_def, singleton_weight_apply, hv₀]

/-- Represented point identity for `VertexDecomposition.pairwiseUpdate`:
`(d.pairwiseUpdate ha hs hγ).point = d.point - γ • (a - s)`. -/
@[simp, grind =]
theorem point_pairwiseUpdate {V : Finset E} (d : VertexDecomposition V) {a s : E}
    (ha : a ∈ d.support) (hs : s ∈ d.support) {γ : ℝ} (hγ : γ ∈ Icc 0 (d.weight a)) :
    (d.pairwiseUpdate ha hs hγ).point = d.point - γ • (a - s) := by
  classical
  have haV : a ∈ V := (mem_support_iff.mp ha).1
  have hsV : s ∈ V := (mem_support_iff.mp hs).1
  simp only [point_def, pairwiseUpdate_weight_apply, sub_smul, add_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    haV, hsV, ↓reduceIte, smul_sub]
  abel

/-- Represented point identity for `VertexDecomposition.fwUpdate`:
`(d.fwUpdate hw hγ).point = d.point - γ • (d.point - w)`. -/
@[simp, grind =]
theorem point_fwUpdate {V : Finset E} (d : VertexDecomposition V) {w : E} (hw : w ∈ V)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    (d.fwUpdate hw hγ).point = d.point - γ • (d.point - w) := by
  classical
  simp only [point_def, fwUpdate_weight_apply, add_smul, mul_smul, ← Finset.smul_sum,
    ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hw, ↓reduceIte]
  rw [sub_smul, one_smul, smul_sub]
  abel

end VertexDecomposition

end ModuleBPCG

end General

section InnerProductBPCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vertex Frank–Wolfe duality gap `sSup ((fun v ↦ ⟪g, x - v⟫) '' (V : Set E))` (zero if `V` is
empty). -/
def bpcgGap (V : Finset E) (g x : E) : ℝ :=
  sSup ((fun v ↦ ⟪g, x - v⟫) '' (V : Set E))

/-- Definitional unfolding of `PaperLib.Optimization.bpcgGap`. -/
theorem bpcgGap_def (V : Finset E) (g x : E) :
    bpcgGap V g x = sSup ((fun v ↦ ⟪g, x - v⟫) '' (V : Set E)) := by rfl

/-- Characterization of `PaperLib.Optimization.bpcgGap` on a nonempty vertex set `V`. -/
theorem bpcgGap_eq_sup' {V : Finset E} (hV : V.Nonempty) (g x : E) :
    bpcgGap V g x = V.sup' hV (fun v ↦ ⟪g, x - v⟫) := by
  rw [bpcgGap_def, Finset.sup'_eq_csSup_image]

/-- An *extremal BPCG vertex triple* `(a, s, w)` for decomposition `d : VertexDecomposition V` and
gradient vector `g : E`:
* `a ∈ d.support` maximizes `⟪g, v⟫` over `d.support` (away vertex);
* `s ∈ d.support` minimizes `⟪g, v⟫` over `d.support` (local Frank–Wolfe vertex);
* `w ∈ V` minimizes `⟪g, v⟫` over `V` (global linear-minimization vertex). -/
structure IsBPCGTriple {V : Finset E} (d : VertexDecomposition V) (g : E)
    (a s w : E) : Prop where
  /-- Away vertex belongs to `d.support`. -/
  away_mem : a ∈ d.support
  /-- Away vertex maximizes `⟪g, ·⟫` over `d.support`. -/
  away_max : ∀ v ∈ d.support, ⟪g, v⟫ ≤ ⟪g, a⟫
  /-- Local FW vertex belongs to `d.support`. -/
  local_mem : s ∈ d.support
  /-- Local FW vertex minimizes `⟪g, ·⟫` over `d.support`. -/
  local_min : ∀ v ∈ d.support, ⟪g, s⟫ ≤ ⟪g, v⟫
  /-- Global LMO vertex belongs to `V`. -/
  lmo_mem : w ∈ V
  /-- Global LMO vertex minimizes `⟪g, ·⟫` over `V`. -/
  lmo_min : ∀ v ∈ V, ⟪g, w⟫ ≤ ⟪g, v⟫

/-- Every vertex decomposition `d` and gradient vector `g` admit an extremal BPCG vertex triple
`(a, s, w)`. -/
theorem VertexDecomposition.exists_isBPCGTriple {V : Finset E} (d : VertexDecomposition V)
    (g : E) : ∃ a s w : E, IsBPCGTriple d g a s w := by
  obtain ⟨a, ha_mem, ha_max⟩ := d.support.exists_max_image (fun v ↦ ⟪g, v⟫) d.support_nonempty
  obtain ⟨s, hs_mem, hs_min⟩ := d.support.exists_min_image (fun v ↦ ⟪g, v⟫) d.support_nonempty
  obtain ⟨w, hw_mem, hw_min⟩ := V.exists_min_image (fun v ↦ ⟪g, v⟫) d.nonempty_vertices
  exact ⟨a, s, w, ha_mem, ha_max, hs_mem, hs_min, hw_mem, hw_min⟩

/-- BPCG search direction associated to `(d, g)` and extremal triple `(a, s, w)`:
pairwise direction `a - s` when `⟪g, d.point - w⟫ ≤ ⟪g, a - s⟫`, and global Frank–Wolfe
direction `d.point - w` otherwise. -/
def bpcgDir {V : Finset E} (d : VertexDecomposition V) (g a s w : E) : E :=
  if ⟪g, d.point - w⟫ ≤ ⟪g, a - s⟫ then a - s else d.point - w

/-- Definitional unfolding of `PaperLib.Optimization.bpcgDir`. -/
theorem bpcgDir_def {V : Finset E} (d : VertexDecomposition V) (g a s w : E) :
    bpcgDir d g a s w = if ⟪g, d.point - w⟫ ≤ ⟪g, a - s⟫ then a - s else d.point - w := by rfl

namespace IsBPCGTriple

/-- Local Frank–Wolfe vertex inner product lower-bounds the barycenter inner product:
`⟪g, s⟫ ≤ ⟪g, d.point⟫`. -/
theorem inner_local_le_point {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) : ⟪g, s⟫ ≤ ⟪g, d.point⟫ := by
  rw [d.point_eq_sum_support, inner_sum]
  calc ⟪g, s⟫ = ∑ _v ∈ d.support, d.weight _v * ⟪g, s⟫ := by
        rw [← Finset.sum_mul, d.sum_support_eq_one, one_mul]
    _ ≤ ∑ v ∈ d.support, d.weight v * ⟪g, v⟫ :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (h.local_min v hv) (d.nonneg v)
    _ = ∑ v ∈ d.support, ⟪g, d.weight v • v⟫ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [real_inner_smul_right]

/-- Away vertex inner product upper-bounds the barycenter inner product:
`⟪g, d.point⟫ ≤ ⟪g, a⟫`. -/
theorem inner_point_le_away {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) : ⟪g, d.point⟫ ≤ ⟪g, a⟫ := by
  rw [d.point_eq_sum_support, inner_sum]
  calc ∑ v ∈ d.support, ⟪g, d.weight v • v⟫
      = ∑ v ∈ d.support, d.weight v * ⟪g, v⟫ :=
        Finset.sum_congr rfl fun v _ ↦ real_inner_smul_right _ _ _
    _ ≤ ∑ _v ∈ d.support, d.weight _v * ⟪g, a⟫ :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (h.away_max v hv) (d.nonneg v)
    _ = ⟪g, a⟫ := by rw [← Finset.sum_mul, d.sum_support_eq_one, one_mul]

/-- The local pairwise directional slope is nonnegative: `0 ≤ ⟪g, a - s⟫`. -/
theorem inner_away_sub_local_nonneg {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) : 0 ≤ ⟪g, a - s⟫ := by
  rw [inner_sub_right]
  linarith [h.local_min a h.away_mem]

/-- The global Frank–Wolfe directional slope is nonnegative: `0 ≤ ⟪g, d.point - w⟫`. -/
theorem inner_point_sub_lmo_nonneg {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) : 0 ≤ ⟪g, d.point - w⟫ := by
  rw [d.point_eq_sum_support, inner_sub_right, inner_sum]
  have hw : ⟪g, w⟫ ≤ ∑ v ∈ d.support, d.weight v * ⟪g, v⟫ := by
    calc ⟪g, w⟫ = ∑ _v ∈ d.support, d.weight _v * ⟪g, w⟫ := by
          rw [← Finset.sum_mul, d.sum_support_eq_one, one_mul]
      _ ≤ ∑ v ∈ d.support, d.weight v * ⟪g, v⟫ :=
          Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (h.lmo_min v (d.support_subset_vertices hv)) (d.nonneg v)
  have hsum : ∑ v ∈ d.support, ⟪g, d.weight v • v⟫ = ∑ v ∈ d.support, d.weight v * ⟪g, v⟫ :=
    Finset.sum_congr rfl fun v _ ↦ real_inner_smul_right _ _ _
  linarith

/-- Directional slope identity `⟪g, bpcgDir d g a s w⟫ = max ⟪g, a - s⟫ ⟪g, d.point - w⟫`. -/
theorem inner_bpcgDir_eq_max {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (_h : IsBPCGTriple d g a s w) :
    ⟪g, bpcgDir d g a s w⟫ = max ⟪g, a - s⟫ ⟪g, d.point - w⟫ := by
  rw [bpcgDir_def]
  split_ifs with hle
  · exact (max_eq_left hle).symm
  · exact (max_eq_right (not_le.mp hle).le).symm

/-- Nonnegativity of the BPCG directional slope: `0 ≤ ⟪g, bpcgDir d g a s w⟫`. -/
theorem inner_bpcgDir_nonneg {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) : 0 ≤ ⟪g, bpcgDir d g a s w⟫ := by
  rw [h.inner_bpcgDir_eq_max]
  exact le_max_of_le_left h.inner_away_sub_local_nonneg

/-- Norm diameter bound for the BPCG search direction: if `‖u - v‖ ≤ D` for all `u, v ∈ V`,
then `‖bpcgDir d g a s w‖ ≤ D`. -/
theorem norm_bpcgDir_le {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) {D : ℝ} (hD : ∀ u ∈ V, ∀ v ∈ V, ‖u - v‖ ≤ D) :
    ‖bpcgDir d g a s w‖ ≤ D := by
  rw [bpcgDir_def]
  split_ifs
  · exact hD a (d.support_subset_vertices h.away_mem) s (d.support_subset_vertices h.local_mem)
  · have hsub : d.point - w = ∑ v ∈ d.support, d.weight v • (v - w) := by
      rw [d.point_eq_sum_support]
      calc (∑ v ∈ d.support, d.weight v • v) - w
          = (∑ v ∈ d.support, d.weight v • v) - (∑ v ∈ d.support, d.weight v) • w := by
            rw [d.sum_support_eq_one, one_smul]
        _ = ∑ v ∈ d.support, (d.weight v • v - d.weight v • w) := by
            rw [Finset.sum_smul, Finset.sum_sub_distrib]
        _ = ∑ v ∈ d.support, d.weight v • (v - w) :=
            Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
    rw [hsub]
    calc ‖∑ v ∈ d.support, d.weight v • (v - w)‖
        ≤ ∑ v ∈ d.support, ‖d.weight v • (v - w)‖ := norm_sum_le _ _
      _ = ∑ v ∈ d.support, d.weight v * ‖v - w‖ := Finset.sum_congr rfl fun v _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (d.nonneg v)]
      _ ≤ ∑ v ∈ d.support, d.weight v * D := Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (hD v (d.support_subset_vertices hv) w h.lmo_mem) (d.nonneg v)
      _ = D := by rw [← Finset.sum_mul, d.sum_support_eq_one, one_mul]

/-- The vertex Frank–Wolfe gap equals `⟪g, d.point - w⟫` for any global LMO vertex `w`. -/
theorem bpcgGap_eq_inner_sub {V : Finset E} {d : VertexDecomposition V} {g a s w : E}
    (h : IsBPCGTriple d g a s w) : bpcgGap V g d.point = ⟪g, d.point - w⟫ := by
  have hne : ((fun v ↦ ⟪g, d.point - v⟫) '' (V : Set E)).Nonempty :=
    ⟨⟪g, d.point - w⟫, w, h.lmo_mem, rfl⟩
  have hbdd : BddAbove ((fun v ↦ ⟪g, d.point - v⟫) '' (V : Set E)) :=
    (V.finite_toSet.image _).bddAbove
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨w, h.lmo_mem, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  change ⟪g, d.point - v⟫ ≤ ⟪g, d.point - w⟫
  rw [inner_sub_right, inner_sub_right]
  linarith [h.lmo_min v hv]

end IsBPCGTriple

/-- Standalone characterization of `bpcgGap V g x` at an arbitrary point `x` and LMO vertex `w`. -/
theorem bpcgGap_eq_inner_sub {V : Finset E} {g x w : E} (hw : w ∈ V)
    (hw_min : ∀ v ∈ V, ⟪g, w⟫ ≤ ⟪g, v⟫) :
    bpcgGap V g x = ⟪g, x - w⟫ := by
  have hne : ((fun v ↦ ⟪g, x - v⟫) '' (V : Set E)).Nonempty := ⟨⟪g, x - w⟫, w, hw, rfl⟩
  have hbdd : BddAbove ((fun v ↦ ⟪g, x - v⟫) '' (V : Set E)) :=
    (V.finite_toSet.image _).bddAbove
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨w, hw, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  change ⟪g, x - v⟫ ≤ ⟪g, x - w⟫
  rw [inner_sub_right, inner_sub_right]
  linarith [hw_min v hv]

/-- Bridge to `TauCeti.frankWolfeGap`: for any nonempty finite vertex set `V : Finset E`, the
vertex Frank–Wolfe gap `bpcgGap V g x` equals `TauCeti.frankWolfeGap (convexHull ℝ (V : Set E))
(fun _ ↦ (innerSL ℝ g).toLinearMap) x`. -/
theorem bpcgGap_eq_frankWolfeGap {V : Finset E} (hV : V.Nonempty) (g x : E) :
    bpcgGap V g x =
      TauCeti.frankWolfeGap (convexHull ℝ (V : Set E)) (fun _ ↦ (innerSL ℝ g).toLinearMap) x := by
  obtain ⟨w, hw, hw_min⟩ := V.exists_min_image (fun v ↦ ⟪g, v⟫) hV
  let df : E → E →ₗ[ℝ] ℝ := fun _ ↦ (innerSL ℝ g).toLinearMap
  have hbdd : BddAbove ((fun z ↦ df x (x - z)) '' convexHull ℝ (V : Set E)) :=
    TauCeti.bddAbove_frankWolfe_image_of_isBounded_clm
      (V.finite_toSet.isCompact_convexHull ℝ).isBounded (innerSL ℝ g) x
  have hgap_ge : ⟪g, x - w⟫ ≤ TauCeti.frankWolfeGap (convexHull ℝ (V : Set E)) df x := by
    simpa [df] using TauCeti.le_frankWolfeGap hbdd (subset_convexHull ℝ (V : Set E) hw)
  have hgap_le : TauCeti.frankWolfeGap (convexHull ℝ (V : Set E)) df x ≤ ⟪g, x - w⟫ := by
    rw [TauCeti.frankWolfeGap_le_iff ⟨w, subset_convexHull ℝ (V : Set E) hw⟩ hbdd]
    intro z hz
    rw [Finset.mem_convexHull'] at hz
    obtain ⟨μ, hμ0, hμ1, rfl⟩ := hz
    simp only [df, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    calc ⟪g, x - ∑ v ∈ V, μ v • v⟫
        = ∑ v ∈ V, μ v * ⟪g, x - v⟫ := by
          rw [show x - ∑ v ∈ V, μ v • v = ∑ v ∈ V, μ v • (x - v) by
            calc x - ∑ v ∈ V, μ v • v
                = (∑ v ∈ V, μ v) • x - ∑ v ∈ V, μ v • v := by rw [hμ1, one_smul]
              _ = ∑ v ∈ V, (μ v • x - μ v • v) := by
                  rw [Finset.sum_smul, Finset.sum_sub_distrib]
              _ = ∑ v ∈ V, μ v • (x - v) := Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm]
          rw [inner_sum]
          exact Finset.sum_congr rfl fun v _ ↦ real_inner_smul_right _ _ _
      _ ≤ ∑ v ∈ V, μ v * ⟪g, x - w⟫ := Finset.sum_le_sum fun v hv ↦ by
          have hle : ⟪g, x - v⟫ ≤ ⟪g, x - w⟫ := by
            rw [inner_sub_right, inner_sub_right]
            linarith [hw_min v hv]
          exact mul_le_mul_of_nonneg_left hle (hμ0 v hv)
      _ = ⟪g, x - w⟫ := by rw [← Finset.sum_mul, hμ1, one_mul]
  rw [bpcgGap_eq_inner_sub hw hw_min]
  exact le_antisymm hgap_ge hgap_le

/-- Exact-line-search Blended Pairwise Conditional Gradient (BPCG) transition relation on domain
`D : Set E` for objective `f : E → ℝ` and gradient map `grad : E → E`: from decomposition `d`
with `d.point ∈ D`, `d'` is obtained by selecting an extremal BPCG vertex triple `(a, s, w)` for
`(d, grad d.point)` and minimizing `β ↦ f (d.point - β • dir)` over feasible step sizes `β ∈ [0,
γ_max]` with `d.point - β • dir ∈ D`, using `d.pairwiseUpdate` when `⟪g, x - w⟫ ≤ ⟪g, a - s⟫` and
`d.fwUpdate` otherwise. -/
def IsBPCGStepOn {V : Finset E} (D : Set E) (f : E → ℝ) (grad : E → E)
    (d d' : VertexDecomposition V) : Prop :=
  d.point ∈ D ∧ d'.point ∈ D ∧
    ∃ a s w : E, IsBPCGTriple d (grad d.point) a s w ∧
      ∃ ha : a ∈ d.support, ∃ hs : s ∈ d.support, ∃ hw : w ∈ V,
        (⟪grad d.point, d.point - w⟫ ≤ ⟪grad d.point, a - s⟫ ∧
          ∃ (γ : ℝ) (hγ : γ ∈ Icc 0 (d.weight a)),
            d' = d.pairwiseUpdate ha hs hγ ∧
            ∀ β ∈ Icc 0 (d.weight a), d.point - β • (a - s) ∈ D →
              f d'.point ≤ f (d.point - β • (a - s))) ∨
        (⟪grad d.point, a - s⟫ < ⟪grad d.point, d.point - w⟫ ∧
          ∃ (γ : ℝ) (hγ : γ ∈ Icc (0 : ℝ) 1),
            d' = d.fwUpdate hw hγ ∧
            ∀ β ∈ Icc (0 : ℝ) 1, d.point - β • (d.point - w) ∈ D →
              f d'.point ≤ f (d.point - β • (d.point - w)))

/-- Definitional unfolding of `PaperLib.Optimization.IsBPCGStepOn`. -/
theorem isBPCGStepOn_def {V : Finset E} (D : Set E) (f : E → ℝ) (grad : E → E)
    (d d' : VertexDecomposition V) :
    IsBPCGStepOn D f grad d d' =
      (d.point ∈ D ∧ d'.point ∈ D ∧
        ∃ a s w : E, IsBPCGTriple d (grad d.point) a s w ∧
          ∃ ha : a ∈ d.support, ∃ hs : s ∈ d.support, ∃ hw : w ∈ V,
            (⟪grad d.point, d.point - w⟫ ≤ ⟪grad d.point, a - s⟫ ∧
              ∃ (γ : ℝ) (hγ : γ ∈ Icc 0 (d.weight a)),
                d' = d.pairwiseUpdate ha hs hγ ∧
                ∀ β ∈ Icc 0 (d.weight a), d.point - β • (a - s) ∈ D →
                  f d'.point ≤ f (d.point - β • (a - s))) ∨
            (⟪grad d.point, a - s⟫ < ⟪grad d.point, d.point - w⟫ ∧
              ∃ (γ : ℝ) (hγ : γ ∈ Icc (0 : ℝ) 1),
                d' = d.fwUpdate hw hγ ∧
                ∀ β ∈ Icc (0 : ℝ) 1, d.point - β • (d.point - w) ∈ D →
                  f d'.point ≤ f (d.point - β • (d.point - w)))) := by rfl

namespace IsBPCGStepOn

/-- Every exact-line-search BPCG step is non-increasing in objective value:
`f d'.point ≤ f d.point`. -/
theorem apply_le {V : Finset E} {D : Set E} {f : E → ℝ} {grad : E → E}
    {d d' : VertexDecomposition V} (h : IsBPCGStepOn D f grad d d') :
    f d'.point ≤ f d.point := by
  rcases h with ⟨hdD, _, _, _, _, _, _, _, _, hbranch⟩
  rcases hbranch with ⟨_, γ, hγ, _, hmin⟩ | ⟨_, γ, hγ, _, hmin⟩
  · simpa using hmin 0 ⟨le_rfl, (d.nonneg _)⟩ (by simpa using hdD)
  · simpa using hmin 0 ⟨le_rfl, zero_le_one⟩ (by simpa using hdD)

/-- Every exact-line-search BPCG step increases the active support cardinality by at most `1`. -/
theorem card_support_le_succ {V : Finset E} {D : Set E} {f : E → ℝ} {grad : E → E}
    {d d' : VertexDecomposition V} (h : IsBPCGStepOn D f grad d d') :
    d'.support.card ≤ d.support.card + 1 := by
  rcases h with ⟨_, _, a, s, w, _, ha, hs, hw, hbranch⟩
  rcases hbranch with ⟨_, γ, hγ, rfl, _⟩ | ⟨_, γ, hγ, rfl, _⟩
  · exact (Finset.card_le_card (d.support_pairwiseUpdate_subset ha hs hγ)).trans (Nat.le_succ _)
  · exact d.card_support_fwUpdate_le hw hγ

end IsBPCGStepOn

/-- **Existence of exact BPCG steps on closed sublevel sets.** If `C₀ = {z ∈ convexHull ℝ V ∩ D |
f z ≤ M}` is closed in `E` and `f` is continuous on `C₀`, then every vertex decomposition `d` with
`d.point ∈ C₀` admits an exact-line-search BPCG step `d'` on `D` with `d'.point ∈ C₀`. -/
theorem exists_isBPCGStepOn_of_isClosed_sublevel {V : Finset E} {D : Set E} {f : E → ℝ}
    (grad : E → E) {M : ℝ}
    (hC_closed : IsClosed {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ D ∧ f z ≤ M})
    (hf_cont : ContinuousOn f {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ D ∧ f z ≤ M})
    (d : VertexDecomposition V) (hd : d.point ∈ convexHull ℝ (V : Set E) ∧ d.point ∈ D ∧
      f d.point ≤ M) :
    ∃ d' : VertexDecomposition V, IsBPCGStepOn D f grad d d' ∧
      d'.point ∈ convexHull ℝ (V : Set E) ∧ d'.point ∈ D ∧ f d'.point ≤ M := by
  let C₀ : Set E := {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ D ∧ f z ≤ M}
  obtain ⟨a, s, w, htrip⟩ := d.exists_isBPCGTriple (grad d.point)
  have ha := htrip.away_mem
  have hs := htrip.local_mem
  have hw := htrip.lmo_mem
  by_cases hpw : ⟪grad d.point, d.point - w⟫ ≤ ⟪grad d.point, a - s⟫
  · let F_set : Set ℝ := {β ∈ Icc 0 (d.weight a) | d.point - β • (a - s) ∈ C₀}
    have h0F : (0 : ℝ) ∈ F_set :=
      ⟨⟨le_rfl, d.nonneg a⟩, by simp only [zero_smul, sub_zero]; exact hd⟩
    have hcont : Continuous (fun β : ℝ ↦ d.point - β • (a - s)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hF_closed : IsClosed F_set := isClosed_Icc.inter (hC_closed.preimage hcont)
    have hF_comp : IsCompact F_set := isCompact_Icc.of_isClosed_subset hF_closed (fun _ h ↦ h.1)
    have hcont_f : ContinuousOn (fun β : ℝ ↦ f (d.point - β • (a - s))) F_set :=
      hf_cont.comp hcont.continuousOn (fun _ h ↦ h.2)
    obtain ⟨γ, hγF, hγ_min⟩ := hF_comp.exists_isMinOn ⟨0, h0F⟩ hcont_f
    have hγIcc : γ ∈ Icc 0 (d.weight a) := hγF.1
    let d' : VertexDecomposition V := d.pairwiseUpdate ha hs hγIcc
    have hd'_pt : d'.point ∈ C₀ := by
      simpa [d', VertexDecomposition.point_pairwiseUpdate] using hγF.2
    refine ⟨d', ⟨hd.2.1, hd'_pt.2.1, a, s, w, htrip, ha, hs, hw, Or.inl ⟨hpw, γ, hγIcc, rfl, ?_⟩⟩,
      hd'_pt⟩
    intro β hβIcc hβD
    have hβ_hull : d.point - β • (a - s) ∈ convexHull ℝ (V : Set E) := by
      rw [← d.point_pairwiseUpdate ha hs hβIcc]
      exact (d.pairwiseUpdate ha hs hβIcc).point_mem_convexHull
    by_cases hβM : f (d.point - β • (a - s)) ≤ M
    · have hβF : β ∈ F_set := ⟨hβIcc, hβ_hull, hβD, hβM⟩
      simpa [d', VertexDecomposition.point_pairwiseUpdate] using hγ_min hβF
    · push Not at hβM
      exact hd'_pt.2.2.trans hβM.le
  · push Not at hpw
    let F_set : Set ℝ := {β ∈ Icc (0 : ℝ) 1 | d.point - β • (d.point - w) ∈ C₀}
    have h0F : (0 : ℝ) ∈ F_set :=
      ⟨⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, sub_zero]; exact hd⟩
    have hcont : Continuous (fun β : ℝ ↦ d.point - β • (d.point - w)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hF_closed : IsClosed F_set := isClosed_Icc.inter (hC_closed.preimage hcont)
    have hF_comp : IsCompact F_set := isCompact_Icc.of_isClosed_subset hF_closed (fun _ h ↦ h.1)
    have hcont_f : ContinuousOn (fun β : ℝ ↦ f (d.point - β • (d.point - w))) F_set :=
      hf_cont.comp hcont.continuousOn (fun _ h ↦ h.2)
    obtain ⟨γ, hγF, hγ_min⟩ := hF_comp.exists_isMinOn ⟨0, h0F⟩ hcont_f
    have hγIcc : γ ∈ Icc (0 : ℝ) 1 := hγF.1
    let d' : VertexDecomposition V := d.fwUpdate hw hγIcc
    have hd'_pt : d'.point ∈ C₀ := by
      simpa [d', VertexDecomposition.point_fwUpdate] using hγF.2
    refine ⟨d', ⟨hd.2.1, hd'_pt.2.1, a, s, w, htrip, ha, hs, hw, Or.inr ⟨hpw, γ, hγIcc, rfl, ?_⟩⟩,
      hd'_pt⟩
    intro β hβIcc hβD
    have hβ_hull : d.point - β • (d.point - w) ∈ convexHull ℝ (V : Set E) := by
      rw [← d.point_fwUpdate hw hβIcc]
      exact (d.fwUpdate hw hβIcc).point_mem_convexHull
    by_cases hβM : f (d.point - β • (d.point - w)) ≤ M
    · have hβF : β ∈ F_set := ⟨hβIcc, hβ_hull, hβD, hβM⟩
      simpa [d', VertexDecomposition.point_fwUpdate] using hγ_min hβF
    · push Not at hβM
      exact hd'_pt.2.2.trans hβM.le

/-- **Existence of exact BPCG steps on arbitrary convex-hull supersets.** If
`convexHull ℝ (V : Set E) ⊆ D` and `f` is continuous on `convexHull ℝ (V : Set E)`, then every
vertex decomposition `d` on `V` admits an exact-line-search BPCG step `d'` on `D`. -/
theorem exists_isBPCGStepOn_of_convexHull_subset {V : Finset E} {D : Set E} {f : E → ℝ}
    (grad : E → E) (hsub : convexHull ℝ (V : Set E) ⊆ D)
    (hf_cont : ContinuousOn f (convexHull ℝ (V : Set E))) (d : VertexDecomposition V) :
    ∃ d' : VertexDecomposition V, IsBPCGStepOn D f grad d d' := by
  have hcomp : IsCompact (convexHull ℝ (V : Set E)) := V.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨zMax, _, hzMax⟩ :=
    hcomp.exists_isMaxOn ⟨d.point, d.point_mem_convexHull⟩ hf_cont
  let M : ℝ := f zMax
  have hC_eq : {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ D ∧ f z ≤ M} =
      convexHull ℝ (V : Set E) := by
    ext z
    constructor
    · intro hz; exact hz.1
    · intro hz; exact ⟨hz, hsub hz, hzMax hz⟩
  have hC_closed : IsClosed {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ D ∧ f z ≤ M} := by
    rw [hC_eq]; exact hcomp.isClosed
  have hf_cont' : ContinuousOn f {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ D ∧ f z ≤ M} := by
    rwa [hC_eq]
  have hd_mem : d.point ∈ convexHull ℝ (V : Set E) ∧ d.point ∈ D ∧ f d.point ≤ M :=
    ⟨d.point_mem_convexHull, hsub d.point_mem_convexHull, hzMax d.point_mem_convexHull⟩
  obtain ⟨d', hd', _⟩ :=
    exists_isBPCGStepOn_of_isClosed_sublevel grad hC_closed hf_cont' d hd_mem
  exact ⟨d', hd'⟩

/-- Coordinate-free localized `L`-Lipschitz gradient condition on a subset `C₀ : Set E`:
`L ≥ 0`, `f` is Fréchet differentiable at every `x ∈ C₀` with derivative `innerSL ℝ (grad x)`, and
`‖grad x - grad y‖ ≤ L * ‖x - y‖` for all `x, y ∈ C₀`. -/
def HasLipschitzGradOn (L : ℝ) (f : E → ℝ) (grad : E → E) (C₀ : Set E) : Prop :=
  0 ≤ L ∧
    (∀ x ∈ C₀, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
    (∀ x ∈ C₀, ∀ y ∈ C₀, ‖grad x - grad y‖ ≤ L * ‖x - y‖)

/-- Definitional unfolding of `PaperLib.Optimization.HasLipschitzGradOn`. -/
theorem hasLipschitzGradOn_def (L : ℝ) (f : E → ℝ) (grad : E → E) (C₀ : Set E) :
    HasLipschitzGradOn L f grad C₀ =
      (0 ≤ L ∧
        (∀ x ∈ C₀, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        (∀ x ∈ C₀, ∀ y ∈ C₀, ‖grad x - grad y‖ ≤ L * ‖x - y‖)) := by rfl

/-- Bridge from global `TauCeti.HasLipschitzGrad L f grad` to `HasLipschitzGradOn L f grad C₀`. -/
theorem hasLipschitzGradOn_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {grad : E → E}
    (h : TauCeti.HasLipschitzGrad L f grad) (C₀ : Set E) : HasLipschitzGradOn L f grad C₀ :=
  ⟨h.nonneg, fun x _ ↦ h.hasFDerivAt x, fun x _ y _ ↦ h.lipschitz x y⟩

namespace HasLipschitzGradOn

/-- Nonnegativity of the smoothness constant `L` in `HasLipschitzGradOn`. -/
theorem nonneg {L : ℝ} {f : E → ℝ} {grad : E → E} {C₀ : Set E}
    (h : HasLipschitzGradOn L f grad C₀) : 0 ≤ L := h.1

/-- Fréchet differentiability at `x ∈ C₀`. -/
theorem hasFDerivAt {L : ℝ} {f : E → ℝ} {grad : E → E} {C₀ : Set E}
    (h : HasLipschitzGradOn L f grad C₀) {x : E} (hx : x ∈ C₀) :
    HasFDerivAt f (innerSL ℝ (grad x)) x := h.2.1 x hx

/-- Gradient Lipschitz bound on `C₀`. -/
theorem grad_lip {L : ℝ} {f : E → ℝ} {grad : E → E} {C₀ : Set E}
    (h : HasLipschitzGradOn L f grad C₀) {x y : E} (hx : x ∈ C₀) (hy : y ∈ C₀) :
    ‖grad x - grad y‖ ≤ L * ‖x - y‖ := h.2.2 x hx y hy

/-- Monotonicity of `HasLipschitzGradOn` in `L ≤ L'` and domain restriction `C₁ ⊆ C₀`. -/
theorem mono {L L' : ℝ} {f : E → ℝ} {grad : E → E} {C₀ C₁ : Set E}
    (h : HasLipschitzGradOn L f grad C₀) (hsub : C₁ ⊆ C₀) (hLL' : L ≤ L') :
    HasLipschitzGradOn L' f grad C₁ :=
  ⟨h.nonneg.trans hLL', fun _ hx ↦ h.hasFDerivAt (hsub hx), fun x hx y hy ↦
    (h.2.2 x (hsub hx) y (hsub hy)).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

end HasLipschitzGradOn

end InnerProductBPCG

end VertexDecompositions

/-! ### 3. Polyhedral Directional Scaling via Conic Carathéodory Reduction -/

section DirectionalScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Polyhedral directional scaling for BPCG.** For every finite vertex set `V : Finset E` in a
real inner product space, there exists `δ > 0` depending only on `V` such that for every vertex
decomposition `d : VertexDecomposition V`, every `y ∈ convexHull ℝ (V : Set E)`, every gradient
vector `g : E` with `0 ≤ ⟪g, d.point - y⟫`, and every extremal BPCG vertex triple `(a, s, w)` for
`(d, g)`,
`δ * ⟪g, d.point - y⟫ ≤ ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫`. -/
theorem exists_bpcg_directional_scaling (V : Finset E) :
    ∃ δ > 0, ∀ (d : VertexDecomposition V) {y g a s w : E},
      y ∈ convexHull ℝ (V : Set E) → 0 ≤ ⟪g, d.point - y⟫ → IsBPCGTriple d g a s w →
      δ * ⟪g, d.point - y⟫ ≤ ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫ := by
  classical
  let ι' := V × V
  let diff : ι' → E := fun pq ↦ pq.1.1 - pq.2.1
  have hbound : ∀ J : Finset ι', ∃ K_J > 0,
      LinearIndependent ℝ (fun j : J ↦ diff j.1) →
        ∀ μ : ι' → ℝ, ∑ j ∈ J, |μ j| ≤ K_J * ‖∑ j ∈ J, μ j • diff j‖ := fun J ↦ by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ diff j.1)
    · by_cases hJne : J.Nonempty
      · have : Nonempty J := hJne.to_subtype
        let T : EuclideanSpace ℝ J →L[ℝ] E := LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ ∑ j : J, w j • diff j.1
            map_add' := fun _ _ ↦ by
              simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r w ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
              exact (Finset.smul_sum (r := r) (f := fun j : J ↦ w j • diff j.1)
                (s := Finset.univ)).symm }
        have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
          ext j
          exact (Fintype.linearIndependent_iff.mp hJ) (fun j ↦ w j)
            (by simpa [T, Fintype.linearCombination_apply] using hw) j
        obtain ⟨j₀, hj₀⟩ := hJne
        obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
          (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
            ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
            (continuous_norm.comp T.continuous).continuousOn
        have hσ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
          have hw0 : w₀ = 0 := hT_inj w₀ h0
          rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem
          norm_num at hw₀_mem
        let K_J : ℝ := Real.sqrt (J.card : ℝ) / ‖T w₀‖
        have hKJ_pos : 0 < K_J :=
          div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩))) hσ_pos
        refine ⟨K_J, hKJ_pos, fun _ μ ↦ ?_⟩
        let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.1
        have hTw : T w = ∑ j ∈ J, μ j • diff j := Finset.sum_coe_sort J fun j ↦ μ j • diff j
        have hw_norm_sq : ‖w‖ ^ 2 = ∑ j ∈ J, (μ j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
        have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
          rw [← hw_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        have hcs : ∑ j ∈ J, |μ j| ≤ Real.sqrt (J.card : ℝ) * ‖w‖ := by
          have h1 := Real.sum_mul_le_sqrt_mul_sqrt J (fun _ ↦ (1 : ℝ)) (fun j ↦ |μ j|)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
          rwa [← hw_norm] at h1
        have hmin_w : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
          by_cases hw0 : w = 0
          · simp [hw0]
          · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ hwn_pos.ne']
            have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
              simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
            have hmul := mul_le_mul_of_nonneg_right hle hwn_pos.le
            rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at hmul
        calc ∑ j ∈ J, |μ j| ≤ Real.sqrt (J.card : ℝ) * ‖w‖ := hcs
          _ = K_J * (‖T w₀‖ * ‖w‖) := by
              simp only [K_J]; field_simp [hσ_pos.ne']
          _ ≤ K_J * ‖T w‖ := mul_le_mul_of_nonneg_left hmin_w hKJ_pos.le
          _ = K_J * ‖∑ j ∈ J, μ j • diff j‖ := by rw [hTw]
      · rw [Finset.not_nonempty_iff_eq_empty] at hJne
        exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [hJne]⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose K_J hKJ_pos hKJ using hbound
  let K : ℝ := 1 + ∑ J : Finset ι', K_J J
  have hK_pos : 0 < K :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hKJ_pos J).le)
  have hKJ_le (J : Finset ι') : K_J J ≤ K := by
    have := Finset.single_le_sum (fun L _ ↦ (hKJ_pos L).le) (Finset.mem_univ J)
    linarith
  refine ⟨(2 * K)⁻¹, by positivity, fun d y g a s w hy _hgy htrip ↦ ?_⟩
  rw [Finset.mem_convexHull'] at hy
  obtain ⟨ν, hν0, hν1, hy_eq⟩ := hy
  let c : ι' → ℝ := fun pq ↦ if pq.1.1 ∈ d.support then d.weight pq.1.1 * ν pq.2.1 else 0
  have hc_nonneg : ∀ pq : ι', 0 ≤ c pq := fun pq ↦ by
    dsimp only [c]
    split_ifs
    · exact mul_nonneg (d.nonneg _) (hν0 _ pq.2.2)
    · exact le_rfl
  have hsum_d_supp : ∑ p : V, d.weight p.1 = 1 := by
    simpa [← Finset.sum_coe_sort V] using d.sum_eq_one
  have hsum_nu : ∑ q : V, ν q.1 = 1 := by
    simpa [← Finset.sum_coe_sort V] using hν1
  have hpt_sort : d.point = ∑ p : V, d.weight p.1 • p.1 := by
    simp [VertexDecomposition.point_def, ← Finset.sum_coe_sort V]
  have hy_sort : y = ∑ q : V, ν q.1 • q.1 := by
    simp [← hy_eq, ← Finset.sum_coe_sort V]
  have hdiff_eq : d.point - y = ∑ pq : ι', c pq • diff pq := by
    have hc_eq : ∀ p q : V, c (p, q) = d.weight p.1 * ν q.1 := fun p q ↦ by
      dsimp only [c]
      split_ifs with hp
      · rfl
      · have hnot : ¬ 0 < d.weight p.1 := fun hpos ↦
          hp (VertexDecomposition.mem_support_iff.mpr ⟨p.2, hpos⟩)
        have hp0 : d.weight p.1 = 0 := le_antisymm (not_lt.mp hnot) (d.nonneg p.1)
        simp [hp0]
    rw [Fintype.sum_prod_type]
    have hterm : ∑ p : V, ∑ q : V, c (p, q) • diff (p, q) =
        ∑ p : V, ∑ q : V, (d.weight p.1 * ν q.1) • (p.1 - q.1) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hc_eq p q]
    rw [hterm]
    calc d.point - y
        = (∑ p : V, d.weight p.1 • p.1) - (∑ q : V, ν q.1 • q.1) := by
          rw [hpt_sort, hy_sort]
      _ = (∑ q : V, ν q.1) • (∑ p : V, d.weight p.1 • p.1) -
            (∑ p : V, d.weight p.1) • (∑ q : V, ν q.1 • q.1) := by
          rw [hsum_nu, hsum_d_supp, one_smul, one_smul]
      _ = ∑ p : V, ∑ q : V, (d.weight p.1 * ν q.1) • p.1 -
            ∑ p : V, ∑ q : V, (d.weight p.1 * ν q.1) • q.1 := by
          congr 1
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, mul_comm]
          · rw [Finset.smul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul]
      _ = ∑ p : V, ∑ q : V, (d.weight p.1 * ν q.1) • (p.1 - q.1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm
  obtain ⟨J, μ, hJli, hμ_nonneg, _hμJ, hμ_supp, hJ_eq⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc_nonneg hdiff_eq
  have hmu_sum : ∑ pq ∈ J, μ pq ≤ K * ‖d.point - y‖ := by
    have h1 := (hKJ J hJli μ).trans
      (mul_le_mul_of_nonneg_right (hKJ_le J) (norm_nonneg _))
    rw [← hJ_eq] at h1
    calc ∑ pq ∈ J, μ pq = ∑ pq ∈ J, |μ pq| :=
          Finset.sum_congr rfl fun pq _ ↦ (abs_of_nonneg (hμ_nonneg pq)).symm
      _ ≤ K * ‖d.point - y‖ := h1
  have hslope_aw : ⟪g, a - w⟫ ≤ 2 * ⟪g, bpcgDir d g a s w⟫ := by
    have hsx : ⟪g, s - d.point⟫ ≤ 0 := by
      rw [inner_sub_right]
      linarith [htrip.inner_local_le_point]
    have hexp : a - w = (a - s) + (s - d.point) + (d.point - w) := by abel
    rw [hexp, inner_add_right, inner_add_right, htrip.inner_bpcgDir_eq_max]
    linarith [le_max_left ⟪g, a - s⟫ ⟪g, d.point - w⟫,
      le_max_right ⟪g, a - s⟫ ⟪g, d.point - w⟫]
  have hdir_nonneg : 0 ≤ ⟪g, bpcgDir d g a s w⟫ := htrip.inner_bpcgDir_nonneg
  have hterm_le : ∀ pq ∈ J, μ pq * ⟪g, diff pq⟫ ≤ μ pq * (2 * ⟪g, bpcgDir d g a s w⟫) := by
    intro pq _
    by_cases hμ0 : μ pq = 0
    · simp [hμ0]
    · have hc_ne : c pq ≠ 0 := fun h ↦ hμ0 (hμ_supp pq h)
      have hp_supp : pq.1.1 ∈ d.support := by
        by_contra hnot
        have hc0 : c pq = 0 := by dsimp only [c]; split_ifs; rfl
        exact hc_ne hc0
      have hp_le : ⟪g, pq.1.1⟫ ≤ ⟪g, a⟫ := htrip.away_max pq.1.1 hp_supp
      have hq_ge : ⟪g, w⟫ ≤ ⟪g, pq.2.1⟫ := htrip.lmo_min pq.2.1 pq.2.2
      have hdiff_le : ⟪g, diff pq⟫ ≤ 2 * ⟪g, bpcgDir d g a s w⟫ := by
        calc ⟪g, diff pq⟫ = ⟪g, pq.1.1⟫ - ⟪g, pq.2.1⟫ := inner_sub_right _ _ _
          _ ≤ ⟪g, a⟫ - ⟪g, w⟫ := by linarith
          _ = ⟪g, a - w⟫ := (inner_sub_right _ _ _).symm
          _ ≤ 2 * ⟪g, bpcgDir d g a s w⟫ := hslope_aw
      exact mul_le_mul_of_nonneg_left hdiff_le (hμ_nonneg pq)
  have hinner_bound : ⟪g, d.point - y⟫ ≤ 2 * K * ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫ := by
    calc ⟪g, d.point - y⟫ = ⟪g, ∑ pq ∈ J, μ pq • diff pq⟫ := by rw [hJ_eq]
      _ = ∑ pq ∈ J, μ pq * ⟪g, diff pq⟫ := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun pq _ ↦ real_inner_smul_right _ _ _
      _ ≤ ∑ pq ∈ J, μ pq * (2 * ⟪g, bpcgDir d g a s w⟫) := Finset.sum_le_sum hterm_le
      _ = (∑ pq ∈ J, μ pq) * (2 * ⟪g, bpcgDir d g a s w⟫) := (Finset.sum_mul _ _ _).symm
      _ ≤ (K * ‖d.point - y‖) * (2 * ⟪g, bpcgDir d g a s w⟫) :=
          mul_le_mul_of_nonneg_right hmu_sum (by linarith)
      _ = 2 * K * ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫ := by ring
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

end DirectionalScaling

end PaperLib.Optimization

end
