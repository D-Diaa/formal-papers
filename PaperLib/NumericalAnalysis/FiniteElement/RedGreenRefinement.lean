module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

import TauCeti.Analysis.Convex.SimplicialComplex.Map

/-!
# Conforming Simplicial Red–Green Refinement and Local Smoothing Complexity

Piecewise-affine $P_1$ nodal Lagrange basis theory on genuine geometric simplicial complexes
`Geometry.SimplicialComplex ℝ E`, edge-midpoint geometry and green-closure nodal basis invariance,
three-dimensional tetrahedral red–green refinement hierarchies (`IsRedGreenTetrahedralStep`,
`IsBEKTetrahedralHierarchy`), and the unconditional Bornemann–Erdmann–Kornhuber optimal local
smoothing complexity theorem. Concrete standard Lean axioms geometric witnesses in `EuclideanSpace ℝ
(Fin 3)`
and `EuclideanSpace ℝ (Fin 2)` are provided in
`PaperLib.NumericalAnalysis.FiniteElement.RedGreenWitnesses`.

## Main declarations

* **Piecewise-affine $P_1$ nodal basis (`Geometry.SimplicialComplex`)**:
  `eq_of_barycentricWeights_eq_on_face`, `existsUnique_barycentricWeights_of_mem_convexHull`,
  `barycentricWeights_eq_of_mem_convexHull_inter`, `existsUnique_nodalP1Weights`, `nodalP1Basis`,
  `nodalP1Basis_eq_of_mem_convexHull`, `nodalP1Basis_of_notMem_space`, `nodalP1Basis_nonneg`,
  `nodalP1Basis_le_one`, `nodalP1Basis_of_notMem_vertices`, `nodalP1Basis_self_of_mem_vertices`,
  `nodalP1Basis_ne_of_mem_vertices`, `nodalP1Basis_eq_ite_of_mem_vertices`,
  `nodalP1Basis_sum_smul`, `nodalP1Basis_convex_combo`, `nodalP1Basis_midpoint`,
  `sum_nodalP1Basis_eq_one`, `sum_nodalP1Basis_smul_eq_self`, `eq_nodalP1Basis_of_convex_combo`,
  `eq_nodalP1Basis_of_simplexwise_affine`.
* **Edge midpoints and green-bisection basis invariance**:
  `edgeMidpoint`, `edgeMidpoint_pair`, `edgeMidpoint_mem_convexHull`, `edgeMidpoint_mem_space`,
  `nodalP1Basis_edgeMidpoint_of_mem`, `nodalP1Basis_edgeMidpoint_of_notMem`,
  `edgeMidpoint_notMem_vertices`, `edgeMidpoint_injOn_edges`,
  `nodalP1Basis_eq_of_notMem_refined_edges`.
* **Tetrahedral red–green refinement and unconditional BEK complexity**:
  `refinedEdges`, `markedVertices`, `mul_card_markedVertices_le_two_mul_card_refinedEdges`,
  `three_mul_card_markedVertices_le_two_mul_card_refinedEdges`, `refinedMidpoints`,
  `changedNodalVertices`, `unchangedNodalVertices`, `bekNodalSmoothingNodes`,
  `IsRedGreenTetrahedralStep`, `IsRedGreenTetrahedralStep.disjoint_refinedMidpoints`,
  `IsRedGreenTetrahedralStep.card_refinedMidpoints`,
  `IsRedGreenTetrahedralStep.nodalP1Basis_eq_of_notMem_markedVertices`,
  `IsRedGreenTetrahedralStep.nodalP1Basis_ne_of_mem_markedVertices`,
  `IsRedGreenTetrahedralStep.changedNodalVertices_eq_markedVertices`,
  `IsRedGreenTetrahedralStep.three_mul_changedNodalVertices_card_le`,
  `IsBEKTetrahedralHierarchy`, `IsBEKTetrahedralHierarchy.isMultilevelNodeHierarchy`,
  `IsBEKTetrahedralHierarchy.changedNodalVertices_eq_markedVertices`,
  `IsBEKTetrahedralHierarchy.three_mul_changedNodalVertices_card_le`,
  `IsBEKTetrahedralHierarchy.bekNodalSmoothingNodes_sum_bound_nat`,
  `IsBEKTetrahedralHierarchy.bekNodalSmoothingNodes_sum_bound`,
  `IsBEKTetrahedralHierarchy.bekNodalSmoothingNodes_sum_lt`.
* **Affine separation helper**:
  `inter_convexHull_subset_of_affine_sep`.
-/

@[expose] public section

namespace Geometry.SimplicialComplex

/-! ### 1. Piecewise-Affine $P_1$ Nodal Basis Functions on `Geometry.SimplicialComplex ℝ E` -/

section NodalP1Basis
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On any face `s ∈ K.faces`, affine-combination weights `w₁, w₂ : E → ℝ` vanishing outside `s`
with equal weight sum and equal weighted vector sum coincide everywhere on `E`. -/
theorem eq_of_barycentricWeights_eq_on_face {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {w₁ w₂ : E → ℝ} (h₁ : ∀ z ∉ s, w₁ z = 0) (h₂ : ∀ z ∉ s, w₂ z = 0)
    (hsum : ∑ z ∈ s, w₁ z = ∑ z ∈ s, w₂ z) (hcomb : ∑ z ∈ s, w₁ z • z = ∑ z ∈ s, w₂ z • z) :
    w₁ = w₂ := by
  classical
  ext z
  by_cases hz : z ∈ s
  · exact (K.indep hs).eq_of_sum_eq_sum_subtype hsum hcomb z hz
  · rw [h₁ z hz, h₂ z hz]

/-- Every point `x ∈ convexHull ℝ (s : Set E)` of a face `s ∈ K.faces` admits a unique barycentric
weight function `w : E → ℝ` supported on `s`. -/
theorem existsUnique_barycentricWeights_of_mem_convexHull {K : SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃! w : E → ℝ, (∀ z ∉ s, w z = 0) ∧ (∀ z ∈ s, 0 ≤ w z) ∧
      ∑ z ∈ s, w z = 1 ∧ ∑ z ∈ s, w z • z = x := by
  classical
  obtain ⟨w₀, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨(s : Set E).indicator w₀, ⟨fun z hz ↦ Set.indicator_of_notMem hz w₀,
    fun z hz ↦ by rw [Set.indicator_of_mem hz]; exact hw₀ z hz, ?_, ?_⟩, ?_⟩
  · rw [← hw₁]
    exact Finset.sum_congr rfl fun z hz ↦ Set.indicator_of_mem hz w₀
  · rw [← hwx]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [Set.indicator_of_mem hz]
  · rintro w' ⟨hw'0, -, hw'1, hw'x⟩
    refine eq_of_barycentricWeights_eq_on_face hs hw'0
      (fun z hz ↦ Set.indicator_of_notMem hz w₀) ?_ ?_
    · rw [hw'1, ← hw₁]
      exact (Finset.sum_congr rfl fun z hz ↦ Set.indicator_of_mem hz w₀).symm
    · rw [hw'x, ← hwx]
      exact (Finset.sum_congr rfl fun z hz ↦ by rw [Set.indicator_of_mem hz]).symm

/-- **Face-overlap barycentric compatibility**: if `x` lies in the convex hulls of two faces
`s, t ∈ K.faces`, then the unique affine-combination weights of `x` supported on `s` and on `t`
are identical across all `E`. -/
theorem barycentricWeights_eq_of_mem_convexHull_inter {K : SimplicialComplex ℝ E}
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : E}
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxt : x ∈ convexHull ℝ (t : Set E))
    {w₁ w₂ : E → ℝ} (h₁0 : ∀ z ∉ s, w₁ z = 0) (h₁1 : ∑ z ∈ s, w₁ z = 1)
    (h₁x : ∑ z ∈ s, w₁ z • z = x) (h₂0 : ∀ z ∉ t, w₂ z = 0) (h₂1 : ∑ z ∈ t, w₂ z = 1)
    (h₂x : ∑ z ∈ t, w₂ z • z = x) : w₁ = w₂ := by
  classical
  have hxst : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨x, hxst⟩
  have hst : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left hne
  obtain ⟨w, ⟨hw0, -, hw1, hwx⟩, -⟩ := existsUnique_barycentricWeights_of_mem_convexHull hst hxst
  have hw_s0 : ∀ z ∉ s, w z = 0 := fun z hz ↦ hw0 z fun h ↦ hz (Finset.inter_subset_left h)
  have hw_t0 : ∀ z ∉ t, w z = 0 := fun z hz ↦ hw0 z fun h ↦ hz (Finset.inter_subset_right h)
  have hw_s1 : ∑ z ∈ s, w z = 1 := by
    rw [← Finset.sum_subset Finset.inter_subset_left (fun z _ hz ↦ hw0 z hz), hw1]
  have hw_sx : ∑ z ∈ s, w z • z = x := by
    rw [← Finset.sum_subset Finset.inter_subset_left (fun z _ hz ↦ by simp [hw0 z hz]), hwx]
  have hw_t1 : ∑ z ∈ t, w z = 1 := by
    rw [← Finset.sum_subset Finset.inter_subset_right (fun z _ hz ↦ hw0 z hz), hw1]
  have hw_tx : ∑ z ∈ t, w z • z = x := by
    rw [← Finset.sum_subset Finset.inter_subset_right (fun z _ hz ↦ by simp [hw0 z hz]), hwx]
  exact (eq_of_barycentricWeights_eq_on_face hs h₁0 hw_s0 (h₁1.trans hw_s1.symm)
    (h₁x.trans hw_sx.symm)).trans
    (eq_of_barycentricWeights_eq_on_face ht h₂0 hw_t0 (h₂1.trans hw_t1.symm)
      (h₂x.trans hw_tx.symm)).symm

/-- Global existence and uniqueness of the nodal $P_1$ barycentric weight vector at any `x : E`,
equal to the unique face-supported barycentric weights when `x ∈ K.space` and `0` outside
`K.space`. -/
theorem existsUnique_nodalP1Weights (K : SimplicialComplex ℝ E) (x : E) :
    ∃! w : E → ℝ,
      (x ∈ K.space → ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
        (∀ z ∉ s, w z = 0) ∧ (∀ z ∈ s, 0 ≤ w z) ∧ ∑ z ∈ s, w z = 1 ∧ ∑ z ∈ s, w z • z = x) ∧
      (x ∉ K.space → w = 0) := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    obtain ⟨w, ⟨hw0, hwnn, hw1, hwx⟩, -⟩ :=
      existsUnique_barycentricWeights_of_mem_convexHull hs hxs
    refine ⟨w, ⟨fun _ ↦ ⟨s, hs, hxs, hw0, hwnn, hw1, hwx⟩, fun hnx ↦ (hnx hx).elim⟩, ?_⟩
    rintro w' ⟨hw', -⟩
    obtain ⟨t, ht, hxt, hw'0, -, hw'1, hw'x⟩ := hw' hx
    exact barycentricWeights_eq_of_mem_convexHull_inter ht hs hxt hxs hw'0 hw'1 hw'x hw0 hw1 hwx
  · exact ⟨0, ⟨fun h ↦ (hx h).elim, fun _ ↦ rfl⟩, fun w' ⟨_, hw'⟩ ↦ hw' hx⟩

/-- Piecewise-affine $P_1$ nodal basis function associated with `v : E` on a geometric simplicial
complex `K : Geometry.SimplicialComplex ℝ E`: equal to the unique barycentric coordinate of `v`
at `x` when `x ∈ K.space`, and `0` outside `K.space`. -/
noncomputable def nodalP1Basis (K : SimplicialComplex ℝ E) (v x : E) : ℝ :=
  (K.existsUnique_nodalP1Weights x).choose v

theorem nodalP1Basis_def (K : SimplicialComplex ℝ E) (v x : E) :
    K.nodalP1Basis v x = (K.existsUnique_nodalP1Weights x).choose v := rfl

/-- Evaluation of `nodalP1Basis` on `s ∈ K.faces` from any affine-combination weight `w` supported
on `s` at `x ∈ convexHull ℝ (s : Set E)`. -/
theorem nodalP1Basis_eq_of_mem_convexHull {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {w : E → ℝ}
    (hw0 : ∀ z ∉ s, w z = 0) (hw1 : ∑ z ∈ s, w z = 1) (hwx : ∑ z ∈ s, w z • z = x) (v : E) :
    K.nodalP1Basis v x = w v := by
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hx
  obtain ⟨t, ht, hxt, ht0, -, ht1, htx⟩ :=
    (K.existsUnique_nodalP1Weights x).choose_spec.1.1 hxK
  exact congr_fun (barycentricWeights_eq_of_mem_convexHull_inter ht hs hxt hx
    ht0 ht1 htx hw0 hw1 hwx) v

/-- `K.nodalP1Basis v` vanishes outside `K.space`. -/
theorem nodalP1Basis_of_notMem_space {K : SimplicialComplex ℝ E} {v x : E} (hx : x ∉ K.space) :
    K.nodalP1Basis v x = 0 := by
  rw [nodalP1Basis_def, (K.existsUnique_nodalP1Weights x).choose_spec.1.2 hx]
  rfl

@[simp, grind =] theorem nodalP1Basis_bot (v x : E) :
    (⊥ : SimplicialComplex ℝ E).nodalP1Basis v x = 0 :=
  nodalP1Basis_of_notMem_space (by simp [space_bot])

/-- On any face `s ∈ K.faces`, `K.nodalP1Basis v x = 0` for `x ∈ convexHull ℝ (s : Set E)` and
`v ∉ s`. -/
theorem nodalP1Basis_of_notMem_face {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {v : E} (hv : v ∉ s) :
    K.nodalP1Basis v x = 0 := by
  obtain ⟨w, ⟨hw0, -, hw1, hwx⟩, -⟩ := existsUnique_barycentricWeights_of_mem_convexHull hs hx
  rw [nodalP1Basis_eq_of_mem_convexHull hs hx hw0 hw1 hwx v, hw0 v hv]

/-- Local partition of unity on any face `s ∈ K.faces`: `∑ v ∈ s, K.nodalP1Basis v x = 1` for
`x ∈ convexHull ℝ (s : Set E)`. -/
theorem sum_nodalP1Basis_on_face {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, K.nodalP1Basis v x = 1 := by
  obtain ⟨w, ⟨hw0, -, hw1, hwx⟩, -⟩ := existsUnique_barycentricWeights_of_mem_convexHull hs hx
  rw [Finset.sum_congr rfl fun v _ ↦ nodalP1Basis_eq_of_mem_convexHull hs hx hw0 hw1 hwx v, hw1]

/-- Local linear reproduction on any face `s ∈ K.faces`: `∑ v ∈ s, K.nodalP1Basis v x • v = x` for
`x ∈ convexHull ℝ (s : Set E)`. -/
theorem sum_nodalP1Basis_smul_on_face {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, K.nodalP1Basis v x • v = x := by
  obtain ⟨w, ⟨hw0, -, hw1, hwx⟩, -⟩ := existsUnique_barycentricWeights_of_mem_convexHull hs hx
  rw [Finset.sum_congr rfl fun v _ ↦ by
     rw [nodalP1Basis_eq_of_mem_convexHull hs hx hw0 hw1 hwx v], hwx]

/-- `K.nodalP1Basis v x` is everywhere nonnegative. -/
theorem nodalP1Basis_nonneg (K : SimplicialComplex ℝ E) (v x : E) :
    0 ≤ K.nodalP1Basis v x := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs, hs0, hsnn, -, -⟩ :=
      (K.existsUnique_nodalP1Weights x).choose_spec.1.1 hx
    by_cases hv : v ∈ s
    · exact hsnn v hv
    · rw [nodalP1Basis_def, hs0 v hv]
  · rw [nodalP1Basis_of_notMem_space hx]

/-- `K.nodalP1Basis v x` is bounded above by `1` everywhere. -/
theorem nodalP1Basis_le_one (K : SimplicialComplex ℝ E) (v x : E) :
    K.nodalP1Basis v x ≤ 1 := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    by_cases hv : v ∈ s
    · rw [← sum_nodalP1Basis_on_face hs hxs]
      exact Finset.single_le_sum (fun u _ ↦ K.nodalP1Basis_nonneg u x) hv
    · rw [nodalP1Basis_of_notMem_face hs hxs hv]
      exact zero_le_one
  · rw [nodalP1Basis_of_notMem_space hx]
    exact zero_le_one

/-- For `v ∉ K.vertices`, `K.nodalP1Basis v` is identically zero. -/
theorem nodalP1Basis_of_notMem_vertices {K : SimplicialComplex ℝ E} {v : E} (hv : v ∉ K.vertices)
    (x : E) : K.nodalP1Basis v x = 0 := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    refine nodalP1Basis_of_notMem_face hs hxs fun hvs ↦ hv ?_
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
  · exact nodalP1Basis_of_notMem_space hx

/-- Cardinal Lagrange self-evaluation on vertices: `K.nodalP1Basis u u = 1` for `u ∈ K.vertices`. -/
@[simp, grind =] theorem nodalP1Basis_self_of_mem_vertices {K : SimplicialComplex ℝ E} {u : E}
    (hu : u ∈ K.vertices) : K.nodalP1Basis u u = 1 := by
  have hx : u ∈ convexHull ℝ (({u} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self u))
  have hsum := sum_nodalP1Basis_on_face (K := K) hu hx
  rwa [Finset.sum_singleton] at hsum

/-- Cardinal Lagrange off-diagonal vanishing on vertices: `K.nodalP1Basis v u = 0` for
`u ∈ K.vertices` with `u ≠ v`. -/
@[simp, grind =] theorem nodalP1Basis_ne_of_mem_vertices {K : SimplicialComplex ℝ E} {u v : E}
    (hu : u ∈ K.vertices) (huv : u ≠ v) : K.nodalP1Basis v u = 0 := by
  have hx : u ∈ convexHull ℝ (({u} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self u))
  exact nodalP1Basis_of_notMem_face hu hx (by simp [huv.symm])

/-- Kronecker-delta formula for `K.nodalP1Basis` at any vertex `u ∈ K.vertices`. -/
theorem nodalP1Basis_eq_ite_of_mem_vertices [DecidableEq E] {K : SimplicialComplex ℝ E} {u : E}
    (hu : u ∈ K.vertices) (v : E) :
    K.nodalP1Basis v u = if u = v then 1 else 0 := by
  split_ifs with h
  · subst h; exact nodalP1Basis_self_of_mem_vertices hu
  · exact nodalP1Basis_ne_of_mem_vertices hu h

/-- **Simplexwise convex-combination linearity**: for any face `s ∈ K.faces`, `K.nodalP1Basis v`
commutes with arbitrary finite convex combinations in `convexHull ℝ (s : Set E)`. -/
theorem nodalP1Basis_sum_smul {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {ι : Type*} (t : Finset ι) {w : ι → ℝ} {f : ι → E}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1)
    (hf : ∀ i ∈ t, f i ∈ convexHull ℝ (s : Set E)) (v : E) :
    K.nodalP1Basis v (∑ i ∈ t, w i • f i) = ∑ i ∈ t, w i * K.nodalP1Basis v (f i) := by
  have hx : ∑ i ∈ t, w i • f i ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ (s : Set E)).sum_mem hw0 hw1 hf
  refine nodalP1Basis_eq_of_mem_convexHull hs hx
    (w := fun z ↦ ∑ i ∈ t, w i * K.nodalP1Basis z (f i)) ?_ ?_ ?_ v
  · intro z hz
    exact Finset.sum_eq_zero fun i hi ↦
      by rw [nodalP1Basis_of_notMem_face hs (hf i hi) hz, mul_zero]
  · rw [Finset.sum_comm]
    calc ∑ i ∈ t, ∑ z ∈ s, w i * K.nodalP1Basis z (f i)
        = ∑ i ∈ t, w i * ∑ z ∈ s, K.nodalP1Basis z (f i) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum s _ _).symm
      _ = ∑ i ∈ t, w i * 1 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [sum_nodalP1Basis_on_face hs (hf i hi)]
      _ = 1 := by simp [hw1]
  · simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc ∑ z ∈ s, (w i * K.nodalP1Basis z (f i)) • z
        = w i • ∑ z ∈ s, K.nodalP1Basis z (f i) • z := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ mul_smul _ _ _
      _ = w i • f i := by rw [sum_nodalP1Basis_smul_on_face hs (hf i hi)]

/-- Binary convex-combination linearity of `K.nodalP1Basis v` on any face `s ∈ K.faces`. -/
theorem nodalP1Basis_convex_combo {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {x y : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (v : E) :
    K.nodalP1Basis v (a • x + b • y) = a * K.nodalP1Basis v x + b * K.nodalP1Basis v y := by
  have hxy := nodalP1Basis_sum_smul (K := K) hs (Finset.univ : Finset (Fin 2))
    (w := ![a, b]) (f := ![x, y])
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_two, hab])
    (fun i _ ↦ by fin_cases i <;> assumption) v
  simpa [Fin.sum_univ_two] using hxy

/-- On any face `{u, w} ∈ K.faces`, `K.nodalP1Basis v` evaluates at `midpoint ℝ u w` to the average
of its endpoint values. -/
theorem nodalP1Basis_midpoint [DecidableEq E] {K : SimplicialComplex ℝ E} {u w : E}
    (huw : ({u, w} : Finset E) ∈ K.faces) (v : E) :
    K.nodalP1Basis v (midpoint ℝ u w) = (K.nodalP1Basis v u + K.nodalP1Basis v w) / 2 := by
  have hu : u ∈ convexHull ℝ (({u, w} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hw : w ∈ convexHull ℝ (({u, w} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hmid : midpoint ℝ u w = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
  rw [hmid, nodalP1Basis_convex_combo huw hu hw (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- **Global partition of unity** on any complex with finite vertex set `(V : Set E) = K.vertices`:
for every `x ∈ K.space`, `∑ v ∈ V, K.nodalP1Basis v x = 1`. -/
theorem sum_nodalP1Basis_eq_one {K : SimplicialComplex ℝ E} {V : Finset E}
    (hV : (V : Set E) = K.vertices) {x : E} (hx : x ∈ K.space) :
    ∑ v ∈ V, K.nodalP1Basis v x = 1 := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hsV : s ⊆ V := fun u hu ↦ by
    have huv : u ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
    rwa [← hV, Finset.mem_coe] at huv
  rw [← Finset.sum_subset hsV fun v _ hv ↦ nodalP1Basis_of_notMem_face hs hxs hv]
  exact sum_nodalP1Basis_on_face hs hxs

/-- **Global affine identity reproduction** on any complex with `(V : Set E) = K.vertices`:
for every `x ∈ K.space`, `∑ v ∈ V, K.nodalP1Basis v x • v = x`. -/
theorem sum_nodalP1Basis_smul_eq_self {K : SimplicialComplex ℝ E} {V : Finset E}
    (hV : (V : Set E) = K.vertices) {x : E} (hx : x ∈ K.space) :
    ∑ v ∈ V, K.nodalP1Basis v x • v = x := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hsV : s ⊆ V := fun u hu ↦ by
    have huv : u ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
    rwa [← hV, Finset.mem_coe] at huv
  rw [← Finset.sum_subset hsV fun v _ hv ↦ by simp [nodalP1Basis_of_notMem_face hs hxs hv]]
  exact sum_nodalP1Basis_smul_on_face hs hxs

private lemma map_sum_smul_of_convex_combo {C : Set E} (hC : Convex ℝ C) {φ : E → ℝ}
    (hφ : ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a • x + b • y) = a * φ x + b * φ y)
    {ι : Type*} (t : Finset ι) {w : ι → ℝ} {f : ι → E}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hf : ∀ i ∈ t, f i ∈ C) :
    φ (∑ i ∈ t, w i • f i) = ∑ i ∈ t, w i * φ (f i) := by
  classical
  induction t using Finset.induction generalizing w with
  | empty => simp at hw1
  | insert i₀ t hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hw1 ⊢
    rw [Finset.sum_insert hi₀]
    have ht0 : ∀ j ∈ t, 0 ≤ w j := fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj)
    have htf : ∀ j ∈ t, f j ∈ C := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi₀C : f i₀ ∈ C := hf i₀ (Finset.mem_insert_self i₀ t)
    have hi₀0 : 0 ≤ w i₀ := hw0 i₀ (Finset.mem_insert_self i₀ t)
    by_cases hsum : ∑ j ∈ t, w j = 0
    · have hwz : ∀ j ∈ t, w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg ht0).mp hsum
      have hwi₀ : w i₀ = 1 := by linarith
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [hwz j hj],
        Finset.sum_eq_zero fun j hj ↦ by simp [hwz j hj], hwi₀, one_smul, add_zero, one_mul,
        add_zero]
    · set S := ∑ j ∈ t, w j
      have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg ht0) (Ne.symm hsum)
      have hSne : S ≠ 0 := ne_of_gt hSpos
      let w' : ι → ℝ := fun j ↦ w j / S
      have hw'0 : ∀ j ∈ t, 0 ≤ w' j := fun j hj ↦ div_nonneg (ht0 j hj) hSpos.le
      have hw'1 : ∑ j ∈ t, w' j = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hSne
      have hyC : ∑ j ∈ t, w' j • f j ∈ C := hC.sum_mem hw'0 hw'1 htf
      have hsplit : ∑ j ∈ t, w j • f j = S • ∑ j ∈ t, w' j • f j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_smul, mul_div_cancel₀ _ hSne]
      rw [hsplit, hφ (f i₀) hi₀C _ hyC (w i₀) S hi₀0 hSpos.le hw1, ih hw'0 hw'1 htf,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w']
      rw [← mul_assoc, mul_div_cancel₀ _ hSne]

/-- **Unique characterization of `K.nodalP1Basis v`** by vanishing outside `K.space`, preserving
convex combinations on `convexHull ℝ (s : Set E)` for each `s ∈ K.faces`, and agreeing with
`K.nodalP1Basis v` on `K.vertices`. -/
theorem eq_nodalP1Basis_of_convex_combo {K : SimplicialComplex ℝ E} {v : E} {φ : E → ℝ}
    (hout : ∀ x ∉ K.space, φ x = 0)
    (hconv : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y)
    (hvert : ∀ u ∈ K.vertices, φ u = K.nodalP1Basis v u) :
    φ = K.nodalP1Basis v := by
  classical
  ext x
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    have hmem : ∀ u ∈ s, u ∈ convexHull ℝ (s : Set E) :=
      fun u hu ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
    have hφx := map_sum_smul_of_convex_combo (convex_convexHull ℝ (s : Set E)) (hconv s hs) s
      (w := fun u ↦ K.nodalP1Basis u x) (f := id)
      (fun u _ ↦ K.nodalP1Basis_nonneg u x) (sum_nodalP1Basis_on_face hs hxs) hmem
    have hbasisx := nodalP1Basis_sum_smul hs s
      (w := fun u ↦ K.nodalP1Basis u x) (f := id)
      (fun u _ ↦ K.nodalP1Basis_nonneg u x) (sum_nodalP1Basis_on_face hs hxs) hmem v
    simp only [id_eq] at hφx hbasisx
    rw [sum_nodalP1Basis_smul_on_face hs hxs] at hφx hbasisx
    rw [hφx, hbasisx]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : u ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
    rw [hvert u huv]
  · rw [hout x hx, nodalP1Basis_of_notMem_space hx]

/-- **Unique characterization of `K.nodalP1Basis v`** for functions agreeing with an affine map
`A : E →ᵃ[ℝ] ℝ` on each simplex `convexHull ℝ (s : Set E)`. -/
theorem eq_nodalP1Basis_of_simplexwise_affine {K : SimplicialComplex ℝ E} {v : E} {φ : E → ℝ}
    (hout : ∀ x ∉ K.space, φ x = 0)
    (haff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] ℝ, Set.EqOn φ A (convexHull ℝ (s : Set E)))
    (hvert : ∀ u ∈ K.vertices, φ u = K.nodalP1Basis v u) :
    φ = K.nodalP1Basis v := by
  refine eq_nodalP1Basis_of_convex_combo hout (fun s hs x hx y hy a b ha hb hab ↦ ?_) hvert
  obtain ⟨A, hA⟩ := haff s hs
  have hxy : a • x + b • y ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ (s : Set E)) hx hy ha hb hab
  have hline : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
  rw [hA hxy, hA hx, hA hy, hline, A.apply_lineMap, AffineMap.lineMap_apply_ring,
    show 1 - b = a by linarith, add_comm]

end NodalP1Basis

/-! ### 2. Edge Midpoints on Simplicial Complexes & Green-Bisection Basis Invariance -/

section EdgeMidpoint
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Geometric midpoint `(1 / 2) • ∑ u ∈ e, u` of a finite set `e : Finset E` (used for 2-element
simplicial edges). -/
noncomputable def edgeMidpoint (e : Finset E) : E :=
  (1 / 2 : ℝ) • ∑ u ∈ e, u

theorem edgeMidpoint_def (e : Finset E) :
    edgeMidpoint e = (1 / 2 : ℝ) • ∑ u ∈ e, u := rfl

@[simp, grind =] theorem edgeMidpoint_empty : edgeMidpoint (∅ : Finset E) = 0 := by
  simp [edgeMidpoint_def]

@[simp, grind =] theorem edgeMidpoint_pair [DecidableEq E] {u w : E} (h : u ≠ w) :
    edgeMidpoint ({u, w} : Finset E) = midpoint ℝ u w := by
  rw [edgeMidpoint_def, Finset.sum_pair h, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]

/-- For any 2-element set `e : Finset E`, `edgeMidpoint e` lies in `convexHull ℝ (e : Set E)`. -/
theorem edgeMidpoint_mem_convexHull {e : Finset E} (he : e.card = 2) :
    edgeMidpoint e ∈ convexHull ℝ (e : Set E) := by
  have hmem := (convex_convexHull ℝ (e : Set E)).sum_mem
    (t := e) (w := fun _ ↦ (1 / 2 : ℝ)) (z := id)
    (fun _ _ ↦ by norm_num)
    (by rw [Finset.sum_const, he]; norm_num)
    (fun u hu ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
  simpa [edgeMidpoint_def, Finset.smul_sum] using hmem

/-- For any 1-face `e ∈ K.faces` (`e.card = 2`), `edgeMidpoint e ∈ K.space`. -/
theorem edgeMidpoint_mem_space {K : SimplicialComplex ℝ E} {e : Finset E}
    (hef : e ∈ K.faces) (hec : e.card = 2) :
    edgeMidpoint e ∈ K.space :=
  K.convexHull_subset_space hef (edgeMidpoint_mem_convexHull hec)

/-- At the midpoint of an edge `e ∈ K.faces` (`e.card = 2`), `K.nodalP1Basis v` equals `1 / 2` on
the two endpoints `v ∈ e`. -/
theorem nodalP1Basis_edgeMidpoint_of_mem {K : SimplicialComplex ℝ E} {e : Finset E}
    (hef : e ∈ K.faces) (hec : e.card = 2) {v : E} (hv : v ∈ e) :
    K.nodalP1Basis v (edgeMidpoint e) = 1 / 2 := by
  have hw := nodalP1Basis_eq_of_mem_convexHull hef (edgeMidpoint_mem_convexHull hec)
    (w := (e : Set E).indicator fun _ ↦ (1 / 2 : ℝ))
    (fun z hz ↦ Set.indicator_of_notMem hz _)
    (by
      rw [Finset.sum_congr rfl fun z hz ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hz) _,
        Finset.sum_const, hec]
      norm_num)
    (by
      rw [Finset.sum_congr rfl fun z hz ↦ by
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr hz)], ← Finset.smul_sum, ← edgeMidpoint_def])
    v
  rwa [Set.indicator_of_mem (Finset.mem_coe.mpr hv)] at hw

/-- At the midpoint of an edge `e ∈ K.faces` (`e.card = 2`), `K.nodalP1Basis v` vanishes at every
`v ∉ e`. -/
theorem nodalP1Basis_edgeMidpoint_of_notMem {K : SimplicialComplex ℝ E} {e : Finset E}
    (hef : e ∈ K.faces) (hec : e.card = 2) {v : E} (hv : v ∉ e) :
    K.nodalP1Basis v (edgeMidpoint e) = 0 :=
  nodalP1Basis_of_notMem_face hef (edgeMidpoint_mem_convexHull hec) hv

/-- **Disjointness of edge midpoints from vertices**: in any geometric simplicial complex `K`,
the midpoint of a 1-face `e ∈ K.faces` (`e.card = 2`) is never a vertex of `K`. -/
theorem edgeMidpoint_notMem_vertices {K : SimplicialComplex ℝ E} {e : Finset E}
    (hef : e ∈ K.faces) (hec : e.card = 2) :
    edgeMidpoint e ∉ K.vertices := by
  intro hm
  have h1 : K.nodalP1Basis (edgeMidpoint e) (edgeMidpoint e) = 1 :=
    nodalP1Basis_self_of_mem_vertices hm
  by_cases hme : edgeMidpoint e ∈ e
  · have h2 := nodalP1Basis_edgeMidpoint_of_mem hef hec hme
    linarith
  · have h0 := nodalP1Basis_edgeMidpoint_of_notMem hef hec hme
    linarith

/-- **Injectivity of `edgeMidpoint` on edges of a simplicial complex**: distinct 1-faces of `K`
have distinct midpoints. -/
theorem edgeMidpoint_injOn_edges {K : SimplicialComplex ℝ E} {e₁ e₂ : Finset E}
    (h₁f : e₁ ∈ K.faces) (h₂f : e₂ ∈ K.faces) (h₁c : e₁.card = 2) (h₂c : e₂.card = 2)
    (heq : edgeMidpoint e₁ = edgeMidpoint e₂) : e₁ = e₂ := by
  ext v
  refine ⟨fun hv₁ ↦ ?_, fun hv₂ ↦ ?_⟩
  · by_contra hv₂
    have h1 := nodalP1Basis_edgeMidpoint_of_mem h₁f h₁c hv₁
    have h2 := nodalP1Basis_edgeMidpoint_of_notMem h₂f h₂c hv₂
    rw [heq] at h1
    linarith
  · by_contra hv₁
    have h2 := nodalP1Basis_edgeMidpoint_of_mem h₂f h₂c hv₂
    have h1 := nodalP1Basis_edgeMidpoint_of_notMem h₁f h₁c hv₁
    rw [heq] at h1
    linarith

/-- **Green-Bisection Nodal Basis Invariance Theorem**: if `K_fine` refines `K_coarse` on the same
underlying domain `K_fine.space = K_coarse.space` by introducing only midpoints of a set `E_ref` of
coarse edges, then for *every* coarse vertex `v ∈ K_coarse.vertices` not incident to any edge in
`E_ref`, the fine and coarse $P_1$ nodal basis functions of `v` are globally identical on `E`. -/
theorem nodalP1Basis_eq_of_notMem_refined_edges
    {K_coarse K_fine : SimplicialComplex ℝ E} {E_ref : Finset (Finset E)}
    (hspace : K_fine.space = K_coarse.space)
    (hnest : ∀ s' ∈ K_fine.faces, ∃ s ∈ K_coarse.faces, (s' : Set E) ⊆ convexHull ℝ (s : Set E))
    (hE : ∀ e ∈ E_ref, e ∈ K_coarse.faces ∧ e.card = 2)
    (hverts : K_fine.vertices = K_coarse.vertices ∪ edgeMidpoint '' (E_ref : Set (Finset E)))
    {v : E} (hv : v ∈ K_coarse.vertices) (hve : ∀ e ∈ E_ref, v ∉ e) :
    K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v := by
  symm
  refine eq_nodalP1Basis_of_convex_combo
    (fun x hx ↦ nodalP1Basis_of_notMem_space (hspace ▸ hx))
    (fun s' hs' x hx y hy a b ha hb hab ↦ ?_)
    (fun u hu ↦ ?_)
  · obtain ⟨s, hs, hsub⟩ := hnest s' hs'
    have hconv_sub : convexHull ℝ (s' : Set E) ⊆ convexHull ℝ (s : Set E) :=
      convexHull_min hsub (convex_convexHull ℝ (s : Set E))
    exact nodalP1Basis_convex_combo hs (hconv_sub hx) (hconv_sub hy) ha hb hab v
  · have hv_fine : v ∈ K_fine.vertices := by rw [hverts]; exact Or.inl hv
    have hu_cases : u ∈ K_coarse.vertices ∨ u ∈ edgeMidpoint '' (E_ref : Set (Finset E)) := by
      rwa [← Set.mem_union, ← hverts]
    rcases hu_cases with hu_coarse | ⟨e, he, rfl⟩
    · by_cases huv : u = v
      · subst huv
        rw [nodalP1Basis_self_of_mem_vertices hu_coarse, nodalP1Basis_self_of_mem_vertices hv_fine]
      · rw [nodalP1Basis_ne_of_mem_vertices hu_coarse huv, nodalP1Basis_ne_of_mem_vertices hu huv]
    · have he' : e ∈ E_ref := Finset.mem_coe.mp he
      obtain ⟨hef, hec⟩ := hE e he'
      have hne_v : edgeMidpoint e ≠ v := fun h ↦
        edgeMidpoint_notMem_vertices hef hec (h ▸ hv)
      rw [nodalP1Basis_edgeMidpoint_of_notMem hef hec (hve e he'),
        nodalP1Basis_ne_of_mem_vertices hu hne_v]

end EdgeMidpoint

/-! ### 3. 3D Tetrahedral Red–Green Refinement Steps & Unconditional BEK Lemma -/

section SimplicialIncidence
variable {E : Type*}

/-- Edges (`2`-element subfaces) belonging to at least one marked simplex in `R`. -/
noncomputable def refinedEdges (R : Finset (Finset E)) : Finset (Finset E) := by
  classical exact R.biUnion fun T ↦ T.powersetCard 2

@[simp, grind =] theorem mem_refinedEdges {R : Finset (Finset E)} {e : Finset E} :
    e ∈ refinedEdges R ↔ ∃ T ∈ R, e ⊆ T ∧ e.card = 2 := by
  classical simp [refinedEdges, Finset.mem_biUnion, Finset.mem_powersetCard]

theorem refinedEdges_def [DecidableEq E] (R : Finset (Finset E)) :
    refinedEdges R = R.biUnion fun T ↦ T.powersetCard 2 := by
  ext e; simp [mem_refinedEdges, Finset.mem_biUnion, Finset.mem_powersetCard]

@[simp, grind =] theorem refinedEdges_empty : refinedEdges (∅ : Finset (Finset E)) = ∅ := by
  ext e; simp

@[simp, grind =] theorem refinedEdges_singleton (T : Finset E) :
    refinedEdges {T} = T.powersetCard 2 := by
  ext e; simp [Finset.mem_powersetCard]

/-- Union of vertices belonging to at least one marked simplex in `R`. -/
noncomputable def markedVertices (R : Finset (Finset E)) : Finset E := by
  classical exact R.biUnion id

@[simp, grind =] theorem mem_markedVertices {R : Finset (Finset E)} {v : E} :
    v ∈ markedVertices R ↔ ∃ T ∈ R, v ∈ T := by
  classical simp [markedVertices]

theorem markedVertices_def [DecidableEq E] (R : Finset (Finset E)) :
    markedVertices R = R.biUnion id := by
  ext v; simp [mem_markedVertices]

@[simp, grind =] theorem markedVertices_empty : markedVertices (∅ : Finset (Finset E)) = ∅ := by
  ext v; simp

@[simp, grind =] theorem markedVertices_singleton (T : Finset E) :
    markedVertices {T} = T := by
  ext v; simp

/-- **General $d$-Simplicial Vertex–Edge Incidence Inequality**: if every marked simplex `T ∈ R`
has `d + 1` vertices, then `d * (markedVertices R).card ≤ 2 * (refinedEdges R).card`. -/
theorem mul_card_markedVertices_le_two_mul_card_refinedEdges {d : ℕ} {R : Finset (Finset E)}
    (hR : ∀ T ∈ R, T.card = d + 1) :
    d * (markedVertices R).card ≤ 2 * (refinedEdges R).card := by
  classical
  set U := markedVertices R
  set E_R := refinedEdges R
  have hdeg : ∀ v ∈ U, d ≤ (E_R.filter fun e ↦ v ∈ e).card := by
    intro v hv
    obtain ⟨T, hT, hvT⟩ := mem_markedVertices.mp hv
    have hcard_erase : (T.erase v).card = d := by
      rw [Finset.card_erase_of_mem hvT, hR T hT, Nat.add_sub_cancel]
    rw [← hcard_erase]
    refine Finset.card_le_card_of_injOn (fun w ↦ ({v, w} : Finset E)) ?_ ?_
    · intro w hw
      obtain ⟨hwv, hwT⟩ := Finset.mem_erase.mp hw
      change ({v, w} : Finset E) ∈ E_R.filter fun e ↦ v ∈ e
      rw [Finset.mem_filter]
      refine ⟨mem_refinedEdges.mpr ⟨T, hT, ?_, Finset.card_pair hwv.symm⟩, by simp⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzw
      · exact hvT
      · rw [Finset.mem_singleton.mp hzw]; exact hwT
    · intro w₁ hw₁ w₂ _ heq
      have hw₁v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
      have heq' : ({v, w₁} : Finset E) = ({v, w₂} : Finset E) := heq
      have hmem : w₁ ∈ ({v, w₂} : Finset E) := by rw [← heq']; simp
      rcases Finset.mem_insert.mp hmem with rfl | hw₁₂
      · exact (hw₁v rfl).elim
      · exact Finset.mem_singleton.mp hw₁₂
  have hdouble : ∑ v ∈ U, (E_R.filter fun e ↦ v ∈ e).card = 2 * E_R.card := by
    calc ∑ v ∈ U, (E_R.filter fun e ↦ v ∈ e).card
        = ∑ v ∈ U, ∑ e ∈ E_R, if v ∈ e then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]
      _ = ∑ e ∈ E_R, ∑ v ∈ U, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E_R, (U.filter fun v ↦ v ∈ e).card :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ e ∈ E_R, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          obtain ⟨T, hT, heT, hec⟩ := mem_refinedEdges.mp he
          have heU : e ⊆ U := fun v hv ↦ mem_markedVertices.mpr ⟨T, hT, heT hv⟩
          have hfeq : (U.filter fun v ↦ v ∈ e) = e := by
            ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv ↦ heU hv
          rw [hfeq, hec]
      _ = 2 * E_R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc d * U.card
      = ∑ _v ∈ U, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ U, (E_R.filter fun e ↦ v ∈ e).card := Finset.sum_le_sum hdeg
    _ = 2 * E_R.card := hdouble

/-- **3D Tetrahedral Vertex–Edge Incidence Inequality**: if every marked element `T ∈ R` is a
3-simplex (`T.card = 4`), then `3 * (markedVertices R).card ≤ 2 * (refinedEdges R).card`. -/
theorem three_mul_card_markedVertices_le_two_mul_card_refinedEdges {R : Finset (Finset E)}
    (hR : ∀ T ∈ R, T.card = 4) :
    3 * (markedVertices R).card ≤ 2 * (refinedEdges R).card :=
  mul_card_markedVertices_le_two_mul_card_refinedEdges (d := 3) hR

/-- `biUnion` spelling of `mul_card_markedVertices_le_two_mul_card_refinedEdges`. -/
theorem mul_card_biUnion_le_two_mul_card_refinedEdges [DecidableEq E] {d : ℕ}
    {R : Finset (Finset E)} (hR : ∀ T ∈ R, T.card = d + 1) :
    d * (R.biUnion id).card ≤ 2 * (refinedEdges R).card := by
  rw [← markedVertices_def]
  exact mul_card_markedVertices_le_two_mul_card_refinedEdges hR

/-- `biUnion` spelling of `three_mul_card_markedVertices_le_two_mul_card_refinedEdges`. -/
theorem three_mul_card_biUnion_le_two_mul_card_refinedEdges [DecidableEq E]
    {R : Finset (Finset E)} (hR : ∀ T ∈ R, T.card = 4) :
    3 * (R.biUnion id).card ≤ 2 * (refinedEdges R).card := by
  rw [← markedVertices_def]
  exact three_mul_card_markedVertices_le_two_mul_card_refinedEdges hR

end SimplicialIncidence

section RedGreenBEK
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Midpoints of all edges of the marked simplices in `R`. -/
noncomputable def refinedMidpoints (R : Finset (Finset E)) : Finset E := by
  classical exact (refinedEdges R).image edgeMidpoint

@[simp, grind =] theorem mem_refinedMidpoints {R : Finset (Finset E)} {x : E} :
    x ∈ refinedMidpoints R ↔ ∃ e ∈ refinedEdges R, edgeMidpoint e = x := by
  classical simp [refinedMidpoints]

theorem refinedMidpoints_def [DecidableEq E] (R : Finset (Finset E)) :
    refinedMidpoints R = (refinedEdges R).image edgeMidpoint := by
  ext x; simp [mem_refinedMidpoints]

@[simp, grind =] theorem refinedMidpoints_empty :
    refinedMidpoints (∅ : Finset (Finset E)) = ∅ := by
  ext x; simp

@[simp] theorem coe_refinedMidpoints (R : Finset (Finset E)) :
    (refinedMidpoints R : Set E) = edgeMidpoint '' (refinedEdges R : Set (Finset E)) := by
  ext x; simp [mem_refinedMidpoints]

/-- Coarse vertices in `V_coarse` whose $P_1$ nodal basis function changes from `K_coarse` to
`K_fine`. -/
noncomputable def changedNodalVertices (K_coarse K_fine : SimplicialComplex ℝ E)
    (V_coarse : Finset E) : Finset E := by
  classical exact V_coarse.filter fun v ↦ K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v

@[simp, grind =] theorem mem_changedNodalVertices {K_coarse K_fine : SimplicialComplex ℝ E}
    {V_coarse : Finset E} {v : E} :
    v ∈ changedNodalVertices K_coarse K_fine V_coarse ↔
      v ∈ V_coarse ∧ K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v := by
  classical simp [changedNodalVertices]

theorem changedNodalVertices_eq_filter [DecidableEq (E → ℝ)]
    (K_coarse K_fine : SimplicialComplex ℝ E) (V_coarse : Finset E) :
    changedNodalVertices K_coarse K_fine V_coarse =
      V_coarse.filter fun v ↦ K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v := by
  ext v; simp [mem_changedNodalVertices]

/-- Coarse vertices in `V_coarse` whose $P_1$ nodal basis function is unchanged from `K_coarse` to
`K_fine`. -/
noncomputable def unchangedNodalVertices (K_coarse K_fine : SimplicialComplex ℝ E)
    (V_coarse : Finset E) : Finset E := by
  classical exact V_coarse.filter fun v ↦ K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v

@[simp, grind =] theorem mem_unchangedNodalVertices {K_coarse K_fine : SimplicialComplex ℝ E}
    {V_coarse : Finset E} {v : E} :
    v ∈ unchangedNodalVertices K_coarse K_fine V_coarse ↔
      v ∈ V_coarse ∧ K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v := by
  classical simp [unchangedNodalVertices]

/-- Partition identity `|unchangedNodalVertices| + |changedNodalVertices| = |V_coarse|`. -/
theorem card_unchangedNodalVertices_add_changedNodalVertices
    (K_coarse K_fine : SimplicialComplex ℝ E) (V_coarse : Finset E) :
    (unchangedNodalVertices K_coarse K_fine V_coarse).card +
      (changedNodalVertices K_coarse K_fine V_coarse).card = V_coarse.card := by
  classical
  have h := V_coarse.card_filter_add_card_filter_not
    (fun v ↦ K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v)
  have hu : unchangedNodalVertices K_coarse K_fine V_coarse =
      V_coarse.filter (fun v ↦ K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v) := by
    ext v; simp
  have hc : changedNodalVertices K_coarse K_fine V_coarse =
      V_coarse.filter (fun v ↦ ¬ K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v) := by
    ext v; simp
  rwa [← hu, ← hc] at h

/-- Level-`j` Bornemann–Erdmann–Kornhuber smoothing node set on a simplicial hierarchy `(K, V, R)`:
`V 0` at `j = 0`, and `refinedMidpoints (R j) ∪ changedNodalVertices (K (j - 1)) (K j) (V (j - 1))`
at `j ≥ 1`. -/
noncomputable def bekNodalSmoothingNodes (K : ℕ → SimplicialComplex ℝ E) (V : ℕ → Finset E)
    (R : ℕ → Finset (Finset E)) (j : ℕ) : Finset E := by
  classical
  exact Matrix.bekSmoothingNodes V (fun k ↦ refinedMidpoints (R k)) (fun k ↦ (K k).nodalP1Basis) j

@[simp, grind =] theorem bekNodalSmoothingNodes_zero (K : ℕ → SimplicialComplex ℝ E)
    (V : ℕ → Finset E) (R : ℕ → Finset (Finset E)) :
    bekNodalSmoothingNodes K V R 0 = V 0 := by
  classical simp [bekNodalSmoothingNodes]

@[simp, grind =] theorem mem_bekNodalSmoothingNodes_of_pos {K : ℕ → SimplicialComplex ℝ E}
    {V : ℕ → Finset E} {R : ℕ → Finset (Finset E)} {j : ℕ} (hj : 0 < j) {v : E} :
    v ∈ bekNodalSmoothingNodes K V R j ↔
      v ∈ refinedMidpoints (R j) ∨ v ∈ changedNodalVertices (K (j - 1)) (K j) (V (j - 1)) := by
  classical
  simp [bekNodalSmoothingNodes, Matrix.bekSmoothingNodes_of_pos _ _ _ hj,
    Matrix.mem_changedCoarseNodes]

theorem bekNodalSmoothingNodes_eq [DecidableEq E] [DecidableEq (E → ℝ)]
    (K : ℕ → SimplicialComplex ℝ E) (V : ℕ → Finset E) (R : ℕ → Finset (Finset E)) (j : ℕ) :
    bekNodalSmoothingNodes K V R j =
      Matrix.bekSmoothingNodes V (fun k ↦ refinedMidpoints (R k))
        (fun k ↦ (K k).nodalP1Basis) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · ext v
    simp [mem_bekNodalSmoothingNodes_of_pos hj, Matrix.bekSmoothingNodes_of_pos _ _ _ hj,
      Matrix.mem_changedCoarseNodes]

/-- Single-step conforming 3D tetrahedral red–green refinement predicate from `(K_coarse, V_coarse)`
to `(K_fine, V_fine)` driven by a finite set `R` of marked coarse tetrahedra:
both finite vertex sets represent the complex vertices, the domain is preserved, every fine face is
nested in the convex hull of a coarse face, every `T ∈ R` is a 4-vertex coarse face, and green
closure introduces no vertices beyond `refinedMidpoints R`. -/
class IsRedGreenTetrahedralStep (K_coarse K_fine : SimplicialComplex ℝ E)
    (V_coarse V_fine : Finset E) (R : Finset (Finset E)) : Prop where
  /-- `V_coarse` enumerates the vertices of `K_coarse`. -/
  coe_coarse_vertices : (V_coarse : Set E) = K_coarse.vertices
  /-- `V_fine` enumerates the vertices of `K_fine`. -/
  coe_fine_vertices : (V_fine : Set E) = K_fine.vertices
  /-- Conforming refinement preserves the underlying polyhedral domain. -/
  space_eq : K_fine.space = K_coarse.space
  /-- Every fine simplex is contained in the convex hull of some coarse simplex. -/
  nested : ∀ s' ∈ K_fine.faces, ∃ s ∈ K_coarse.faces, (s' : Set E) ⊆ convexHull ℝ (s : Set E)
  /-- Every marked element `T ∈ R` is a 4-vertex face (3-simplex) of `K_coarse`. -/
  marked_tetrahedra : ∀ T ∈ R, T ∈ K_coarse.faces ∧ T.card = 4
  /-- Fine vertices consist strictly of coarse vertices and midpoints of edges of `R` (zero extra
  green-closure vertices). -/
  coe_fine_vertices_eq : (V_fine : Set E) = (V_coarse : Set E) ∪ (refinedMidpoints R : Set E)

@[simp, grind =] theorem isRedGreenTetrahedralStep_iff
    {K_coarse K_fine : SimplicialComplex ℝ E} {V_coarse V_fine : Finset E}
    {R : Finset (Finset E)} :
    IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R ↔
      (V_coarse : Set E) = K_coarse.vertices ∧ (V_fine : Set E) = K_fine.vertices ∧
        K_fine.space = K_coarse.space ∧
        (∀ s' ∈ K_fine.faces, ∃ s ∈ K_coarse.faces, (s' : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
        (∀ T ∈ R, T ∈ K_coarse.faces ∧ T.card = 4) ∧
        (V_fine : Set E) = (V_coarse : Set E) ∪ (refinedMidpoints R : Set E) :=
  ⟨fun h ↦ ⟨h.coe_coarse_vertices, h.coe_fine_vertices, h.space_eq, h.nested,
      h.marked_tetrahedra, h.coe_fine_vertices_eq⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

namespace IsRedGreenTetrahedralStep
variable {K_coarse K_fine : SimplicialComplex ℝ E} {V_coarse V_fine : Finset E}
  {R : Finset (Finset E)}

/-- Leaving `(K, V)` unchanged with `R = ∅` is a valid `IsRedGreenTetrahedralStep`. -/
theorem refl {K : SimplicialComplex ℝ E} {V : Finset E} (hV : (V : Set E) = K.vertices) :
    IsRedGreenTetrahedralStep K K V V ∅ :=
  ⟨hV, hV, rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩, by simp, by simp⟩

/-- Membership characterization of `V_fine` in a red–green step. -/
theorem mem_fine_iff (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) {v : E} :
    v ∈ V_fine ↔ v ∈ V_coarse ∨ v ∈ refinedMidpoints R := by
  rw [← Finset.mem_coe, h.coe_fine_vertices_eq, Set.mem_union, Finset.mem_coe, Finset.mem_coe]

/-- `Finset.union` form of `coe_fine_vertices_eq` under `[DecidableEq E]`. -/
theorem fine_vertices_eq [DecidableEq E]
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    V_fine = V_coarse ∪ refinedMidpoints R := by
  ext v; simp [h.mem_fine_iff]

/-- Every edge in `refinedEdges R` is a 2-vertex face of `K_coarse`. -/
theorem refinedEdges_mem_faces_and_card
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R)
    {e : Finset E} (he : e ∈ refinedEdges R) :
    e ∈ K_coarse.faces ∧ e.card = 2 := by
  obtain ⟨T, hT, heT, hec⟩ := mem_refinedEdges.mp he
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨K_coarse.down_closed (h.marked_tetrahedra T hT).1 heT hne, hec⟩

/-- Newly created edge midpoints `refinedMidpoints R` are disjoint from `V_coarse`. -/
theorem disjoint_refinedMidpoints
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    Disjoint V_coarse (refinedMidpoints R) := by
  refine Finset.disjoint_left.mpr fun x hxV hxm ↦ ?_
  have hxv : x ∈ K_coarse.vertices := by rwa [← h.coe_coarse_vertices, Finset.mem_coe]
  obtain ⟨e, he, rfl⟩ := mem_refinedMidpoints.mp hxm
  obtain ⟨hef, hec⟩ := h.refinedEdges_mem_faces_and_card he
  exact edgeMidpoint_notMem_vertices hef hec hxv

/-- Every refined edge in `refinedEdges R` contributes a distinct midpoint:
`(refinedMidpoints R).card = (refinedEdges R).card`. -/
theorem card_refinedMidpoints
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    (refinedMidpoints R).card = (refinedEdges R).card := by
  classical
  rw [refinedMidpoints_def]
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  obtain ⟨h₁f, h₁c⟩ := h.refinedEdges_mem_faces_and_card he₁
  obtain ⟨h₂f, h₂c⟩ := h.refinedEdges_mem_faces_and_card he₂
  exact edgeMidpoint_injOn_edges h₁f h₂f h₁c h₂c heq

/-- Every vertex of a marked tetrahedron `T ∈ R` belongs to `V_coarse`. -/
theorem markedVertices_subset_coarse
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    markedVertices R ⊆ V_coarse := by
  intro v hv
  obtain ⟨T, hT, hvT⟩ := mem_markedVertices.mp hv
  have hvv : v ∈ K_coarse.vertices :=
    K_coarse.down_closed (h.marked_tetrahedra T hT).1 (Finset.singleton_subset_iff.mpr hvT)
      (Finset.singleton_nonempty v)
  rwa [← h.coe_coarse_vertices, Finset.mem_coe] at hvv

/-- `biUnion` spelling of `markedVertices_subset_coarse`. -/
theorem biUnion_subset_coarse [DecidableEq E]
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    R.biUnion id ⊆ V_coarse := by
  rw [← markedVertices_def]; exact h.markedVertices_subset_coarse

/-- **Green-closure basis invariance on `V_coarse \ markedVertices R`**: every coarse vertex outside
the marked red tetrahedra `R` retains its exact $P_1$ nodal basis function at the fine level. -/
theorem nodalP1Basis_eq_of_notMem_markedVertices
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R)
    {v : E} (hv : v ∈ V_coarse) (hvR : v ∉ markedVertices R) :
    K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v := by
  have hv_vert : v ∈ K_coarse.vertices := by rwa [← h.coe_coarse_vertices, Finset.mem_coe]
  have hverts :
      K_fine.vertices = K_coarse.vertices ∪ edgeMidpoint '' (refinedEdges R : Set (Finset E)) := by
    rw [← h.coe_fine_vertices, h.coe_fine_vertices_eq, h.coe_coarse_vertices, coe_refinedMidpoints]
  refine nodalP1Basis_eq_of_notMem_refined_edges h.space_eq h.nested
    (fun e he ↦ h.refinedEdges_mem_faces_and_card he) hverts hv_vert fun e he hve ↦ hvR ?_
  obtain ⟨T, hT, heT, -⟩ := mem_refinedEdges.mp he
  exact mem_markedVertices.mpr ⟨T, hT, heT hve⟩

/-- `biUnion` spelling of `nodalP1Basis_eq_of_notMem_markedVertices`. -/
theorem nodalP1Basis_eq_of_notMem_biUnion [DecidableEq E]
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R)
    {v : E} (hv : v ∈ V_coarse) (hvR : v ∉ R.biUnion id) :
    K_fine.nodalP1Basis v = K_coarse.nodalP1Basis v := by
  rw [← markedVertices_def] at hvR
  exact h.nodalP1Basis_eq_of_notMem_markedVertices hv hvR

/-- Conversely, every vertex `v ∈ markedVertices R` of a marked red tetrahedron strictly changes its
$P_1$ nodal basis function (`1 / 2` to `0` at an incident bisected edge midpoint). -/
theorem nodalP1Basis_ne_of_mem_markedVertices
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R)
    {v : E} (hvR : v ∈ markedVertices R) :
    K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v := by
  classical
  obtain ⟨T, hT, hvT⟩ := mem_markedVertices.mp hvR
  obtain ⟨hTf, hTc⟩ := h.marked_tetrahedra T hT
  have herase : (T.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hvT, hTc]
    decide
  obtain ⟨w, hw⟩ := herase
  obtain ⟨hwv, hwT⟩ := Finset.mem_erase.mp hw
  have heR : ({v, w} : Finset E) ∈ refinedEdges R := by
    refine mem_refinedEdges.mpr ⟨T, hT, ?_, Finset.card_pair hwv.symm⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzw
    · exact hvT
    · rw [Finset.mem_singleton.mp hzw]; exact hwT
  obtain ⟨hef, hec⟩ := h.refinedEdges_mem_faces_and_card heR
  have hm_fine : edgeMidpoint ({v, w} : Finset E) ∈ K_fine.vertices := by
    rw [← h.coe_fine_vertices, h.coe_fine_vertices_eq, Set.mem_union]
    exact Or.inr (Finset.mem_coe.mpr (mem_refinedMidpoints.mpr ⟨{v, w}, heR, rfl⟩))
  have hmv : edgeMidpoint ({v, w} : Finset E) ≠ v := by
    intro hmv
    apply edgeMidpoint_notMem_vertices hef hec
    rw [hmv, ← h.coe_coarse_vertices]
    exact h.markedVertices_subset_coarse hvR
  intro heq
  have h1 := congr_fun heq (edgeMidpoint ({v, w} : Finset E))
  rw [nodalP1Basis_ne_of_mem_vertices hm_fine hmv,
    nodalP1Basis_edgeMidpoint_of_mem hef hec (by simp)] at h1
  norm_num at h1

/-- `biUnion` spelling of `nodalP1Basis_ne_of_mem_markedVertices`. -/
theorem nodalP1Basis_ne_of_mem_biUnion [DecidableEq E]
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R)
    {v : E} (hvR : v ∈ R.biUnion id) :
    K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v := by
  rw [← markedVertices_def] at hvR
  exact h.nodalP1Basis_ne_of_mem_markedVertices hvR

/-- Exact identification of the coarse vertices whose $P_1$ basis function changes in a 3D
red–green step: they are *precisely* the vertices `markedVertices R` of the marked tetrahedra. -/
theorem changedNodalVertices_eq_markedVertices
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    changedNodalVertices K_coarse K_fine V_coarse = markedVertices R := by
  ext v
  simp only [mem_changedNodalVertices]
  refine ⟨fun ⟨hv, hne⟩ ↦ ?_,
    fun hvR ↦ ⟨h.markedVertices_subset_coarse hvR, h.nodalP1Basis_ne_of_mem_markedVertices hvR⟩⟩
  by_contra hvR
  exact hne (h.nodalP1Basis_eq_of_notMem_markedVertices hv hvR)

/-- **Single-Step Unconditional BEK Closure Inequality**: in any 3D tetrahedral red–green step,
`3 * |changedNodalVertices K_coarse K_fine V_coarse| ≤ 2 * |refinedMidpoints R|`. -/
theorem three_mul_changedNodalVertices_card_le
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    3 * (changedNodalVertices K_coarse K_fine V_coarse).card ≤ 2 * (refinedMidpoints R).card := by
  rw [h.changedNodalVertices_eq_markedVertices, h.card_refinedMidpoints]
  exact three_mul_card_markedVertices_le_two_mul_card_refinedEdges
    fun T hT ↦ (h.marked_tetrahedra T hT).2

/-- `Finset.filter` / `biUnion` spelling of `changedNodalVertices_eq_markedVertices`. -/
theorem filter_nodalP1Basis_ne_eq_biUnion [DecidableEq E] [DecidableEq (E → ℝ)]
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    (V_coarse.filter fun v ↦ K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v) = R.biUnion id := by
  rw [← changedNodalVertices_eq_filter, ← markedVertices_def]
  exact h.changedNodalVertices_eq_markedVertices

/-- `Finset.filter` spelling of `three_mul_changedNodalVertices_card_le`. -/
theorem three_mul_filter_ne_card_le [DecidableEq (E → ℝ)]
    (h : IsRedGreenTetrahedralStep K_coarse K_fine V_coarse V_fine R) :
    3 * (V_coarse.filter fun v ↦ K_fine.nodalP1Basis v ≠ K_coarse.nodalP1Basis v).card ≤
      2 * (refinedMidpoints R).card := by
  rw [← changedNodalVertices_eq_filter]
  exact h.three_mul_changedNodalVertices_card_le

end IsRedGreenTetrahedralStep

/-- Multilevel 3D Bornemann–Erdmann–Kornhuber tetrahedral red–green hierarchy across levels
`0, …, J`, where `V 0` enumerates `(K 0).vertices` and each transition `j - 1 → j` (`1 ≤ j ≤ J`)
is a conforming 3D red–green step driven by `R j`. -/
class IsBEKTetrahedralHierarchy (K : ℕ → SimplicialComplex ℝ E) (V : ℕ → Finset E)
    (R : ℕ → Finset (Finset E)) (J : ℕ) : Prop where
  /-- Level-`0` vertex finset enumerates `(K 0).vertices`. -/
  coe_vertices_zero : (V 0 : Set E) = (K 0).vertices
  /-- Each level transition `1 ≤ j ≤ J` is a conforming 3D red–green tetrahedral step. -/
  step : ∀ j, 0 < j → j ≤ J → IsRedGreenTetrahedralStep (K (j - 1)) (K j) (V (j - 1)) (V j) (R j)

@[simp, grind =] theorem isBEKTetrahedralHierarchy_iff
    {K : ℕ → SimplicialComplex ℝ E} {V : ℕ → Finset E} {R : ℕ → Finset (Finset E)} {J : ℕ} :
    IsBEKTetrahedralHierarchy K V R J ↔
      (V 0 : Set E) = (K 0).vertices ∧
        ∀ j, 0 < j → j ≤ J →
          IsRedGreenTetrahedralStep (K (j - 1)) (K j) (V (j - 1)) (V j) (R j) :=
  ⟨fun h ↦ ⟨h.coe_vertices_zero, h.step⟩, fun ⟨h₀, hs⟩ ↦ ⟨h₀, hs⟩⟩

namespace IsBEKTetrahedralHierarchy
variable {K : ℕ → SimplicialComplex ℝ E} {V : ℕ → Finset E} {R : ℕ → Finset (Finset E)} {J : ℕ}

/-- Truncating a BEK tetrahedral hierarchy to depth `J' ≤ J` preserves it. -/
theorem mono (h : IsBEKTetrahedralHierarchy K V R J) {J' : ℕ} (hJ' : J' ≤ J) :
    IsBEKTetrahedralHierarchy K V R J' :=
  ⟨h.coe_vertices_zero, fun j h0 hj ↦ h.step j h0 (hj.trans hJ')⟩

/-- Every level `0 ≤ j ≤ J` satisfies `(V j : Set E) = (K j).vertices`. -/
theorem coe_vertices (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ} (hj : j ≤ J) :
    (V j : Set E) = (K j).vertices := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact h.coe_vertices_zero
  · exact (h.step j h0 hj).coe_fine_vertices

/-- Any `f : ℕ → Finset E` agreeing with `refinedMidpoints (R j)` on `1 ≤ j ≤ J` forms a
`Matrix.IsMultilevelNodeHierarchy V f J`. -/
theorem isMultilevelNodeHierarchy_of_eq [DecidableEq E] (h : IsBEKTetrahedralHierarchy K V R J)
    {f : ℕ → Finset E} (hf : ∀ j, 0 < j → j ≤ J → f j = refinedMidpoints (R j)) :
    Matrix.IsMultilevelNodeHierarchy V f J := by
  rw [Matrix.isMultilevelNodeHierarchy_iff]
  refine ⟨fun j h0 hj ↦ ?_, fun j h0 hj ↦ ?_⟩
  · rw [hf j h0 hj]
    exact (h.step j h0 hj).disjoint_refinedMidpoints
  · rw [hf j h0 hj]
    exact (h.step j h0 hj).fine_vertices_eq

/-- Every 3D BEK tetrahedral hierarchy induces `Matrix.IsMultilevelNodeHierarchy` with fine nodes
`fun j ↦ refinedMidpoints (R j)`. -/
theorem isMultilevelNodeHierarchy [DecidableEq E] (h : IsBEKTetrahedralHierarchy K V R J) :
    Matrix.IsMultilevelNodeHierarchy V (fun j ↦ refinedMidpoints (R j)) J :=
  h.isMultilevelNodeHierarchy_of_eq fun _ _ _ ↦ rfl

/-- At every refinement level `1 ≤ j ≤ J`, `changedNodalVertices` equals `markedVertices (R j)`. -/
theorem changedNodalVertices_eq_markedVertices (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    changedNodalVertices (K (j - 1)) (K j) (V (j - 1)) = markedVertices (R j) :=
  (h.step j h0 hj).changedNodalVertices_eq_markedVertices

/-- **Unconditional BEK Levelwise Closure Bound**: for every `1 ≤ j ≤ J`,
`3 * |changedNodalVertices (K (j - 1)) (K j) (V (j - 1))| ≤ 2 * |refinedMidpoints (R j)|`. -/
theorem three_mul_changedNodalVertices_card_le (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    3 * (changedNodalVertices (K (j - 1)) (K j) (V (j - 1))).card ≤
      2 * (refinedMidpoints (R j)).card :=
  (h.step j h0 hj).three_mul_changedNodalVertices_card_le

/-- At every refined level `1 ≤ j ≤ J`, `refinedMidpoints (R j)` is contained in
`bekNodalSmoothingNodes K V R j`. -/
theorem refinedMidpoints_subset_bekNodalSmoothingNodes {j : ℕ} (h0 : 0 < j) :
    refinedMidpoints (R j) ⊆ bekNodalSmoothingNodes K V R j :=
  fun _ hv ↦ (mem_bekNodalSmoothingNodes_of_pos h0).mpr (Or.inl hv)

/-- At every refined level `1 ≤ j ≤ J`, `bekNodalSmoothingNodes K V R j` is contained in `V j`. -/
theorem bekNodalSmoothingNodes_subset_vertices (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    bekNodalSmoothingNodes K V R j ⊆ V j := by
  intro v hv
  rcases (mem_bekNodalSmoothingNodes_of_pos h0).mp hv with hmid | hchg
  · exact (h.step j h0 hj).mem_fine_iff.mpr (Or.inr hmid)
  · exact (h.step j h0 hj).mem_fine_iff.mpr (Or.inl (mem_changedNodalVertices.mp hchg).1)

/-- Exact cardinality of `bekNodalSmoothingNodes K V R j` at refined level `1 ≤ j ≤ J`. -/
theorem bekNodalSmoothingNodes_card (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    (bekNodalSmoothingNodes K V R j).card =
      ((V j).card - (V (j - 1)).card) +
        (changedNodalVertices (K (j - 1)) (K j) (V (j - 1))).card := by
  classical
  rw [bekNodalSmoothingNodes_eq,
    Matrix.bekSmoothingNodes_card (fun k ↦ (K k).nodalP1Basis) h.isMultilevelNodeHierarchy h0 hj,
    Matrix.changedCoarseNodes_def, ← changedNodalVertices_eq_filter]

section ChangedCoarseAPI
variable [DecidableEq E] [DecidableEq (E → ℝ)]

/-- At every refinement level `1 ≤ j ≤ J`, `Matrix.changedCoarseNodes` equals `(R j).biUnion id`. -/
theorem changedCoarseNodes_eq_biUnion (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    Matrix.changedCoarseNodes V (fun k ↦ (K k).nodalP1Basis) j = (R j).biUnion id := by
  rw [Matrix.changedCoarseNodes_def]
  exact (h.step j h0 hj).filter_nodalP1Basis_ne_eq_biUnion

/-- Coarse nodes with modified $P_1$ basis functions at level `j` lie in `(R j).biUnion id`. -/
theorem changedCoarseNodes_subset (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    Matrix.changedCoarseNodes V (fun k ↦ (K k).nodalP1Basis) j ⊆ (R j).biUnion id :=
  (h.changedCoarseNodes_eq_biUnion h0 hj).subset

/-- Unchanged coarse nodes at level `j` equal `V (j - 1) \ (R j).biUnion id`. -/
theorem unchangedCoarseNodes_eq_sdiff (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    Matrix.unchangedCoarseNodes V (fun k ↦ (K k).nodalP1Basis) j =
      V (j - 1) \ (R j).biUnion id := by
  ext v
  rw [Matrix.mem_unchangedCoarseNodes, Finset.mem_sdiff, ← h.changedCoarseNodes_eq_biUnion h0 hj,
    Matrix.mem_changedCoarseNodes]
  tauto

omit [DecidableEq E] in
/-- **Unconditional BEK Levelwise Closure Bound**: for every `1 ≤ j ≤ J`,
`3 * |changedCoarseNodes_j| ≤ 2 * |refinedMidpoints (R j)|`. -/
theorem three_mul_changedCoarseNodes_card_le (h : IsBEKTetrahedralHierarchy K V R J) {j : ℕ}
    (h0 : 0 < j) (hj : j ≤ J) :
    3 * (Matrix.changedCoarseNodes V (fun k ↦ (K k).nodalP1Basis) j).card ≤
      2 * (refinedMidpoints (R j)).card := by
  rw [Matrix.changedCoarseNodes_def]
  exact (h.step j h0 hj).three_mul_filter_ne_card_le

/-- **Unconditional BEK Optimal Smoothing Complexity (`ℕ`, general `f`)**: for any `f` agreeing
with `refinedMidpoints (R j)` on `1 ≤ j ≤ J`,
`3 * ∑_{j=0}^J |bekSmoothingNodes_j| ≤ 5 * |V J| - 2 * |V 0|`. -/
theorem bekSmoothingNodes_sum_bound_nat_of_eq (h : IsBEKTetrahedralHierarchy K V R J)
    {f : ℕ → Finset E} (hf : ∀ j, 0 < j → j ≤ J → f j = refinedMidpoints (R j)) :
    3 * ∑ j ∈ Finset.range (J + 1),
        (Matrix.bekSmoothingNodes V f (fun k ↦ (K k).nodalP1Basis) j).card ≤
      5 * (V J).card - 2 * (V 0).card := by
  have hH := h.isMultilevelNodeHierarchy_of_eq hf
  refine Matrix.bek_smoothing_sum_bound_nat
    (c := Matrix.changedCoarseNodes V (fun k ↦ (K k).nodalP1Basis))
    hH (by rw [Matrix.bekSmoothingNodes_zero])
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hc := Matrix.bekSmoothingNodes_card (fun k ↦ (K k).nodalP1Basis) hH h1 h2
    rw [← hH.fineNodes_card_eq_sub h1 h2] at hc
    exact hc.le
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    rw [hf j h1 h2]
    exact h.three_mul_changedCoarseNodes_card_le h1 h2

/-- **Unconditional BEK Optimal Smoothing Complexity (`ℕ`)**:
`3 * ∑_{j=0}^J |bekSmoothingNodes_j| ≤ 5 * |V J| - 2 * |V 0|`. -/
theorem bekSmoothingNodes_sum_bound_nat (h : IsBEKTetrahedralHierarchy K V R J) :
    3 * ∑ j ∈ Finset.range (J + 1),
        (Matrix.bekSmoothingNodes V (fun k ↦ refinedMidpoints (R k))
          (fun k ↦ (K k).nodalP1Basis) j).card ≤
      5 * (V J).card - 2 * (V 0).card :=
  h.bekSmoothingNodes_sum_bound_nat_of_eq fun _ _ _ ↦ rfl

/-- **Unconditional BEK Optimal Smoothing Complexity (`ℝ`, general `f`)**:
`∑_{j=0}^J |bekSmoothingNodes_j| ≤ (5 / 3) |V J| - (2 / 3) |V 0|`. -/
theorem bekSmoothingNodes_sum_bound_of_eq (h : IsBEKTetrahedralHierarchy K V R J)
    {f : ℕ → Finset E} (hf : ∀ j, 0 < j → j ≤ J → f j = refinedMidpoints (R j)) :
    ∑ j ∈ Finset.range (J + 1),
        ((Matrix.bekSmoothingNodes V f (fun k ↦ (K k).nodalP1Basis) j).card : ℝ) ≤
      (5 / 3 : ℝ) * ((V J).card : ℝ) - (2 / 3 : ℝ) * ((V 0).card : ℝ) := by
  refine Matrix.bekSmoothingNodes_sum_bound (fun k ↦ (K k).nodalP1Basis)
    (h.isMultilevelNodeHierarchy_of_eq hf) fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  rw [hf j h1 h2]
  exact h.three_mul_changedCoarseNodes_card_le h1 h2

/-- **Unconditional BEK Optimal Smoothing Complexity (`ℝ`)**:
`∑_{j=0}^J |bekSmoothingNodes_j| ≤ (5 / 3) |V J| - (2 / 3) |V 0|`. -/
theorem bekSmoothingNodes_sum_bound (h : IsBEKTetrahedralHierarchy K V R J) :
    ∑ j ∈ Finset.range (J + 1),
        ((Matrix.bekSmoothingNodes V (fun k ↦ refinedMidpoints (R k))
          (fun k ↦ (K k).nodalP1Basis) j).card : ℝ) ≤
      (5 / 3 : ℝ) * ((V J).card : ℝ) - (2 / 3 : ℝ) * ((V 0).card : ℝ) :=
  h.bekSmoothingNodes_sum_bound_of_eq fun _ _ _ ↦ rfl

/-- **Strict BEK Optimal Smoothing Complexity (general `f`)**: when `(V 0).Nonempty`,
`∑_{j=0}^J |bekSmoothingNodes_j| < (5 / 3) |V J|`. -/
theorem bekSmoothingNodes_sum_lt_of_eq (h : IsBEKTetrahedralHierarchy K V R J)
    (hne : (V 0).Nonempty) {f : ℕ → Finset E}
    (hf : ∀ j, 0 < j → j ≤ J → f j = refinedMidpoints (R j)) :
    ∑ j ∈ Finset.range (J + 1),
        ((Matrix.bekSmoothingNodes V f (fun k ↦ (K k).nodalP1Basis) j).card : ℝ) <
      (5 / 3 : ℝ) * ((V J).card : ℝ) := by
  have hle := h.bekSmoothingNodes_sum_bound_of_eq hf
  have hpos : (0 : ℝ) < ((V 0).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  linarith

/-- **Strict BEK Optimal Smoothing Complexity**: when `(V 0).Nonempty`,
`∑_{j=0}^J |bekSmoothingNodes_j| < (5 / 3) |V J|`. -/
theorem bekSmoothingNodes_sum_lt (h : IsBEKTetrahedralHierarchy K V R J) (hne : (V 0).Nonempty) :
    ∑ j ∈ Finset.range (J + 1),
        ((Matrix.bekSmoothingNodes V (fun k ↦ refinedMidpoints (R k))
          (fun k ↦ (K k).nodalP1Basis) j).card : ℝ) <
      (5 / 3 : ℝ) * ((V J).card : ℝ) :=
  h.bekSmoothingNodes_sum_lt_of_eq hne fun _ _ _ ↦ rfl

end ChangedCoarseAPI

/-- **Unconditional BEK Optimal Smoothing Complexity (`ℕ`, `DecidableEq`-free)**:
`3 * ∑_{j=0}^J |bekNodalSmoothingNodes K V R j| ≤ 5 * |V J| - 2 * |V 0|`. -/
theorem bekNodalSmoothingNodes_sum_bound_nat (h : IsBEKTetrahedralHierarchy K V R J) :
    3 * ∑ j ∈ Finset.range (J + 1), (bekNodalSmoothingNodes K V R j).card ≤
      5 * (V J).card - 2 * (V 0).card := by
  classical
  simp_rw [bekNodalSmoothingNodes_eq]
  exact h.bekSmoothingNodes_sum_bound_nat

/-- **Unconditional BEK Optimal Smoothing Complexity (`ℝ`, `DecidableEq`-free)**:
`∑_{j=0}^J |bekNodalSmoothingNodes K V R j| ≤ (5 / 3) * |V J| - (2 / 3) * |V 0|`. -/
theorem bekNodalSmoothingNodes_sum_bound (h : IsBEKTetrahedralHierarchy K V R J) :
    ∑ j ∈ Finset.range (J + 1), ((bekNodalSmoothingNodes K V R j).card : ℝ) ≤
      (5 / 3 : ℝ) * ((V J).card : ℝ) - (2 / 3 : ℝ) * ((V 0).card : ℝ) := by
  classical
  simp_rw [bekNodalSmoothingNodes_eq]
  exact h.bekSmoothingNodes_sum_bound

/-- **Strict BEK Optimal Smoothing Complexity (`DecidableEq`-free)**: when `(V 0).Nonempty`,
`∑_{j=0}^J |bekNodalSmoothingNodes K V R j| < (5 / 3) * |V J|`. -/
theorem bekNodalSmoothingNodes_sum_lt (h : IsBEKTetrahedralHierarchy K V R J)
    (hne : (V 0).Nonempty) :
    ∑ j ∈ Finset.range (J + 1), ((bekNodalSmoothingNodes K V R j).card : ℝ) <
      (5 / 3 : ℝ) * ((V J).card : ℝ) := by
  classical
  simp_rw [bekNodalSmoothingNodes_eq]
  exact h.bekSmoothingNodes_sum_lt hne

end IsBEKTetrahedralHierarchy
end RedGreenBEK

/-! ### 4. Affine Separation and Concrete Geometric 3D / 2D Witnesses -/

section AffineSeparation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Affine Hyperplane Separation for Simplices**: if an affine functional `ℓ : E →ᵃ[ℝ] ℝ`
satisfies `ℓ ≤ c` on `s`, `c ≤ ℓ` on `t`, and every vertex of `s` on the hyperplane `ℓ v = c`
belongs to `t`, then `convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)` lies inside
`convexHull ℝ (s ∩ t : Set E)`. -/
theorem inter_convexHull_subset_of_affine_sep {s t : Finset E} (ℓ : E →ᵃ[ℝ] ℝ) (c : ℝ)
    (hs : ∀ v ∈ s, ℓ v ≤ c) (ht : ∀ w ∈ t, c ≤ ℓ w) (heq : ∀ v ∈ s, ℓ v = c → v ∈ t) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := by
  classical
  have hconv : ∀ (u : Finset E) (w : E → ℝ), (∀ z ∈ u, 0 ≤ w z) → ∑ z ∈ u, w z = 1 →
      ℓ (∑ z ∈ u, w z • z) = ∑ z ∈ u, w z * ℓ z :=
    fun u w hw0 hw1 ↦ map_sum_smul_of_convex_combo convex_univ
      (fun x _ y _ a b _ _ hab ↦ by
        have hline : a • x + b • y = AffineMap.lineMap x y b := by
          rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
        rw [hline, ℓ.apply_lineMap, AffineMap.lineMap_apply_ring,
          show 1 - b = a by linarith, add_comm])
      u hw0 hw1 fun _ _ ↦ Set.mem_univ _
  rintro x ⟨hxs, hxt⟩
  obtain ⟨ws, hws0, hws1, rfl⟩ := Finset.mem_convexHull'.mp hxs
  obtain ⟨wt, hwt0, hwt1, hxt_eq⟩ := Finset.mem_convexHull'.mp hxt
  have hge : c ≤ ℓ (∑ v ∈ s, ws v • v) := by
    rw [← hxt_eq, hconv t wt hwt0 hwt1]
    calc c = ∑ w ∈ t, wt w * c := by rw [← Finset.sum_mul, hwt1, one_mul]
      _ ≤ ∑ w ∈ t, wt w * ℓ w :=
          Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (ht w hw) (hwt0 w hw)
  have hsum_zero : ∑ v ∈ s, ws v * (c - ℓ v) = 0 := by
    have hle : ∑ v ∈ s, ws v * (c - ℓ v) ≤ 0 := by
      have hexp : ∑ v ∈ s, ws v * (c - ℓ v) = c - ℓ (∑ v ∈ s, ws v • v) := by
        rw [hconv s ws hws0 hws1]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hws1, one_mul]
      linarith
    exact le_antisymm hle (Finset.sum_nonneg fun v hv ↦
      mul_nonneg (hws0 v hv) (sub_nonneg.mpr (hs v hv)))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
    mul_nonneg (hws0 v hv) (sub_nonneg.mpr (hs v hv))).mp hsum_zero
  set s' := s.filter fun v ↦ ws v ≠ 0
  have hs'1 : ∑ v ∈ s', ws v = 1 := by
    rw [← hws1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnv ↦ by
      simp only [s', Finset.mem_filter, hv, true_and, not_not] at hnv
      exact hnv
  have hs'x : ∑ v ∈ s, ws v • v = ∑ v ∈ s', ws v • v := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnv ↦ ?_
    simp only [s', Finset.mem_filter, hv, true_and, not_not] at hnv
    simp [hnv]
  rw [hs'x]
  refine (convex_convexHull ℝ ((s : Set E) ∩ t)).sum_mem
    (fun v hv ↦ hws0 v (Finset.filter_subset _ _ hv)) hs'1 fun v hv ↦ ?_
  obtain ⟨hvs, hwsv⟩ := Finset.mem_filter.mp hv
  have hvc : ℓ v = c := by
    rcases mul_eq_zero.mp (hterm v hvs) with h0 | h0
    · exact (hwsv h0).elim
    · linarith
  exact subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hvs, heq v hvs hvc⟩

end AffineSeparation

end Geometry.SimplicialComplex
