module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import Mathlib.Analysis.Normed.Lp.PiLp

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial, Prism, and Polytopal Meshes, Broken Sobolev Spaces, and DG Jump Calculus

Paper-independent textbook foundations for simplicial, tensor-product, prism, and general polytopal
finite element meshes `𝒯_h` on open domains `Ω ⊆ ℝ^d`, prism and tensor-product polynomial
hierarchies `P_k / Q_k`, broken Sobolev spaces `H^m(𝒯_h)` and fractional broken Gagliardo
seminorms `H^s(𝒯_h)`, interior and boundary face jump `⟦·⟧` and average `{{·}}` operators, and
mesh-aggregated discrete trace, polynomial inverse, and broken Bramble–Hilbert inequalities
(Arnold, Brezzi, Cockburn, and Marini, *SIAM J. Numer. Anal.* 39 (2002), 1749–1779; Di Pietro and
Ern, *Mathematical Aspects of Discontinuous Galerkin Methods*, Springer, 2012; Brenner and Scott,
*The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008):

1. **Quasi-uniformity of polytopal meshes and prism elements**: global quasi-uniformity
   `PaperLib.HybridHighOrder.PolytopalMesh.IsQuasiUniform` with separation from shape-regularity,
   prism projections/lifts on `ℝ^{d+1}`, open and closed prism elements `openPrism` and
   `closedPrism` with exact Euclidean diameter `√(diam(T)² + (b - a)²)`, and the prism polynomial
   hierarchy sandwiching `P_{min(k₁, k₂)} ⊆ P_{k₁}(ℝ^d) ⊗ P_{k₂}(ℝ) ⊆ P_{k₁+k₂} ⊆ Q_{k₁+k₂}`.
2. **Open cell partitions and broken Sobolev spaces `H^m(𝒯_h)` and `H^s(𝒯_h)`**: measurable
   open cell partitions `IsOpenCellPartition` (including conforming simplicial meshes), broken
   `L²`-Sobolev Banach/Hilbert spaces `BrokenWkp`, broken seminorms `brokenSobolevSeminorm`,
   the isometric restriction `toBrokenWkpLI : W^{m,2}(Ω) →ₗᵢ[ℝ] H^m(𝒯_h)`, and fractional broken
   Slobodeckij seminorms `brokenSlobodeckijEnergy`.
3. **Interior/boundary face jump `⟦·⟧` and average `{{·}}` operators and broken Green formula**:
   scalar normal jumps, averages, normal flux jumps, the algebraic DG magic product identity, and
   exact multi-dimensional conforming-mesh facet summation and elementwise integration by parts.
4. **Mesh-aggregated discrete trace, polynomial inverse, and broken Bramble–Hilbert bounds**:
   global interior-jump and boundary-trace `L²` inequalities on `(σ, Q)`-conforming simplicial
   meshes, broken `H^k`-to-`L²` polynomial inverse estimates, and broken `O(h^{m-j})` polynomial
   approximation rates on `BrokenWkp`.

## Main declarations

- **Polytopal quasi-uniformity & prism elements**:
  `PaperLib.HybridHighOrder.PolytopalMesh.IsQuasiUniform`,
  `PaperLib.FiniteElement.gradedTwoIntervalMesh`, `PaperLib.FiniteElement.prismBaseProj`,
  `PaperLib.FiniteElement.prismFiberProj`, `PaperLib.FiniteElement.prismLift`,
  `PaperLib.FiniteElement.openPrism`, `PaperLib.FiniteElement.closedPrism`,
  `PaperLib.FiniteElement.diam_closedPrism`, `PaperLib.FiniteElement.prismPolySubmodule`.
- **Open cell partitions & broken Sobolev spaces**:
  `PaperLib.FiniteElement.IsOpenCellPartition`,
  `PaperLib.FiniteElement.IsConformingMesh.isOpenCellPartition`,
  `PaperLib.FiniteElement.BrokenWkp`, `PaperLib.FiniteElement.brokenSobolevSeminorm`,
  `PaperLib.FiniteElement.toBrokenWkpL`, `PaperLib.FiniteElement.toBrokenWkpLI`,
  `PaperLib.FiniteElement.brokenSlobodeckijEnergy`.
- **Face jump & average calculus**:
  `PaperLib.FiniteElement.scalarJump`, `PaperLib.FiniteElement.scalarNormalJump`,
  `PaperLib.FiniteElement.faceAverage`, `PaperLib.FiniteElement.normalFluxJump`,
  `PaperLib.FiniteElement.dgMagicProduct_eq`,
  `PaperLib.FiniteElement.IsConformingMesh.sum_facets_eq_dgJumpAverage_add_boundary`,
  `PaperLib.FiniteElement.IsConformingMesh.broken_green_dgJumpAverage`.
- **Mesh-aggregated discrete trace, inverse, and Bramble–Hilbert inequalities**:
  `PaperLib.FiniteElement.IsConformingMesh.sum_interiorJump_add_boundaryTrace_sq_le`,
  `PaperLib.FiniteElement.IsConformingMesh.sum_inv_meshDiam_interiorJump_add_boundaryTrace_sq_le`,
  `PaperLib.FiniteElement.exists_broken_box_inverse_ineq`,
  `PaperLib.FiniteElement.exists_broken_box_brambleHilbert_approx`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Quasi-Uniformity of Polytopal Meshes -/

namespace PaperLib.HybridHighOrder.PolytopalMesh

open _root_.HybridHighOrder (PolytopalMesh)

section QuasiUniform

variable {Cell Face : Type*}

/-- Global `Q`-quasi-uniformity of a polytopal mesh `M`: `1 ≤ Q` and every pair of cell diameters
satisfies `h_{K₁} ≤ Q h_{K₂}`. -/
def IsQuasiUniform (M : PolytopalMesh Cell Face) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ ∀ K₁ K₂ : Cell, M.cellDiam K₁ ≤ Q * M.cellDiam K₂

theorem isQuasiUniform_def (M : PolytopalMesh Cell Face) (Q : ℝ) :
    IsQuasiUniform M Q = (1 ≤ Q ∧ ∀ K₁ K₂ : Cell, M.cellDiam K₁ ≤ Q * M.cellDiam K₂) := by rfl

@[grind =]
theorem isQuasiUniform_iff (M : PolytopalMesh Cell Face) {Q : ℝ} :
    IsQuasiUniform M Q ↔ 1 ≤ Q ∧ ∀ K₁ K₂ : Cell, M.cellDiam K₁ ≤ Q * M.cellDiam K₂ := by rfl

/-- A `Q`-quasi-uniform polytopal mesh satisfies `1 ≤ Q`. -/
theorem IsQuasiUniform.one_le {M : PolytopalMesh Cell Face} {Q : ℝ} (h : IsQuasiUniform M Q) :
    1 ≤ Q := h.1

/-- A `Q`-quasi-uniform polytopal mesh has strictly positive constant `0 < Q`. -/
theorem IsQuasiUniform.pos {M : PolytopalMesh Cell Face} {Q : ℝ} (h : IsQuasiUniform M Q) :
    0 < Q := zero_lt_one.trans_le h.1

/-- Pairwise cell-diameter comparison under `IsQuasiUniform`. -/
theorem IsQuasiUniform.cellDiam_le_mul {M : PolytopalMesh Cell Face} {Q : ℝ}
    (h : IsQuasiUniform M Q) (K₁ K₂ : Cell) : M.cellDiam K₁ ≤ Q * M.cellDiam K₂ :=
  h.2 K₁ K₂

/-- Monotonicity of `IsQuasiUniform` in the quasi-uniformity constant `Q`. -/
theorem IsQuasiUniform.mono {M : PolytopalMesh Cell Face} {Q Q' : ℝ}
    (h : IsQuasiUniform M Q) (hle : Q ≤ Q') : IsQuasiUniform M Q' :=
  ⟨h.1.trans hle, fun K₁ K₂ ↦ (h.2 K₁ K₂).trans
    (mul_le_mul_of_nonneg_right hle (M.cellDiam_pos K₂).le)⟩

/-- On a finite nonempty cell set, `Q`-quasi-uniformity is equivalent to `h ≤ Q h_K` for every
cell `K`. -/
theorem isQuasiUniform_iff_meshSize_le [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) {Q : ℝ} :
    IsQuasiUniform M Q ↔ 1 ≤ Q ∧ ∀ K : Cell, M.meshSize ≤ Q * M.cellDiam K := by
  rw [isQuasiUniform_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K ↦ M.meshSize_le_iff.mpr fun K₁ ↦ h K₁ K,
    fun h K₁ K₂ ↦ (M.cellDiam_le_meshSize K₁).trans (h K₂)⟩

/-- Under `IsQuasiUniform`, the global mesh size satisfies `h ≤ Q h_K` for every cell `K`. -/
theorem IsQuasiUniform.meshSize_le_mul_cellDiam [Fintype Cell] [Nonempty Cell]
    {M : PolytopalMesh Cell Face} {Q : ℝ} (h : IsQuasiUniform M Q) (K : Cell) :
    M.meshSize ≤ Q * M.cellDiam K :=
  ((isQuasiUniform_iff_meshSize_le M).mp h).2 K

/-- Inverse cell-diameter bound `h_K⁻¹ ≤ Q * h⁻¹` under `IsQuasiUniform`. -/
theorem IsQuasiUniform.cellDiam_inv_le_mul_meshSize_inv [Fintype Cell] [Nonempty Cell]
    {M : PolytopalMesh Cell Face} {Q : ℝ} (h : IsQuasiUniform M Q) (K : Cell) :
    (M.cellDiam K)⁻¹ ≤ Q * M.meshSize⁻¹ := by
  have hK : 0 < M.cellDiam K := M.cellDiam_pos K
  have hh : 0 < M.meshSize := M.meshSize_pos
  rw [inv_le_iff_one_le_mul₀ hK]
  calc (1 : ℝ) = M.meshSize * M.meshSize⁻¹ := (mul_inv_cancel₀ hh.ne').symm
    _ ≤ (Q * M.cellDiam K) * M.meshSize⁻¹ :=
        mul_le_mul_of_nonneg_right (h.meshSize_le_mul_cellDiam K) (inv_nonneg.mpr hh.le)
    _ = Q * M.meshSize⁻¹ * M.cellDiam K := by ring

end QuasiUniform

end PaperLib.HybridHighOrder.PolytopalMesh

namespace PaperLib.FiniteElement

open _root_.FiniteElement

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section PolytopalExamples

/-- The uniform `N`-subinterval mesh on `(0, 1)` is `1`-quasi-uniform. -/
theorem isQuasiUniform_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    PaperLib.HybridHighOrder.PolytopalMesh.IsQuasiUniform
      (_root_.HybridHighOrder.uniformIntervalMesh N hN) 1 := by
  refine ⟨le_rfl, fun i j ↦ ?_⟩
  simp [_root_.HybridHighOrder.cellDiam_uniformIntervalMesh]

/-- The uniform `N × N` Cartesian square mesh on `(0, 1)²` is `1`-quasi-uniform. -/
theorem isQuasiUniform_cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    PaperLib.HybridHighOrder.PolytopalMesh.IsQuasiUniform
      (_root_.HybridHighOrder.cartesianSquareMesh N hN) 1 := by
  refine ⟨le_rfl, fun _ _ ↦ ?_⟩
  simp [_root_.HybridHighOrder.cellDiam_cartesianSquareMesh]

/-- Two-cell graded 1D polytopal mesh on `(0, ε)` and `(ε, 1)` (`0 < ε < 1`), separating global
quasi-uniformity from shape-regularity in one dimension. -/
@[expose] def gradedTwoIntervalMesh {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    _root_.HybridHighOrder.PolytopalMesh (Fin 2) (Fin 3) where
  interiorFaces := {1}
  cellFaces i := if i = 0 then {0, 1} else {1, 2}
  cellDiam i := if i = 0 then ε else 1 - ε
  faceDiam j := if j = 0 then ε else if j = 1 then min ε (1 - ε) else 1 - ε
  cellDiam_pos i := by
    fin_cases i
    · simpa using hε0
    · simpa using hε1
  faceDiam_pos j := by
    fin_cases j
    · simpa using hε0
    · simpa using ⟨hε0, hε1⟩
    · simpa using hε1

/-- Every two-cell graded interval mesh with `0 < ε ≤ 1 / 2` is `(ε / (1 - ε))`-shape-regular. -/
theorem isShapeRegular_gradedTwoIntervalMesh {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let hε1 : ε < 1 := by linarith
    (gradedTwoIntervalMesh hε0 hε1).IsShapeRegular (ε / (1 - ε)) := by
  intro hε1
  have h1ε : 0 < 1 - ε := by linarith
  have hmin : min ε (1 - ε) = ε := min_eq_left (by linarith)
  have hratio_le : ε / (1 - ε) ≤ 1 := (div_le_one h1ε).mpr (by linarith)
  refine ⟨div_pos hε0 h1ε, fun K F hF ↦ ?_⟩
  fin_cases K <;> fin_cases F
  · simpa [gradedTwoIntervalMesh] using mul_le_of_le_one_left hε0.le hratio_le
  · simpa [gradedTwoIntervalMesh, hmin] using mul_le_of_le_one_left hε0.le hratio_le
  · simp [gradedTwoIntervalMesh] at hF
  · simp [gradedTwoIntervalMesh] at hF
  · simpa [gradedTwoIntervalMesh, hmin, div_mul_cancel₀ _ h1ε.ne'] using (by linarith : ε ≤ 1 - ε)
  · simpa [gradedTwoIntervalMesh] using mul_le_of_le_one_left h1ε.le hratio_le

/-- When `(1 - ε) > Q * ε`, `gradedTwoIntervalMesh` fails `Q`-quasi-uniformity, separating bounded
mesh grading from uniform global quasi-uniformity. -/
theorem not_isQuasiUniform_gradedTwoIntervalMesh {ε Q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hQ : Q * ε < 1 - ε) :
    ¬ PaperLib.HybridHighOrder.PolytopalMesh.IsQuasiUniform (gradedTwoIntervalMesh hε0 hε1) Q := by
  intro hqu
  have hle := hqu.cellDiam_le_mul 1 0
  simp [gradedTwoIntervalMesh] at hle
  linarith

end PolytopalExamples

/-! ### 2. Prism Elements and the `P_k` / Prism / `Q_k` Polynomial Hierarchy -/

section PrismElements

variable {d : ℕ}

/-- Orthogonal projection `ℝ^{d+1} →L[ℝ] ℝ^d` onto the first `d` coordinates (the simplicial base
of a `(d+1)`-dimensional prism). -/
def prismBaseProj : Euc[d + 1] →L[ℝ] Euc[d] :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin d ↦ ContinuousLinearMap.proj i.castSucc).comp
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap)

theorem prismBaseProj_def :
    prismBaseProj (d := d) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.pi fun i : Fin d ↦ ContinuousLinearMap.proj i.castSucc).comp
          (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem prismBaseProj_apply (x : Euc[d + 1]) (i : Fin d) :
    prismBaseProj x i = x i.castSucc := by rfl

/-- Orthogonal projection `ℝ^{d+1} →L[ℝ] ℝ` onto the vertical `(d+1)`-st fiber coordinate. -/
def prismFiberProj : Euc[d + 1] →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)

theorem prismFiberProj_def :
    prismFiberProj (d := d) = EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d) := by rfl

@[simp, grind =]
theorem prismFiberProj_apply (x : Euc[d + 1]) :
    prismFiberProj x = x (Fin.last d) := by rfl

/-- Isometric coordinate assembly `(y, z) ↦ (y_0, …, y_{d-1}, z)` from `ℝ^d × ℝ` into `ℝ^{d+1}`. -/
def prismLift (y : Euc[d]) (z : ℝ) : Euc[d + 1] :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ y i) z)

theorem prismLift_def (y : Euc[d]) (z : ℝ) :
    prismLift y z = WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ y i) z) := by rfl

@[simp, grind =]
theorem prismLift_apply_castSucc (y : Euc[d]) (z : ℝ) (i : Fin d) :
    prismLift y z i.castSucc = y i := by
  simp [prismLift_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem prismLift_apply_last (y : Euc[d]) (z : ℝ) :
    prismLift y z (Fin.last d) = z := by
  simp [prismLift_def, Fin.snoc_last]

@[simp, grind =]
theorem prismBaseProj_prismLift (y : Euc[d]) (z : ℝ) :
    prismBaseProj (prismLift y z) = y := by
  ext i; exact prismLift_apply_castSucc y z i

@[grind =]
theorem prismFiberProj_prismLift (y : Euc[d]) (z : ℝ) :
    prismFiberProj (prismLift y z) = z :=
  prismLift_apply_last y z

theorem prismLift_proj (x : Euc[d + 1]) :
    prismLift (prismBaseProj x) (prismFiberProj x) = x := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · exact prismLift_apply_last _ _
  · intro i; exact prismLift_apply_castSucc _ _ i

/-- Orthogonal norm decomposition `‖x‖² = ‖prismBaseProj x‖² + (prismFiberProj x)²` on `ℝ^{d+1}`. -/
theorem norm_sq_eq_prismBaseProj_add_fiber (x : Euc[d + 1]) :
    ‖x‖ ^ 2 = ‖prismBaseProj x‖ ^ 2 + prismFiberProj x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance between lifted prism points `(y₁, z₁)` and `(y₂, z₂)`. -/
theorem dist_sq_prismLift (y₁ y₂ : Euc[d]) (z₁ z₂ : ℝ) :
    dist (prismLift y₁ z₁) (prismLift y₂ z₂) ^ 2 = dist y₁ y₂ ^ 2 + (z₁ - z₂) ^ 2 := by
  have hsub : prismBaseProj (prismLift y₁ z₁ - prismLift y₂ z₂) = y₁ - y₂ := by
    rw [map_sub, prismBaseProj_prismLift, prismBaseProj_prismLift]
  have hfib : prismFiberProj (prismLift y₁ z₁ - prismLift y₂ z₂) = z₁ - z₂ := by
    rw [map_sub, prismFiberProj_prismLift, prismFiberProj_prismLift]
  rw [dist_eq_norm, dist_eq_norm, norm_sq_eq_prismBaseProj_add_fiber, hsub, hfib]

private lemma convex_closedInterior_simplex (T : MeshSimplex[d]) :
    Convex ℝ T.closedInterior := by
  have heq : T.closedInterior = ⋂ i : Fin (d + 1), barycentricCoord T i ⁻¹' Set.Ici (0 : ℝ) := by
    ext x
    simp [mem_closedInterior_iff_barycentricCoord_nonneg]
  rw [heq]
  exact convex_iInter fun i ↦ (convex_Ici (0 : ℝ)).affine_preimage (barycentricCoord T i)

/-- Open `(d+1)`-dimensional prism element `interior(T) × (a, b) ⊆ ℝ^{d+1}` over a `d`-simplex `T`
and vertical interval `(a, b)`. -/
def openPrism (T : MeshSimplex[d]) (a b : ℝ) : Opens Euc[d + 1] where
  carrier := {x | prismBaseProj x ∈ interior T.closedInterior ∧ prismFiberProj x ∈ Set.Ioo a b}
  is_open' := (isOpen_interior.preimage prismBaseProj.continuous).inter
    (isOpen_Ioo.preimage prismFiberProj.continuous)

theorem openPrism_def (T : MeshSimplex[d]) (a b : ℝ) :
    (openPrism T a b : Set Euc[d + 1]) =
      {x | prismBaseProj x ∈ interior T.closedInterior ∧ prismFiberProj x ∈ Set.Ioo a b} := by rfl

@[simp, grind =]
theorem mem_openPrism_iff {T : MeshSimplex[d]} {a b : ℝ} {x : Euc[d + 1]} :
    x ∈ openPrism T a b ↔
      prismBaseProj x ∈ interior T.closedInterior ∧ prismFiberProj x ∈ Set.Ioo a b := by rfl

/-- Closed `(d+1)`-dimensional prism element `T × [a, b] ⊆ ℝ^{d+1}`. -/
def closedPrism (T : MeshSimplex[d]) (a b : ℝ) : Set Euc[d + 1] :=
  {x | prismBaseProj x ∈ T.closedInterior ∧ prismFiberProj x ∈ Set.Icc a b}

theorem closedPrism_def (T : MeshSimplex[d]) (a b : ℝ) :
    closedPrism T a b =
      {x | prismBaseProj x ∈ T.closedInterior ∧ prismFiberProj x ∈ Set.Icc a b} := by rfl

@[simp, grind =]
theorem mem_closedPrism_iff {T : MeshSimplex[d]} {a b : ℝ} {x : Euc[d + 1]} :
    x ∈ closedPrism T a b ↔
      prismBaseProj x ∈ T.closedInterior ∧ prismFiberProj x ∈ Set.Icc a b := by rfl

/-- Inclusion of the open prism in the closed prism. -/
theorem openPrism_subset_closedPrism (T : MeshSimplex[d]) (a b : ℝ) :
    (openPrism T a b : Set Euc[d + 1]) ⊆ closedPrism T a b :=
  fun _ hx ↦ ⟨interior_subset hx.1, Set.Ioo_subset_Icc_self hx.2⟩

/-- Convexity of the open prism `openPrism T a b`. -/
theorem convex_openPrism (T : MeshSimplex[d]) (a b : ℝ) :
    Convex ℝ (openPrism T a b : Set Euc[d + 1]) :=
  (((convex_closedInterior_simplex T).interior).linear_preimage prismBaseProj.toLinearMap).inter
    ((convex_Ioo a b).linear_preimage prismFiberProj.toLinearMap)

/-- Convexity of the closed prism `closedPrism T a b`. -/
theorem convex_closedPrism (T : MeshSimplex[d]) (a b : ℝ) :
    Convex ℝ (closedPrism T a b) :=
  ((convex_closedInterior_simplex T).linear_preimage prismBaseProj.toLinearMap).inter
    ((convex_Icc a b).linear_preimage prismFiberProj.toLinearMap)

/-- Closedness of `closedPrism T a b`. -/
theorem isClosed_closedPrism (T : MeshSimplex[d]) (a b : ℝ) :
    IsClosed (closedPrism T a b) :=
  ((isClosed_closedInterior T).preimage prismBaseProj.continuous).inter
    (isClosed_Icc.preimage prismFiberProj.continuous)

/-- Boundedness of `closedPrism T a b`. -/
theorem isBounded_closedPrism (T : MeshSimplex[d]) (a b : ℝ) :
    IsBounded (closedPrism T a b) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (isBounded_closedInterior T)
  obtain ⟨R₂, hR₂⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (Metric.isBounded_Icc (a := a) (b := b))
  refine ⟨Real.sqrt (max R₁ 0 ^ 2 + max R₂ 0 ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hb₁ : ‖prismBaseProj x‖ ≤ max R₁ 0 := by
    have := hR₁ hx.1; rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hb₂ : |prismFiberProj x| ≤ max R₂ 0 := by
    have := hR₂ hx.2; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact this.trans (le_max_left _ _)
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_prismBaseProj_add_fiber]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact sq_le_sq' (by linarith [norm_nonneg (prismBaseProj x)]) hb₁
  · rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (prismFiberProj x)]) hb₂

/-- Boundedness of `openPrism T a b`. -/
theorem isBounded_openPrism (T : MeshSimplex[d]) (a b : ℝ) :
    IsBounded (openPrism T a b : Set Euc[d + 1]) :=
  (isBounded_closedPrism T a b).subset (openPrism_subset_closedPrism T a b)

/-- Compactness of `closedPrism T a b`. -/
theorem isCompact_closedPrism (T : MeshSimplex[d]) (a b : ℝ) :
    IsCompact (closedPrism T a b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedPrism T a b) (isBounded_closedPrism T a b)

/-- Nonemptiness of `openPrism T a b` for `d ≥ 1` and `a < b`. -/
theorem nonempty_openPrism [NeZero d] (T : MeshSimplex[d]) {a b : ℝ} (hab : a < b) :
    (openPrism T a b : Set Euc[d + 1]).Nonempty := by
  obtain ⟨y, hy⟩ := nonempty_interior_closedInterior T
  refine ⟨prismLift y ((a + b) / 2), ?_⟩
  rw [SetLike.mem_coe, mem_openPrism_iff, prismBaseProj_prismLift, prismFiberProj_prismLift]
  exact ⟨hy, by linarith, by linarith⟩

/-- **Exact Euclidean diameter of a closed prism**: for any `d`-simplex `T` and `a ≤ b`,
`diam(T × [a, b]) = √(diam(T)² + (b - a)²)`. -/
theorem diam_closedPrism (T : MeshSimplex[d]) {a b : ℝ} (hab : a ≤ b) :
    Metric.diam (closedPrism T a b) =
      Real.sqrt (Metric.diam T.closedInterior ^ 2 + (b - a) ^ 2) := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
    have hxy : dist x y ^ 2 = dist (prismBaseProj x) (prismBaseProj y) ^ 2 +
        (prismFiberProj x - prismFiberProj y) ^ 2 := by
      conv_lhs => rw [← prismLift_proj x, ← prismLift_proj y]
      exact dist_sq_prismLift _ _ _ _
    have hbase : dist (prismBaseProj x) (prismBaseProj y) ≤ Metric.diam T.closedInterior :=
      Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx.1 hy.1
    have hfib : |prismFiberProj x - prismFiberProj y| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2.2, hy.2.1], by linarith [hy.2.2, hx.2.1]⟩
    rw [← Real.sqrt_sq dist_nonneg, hxy]
    refine Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ dist_nonneg hbase 2) ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hfib 2
  · set P := closedPrism T a b
    have h0 : T.points 0 ∈ T.closedInterior := T.point_mem_closedInterior 0
    have hba_le : b - a ≤ Metric.diam P := by
      have hp₁ : prismLift (T.points 0) a ∈ P := ⟨by simp [h0], by simp [hab]⟩
      have hp₂ : prismLift (T.points 0) b ∈ P := ⟨by simp [h0], by simp [hab]⟩
      have hd : dist (prismLift (T.points 0) a) (prismLift (T.points 0) b) = b - a := by
        rw [← Real.sqrt_sq dist_nonneg, dist_sq_prismLift, dist_self, zero_pow two_ne_zero,
          zero_add, show (a - b) ^ 2 = (b - a) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      exact hd ▸ Metric.dist_le_diam_of_mem (isBounded_closedPrism T a b) hp₁ hp₂
    have hdiff_nn : 0 ≤ Metric.diam P ^ 2 - (b - a) ^ 2 := by
      have := pow_le_pow_left₀ (sub_nonneg.mpr hab) hba_le 2
      linarith
    have hT_le : Metric.diam T.closedInterior ≤ Real.sqrt (Metric.diam P ^ 2 - (b - a) ^ 2) := by
      refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have hp₁ : prismLift y₁ a ∈ P := ⟨by simp [hy₁], by simp [hab]⟩
      have hp₂ : prismLift y₂ b ∈ P := ⟨by simp [hy₂], by simp [hab]⟩
      have hsq := pow_le_pow_left₀ dist_nonneg
        (Metric.dist_le_diam_of_mem (isBounded_closedPrism T a b) hp₁ hp₂) 2
      rw [dist_sq_prismLift, show (a - b) ^ 2 = (b - a) ^ 2 by ring] at hsq
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (by linarith)
    have hT_sq : Metric.diam T.closedInterior ^ 2 ≤ Metric.diam P ^ 2 - (b - a) ^ 2 := by
      have h1 := pow_le_pow_left₀ Metric.diam_nonneg hT_le 2
      rwa [Real.sq_sqrt hdiff_nn] at h1
    rw [← Real.sqrt_sq (Metric.diam_nonneg (s := P))]
    exact Real.sqrt_le_sqrt (by linarith)

/-- Concrete 3D unit triangular prism diameter: `diam(refTriangle2D × [0, 1]) = √3`. -/
theorem closedPrism_refTriangle2D_unit_diam :
    Metric.diam (closedPrism refTriangle2D 0 1) = Real.sqrt 3 := by
  rw [diam_closedPrism refTriangle2D zero_le_one, diam_closedInterior_refTriangle2D,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Tensor-product prism polynomial space `P_{kBase}(ℝ^d) ⊗ P_{kFiber}(ℝ)` on `ℝ^{d+1}`, spanned
by products `(∏_{i < d} x_i^{α_i}) x_d^m` with `∑ α_i ≤ kBase` and `m ≤ kFiber`. -/
def prismPolySubmodule (d kBase kFiber : ℕ) : Submodule ℝ (Euc[d + 1] → ℝ) :=
  Submodule.span ℝ {f | ∃ (α : Fin d → ℕ) (m : ℕ),
    (∑ i : Fin d, α i) ≤ kBase ∧ m ≤ kFiber ∧
    f = fun x : Euc[d + 1] ↦ monomialFun α (prismBaseProj x) * prismFiberProj x ^ m}

theorem prismPolySubmodule_def (d kBase kFiber : ℕ) :
    prismPolySubmodule d kBase kFiber =
      Submodule.span ℝ {f | ∃ (α : Fin d → ℕ) (m : ℕ),
        (∑ i : Fin d, α i) ≤ kBase ∧ m ≤ kFiber ∧
        f = fun x : Euc[d + 1] ↦ monomialFun α (prismBaseProj x) * prismFiberProj x ^ m} := by rfl

/-- Monomial basis membership in `prismPolySubmodule`. -/
theorem prismGenerator_mem_prismPolySubmodule {d kBase kFiber : ℕ} {α : Fin d → ℕ} {m : ℕ}
    (hα : (∑ i : Fin d, α i) ≤ kBase) (hm : m ≤ kFiber) :
    (fun x : Euc[d + 1] ↦ monomialFun α (prismBaseProj x) * prismFiberProj x ^ m) ∈
      prismPolySubmodule d kBase kFiber :=
  Submodule.subset_span ⟨α, m, hα, hm, rfl⟩

/-- `P_{min(kBase, kFiber)}(ℝ^{d+1}) ⊆ P_{kBase}(ℝ^d) ⊗ P_{kFiber}(ℝ)`: every total-degree
polynomial of degree at most `min kBase kFiber` belongs to the prism polynomial space. -/
theorem totalDegreePolySubmodule_le_prismPolySubmodule (d kBase kFiber : ℕ) :
    totalDegreePolySubmodule (d + 1) (min kBase kFiber) ≤ prismPolySubmodule d kBase kFiber := by
  rw [totalDegreePolySubmodule_def, Submodule.span_le]
  rintro f ⟨β, hβ, rfl⟩
  have hsum : (∑ i : Fin d, β i.castSucc) + β (Fin.last d) = ∑ j : Fin (d + 1), β j :=
    (Fin.sum_univ_castSucc β).symm
  have hbase : (∑ i : Fin d, β i.castSucc) ≤ kBase := by
    have : (∑ j : Fin (d + 1), β j) ≤ kBase := hβ.trans (min_le_left _ _)
    omega
  have hfib : β (Fin.last d) ≤ kFiber := by
    have : (∑ j : Fin (d + 1), β j) ≤ kFiber := hβ.trans (min_le_right _ _)
    omega
  have hfeq : monomialFun β = fun x : Euc[d + 1] ↦
      monomialFun (fun i : Fin d ↦ β i.castSucc) (prismBaseProj x) *
        prismFiberProj x ^ β (Fin.last d) := by
    ext x
    simp [monomialFun_def, Fin.prod_univ_castSucc]
  rw [hfeq]
  exact prismGenerator_mem_prismPolySubmodule hbase hfib

/-- `P_{kBase}(ℝ^d) ⊗ P_{kFiber}(ℝ) ⊆ P_{kBase + kFiber}(ℝ^{d+1})`: every prism polynomial has
total degree at most `kBase + kFiber`. -/
theorem prismPolySubmodule_le_totalDegreePolySubmodule (d kBase kFiber : ℕ) :
    prismPolySubmodule d kBase kFiber ≤ totalDegreePolySubmodule (d + 1) (kBase + kFiber) := by
  rw [prismPolySubmodule_def, Submodule.span_le]
  rintro f ⟨α, m, hα, hm, rfl⟩
  let β : Fin (d + 1) → ℕ := Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℕ) α m
  have hβ : (∑ j : Fin (d + 1), β j) ≤ kBase + kFiber := by
    rw [Fin.sum_univ_castSucc]
    simp only [β, Fin.snoc_castSucc, Fin.snoc_last]
    exact add_le_add hα hm
  have hfeq : (fun x : Euc[d + 1] ↦ monomialFun α (prismBaseProj x) * prismFiberProj x ^ m) =
      monomialFun β := by
    ext x
    simp [monomialFun_def, Fin.prod_univ_castSucc, β, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hfeq]
  exact monomialFun_mem_totalDegreePolySubmodule hβ

/-- `P_{kBase}(ℝ^d) ⊗ P_{kFiber}(ℝ) ⊆ Q_{kBase, …, kBase, kFiber}(ℝ^{d+1})`: inclusion of the
prism polynomial space into the anisotropic tensor-product polynomial space `Q_p`. -/
theorem prismPolySubmodule_le_coordPolySubmodule (d kBase kFiber : ℕ) :
    prismPolySubmodule d kBase kFiber ≤
      coordPolySubmodule (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℕ) (fun _ : Fin d ↦ kBase) kFiber) :=
by
  rw [prismPolySubmodule_def, Submodule.span_le]
  rintro f ⟨α, m, hα, hm, rfl⟩
  let β : Fin (d + 1) → ℕ := Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℕ) α m
  let p : Fin (d + 1) → ℕ :=
    Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℕ) (fun _ : Fin d ↦ kBase) kFiber
  have hβ : ∀ j : Fin (d + 1), β j ≤ p j := by
    refine Fin.lastCases ?_ ?_
    · simpa [β, p, Fin.snoc_last] using hm
    · intro i
      simp only [β, p, Fin.snoc_castSucc]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα
  have hfeq : (fun x : Euc[d + 1] ↦ monomialFun α (prismBaseProj x) * prismFiberProj x ^ m) =
      monomialFun β := by
    ext x
    simp [monomialFun_def, Fin.prod_univ_castSucc, β, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hfeq]
  exact monomialFun_mem_coordPolySubmodule hβ

end PrismElements

/-! ### 3. Open Cell Partitions and Broken Sobolev Spaces `H^m(𝒯_h)` and `H^s(𝒯_h)` -/

section BrokenSobolev

/-- Measurable open cell partition `𝒯_h = {cell κ}_{κ : K}` of an open domain `Ω` with respect to
a measure `μ`: open cells lie in `Ω`, are nonempty and pairwise disjoint, and cover `Ω` up to a
`μ`-null set (typically the `(d - 1)`-dimensional mesh skeleton). -/
structure IsOpenCellPartition {E K : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Opens E) (cell : K → Opens E) : Prop where
  /-- Every open cell lies in `Ω`. -/
  subset_domain : ∀ κ : K, cell κ ≤ Ω
  /-- Every open cell is nonempty. -/
  nonempty_cell : ∀ κ : K, (cell κ : Set E).Nonempty
  /-- Distinct open cells are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun κ₁ κ₂ ↦ Disjoint (cell κ₁ : Set E) (cell κ₂ : Set E)
  /-- The union of the open cells equals `Ω` almost everywhere with respect to `μ`. -/
  ae_cover : (Ω : Set E) =ᵐ[μ] ⋃ κ : K, (cell κ : Set E)

theorem isOpenCellPartition_iff {E K : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {cell : K → Opens E} :
    IsOpenCellPartition μ Ω cell ↔
      (∀ κ : K, cell κ ≤ Ω) ∧ (∀ κ : K, (cell κ : Set E).Nonempty) ∧
        Pairwise (fun κ₁ κ₂ ↦ Disjoint (cell κ₁ : Set E) (cell κ₂ : Set E)) ∧
        ((Ω : Set E) =ᵐ[μ] ⋃ κ : K, (cell κ : Set E)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Finite cell-wise Bochner integral decomposition over an `IsOpenCellPartition`. -/
theorem IsOpenCellPartition.setIntegral_eq_sum {E F K : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype K] {μ : Measure E} {Ω : Opens E} {cell : K → Opens E}
    (hpart : IsOpenCellPartition μ Ω cell) {g : E → F}
    (hg : IntegrableOn g (Ω : Set E) μ) :
    ∫ x in (Ω : Set E), g x ∂μ = ∑ κ : K, ∫ x in (cell κ : Set E), g x ∂μ := by
  have huniv : (⋃ κ : K, (cell κ : Set E)) = ⋃ κ ∈ (Finset.univ : Finset K), (cell κ : Set E) := by
    simp
  rw [setIntegral_congr_set hpart.ae_cover, huniv]
  exact MeasureTheory.integral_biUnion_finset Finset.univ (fun κ _ ↦ (cell κ).isOpen.measurableSet)
    (fun κ₁ _ κ₂ _ hne ↦ hpart.pairwise_disjoint hne)
    (fun κ _ ↦ hg.mono_set (SetLike.coe_subset_coe.mpr (hpart.subset_domain κ)))

/-- Finite cell-wise Lebesgue integral decomposition over an `IsOpenCellPartition` (requires no
integrability hypothesis). -/
theorem IsOpenCellPartition.lintegral_eq_sum {E K : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype K] {μ : Measure E} {Ω : Opens E}
    {cell : K → Opens E} (hpart : IsOpenCellPartition μ Ω cell) (g : E → ℝ≥0∞) :
    ∫⁻ x in (Ω : Set E), g x ∂μ = ∑ κ : K, ∫⁻ x in (cell κ : Set E), g x ∂μ := by
  have huniv : (⋃ κ : K, (cell κ : Set E)) = ⋃ κ ∈ (Finset.univ : Finset K), (cell κ : Set E) := by
    simp
  rw [setLIntegral_congr hpart.ae_cover, huniv]
  exact lintegral_biUnion_finset (s := Finset.univ)
    (fun κ₁ _ κ₂ _ hne ↦ hpart.pairwise_disjoint hne)
    (fun κ _ ↦ (cell κ).isOpen.measurableSet) g

/-- Every `(σ, Q)`-conforming simplicial mesh `mesh` on `Ω ⊆ ℝ^d` (`[NeZero d]`) induces a
canonical `IsOpenCellPartition` indexed by `{T // T ∈ mesh}`. -/
theorem IsConformingMesh.isOpenCellPartition {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) :
    IsOpenCellPartition volume ⟨Ω, hmesh.isOpen⟩
      (fun T : mesh ↦ ⟨interior T.1.closedInterior, isOpen_interior⟩) := by
  refine ⟨fun T ↦ hmesh.interior_subset T.2,
    fun T ↦ nonempty_interior_closedInterior T.1,
    fun T₁ T₂ hne ↦ hmesh.disjoint_interior T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hne), ?_⟩
  have h1 : Ω =ᵐ[volume] closure Ω := hmesh.ae_eq_closure
  have h2 : closure Ω = ⋃ T : mesh, T.1.closedInterior := by
    rw [← hmesh.iUnion_closedInterior]; ext x; simp
  have : Countable mesh := Finset.countable_toSet mesh
  have h3 : (⋃ T : mesh, T.1.closedInterior) =ᵐ[volume]
      ⋃ T : mesh, interior T.1.closedInterior :=
    EventuallyEqSet.countable_iUnion fun T ↦ (ae_eq_volume_interior_closedInterior T.1).symm
  rw [h2] at h1
  exact h1.trans h3

/-- Broken `L²`-Sobolev space `H^m(𝒯_h) = ⨁_{κ : K}^{ℓ²} W^{m, 2}(cell κ)` of integer order `m`
over an open cell family `cell : K → Opens ℝ^d`. -/
abbrev BrokenWkp {d : ℕ} {K : Type*} (cell : K → Opens Euc[d]) (m : ℕ) :=
  PiLp 2 (fun κ : K ↦ TauCeti.Wkp volume (cell κ) 2 m)

/-- Broken `H^j(𝒯_h)` seminorm (`j ≤ m`) aggregating the local `H^j(cell κ)` seminorms in `ℓ²`. -/
def brokenSobolevSeminorm {d : ℕ} {K : Type*} [Fintype K] (cell : K → Opens Euc[d])
    (j m : ℕ) (hjm : j ≤ m) (v : BrokenWkp cell m) : ℝ :=
  _root_.HybridHighOrder.brokenNorm (fun κ : K ↦ sobolevSeminorm (cell κ) j m hjm (v κ))

theorem brokenSobolevSeminorm_def {d : ℕ} {K : Type*} [Fintype K] (cell : K → Opens Euc[d])
    (j m : ℕ) (hjm : j ≤ m) (v : BrokenWkp cell m) :
    brokenSobolevSeminorm cell j m hjm v =
      _root_.HybridHighOrder.brokenNorm (fun κ : K ↦ sobolevSeminorm (cell κ) j m hjm (v κ)) := by
  rfl

/-- Nonnegativity of `brokenSobolevSeminorm`. -/
theorem brokenSobolevSeminorm_nonneg {d : ℕ} {K : Type*} [Fintype K] (cell : K → Opens Euc[d])
    (j m : ℕ) (hjm : j ≤ m) (v : BrokenWkp cell m) :
    0 ≤ brokenSobolevSeminorm cell j m hjm v :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem brokenSobolevSeminorm_zero {d : ℕ} {K : Type*} [Fintype K] (cell : K → Opens Euc[d])
    (j m : ℕ) (hjm : j ≤ m) :
    brokenSobolevSeminorm cell j m hjm 0 = 0 := by
  simp [brokenSobolevSeminorm_def, _root_.HybridHighOrder.brokenNorm_def,
    _root_.HybridHighOrder.brokenNormSq_def]

/-- Absolute homogeneity of `brokenSobolevSeminorm`. -/
theorem brokenSobolevSeminorm_smul {d : ℕ} {K : Type*} [Fintype K] (cell : K → Opens Euc[d])
    (j m : ℕ) (hjm : j ≤ m) (c : ℝ) (v : BrokenWkp cell m) :
    brokenSobolevSeminorm cell j m hjm (c • v) = |c| * brokenSobolevSeminorm cell j m hjm v := by
  simp only [brokenSobolevSeminorm_def, _root_.HybridHighOrder.brokenNorm_def,
    _root_.HybridHighOrder.brokenNormSq_def, PiLp.smul_apply, sobolevSeminorm_smul, mul_pow, sq_abs,
    ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Subadditivity (triangle inequality) of `brokenSobolevSeminorm`. -/
theorem brokenSobolevSeminorm_add_le {d : ℕ} {K : Type*} [Fintype K] (cell : K → Opens Euc[d])
    (j m : ℕ) (hjm : j ≤ m) (u v : BrokenWkp cell m) :
    brokenSobolevSeminorm cell j m hjm (u + v) ≤
      brokenSobolevSeminorm cell j m hjm u + brokenSobolevSeminorm cell j m hjm v := by
  rw [brokenSobolevSeminorm_def, brokenSobolevSeminorm_def, brokenSobolevSeminorm_def]
  refine (_root_.HybridHighOrder.brokenNorm_le_of_abs_le
    (u := fun κ ↦ sobolevSeminorm (cell κ) j m hjm ((u + v) κ))
    (v := (fun κ ↦ sobolevSeminorm (cell κ) j m hjm (u κ)) +
          (fun κ ↦ sobolevSeminorm (cell κ) j m hjm (v κ))) fun κ ↦ ?_).trans
    (_root_.HybridHighOrder.brokenNorm_add_le _ _)
  simp only [Pi.add_apply, PiLp.add_apply]
  rw [abs_of_nonneg (sobolevSeminorm_nonneg _ _ _ _ _),
    abs_of_nonneg (add_nonneg (sobolevSeminorm_nonneg _ _ _ _ _)
      (sobolevSeminorm_nonneg _ _ _ _ _))]
  exact sobolevSeminorm_add_le (cell κ) j m hjm (u κ) (v κ)

/-- Pythagorean decomposition of the full `BrokenWkp` norm into broken `H^j` seminorms
(`0 ≤ j ≤ m`). -/
theorem norm_sq_brokenWkp_eq_sum_brokenSobolevSeminorm_sq {d : ℕ} {K : Type*} [Fintype K]
    (cell : K → Opens Euc[d]) (m : ℕ) (v : BrokenWkp cell m) :
    ‖v‖ ^ 2 =
      ∑ j : Fin (m + 1), (brokenSobolevSeminorm cell j.1 m (Nat.le_of_lt_succ j.2) v) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [norm_sq_eq_sum_sobolevSeminorm_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum_nn : 0 ≤ ∑ κ : K, (sobolevSeminorm (cell κ) j.1 m (Nat.le_of_lt_succ j.2) (v κ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp [brokenSobolevSeminorm_def, _root_.HybridHighOrder.brokenNorm_def,
    _root_.HybridHighOrder.brokenNormSq_def, Real.sq_sqrt hsum_nn]

/-- Continuous linear global-to-broken Sobolev restriction `W^{m, 2}(Ω) →L[ℝ] H^m(𝒯_h)`. -/
def toBrokenWkpL {d : ℕ} {K : Type*} (Ω : Opens Euc[d]) (cell : K → Opens Euc[d])
    (hsub : ∀ κ : K, cell κ ≤ Ω) (m : ℕ) :
    TauCeti.Wkp volume Ω 2 m →L[ℝ] BrokenWkp cell m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun κ : K ↦ TauCeti.Wkp volume (cell κ) 2 m)).symm
    |>.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun κ : K ↦ TauCeti.Wkp.restrictL (hsub κ) m)

@[simp, grind =]
theorem toBrokenWkpL_apply {d : ℕ} {K : Type*} (Ω : Opens Euc[d])
    (cell : K → Opens Euc[d]) (hsub : ∀ κ : K, cell κ ≤ Ω) (m : ℕ)
    (u : TauCeti.Wkp volume Ω 2 m) (κ : K) :
    toBrokenWkpL Ω cell hsub m u κ = TauCeti.Wkp.restrictL (hsub κ) m u := by rfl

private lemma lp_norm_sq_partition_eq {E F K : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [Fintype K] {μ : Measure E} {Ω : Opens E}
    {cell : K → Opens E} (hpart : IsOpenCellPartition μ Ω cell)
    (f : Lp F 2 (μ.restrict (Ω : Set E)))
    (fCell : ∀ κ : K, Lp F 2 (μ.restrict (cell κ : Set E)))
    (hae : ∀ κ : K, (fCell κ : E → F) =ᵐ[μ.restrict (cell κ : Set E)] (f : E → F)) :
    ∑ κ : K, ‖fCell κ‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f]
  have hint_f : IntegrableOn (fun x ↦ ‖(f : E → F) x‖ ^ 2) (Ω : Set E) μ :=
    ((Lp.memLp f).norm).integrable_sq
  rw [hpart.setIntegral_eq_sum hint_f]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (fCell κ)]
  exact integral_congr_ae ((hae κ).fun_comp (fun v : F ↦ ‖v‖ ^ 2))

/-- Exact preservation of every `H^j` seminorm (`j ≤ m`) under `toBrokenWkpL` on an open cell
partition `IsOpenCellPartition volume Ω cell`. -/
theorem brokenSobolevSeminorm_toBrokenWkpL {d : ℕ} {K : Type*} [Fintype K]
    {Ω : Opens Euc[d]} {cell : K → Opens Euc[d]}
    (hpart : IsOpenCellPartition volume Ω cell) (j m : ℕ) (hjm : j ≤ m)
    (u : TauCeti.Wkp volume Ω 2 m) :
    brokenSobolevSeminorm cell j m hjm (toBrokenWkpL Ω cell hpart.subset_domain m u) =
      sobolevSeminorm Ω j m hjm u := by
  have hsq : ∑ κ : K,
      (sobolevSeminorm (cell κ) j m hjm (TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u)) ^ 2 =
        (sobolevSeminorm Ω j m hjm u) ^ 2 := by
    cases j with
    | zero =>
      simp only [sobolevSeminorm_zero_order]
      exact lp_norm_sq_partition_eq hpart (TauCeti.Wkp.value m u)
        (fun κ ↦ TauCeti.Wkp.value m (TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u))
        (fun κ ↦ TauCeti.Wkp.value_restrictL_ae (hpart.subset_domain κ) m u)
    | succ r =>
      simp only [sobolevSeminorm_succ_order]
      refine lp_norm_sq_partition_eq hpart (TauCeti.Wkp.iteratedGradient r (lowerOrderN Ω hjm u))
        (fun κ ↦ TauCeti.Wkp.iteratedGradient r
          (lowerOrderN (cell κ) hjm (TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u)))
        (fun κ ↦ ?_)
      rw [lowerOrderN_restrictL (hpart.subset_domain κ) hjm u]
      exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hpart.subset_domain κ) r
        (lowerOrderN Ω hjm u)
  rw [brokenSobolevSeminorm_def, _root_.HybridHighOrder.brokenNorm_def,
    _root_.HybridHighOrder.brokenNormSq_def]
  simp_rw [toBrokenWkpL_apply]
  rw [hsq, Real.sqrt_sq (sobolevSeminorm_nonneg Ω j m hjm u)]

/-- **Isometry of the global-to-broken Sobolev restriction**: on an `IsOpenCellPartition`,
`‖toBrokenWkpL Ω cell hsub m u‖ = ‖u‖` for every `u ∈ W^{m, 2}(Ω)`. -/
theorem norm_toBrokenWkpL {d : ℕ} {K : Type*} [Fintype K] {Ω : Opens Euc[d]}
    {cell : K → Opens Euc[d]} (hpart : IsOpenCellPartition volume Ω cell) (m : ℕ)
    (u : TauCeti.Wkp volume Ω 2 m) :
    ‖toBrokenWkpL Ω cell hpart.subset_domain m u‖ = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg u),
    norm_sq_brokenWkp_eq_sum_brokenSobolevSeminorm_sq, norm_sq_eq_sum_sobolevSeminorm_sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [brokenSobolevSeminorm_toBrokenWkpL hpart j.1 m (Nat.le_of_lt_succ j.2) u]

/-- Bundled `LinearIsometry` embedding `W^{m, 2}(Ω) →ₗᵢ[ℝ] H^m(𝒯_h)` over an open cell partition.
-/
def toBrokenWkpLI {d : ℕ} {K : Type*} [Fintype K] {Ω : Opens Euc[d]} {cell : K → Opens Euc[d]}
    (hpart : IsOpenCellPartition volume Ω cell) (m : ℕ) :
    TauCeti.Wkp volume Ω 2 m →ₗᵢ[ℝ] BrokenWkp cell m where
  toLinearMap := (toBrokenWkpL Ω cell hpart.subset_domain m).toLinearMap
  norm_map' := norm_toBrokenWkpL hpart m

@[simp, grind =]
theorem toBrokenWkpLI_apply {d : ℕ} {K : Type*} [Fintype K] {Ω : Opens Euc[d]}
    {cell : K → Opens Euc[d]} (hpart : IsOpenCellPartition volume Ω cell) (m : ℕ)
    (u : TauCeti.Wkp volume Ω 2 m) (κ : K) :
    toBrokenWkpLI hpart m u κ = TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u := by rfl

/-- Fractional broken Gagliardo–Slobodeckij seminorm energy (`0 < s < 1`) over a finite cell
family `{cell κ}_{κ : K}` in `ℝ^d`:
`∑_κ ∫_{cell κ} ∫_{cell κ} |u(x) - u(y)|² / ‖x - y‖^{d + 2s} dx dy`. -/
def brokenSlobodeckijEnergy (d : ℕ) (s : ℝ) {K : Type*} [Fintype K]
    (cell : K → Set Euc[d]) (u : Euc[d] → ℝ) : ℝ≥0∞ :=
  ∑ κ : K, ∫⁻ x in cell κ, ∫⁻ y in cell κ,
    ‖u x - u y‖ₑ ^ 2 / ENNReal.ofReal (dist x y ^ ((d : ℝ) + 2 * s))

theorem brokenSlobodeckijEnergy_def (d : ℕ) (s : ℝ) {K : Type*} [Fintype K]
    (cell : K → Set Euc[d]) (u : Euc[d] → ℝ) :
    brokenSlobodeckijEnergy d s cell u =
      ∑ κ : K, ∫⁻ x in cell κ, ∫⁻ y in cell κ,
        ‖u x - u y‖ₑ ^ 2 / ENNReal.ofReal (dist x y ^ ((d : ℝ) + 2 * s)) := by rfl

/-- Vanishing of `brokenSlobodeckijEnergy` on constant functions. -/
theorem brokenSlobodeckijEnergy_const (d : ℕ) (s : ℝ) {K : Type*} [Fintype K]
    (cell : K → Set Euc[d]) (c : ℝ) :
    brokenSlobodeckijEnergy d s cell (fun _ ↦ c) = 0 := by
  simp [brokenSlobodeckijEnergy_def]

/-- **Subadditivity of the fractional broken Gagliardo–Slobodeckij seminorm**: for pairwise
disjoint measurable cells `cell κ ⊆ Ω`, the broken `H^s(𝒯_h)` Slobodeckij energy is bounded above
by the global `H^s(Ω)` Slobodeckij energy (since off-diagonal cross-cell pairs `κ₁ ≠ κ₂` are
dropped). -/
theorem brokenSlobodeckijEnergy_le_global {d : ℕ} (s : ℝ) {K : Type*} [Fintype K]
    {Ω : Set Euc[d]} {cell : K → Set Euc[d]}
    (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hsub : ∀ κ : K, cell κ ⊆ Ω)
    (hdisj : Pairwise fun κ₁ κ₂ ↦ Disjoint (cell κ₁) (cell κ₂))
    (u : Euc[d] → ℝ) :
    brokenSlobodeckijEnergy d s cell u ≤
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖u x - u y‖ₑ ^ 2 / ENNReal.ofReal (dist x y ^ ((d : ℝ) + 2 * s)) := by
  let ker : Euc[d] → Euc[d] → ℝ≥0∞ :=
    fun x y ↦ ‖u x - u y‖ₑ ^ 2 / ENNReal.ofReal (dist x y ^ ((d : ℝ) + 2 * s))
  calc brokenSlobodeckijEnergy d s cell u
      = ∑ κ : K, ∫⁻ x in cell κ, ∫⁻ y in cell κ, ker x y := by rfl
    _ ≤ ∑ κ : K, ∫⁻ x in cell κ, ∫⁻ y in Ω, ker x y :=
        Finset.sum_le_sum fun κ _ ↦ lintegral_mono fun x ↦ lintegral_mono_set (hsub κ)
    _ = ∫⁻ x in (⋃ κ ∈ (Finset.univ : Finset K), cell κ), ∫⁻ y in Ω, ker x y :=
        (lintegral_biUnion_finset (s := Finset.univ)
          (fun κ₁ _ κ₂ _ hne ↦ hdisj hne) (fun κ _ ↦ hmeas κ) _).symm
    _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, ker x y :=
        lintegral_mono_set (Set.iUnion₂_subset fun κ _ ↦ hsub κ)

end BrokenSobolev

/-! ### 4. Interior & Boundary Face Jump `⟦·⟧` and Average `{{·}}` Operators and Broken Green IBP -/

section JumpAverageCalculus

/-- Signed scalar jump `u⁺ - u⁻` across an oriented interface. -/
def scalarJump (uPos uNeg : ℝ) : ℝ := uPos - uNeg

theorem scalarJump_def (uPos uNeg : ℝ) : scalarJump uPos uNeg = uPos - uNeg := by rfl

@[simp, grind =]
theorem scalarJump_self (u : ℝ) : scalarJump u u = 0 := sub_self u

/-- Arnold–Brezzi–Cockburn–Marini vector-valued scalar normal jump
`⟦u⟧_N = u⁺ ν⁺ + u⁻ (-ν⁺) = (u⁺ - u⁻) ν⁺` (orientation-independent across `F = ∂K⁺ ∩ ∂K⁻` since
`ν⁻ = -ν⁺`). -/
def scalarNormalJump {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uPos uNeg : ℝ) (νPos : E) : E :=
  uPos • νPos + uNeg • (-νPos)

theorem scalarNormalJump_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uPos uNeg : ℝ) (νPos : E) :
    scalarNormalJump uPos uNeg νPos = uPos • νPos + uNeg • (-νPos) := by rfl

theorem scalarNormalJump_eq_sub_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uPos uNeg : ℝ) (νPos : E) :
    scalarNormalJump uPos uNeg νPos = (uPos - uNeg) • νPos := by
  rw [scalarNormalJump_def, smul_neg, sub_smul, sub_eq_add_neg]

/-- Orientation-invariance of `scalarNormalJump` when swapping `(K⁺, ν⁺)` and `(K⁻, -ν⁺)`. -/
@[simp, grind =]
theorem scalarNormalJump_comm_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uPos uNeg : ℝ) (νPos : E) :
    scalarNormalJump uNeg uPos (-νPos) = scalarNormalJump uPos uNeg νPos := by
  simp [scalarNormalJump_def, add_comm]

@[simp, grind =]
theorem scalarNormalJump_self {E : Type*} [AddCommGroup E] [Module ℝ E] (u : ℝ) (νPos : E) :
    scalarNormalJump u u νPos = 0 := by
  rw [scalarNormalJump_eq_sub_smul, sub_self, zero_smul]

/-- Arithmetic face average `{{w}} = (1 / 2) • (w⁺ + w⁻)` for scalar or vector traces. -/
def faceAverage {V : Type*} [AddCommGroup V] [Module ℝ V] (wPos wNeg : V) : V :=
  (1 / 2 : ℝ) • (wPos + wNeg)

theorem faceAverage_def {V : Type*} [AddCommGroup V] [Module ℝ V] (wPos wNeg : V) :
    faceAverage wPos wNeg = (1 / 2 : ℝ) • (wPos + wNeg) := by rfl

/-- Orientation-symmetry of `faceAverage`. -/
@[grind =]
theorem faceAverage_comm {V : Type*} [AddCommGroup V] [Module ℝ V] (wPos wNeg : V) :
    faceAverage wNeg wPos = faceAverage wPos wNeg := by
  rw [faceAverage_def, faceAverage_def, add_comm]

@[simp, grind =]
theorem faceAverage_self {V : Type*} [AddCommGroup V] [Module ℝ V] (w : V) :
    faceAverage w w = w := by
  rw [faceAverage_def, ← two_smul ℝ w, smul_smul]; norm_num

/-- Scalar-valued vector normal flux jump `⟦q⟧_N = ⟪q⁺, ν⁺⟫ + ⟪q⁻, -ν⁺⟫` across an interface with
opposite outward normals `ν⁻ = -ν⁺`. -/
def normalFluxJump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (qPos qNeg νPos : E) : ℝ :=
  ⟪qPos, νPos⟫ + ⟪qNeg, -νPos⟫

theorem normalFluxJump_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (qPos qNeg νPos : E) :
    normalFluxJump qPos qNeg νPos = ⟪qPos, νPos⟫ + ⟪qNeg, -νPos⟫ := by rfl

theorem normalFluxJump_eq_inner_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (qPos qNeg νPos : E) :
    normalFluxJump qPos qNeg νPos = ⟪qPos - qNeg, νPos⟫ := by
  rw [normalFluxJump_def, inner_neg_right, inner_sub_left, sub_eq_add_neg]

/-- Orientation-invariance of `normalFluxJump` when swapping `(K⁺, ν⁺)` and `(K⁻, -ν⁺)`. -/
@[simp, grind =]
theorem normalFluxJump_comm_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (qPos qNeg νPos : E) :
    normalFluxJump qNeg qPos (-νPos) = normalFluxJump qPos qNeg νPos := by
  rw [normalFluxJump_def, normalFluxJump_def, neg_neg, add_comm]

@[simp, grind =]
theorem normalFluxJump_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q νPos : E) : normalFluxJump q q νPos = 0 := by
  rw [normalFluxJump_eq_inner_sub, sub_self, inner_zero_left]

/-- **Fundamental DG Magic Product Identity** (Arnold–Brezzi–Cockburn–Marini 2002, eq. (3.3)):
`⟪q⁺, v⁺ ν⁺⟫ + ⟪q⁻, v⁻ (-ν⁺)⟫ = ⟪{{q}}, ⟦v⟧_N⟫ + ⟦q⟧_N {{v}}`. -/
theorem dgMagicProduct_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (qPos qNeg νPos : E) (vPos vNeg : ℝ) :
    ⟪qPos, vPos • νPos⟫ + ⟪qNeg, vNeg • (-νPos)⟫ =
      ⟪faceAverage qPos qNeg, scalarNormalJump vPos vNeg νPos⟫ +
        normalFluxJump qPos qNeg νPos * faceAverage vPos vNeg := by
  rw [faceAverage_def, faceAverage_def, scalarNormalJump_eq_sub_smul,
    normalFluxJump_eq_inner_sub]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_left, inner_neg_right,
    RCLike.conj_to_real, smul_eq_mul]
  ring

/-- Non-degenerate planar witness for `dgMagicProduct_eq` where both the jump-average term and the
flux-jump term are strictly positive. -/
theorem exists_dgMagicProduct_nonzero :
    ∃ (qPos qNeg νPos : Euc[2]) (vPos vNeg : ℝ),
      ‖νPos‖ = 1 ∧
      0 < ⟪faceAverage qPos qNeg, scalarNormalJump vPos vNeg νPos⟫ ∧
      0 < normalFluxJump qPos qNeg νPos * faceAverage vPos vNeg := by
  let e₀ : Euc[2] := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hinner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  refine ⟨(3 : ℝ) • e₀, e₀, e₀, 2, 1, he₀, ?_, ?_⟩
  · rw [faceAverage_def, scalarNormalJump_eq_sub_smul]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, RCLike.conj_to_real, hinner]
    norm_num
  · rw [normalFluxJump_eq_inner_sub, faceAverage_def]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner, smul_eq_mul]
    norm_num

/-- **Global Conforming-Mesh Elementwise-to-Face DG Jump-Average Formula**: on any `(σ, Q)`-
conforming simplicial mesh in `ℝ^d`, the sum of element boundary normal-flux integrals over all
simplices `T ∈ mesh` decomposes into `(1 / 2)` times the sum over oriented interior half-facets of
`⟪{{q}}, ⟦v⟧_N⟫ + ⟦q⟧_N {{v}}` plus the sum of boundary facet normal fluxes. -/
theorem IsConformingMesh.sum_facets_eq_dgJumpAverage_add_boundary {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (q : MeshSimplex[d] → Euc[d] → Euc[d]) (v : MeshSimplex[d] → Euc[d] → ℝ)
    (hq : ∀ T ∈ mesh, ContinuousOn (q T) T.closedInterior)
    (hv : ∀ T ∈ mesh, ContinuousOn (v T) T.closedInterior) :
    (∑ T ∈ mesh, ∑ i : Fin (d + 1),
        ∫ x in simplexFace T i, (v T x) * ⟪q T x, simplexOutwardNormal T i⟫ ∂μHE[d - 1]) =
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2,
          (⟪faceAverage (q p.1 x) (q (hmesh.interiorPartner p).1 x),
              scalarNormalJump (v p.1 x) (v (hmesh.interiorPartner p).1 x)
                (simplexOutwardNormal p.1 p.2)⟫ +
            normalFluxJump (q p.1 x) (q (hmesh.interiorPartner p).1 x)
              (simplexOutwardNormal p.1 p.2) *
              faceAverage (v p.1 x) (v (hmesh.interiorPartner p).1 x)) ∂μHE[d - 1]) +
      ∑ p ∈ boundaryMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2,
          (v p.1 x) * ⟪q p.1 x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] := by
  have hint : ∀ (T₁ T₂ : MeshSimplex[d]) (i₁ : Fin (d + 1)) (ν : Euc[d]),
      T₁ ∈ mesh → T₂ ∈ mesh → simplexFace T₁ i₁ ⊆ T₂.closedInterior →
      IntegrableOn (fun x ↦ v T₂ x * ⟪q T₂ x, ν⟫) (simplexFace T₁ i₁) μHE[d - 1] := by
    intro T₁ T₂ i₁ ν _ hT₂ hsub
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T₁ i₁)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T₁ i₁]⟩
    have hc : ContinuousOn (fun x ↦ v T₂ x * ⟪q T₂ x, ν⟫) (simplexFace T₁ i₁) :=
      ((hv T₂ hT₂).mono hsub).mul (((hq T₂ hT₂).mono hsub).inner continuousOn_const)
    obtain ⟨M, hM⟩ := (isCompact_simplexFace T₁ i₁).exists_bound_of_continuousOn hc
    exact (memLp_top_of_bound (hc.aestronglyMeasurable_of_subset_isCompact
        (isCompact_simplexFace T₁ i₁) (measurableSet_simplexFace T₁ i₁) Subset.rfl) M
      ((ae_restrict_iff' (measurableSet_simplexFace T₁ i₁)).mpr (.of_forall hM))).integrable le_top
  rw [sum_mesh_facets_eq_boundary_add_interior Ω mesh
    (fun p ↦ ∫ x in simplexFace p.1 p.2,
      (v p.1 x) * ⟪q p.1 x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1])]
  set S_int := ∑ p ∈ interiorMeshFacets Ω mesh,
    ∫ x in simplexFace p.1 p.2, (v p.1 x) * ⟪q p.1 x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1]
  have hbij : ∑ p ∈ interiorMeshFacets Ω mesh,
      (∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
        (v (hmesh.interiorPartner p).1 x) *
          ⟪q (hmesh.interiorPartner p).1 x,
            simplexOutwardNormal (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2⟫
          ∂μHE[d - 1]) = S_int :=
    Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have := congrArg hmesh.interiorPartner heq
        rwa [hmesh.interiorPartner_interiorPartner hp₁,
          hmesh.interiorPartner_interiorPartner hp₂] at this)
      (fun r hr ↦ ⟨hmesh.interiorPartner r, (hmesh.interiorPartner_spec hr).1,
        hmesh.interiorPartner_interiorPartner hr⟩) fun _ _ ↦ rfl
  have hdouble : S_int + S_int = ∑ p ∈ interiorMeshFacets Ω mesh,
      ∫ x in simplexFace p.1 p.2,
        (⟪faceAverage (q p.1 x) (q (hmesh.interiorPartner p).1 x),
            scalarNormalJump (v p.1 x) (v (hmesh.interiorPartner p).1 x)
              (simplexOutwardNormal p.1 p.2)⟫ +
          normalFluxJump (q p.1 x) (q (hmesh.interiorPartner p).1 x)
            (simplexOutwardNormal p.1 p.2) *
            faceAverage (v p.1 x) (v (hmesh.interiorPartner p).1 x)) ∂μHE[d - 1] := by
    conv_lhs => rhs; rw [← hbij]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hq_mem, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
    have hp_mesh : p.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hp).1
    have hq_mesh : (hmesh.interiorPartner p).1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hq_mem).1
    have hsub₁ : simplexFace p.1 p.2 ⊆ p.1.closedInterior := by
      rw [simplexFace_def]; exact Set.inter_subset_left
    have hsub₂ : simplexFace p.1 p.2 ⊆ (hmesh.interiorPartner p).1.closedInterior := by
      rw [hface, simplexFace_def]; exact Set.inter_subset_left
    rw [← hface, hnorm, ← integral_add (hint p.1 p.1 p.2 _ hp_mesh hp_mesh hsub₁)
      (hint p.1 (hmesh.interiorPartner p).1 p.2 _ hp_mesh hq_mesh hsub₂)]
    refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun x _ ↦ ?_
    have hmagic := dgMagicProduct_eq (q p.1 x) (q (hmesh.interiorPartner p).1 x)
      (simplexOutwardNormal p.1 p.2) (v p.1 x) (v (hmesh.interiorPartner p).1 x)
    simpa only [inner_smul_right] using hmagic
  linarith

/-- **Broken Elementwise Green / Divergence Integration-by-Parts Formula** on a `(σ, Q)`-conforming
simplicial mesh: for cell-wise `C¹` vector fields `q_T` and scalar fields `v_T`, the broken bulk
divergence-gradient sum equals the interior DG jump-average face sum plus the boundary normal-flux
sum. -/
theorem IsConformingMesh.broken_green_dgJumpAverage {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (q : MeshSimplex[d] → Euc[d] → Euc[d]) (v : MeshSimplex[d] → Euc[d] → ℝ)
    (hq : ∀ T ∈ mesh, ContDiff ℝ 1 (q T)) (hv : ∀ T ∈ mesh, ContDiff ℝ 1 (v T)) :
    (∑ T ∈ mesh, ∫ x in T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderiv ℝ (fun y ↦ v T y • q T y) x).toLinearMap) =
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2,
          (⟪faceAverage (q p.1 x) (q (hmesh.interiorPartner p).1 x),
              scalarNormalJump (v p.1 x) (v (hmesh.interiorPartner p).1 x)
                (simplexOutwardNormal p.1 p.2)⟫ +
            normalFluxJump (q p.1 x) (q (hmesh.interiorPartner p).1 x)
              (simplexOutwardNormal p.1 p.2) *
              faceAverage (v p.1 x) (v (hmesh.interiorPartner p).1 x)) ∂μHE[d - 1]) +
      ∑ p ∈ boundaryMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2,
          (v p.1 x) * ⟪q p.1 x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] := by
  have hcell : ∀ T ∈ mesh,
      ∫ x in T.closedInterior,
        LinearMap.trace ℝ Euc[d] (fderiv ℝ (fun y ↦ v T y • q T y) x).toLinearMap =
      ∑ i : Fin (d + 1),
        ∫ x in simplexFace T i, (v T x) * ⟪q T x, simplexOutwardNormal T i⟫ ∂μHE[d - 1] := by
    intro T hT
    have hsmul : ContDiff ℝ 1 (fun y ↦ v T y • q T y) := (hv T hT).smul (hq T hT)
    rw [setIntegral_simplex_closedInterior_trace_fderiv T hsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine setIntegral_congr_fun (measurableSet_simplexFace T i) fun x _ ↦ ?_
    simp [inner_smul_left]
  rw [Finset.sum_congr rfl hcell]
  exact IsConformingMesh.sum_facets_eq_dgJumpAverage_add_boundary hmesh q v
    (fun T hT ↦ (hq T hT).continuous.continuousOn)
    (fun T hT ↦ (hv T hT).continuous.continuousOn)

end JumpAverageCalculus

/-! ### 5. Mesh-Aggregated Discrete Trace, Polynomial Inverse, and Broken Bramble–Hilbert Bounds -/

section DiscreteTraceInverseBrambleHilbert

/-- **Local-scale broken discrete trace jump inequality** on any shape-regular conforming
simplicial mesh (independent of quasi-uniformity `Q`): weighting each interior half-facet `p` by
`min (diam T⁺) (diam T⁻)` and each boundary facet by `diam T` bounds total squared jumps and
boundary traces by `4 * discreteTraceConst d k σ ^ 2` times the broken `L²(Ω)` norm squared. -/
theorem IsConformingMesh.sum_interiorJump_add_boundaryTrace_sq_le {d : ℕ} [NeZero d] {k : ℕ}
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (pPoly : MeshSimplex[d] → Euc[d] → ℝ)
    (hp : ∀ T ∈ mesh, pPoly T ∈ Module.polyFunSubmodule Euc[d] k) :
    (∑ p ∈ interiorMeshFacets Ω mesh,
        min (Metric.diam p.1.closedInterior)
          (Metric.diam (hmesh.interiorPartner p).1.closedInterior) *
          ∫ x in simplexFace p.1 p.2,
            scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
      2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
        Metric.diam p.1.closedInterior *
          ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) ≤
      4 * discreteTraceConst d k σ ^ 2 *
        ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2 := by
  have hint_sq : ∀ (T₁ T₂ : MeshSimplex[d]) (i₁ : Fin (d + 1)), T₂ ∈ mesh →
      IntegrableOn (fun x ↦ (pPoly T₂ x) ^ 2) (simplexFace T₁ i₁) μHE[d - 1] := by
    intro T₁ T₂ i₁ hT₂
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T₁ i₁)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T₁ i₁]⟩
    have hc : Continuous (fun x ↦ (pPoly T₂ x) ^ 2) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (hp T₂ hT₂)).1.continuous.pow 2
    obtain ⟨M, hM⟩ := (isCompact_simplexFace T₁ i₁).exists_bound_of_continuousOn hc.continuousOn
    exact (memLp_top_of_bound (hc.continuousOn.aestronglyMeasurable_of_subset_isCompact
        (isCompact_simplexFace T₁ i₁) (measurableSet_simplexFace T₁ i₁) Subset.rfl) M
      ((ae_restrict_iff' (measurableSet_simplexFace T₁ i₁)).mpr (.of_forall hM))).integrable le_top
  have hj_le : ∀ p ∈ interiorMeshFacets Ω mesh,
      min (Metric.diam p.1.closedInterior)
          (Metric.diam (hmesh.interiorPartner p).1.closedInterior) *
        ∫ x in simplexFace p.1 p.2,
          scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1] ≤
      2 * (Metric.diam p.1.closedInterior *
            ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
        2 * (Metric.diam (hmesh.interiorPartner p).1.closedInterior *
            ∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
              (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) := by
    intro p hp_mem
    obtain ⟨hq_mem, hface, _⟩ := hmesh.interiorPartner_spec hp_mem
    have hp_T : p.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hp_mem).1
    have hq_T : (hmesh.interiorPartner p).1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hq_mem).1
    set m_p := min (Metric.diam p.1.closedInterior)
      (Metric.diam (hmesh.interiorPartner p).1.closedInterior)
    have hm_nn : 0 ≤ m_p := le_min Metric.diam_nonneg Metric.diam_nonneg
    have hint_j : IntegrableOn (fun x ↦
        scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2)
        (simplexFace p.1 p.2) μHE[d - 1] := by
      have hc1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (hp p.1 hp_T)).1.continuous
      have hc2 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (hp (hmesh.interiorPartner p).1 hq_T)).1.continuous
      have hc : Continuous (fun x ↦
          scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2) :=
        (hc1.sub hc2).pow 2
      have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1 p.2)) :=
        ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2]⟩
      obtain ⟨M, hM⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hc.continuousOn
      exact (memLp_top_of_bound (hc.continuousOn.aestronglyMeasurable_of_subset_isCompact
          (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M
        ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
          (.of_forall hM))).integrable le_top
    have hpt : ∀ x, scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ≤
        2 * (pPoly p.1 x) ^ 2 + 2 * (pPoly (hmesh.interiorPartner p).1 x) ^ 2 := fun x ↦ by
      have : 0 ≤ (pPoly p.1 x + pPoly (hmesh.interiorPartner p).1 x) ^ 2 := sq_nonneg _
      simp only [scalarJump_def]; linarith
    have hint_rhs : IntegrableOn
        (fun x ↦ 2 * (pPoly p.1 x) ^ 2 + 2 * (pPoly (hmesh.interiorPartner p).1 x) ^ 2)
        (simplexFace p.1 p.2) μHE[d - 1] :=
      IntegrableOn.add ((hint_sq p.1 p.1 p.2 hp_T).const_mul 2)
        ((hint_sq p.1 (hmesh.interiorPartner p).1 p.2 hq_T).const_mul 2)
    have hmono : ∫ x in simplexFace p.1 p.2,
        scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1] ≤
      2 * (∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
        2 * ∫ x in simplexFace p.1 p.2,
          (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1] := by
      calc ∫ x in simplexFace p.1 p.2,
            scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]
          ≤ ∫ x in simplexFace p.1 p.2,
              (2 * (pPoly p.1 x) ^ 2 + 2 * (pPoly (hmesh.interiorPartner p).1 x) ^ 2) ∂μHE[d - 1] :=
            setIntegral_mono_on hint_j hint_rhs (measurableSet_simplexFace p.1 p.2) fun x _ ↦ hpt x
        _ = 2 * (∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
              2 * ∫ x in simplexFace p.1 p.2,
                (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1] := by
            rw [integral_add ((hint_sq p.1 p.1 p.2 hp_T).const_mul 2)
              ((hint_sq p.1 (hmesh.interiorPartner p).1 p.2 hq_T).const_mul 2),
              integral_const_mul, integral_const_mul]
    calc m_p * ∫ x in simplexFace p.1 p.2,
            scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]
        ≤ m_p * (2 * (∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
            2 * ∫ x in simplexFace p.1 p.2,
              (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left hmono hm_nn
      _ = 2 * (m_p * ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
            2 * (m_p * ∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
              (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) := by
          rw [← hface]; ring
      _ ≤ 2 * (Metric.diam p.1.closedInterior *
              ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
            2 * (Metric.diam (hmesh.interiorPartner p).1.closedInterior *
              ∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
                (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (min_le_left _ _) (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (min_le_right _ _) (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num))
  have hbij : ∑ p ∈ interiorMeshFacets Ω mesh,
      (Metric.diam (hmesh.interiorPartner p).1.closedInterior *
        ∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
          (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) =
      ∑ p ∈ interiorMeshFacets Ω mesh,
        (Metric.diam p.1.closedInterior *
          ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) :=
    Finset.sum_nbij hmesh.interiorPartner (fun _ hp_m ↦ (hmesh.interiorPartner_spec hp_m).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have := congrArg hmesh.interiorPartner heq
        rwa [hmesh.interiorPartner_interiorPartner hp₁,
          hmesh.interiorPartner_interiorPartner hp₂] at this)
      (fun r hr ↦ ⟨hmesh.interiorPartner r, (hmesh.interiorPartner_spec hr).1,
        hmesh.interiorPartner_interiorPartner hr⟩) fun _ _ ↦ rfl
  have hbdry_nn : 0 ≤ ∑ p ∈ boundaryMeshFacets Ω mesh,
      Metric.diam p.1.closedInterior *
        ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg Metric.diam_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcell_trace : ∀ T ∈ mesh,
      ∑ i : Fin (d + 1),
        Metric.diam T.closedInterior * ∫ x in simplexFace T i, (pPoly T x) ^ 2 ∂μHE[d - 1] ≤
      discreteTraceConst d k σ ^ 2 * ∫ x in T.closedInterior, (pPoly T x) ^ 2 := by
    intro T hT
    have hint_fr : IntegrableOn (fun x ↦ (pPoly T x) ^ 2)
        (frontier T.closedInterior) μHE[d - 1] := by
      have hp_cont : Continuous (fun x ↦ (pPoly T x) ^ 2) :=
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (hp T hT)).1.continuous.pow 2
      have hfr_fin : μHE[d - 1] (frontier T.closedInterior) < (∞ : ℝ≥0∞) := by
        rw [frontier_closedInterior_eq_iUnion_simplexFace]
        exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _)
          (ENNReal.sum_lt_top.mpr fun i _ ↦ euclideanHausdorffMeasure_simplexFace_lt_top T i)
      have hcpt_fr : IsCompact (frontier T.closedInterior) :=
        (isCompact_closedInterior T).of_isClosed_subset isClosed_frontier
          ((isClosed_closedInterior T).frontier_eq ▸ sdiff_subset)
      obtain ⟨M, hM⟩ := hcpt_fr.exists_bound_of_continuousOn hp_cont.continuousOn
      exact Measure.integrableOn_of_bounded hfr_fin.ne hp_cont.aestronglyMeasurable
        ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr
          (Eventually.of_forall fun x hx ↦ hM x hx))
    rw [← Finset.mul_sum, ← setIntegral_frontier_closedInterior_eq_sum T hint_fr]
    exact diam_mul_setIntegral_frontier_subset_sq_le (hmesh.isShapeRegularSimplex hT)
      Subset.rfl (hp T hT)
  calc (∑ p ∈ interiorMeshFacets Ω mesh,
          min (Metric.diam p.1.closedInterior)
            (Metric.diam (hmesh.interiorPartner p).1.closedInterior) *
            ∫ x in simplexFace p.1 p.2,
              scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
        2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
          Metric.diam p.1.closedInterior *
            ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1])
      ≤ (∑ p ∈ interiorMeshFacets Ω mesh,
          (2 * (Metric.diam p.1.closedInterior *
              ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) +
            2 * (Metric.diam (hmesh.interiorPartner p).1.closedInterior *
              ∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
                (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]))) +
        4 * (∑ p ∈ boundaryMeshFacets Ω mesh,
          Metric.diam p.1.closedInterior *
            ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) := by
          refine add_le_add (Finset.sum_le_sum hj_le) (by linarith)
    _ = 4 * (∑ T ∈ mesh, ∑ i : Fin (d + 1),
          Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, (pPoly T x) ^ 2 ∂μHE[d - 1]) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hbij,
            sum_mesh_facets_eq_boundary_add_interior Ω mesh
              (fun p ↦ Metric.diam p.1.closedInterior *
                ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1])]
          ring
    _ ≤ 4 * (∑ T ∈ mesh,
          discreteTraceConst d k σ ^ 2 * ∫ x in T.closedInterior, (pPoly T x) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell_trace) (by norm_num)
    _ = 4 * discreteTraceConst d k σ ^ 2 *
          ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]

/-- **Global `h⁻¹`-scaled broken discrete trace inequality** under `(σ, Q)`-conforming
quasi-uniformity: scaling interior jumps and boundary traces by `(simplexMeshDiam mesh)⁻¹` bounds
the penalty energy by `4 Q C_tr(d, k, σ)² h⁻² ‖p‖²_{L²(Ω)}` (equivalently `4 Q C_tr² h⁻¹ ‖p‖²`
before the extra `h⁻¹` penalty factor). -/
theorem IsConformingMesh.sum_inv_meshDiam_interiorJump_add_boundaryTrace_sq_le {d : ℕ} [NeZero d]
    {k : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (pPoly : MeshSimplex[d] → Euc[d] → ℝ)
    (hp : ∀ T ∈ mesh, pPoly T ∈ Module.polyFunSubmodule Euc[d] k) :
    (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2,
          scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
      2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) ≤
      4 * Q * discreteTraceConst d k σ ^ 2 * (simplexMeshDiam mesh)⁻¹ *
        ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2 := by
  have hh_pos : 0 < simplexMeshDiam mesh := hmesh.simplexMeshDiam_pos
  have hQ_pos : 0 < Q := hmesh.Q_pos
  have hmin_ge : ∀ p ∈ interiorMeshFacets Ω mesh,
      simplexMeshDiam mesh / Q ≤
        min (Metric.diam p.1.closedInterior)
          (Metric.diam (hmesh.interiorPartner p).1.closedInterior) := by
    intro p hp_m
    have hp_T : p.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hp_m).1
    have hq_T : (hmesh.interiorPartner p).1 ∈ mesh :=
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp_m).1).1
    exact le_min ((div_le_iff₀' hQ_pos).mpr (hmesh.simplexMeshDiam_le_mul_diam hp_T))
      ((div_le_iff₀' hQ_pos).mpr (hmesh.simplexMeshDiam_le_mul_diam hq_T))
  have hbdry_ge : ∀ p ∈ boundaryMeshFacets Ω mesh,
      simplexMeshDiam mesh / Q ≤ Metric.diam p.1.closedInterior := fun p hp_m ↦
    (div_le_iff₀' hQ_pos).mpr
      (hmesh.simplexMeshDiam_le_mul_diam (mem_boundaryMeshFacets_iff.mp hp_m).1)
  have hscale_pos : 0 < simplexMeshDiam mesh / Q := div_pos hh_pos hQ_pos
  have hmul : (simplexMeshDiam mesh / Q) *
      ((∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2,
            scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
        2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1])) ≤
      4 * discreteTraceConst d k σ ^ 2 *
        ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2 := by
    calc (simplexMeshDiam mesh / Q) *
          ((∑ p ∈ interiorMeshFacets Ω mesh,
              ∫ x in simplexFace p.1 p.2,
                scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
            2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
              ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]))
        = (∑ p ∈ interiorMeshFacets Ω mesh,
            (simplexMeshDiam mesh / Q) *
              ∫ x in simplexFace p.1 p.2,
                scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
          2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
            (simplexMeshDiam mesh / Q) *
              ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) := by
          rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_comm (simplexMeshDiam mesh / Q) 2,
            mul_assoc, Finset.mul_sum]
      _ ≤ (∑ p ∈ interiorMeshFacets Ω mesh,
            min (Metric.diam p.1.closedInterior)
              (Metric.diam (hmesh.interiorPartner p).1.closedInterior) *
              ∫ x in simplexFace p.1 p.2,
                scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
          2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
            Metric.diam p.1.closedInterior *
              ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1]) := by
          refine add_le_add (Finset.sum_le_sum fun p hp_m ↦ mul_le_mul_of_nonneg_right
            (hmin_ge p hp_m) (integral_nonneg fun _ ↦ sq_nonneg _))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp_m ↦ mul_le_mul_of_nonneg_right
              (hbdry_ge p hp_m) (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num))
      _ ≤ 4 * discreteTraceConst d k σ ^ 2 *
            ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2 :=
          IsConformingMesh.sum_interiorJump_add_boundaryTrace_sq_le hmesh pPoly hp
  calc (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2,
            scalarJump (pPoly p.1 x) (pPoly (hmesh.interiorPartner p).1 x) ^ 2 ∂μHE[d - 1]) +
        2 * (∑ p ∈ boundaryMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2, (pPoly p.1 x) ^ 2 ∂μHE[d - 1])
      ≤ (Q * (simplexMeshDiam mesh)⁻¹) *
          (4 * discreteTraceConst d k σ ^ 2 *
            ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2) := by
        have hinv : (simplexMeshDiam mesh / Q)⁻¹ = Q * (simplexMeshDiam mesh)⁻¹ := by
          rw [inv_div, div_eq_mul_inv]
        rw [← hinv]
        exact (le_inv_mul_iff₀ hscale_pos).mpr hmul
    _ = 4 * Q * discreteTraceConst d k σ ^ 2 * (simplexMeshDiam mesh)⁻¹ *
          ∑ T ∈ mesh, ∫ x in T.closedInterior, (pPoly T x) ^ 2 := by ring

/-- **Global Broken Tensor-Product Polynomial Inverse Inequality**: on any finite family of
aspect-ratio-bounded hyperrectangles `{openBox (a κ) (b κ)}_{κ : K}` in `ℝ^n` (`n > 0`, aspect
ratio `≤ γ`, minimum box size `hMin ≤ boxMeshSize (a κ) (b κ)`), the broken `H^k` seminorm of a
broken `Q_p` polynomial is bounded by `C_inv * hMin⁻¹ ^ k` times its broken `L²` norm. -/
theorem exists_broken_box_inverse_ineq {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ) (k : ℕ)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C_inv > 0, ∀ {K : Type*} [Fintype K] (a b : K → Fin n → ℝ) {hMin : ℝ},
      0 < hMin →
      (∀ κ : K, HasBoundedAspectRatio (a κ) (b κ) γ) →
      (∀ κ : K, hMin ≤ boxMeshSize (a κ) (b κ)) →
      ∀ q : K → coordPolySubmodule p,
        brokenSobolevSeminorm (fun κ ↦ openBox (a κ) (b κ)) k k le_rfl
          (WithLp.toLp 2 fun κ ↦ polyToWkp (openBox (a κ) (b κ))
            (isBounded_openBox (a κ) (b κ)) k (q κ)) ≤
        C_inv * hMin⁻¹ ^ k *
          brokenSobolevSeminorm (fun κ ↦ openBox (a κ) (b κ)) 0 k (Nat.zero_le k)
            (WithLp.toLp 2 fun κ ↦ polyToWkp (openBox (a κ) (b κ))
              (isBounded_openBox (a κ) (b κ)) k (q κ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_inverse_ineq_const hn p k hγ1
  refine ⟨C, hC_pos, fun {K} _ a b {hMin} hhMin hasp hmin q ↦ ?_⟩
  rw [brokenSobolevSeminorm_def, brokenSobolevSeminorm_def]
  refine _root_.HybridHighOrder.brokenNorm_le_of_pointwise (by positivity) fun κ ↦ ?_
  have hbox_pos : 0 < boxMeshSize (a κ) (b κ) :=
    boxMeshSize_pos hn (hasBoundedAspectRatio_iff.mp (hasp κ)).2.1
  have hinv_le : (boxMeshSize (a κ) (b κ))⁻¹ ^ k ≤ hMin⁻¹ ^ k :=
    pow_le_pow_left₀ (inv_nonneg.mpr hbox_pos.le) ((inv_le_inv₀ hbox_pos hhMin).mpr (hmin κ)) k
  have hzpow : boxMeshSize (a κ) (b κ) ^ (-(k : ℤ)) = (boxMeshSize (a κ) (b κ))⁻¹ ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hloc := hC (a κ) (b κ) (hasp κ) (q κ)
  rw [hzpow] at hloc
  rw [abs_of_nonneg (sobolevSeminorm_nonneg _ _ _ _ _),
    abs_of_nonneg (sobolevSeminorm_nonneg _ _ _ _ _)]
  exact hloc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv_le hC_pos.le) (sobolevSeminorm_nonneg _ _ _ _ _))

/-- **Global Broken Bramble–Hilbert Polynomial Approximation Theorem**: on any finite open cell
partition `{openBox (a κ) (b κ)}_{κ : K}` of `Ω ⊆ ℝ^n` (`n > 0`) by aspect-ratio-bounded
hyperrectangles of maximum size `h`, every `u ∈ W^{m, 2}(Ω)` admits a broken `Q_p` polynomial
approximant (`m ≤ p_i + 1`) achieving optimal `O(h^{m - j})` convergence across all broken `H^j`
seminorms (`0 ≤ j ≤ m`) simultaneously. -/
theorem exists_broken_box_brambleHilbert_approx {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ) (m : ℕ)
    (hmp : ∀ i : Fin n, m ≤ p i + 1) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ {K : Type*} [Fintype K] {Ω : Opens Euc[n]} (a b : K → Fin n → ℝ) {h : ℝ},
      0 ≤ h →
      (hpart : IsOpenCellPartition volume Ω (fun κ ↦ openBox (a κ) (b κ))) →
      (∀ κ : K, HasBoundedAspectRatio (a κ) (b κ) γ) →
      (∀ κ : K, boxMeshSize (a κ) (b κ) ≤ h) →
      ∀ u : TauCeti.Wkp volume Ω 2 m,
        ∃ q : K → coordPolySubmodule p, ∀ (j : ℕ) (hjm : j ≤ m),
          brokenSobolevSeminorm (fun κ ↦ openBox (a κ) (b κ)) j m hjm
            (toBrokenWkpL Ω (fun κ ↦ openBox (a κ) (b κ)) hpart.subset_domain m u -
              WithLp.toLp 2 fun κ ↦ polyToWkp (openBox (a κ) (b κ))
                (isBounded_openBox (a κ) (b κ)) m (q κ)) ≤
          C * h ^ (m - j) * sobolevSeminorm Ω m m le_rfl u := by
  obtain ⟨C, hC_pos, hC⟩ := exists_box_coordPoly_approx_const hn p m hmp hγ1
  refine ⟨C, hC_pos, fun {K} _ {Ω} a b {h} hh hpart hasp hmax u ↦ ?_⟩
  classical
  have hex : ∀ κ : K, ∃ qκ : coordPolySubmodule p, ∀ (j : ℕ) (hjm : j ≤ m),
      sobolevSeminorm (openBox (a κ) (b κ)) j m hjm
        (TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u -
          polyToWkp (openBox (a κ) (b κ)) (isBounded_openBox (a κ) (b κ)) m qκ) ≤
      C * boxMeshSize (a κ) (b κ) ^ (m - j) *
        sobolevSeminorm (openBox (a κ) (b κ)) m m le_rfl
          (TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u) :=
    fun κ ↦ hC (a κ) (b κ) (hasp κ) (TauCeti.Wkp.restrictL (hpart.subset_domain κ) m u)
  refine ⟨fun κ ↦ (hex κ).choose, fun j hjm ↦ ?_⟩
  rw [brokenSobolevSeminorm_def, ← brokenSobolevSeminorm_toBrokenWkpL hpart m m le_rfl u,
    brokenSobolevSeminorm_def]
  refine _root_.HybridHighOrder.brokenNorm_le_of_pointwise
    (mul_nonneg hC_pos.le (pow_nonneg hh _)) fun κ ↦ ?_
  rw [abs_of_nonneg (sobolevSeminorm_nonneg _ _ _ _ _),
    abs_of_nonneg (sobolevSeminorm_nonneg _ _ _ _ _)]
  simp only [PiLp.sub_apply, toBrokenWkpL_apply]
  have hbox_nn : 0 ≤ boxMeshSize (a κ) (b κ) :=
    (boxMeshSize_pos hn (hasBoundedAspectRatio_iff.mp (hasp κ)).2.1).le
  have hpow : boxMeshSize (a κ) (b κ) ^ (m - j) ≤ h ^ (m - j) :=
    pow_le_pow_left₀ hbox_nn (hmax κ) (m - j)
  exact ((hex κ).choose_spec j hjm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_pos.le)
      (sobolevSeminorm_nonneg _ _ _ _ _))

end DiscreteTraceInverseBrambleHilbert

end PaperLib.FiniteElement
