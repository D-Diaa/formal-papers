module

public import PaperLib.Geometry.DiscreteDifferential.PiecewiseFlat.TetrahedronMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Regge Deficit Angles, Conboye–Miller Curvature, and Piecewise Flat Ricci Flow

Combinatorial and analytic theory of finite 3-dimensional piecewise flat tetrahedral complexes,
Regge edge deficit angles and variational action, barycentric vertex and capped edge dual volumes,
Conboye–Miller discrete scalar, orthogonal sectional, and Ricci curvatures, the autonomous
piecewise flat Ricci flow vector field, stationarity and exact product-rule linearization at flat
metrics, and `(-1)`-homogeneity and `(-2)`-rescaling of unconstrained and constrained linearized
flow operators.

## Main definitions

- `PaperLib.PiecewiseFlat.TetrahedralComplex3D`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.localMetric`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.IsEuclideanMetric`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.IsSimplicial`.
- `PaperLib.PiecewiseFlat.TetrahedralComplex3D.deficitAngle`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.IsFlatMetric`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.vertexDualVolume`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.edgeDualVolume`.
- `PaperLib.PiecewiseFlat.TetrahedralComplex3D.vertEdgeMult`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.scalarCurvature`,
  `PaperLib.PiecewiseFlat.TetCornerTriple`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.sectionalCurvatureOrth`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.ricciCurvature`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.ricciFlowField`.
- `PaperLib.PiecewiseFlat.TetrahedralComplex3D.reggeAction`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.reducedRicciFlowField`.

## Main results

- `PaperLib.PiecewiseFlat.TetrahedralComplex3D.isOpen_isEuclideanMetric`.
- `TetrahedralComplex3D.sectionalCurvatureOrth_eq_half_sum_of_two_tet_sharing` (in
  `PaperLib.PiecewiseFlat`): reduction of orthogonal sectional curvature over 2-to-1 face stars.
- `PaperLib.PiecewiseFlat.TetrahedralComplex3D.sum_vertexDualVolume`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.sum_vertexDualVolume_mul_scalarCurvature`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.sum_mul_fderiv_deficitAngle_eq_zero`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.hasFDerivAt_reggeAction`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.fderiv_reggeAction_eq_zero_iff_isFlatMetric`.
- `PaperLib.PiecewiseFlat.TetrahedralComplex3D.contDiffAt_ricciFlowField`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.ricciFlowField_eq_zero_of_isFlatMetric`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.hasFDerivAt_ricciFlowField_of_isFlatMetric`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.fderiv_ricciFlowField_of_isFlatMetric_apply`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.ricciFlowField_smul`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.fderiv_ricciFlowField_smul`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.fderiv_reducedRicciFlowField_smul`.

## References

- T. Regge, *General relativity without coordinates*, Nuovo Cimento **19** (1961), 558–571,
  DOI `10.1007/bf02733251`.
- J. Cheeger, W. Müller, and R. Schrader, *On the curvature of piecewise flat spaces*, Comm. Math.
  Phys. **92** (1984), 405–454, DOI `10.1007/bf01210729`.
- R. Conboye and W. A. Miller, *Piecewise flat curvature and Ricci flow in three dimensions*,
  Asian J. Math. **21** (2017), no. 6, 1063–1098, DOI `10.4310/ajm.2017.v21.n6.a3`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  ISBN `978-3-540-64324-1`, DOI `10.1007/978-3-662-12494-9`.
- M. Berger, *Geometry I*, Springer, 1987, ISBN `978-3-540-11658-5`,
  DOI `10.1007/978-3-540-93815-6`.
-/

public section

open scoped Topology ContDiff

namespace PaperLib.PiecewiseFlat

/-! ### 1. Finite 3D Tetrahedral Complexes and Admissible Euclidean Metrics -/

/-- A finite 3-dimensional tetrahedral complex (encompassing both strict simplicial 3-complexes and
periodic toroidal `Δ`-complexes) with vertex carrier `V`, edge carrier `E`, and tetrahedron
carrier `T`. Every edge has endpoint vertices `edgeSrc`, `edgeTgt`, every tetrahedron carries
vertex and edge attachment maps `tetVert`, `tetEdge` compatible on unordered endpoints, and every
vertex and edge is incident to at least one tetrahedron. -/
@[ext]
structure TetrahedralComplex3D (V E T : Type*) where
  /-- Source vertex of an edge. -/
  edgeSrc : E → V
  /-- Target vertex of an edge. -/
  edgeTgt : E → V
  /-- Vertices of a tetrahedron indexed by `Fin 4`. -/
  tetVert : T → Fin 4 → V
  /-- Edges of a tetrahedron indexed by `TetEdge`. -/
  tetEdge : T → TetEdge → E
  /-- Each tetrahedron edge matches the unordered vertex pair of its endpoints. -/
  tetEdge_endpoints : ∀ (t : T) (i j : Fin 4) (hij : i ≠ j),
    s(edgeSrc (tetEdge t (mkTetEdge i j hij)), edgeTgt (tetEdge t (mkTetEdge i j hij))) =
      s(tetVert t i, tetVert t j)
  /-- Every vertex belongs to at least one tetrahedron. -/
  exists_tet_of_vert : ∀ v : V, ∃ (t : T) (i : Fin 4), tetVert t i = v
  /-- Every edge belongs to at least one tetrahedron. -/
  exists_tet_of_edge : ∀ e : E, ∃ (t : T) (e' : TetEdge), tetEdge t e' = e

/-- Ordered triples `(i, j, k)` of pairwise distinct vertices in `Fin 4`, representing a pointed
triangle corner at vertex `i` with base edge `{i, j}`, adjacent edge `{i, k}`, and opposite edge
`{j, k}`. -/
@[ext]
structure TetCornerTriple : Type where
  /-- Pointed corner vertex `i`. -/
  vert : Fin 4
  /-- Second vertex `j` of the base edge `{i, j}`. -/
  base : Fin 4
  /-- Third vertex `k` of the adjacent edge `{i, k}`. -/
  adj : Fin 4
  /-- `vert` and `base` are distinct. -/
  vert_ne_base : vert ≠ base
  /-- `vert` and `adj` are distinct. -/
  vert_ne_adj : vert ≠ adj
  /-- `base` and `adj` are distinct. -/
  base_ne_adj : base ≠ adj
deriving DecidableEq

namespace TetCornerTriple

/-- Canonical equivalence between `TetCornerTriple` and the subtype of distinct triples in
`Fin 4 × Fin 4 × Fin 4`. -/
@[expose] def tetCornerTripleEquiv :
    TetCornerTriple ≃ {p : Fin 4 × Fin 4 × Fin 4 // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
      where
  toFun p := ⟨(p.vert, p.base, p.adj), p.vert_ne_base, p.vert_ne_adj, p.base_ne_adj⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _, _, _⟩; rfl

instance : Fintype TetCornerTriple :=
  Fintype.ofEquiv _ tetCornerTripleEquiv.symm

/-- Base edge `{i, j}` of a pointed tetrahedron corner `(i, j, k)`. -/
def baseEdge (p : TetCornerTriple) : TetEdge := mkTetEdge p.vert p.base p.vert_ne_base

/-- Definitional unfolding of `TetCornerTriple.baseEdge`. -/
theorem baseEdge_def (p : TetCornerTriple) :
    p.baseEdge = mkTetEdge p.vert p.base p.vert_ne_base := by
  unfold baseEdge; rfl

/-- Adjacent edge `{i, k}` meeting `baseEdge` at the pointed vertex `i`. -/
def adjEdge (p : TetCornerTriple) : TetEdge := mkTetEdge p.vert p.adj p.vert_ne_adj

/-- Definitional unfolding of `TetCornerTriple.adjEdge`. -/
theorem adjEdge_def (p : TetCornerTriple) :
    p.adjEdge = mkTetEdge p.vert p.adj p.vert_ne_adj := by
  unfold adjEdge; rfl

/-- Opposite edge `{j, k}` across from the pointed vertex `i`. -/
def oppEdge (p : TetCornerTriple) : TetEdge := mkTetEdge p.base p.adj p.base_ne_adj

/-- Definitional unfolding of `TetCornerTriple.oppEdge`. -/
theorem oppEdge_def (p : TetCornerTriple) :
    p.oppEdge = mkTetEdge p.base p.adj p.base_ne_adj := by
  unfold oppEdge; rfl

/-- A tetrahedron has `24 = 4 · 3 · 2` pointed triangle corners. -/
theorem card_tetCornerTriple : Fintype.card TetCornerTriple = 24 := by
  rw [Fintype.card_congr tetCornerTripleEquiv]
  decide

end TetCornerTriple

namespace TetrahedralComplex3D

section Basic

variable {V E T : Type*} (C : TetrahedralComplex3D V E T)

/-- Restrict an edge-length assignment `ℓ : E → ℝ` to the 6 edges of tetrahedron `t`. -/
def localMetric (ℓ : E → ℝ) (t : T) : TetEdge → ℝ := fun e' ↦ ℓ (C.tetEdge t e')

/-- Definitional unfolding of `TetrahedralComplex3D.localMetric`. -/
theorem localMetric_def (ℓ : E → ℝ) (t : T) :
    C.localMetric ℓ t = fun e' ↦ ℓ (C.tetEdge t e') := by
  unfold localMetric; rfl

@[grind =]
theorem localMetric_apply (ℓ : E → ℝ) (t : T) (e' : TetEdge) :
    C.localMetric ℓ t e' = ℓ (C.tetEdge t e') := by
  unfold localMetric; rfl

@[simp, grind =]
theorem localMetric_smul (c : ℝ) (ℓ : E → ℝ) (t : T) :
    C.localMetric (c • ℓ) t = c • C.localMetric ℓ t := by
  unfold localMetric; rfl

/-- Continuous linear restriction map `ℓ ↦ C.localMetric ℓ t` on `E → ℝ`. -/
noncomputable def localMetricCLM (t : T) : (E → ℝ) →L[ℝ] (TetEdge → ℝ) :=
  ContinuousLinearMap.pi fun e' ↦ ContinuousLinearMap.proj (C.tetEdge t e')

@[simp, grind =]
theorem localMetricCLM_apply (t : T) (ℓ : E → ℝ) :
    C.localMetricCLM t ℓ = C.localMetric ℓ t := by
  unfold localMetricCLM localMetric; rfl

/-- Every tetrahedron in `C` is realized as a nondegenerate Euclidean tetrahedron under `ℓ`. -/
@[expose] def IsEuclideanMetric (ℓ : E → ℝ) : Prop :=
  ∀ t : T, IsEuclideanTetMetric (C.localMetric ℓ t)

/-- Definitional unfolding of `TetrahedralComplex3D.IsEuclideanMetric`. -/
theorem isEuclideanMetric_def (ℓ : E → ℝ) :
    C.IsEuclideanMetric ℓ = ∀ t : T, IsEuclideanTetMetric (C.localMetric ℓ t) := rfl

@[grind =]
theorem isEuclideanMetric_iff (ℓ : E → ℝ) :
    C.IsEuclideanMetric ℓ ↔ ∀ t : T, IsEuclideanTetMetric (C.localMetric ℓ t) := Iff.rfl

/-- Every edge has strictly positive length under an admissible Euclidean metric. -/
theorem IsEuclideanMetric.edge_pos {C : TetrahedralComplex3D V E T} {ℓ : E → ℝ}
    (hℓ : C.IsEuclideanMetric ℓ) (e : E) : 0 < ℓ e := by
  obtain ⟨t, e', rfl⟩ := C.exists_tet_of_edge e
  simpa [localMetric_apply] using (hℓ t).1 e'

/-- Positive scalar rescaling preserves `IsEuclideanMetric`. -/
theorem IsEuclideanMetric.smul {C : TetrahedralComplex3D V E T} {c : ℝ} (hc : 0 < c) {ℓ : E → ℝ}
    (hℓ : C.IsEuclideanMetric ℓ) : C.IsEuclideanMetric (c • ℓ) := by
  intro t
  rw [C.localMetric_smul]
  exact isEuclideanTetMetric_smul hc (hℓ t)

/-- The admissible Euclidean metric cone `IsEuclideanMetric` is open in `E → ℝ`. -/
theorem isOpen_isEuclideanMetric [Finite T] :
    IsOpen {ℓ : E → ℝ | C.IsEuclideanMetric ℓ} := by
  have hset : {ℓ : E → ℝ | C.IsEuclideanMetric ℓ} =
      ⋂ t : T, (C.localMetricCLM t) ⁻¹' {L : TetEdge → ℝ | IsEuclideanTetMetric L} := by
    ext ℓ
    simp [IsEuclideanMetric]
  rw [hset]
  exact isOpen_iInter_of_finite fun t ↦
    isOpen_isEuclideanTetMetric.preimage (C.localMetricCLM t).continuous

/-- Strict simpliciality predicate: every edge has distinct endpoints and every tetrahedron maps
`Fin 4` injectively into `V`. -/
def IsSimplicial : Prop :=
  (∀ e : E, C.edgeSrc e ≠ C.edgeTgt e) ∧ (∀ t : T, Function.Injective (C.tetVert t))

/-- Definitional unfolding of `TetrahedralComplex3D.IsSimplicial`. -/
theorem isSimplicial_def :
    C.IsSimplicial =
      ((∀ e : E, C.edgeSrc e ≠ C.edgeTgt e) ∧ (∀ t : T, Function.Injective (C.tetVert t))) := by
  unfold IsSimplicial; rfl

@[grind =]
theorem isSimplicial_iff :
    C.IsSimplicial ↔
      (∀ e : E, C.edgeSrc e ≠ C.edgeTgt e) ∧ (∀ t : T, Function.Injective (C.tetVert t)) := by
  rw [isSimplicial_def]

/-- A complex is simplicial if and only if every tetrahedron's vertex map `tetVert t` is
injective. -/
theorem isSimplicial_iff_injective :
    C.IsSimplicial ↔ ∀ t : T, Function.Injective (C.tetVert t) := by
  rw [isSimplicial_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun e ↦ ?_, h⟩⟩
  obtain ⟨t, ⟨x, hx⟩, rfl⟩ := C.exists_tet_of_edge e
  revert hx
  refine Sym2.ind (fun i j hij ↦ ?_) x
  have hij' : i ≠ j := Sym2.mk_isDiag_iff.not.mp hij
  have hpair := C.tetEdge_endpoints t i j hij'
  change s(C.edgeSrc (C.tetEdge t ⟨s(i, j), hij⟩),
      C.edgeTgt (C.tetEdge t ⟨s(i, j), hij⟩)) = s(C.tetVert t i, C.tetVert t j) at hpair
  intro heq
  have hdiag : (s(C.tetVert t i, C.tetVert t j) : Sym2 V).IsDiag := by
    rw [← hpair, heq]
    exact Sym2.mk_isDiag_iff.mpr rfl
  exact hij' ((h t) (Sym2.mk_isDiag_iff.mp hdiag))

end Basic

/-! ### 2. Regge Deficit Angles, Flatness, and Barycentric Dual Volumes -/

section ReggeAndDualVolumes

variable {V E T : Type*} (C : TetrahedralComplex3D V E T)

/-- Regge deficit angle `ε_e(ℓ) = 2π - ∑_{(t, e') ↦ e} θ_{e'}(ℓ|_t)` around edge `e`. -/
noncomputable def deficitAngle [DecidableEq E] [Fintype T] (ℓ : E → ℝ) (e : E) : ℝ :=
  2 * Real.pi -
    ∑ t : T, ∑ e' : TetEdge,
      if C.tetEdge t e' = e then tetDihedralAngle (C.localMetric ℓ t) e' else 0

/-- Definitional unfolding of `TetrahedralComplex3D.deficitAngle`. -/
theorem deficitAngle_def [DecidableEq E] [Fintype T] (ℓ : E → ℝ) (e : E) :
    C.deficitAngle ℓ e =
      2 * Real.pi -
        ∑ t : T, ∑ e' : TetEdge,
          if C.tetEdge t e' = e then tetDihedralAngle (C.localMetric ℓ t) e' else 0 := by
  unfold deficitAngle; rfl

/-- Flatness predicate: every edge has vanishing Regge deficit angle `ε_e(ℓ) = 0`. -/
def IsFlatMetric [DecidableEq E] [Fintype T] (ℓ : E → ℝ) : Prop :=
  ∀ e : E, C.deficitAngle ℓ e = 0

/-- Definitional unfolding of `TetrahedralComplex3D.IsFlatMetric`. -/
theorem isFlatMetric_def [DecidableEq E] [Fintype T] (ℓ : E → ℝ) :
    C.IsFlatMetric ℓ = ∀ e : E, C.deficitAngle ℓ e = 0 := by
  unfold IsFlatMetric; rfl

@[grind =]
theorem isFlatMetric_iff [DecidableEq E] [Fintype T] (ℓ : E → ℝ) :
    C.IsFlatMetric ℓ ↔ ∀ e : E, C.deficitAngle ℓ e = 0 := by
  rw [isFlatMetric_def]

/-- Barycentric dual volume `V_v(ℓ) = (1/4) ∑_{t, i : ι_t(i) = v} vol(ℓ|_t)` at vertex `v`. -/
noncomputable def vertexDualVolume [DecidableEq V] [Fintype T] (ℓ : E → ℝ) (v : V) : ℝ :=
  (1 / 4 : ℝ) *
    ∑ t : T, ∑ i : Fin 4, if C.tetVert t i = v then tetVolume (C.localMetric ℓ t) else 0

/-- Definitional unfolding of `TetrahedralComplex3D.vertexDualVolume`. -/
theorem vertexDualVolume_def [DecidableEq V] [Fintype T] (ℓ : E → ℝ) (v : V) :
    C.vertexDualVolume ℓ v =
      (1 / 4 : ℝ) *
        ∑ t : T, ∑ i : Fin 4, if C.tetVert t i = v then tetVolume (C.localMetric ℓ t) else 0 := by
  unfold vertexDualVolume; rfl

/-- `vertexDualVolume` is always nonnegative. -/
theorem vertexDualVolume_nonneg [DecidableEq V] [Fintype T] (ℓ : E → ℝ) (v : V) :
    0 ≤ C.vertexDualVolume ℓ v := by
  rw [vertexDualVolume_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact tetVolume_nonneg _
  · exact le_rfl

/-- Under `IsEuclideanMetric ℓ`, every vertex has strictly positive barycentric dual volume. -/
theorem IsEuclideanMetric.vertexDualVolume_pos [DecidableEq V] [Fintype T]
    {C : TetrahedralComplex3D V E T} {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (v : V) :
    0 < C.vertexDualVolume ℓ v := by
  obtain ⟨t₀, i₀, hvi₀⟩ := C.exists_tet_of_vert v
  rw [vertexDualVolume_def]
  refine mul_pos (by norm_num) ?_
  have hterm_nonneg : ∀ t : T, 0 ≤ ∑ i : Fin 4,
      if C.tetVert t i = v then tetVolume (C.localMetric ℓ t) else 0 := fun t ↦
    Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact tetVolume_nonneg _
      · exact le_rfl
  have ht₀_pos : 0 < ∑ i : Fin 4,
      if C.tetVert t₀ i = v then tetVolume (C.localMetric ℓ t₀) else 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        0 ≤ (if C.tetVert t₀ i = v then tetVolume (C.localMetric ℓ t₀) else 0) := fun i _ ↦ by
      split_ifs
      · exact tetVolume_nonneg _
      · exact le_rfl
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
    simp only [hvi₀, ↓reduceIte] at hsingle
    exact lt_of_lt_of_le (hℓ t₀).tetVolume_pos hsingle
  exact Finset.sum_pos' (fun t _ ↦ hterm_nonneg t) ⟨t₀, Finset.mem_univ t₀, ht₀_pos⟩

/-- When `tetVert t` is injective, the vertex-incidence sum over `Fin 4` simplifies to a single
membership indicator on `Set.range (C.tetVert t)`. -/
theorem sum_ite_tetVert_eq_of_injective [DecidableEq V] (ℓ : E → ℝ) (t : T) (v : V)
    (hinj : Function.Injective (C.tetVert t)) [Decidable (v ∈ Set.range (C.tetVert t))] :
    (∑ i : Fin 4, if C.tetVert t i = v then tetVolume (C.localMetric ℓ t) else 0) =
      if v ∈ Set.range (C.tetVert t) then tetVolume (C.localMetric ℓ t) else 0 := by
  by_cases hv : v ∈ Set.range (C.tetVert t)
  · obtain ⟨i₀, hi₀⟩ := hv
    rw [ite_eq_left ⟨i₀, hi₀⟩, Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hjne
      have hne : C.tetVert t j ≠ v := fun h ↦ hjne (hinj (h.trans hi₀.symm))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : C.tetVert t i ≠ v := fun h ↦ hv ⟨i, h⟩
    simp [hne]

/-- On a simplicial complex, `vertexDualVolume` sums `tetVolume` over tetrahedra containing `v`. -/
theorem IsSimplicial.vertexDualVolume_eq [DecidableEq V] [Fintype T]
    {C : TetrahedralComplex3D V E T} (hS : C.IsSimplicial) (ℓ : E → ℝ) (v : V)
    [∀ t : T, Decidable (v ∈ Set.range (C.tetVert t))] :
    C.vertexDualVolume ℓ v =
      (1 / 4 : ℝ) * ∑ t : T,
        if v ∈ Set.range (C.tetVert t) then tetVolume (C.localMetric ℓ t) else 0 := by
  rw [vertexDualVolume_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact C.sum_ite_tetVert_eq_of_injective ℓ t v (hS.2 t)

/-- Capped dual edge volume `V_e(ℓ) = (1/2) (V_{src(e)}(ℓ) + V_{tgt(e)}(ℓ))`. -/
noncomputable def edgeDualVolume [DecidableEq V] [Fintype T] (ℓ : E → ℝ) (e : E) : ℝ :=
  (1 / 2 : ℝ) * (C.vertexDualVolume ℓ (C.edgeSrc e) + C.vertexDualVolume ℓ (C.edgeTgt e))

/-- Definitional unfolding of `TetrahedralComplex3D.edgeDualVolume`. -/
theorem edgeDualVolume_def [DecidableEq V] [Fintype T] (ℓ : E → ℝ) (e : E) :
    C.edgeDualVolume ℓ e =
      (1 / 2 : ℝ) * (C.vertexDualVolume ℓ (C.edgeSrc e) + C.vertexDualVolume ℓ (C.edgeTgt e)) := by
  unfold edgeDualVolume; rfl

/-- `edgeDualVolume` is always nonnegative. -/
theorem edgeDualVolume_nonneg [DecidableEq V] [Fintype T] (ℓ : E → ℝ) (e : E) :
    0 ≤ C.edgeDualVolume ℓ e := by
  rw [edgeDualVolume_def]
  exact mul_nonneg (by norm_num)
    (add_nonneg (C.vertexDualVolume_nonneg ℓ _) (C.vertexDualVolume_nonneg ℓ _))

/-- Under `IsEuclideanMetric ℓ`, every edge has strictly positive capped dual volume. -/
theorem IsEuclideanMetric.edgeDualVolume_pos [DecidableEq V] [Fintype T]
    {C : TetrahedralComplex3D V E T} {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) :
    0 < C.edgeDualVolume ℓ e := by
  rw [edgeDualVolume_def]
  exact mul_pos (by norm_num) (add_pos (hℓ.vertexDualVolume_pos _) (hℓ.vertexDualVolume_pos _))

end ReggeAndDualVolumes

/-! ### 3. Conboye–Miller Discrete Curvatures and Piecewise Flat Ricci Flow -/

section ConboyeMillerCurvatures

variable {V E T : Type*} (C : TetrahedralComplex3D V E T)

/-- Vertex-edge incidence multiplicity: `1` for each endpoint (`src`, `tgt`) matching `v`, so `2`
total across `v : V` even when an edge forms a loop in a periodic `Δ`-complex. -/
def vertEdgeMult [DecidableEq V] (v : V) (e : E) : ℝ :=
  (if C.edgeSrc e = v then 1 else 0) + (if C.edgeTgt e = v then 1 else 0)

/-- Definitional unfolding of `TetrahedralComplex3D.vertEdgeMult`. -/
theorem vertEdgeMult_def [DecidableEq V] (v : V) (e : E) :
    C.vertEdgeMult v e =
      (if C.edgeSrc e = v then 1 else 0) + (if C.edgeTgt e = v then 1 else 0) := by
  unfold vertEdgeMult; rfl

/-- `vertEdgeMult` is nonnegative. -/
theorem vertEdgeMult_nonneg [DecidableEq V] (v : V) (e : E) : 0 ≤ C.vertEdgeMult v e := by
  rw [vertEdgeMult_def]
  positivity

/-- When `edgeSrc e ≠ edgeTgt e`, `vertEdgeMult v e` is `1` if `v = src ∨ v = tgt` and `0`
otherwise. -/
theorem vertEdgeMult_eq_ite_of_ne [DecidableEq V] {v : V} {e : E}
    (hne : C.edgeSrc e ≠ C.edgeTgt e) :
    C.vertEdgeMult v e = if v = C.edgeSrc e ∨ v = C.edgeTgt e then 1 else 0 := by
  rw [vertEdgeMult_def]
  by_cases h1 : C.edgeSrc e = v <;> by_cases h2 : C.edgeTgt e = v
  · exact absurd (h1.trans h2.symm) hne
  · simp only [h1, h2, ↓reduceIte, true_or]; norm_num
  · simp only [h1, h2, ↓reduceIte, or_true]; norm_num
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Total vertex-edge multiplicity of any edge `e` across all vertices equals `2`. -/
theorem sum_vertEdgeMult [Fintype V] [DecidableEq V] (e : E) :
    ∑ v : V, C.vertEdgeMult v e = 2 := by
  simp only [vertEdgeMult_def, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  norm_num

/-- Conboye–Miller discrete scalar curvature `R_v(ℓ) = V_v(ℓ)⁻¹ ∑_{e ∋ v} ℓ_e ε_e(ℓ)` at vertex
`v`. -/
noncomputable def scalarCurvature [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (v : V) : ℝ :=
  (C.vertexDualVolume ℓ v)⁻¹ * ∑ e : E, C.vertEdgeMult v e * ℓ e * C.deficitAngle ℓ e

/-- Definitional unfolding of `TetrahedralComplex3D.scalarCurvature`. -/
theorem scalarCurvature_def [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (v : V) :
    C.scalarCurvature ℓ v =
      (C.vertexDualVolume ℓ v)⁻¹ * ∑ e : E, C.vertEdgeMult v e * ℓ e * C.deficitAngle ℓ e := by
  unfold scalarCurvature; rfl

/-- Conboye–Miller discrete orthogonal sectional curvature `K_e^⊥(ℓ)` along edge `e`, summing over
all tetrahedron triangle corners adjacent to `e` with weight `1/4` (accounting for the two
tetrahedra sharing each interior triangular 2-face). -/
noncomputable def sectionalCurvatureOrth [DecidableEq V] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (e : E) : ℝ :=
  (C.edgeDualVolume ℓ e)⁻¹ *
    (ℓ e * C.deficitAngle ℓ e +
      ∑ t : T, ∑ p : TetCornerTriple,
        if C.tetEdge t p.baseEdge = e then
          (1 / 4 : ℝ) * ℓ (C.tetEdge t p.adjEdge) *
            triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge)) *
            C.deficitAngle ℓ (C.tetEdge t p.adjEdge)
        else 0)

/-- Definitional unfolding of `TetrahedralComplex3D.sectionalCurvatureOrth`. -/
theorem sectionalCurvatureOrth_def [DecidableEq V] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (e : E) :
    C.sectionalCurvatureOrth ℓ e =
      (C.edgeDualVolume ℓ e)⁻¹ *
        (ℓ e * C.deficitAngle ℓ e +
          ∑ t : T, ∑ p : TetCornerTriple,
            if C.tetEdge t p.baseEdge = e then
              (1 / 4 : ℝ) * ℓ (C.tetEdge t p.adjEdge) *
                triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge)) *
                C.deficitAngle ℓ (C.tetEdge t p.adjEdge)
            else 0) := by
  unfold sectionalCurvatureOrth; rfl

/-- When a pointed triangle-star index set `Star` around edge `e` pairs 2-to-1 with tetrahedron
corners `(t, p)` whose base edge equals `e`, the `(1/4)`-weighted tetrahedron-corner sum in
`sectionalCurvatureOrth` equals the `(1/2)`-weighted `Star` sum. -/
theorem sectionalCurvatureOrth_eq_half_sum_of_two_tet_sharing
    [DecidableEq V] [DecidableEq E] [Fintype T] {Star : Type*} [Fintype Star]
    (ℓ : E → ℝ) (e : E) (adjEdgeStar oppEdgeStar : Star → E)
    (equiv : Star × Bool ≃ {tp : T × TetCornerTriple // C.tetEdge tp.1 tp.2.baseEdge = e})
    (hadj : ∀ τ : Star, ∀ b : Bool,
      C.tetEdge (equiv (τ, b)).1.1 (equiv (τ, b)).1.2.adjEdge = adjEdgeStar τ)
    (hopp : ∀ τ : Star, ∀ b : Bool,
      C.tetEdge (equiv (τ, b)).1.1 (equiv (τ, b)).1.2.oppEdge = oppEdgeStar τ) :
    C.sectionalCurvatureOrth ℓ e =
      (C.edgeDualVolume ℓ e)⁻¹ *
        (ℓ e * C.deficitAngle ℓ e +
          ∑ τ : Star,
            (1 / 2 : ℝ) * ℓ (adjEdgeStar τ) *
              triCosSq (ℓ e) (ℓ (adjEdgeStar τ)) (ℓ (oppEdgeStar τ)) *
              C.deficitAngle ℓ (adjEdgeStar τ)) := by
  rw [sectionalCurvatureOrth_def]
  congr 2
  let f : T × TetCornerTriple → ℝ := fun tp ↦
    (1 / 4 : ℝ) * ℓ (C.tetEdge tp.1 tp.2.adjEdge) *
      triCosSq (ℓ e) (ℓ (C.tetEdge tp.1 tp.2.adjEdge)) (ℓ (C.tetEdge tp.1 tp.2.oppEdge)) *
      C.deficitAngle ℓ (C.tetEdge tp.1 tp.2.adjEdge)
  have h1 : (∑ t : T, ∑ p : TetCornerTriple,
        if C.tetEdge t p.baseEdge = e then f (t, p) else 0) =
      ∑ tp : {tp : T × TetCornerTriple // C.tetEdge tp.1 tp.2.baseEdge = e}, f tp.1 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun tp : T × TetCornerTriple ↦ C.tetEdge tp.1 tp.2.baseEdge = e)
      (Finset.univ.filter fun tp : T × TetCornerTriple ↦ C.tetEdge tp.1 tp.2.baseEdge = e)
      (fun x ↦ by simp) f
  rw [h1]
  have h2 : (∑ tp : {tp : T × TetCornerTriple // C.tetEdge tp.1 tp.2.baseEdge = e}, f tp.1) =
      ∑ x : Star × Bool, f (equiv x).1 :=
    (Fintype.sum_equiv equiv (fun x ↦ f (equiv x).1) (fun tp ↦ f tp.1) (fun _ ↦ rfl)).symm
  rw [h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [f, hadj, hopp]
  ring

/-- Conboye–Miller discrete Ricci curvature `Rc_e(ℓ) = (1/4)(R_{src(e)}(ℓ) + R_{tgt(e)}(ℓ)) -
K_e^⊥(ℓ)` along edge `e`. -/
noncomputable def ricciCurvature [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (e : E) : ℝ :=
  (1 / 4 : ℝ) * (C.scalarCurvature ℓ (C.edgeSrc e) + C.scalarCurvature ℓ (C.edgeTgt e)) -
    C.sectionalCurvatureOrth ℓ e

/-- Definitional unfolding of `TetrahedralComplex3D.ricciCurvature`. -/
theorem ricciCurvature_def [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (e : E) :
    C.ricciCurvature ℓ e =
      (1 / 4 : ℝ) * (C.scalarCurvature ℓ (C.edgeSrc e) + C.scalarCurvature ℓ (C.edgeTgt e)) -
        C.sectionalCurvatureOrth ℓ e := by
  unfold ricciCurvature; rfl

/-- Piecewise flat Ricci flow vector field `F_e(ℓ) = -ℓ_e Rc_e(ℓ)`. -/
noncomputable def ricciFlowField [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) : E → ℝ :=
  fun e ↦ -ℓ e * C.ricciCurvature ℓ e

/-- Definitional unfolding of `TetrahedralComplex3D.ricciFlowField`. -/
theorem ricciFlowField_def [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) :
    C.ricciFlowField ℓ = fun e ↦ -ℓ e * C.ricciCurvature ℓ e := by
  unfold ricciFlowField; rfl

@[grind =]
theorem ricciFlowField_apply [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    (ℓ : E → ℝ) (e : E) :
    C.ricciFlowField ℓ e = -ℓ e * C.ricciCurvature ℓ e := by
  unfold ricciFlowField; rfl

end ConboyeMillerCurvatures

/-! ### 4. Regge Functional, Total Scalar Curvature, and Variational Identity -/

section ReggeVariational

variable {V E T : Type*} (C : TetrahedralComplex3D V E T)

/-- Discrete Einstein–Hilbert–Regge action `S_Regge(ℓ) = ∑_{e ∈ E} ℓ_e ε_e(ℓ)`. -/
noncomputable def reggeAction [Fintype E] [DecidableEq E] [Fintype T] (ℓ : E → ℝ) : ℝ :=
  ∑ e : E, ℓ e * C.deficitAngle ℓ e

/-- Definitional unfolding of `TetrahedralComplex3D.reggeAction`. -/
theorem reggeAction_def [Fintype E] [DecidableEq E] [Fintype T] (ℓ : E → ℝ) :
    C.reggeAction ℓ = ∑ e : E, ℓ e * C.deficitAngle ℓ e := by
  unfold reggeAction; rfl

/-- Total dual volume conservation: `∑_v V_v(ℓ) = ∑_t vol(ℓ|_t)`. -/
theorem sum_vertexDualVolume [Fintype V] [DecidableEq V] [Fintype T] (ℓ : E → ℝ) :
    ∑ v : V, C.vertexDualVolume ℓ v = ∑ t : T, tetVolume (C.localMetric ℓ t) := by
  simp only [vertexDualVolume_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (t : T) : (∑ v : V, ∑ i : Fin 4,
      if C.tetVert t i = v then tetVolume (C.localMetric ℓ t) else 0) =
      4 * tetVolume (C.localMetric ℓ t) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
  norm_num

/-- Total discrete scalar curvature equals twice the Regge action:
`∑_v V_v(ℓ) R_v(ℓ) = 2 S_Regge(ℓ)`. -/
theorem sum_vertexDualVolume_mul_scalarCurvature
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) :
    ∑ v : V, C.vertexDualVolume ℓ v * C.scalarCurvature ℓ v = 2 * C.reggeAction ℓ := by
  have hterm (v : V) : C.vertexDualVolume ℓ v * C.scalarCurvature ℓ v =
      ∑ e : E, C.vertEdgeMult v e * ℓ e * C.deficitAngle ℓ e := by
    rw [scalarCurvature_def, mul_inv_cancel_left₀ (hℓ.vertexDualVolume_pos v).ne']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, C.sum_vertEdgeMult, reggeAction_def, Finset.mul_sum, mul_assoc]

private lemma hasFDerivAt_finset_sum {E₀ F₀ ι : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (s : Finset ι) (f : ι → E₀ → F₀) (f' : ι → E₀ →L[ℝ] F₀) (x : E₀)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  have hfun : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by ext y; simp
  rw [hfun]
  exact HasFDerivAt.sum hf

/-- `C.deficitAngle · e` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_deficitAngle [Fintype E] [DecidableEq E] [Fintype T] {n : ℕ∞ω}
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) :
    ContDiffAt ℝ n (fun ℓ' ↦ C.deficitAngle ℓ' e) ℓ := by
  simp_rw [deficitAngle_def]
  refine ContDiffAt.sub contDiffAt_const (ContDiffAt.sum fun t _ ↦ ContDiffAt.sum fun e' _ ↦ ?_)
  by_cases hte : C.tetEdge t e' = e
  · simp only [hte, ↓reduceIte]
    have hcomp : (fun ℓ' ↦ tetDihedralAngle (C.localMetric ℓ' t) e') =
        (fun L' ↦ tetDihedralAngle L' e') ∘ (C.localMetricCLM t) := rfl
    rw [hcomp]
    exact (contDiffAt_tetDihedralAngle (hℓ t) e').comp ℓ (C.localMetricCLM t).contDiff.contDiffAt
  · simp only [hte, ↓reduceIte]
    exact contDiffAt_const

/-- Exact chain-rule Fréchet derivative of `C.deficitAngle · e` at a Euclidean metric `ℓ`. -/
theorem hasFDerivAt_deficitAngle [Finite E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) :
    HasFDerivAt (fun ℓ' ↦ C.deficitAngle ℓ' e)
      (-∑ t : T, ∑ e' : TetEdge,
        if C.tetEdge t e' = e then
          (fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t)).comp
            (C.localMetricCLM t)
        else 0) ℓ := by
  have := Fintype.ofFinite E
  have hterm (t : T) (e' : TetEdge) :
      HasFDerivAt
        (fun ℓ' ↦ if C.tetEdge t e' = e then tetDihedralAngle (C.localMetric ℓ' t) e' else 0)
        (if C.tetEdge t e' = e then
          (fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t)).comp
            (C.localMetricCLM t)
        else 0) ℓ := by
    by_cases hte : C.tetEdge t e' = e
    · simp only [hte, ↓reduceIte]
      have hd : HasFDerivAt (fun L ↦ tetDihedralAngle L e')
          (fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t))
          (C.localMetric ℓ t) :=
        ((contDiffAt_tetDihedralAngle (n := 1) (hℓ t) e').differentiableAt one_ne_zero).hasFDerivAt
      exact hd.comp ℓ (C.localMetricCLM t).hasFDerivAt
    · simp only [hte, ↓reduceIte]
      exact hasFDerivAt_const (0 : ℝ) ℓ
  have hsum := hasFDerivAt_finset_sum Finset.univ _ _ ℓ fun t _ ↦
    hasFDerivAt_finset_sum Finset.univ _ _ ℓ fun e' _ ↦ hterm t e'
  have hsub := (hasFDerivAt_const (2 * Real.pi) ℓ).sub hsum
  simp_rw [deficitAngle_def]
  refine hsub.congr_fderiv ?_
  ext δ
  simp

/-- Directional formula for `fderiv ℝ (fun ℓ' ↦ C.deficitAngle ℓ' e) ℓ δ`. -/
theorem fderiv_deficitAngle_apply [Finite E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) (δ : E → ℝ) :
    fderiv ℝ (fun ℓ' ↦ C.deficitAngle ℓ' e) ℓ δ =
      -∑ t : T, ∑ e' : TetEdge,
        if C.tetEdge t e' = e then
          fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t) (C.localMetric δ t)
        else 0 := by
  have := Fintype.ofFinite E
  rw [(C.hasFDerivAt_deficitAngle hℓ e).fderiv]
  simp only [neg_apply, sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  split_ifs <;> simp

/-- **3D Schläfli identity for a finite tetrahedral complex**:
`∑_e ℓ_e Dε_e(ℓ)(δ) = 0` at every admissible Euclidean metric `ℓ`. -/
theorem sum_mul_fderiv_deficitAngle_eq_zero [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (δ : E → ℝ) :
    ∑ e : E, ℓ e * fderiv ℝ (fun ℓ' ↦ C.deficitAngle ℓ' e) ℓ δ = 0 := by
  simp_rw [C.fderiv_deficitAngle_apply hℓ, mul_neg, Finset.sum_neg_distrib, neg_eq_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [Finset.sum_comm]
  have hterm (e' : TetEdge) :
      (∑ x : E, ℓ x *
        if C.tetEdge t e' = x then
          fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t) (C.localMetric δ t)
        else 0) =
      C.localMetric ℓ t e' *
        fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t) (C.localMetric δ t) := by
    have hcond (x : E) : (ℓ x * if C.tetEdge t e' = x then
        fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t) (C.localMetric δ t) else 0) =
        if C.tetEdge t e' = x then
          ℓ x * fderiv ℝ (fun L ↦ tetDihedralAngle L e') (C.localMetric ℓ t) (C.localMetric δ t)
        else 0 := by split_ifs <;> simp
    simp only [hcond, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, localMetric_apply]
  simp_rw [hterm]
  exact sum_mul_fderiv_tetDihedralAngle_eq_zero (hℓ t) (C.localMetric δ t)

/-- `C.reggeAction` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_reggeAction [Fintype E] [DecidableEq E] [Fintype T] {n : ℕ∞ω}
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) :
    ContDiffAt ℝ n C.reggeAction ℓ := by
  have hfun : C.reggeAction = fun ℓ' ↦ ∑ e : E, ℓ' e * C.deficitAngle ℓ' e := rfl
  rw [hfun]
  exact ContDiffAt.sum fun e _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).contDiff.contDiffAt.mul
      (C.contDiffAt_deficitAngle hℓ e)

/-- **Regge variational identity**: at every Euclidean metric `ℓ`, the Fréchet derivative of
`S_Regge` is `δ ↦ ∑_e ε_e(ℓ) δ_e` (all `ℓ_e Dε_e` terms cancel by the 3D Schläfli identity). -/
theorem hasFDerivAt_reggeAction [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) :
    HasFDerivAt C.reggeAction
      (∑ e : E, C.deficitAngle ℓ e •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ℓ := by
  have hterm (e : E) : HasFDerivAt (fun ℓ' ↦ ℓ' e * C.deficitAngle ℓ' e)
      (ℓ e • fderiv ℝ (fun ℓ' ↦ C.deficitAngle ℓ' e) ℓ +
        C.deficitAngle ℓ e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ℓ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).hasFDerivAt).mul
      (((C.contDiffAt_deficitAngle (n := 1) hℓ e).differentiableAt one_ne_zero).hasFDerivAt)
  have hsum : HasFDerivAt (fun ℓ' ↦ ∑ e : E, ℓ' e * C.deficitAngle ℓ' e) _ ℓ :=
    hasFDerivAt_finset_sum Finset.univ _ _ ℓ fun e _ ↦ hterm e
  refine hsum.congr_fderiv ?_
  ext δ
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [C.sum_mul_fderiv_deficitAngle_eq_zero hℓ δ, zero_add]

/-- Directional evaluation of `fderiv ℝ C.reggeAction ℓ δ`. -/
theorem fderiv_reggeAction_apply [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (δ : E → ℝ) :
    fderiv ℝ C.reggeAction ℓ δ = ∑ e : E, C.deficitAngle ℓ e * δ e := by
  rw [(C.hasFDerivAt_reggeAction hℓ).fderiv]
  simp [sum_apply]

/-- Critical-point characterization: `fderiv ℝ C.reggeAction ℓ = 0` iff `ℓ` is flat. -/
theorem fderiv_reggeAction_eq_zero_iff_isFlatMetric [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) :
    fderiv ℝ C.reggeAction ℓ = 0 ↔ C.IsFlatMetric ℓ := by
  constructor
  · intro hzero e
    have he := congrArg (fun T : (E → ℝ) →L[ℝ] ℝ ↦ T (Pi.single e 1)) hzero
    rw [C.fderiv_reggeAction_apply hℓ] at he
    simp only [zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
    exact he
  · intro hflat
    ext δ
    rw [C.fderiv_reggeAction_apply hℓ]
    have hflat' : ∀ e : E, C.deficitAngle ℓ e = 0 := hflat
    simp [hflat']

end ReggeVariational

/-! ### 5. Regularity, Flat Stationarity, Exact Flat Linearization, and Scaling Laws -/

section StationarityLinearizationAndScaling

variable {V E T : Type*} (C : TetrahedralComplex3D V E T)

/-- `C.vertexDualVolume · v` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_vertexDualVolume [DecidableEq V] [Fintype E] [Fintype T] {n : ℕ∞ω}
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (v : V) :
    ContDiffAt ℝ n (fun ℓ' ↦ C.vertexDualVolume ℓ' v) ℓ := by
  simp_rw [vertexDualVolume_def]
  refine contDiffAt_const.mul (ContDiffAt.sum fun t _ ↦ ContDiffAt.sum fun i _ ↦ ?_)
  split_ifs
  · have hcomp : (fun ℓ' ↦ tetVolume (C.localMetric ℓ' t)) =
        tetVolume ∘ (C.localMetricCLM t) := rfl
    rw [hcomp]
    exact (contDiffAt_tetVolume (hℓ t)).comp ℓ (C.localMetricCLM t).contDiff.contDiffAt
  · exact contDiffAt_const

/-- `C.edgeDualVolume · e` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_edgeDualVolume [DecidableEq V] [Fintype E] [Fintype T] {n : ℕ∞ω}
    {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) :
    ContDiffAt ℝ n (fun ℓ' ↦ C.edgeDualVolume ℓ' e) ℓ := by
  simp_rw [edgeDualVolume_def]
  exact contDiffAt_const.mul
    ((C.contDiffAt_vertexDualVolume hℓ _).add (C.contDiffAt_vertexDualVolume hℓ _))

/-- `C.scalarCurvature · v` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_scalarCurvature [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {n : ℕ∞ω} {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (v : V) :
    ContDiffAt ℝ n (fun ℓ' ↦ C.scalarCurvature ℓ' v) ℓ := by
  simp_rw [scalarCurvature_def]
  refine ((C.contDiffAt_vertexDualVolume hℓ v).inv (hℓ.vertexDualVolume_pos v).ne').mul ?_
  refine ContDiffAt.sum fun e _ ↦ ?_
  exact (contDiffAt_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).contDiff.contDiffAt).mul
    (C.contDiffAt_deficitAngle hℓ e)

/-- `C.sectionalCurvatureOrth · e` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_sectionalCurvatureOrth [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {n : ℕ∞ω} {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) :
    ContDiffAt ℝ n (fun ℓ' ↦ C.sectionalCurvatureOrth ℓ' e) ℓ := by
  simp_rw [sectionalCurvatureOrth_def]
  refine ((C.contDiffAt_edgeDualVolume hℓ e).inv (hℓ.edgeDualVolume_pos e).ne').mul ?_
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).contDiff.contDiffAt.mul
    (C.contDiffAt_deficitAngle hℓ e)).add ?_
  refine ContDiffAt.sum fun t _ ↦ ContDiffAt.sum fun p _ ↦ ?_
  split_ifs
  · have hproj (e' : E) : ContDiffAt ℝ n (fun ℓ' : E → ℝ ↦ ℓ' e') ℓ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e').contDiff.contDiffAt
    have htri : ContDiffAt ℝ n (fun ℓ' : E → ℝ ↦
        triCosSq (ℓ' e) (ℓ' (C.tetEdge t p.adjEdge)) (ℓ' (C.tetEdge t p.oppEdge))) ℓ := by
      simp_rw [triCosSq_def]
      refine (((((hproj e).pow 2).add ((hproj _).pow 2)).sub ((hproj _).pow 2)).div
        ((contDiffAt_const.mul (hproj e)).mul (hproj _))
        (by positivity [hℓ.edge_pos e, hℓ.edge_pos (C.tetEdge t p.adjEdge)])).pow 2
    exact (((contDiffAt_const.mul (hproj _)).mul htri).mul (C.contDiffAt_deficitAngle hℓ _))
  · exact contDiffAt_const

/-- `C.ricciCurvature · e` is `C^n` (in particular `C^∞`) at every Euclidean metric `ℓ`. -/
theorem contDiffAt_ricciCurvature [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {n : ℕ∞ω} {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) (e : E) :
    ContDiffAt ℝ n (fun ℓ' ↦ C.ricciCurvature ℓ' e) ℓ := by
  simp_rw [ricciCurvature_def]
  exact (contDiffAt_const.mul
    ((C.contDiffAt_scalarCurvature hℓ _).add (C.contDiffAt_scalarCurvature hℓ _))).sub
    (C.contDiffAt_sectionalCurvatureOrth hℓ e)

/-- The piecewise flat Ricci flow vector field `C.ricciFlowField` is `C^n` (in particular `C^∞`)
at every admissible Euclidean metric `ℓ`. -/
theorem contDiffAt_ricciFlowField [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {n : ℕ∞ω} {ℓ : E → ℝ} (hℓ : C.IsEuclideanMetric ℓ) :
    ContDiffAt ℝ n C.ricciFlowField ℓ := by
  refine contDiffAt_pi.mpr fun e ↦ ?_
  simp_rw [ricciFlowField_apply]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).contDiff.contDiffAt.neg).mul
    (C.contDiffAt_ricciCurvature hℓ e)

/-- At a flat metric `ℓ₀`, `scalarCurvature` vanishes at every vertex. -/
theorem scalarCurvature_eq_zero_of_isFlatMetric [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype T] {ℓ₀ : E → ℝ} (hF : C.IsFlatMetric ℓ₀) (v : V) :
    C.scalarCurvature ℓ₀ v = 0 := by
  have hF' : ∀ e : E, C.deficitAngle ℓ₀ e = 0 := hF
  simp [scalarCurvature_def, hF']

/-- At a flat metric `ℓ₀`, `sectionalCurvatureOrth` vanishes at every edge. -/
theorem sectionalCurvatureOrth_eq_zero_of_isFlatMetric [DecidableEq V] [DecidableEq E] [Fintype T]
    {ℓ₀ : E → ℝ} (hF : C.IsFlatMetric ℓ₀) (e : E) :
    C.sectionalCurvatureOrth ℓ₀ e = 0 := by
  have hF' : ∀ e' : E, C.deficitAngle ℓ₀ e' = 0 := hF
  simp [sectionalCurvatureOrth_def, hF']

/-- At a flat metric `ℓ₀`, `ricciCurvature` vanishes at every edge. -/
theorem ricciCurvature_eq_zero_of_isFlatMetric [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype T] {ℓ₀ : E → ℝ} (hF : C.IsFlatMetric ℓ₀) (e : E) :
    C.ricciCurvature ℓ₀ e = 0 := by
  simp [ricciCurvature_def, C.scalarCurvature_eq_zero_of_isFlatMetric hF,
    C.sectionalCurvatureOrth_eq_zero_of_isFlatMetric hF]

/-- Flat stationarity: at a flat metric `ℓ₀`, the piecewise flat Ricci flow vector field
vanishes identically (`C.ricciFlowField ℓ₀ = 0`). -/
theorem ricciFlowField_eq_zero_of_isFlatMetric [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype T] {ℓ₀ : E → ℝ} (hF : C.IsFlatMetric ℓ₀) :
    C.ricciFlowField ℓ₀ = 0 := by
  ext e
  simp [ricciFlowField_apply, C.ricciCurvature_eq_zero_of_isFlatMetric hF]

private lemma hasFDerivAt_mul_of_eq_zero {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {f g : E₀ → ℝ} {f' g' : E₀ →L[ℝ] ℝ} {x₀ : E₀}
    (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀) (hg0 : g x₀ = 0) :
    HasFDerivAt (fun x ↦ f x * g x) (f x₀ • g') x₀ := by
  have hmul : HasFDerivAt (fun x ↦ f x * g x) (f x₀ • g' + g x₀ • f') x₀ := hf.mul hg
  simpa [hg0] using hmul

private lemma hasFDerivAt_scalarCurvature_of_isFlatMetric
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ₀ : E → ℝ} (hE : C.IsEuclideanMetric ℓ₀) (hF : C.IsFlatMetric ℓ₀) (v : V) :
    HasFDerivAt (fun ℓ ↦ C.scalarCurvature ℓ v)
      ((C.vertexDualVolume ℓ₀ v)⁻¹ • ∑ e' : E,
        (C.vertEdgeMult v e' * ℓ₀ e') •
          fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e') ℓ₀) ℓ₀ := by
  have hinv : DifferentiableAt ℝ (fun ℓ ↦ (C.vertexDualVolume ℓ v)⁻¹) ℓ₀ :=
    ((C.contDiffAt_vertexDualVolume (n := 1) hE v).inv
      (hE.vertexDualVolume_pos v).ne').differentiableAt one_ne_zero
  have hsum : HasFDerivAt (fun ℓ ↦ ∑ e' : E, C.vertEdgeMult v e' * ℓ e' * C.deficitAngle ℓ e')
      (∑ e' : E, (C.vertEdgeMult v e' * ℓ₀ e') •
        fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e') ℓ₀) ℓ₀ := by
    refine hasFDerivAt_finset_sum Finset.univ _ _ ℓ₀ fun e' _ ↦ ?_
    exact hasFDerivAt_mul_of_eq_zero
      ((hasFDerivAt_const (C.vertEdgeMult v e') ℓ₀).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e').hasFDerivAt)
      (((C.contDiffAt_deficitAngle (n := 1) hE e').differentiableAt one_ne_zero).hasFDerivAt)
      (hF e')
  have hF' : ∀ e' : E, C.deficitAngle ℓ₀ e' = 0 := hF
  have hsum0 : (∑ e' : E, C.vertEdgeMult v e' * ℓ₀ e' * C.deficitAngle ℓ₀ e') = 0 := by
    simp [hF']
  simpa [scalarCurvature_def] using hasFDerivAt_mul_of_eq_zero hinv.hasFDerivAt hsum hsum0

private lemma hasFDerivAt_sectionalCurvatureOrth_of_isFlatMetric
    [DecidableEq V] [Finite E] [DecidableEq E] [Fintype T]
    {ℓ₀ : E → ℝ} (hE : C.IsEuclideanMetric ℓ₀) (hF : C.IsFlatMetric ℓ₀) (e : E) :
    HasFDerivAt (fun ℓ ↦ C.sectionalCurvatureOrth ℓ e)
      ((C.edgeDualVolume ℓ₀ e)⁻¹ •
        (ℓ₀ e • fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e) ℓ₀ +
          ∑ t : T, ∑ p : TetCornerTriple,
            if C.tetEdge t p.baseEdge = e then
              ((1 / 4 : ℝ) * ℓ₀ (C.tetEdge t p.adjEdge) *
                triCosSq (ℓ₀ e) (ℓ₀ (C.tetEdge t p.adjEdge)) (ℓ₀ (C.tetEdge t p.oppEdge))) •
                fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ (C.tetEdge t p.adjEdge)) ℓ₀
            else 0)) ℓ₀ := by
  have := Fintype.ofFinite E
  have hinv : DifferentiableAt ℝ (fun ℓ ↦ (C.edgeDualVolume ℓ e)⁻¹) ℓ₀ :=
    ((C.contDiffAt_edgeDualVolume (n := 1) hE e).inv
      (hE.edgeDualVolume_pos e).ne').differentiableAt one_ne_zero
  have hhead : HasFDerivAt (fun ℓ ↦ ℓ e * C.deficitAngle ℓ e)
      (ℓ₀ e • fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e) ℓ₀) ℓ₀ :=
    hasFDerivAt_mul_of_eq_zero
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).hasFDerivAt
      ((C.contDiffAt_deficitAngle (n := 1) hE e).differentiableAt one_ne_zero).hasFDerivAt
      (hF e)
  have htail : HasFDerivAt (fun ℓ ↦ ∑ t : T, ∑ p : TetCornerTriple,
        if C.tetEdge t p.baseEdge = e then
          (1 / 4 : ℝ) * ℓ (C.tetEdge t p.adjEdge) *
            triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge)) *
            C.deficitAngle ℓ (C.tetEdge t p.adjEdge)
        else 0)
      (∑ t : T, ∑ p : TetCornerTriple,
        if C.tetEdge t p.baseEdge = e then
          ((1 / 4 : ℝ) * ℓ₀ (C.tetEdge t p.adjEdge) *
            triCosSq (ℓ₀ e) (ℓ₀ (C.tetEdge t p.adjEdge)) (ℓ₀ (C.tetEdge t p.oppEdge))) •
            fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ (C.tetEdge t p.adjEdge)) ℓ₀
        else 0) ℓ₀ := by
    refine hasFDerivAt_finset_sum Finset.univ _ _ ℓ₀ fun t _ ↦
      hasFDerivAt_finset_sum Finset.univ _ _ ℓ₀ fun p _ ↦ ?_
    split_ifs
    · have hproj (e' : E) : ContDiffAt ℝ 1 (fun ℓ : E → ℝ ↦ ℓ e') ℓ₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e').contDiff.contDiffAt
      have htri : ContDiffAt ℝ 1 (fun ℓ : E → ℝ ↦
          triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge))) ℓ₀ := by
        simp_rw [triCosSq_def]
        refine (((((hproj e).pow 2).add ((hproj _).pow 2)).sub ((hproj _).pow 2)).div
          ((contDiffAt_const.mul (hproj e)).mul (hproj _))
          (by positivity [hE.edge_pos e, hE.edge_pos (C.tetEdge t p.adjEdge)])).pow 2
      have hcoeff : DifferentiableAt ℝ (fun ℓ : E → ℝ ↦
          (1 / 4 : ℝ) * ℓ (C.tetEdge t p.adjEdge) *
            triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge))) ℓ₀ :=
        ((contDiffAt_const.mul (hproj _)).mul htri).differentiableAt one_ne_zero
      exact hasFDerivAt_mul_of_eq_zero hcoeff.hasFDerivAt
        ((C.contDiffAt_deficitAngle (n := 1) hE _).differentiableAt one_ne_zero).hasFDerivAt
        (hF _)
    · exact hasFDerivAt_const (0 : ℝ) ℓ₀
  have hF' : ∀ e' : E, C.deficitAngle ℓ₀ e' = 0 := hF
  have hnum0 : (ℓ₀ e * C.deficitAngle ℓ₀ e + ∑ t : T, ∑ p : TetCornerTriple,
      if C.tetEdge t p.baseEdge = e then
        (1 / 4 : ℝ) * ℓ₀ (C.tetEdge t p.adjEdge) *
          triCosSq (ℓ₀ e) (ℓ₀ (C.tetEdge t p.adjEdge)) (ℓ₀ (C.tetEdge t p.oppEdge)) *
          C.deficitAngle ℓ₀ (C.tetEdge t p.adjEdge)
      else 0) = 0 := by simp [hF']
  simpa [sectionalCurvatureOrth_def] using
    hasFDerivAt_mul_of_eq_zero hinv.hasFDerivAt (hhead.add htail) hnum0

/-- **Exact flat linearization of the piecewise flat Ricci flow vector field**: at a flat
Euclidean metric `ℓ₀`, differentiating `F_e(ℓ) = -ℓ_e Rc_e(ℓ)` annihilates every term carrying an
undifferentiated deficit factor `ε_{e'}(ℓ₀) = 0`. -/
theorem hasFDerivAt_ricciFlowField_of_isFlatMetric
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ₀ : E → ℝ} (hE : C.IsEuclideanMetric ℓ₀) (hF : C.IsFlatMetric ℓ₀) :
    HasFDerivAt C.ricciFlowField
      (ContinuousLinearMap.pi fun e ↦
        (-ℓ₀ e) •
          ((1 / 4 : ℝ) •
            ((C.vertexDualVolume ℓ₀ (C.edgeSrc e))⁻¹ •
                (∑ e' : E, (C.vertEdgeMult (C.edgeSrc e) e' * ℓ₀ e') •
                  fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e') ℓ₀) +
              (C.vertexDualVolume ℓ₀ (C.edgeTgt e))⁻¹ •
                (∑ e' : E, (C.vertEdgeMult (C.edgeTgt e) e' * ℓ₀ e') •
                  fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e') ℓ₀)) -
            (C.edgeDualVolume ℓ₀ e)⁻¹ •
              (ℓ₀ e • fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e) ℓ₀ +
                ∑ t : T, ∑ p : TetCornerTriple,
                  if C.tetEdge t p.baseEdge = e then
                    ((1 / 4 : ℝ) * ℓ₀ (C.tetEdge t p.adjEdge) *
                      triCosSq (ℓ₀ e) (ℓ₀ (C.tetEdge t p.adjEdge))
                        (ℓ₀ (C.tetEdge t p.oppEdge))) •
                      fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ (C.tetEdge t p.adjEdge)) ℓ₀
                  else 0))) ℓ₀ := by
  refine hasFDerivAt_pi.mpr fun e ↦ ?_
  have hrc : HasFDerivAt (fun ℓ ↦ C.ricciCurvature ℓ e) _ ℓ₀ :=
    (((C.hasFDerivAt_scalarCurvature_of_isFlatMetric hE hF (C.edgeSrc e)).add
      (C.hasFDerivAt_scalarCurvature_of_isFlatMetric hE hF (C.edgeTgt e))).const_mul
      (1 / 4 : ℝ)).sub
      (C.hasFDerivAt_sectionalCurvatureOrth_of_isFlatMetric hE hF e)
  have hneg : HasFDerivAt (fun ℓ : E → ℝ ↦ -ℓ e)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ℓ₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).hasFDerivAt.neg
  simpa [ricciFlowField_apply] using
    hasFDerivAt_mul_of_eq_zero hneg hrc (C.ricciCurvature_eq_zero_of_isFlatMetric hF e)

/-- Exact directional evaluation of `fderiv ℝ C.ricciFlowField ℓ₀ δ e` at a flat Euclidean metric
`ℓ₀`, written in terms of `dε e' := fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e') ℓ₀ δ`. -/
theorem fderiv_ricciFlowField_of_isFlatMetric_apply
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {ℓ₀ : E → ℝ} (hE : C.IsEuclideanMetric ℓ₀) (hF : C.IsFlatMetric ℓ₀)
    (δ : E → ℝ) (e : E) :
    let dε : E → ℝ := fun e' ↦ fderiv ℝ (fun ℓ ↦ C.deficitAngle ℓ e') ℓ₀ δ
    fderiv ℝ C.ricciFlowField ℓ₀ δ e =
      -ℓ₀ e *
        ((1 / 4 : ℝ) *
          ((C.vertexDualVolume ℓ₀ (C.edgeSrc e))⁻¹ *
              (∑ e' : E, C.vertEdgeMult (C.edgeSrc e) e' * ℓ₀ e' * dε e') +
            (C.vertexDualVolume ℓ₀ (C.edgeTgt e))⁻¹ *
              (∑ e' : E, C.vertEdgeMult (C.edgeTgt e) e' * ℓ₀ e' * dε e')) -
          (C.edgeDualVolume ℓ₀ e)⁻¹ *
            (ℓ₀ e * dε e +
              ∑ t : T, ∑ p : TetCornerTriple,
                if C.tetEdge t p.baseEdge = e then
                  (1 / 4 : ℝ) * ℓ₀ (C.tetEdge t p.adjEdge) *
                    triCosSq (ℓ₀ e) (ℓ₀ (C.tetEdge t p.adjEdge)) (ℓ₀ (C.tetEdge t p.oppEdge)) *
                    dε (C.tetEdge t p.adjEdge)
                else 0)) := by
  rw [(C.hasFDerivAt_ricciFlowField_of_isFlatMetric hE hF).fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply, sub_apply, add_apply, sum_apply,
    smul_eq_mul]
  refine congr_arg (-ℓ₀ e * ·) (congr_arg (_ - (C.edgeDualVolume ℓ₀ e)⁻¹ * ·)
    (congr_arg (ℓ₀ e * _ + ·) ?_))
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> rfl

/-- Scale invariance of Regge deficit angles under nonzero rescaling `c ≠ 0`. -/
theorem deficitAngle_smul [DecidableEq E] [Fintype T] {c : ℝ} (hc : c ≠ 0)
    (ℓ : E → ℝ) (e : E) :
    C.deficitAngle (c • ℓ) e = C.deficitAngle ℓ e := by
  simp only [deficitAngle_def, localMetric_smul, tetDihedralAngle_smul hc]

/-- Flatness is preserved under nonzero rescaling `c ≠ 0`. -/
theorem IsFlatMetric.smul [DecidableEq E] [Fintype T] {C : TetrahedralComplex3D V E T}
    {c : ℝ} (hc : c ≠ 0) {ℓ : E → ℝ} (hℓ : C.IsFlatMetric ℓ) : C.IsFlatMetric (c • ℓ) := by
  intro e
  rw [C.deficitAngle_smul hc, hℓ e]

/-- Cubic (`c ^ 3`) scaling homogeneity of `vertexDualVolume` under `0 ≤ c`. -/
theorem vertexDualVolume_smul [DecidableEq V] [Fintype T] {c : ℝ} (hc : 0 ≤ c)
    (ℓ : E → ℝ) (v : V) :
    C.vertexDualVolume (c • ℓ) v = c ^ 3 * C.vertexDualVolume ℓ v := by
  simp only [vertexDualVolume_def, localMetric_smul, tetVolume_smul hc]
  have hif (t : T) (i : Fin 4) :
      (if C.tetVert t i = v then c ^ 3 * tetVolume (C.localMetric ℓ t) else 0) =
        c ^ 3 * (if C.tetVert t i = v then tetVolume (C.localMetric ℓ t) else 0) := by
    split_ifs <;> simp
  simp_rw [hif, ← Finset.mul_sum]
  ring

/-- Cubic (`c ^ 3`) scaling homogeneity of `edgeDualVolume` under `0 ≤ c`. -/
theorem edgeDualVolume_smul [DecidableEq V] [Fintype T] {c : ℝ} (hc : 0 ≤ c)
    (ℓ : E → ℝ) (e : E) :
    C.edgeDualVolume (c • ℓ) e = c ^ 3 * C.edgeDualVolume ℓ e := by
  simp only [edgeDualVolume_def, C.vertexDualVolume_smul hc]
  ring

/-- Inverse-square (`(c ^ 2)⁻¹`) scaling homogeneity of `scalarCurvature` under `0 < c`. -/
theorem scalarCurvature_smul [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {c : ℝ} (hc : 0 < c) (ℓ : E → ℝ) (v : V) :
    C.scalarCurvature (c • ℓ) v = (c ^ 2)⁻¹ * C.scalarCurvature ℓ v := by
  simp only [scalarCurvature_def, C.vertexDualVolume_smul hc.le, C.deficitAngle_smul hc.ne',
    Pi.smul_apply, smul_eq_mul]
  have hterm (e : E) :
      C.vertEdgeMult v e * (c * ℓ e) * C.deficitAngle ℓ e =
        c * (C.vertEdgeMult v e * ℓ e * C.deficitAngle ℓ e) := by ring
  simp_rw [hterm, ← Finset.mul_sum, mul_inv]
  have hc_ne : c ≠ 0 := hc.ne'
  by_cases hV : C.vertexDualVolume ℓ v = 0
  · simp [hV]
  · field_simp

/-- Inverse-square (`(c ^ 2)⁻¹`) scaling homogeneity of `sectionalCurvatureOrth` under `0 < c`. -/
theorem sectionalCurvatureOrth_smul [DecidableEq V] [DecidableEq E] [Fintype T]
    {c : ℝ} (hc : 0 < c) (ℓ : E → ℝ) (e : E) :
    C.sectionalCurvatureOrth (c • ℓ) e = (c ^ 2)⁻¹ * C.sectionalCurvatureOrth ℓ e := by
  have hc_ne : c ≠ 0 := hc.ne'
  simp only [sectionalCurvatureOrth_def, C.edgeDualVolume_smul hc.le, C.deficitAngle_smul hc_ne,
    Pi.smul_apply, smul_eq_mul, triCosSq_mul c _ _ _ hc_ne]
  have hif (t : T) (p : TetCornerTriple) :
      (if C.tetEdge t p.baseEdge = e then
        (1 / 4 : ℝ) * (c * ℓ (C.tetEdge t p.adjEdge)) *
          triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge)) *
          C.deficitAngle ℓ (C.tetEdge t p.adjEdge)
      else 0) =
      c * (if C.tetEdge t p.baseEdge = e then
        (1 / 4 : ℝ) * ℓ (C.tetEdge t p.adjEdge) *
          triCosSq (ℓ e) (ℓ (C.tetEdge t p.adjEdge)) (ℓ (C.tetEdge t p.oppEdge)) *
          C.deficitAngle ℓ (C.tetEdge t p.adjEdge)
      else 0) := by split_ifs <;> ring
  simp_rw [hif, ← Finset.mul_sum, mul_inv]
  by_cases hV : C.edgeDualVolume ℓ e = 0
  · simp [hV, mul_add]
  · field_simp

/-- Inverse-square (`(c ^ 2)⁻¹`) scaling homogeneity of `ricciCurvature` under `0 < c`. -/
theorem ricciCurvature_smul [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {c : ℝ} (hc : 0 < c) (ℓ : E → ℝ) (e : E) :
    C.ricciCurvature (c • ℓ) e = (c ^ 2)⁻¹ * C.ricciCurvature ℓ e := by
  simp only [ricciCurvature_def, C.scalarCurvature_smul hc, C.sectionalCurvatureOrth_smul hc]
  ring

/-- `(-1)`-homogeneity of the piecewise flat Ricci flow vector field under `0 < c`:
`C.ricciFlowField (c • ℓ) = c⁻¹ • C.ricciFlowField ℓ`. -/
theorem ricciFlowField_smul [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {c : ℝ} (hc : 0 < c) (ℓ : E → ℝ) :
    C.ricciFlowField (c • ℓ) = c⁻¹ • C.ricciFlowField ℓ := by
  ext e
  simp only [ricciFlowField_apply, Pi.smul_apply, smul_eq_mul, C.ricciCurvature_smul hc]
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp

private lemma fderiv_smul_of_homog_neg_one {E₀ F₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {G : E₀ → F₀} {c : ℝ} (hc : c ≠ 0) {x₀ : E₀}
    (hhom : ∀ᶠ x in 𝓝 x₀, G (c • x) = c⁻¹ • G x) :
    fderiv ℝ G (c • x₀) = (c ^ 2)⁻¹ • fderiv ℝ G x₀ := by
  let S : E₀ →L[ℝ] E₀ := c • ContinuousLinearMap.id ℝ E₀
  let Sinv : E₀ →L[ℝ] E₀ := c⁻¹ • ContinuousLinearMap.id ℝ E₀
  have hS_apply (x : E₀) : S x = c • x := rfl
  have hcomp_deriv : fderiv ℝ (fun x ↦ G (S x)) x₀ = c⁻¹ • fderiv ℝ G x₀ := by
    have heq : (fun x ↦ G (S x)) =ᶠ[𝓝 x₀] (c⁻¹ • G) := hhom
    have hinv_c : Invertible c⁻¹ := invertibleOfNonzero (inv_ne_zero hc)
    rw [heq.fderiv_eq, fderiv_const_smul_of_invertible c⁻¹]
  by_cases hdiff : DifferentiableAt ℝ G (c • x₀)
  · have hchain : fderiv ℝ (fun x ↦ G (S x)) x₀ =
        (fderiv ℝ G (c • x₀)).comp S :=
      (hdiff.hasFDerivAt.comp x₀ S.hasFDerivAt).fderiv
    rw [hchain] at hcomp_deriv
    ext v
    have hv := congrArg (fun T : E₀ →L[ℝ] F₀ ↦ T (c⁻¹ • v)) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hS_apply,
      smul_smul, mul_inv_cancel₀ hc, one_smul] at hv
    rw [hv, ContinuousLinearMap.map_smul, smul_apply, smul_smul, sq, mul_inv]
  · have hnot : ¬ DifferentiableAt ℝ G x₀ := by
      intro hdx₀
      have hG_eq : G =ᶠ[𝓝 (c • x₀)] fun y ↦ c⁻¹ • G (Sinv y) := by
        have hcont : ContinuousAt Sinv (c • x₀) := Sinv.continuous.continuousAt
        have hSinv_at : Sinv (c • x₀) = x₀ := by
          simp [Sinv, smul_smul, hc]
        have hmem : ∀ᶠ y in 𝓝 (c • x₀), G (c • Sinv y) = c⁻¹ • G (Sinv y) :=
          hcont.tendsto.eventually (by rwa [hSinv_at])
        filter_upwards [hmem] with y hy
        have hcy : c • Sinv y = y := by
          simp [Sinv, smul_smul, hc]
        rwa [hcy] at hy
      have hd_rhs : DifferentiableAt ℝ (fun y ↦ c⁻¹ • G (Sinv y)) (c • x₀) := by
        have hSinv_at : Sinv (c • x₀) = x₀ := by
          simp [Sinv, smul_smul, hc]
        have hcomp : DifferentiableAt ℝ (fun y ↦ G (Sinv y)) (c • x₀) :=
          (hSinv_at.symm ▸ hdx₀ : DifferentiableAt ℝ G (Sinv (c • x₀))).comp (c • x₀)
            Sinv.differentiableAt
        exact hcomp.const_smul c⁻¹
      exact hdiff (hd_rhs.congr_of_eventuallyEq hG_eq)
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnot,
      smul_zero]

/-- **Chain-rule rescaling of the linearized Ricci flow operator** under `0 < c`:
`fderiv ℝ C.ricciFlowField (c • ℓ₀) = (c ^ 2)⁻¹ • fderiv ℝ C.ricciFlowField ℓ₀`. -/
theorem fderiv_ricciFlowField_smul [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {c : ℝ} (hc : 0 < c) (ℓ₀ : E → ℝ) :
    fderiv ℝ C.ricciFlowField (c • ℓ₀) = (c ^ 2)⁻¹ • fderiv ℝ C.ricciFlowField ℓ₀ :=
  fderiv_smul_of_homog_neg_one hc.ne'
    (Filter.Eventually.of_forall fun ℓ ↦ C.ricciFlowField_smul hc ℓ)

/-- Constrained reduced piecewise flat Ricci flow vector field on external edges `E_ext`, lifting
`x : E_ext → ℝ` to `E → ℝ` via a partition equivalence `E_ext ⊕ E_int ≃ E` and constraint map
`Φ : (E_ext → ℝ) → (E_int → ℝ)`. -/
noncomputable def reducedRicciFlowField
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {E_ext E_int : Type*} (equiv : E_ext ⊕ E_int ≃ E)
    (Φ : (E_ext → ℝ) → (E_int → ℝ)) (x : E_ext → ℝ) : E_ext → ℝ :=
  fun e ↦ C.ricciFlowField (Sum.elim x (Φ x) ∘ equiv.symm) (equiv (Sum.inl e))

/-- Definitional unfolding of `TetrahedralComplex3D.reducedRicciFlowField`. -/
theorem reducedRicciFlowField_def
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {E_ext E_int : Type*} (equiv : E_ext ⊕ E_int ≃ E)
    (Φ : (E_ext → ℝ) → (E_int → ℝ)) (x : E_ext → ℝ) :
    C.reducedRicciFlowField equiv Φ x =
      fun e ↦ C.ricciFlowField (Sum.elim x (Φ x) ∘ equiv.symm) (equiv (Sum.inl e)) := by
  unfold reducedRicciFlowField; rfl

/-- `(-1)`-homogeneity of the constrained reduced Ricci flow vector field under a positively
`1`-homogeneous constraint `Φ`. -/
theorem reducedRicciFlowField_smul
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {E_ext E_int : Type*} (equiv : E_ext ⊕ E_int ≃ E)
    {Φ : (E_ext → ℝ) → (E_int → ℝ)} (hΦ : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c • Φ x)
    {c : ℝ} (hc : 0 < c) (x : E_ext → ℝ) :
    C.reducedRicciFlowField equiv Φ (c • x) = c⁻¹ • C.reducedRicciFlowField equiv Φ x := by
  ext e
  have hlift : Sum.elim (c • x) (Φ (c • x)) ∘ equiv.symm =
      c • (Sum.elim x (Φ x) ∘ equiv.symm) := by
    ext e'
    cases h : equiv.symm e' with
    | inl a => simp [h]
    | inr b =>
      have hΦb := congrArg (fun f : E_int → ℝ ↦ f b) (hΦ c hc x)
      simp [h, hΦb]
  simp only [reducedRicciFlowField_def, hlift, C.ricciFlowField_smul hc, Pi.smul_apply,
    smul_eq_mul]

/-- **Chain-rule rescaling of the constrained reduced Ricci flow Jacobian** under `0 < c`:
`fderiv ℝ (C.reducedRicciFlowField equiv Φ) (c • x₀) =
  (c ^ 2)⁻¹ • fderiv ℝ (C.reducedRicciFlowField equiv Φ) x₀`. -/
theorem fderiv_reducedRicciFlowField_smul
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
    {E_ext E_int : Type*} (equiv : E_ext ⊕ E_int ≃ E)
    {Φ : (E_ext → ℝ) → (E_int → ℝ)} (hΦ : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c • Φ x)
    {c : ℝ} (hc : 0 < c) (x₀ : E_ext → ℝ) :
    fderiv ℝ (C.reducedRicciFlowField equiv Φ) (c • x₀) =
      (c ^ 2)⁻¹ • fderiv ℝ (C.reducedRicciFlowField equiv Φ) x₀ := by
  have hfin : Finite E_ext :=
    Finite.of_injective (equiv ∘ Sum.inl) (equiv.injective.comp Sum.inl_injective)
  let : Fintype E_ext := Fintype.ofFinite E_ext
  exact fderiv_smul_of_homog_neg_one hc.ne'
    (Filter.Eventually.of_forall fun x ↦ C.reducedRicciFlowField_smul equiv hΦ hc x)

end StationarityLinearizationAndScaling

end TetrahedralComplex3D

end PaperLib.PiecewiseFlat
