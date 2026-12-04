module

public import PaperLib.NumericalAnalysis.FiniteElement.PolytopalGalerkin.InverseEstimate
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Broken Piecewise-Polynomial Spaces on Geometric Polytopic Meshes

Develops an abstract geometric polytopic mesh carrier
`PaperLib.PolytopalGalerkin.GeometricPolytopicMesh`, the broken $L^2$-embedded
piecewise-polynomial space `PaperLib.PolytopalGalerkin.BrokenPolySpace` of total degree at most
$p$ over `EuclideanSpace ℝ (Fin d)`, canonical cell-wise polynomial extraction
`PaperLib.PolytopalGalerkin.cellPoly`, the finite-dimensional linear equivalence and dimension
formula, broken directional derivatives, zero-exterior face traces, jumps, averages, global
broken integration by parts, whole-boundary trace aggregation, and broken gradient-jump rigidity.

## Main definitions

* `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh`,
  `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh.cellDiam`,
  `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh.interiorFaces`,
  `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh.boundaryFaces`,
  `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh.faceSign`,
  `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh.IsInteriorConnected`,
  `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh.IsAdmissible`.
* `PaperLib.PolytopalGalerkin.BrokenPolySpace`, `PaperLib.PolytopalGalerkin.cellPoly`,
  `PaperLib.PolytopalGalerkin.brokenPolySpaceEquiv`.
* `PaperLib.PolytopalGalerkin.domainInner`, `PaperLib.PolytopalGalerkin.brokenDirDeriv`.
* `PaperLib.PolytopalGalerkin.faceTracePlus`, `PaperLib.PolytopalGalerkin.faceTraceMinus`,
  `PaperLib.PolytopalGalerkin.faceJump`, `PaperLib.PolytopalGalerkin.faceAvg`,
  `PaperLib.PolytopalGalerkin.faceNormalAvg`, `PaperLib.PolytopalGalerkin.faceInner`.

## Main results

* `PaperLib.PolytopalGalerkin.finrank_brokenPolySpace`,
  `PaperLib.PolytopalGalerkin.domainInner_eq_sum_cells`,
  `PaperLib.PolytopalGalerkin.cellPoly_brokenDirDeriv`.
* `PaperLib.PolytopalGalerkin.broken_ibp`, `PaperLib.PolytopalGalerkin.broken_ibp_self`,
  `PaperLib.PolytopalGalerkin.sum_face_incident_integral_le_frontier`,
  `PaperLib.PolytopalGalerkin.sum_faceJump_sq_le_two_frontier`,
  `PaperLib.PolytopalGalerkin.sum_faceAvg_sq_le_half_frontier`,
  `PaperLib.PolytopalGalerkin.eq_zero_of_polyGrad_eq_zero_and_faceJump_eq_zero`.

## References

* S. C. Brenner and R. Scott, *The Mathematical Theory of Finite Element Methods*, Springer,
  New York, 2007. DOI: 10.1007/978-0-387-75934-0.
* A. Cangiani, E. H. Georgoulis, and P. Houston, *hp-Version discontinuous Galerkin methods on
  polygonal and polyhedral meshes*, Math. Models Methods Appl. Sci. 24 (2014), no. 10,
  2009–2041. DOI: 10.1142/s0218202514500146.
-/

public section

namespace PaperLib.PolytopalGalerkin

open Filter MeasureTheory Metric Set
open scoped ENNReal Function RealInnerProductSpace

/-! ### 1. Geometric Polytopic Meshes -/

/-- A geometric polytopic partition of a bounded measurable domain in `EuclideanSpace ℝ (Fin d)`
equipped with oriented codimension-one faces, unit normals, and cellwise Gauss--Green
integration by parts against Euclidean Hausdorff surface measure `μHE[d - 1]`. -/
structure GeometricPolytopicMesh.{u, v} (d : ℕ) : Type (max u v + 1) where
  /-- Index type of open polytopic elements. -/
  Cell : Type u
  /-- Finiteness of the element index set. -/
  cellFintype : Fintype Cell
  /-- Decidable equality on elements. -/
  cellDecidableEq : DecidableEq Cell
  /-- Index type of codimension-one mesh faces. -/
  Face : Type v
  /-- Finiteness of the face index set. -/
  faceFintype : Fintype Face
  /-- Decidable equality on faces. -/
  faceDecidableEq : DecidableEq Face
  /-- Bounded computational domain $\Omega \subset \mathbb{R}^d$. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Measurability of the domain. -/
  domain_measurable : MeasurableSet domain
  /-- Boundedness of the domain. -/
  domain_bounded : Bornology.IsBounded domain
  /-- Open polytopic element $K \subset \Omega$ indexed by `Cell`. -/
  cell : Cell → Set (EuclideanSpace ℝ (Fin d))
  /-- Every element is open in `EuclideanSpace ℝ (Fin d)`. -/
  cell_open : ∀ K, IsOpen (cell K)
  /-- Every element is nonempty. -/
  cell_nonempty : ∀ K, (cell K).Nonempty
  /-- Every element is contained in `domain`. -/
  cell_subset : ∀ K, cell K ⊆ domain
  /-- Distinct elements are pairwise disjoint. -/
  cell_disjoint : Pairwise (Disjoint on cell)
  /-- The union of the open elements covers `domain` up to a Lebesgue-null set. -/
  domain_ae_covered : volume (domain \ ⋃ K, cell K) = 0
  /-- Codimension-one face subset $e \subset \mathbb{R}^d$ indexed by `Face`. -/
  face : Face → Set (EuclideanSpace ℝ (Fin d))
  /-- Every face is measurable. -/
  face_measurable : ∀ e, MeasurableSet (face e)
  /-- Every face has positive $(d - 1)$-dimensional Euclidean Hausdorff surface measure. -/
  face_surface_pos : ∀ e, 0 < μHE[d - 1] (face e)
  /-- Every face has finite $(d - 1)$-dimensional Euclidean Hausdorff surface measure. -/
  face_surface_ne_top : ∀ e, μHE[d - 1] (face e) ≠ ⊤
  /-- Chosen unit normal vector $\nu_e \in \mathbb{R}^d$ pointing out of `cellPlus e`. -/
  faceNormal : Face → EuclideanSpace ℝ (Fin d)
  /-- Every face normal has unit Euclidean norm. -/
  faceNormal_norm : ∀ e, ‖faceNormal e‖ = 1
  /-- Distinct faces intersect in a set of zero $(d - 1)$-dimensional surface measure. -/
  face_disjoint_ae : ∀ ⦃e₁ e₂⦄, e₁ ≠ e₂ → μHE[d - 1] (face e₁ ∩ face e₂) = 0
  /-- Primary adjacent element $K^+$ for which `faceNormal e` is outward. -/
  cellPlus : Face → Cell
  /-- Secondary adjacent element $K^-$ (`none` on exterior boundary faces). -/
  cellMinus : Face → Option Cell
  /-- An interior face separates two distinct elements. -/
  cellMinus_ne_cellPlus : ∀ e, cellMinus e ≠ some (cellPlus e)
  /-- Each face lies in the topological frontier of its $K^+$ element. -/
  face_subset_frontier_plus : ∀ e, face e ⊆ frontier (cell (cellPlus e))
  /-- Each interior face lies in the topological frontier of its $K^-$ element. -/
  face_subset_frontier_minus : ∀ e K, cellMinus e = some K → face e ⊆ frontier (cell K)
  /-- Cellwise directional Gauss--Green divergence identity on every element. -/
  gaussGreen_dir : ∀ (K : Cell) (g : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 g →
    ∀ (ω : EuclideanSpace ℝ (Fin d)),
      ∫ x in cell K, fderiv ℝ g x ω =
        ∑ e : Face,
          (if cellPlus e = K then (1 : ℝ) else if cellMinus e = some K then -1 else 0) *
            ⟪ω, faceNormal e⟫ * ∫ x in face e, g x ∂μHE[d - 1]

attribute [instance] GeometricPolytopicMesh.cellFintype GeometricPolytopicMesh.cellDecidableEq
  GeometricPolytopicMesh.faceFintype GeometricPolytopicMesh.faceDecidableEq

namespace GeometricPolytopicMesh

variable {d : ℕ} (M : GeometricPolytopicMesh d)

/-- Every element `M.cell K` is measurable. -/
@[measurability] theorem cell_measurable (K : M.Cell) : MeasurableSet (M.cell K) :=
  (M.cell_open K).measurableSet

/-- Every element `M.cell K` is bounded. -/
theorem cell_bounded (K : M.Cell) : Bornology.IsBounded (M.cell K) :=
  M.domain_bounded.subset (M.cell_subset K)

/-- Euclidean diameter $h_K = \mathrm{diam}(K)$ of an element. -/
@[expose] noncomputable def cellDiam (K : M.Cell) : ℝ := Metric.diam (M.cell K)

/-- Unfolding lemma for `GeometricPolytopicMesh.cellDiam`. -/
theorem cellDiam_def (K : M.Cell) : M.cellDiam K = Metric.diam (M.cell K) := rfl

/-- Every element in dimension $d \ge 1$ has strictly positive Euclidean diameter. -/
theorem cellDiam_pos (hd : 1 ≤ d) (K : M.Cell) : 0 < M.cellDiam K := by
  obtain ⟨x, hx⟩ := M.cell_nonempty K
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (M.cell_open K) x hx
  let i₀ : Fin d := ⟨0, hd⟩
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • EuclideanSpace.single i₀ 1
  have hy_dist : dist y x = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp
  have hy : y ∈ M.cell K := hr_sub (by rw [Metric.mem_ball, hy_dist]; linarith)
  have hxy_pos : 0 < dist x y := by rw [dist_comm, hy_dist]; positivity
  exact hxy_pos.trans_le (Metric.dist_le_diam_of_mem (M.cell_bounded K) hx hy)

/-- Predicate asserting that face `e` is an interior face shared by two elements. -/
def IsInteriorFace (e : M.Face) : Prop := (M.cellMinus e).isSome

/-- Characterization of `GeometricPolytopicMesh.IsInteriorFace`. -/
theorem isInteriorFace_iff (e : M.Face) :
    M.IsInteriorFace e ↔ (M.cellMinus e).isSome := Iff.rfl

/-- Predicate asserting that face `e` lies on the exterior boundary (`cellMinus e = none`). -/
def IsBoundaryFace (e : M.Face) : Prop := (M.cellMinus e).isNone

/-- Characterization of `GeometricPolytopicMesh.IsBoundaryFace`. -/
theorem isBoundaryFace_iff (e : M.Face) :
    M.IsBoundaryFace e ↔ (M.cellMinus e).isNone := Iff.rfl

/-- A face is not interior if and only if it is a boundary face. -/
theorem not_isInteriorFace_iff_isBoundaryFace (e : M.Face) :
    ¬ M.IsInteriorFace e ↔ M.IsBoundaryFace e := by
  cases h : M.cellMinus e <;> simp [IsInteriorFace, IsBoundaryFace, h]

/-- Finite set of interior faces of `M`. -/
def interiorFaces : Finset M.Face := Finset.univ.filter fun e ↦ (M.cellMinus e).isSome

/-- Membership in `GeometricPolytopicMesh.interiorFaces`. -/
@[simp] theorem mem_interiorFaces_iff (e : M.Face) :
    e ∈ M.interiorFaces ↔ M.IsInteriorFace e := by
  simp [interiorFaces, IsInteriorFace]

/-- Finite set of exterior boundary faces of `M`. -/
def boundaryFaces : Finset M.Face := Finset.univ.filter fun e ↦ (M.cellMinus e).isNone

/-- Membership in `GeometricPolytopicMesh.boundaryFaces`. -/
@[simp] theorem mem_boundaryFaces_iff (e : M.Face) :
    e ∈ M.boundaryFaces ↔ M.IsBoundaryFace e := by
  simp [boundaryFaces, IsBoundaryFace]

/-- Incidence relation asserting that element `K` borders face `e`. -/
def IsIncident (K : M.Cell) (e : M.Face) : Prop :=
  M.cellPlus e = K ∨ M.cellMinus e = some K

/-- Characterization of `GeometricPolytopicMesh.IsIncident`. -/
theorem isIncident_iff (K : M.Cell) (e : M.Face) :
    M.IsIncident K e ↔ M.cellPlus e = K ∨ M.cellMinus e = some K := Iff.rfl

instance instDecidableIsIncident (K : M.Cell) (e : M.Face) : Decidable (M.IsIncident K e) :=
  inferInstanceAs (Decidable (M.cellPlus e = K ∨ M.cellMinus e = some K))

/-- Outward orientation sign $\sigma_{K, e} \in \{+1, -1, 0\}$ of face `e` relative to `K`. -/
@[expose] def faceSign (K : M.Cell) (e : M.Face) : ℝ :=
  if M.cellPlus e = K then 1 else if M.cellMinus e = some K then -1 else 0

/-- Unfolding lemma for `GeometricPolytopicMesh.faceSign`. -/
theorem faceSign_def (K : M.Cell) (e : M.Face) :
    M.faceSign K e =
      if M.cellPlus e = K then 1 else if M.cellMinus e = some K then -1 else 0 := rfl

/-- On `K = M.cellPlus e`, the face orientation sign equals `1`. -/
@[simp] theorem faceSign_of_cellPlus (e : M.Face) : M.faceSign (M.cellPlus e) e = 1 := by
  simp [faceSign_def]

/-- On `M.cellMinus e = some K`, the face orientation sign equals `-1`. -/
@[simp] theorem faceSign_of_cellMinus {e : M.Face} {K : M.Cell} (h : M.cellMinus e = some K) :
    M.faceSign K e = -1 := by
  have hne : M.cellPlus e ≠ K := fun hplus ↦ M.cellMinus_ne_cellPlus e (hplus ▸ h)
  simp [faceSign_def, hne, h]

/-- If element `K` is not incident to face `e`, then `M.faceSign K e = 0`. -/
theorem faceSign_of_not_isIncident {K : M.Cell} {e : M.Face} (h : ¬ M.IsIncident K e) :
    M.faceSign K e = 0 := by
  rw [isIncident_iff, not_or] at h
  simp [faceSign_def, h.1, h.2]

/-- A face sign is nonzero if and only if `K` is incident to `e`. -/
theorem faceSign_ne_zero_iff (K : M.Cell) (e : M.Face) :
    M.faceSign K e ≠ 0 ↔ M.IsIncident K e := by
  constructor
  · intro hne; by_contra hni; exact hne (M.faceSign_of_not_isIncident hni)
  · rintro (hplus | hminus)
    · rw [← hplus, M.faceSign_of_cellPlus]; exact one_ne_zero
    · rw [M.faceSign_of_cellMinus hminus]; norm_num

/-- Two elements share an interior face when one is `cellPlus e` and the other is `cellMinus e`. -/
def SharesInteriorFace (K₁ K₂ : M.Cell) : Prop :=
  ∃ e : M.Face,
    (M.cellPlus e = K₁ ∧ M.cellMinus e = some K₂) ∨
      (M.cellPlus e = K₂ ∧ M.cellMinus e = some K₁)

/-- Characterization of `GeometricPolytopicMesh.SharesInteriorFace`. -/
theorem sharesInteriorFace_iff (K₁ K₂ : M.Cell) :
    M.SharesInteriorFace K₁ K₂ ↔
      ∃ e : M.Face,
        (M.cellPlus e = K₁ ∧ M.cellMinus e = some K₂) ∨
          (M.cellPlus e = K₂ ∧ M.cellMinus e = some K₁) := Iff.rfl

/-- Interior face-adjacency connectivity of the mesh elements. -/
def IsInteriorConnected : Prop :=
  ∀ K₁ K₂ : M.Cell, Relation.EqvGen M.SharesInteriorFace K₁ K₂

/-- Characterization of `GeometricPolytopicMesh.IsInteriorConnected`. -/
theorem isInteriorConnected_iff :
    M.IsInteriorConnected ↔ ∀ K₁ K₂ : M.Cell, Relation.EqvGen M.SharesInteriorFace K₁ K₂ :=
  Iff.rfl

/-- Degree-explicit $hp$-inverse and whole-boundary $L^2$ trace admissibility of a mesh with
constants `C_inv, C_tr > 0`. -/
def IsAdmissible (C_inv C_tr : ℝ) : Prop :=
  0 < C_inv ∧ 0 < C_tr ∧
    ∀ (K : M.Cell) (p : ℕ), 1 ≤ p →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ),
        v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p →
          Real.sqrt (∫ x in M.cell K, ‖polyGrad v x‖ ^ 2) ≤
            C_inv * (p : ℝ) ^ 2 * (M.cellDiam K)⁻¹ *
              Real.sqrt (∫ x in M.cell K, (v x) ^ 2) ∧
          ∫ x in frontier (M.cell K), (v x) ^ 2 ∂μHE[d - 1] ≤
            C_tr * (p : ℝ) ^ 2 * (M.cellDiam K)⁻¹ *
              ∫ x in M.cell K, (v x) ^ 2

/-- Characterization of `GeometricPolytopicMesh.IsAdmissible`. -/
theorem isAdmissible_iff (C_inv C_tr : ℝ) :
    M.IsAdmissible C_inv C_tr ↔
      0 < C_inv ∧ 0 < C_tr ∧
        ∀ (K : M.Cell) (p : ℕ), 1 ≤ p →
          ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ),
            v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p →
              Real.sqrt (∫ x in M.cell K, ‖polyGrad v x‖ ^ 2) ≤
                C_inv * (p : ℝ) ^ 2 * (M.cellDiam K)⁻¹ *
                  Real.sqrt (∫ x in M.cell K, (v x) ^ 2) ∧
              ∫ x in frontier (M.cell K), (v x) ^ 2 ∂μHE[d - 1] ≤
                C_tr * (p : ℝ) ^ 2 * (M.cellDiam K)⁻¹ *
                  ∫ x in M.cell K, (v x) ^ 2 := Iff.rfl

end GeometricPolytopicMesh

/-! ### 2. Broken Piecewise-Polynomial Space and Elementwise Polynomials -/

section BrokenSpace

variable {d : ℕ}

private lemma isFiniteMeasure_restrict_domain (M : GeometricPolytopicMesh d) :
    IsFiniteMeasure (volume.restrict M.domain) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact M.domain_bounded.measure_lt_top

private lemma memLp_of_mem_polyFunSubmodule (M : GeometricPolytopicMesh d) {p : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) :
    MemLp P 2 (volume.restrict M.domain) := by
  have hcont : Continuous P := (contDiff_of_mem_polyFunSubmodule hP).continuous
  obtain ⟨C, hC⟩ := M.domain_bounded.isCompact_closure.exists_bound_of_continuousOn
    hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict M.domain) := isFiniteMeasure_restrict_domain M
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem M.domain_measurable fun x hx ↦ hC x (subset_closure hx))

private lemma eqOn_zero_of_ae_eq_zero_of_isOpen (M : GeometricPolytopicMesh d) (K : M.Cell)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hae0 : ∀ᵐ x ∂(volume.restrict (M.cell K)), f x = 0) :
    ∀ x ∈ M.cell K, f x = 0 := by
  intro x hx
  by_contra hne
  have hopen : IsOpen (M.cell K ∩ {y | f y ≠ 0}) :=
    (M.cell_open K).inter (isOpen_ne.preimage hf_cont)
  have hpos : 0 < volume (M.cell K ∩ {y | f y ≠ 0}) :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  rw [ae_iff, Measure.restrict_apply' (M.cell_measurable K), Set.inter_comm] at hae0
  exact hpos.ne' hae0

/-- Broken piecewise-polynomial subspace $V_{h, p} \subset L^2(\Omega)$ consisting of
square-integrable functions whose restriction to every element $K$ agrees almost everywhere
with a polynomial of total degree at most $p$. -/
noncomputable def BrokenPolySpace (M : GeometricPolytopicMesh d) (p : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict M.domain)) where
  carrier := {v | ∀ K : M.Cell,
    ∃ P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      ∀ᵐ x ∂(volume.restrict (M.cell K)), (v : EuclideanSpace ℝ (Fin d) → ℝ) x = P x}
  zero_mem' K := ⟨0, Submodule.zero_mem _, by
    have hzero := ae_mono (Measure.restrict_mono (M.cell_subset K) le_rfl)
      (Lp.coeFn_zero ℝ 2 (volume.restrict M.domain))
    filter_upwards [hzero] with x hx
    exact hx⟩
  add_mem' {u v} hu hv K := by
    obtain ⟨Pu, hPu, hae_u⟩ := hu K
    obtain ⟨Pv, hPv, hae_v⟩ := hv K
    refine ⟨Pu + Pv, Submodule.add_mem _ hPu hPv, ?_⟩
    have hadd := ae_mono (Measure.restrict_mono (M.cell_subset K) le_rfl) (Lp.coeFn_add u v)
    filter_upwards [hae_u, hae_v, hadd] with x hxu hxv hxadd
    rw [hxadd, Pi.add_apply, hxu, hxv]; rfl
  smul_mem' c {v} hv K := by
    obtain ⟨Pv, hPv, hae_v⟩ := hv K
    refine ⟨c • Pv, Submodule.smul_mem _ c hPv, ?_⟩
    have hsmul := ae_mono (Measure.restrict_mono (M.cell_subset K) le_rfl) (Lp.coeFn_smul c v)
    filter_upwards [hae_v, hsmul] with x hxv hxsmul
    rw [hxsmul, Pi.smul_apply, hxv]; rfl

/-- Membership characterization for `PaperLib.PolytopalGalerkin.BrokenPolySpace`. -/
theorem mem_brokenPolySpace_iff {M : GeometricPolytopicMesh d} {p : ℕ}
    {v : Lp ℝ 2 (volume.restrict M.domain)} :
    v ∈ BrokenPolySpace M p ↔
      ∀ K : M.Cell, ∃ P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
        ∀ᵐ x ∂(volume.restrict (M.cell K)), (v : EuclideanSpace ℝ (Fin d) → ℝ) x = P x :=
  Iff.rfl

/-- Canonical global polynomial representative of `v : BrokenPolySpace M p` on element `K`. -/
noncomputable def cellPoly {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (K : M.Cell) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Classical.choose (v.2 K)

/-- `cellPoly v K` belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p`. -/
theorem cellPoly_mem {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (K : M.Cell) :
    cellPoly v K ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p :=
  (Classical.choose_spec (v.2 K)).1

/-- On element `K`, `v : BrokenPolySpace M p` agrees almost everywhere with `cellPoly v K`. -/
theorem cellPoly_ae_eq {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (K : M.Cell) :
    ∀ᵐ x ∂(volume.restrict (M.cell K)), (v : EuclideanSpace ℝ (Fin d) → ℝ) x = cellPoly v K x :=
  (Classical.choose_spec (v.2 K)).2

/-- Uniqueness of polynomial representatives on a nonempty open element `M.cell K`. -/
theorem eq_cellPoly_of_ae_eq {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (K : M.Cell) {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p)
    (hae : ∀ᵐ x ∂(volume.restrict (M.cell K)), (v : EuclideanSpace ℝ (Fin d) → ℝ) x = P x) :
    P = cellPoly v K := by
  have hdiff_mem : P - cellPoly v K ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p :=
    Submodule.sub_mem _ hP (cellPoly_mem v K)
  have hdiff_cont : Continuous (P - cellPoly v K) :=
    (contDiff_of_mem_polyFunSubmodule hdiff_mem).continuous
  have hae_zero : ∀ᵐ x ∂(volume.restrict (M.cell K)), (P - cellPoly v K) x = 0 := by
    filter_upwards [hae, cellPoly_ae_eq v K] with x hx1 hx2
    rw [Pi.sub_apply, ← hx1, ← hx2, sub_self]
  have hzero_on : ∀ x ∈ M.cell K, (P - cellPoly v K) x = 0 :=
    eqOn_zero_of_ae_eq_zero_of_isOpen M K hdiff_cont hae_zero
  have hint : (interior (M.cell K)).Nonempty :=
    (M.cell_open K).interior_eq.symm ▸ M.cell_nonempty K
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint hdiff_mem hzero_on)

/-- Linearity of `cellPoly`: zero element. -/
@[simp] theorem cellPoly_zero (M : GeometricPolytopicMesh d) (p : ℕ) (K : M.Cell) :
    cellPoly (0 : BrokenPolySpace M p) K = 0 := by
  symm
  refine eq_cellPoly_of_ae_eq 0 K (Submodule.zero_mem _) ?_
  have hzero := ae_mono (Measure.restrict_mono (M.cell_subset K) le_rfl)
    (Lp.coeFn_zero ℝ 2 (volume.restrict M.domain))
  filter_upwards [hzero] with x hx
  exact hx

/-- Linearity of `cellPoly`: addition. -/
@[simp] theorem cellPoly_add {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (K : M.Cell) :
    cellPoly (u + v) K = cellPoly u K + cellPoly v K := by
  symm
  refine eq_cellPoly_of_ae_eq (u + v) K
    (Submodule.add_mem _ (cellPoly_mem u K) (cellPoly_mem v K)) ?_
  have hadd := ae_mono (Measure.restrict_mono (M.cell_subset K) le_rfl) (Lp.coeFn_add u.1 v.1)
  filter_upwards [cellPoly_ae_eq u K, cellPoly_ae_eq v K, hadd] with x hxu hxv hxadd
  rw [Submodule.coe_add, hxadd, Pi.add_apply, hxu, hxv]; rfl

/-- Linearity of `cellPoly`: scalar multiplication. -/
@[simp] theorem cellPoly_smul {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (v : BrokenPolySpace M p) (K : M.Cell) :
    cellPoly (c • v) K = c • cellPoly v K := by
  symm
  refine eq_cellPoly_of_ae_eq (c • v) K (Submodule.smul_mem _ c (cellPoly_mem v K)) ?_
  have hsmul := ae_mono (Measure.restrict_mono (M.cell_subset K) le_rfl) (Lp.coeFn_smul c v.1)
  filter_upwards [cellPoly_ae_eq v K, hsmul] with x hxv hxsmul
  rw [Submodule.coe_smul, hxsmul, Pi.smul_apply, hxv]; rfl

/-- Linearity of `cellPoly`: negation. -/
@[simp] theorem cellPoly_neg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (K : M.Cell) :
    cellPoly (-v) K = -cellPoly v K := by
  rw [← neg_one_smul ℝ v, cellPoly_smul, neg_one_smul]

/-- Linearity of `cellPoly`: subtraction. -/
@[simp] theorem cellPoly_sub {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (K : M.Cell) :
    cellPoly (u - v) K = cellPoly u K - cellPoly v K := by
  rw [sub_eq_add_neg, cellPoly_add, cellPoly_neg, sub_eq_add_neg]

/-- Extensionality of `BrokenPolySpace M p` via cellwise polynomial representatives. -/
theorem ext_cellPoly {M : GeometricPolytopicMesh d} {p : ℕ}
    {u v : BrokenPolySpace M p} (h : ∀ K : M.Cell, cellPoly u K = cellPoly v K) :
    u = v := by
  ext1
  rw [Lp.ext_iff, Filter.EventuallyEq, ae_iff]
  have hsub : {x | ¬ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = (v.1 : _ → ℝ) x} ∩ M.domain ⊆
      (M.domain \ ⋃ K : M.Cell, M.cell K) ∪
        ⋃ K : M.Cell, {x | ¬ (u.1 : _ → ℝ) x = (v.1 : _ → ℝ) x} ∩ M.cell K := by
    intro x ⟨hx_ne, hx_dom⟩
    by_cases hmem : x ∈ ⋃ K : M.Cell, M.cell K
    · obtain ⟨K, hxK⟩ := mem_iUnion.mp hmem
      exact Or.inr (mem_iUnion.mpr ⟨K, hx_ne, hxK⟩)
    · exact Or.inl ⟨hx_dom, hmem⟩
  rw [Measure.restrict_apply' M.domain_measurable]
  refine measure_mono_null hsub
    (measure_union_null M.domain_ae_covered (measure_iUnion_null fun K ↦ ?_))
  have haeK : ∀ᵐ x ∂(volume.restrict (M.cell K)),
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = (v.1 : _ → ℝ) x := by
    filter_upwards [cellPoly_ae_eq u K, cellPoly_ae_eq v K] with x hxu hxv
    rw [hxu, hxv, h K]
  rw [ae_iff, Measure.restrict_apply' (M.cell_measurable K)] at haeK
  exact haeK

private lemma memLp_finset_sum_cell {M : GeometricPolytopicMesh d}
    (s : Finset M.Cell) (g : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ K ∈ s, MemLp (g K) 2 (volume.restrict M.domain)) :
    MemLp (fun x ↦ ∑ K ∈ s, g K x) 2 (volume.restrict M.domain) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun x ↦ ∑ K ∈ insert a t, g K x) = g a + fun x ↦ ∑ K ∈ t, g K x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun K hK ↦ hg K (Finset.mem_insert_of_mem hK))

private noncomputable def brokenPolyAssemble (M : GeometricPolytopicMesh d) (p : ℕ)
    (f : M.Cell → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) :
    BrokenPolySpace M p := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ K : M.Cell, (M.cell K).indicator (f K).1 x
  have hg_memLp : MemLp g 2 (volume.restrict M.domain) :=
    memLp_finset_sum_cell Finset.univ (fun K ↦ (M.cell K).indicator (f K).1) fun K _ ↦
      (memLp_of_mem_polyFunSubmodule M (f K).2).indicator
        (M.cell_measurable K).nullMeasurableSet
  refine ⟨hg_memLp.toLp g, fun K₀ ↦ ⟨(f K₀).1, (f K₀).2, ?_⟩⟩
  have hae_dom := ae_mono (Measure.restrict_mono (M.cell_subset K₀) le_rfl) hg_memLp.coeFn_toLp
  filter_upwards [hae_dom, ae_restrict_mem (M.cell_measurable K₀)] with x hxg hxK₀
  rw [hxg]
  dsimp only [g]
  rw [Finset.sum_eq_single K₀]
  · exact indicator_of_mem hxK₀ _
  · intro K _ hne
    exact indicator_of_notMem (Set.disjoint_left.mp (M.cell_disjoint hne).symm hxK₀) _
  · intro hnot; exact absurd (Finset.mem_univ K₀) hnot

private lemma cellPoly_brokenPolyAssemble (M : GeometricPolytopicMesh d) (p : ℕ)
    (f : M.Cell → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) (K₀ : M.Cell) :
    cellPoly (brokenPolyAssemble M p f) K₀ = (f K₀).1 := by
  symm
  refine eq_cellPoly_of_ae_eq (brokenPolyAssemble M p f) K₀ (f K₀).2 ?_
  have hg_memLp : MemLp (fun x ↦ ∑ K : M.Cell, (M.cell K).indicator (f K).1 x) 2
      (volume.restrict M.domain) :=
    memLp_finset_sum_cell Finset.univ (fun K ↦ (M.cell K).indicator (f K).1) fun K _ ↦
      (memLp_of_mem_polyFunSubmodule M (f K).2).indicator
        (M.cell_measurable K).nullMeasurableSet
  have hae_dom := ae_mono (Measure.restrict_mono (M.cell_subset K₀) le_rfl) hg_memLp.coeFn_toLp
  filter_upwards [hae_dom, ae_restrict_mem (M.cell_measurable K₀)] with x hxg hxK₀
  change (hg_memLp.toLp _ : EuclideanSpace ℝ (Fin d) → ℝ) x = (f K₀).1 x
  rw [hxg, Finset.sum_eq_single K₀]
  · exact indicator_of_mem hxK₀ _
  · intro K _ hne
    exact indicator_of_notMem (Set.disjoint_left.mp (M.cell_disjoint hne).symm hxK₀) _
  · intro hnot; exact absurd (Finset.mem_univ K₀) hnot

private noncomputable def brokenPolyEvalLinearMap (M : GeometricPolytopicMesh d) (p : ℕ) :
    BrokenPolySpace M p →ₗ[ℝ]
      (M.Cell → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) where
  toFun v K := ⟨cellPoly v K, cellPoly_mem v K⟩
  map_add' u v := funext fun K ↦ Subtype.ext (cellPoly_add u v K)
  map_smul' c v := funext fun K ↦ Subtype.ext (cellPoly_smul c v K)

/-- Canonical linear isomorphism between `BrokenPolySpace M p` and the product of local polynomial
spaces across all mesh elements. -/
noncomputable def brokenPolySpaceEquiv (M : GeometricPolytopicMesh d) (p : ℕ) :
    BrokenPolySpace M p ≃ₗ[ℝ]
      (M.Cell → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) :=
  LinearEquiv.ofBijective (brokenPolyEvalLinearMap M p)
    ⟨fun _ _ h ↦ ext_cellPoly fun K ↦ congrArg Subtype.val (congrFun h K),
     fun f ↦ ⟨brokenPolyAssemble M p f,
       funext fun K ↦ Subtype.ext (cellPoly_brokenPolyAssemble M p f K)⟩⟩

/-- Forward evaluation of `brokenPolySpaceEquiv`. -/
@[simp] theorem brokenPolySpaceEquiv_apply (M : GeometricPolytopicMesh d) (p : ℕ)
    (v : BrokenPolySpace M p) (K : M.Cell) :
    (brokenPolySpaceEquiv M p v K : EuclideanSpace ℝ (Fin d) → ℝ) = cellPoly v K := by
  have h := LinearEquiv.ofBijective_apply (f := brokenPolyEvalLinearMap M p)
    (hf := ⟨fun _ _ h ↦ ext_cellPoly fun K' ↦ congrArg Subtype.val (congrFun h K'),
      fun f ↦ ⟨brokenPolyAssemble M p f,
        funext fun K' ↦ Subtype.ext (cellPoly_brokenPolyAssemble M p f K')⟩⟩) v
  exact congrArg Subtype.val (congrFun h K)

/-- Inverse evaluation of `brokenPolySpaceEquiv` on elements. -/
@[simp] theorem cellPoly_brokenPolySpaceEquiv_symm (M : GeometricPolytopicMesh d) (p : ℕ)
    (f : M.Cell → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) (K : M.Cell) :
    cellPoly ((brokenPolySpaceEquiv M p).symm f) K = (f K).1 := by
  have h := congrArg Subtype.val (congrFun ((brokenPolySpaceEquiv M p).apply_symm_apply f) K)
  rwa [brokenPolySpaceEquiv_apply] at h

/-- Global dimension formula $\dim V_{h, p} = | \mathcal{T}_h | \binom{d + p}{p}$. -/
theorem finrank_brokenPolySpace (M : GeometricPolytopicMesh d) (p : ℕ) :
    Module.finrank ℝ (BrokenPolySpace M p) =
      Fintype.card M.Cell * Nat.choose (d + p) p := by
  rw [(brokenPolySpaceEquiv M p).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_polyFunSubmodule, finrank_euclideanSpace, Fintype.card_fin]

/-! ### 3. Broken $L^2(\Omega)$ Inner Product and Broken Directional Derivative -/

/-- Broken $L^2(\Omega)$ inner product on `BrokenPolySpace M p`. -/
@[expose] noncomputable def domainInner {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) : ℝ :=
  ∫ x in M.domain, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x * (v.1 : _ → ℝ) x

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.domainInner`. -/
theorem domainInner_def {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) :
    domainInner u v =
      ∫ x in M.domain, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x * (v.1 : _ → ℝ) x := rfl

private lemma integrableOn_mul_broken {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) :
    IntegrableOn (fun x ↦ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x * (v.1 : _ → ℝ) x)
      M.domain volume :=
  (Lp.memLp u.1).integrable_mul (Lp.memLp v.1)

private lemma integrableOn_cellPoly_mul {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (K : M.Cell) :
    IntegrableOn (fun x ↦ cellPoly u K x * cellPoly v K x) (M.cell K) volume := by
  have hu : MemLp (cellPoly u K) 2 (volume.restrict (M.cell K)) := by
    have h := (memLp_of_mem_polyFunSubmodule M (cellPoly_mem u K)).restrict (M.cell K)
    rwa [Measure.restrict_restrict_of_subset (M.cell_subset K)] at h
  have hv : MemLp (cellPoly v K) 2 (volume.restrict (M.cell K)) := by
    have h := (memLp_of_mem_polyFunSubmodule M (cellPoly_mem v K)).restrict (M.cell K)
    rwa [Measure.restrict_restrict_of_subset (M.cell_subset K)] at h
  exact hu.integrable_mul hv

/-- Decomposition of `domainInner u v` into the sum of elementwise polynomial integrals. -/
theorem domainInner_eq_sum_cells {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) :
    domainInner u v = ∑ K : M.Cell, ∫ x in M.cell K, cellPoly u K x * cellPoly v K x := by
  rw [domainInner_def]
  have hae_set : (⋃ K : M.Cell, M.cell K) =ᵐ[volume] M.domain := by
    rw [ae_eq_set]
    refine ⟨?_, M.domain_ae_covered⟩
    have hdiff : (⋃ K : M.Cell, M.cell K) \ M.domain = ∅ :=
      Set.sdiff_eq_empty.mpr (iUnion_subset M.cell_subset)
    rw [hdiff, measure_empty]
  have hbi : (⋃ K ∈ (Finset.univ : Finset M.Cell), M.cell K) = ⋃ K : M.Cell, M.cell K := by
    ext x; simp
  rw [← setIntegral_congr_set hae_set, ← hbi]
  rw [integral_biUnion_finset Finset.univ (fun K _ ↦ M.cell_measurable K)
    (fun K₁ _ K₂ _ hne ↦ M.cell_disjoint hne)
    (fun K _ ↦ (integrableOn_mul_broken u v).mono_set (M.cell_subset K))]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hprod_ae : ∀ᵐ x ∂(volume.restrict (M.cell K)),
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x * (v.1 : _ → ℝ) x =
        cellPoly u K x * cellPoly v K x := by
    filter_upwards [cellPoly_ae_eq u K, cellPoly_ae_eq v K] with x hxu hxv
    rw [hxu, hxv]
  exact setIntegral_congr_ae (M.cell_measurable K)
    ((ae_restrict_iff' (M.cell_measurable K)).mp hprod_ae)

/-- Symmetry of `domainInner`. -/
theorem domainInner_comm {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) : domainInner u v = domainInner v u := by
  simp only [domainInner_def, mul_comm]

/-- Left additivity of `domainInner`. -/
theorem domainInner_add_left {M : GeometricPolytopicMesh d} {p : ℕ}
    (u₁ u₂ v : BrokenPolySpace M p) :
    domainInner (u₁ + u₂) v = domainInner u₁ v + domainInner u₂ v := by
  simp only [domainInner_eq_sum_cells, cellPoly_add, Pi.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K _ ↦
    integral_add (integrableOn_cellPoly_mul u₁ v K) (integrableOn_cellPoly_mul u₂ v K)

/-- Right additivity of `domainInner`. -/
theorem domainInner_add_right {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v₁ v₂ : BrokenPolySpace M p) :
    domainInner u (v₁ + v₂) = domainInner u v₁ + domainInner u v₂ := by
  rw [domainInner_comm, domainInner_add_left, domainInner_comm v₁ u, domainInner_comm v₂ u]

/-- Left scalar linearity of `domainInner`. -/
theorem domainInner_smul_left {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (u v : BrokenPolySpace M p) :
    domainInner (c • u) v = c * domainInner u v := by
  simp only [domainInner_eq_sum_cells, cellPoly_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ integral_const_mul c _

/-- Right scalar linearity of `domainInner`. -/
theorem domainInner_smul_right {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (u v : BrokenPolySpace M p) :
    domainInner u (c • v) = c * domainInner u v := by
  rw [domainInner_comm, domainInner_smul_left, domainInner_comm v u]

/-- Left zero annihilation of `domainInner`. -/
@[simp] theorem domainInner_zero_left {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) : domainInner 0 v = 0 := by
  simpa using domainInner_smul_left (0 : ℝ) 0 v

/-- Right zero annihilation of `domainInner`. -/
@[simp] theorem domainInner_zero_right {M : GeometricPolytopicMesh d} {p : ℕ}
    (u : BrokenPolySpace M p) : domainInner u 0 = 0 := by
  rw [domainInner_comm, domainInner_zero_left]

/-- Nonnegativity of `domainInner u u`. -/
theorem domainInner_self_nonneg {M : GeometricPolytopicMesh d} {p : ℕ}
    (u : BrokenPolySpace M p) : 0 ≤ domainInner u u := by
  rw [domainInner_eq_sum_cells]
  exact Finset.sum_nonneg fun K _ ↦ integral_nonneg fun x ↦ mul_self_nonneg _

/-- Positive definiteness of `domainInner` on `BrokenPolySpace M p`. -/
theorem domainInner_self_eq_zero_iff {M : GeometricPolytopicMesh d} {p : ℕ}
    (u : BrokenPolySpace M p) : domainInner u u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ext_cellPoly fun K ↦ ?_, fun hu ↦ hu ▸ domainInner_zero_left 0⟩
  rw [domainInner_eq_sum_cells] at h0
  have hK0 : ∫ x in M.cell K, cellPoly u K x * cellPoly u K x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun K' _ ↦
      integral_nonneg fun x ↦ mul_self_nonneg _).mp h0 K (Finset.mem_univ K)
  have hae0 : ∀ᵐ x ∂(volume.restrict (M.cell K)), cellPoly u K x * cellPoly u K x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _)
      (integrableOn_cellPoly_mul u u K)).mp hK0
  have hzero_on : ∀ x ∈ M.cell K, cellPoly u K x = 0 := by
    have hmul_zero := eqOn_zero_of_ae_eq_zero_of_isOpen M K
      ((contDiff_of_mem_polyFunSubmodule (cellPoly_mem u K)).continuous.mul
        (contDiff_of_mem_polyFunSubmodule (cellPoly_mem u K)).continuous) hae0
    exact fun x hx ↦ mul_self_eq_zero.mp (hmul_zero x hx)
  have hint : (interior (M.cell K)).Nonempty :=
    (M.cell_open K).interior_eq.symm ▸ M.cell_nonempty K
  rw [cellPoly_zero]
  exact FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint (cellPoly_mem u K) hzero_on

/-- Elementwise broken directional derivative $\nabla_h v \cdot \omega$ on `BrokenPolySpace M p`. -/
noncomputable def brokenDirDeriv (M : GeometricPolytopicMesh d) (p : ℕ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    BrokenPolySpace M p →ₗ[ℝ] BrokenPolySpace M p where
  toFun v := (brokenPolySpaceEquiv M p).symm fun K ↦
    ⟨fun x ↦ ⟪polyGrad (cellPoly v K) x, ω⟫, by
      simpa [inner_polyGrad (cellPoly_mem v K)] using
        fderiv_apply_mem_polyFunSubmodule (cellPoly_mem v K) ω⟩
  map_add' u v := ext_cellPoly fun K ↦ by
    ext x
    have hu_diff := (contDiff_of_mem_polyFunSubmodule (cellPoly_mem u K)).differentiable (by simp) x
    have hv_diff := (contDiff_of_mem_polyFunSubmodule (cellPoly_mem v K)).differentiable (by simp) x
    simp only [cellPoly_brokenPolySpaceEquiv_symm, cellPoly_add, Pi.add_apply]
    rw [inner_polyGrad (Submodule.add_mem _ (cellPoly_mem u K) (cellPoly_mem v K)),
      inner_polyGrad (cellPoly_mem u K), inner_polyGrad (cellPoly_mem v K),
      (hu_diff.hasFDerivAt.add hv_diff.hasFDerivAt).fderiv]
    simp
  map_smul' c v := ext_cellPoly fun K ↦ by
    ext x
    have hv_diff := (contDiff_of_mem_polyFunSubmodule (cellPoly_mem v K)).differentiable (by simp) x
    simp only [cellPoly_brokenPolySpaceEquiv_symm, cellPoly_smul, RingHom.id_apply, Pi.smul_apply]
    rw [inner_polyGrad (Submodule.smul_mem _ c (cellPoly_mem v K)),
      inner_polyGrad (cellPoly_mem v K), (hv_diff.hasFDerivAt.const_smul c).fderiv]
    simp

/-- Elementwise polynomial formula for `PaperLib.PolytopalGalerkin.brokenDirDeriv`. -/
@[simp] theorem cellPoly_brokenDirDeriv (M : GeometricPolytopicMesh d) (p : ℕ)
    (ω : EuclideanSpace ℝ (Fin d)) (v : BrokenPolySpace M p) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    cellPoly (brokenDirDeriv M p ω v) K x = ⟪polyGrad (cellPoly v K) x, ω⟫ :=
  congrFun (cellPoly_brokenPolySpaceEquiv_symm M p _ K) x

attribute [local irreducible] brokenPolySpaceEquiv brokenDirDeriv

/-! ### 4. Zero-Exterior Face Traces, Jumps, Averages, and Face Inner Products -/

/-- Trace $v^+$ of `v : BrokenPolySpace M p` on face `e` from `M.cellPlus e`. -/
@[expose] noncomputable def faceTracePlus {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cellPoly v (M.cellPlus e) x

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.faceTracePlus`. -/
theorem faceTracePlus_def {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceTracePlus v e = cellPoly v (M.cellPlus e) := rfl

/-- Pointwise evaluation of `PaperLib.PolytopalGalerkin.faceTracePlus`. -/
theorem faceTracePlus_apply {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    faceTracePlus v e x = cellPoly v (M.cellPlus e) x := rfl

@[simp] theorem faceTracePlus_zero (M : GeometricPolytopicMesh d) (p : ℕ) (e : M.Face) :
    faceTracePlus (0 : BrokenPolySpace M p) e = 0 := by ext x; simp [faceTracePlus_apply]

@[simp] theorem faceTracePlus_add {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceTracePlus (u + v) e = faceTracePlus u e + faceTracePlus v e := by
  ext x; simp [faceTracePlus_apply]

@[simp] theorem faceTracePlus_smul {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (v : BrokenPolySpace M p) (e : M.Face) :
    faceTracePlus (c • v) e = c • faceTracePlus v e := by ext x; simp [faceTracePlus_apply]

@[simp] theorem faceTracePlus_neg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceTracePlus (-v) e = -faceTracePlus v e := by
  rw [← neg_one_smul ℝ v, faceTracePlus_smul, neg_one_smul]

@[simp] theorem faceTracePlus_sub {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceTracePlus (u - v) e = faceTracePlus u e - faceTracePlus v e := by
  rw [sub_eq_add_neg, faceTracePlus_add, faceTracePlus_neg, sub_eq_add_neg]

/-- Zero-exterior trace $v^-$ of `v : BrokenPolySpace M p` on face `e`
(`0` when `cellMinus e = none`). -/
@[expose] noncomputable def faceTraceMinus {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  match M.cellMinus e with
  | some K => cellPoly v K x
  | none => 0

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.faceTraceMinus`. -/
theorem faceTraceMinus_def {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceTraceMinus v e = fun x ↦ match M.cellMinus e with
      | some K => cellPoly v K x
      | none => 0 := rfl

/-- Evaluation of `faceTraceMinus` on an interior face with `M.cellMinus e = some K`. -/
@[simp] theorem faceTraceMinus_of_some {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} {K : M.Cell} (h : M.cellMinus e = some K) :
    faceTraceMinus v e = cellPoly v K := by
  ext x; simp [faceTraceMinus_def, h]

/-- Vanishing of `faceTraceMinus` on an exterior boundary face (`M.cellMinus e = none`). -/
theorem faceTraceMinus_of_boundary {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} (h : M.IsBoundaryFace e) :
    faceTraceMinus v e = 0 := by
  ext x; simp [faceTraceMinus_def, Option.isNone_iff_eq_none.mp h]

@[simp] theorem faceTraceMinus_zero (M : GeometricPolytopicMesh d) (p : ℕ) (e : M.Face) :
    faceTraceMinus (0 : BrokenPolySpace M p) e = 0 := by
  cases h : M.cellMinus e with
  | some K => simp [faceTraceMinus_of_some _ h]
  | none =>
    exact faceTraceMinus_of_boundary 0 (by simp [GeometricPolytopicMesh.isBoundaryFace_iff, h])

@[simp] theorem faceTraceMinus_add {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceTraceMinus (u + v) e = faceTraceMinus u e + faceTraceMinus v e := by
  cases h : M.cellMinus e with
  | some K => ext x; simp [faceTraceMinus_of_some _ h]
  | none =>
    have hb : M.IsBoundaryFace e := by simp [GeometricPolytopicMesh.isBoundaryFace_iff, h]
    simp [faceTraceMinus_of_boundary _ hb]

@[simp] theorem faceTraceMinus_smul {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (v : BrokenPolySpace M p) (e : M.Face) :
    faceTraceMinus (c • v) e = c • faceTraceMinus v e := by
  cases h : M.cellMinus e with
  | some K => ext x; simp [faceTraceMinus_of_some _ h]
  | none =>
    have hb : M.IsBoundaryFace e := by simp [GeometricPolytopicMesh.isBoundaryFace_iff, h]
    simp [faceTraceMinus_of_boundary _ hb]

@[simp] theorem faceTraceMinus_neg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceTraceMinus (-v) e = -faceTraceMinus v e := by
  rw [← neg_one_smul ℝ v, faceTraceMinus_smul, neg_one_smul]

@[simp] theorem faceTraceMinus_sub {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceTraceMinus (u - v) e = faceTraceMinus u e - faceTraceMinus v e := by
  rw [sub_eq_add_neg, faceTraceMinus_add, faceTraceMinus_neg, sub_eq_add_neg]

/-- Scalar face jump $\llbracket v \rrbracket_e = v^+ - v^-$ with zero exterior trace. -/
@[expose] noncomputable def faceJump {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  faceTracePlus v e x - faceTraceMinus v e x

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.faceJump`. -/
theorem faceJump_def {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceJump v e = faceTracePlus v e - faceTraceMinus v e := rfl

/-- Pointwise evaluation of `PaperLib.PolytopalGalerkin.faceJump`. -/
theorem faceJump_apply {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    faceJump v e x = faceTracePlus v e x - faceTraceMinus v e x := rfl

/-- Interior-face evaluation of `faceJump`. -/
@[simp] theorem faceJump_of_some {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} {K : M.Cell} (h : M.cellMinus e = some K) :
    faceJump v e = cellPoly v (M.cellPlus e) - cellPoly v K := by
  ext x; simp [faceJump_apply, faceTracePlus_apply, faceTraceMinus_of_some _ h]

/-- Boundary-face evaluation of `faceJump` under zero exterior trace. -/
theorem faceJump_of_boundary {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} (h : M.IsBoundaryFace e) :
    faceJump v e = faceTracePlus v e := by
  ext x; simp [faceJump_apply, faceTraceMinus_of_boundary _ h]

@[simp] theorem faceJump_zero (M : GeometricPolytopicMesh d) (p : ℕ) (e : M.Face) :
    faceJump (0 : BrokenPolySpace M p) e = 0 := by ext x; simp [faceJump_apply]

@[simp] theorem faceJump_add {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceJump (u + v) e = faceJump u e + faceJump v e := by ext x; simp [faceJump_apply]; ring

@[simp] theorem faceJump_smul {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (v : BrokenPolySpace M p) (e : M.Face) :
    faceJump (c • v) e = c • faceJump v e := by ext x; simp [faceJump_apply]; ring

@[simp] theorem faceJump_neg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceJump (-v) e = -faceJump v e := by ext x; simp [faceJump_apply]; ring

@[simp] theorem faceJump_sub {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceJump (u - v) e = faceJump u e - faceJump v e := by ext x; simp [faceJump_apply]; ring

/-- Scalar face average $\{\!\{ v \}\!\}_e = \frac{1}{2}(v^+ + v^-)$ with zero exterior trace. -/
@[expose] noncomputable def faceAvg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (faceTracePlus v e x + faceTraceMinus v e x) / 2

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.faceAvg`. -/
theorem faceAvg_def {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceAvg v e = fun x ↦ (faceTracePlus v e x + faceTraceMinus v e x) / 2 := rfl

/-- Pointwise evaluation of `PaperLib.PolytopalGalerkin.faceAvg`. -/
theorem faceAvg_apply {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    faceAvg v e x = (faceTracePlus v e x + faceTraceMinus v e x) / 2 := rfl

/-- Interior-face evaluation of `faceAvg`. -/
@[simp] theorem faceAvg_of_some {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} {K : M.Cell} (h : M.cellMinus e = some K) :
    faceAvg v e = fun x ↦ (cellPoly v (M.cellPlus e) x + cellPoly v K x) / 2 := by
  ext x; simp [faceAvg_apply, faceTracePlus_apply, faceTraceMinus_of_some _ h]

/-- Boundary-face evaluation of `faceAvg` under zero exterior trace. -/
theorem faceAvg_of_boundary {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} (h : M.IsBoundaryFace e) :
    faceAvg v e = fun x ↦ faceTracePlus v e x / 2 := by
  ext x; simp [faceAvg_apply, faceTraceMinus_of_boundary _ h]

@[simp] theorem faceAvg_zero (M : GeometricPolytopicMesh d) (p : ℕ) (e : M.Face) :
    faceAvg (0 : BrokenPolySpace M p) e = 0 := by ext x; simp [faceAvg_apply]

@[simp] theorem faceAvg_add {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceAvg (u + v) e = faceAvg u e + faceAvg v e := by ext x; simp [faceAvg_apply]; ring

@[simp] theorem faceAvg_smul {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (v : BrokenPolySpace M p) (e : M.Face) :
    faceAvg (c • v) e = c • faceAvg v e := by ext x; simp [faceAvg_apply]; ring

@[simp] theorem faceAvg_neg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceAvg (-v) e = -faceAvg v e := by ext x; simp [faceAvg_apply]; ring

@[simp] theorem faceAvg_sub {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceAvg (u - v) e = faceAvg u e - faceAvg v e := by ext x; simp [faceAvg_apply]; ring

/-- Normal-flux average $\{\!\{ \nabla_h v \cdot \nu_e \}\!\}_e$ across face `e`. -/
@[expose] noncomputable def faceNormalAvg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  faceAvg (brokenDirDeriv M p (M.faceNormal e) v) e x

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.faceNormalAvg`. -/
theorem faceNormalAvg_def {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) :
    faceNormalAvg v e = faceAvg (brokenDirDeriv M p (M.faceNormal e) v) e := rfl

/-- Pointwise evaluation of `PaperLib.PolytopalGalerkin.faceNormalAvg`. -/
theorem faceNormalAvg_apply {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    faceNormalAvg v e x = faceAvg (brokenDirDeriv M p (M.faceNormal e) v) e x := rfl

/-- Interior-face evaluation of `faceNormalAvg`. -/
@[simp] theorem faceNormalAvg_of_some {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} {K : M.Cell} (h : M.cellMinus e = some K) :
    faceNormalAvg v e = fun x ↦
      (⟪polyGrad (cellPoly v (M.cellPlus e)) x, M.faceNormal e⟫ +
        ⟪polyGrad (cellPoly v K) x, M.faceNormal e⟫) / 2 := by
  ext x; simp [faceNormalAvg_apply, faceAvg_apply, faceTracePlus_apply, faceTraceMinus_of_some _ h]

/-- Boundary-face evaluation of `faceNormalAvg` under zero exterior trace. -/
theorem faceNormalAvg_of_boundary {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) {e : M.Face} (h : M.IsBoundaryFace e) :
    faceNormalAvg v e = fun x ↦
      ⟪polyGrad (cellPoly v (M.cellPlus e)) x, M.faceNormal e⟫ / 2 := by
  ext x
  simp [faceNormalAvg_apply, faceAvg_apply, faceTracePlus_apply, faceTraceMinus_of_boundary _ h]

@[simp] theorem faceNormalAvg_zero (M : GeometricPolytopicMesh d) (p : ℕ) (e : M.Face) :
    faceNormalAvg (0 : BrokenPolySpace M p) e = 0 := by ext x; simp [faceNormalAvg_apply]

@[simp] theorem faceNormalAvg_add {M : GeometricPolytopicMesh d} {p : ℕ}
    (u v : BrokenPolySpace M p) (e : M.Face) :
    faceNormalAvg (u + v) e = faceNormalAvg u e + faceNormalAvg v e := by
  rw [faceNormalAvg_def, map_add, faceAvg_add]; rfl

@[simp] theorem faceNormalAvg_smul {M : GeometricPolytopicMesh d} {p : ℕ}
    (c : ℝ) (v : BrokenPolySpace M p) (e : M.Face) :
    faceNormalAvg (c • v) e = c • faceNormalAvg v e := by
  rw [faceNormalAvg_def, map_smul, faceAvg_smul]; rfl

/-- Codimension-one face $L^2(e)$ inner product with respect to Euclidean Hausdorff measure. -/
@[expose] noncomputable def faceInner (M : GeometricPolytopicMesh d) (e : M.Face)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in M.face e, f x * g x ∂μHE[d - 1]

/-- Unfolding lemma for `PaperLib.PolytopalGalerkin.faceInner`. -/
theorem faceInner_def (M : GeometricPolytopicMesh d) (e : M.Face)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    faceInner M e f g = ∫ x in M.face e, f x * g x ∂μHE[d - 1] := rfl

private lemma isFiniteMeasure_restrict_face (M : GeometricPolytopicMesh d) (e : M.Face) :
    IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr (M.face_surface_ne_top e)

private lemma integrableOn_face_of_continuous (M : GeometricPolytopicMesh d) (e : M.Face)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.face e) μHE[d - 1] := by
  have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)) :=
    isFiniteMeasure_restrict_face M e
  have hsub : M.face e ⊆ closure (M.cell (M.cellPlus e)) :=
    (M.face_subset_frontier_plus e).trans frontier_subset_closure
  have hint_cl : IntegrableOn f (closure (M.cell (M.cellPlus e)))
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)) :=
    hf.continuousOn.integrableOn_compact (M.cell_bounded (M.cellPlus e)).isCompact_closure
  have hint_m := hint_cl.mono_set hsub
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at hint_m

/-- Symmetry of `faceInner`. -/
theorem faceInner_comm (M : GeometricPolytopicMesh d) (e : M.Face)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : faceInner M e f g = faceInner M e g f := by
  simp only [faceInner_def, mul_comm]

/-- Left additivity of `faceInner` for continuous integrands. -/
theorem faceInner_add_left (M : GeometricPolytopicMesh d) (e : M.Face)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    faceInner M e (f₁ + f₂) g = faceInner M e f₁ g + faceInner M e f₂ g := by
  simp only [faceInner_def, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_face_of_continuous M e (hf₁.mul hg))
    (integrableOn_face_of_continuous M e (hf₂.mul hg))

/-- Right additivity of `faceInner` for continuous integrands. -/
theorem faceInner_add_right (M : GeometricPolytopicMesh d) (e : M.Face)
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    faceInner M e f (g₁ + g₂) = faceInner M e f g₁ + faceInner M e f g₂ := by
  rw [faceInner_comm, faceInner_add_left M e hg₁ hg₂ hf,
    faceInner_comm M e g₁ f, faceInner_comm M e g₂ f]

/-- Left scalar linearity of `faceInner`. -/
theorem faceInner_smul_left (M : GeometricPolytopicMesh d) (e : M.Face)
    (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    faceInner M e (c • f) g = c * faceInner M e f g := by
  simp only [faceInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Right scalar linearity of `faceInner`. -/
theorem faceInner_smul_right (M : GeometricPolytopicMesh d) (e : M.Face)
    (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    faceInner M e f (c • g) = c * faceInner M e f g := by
  rw [faceInner_comm, faceInner_smul_left, faceInner_comm M e g f]

/-- Left zero annihilation of `faceInner`. -/
@[simp] theorem faceInner_zero_left (M : GeometricPolytopicMesh d) (e : M.Face)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : faceInner M e 0 g = 0 := by
  simp [faceInner_def]

/-- Right zero annihilation of `faceInner`. -/
@[simp] theorem faceInner_zero_right (M : GeometricPolytopicMesh d) (e : M.Face)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : faceInner M e f 0 = 0 := by
  simp [faceInner_def]

/-- Nonnegativity of `faceInner M e f f`. -/
theorem faceInner_self_nonneg (M : GeometricPolytopicMesh d) (e : M.Face)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ faceInner M e f f :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

/-! ### 5. Global Broken Integration by Parts, Trace Aggregation, and Rigidity -/

private lemma continuous_cellPoly {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (K : M.Cell) : Continuous (cellPoly v K) :=
  (contDiff_of_mem_polyFunSubmodule (cellPoly_mem v K)).continuous

private lemma continuous_faceTracePlus {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) : Continuous (faceTracePlus v e) :=
  continuous_cellPoly v (M.cellPlus e)

private lemma continuous_faceTraceMinus {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) : Continuous (faceTraceMinus v e) := by
  cases h : M.cellMinus e with
  | some K => rw [faceTraceMinus_of_some v h]; exact continuous_cellPoly v K
  | none =>
    rw [faceTraceMinus_of_boundary v (by simp [GeometricPolytopicMesh.isBoundaryFace_iff, h])]
    exact continuous_const

private lemma continuous_faceJump {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) : Continuous (faceJump v e) :=
  (continuous_faceTracePlus v e).sub (continuous_faceTraceMinus v e)

private lemma continuous_faceAvg {M : GeometricPolytopicMesh d} {p : ℕ}
    (v : BrokenPolySpace M p) (e : M.Face) : Continuous (faceAvg v e) :=
  ((continuous_faceTracePlus v e).add (continuous_faceTraceMinus v e)).div_const 2

private lemma sum_faceSign_mul_integral (M : GeometricPolytopicMesh d)
    (Φ : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ) (e : M.Face) :
    ∑ K : M.Cell, M.faceSign K e * ∫ x in M.face e, Φ K x ∂μHE[d - 1] =
      (∫ x in M.face e, Φ (M.cellPlus e) x ∂μHE[d - 1]) -
        match M.cellMinus e with
        | some K => ∫ x in M.face e, Φ K x ∂μHE[d - 1]
        | none => 0 := by
  cases hm : M.cellMinus e with
  | none =>
    rw [Finset.sum_eq_single (M.cellPlus e)]
    · simp
    · intro K _ hne
      have hni : ¬ M.IsIncident K e := by
        simp [GeometricPolytopicMesh.isIncident_iff, Ne.symm hne, hm]
      simp [M.faceSign_of_not_isIncident hni]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | some Km =>
    have hne_pm : M.cellPlus e ≠ Km := fun h ↦ M.cellMinus_ne_cellPlus e (h ▸ hm)
    rw [Finset.sum_eq_add (M.cellPlus e) Km hne_pm]
    · simp [M.faceSign_of_cellMinus hm, sub_eq_add_neg]
    · intro K _ hne1
      have hni : ¬ M.IsIncident K e := by
        simp [GeometricPolytopicMesh.isIncident_iff, Ne.symm hne1.1, Ne.symm hne1.2, hm]
      simp [M.faceSign_of_not_isIncident hni]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma fderiv_mul_apply {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ω : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ f y * g y) x ω = f x * fderiv ℝ g x ω + g x * fderiv ℝ f x ω := by
  have hfd := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [← Pi.mul_def, hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- **Global broken integration by parts** with zero exterior trace:
$\int_\Omega (\nabla_h u \cdot \omega) v + u (\nabla_h v \cdot \omega)
= \sum_{e} (\omega \cdot \nu_e) \int_e (\llbracket u \rrbracket_e \{\!\{ v \}\!\}_e
+ \{\!\{ u \}\!\}_e \llbracket v \rrbracket_e)\, \mathrm{d}\mathcal{H}^{d-1}$. -/
theorem broken_ibp (M : GeometricPolytopicMesh d) (p : ℕ)
    (ω : EuclideanSpace ℝ (Fin d)) (u v : BrokenPolySpace M p) :
    domainInner (brokenDirDeriv M p ω u) v + domainInner u (brokenDirDeriv M p ω v) =
      ∑ e : M.Face, ⟪ω, M.faceNormal e⟫ *
        (faceInner M e (faceJump u e) (faceAvg v e) +
          faceInner M e (faceAvg u e) (faceJump v e)) := by
  have hcell : ∀ K : M.Cell,
      (∫ x in M.cell K, cellPoly (brokenDirDeriv M p ω u) K x * cellPoly v K x) +
        (∫ x in M.cell K, cellPoly u K x * cellPoly (brokenDirDeriv M p ω v) K x) =
      ∑ e : M.Face, M.faceSign K e * ⟪ω, M.faceNormal e⟫ *
        ∫ x in M.face e, cellPoly u K x * cellPoly v K x ∂μHE[d - 1] := by
    intro K
    have hu_diff := (contDiff_of_mem_polyFunSubmodule (cellPoly_mem u K)).differentiable (by simp)
    have hv_diff := (contDiff_of_mem_polyFunSubmodule (cellPoly_mem v K)).differentiable (by simp)
    have hprod_cd : ContDiff ℝ 1 (fun x ↦ cellPoly u K x * cellPoly v K x) :=
      ((contDiff_of_mem_polyFunSubmodule (cellPoly_mem u K)).mul
        (contDiff_of_mem_polyFunSubmodule (cellPoly_mem v K))).of_le (by simp)
    have hfderiv_prod : ∀ x : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun y ↦ cellPoly u K y * cellPoly v K y) x ω =
          cellPoly (brokenDirDeriv M p ω u) K x * cellPoly v K x +
            cellPoly u K x * cellPoly (brokenDirDeriv M p ω v) K x := fun x ↦ by
      rw [fderiv_mul_apply (hu_diff x) (hv_diff x) ω,
        cellPoly_brokenDirDeriv M p ω u K x, cellPoly_brokenDirDeriv M p ω v K x,
        inner_polyGrad_eq_fderiv (hu_diff x) ω, inner_polyGrad_eq_fderiv (hv_diff x) ω]
      ring
    have h_int_eq :
        ∫ x in M.cell K, fderiv ℝ (fun y ↦ cellPoly u K y * cellPoly v K y) x ω =
          (∫ x in M.cell K, cellPoly (brokenDirDeriv M p ω u) K x * cellPoly v K x) +
            (∫ x in M.cell K, cellPoly u K x * cellPoly (brokenDirDeriv M p ω v) K x) := by
      rw [← integral_add (integrableOn_cellPoly_mul (brokenDirDeriv M p ω u) v K)
        (integrableOn_cellPoly_mul u (brokenDirDeriv M p ω v) K)]
      exact setIntegral_congr_ae (M.cell_measurable K)
        (Filter.Eventually.of_forall fun x _ ↦ hfderiv_prod x)
    rw [← h_int_eq]
    exact M.gaussGreen_dir K (fun y ↦ cellPoly u K y * cellPoly v K y) hprod_cd ω
  calc domainInner (brokenDirDeriv M p ω u) v + domainInner u (brokenDirDeriv M p ω v)
      = ∑ K : M.Cell,
          ((∫ x in M.cell K, cellPoly (brokenDirDeriv M p ω u) K x * cellPoly v K x) +
            (∫ x in M.cell K, cellPoly u K x * cellPoly (brokenDirDeriv M p ω v) K x)) := by
          simp only [domainInner_eq_sum_cells, ← Finset.sum_add_distrib]
    _ = ∑ K : M.Cell, ∑ e : M.Face, M.faceSign K e * ⟪ω, M.faceNormal e⟫ *
          ∫ x in M.face e, cellPoly u K x * cellPoly v K x ∂μHE[d - 1] :=
          Finset.sum_congr rfl fun K _ ↦ hcell K
    _ = ∑ e : M.Face, ⟪ω, M.faceNormal e⟫ *
          ∑ K : M.Cell, M.faceSign K e *
            ∫ x in M.face e, cellPoly u K x * cellPoly v K x ∂μHE[d - 1] := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ by ring
    _ = ∑ e : M.Face, ⟪ω, M.faceNormal e⟫ *
          (faceInner M e (faceJump u e) (faceAvg v e) +
            faceInner M e (faceAvg u e) (faceJump v e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          congr 1
          rw [sum_faceSign_mul_integral M (fun K x ↦ cellPoly u K x * cellPoly v K x) e]
          simp only [faceInner_def]
          have h_ja : Continuous fun x ↦ faceJump u e x * faceAvg v e x :=
            (continuous_faceJump u e).mul (continuous_faceAvg v e)
          have h_aj : Continuous fun x ↦ faceAvg u e x * faceJump v e x :=
            (continuous_faceAvg u e).mul (continuous_faceJump v e)
          have h_pp : Continuous fun x ↦ faceTracePlus u e x * faceTracePlus v e x :=
            (continuous_faceTracePlus u e).mul (continuous_faceTracePlus v e)
          have h_mm : Continuous fun x ↦ faceTraceMinus u e x * faceTraceMinus v e x :=
            (continuous_faceTraceMinus u e).mul (continuous_faceTraceMinus v e)
          rw [← integral_add (integrableOn_face_of_continuous M e h_ja)
            (integrableOn_face_of_continuous M e h_aj)]
          have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
              faceJump u e x * faceAvg v e x + faceAvg u e x * faceJump v e x =
                faceTracePlus u e x * faceTracePlus v e x -
                  faceTraceMinus u e x * faceTraceMinus v e x := fun x ↦ by
            simp only [faceJump_apply, faceAvg_apply]; ring
          simp_rw [hpt]
          rw [integral_sub (integrableOn_face_of_continuous M e h_pp)
            (integrableOn_face_of_continuous M e h_mm)]
          cases hm : M.cellMinus e with
          | none =>
            have hb : M.IsBoundaryFace e := by
              simp [GeometricPolytopicMesh.isBoundaryFace_iff, hm]
            simp [faceTracePlus_apply, faceTraceMinus_of_boundary _ hb]
          | some Km =>
            simp [faceTracePlus_apply, faceTraceMinus_of_some _ hm]

/-- **Diagonal broken integration by parts**:
$\int_\Omega (\nabla_h u \cdot \omega) u
= \sum_{e} (\omega \cdot \nu_e) \int_e \llbracket u \rrbracket_e \{\!\{ u \}\!\}_e\,
\mathrm{d}\mathcal{H}^{d-1}$. -/
theorem broken_ibp_self (M : GeometricPolytopicMesh d) (p : ℕ)
    (ω : EuclideanSpace ℝ (Fin d)) (u : BrokenPolySpace M p) :
    domainInner (brokenDirDeriv M p ω u) u =
      ∑ e : M.Face, ⟪ω, M.faceNormal e⟫ * faceInner M e (faceJump u e) (faceAvg u e) := by
  have hibp := broken_ibp M p ω u u
  rw [domainInner_comm u (brokenDirDeriv M p ω u), ← two_mul] at hibp
  have hrhs : ∑ e : M.Face, ⟪ω, M.faceNormal e⟫ *
        (faceInner M e (faceJump u e) (faceAvg u e) +
          faceInner M e (faceAvg u e) (faceJump u e)) =
      2 * ∑ e : M.Face, ⟪ω, M.faceNormal e⟫ * faceInner M e (faceJump u e) (faceAvg u e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [faceInner_comm M e (faceAvg u e) (faceJump u e)]
    ring
  linarith

private lemma setIntegral_biUnion_finset_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {A : ι → Set α}
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (A i ∩ A j) = 0)
    {f : α → ℝ} (hint : IntegrableOn f (⋃ i ∈ s, A i) μ) :
    ∫ x in ⋃ i ∈ s, A i, f x ∂μ = ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ht_meas : MeasurableSet (⋃ i ∈ t, A i) :=
      Finset.measurableSet_biUnion t fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hunion_eq : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by
      ext x; simp
    have hint_union : IntegrableOn f (A a ∪ ⋃ i ∈ t, A i) μ := hunion_eq ▸ hint
    have hae_sdiff : A a \ (⋃ i ∈ t, A i) =ᵐ[μ] A a := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun _ hx ↦ hx.2 hx.1.1) measure_empty, ?_⟩
      rw [sdiff_sdiff_right_self, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hsplit : (A a \ (⋃ i ∈ t, A i)) ∪ (⋃ i ∈ t, A i) = A a ∪ ⋃ i ∈ t, A i := sdiff_union_self
    rw [hunion_eq, ← hsplit,
      setIntegral_union disjoint_sdiff_self_left ht_meas
        ((hint_union.mono_set subset_union_left).congr_set_ae hae_sdiff)
        (hint_union.mono_set subset_union_right),
      setIntegral_congr_set hae_sdiff, Finset.sum_insert ha,
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (hint_union.mono_set subset_union_right)]

/-- Whole-boundary aggregation on a single element: the sum of integrals of a nonnegative function
over all faces incident to `K` is bounded by the integral over `frontier (M.cell K)`. -/
theorem sum_face_incident_integral_le_frontier (M : GeometricPolytopicMesh d) (K : M.Cell)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x ∈ frontier (M.cell K), 0 ≤ f x)
    (hf_int : IntegrableOn f (frontier (M.cell K)) μHE[d - 1]) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ M.IsIncident K e), ∫ x in M.face e, f x ∂μHE[d - 1] ≤
      ∫ x in frontier (M.cell K), f x ∂μHE[d - 1] := by
  let S : Finset M.Face := Finset.univ.filter fun e ↦ M.IsIncident K e
  have hsub : (⋃ e ∈ S, M.face e) ⊆ frontier (M.cell K) := by
    refine iUnion₂_subset fun e he ↦ ?_
    obtain hplus | hminus := (M.isIncident_iff K e).mp (Finset.mem_filter.mp he).2
    · exact hplus ▸ M.face_subset_frontier_plus e
    · exact M.face_subset_frontier_minus e K hminus
  have h_eq := setIntegral_biUnion_finset_ae S (fun e _ ↦ M.face_measurable e)
    (fun e₁ _ e₂ _ hne ↦ M.face_disjoint_ae hne) (hf_int.mono_set hsub)
  change ∑ e ∈ S, ∫ x in M.face e, f x ∂μHE[d - 1] ≤ _
  rw [← h_eq]
  exact setIntegral_mono_set hf_int
    (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hf_nonneg) hsub.eventuallySubset

private lemma sum_face_trace_sq_eq_sum_incident (M : GeometricPolytopicMesh d) {p : ℕ}
    (u : BrokenPolySpace M p) :
    ∑ e : M.Face,
        (faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
          faceInner M e (faceTraceMinus u e) (faceTraceMinus u e)) =
      ∑ K : M.Cell, ∑ e ∈ Finset.univ.filter (fun e ↦ M.IsIncident K e),
        ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
  have he_term : ∀ e : M.Face,
      faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
        faceInner M e (faceTraceMinus u e) (faceTraceMinus u e) =
      ∑ K : M.Cell, if M.IsIncident K e then
        ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] else 0 := by
    intro e
    cases hm : M.cellMinus e with
    | none =>
      have hb : M.IsBoundaryFace e := by simp [GeometricPolytopicMesh.isBoundaryFace_iff, hm]
      rw [Finset.sum_eq_single (M.cellPlus e)]
      · simp [faceInner_def, faceTracePlus_def, faceTraceMinus_of_boundary u hb,
          GeometricPolytopicMesh.isIncident_iff, sq]
      · intro K _ hne
        have hni : ¬ M.IsIncident K e := by
          simp [GeometricPolytopicMesh.isIncident_iff, Ne.symm hne, hm]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hni
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    | some Km =>
      have hne_pm : M.cellPlus e ≠ Km := fun h ↦ M.cellMinus_ne_cellPlus e (h ▸ hm)
      rw [Finset.sum_eq_add (M.cellPlus e) Km hne_pm]
      · simp [faceInner_def, faceTracePlus_def, GeometricPolytopicMesh.isIncident_iff, hm, sq]
      · intro K _ hne1
        have hni : ¬ M.IsIncident K e := by
          simp [GeometricPolytopicMesh.isIncident_iff, Ne.symm hne1.1, Ne.symm hne1.2, hm]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hni
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  calc ∑ e : M.Face,
        (faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
          faceInner M e (faceTraceMinus u e) (faceTraceMinus u e))
      = ∑ e : M.Face, ∑ K : M.Cell, if M.IsIncident K e then
          ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] else 0 :=
          Finset.sum_congr rfl fun e _ ↦ he_term e
    _ = ∑ K : M.Cell, ∑ e : M.Face, if M.IsIncident K e then
          ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] else 0 := Finset.sum_comm
    _ = ∑ K : M.Cell, ∑ e ∈ Finset.univ.filter (fun e ↦ M.IsIncident K e),
          ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] :=
          Finset.sum_congr rfl fun K _ ↦ (Finset.sum_filter _ _).symm

/-- Whole-boundary jump energy bound:
$\sum_e \int_e \llbracket u \rrbracket_e^2\, \mathrm{d}\mathcal{H}^{d-1}
\le 2 \sum_K \int_{\partial K} u_K^2\, \mathrm{d}\mathcal{H}^{d-1}$. -/
theorem sum_faceJump_sq_le_two_frontier (M : GeometricPolytopicMesh d) {p : ℕ}
    (u : BrokenPolySpace M p)
    (hint : ∀ K : M.Cell,
      IntegrableOn (fun x ↦ (cellPoly u K x) ^ 2) (frontier (M.cell K)) μHE[d - 1]) :
    ∑ e : M.Face, faceInner M e (faceJump u e) (faceJump u e) ≤
      2 * ∑ K : M.Cell, ∫ x in frontier (M.cell K), (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
  have he_le : ∀ e : M.Face,
      faceInner M e (faceJump u e) (faceJump u e) ≤
        2 * (faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
          faceInner M e (faceTraceMinus u e) (faceTraceMinus u e)) := by
    intro e
    simp only [faceInner_def]
    have h_pp : Continuous fun x ↦ faceTracePlus u e x * faceTracePlus u e x :=
      (continuous_faceTracePlus u e).mul (continuous_faceTracePlus u e)
    have h_mm : Continuous fun x ↦ faceTraceMinus u e x * faceTraceMinus u e x :=
      (continuous_faceTraceMinus u e).mul (continuous_faceTraceMinus u e)
    have h_jj : Continuous fun x ↦ faceJump u e x * faceJump u e x :=
      (continuous_faceJump u e).mul (continuous_faceJump u e)
    rw [← integral_add (integrableOn_face_of_continuous M e h_pp)
      (integrableOn_face_of_continuous M e h_mm), ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_face_of_continuous M e h_jj)
      (((integrableOn_face_of_continuous M e h_pp).add
        (integrableOn_face_of_continuous M e h_mm)).const_mul 2)
      (M.face_measurable e) fun x _ ↦ ?_
    simp only [faceJump_apply]
    nlinarith [sq_nonneg (faceTracePlus u e x + faceTraceMinus u e x)]
  calc ∑ e : M.Face, faceInner M e (faceJump u e) (faceJump u e)
      ≤ ∑ e : M.Face, 2 * (faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
          faceInner M e (faceTraceMinus u e) (faceTraceMinus u e)) :=
          Finset.sum_le_sum fun e _ ↦ he_le e
    _ = 2 * ∑ K : M.Cell, ∑ e ∈ Finset.univ.filter (fun e ↦ M.IsIncident K e),
          ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
          rw [← Finset.mul_sum, sum_face_trace_sq_eq_sum_incident]
    _ ≤ 2 * ∑ K : M.Cell, ∫ x in frontier (M.cell K), (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
          gcongr with K _
          exact sum_face_incident_integral_le_frontier M K (fun x _ ↦ sq_nonneg _) (hint K)

/-- Whole-boundary average energy bound:
$\sum_e \int_e \{\!\{ u \}\!\}_e^2\, \mathrm{d}\mathcal{H}^{d-1}
\le \frac{1}{2} \sum_K \int_{\partial K} u_K^2\, \mathrm{d}\mathcal{H}^{d-1}$. -/
theorem sum_faceAvg_sq_le_half_frontier (M : GeometricPolytopicMesh d) {p : ℕ}
    (u : BrokenPolySpace M p)
    (hint : ∀ K : M.Cell,
      IntegrableOn (fun x ↦ (cellPoly u K x) ^ 2) (frontier (M.cell K)) μHE[d - 1]) :
    ∑ e : M.Face, faceInner M e (faceAvg u e) (faceAvg u e) ≤
      (1 / 2 : ℝ) * ∑ K : M.Cell, ∫ x in frontier (M.cell K), (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
  have he_le : ∀ e : M.Face,
      faceInner M e (faceAvg u e) (faceAvg u e) ≤
        (1 / 2 : ℝ) * (faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
          faceInner M e (faceTraceMinus u e) (faceTraceMinus u e)) := by
    intro e
    simp only [faceInner_def]
    have h_pp : Continuous fun x ↦ faceTracePlus u e x * faceTracePlus u e x :=
      (continuous_faceTracePlus u e).mul (continuous_faceTracePlus u e)
    have h_mm : Continuous fun x ↦ faceTraceMinus u e x * faceTraceMinus u e x :=
      (continuous_faceTraceMinus u e).mul (continuous_faceTraceMinus u e)
    have h_aa : Continuous fun x ↦ faceAvg u e x * faceAvg u e x :=
      (continuous_faceAvg u e).mul (continuous_faceAvg u e)
    rw [← integral_add (integrableOn_face_of_continuous M e h_pp)
      (integrableOn_face_of_continuous M e h_mm), ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_face_of_continuous M e h_aa)
      (((integrableOn_face_of_continuous M e h_pp).add
        (integrableOn_face_of_continuous M e h_mm)).const_mul (1 / 2))
      (M.face_measurable e) fun x _ ↦ ?_
    simp only [faceAvg_apply]
    nlinarith [sq_nonneg (faceTracePlus u e x - faceTraceMinus u e x)]
  calc ∑ e : M.Face, faceInner M e (faceAvg u e) (faceAvg u e)
      ≤ ∑ e : M.Face, (1 / 2 : ℝ) * (faceInner M e (faceTracePlus u e) (faceTracePlus u e) +
          faceInner M e (faceTraceMinus u e) (faceTraceMinus u e)) :=
          Finset.sum_le_sum fun e _ ↦ he_le e
    _ = (1 / 2 : ℝ) * ∑ K : M.Cell, ∑ e ∈ Finset.univ.filter (fun e ↦ M.IsIncident K e),
          ∫ x in M.face e, (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
          rw [← Finset.mul_sum, sum_face_trace_sq_eq_sum_incident]
    _ ≤ (1 / 2 : ℝ) * ∑ K : M.Cell,
          ∫ x in frontier (M.cell K), (cellPoly u K x) ^ 2 ∂μHE[d - 1] := by
          gcongr with K _
          exact sum_face_incident_integral_le_frontier M K (fun x _ ↦ sq_nonneg _) (hint K)

private lemma exists_pointwise_zero_on_face {M : GeometricPolytopicMesh d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (e : M.Face)
    (hae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)), f x = 0) :
    ∃ x ∈ M.face e, f x = 0 := by
  have : NeZero ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)) := by
    refine ⟨fun h0 ↦ ?_⟩
    have hm : μHE[d - 1] (M.face e) = 0 := by
      rw [← Measure.restrict_apply_univ, h0, FunLike.coe_zero, Pi.zero_apply]
    exact (M.face_surface_pos e).ne' hm
  obtain ⟨x, hx0, hx_mem⟩ := (hae.and (ae_restrict_mem (M.face_measurable e))).exists
  exact ⟨x, hx_mem, hx0⟩

/-- **Broken gradient and jump rigidity**: on an interior-connected polytopic mesh with at least
one exterior boundary face, any $u \in V_{h, p}$ whose elementwise polynomial gradient vanishes on
every element and whose jump vanishes almost everywhere on every face is identically zero. -/
theorem eq_zero_of_polyGrad_eq_zero_and_faceJump_eq_zero (M : GeometricPolytopicMesh d) {p : ℕ}
    (hconn : M.IsInteriorConnected) (hbnd : M.boundaryFaces.Nonempty)
    {u : BrokenPolySpace M p}
    (hgrad : ∀ K : M.Cell, ∀ x ∈ M.cell K, polyGrad (cellPoly u K) x = 0)
    (hjump : ∀ e : M.Face,
      ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)),
        faceJump u e x = 0) :
    u = 0 := by
  have hconst : ∀ K : M.Cell, ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), cellPoly u K x = c :=
    fun K ↦ eq_const_of_polyGrad_eq_zero_on_isOpen (cellPoly_mem u K)
      (M.cell_open K) (M.cell_nonempty K) (hgrad K)
  choose c hc using hconst
  have hadj : ∀ K₁ K₂ : M.Cell, M.SharesInteriorFace K₁ K₂ → c K₁ = c K₂ := by
    rintro K₁ K₂ ⟨e, ⟨hp, hm⟩ | ⟨hp, hm⟩⟩
    · obtain ⟨x₀, _, hx₀⟩ := exists_pointwise_zero_on_face e (hjump e)
      rw [faceJump_of_some u hm, Pi.sub_apply] at hx₀
      rw [hp, hc K₁ x₀, hc K₂ x₀] at hx₀
      exact sub_eq_zero.mp hx₀
    · obtain ⟨x₀, _, hx₀⟩ := exists_pointwise_zero_on_face e (hjump e)
      rw [faceJump_of_some u hm, Pi.sub_apply] at hx₀
      rw [hp, hc K₂ x₀, hc K₁ x₀] at hx₀
      exact (sub_eq_zero.mp hx₀).symm
  have hall_eq : ∀ K₁ K₂ : M.Cell, c K₁ = c K₂ := fun K₁ K₂ ↦ by
    induction hconn K₁ K₂ with
    | rel a b h => exact hadj a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨e₀, he₀⟩ := hbnd
  have he₀_bnd : M.IsBoundaryFace e₀ := (M.mem_boundaryFaces_iff e₀).mp he₀
  obtain ⟨x₀, _, hx₀⟩ := exists_pointwise_zero_on_face e₀ (hjump e₀)
  have hc_plus_zero : c (M.cellPlus e₀) = 0 := by
    rw [faceJump_of_boundary u he₀_bnd, faceTracePlus_apply, hc (M.cellPlus e₀) x₀] at hx₀
    exact hx₀
  refine ext_cellPoly fun K ↦ ?_
  ext x
  rw [hc K x, hall_eq K (M.cellPlus e₀), hc_plus_zero, cellPoly_zero, Pi.zero_apply]

/-- Corollary of `eq_zero_of_polyGrad_eq_zero_and_faceJump_eq_zero` expressed in terms of
`brokenDirDeriv` vanishing in all directions. -/
theorem eq_zero_of_brokenDirDeriv_eq_zero_and_faceJump_eq_zero (M : GeometricPolytopicMesh d)
    {p : ℕ} (hconn : M.IsInteriorConnected) (hbnd : M.boundaryFaces.Nonempty)
    {u : BrokenPolySpace M p}
    (hderiv : ∀ ω : EuclideanSpace ℝ (Fin d), brokenDirDeriv M p ω u = 0)
    (hjump : ∀ e : M.Face,
      ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.face e)),
        faceJump u e x = 0) :
    u = 0 := by
  refine eq_zero_of_polyGrad_eq_zero_and_faceJump_eq_zero M hconn hbnd (fun K x _ ↦ ?_) hjump
  ext i
  have hdir := congrFun (congrArg (fun v ↦ cellPoly v K) (hderiv (EuclideanSpace.single i 1))) x
  simpa [cellPoly_brokenDirDeriv, cellPoly_zero, inner_polyGrad_single, polyGrad_apply] using hdir

end BrokenSpace

end PaperLib.PolytopalGalerkin
