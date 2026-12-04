module

public import PaperLib.NumericalAnalysis.FiniteElement.MeshConditioning.TriangleGeom
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Global Simplicial Lagrange Bases and Finite Element Quadratic Forms on Planar Meshes

Global degree-`r` conforming Lagrange finite element nodes, area-packing nodal valence bounds,
cardinal basis functions, and global mass, stiffness, and weighted mass matrices with their
integral quadratic-form identities on planar conforming triangulations over `TaylorHood.Vec2`.

## Main declarations

* `FiniteElement.meshDomain`, `FiniteElement.meshCells`, `FiniteElement.lagrangeNodeFinset`,
  `FiniteElement.LagrangeNode`, `FiniteElement.localNode`, `FiniteElement.nodalValence`,
  `FiniteElement.nodalValence_pos`, `FiniteElement.volume_closedInterior_diff_interior`,
  `FiniteElement.abs_det_triChart_ge`, `FiniteElement.nodalValence_le`.
* `FiniteElement.refLagrangeBasis`, `FiniteElement.lagrangeBasis`,
  `FiniteElement.lagrangeExpansion`, `FiniteElement.refLagrangeBasis_one_eq`,
  `FiniteElement.lagrangeBasis_eq_sum_refLagrangeBasis`,
  `FiniteElement.lagrangeExpansion_eq_sum_refLagrangeBasis`, `FiniteElement.lagrangeBasis_node`,
  `FiniteElement.lagrangeExpansion_node`, `FiniteElement.lagrangeBasis_mem_lagrangeFESubmodule`,
  `FiniteElement.lagrangeExpansion_mem_lagrangeFESubmodule`, `FiniteElement.sum_lagrangeBasis`,
  `FiniteElement.lagrangeBasis_one_nonneg`.
* `FiniteElement.meshMassMatrix`, `FiniteElement.meshStiffnessMatrix`,
  `FiniteElement.meshWeightedMassMatrix`, `FiniteElement.setIntegral_eq_setIntegral_meshDomain`,
  `FiniteElement.setIntegral_meshDomain_eq_sum`,
  `FiniteElement.grad2D_lagrangeExpansion_of_mem_interior`,
  `FiniteElement.integrableOn_inner_grad2D_lagrangeBasis_mul`,
  `FiniteElement.dotProduct_mulVec_meshWeightedMassMatrix`,
  `FiniteElement.dotProduct_mulVec_meshMassMatrix`,
  `FiniteElement.dotProduct_mulVec_meshStiffnessMatrix`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open PaperLib.FiniteElement
open scoped InnerProductSpace Matrix

/-! ### 1. Mesh Domain, Global Lagrange Nodes, and Area-Packing Nodal Valence -/

section MeshNodesAndValence

/-- Closed union `⋃ K ∈ mesh, K.closedInterior` of all triangles in `mesh`. -/
@[expose]
noncomputable def meshDomain (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    Set TaylorHood.Vec2 := ⋃ K ∈ mesh, K.closedInterior

theorem meshDomain_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    meshDomain mesh = ⋃ K ∈ mesh, K.closedInterior := rfl

@[simp, grind =]
theorem mem_meshDomain_iff {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {x : TaylorHood.Vec2} : x ∈ meshDomain mesh ↔ ∃ K ∈ mesh, x ∈ K.closedInterior := by
  simp [meshDomain]

/-- Closed-cell family `{G | ∃ K ∈ mesh, G = K.closedInterior}` associated with `mesh`. -/
@[expose]
noncomputable def meshCells (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    Set (Set TaylorHood.Vec2) := {G | ∃ K ∈ mesh, G = K.closedInterior}

theorem meshCells_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    meshCells mesh = {G | ∃ K ∈ mesh, G = K.closedInterior} := rfl

@[simp, grind =]
theorem mem_meshCells_iff {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {G : Set TaylorHood.Vec2} : G ∈ meshCells mesh ↔ ∃ K ∈ mesh, G = K.closedInterior := Iff.rfl

/-- For a conforming triangulation of `D`, `meshDomain mesh` equals `closure D`. -/
theorem meshDomain_eq_closure {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) : meshDomain mesh = closure D := hconf.1

/-- `meshDomain mesh` is compact in `TaylorHood.Vec2`. -/
theorem isCompact_meshDomain (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    IsCompact (meshDomain mesh) :=
  mesh.finite_toSet.isCompact_biUnion fun K _ ↦ K.isCompact_closedInterior

/-- `meshDomain mesh` is closed in `TaylorHood.Vec2`. -/
theorem isClosed_meshDomain (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    IsClosed (meshDomain mesh) := (isCompact_meshDomain mesh).isClosed

/-- `meshDomain mesh` is measurable in `TaylorHood.Vec2`. -/
theorem measurableSet_meshDomain (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    MeasurableSet (meshDomain mesh) := (isClosed_meshDomain mesh).measurableSet

/-- Finite set of global degree-`r` principal lattice nodes across all triangles `K ∈ mesh`. -/
noncomputable def lagrangeNodeFinset (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) : Finset TaylorHood.Vec2 := by
  classical exact mesh.biUnion fun K ↦ Finset.univ.image (K.principalNode (k := r))

@[simp, grind =]
theorem mem_lagrangeNodeFinset_iff {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {r : ℕ} {x : TaylorHood.Vec2} :
    x ∈ lagrangeNodeFinset mesh r ↔
      ∃ K ∈ mesh, ∃ α : MvPolynomial.PrincipalLattice 2 r, K.principalNode α = x := by
  classical simp [lagrangeNodeFinset]

/-- Type of global degree-`r` Lagrange nodes `↥(lagrangeNodeFinset mesh r)` on `mesh`. -/
abbrev LagrangeNode (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) : Type :=
  ↥(lagrangeNodeFinset mesh r)

/-- Classical decidable equality on `LagrangeNode mesh r`. -/
noncomputable instance instDecidableEqLagrangeNode
    (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) :
    DecidableEq (LagrangeNode mesh r) := Classical.decEq _

/-- Every nonempty planar mesh has a nonempty global degree-`r` Lagrange node type. -/
theorem LagrangeNode.nonempty {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hne : mesh.Nonempty) (r : ℕ) : Nonempty (LagrangeNode mesh r) :=
  let ⟨K, hK⟩ := hne
  ⟨⟨K.principalNode default, mem_lagrangeNodeFinset_iff.mpr ⟨K, hK, default, rfl⟩⟩⟩

/-- Every global Lagrange node lies in `meshDomain mesh`. -/
theorem LagrangeNode.coe_mem_meshDomain {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {r : ℕ} (τ : LagrangeNode mesh r) : τ.1 ∈ meshDomain mesh :=
  let ⟨K, hK, α, hα⟩ := mem_lagrangeNodeFinset_iff.mp τ.2
  mem_meshDomain_iff.mpr ⟨K, hK, hα ▸ K.principalNode_mem_closedInterior α⟩

/-- Local-to-global degree-`r` node map sending `(K ∈ mesh, α)` to `K.principalNode α`. -/
@[expose]
noncomputable def localNode (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ)
    {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh)
    (α : MvPolynomial.PrincipalLattice 2 r) : LagrangeNode mesh r :=
  ⟨K.principalNode α, mem_lagrangeNodeFinset_iff.mpr ⟨K, hK, α, rfl⟩⟩

@[simp, grind =]
theorem coe_localNode (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ)
    {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh)
    (α : MvPolynomial.PrincipalLattice 2 r) :
    (localNode mesh r hK α).1 = K.principalNode α := rfl

/-- On each triangle `K ∈ mesh`, `localNode mesh r hK` is injective on `PrincipalLattice 2 r`. -/
theorem localNode_injective (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ)
    {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh) :
    Function.Injective (localNode mesh r hK) :=
  fun _ _ h ↦ K.principalNode_injective (congrArg Subtype.val h)

/-- Number of triangles `K ∈ mesh` whose closed interior contains the node `τ.1`. -/
noncomputable def nodalValence (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) {r : ℕ}
    (τ : LagrangeNode mesh r) : ℕ := by
  classical exact {K ∈ mesh | τ.1 ∈ K.closedInterior}.card

theorem nodalValence_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) {r : ℕ}
    (τ : LagrangeNode mesh r) :
    nodalValence mesh τ = (by classical exact {K ∈ mesh | τ.1 ∈ K.closedInterior}.card) := by rfl

/-- Every global Lagrange node belongs to at least one mesh triangle: `1 ≤ nodalValence mesh τ`. -/
theorem nodalValence_pos (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) {r : ℕ}
    (τ : LagrangeNode mesh r) : 1 ≤ nodalValence mesh τ := by
  classical
  obtain ⟨K, hK, α, hα⟩ := mem_lagrangeNodeFinset_iff.mp τ.2
  exact Finset.one_le_card.mpr ⟨K, Finset.mem_filter.mpr
    ⟨hK, hα ▸ K.principalNode_mem_closedInterior α⟩⟩

/-- The topological boundary `T.closedInterior \ interior T.closedInterior` of any planar
affine triangle has Lebesgue measure zero. -/
theorem volume_closedInterior_diff_interior (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    (volume : Measure TaylorHood.Vec2) (T.closedInterior \ interior T.closedInterior) = 0 := by
  rw [← T.isClosed_closedInterior.frontier_eq, ← T.convexHull_eq_closedInterior]
  exact (convex_convexHull ℝ _).addHaar_frontier (volume : Measure TaylorHood.Vec2)

private lemma volume_real_coord_square (p : TaylorHood.Vec2) {h : ℝ} (hh : 0 ≤ h) :
    let B : Set TaylorHood.Vec2 :=
      {x | x 0 ∈ Icc (p 0 - h) (p 0 + h) ∧ x 1 ∈ Icc (p 1 - h) (p 1 + h)}
    (volume : Measure TaylorHood.Vec2) B ≠ ⊤ ∧
      (volume : Measure TaylorHood.Vec2).real B = 4 * h ^ 2 := by
  intro B
  let rect : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i ↦ if i = 0 then Icc (p 0 - h) (p 0 + h) else Icc (p 1 - h) (p 1 + h)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect = B := by
    ext x; simp [rect, B, Fin.forall_fin_two]
  have hm : MeasurableSet rect :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc
  have hvol : (volume : Measure TaylorHood.Vec2) B = ENNReal.ofReal (4 * h ^ 2) := by
    have hmp :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rw [← hpre, hmp.measure_preimage hm.nullMeasurableSet]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
    rw [Measure.pi_pi]
    simp only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc]
    rw [show p 0 + h - (p 0 - h) = 2 * h by ring, show p 1 + h - (p 1 - h) = 2 * h by ring,
      ← ENNReal.ofReal_mul (by linarith), show 2 * h * (2 * h) = 4 * h ^ 2 by ring]
  exact ⟨hvol ▸ ENNReal.ofReal_ne_top,
    by rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]⟩

/-- Quasi-uniform shape-regular Jacobian determinant lower bound
`η₂ * η₁ ^ 2 * (simplexMeshDiam mesh) ^ 2 ≤ |det (triChart K).linear|`. -/
theorem abs_det_triChart_ge {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {hne : mesh.Nonempty} {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh) :
    η₂ * η₁ ^ 2 * (simplexMeshDiam mesh) ^ 2 ≤
      |LinearMap.det ((triChart K).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| := by
  have hh := simplexMeshDiam_pos hne
  have hη₁ := hqu.1; have hη₂ := hsr.1
  have h1 : η₂ * (η₁ * simplexMeshDiam mesh) ^ 2 ≤ η₂ * (Metric.diam K.closedInterior) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hqu.2 K hK) 2) hη₂.le
  have h2 : η₂ * (Metric.diam K.closedInterior) ^ 2 ≤
      (2 * simplexInradius K) * Metric.diam K.closedInterior := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsr.mul_diam_le hK) (diam_closedInterior_pos K).le
  linarith [two_mul_simplexInradius_mul_diam_le_abs_det K]

/-- **Area-packing nodal valence bound**: on any conforming, `η₁`-quasi-uniform,
`η₂`-shape-regular planar triangulation, every global degree-`r` Lagrange node belongs to at most
`8 / (η₂ * η₁ ^ 2)` triangles. -/
theorem nodalValence_le {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (τ : LagrangeNode mesh r) :
    (nodalValence mesh τ : ℝ) ≤ 8 / (η₂ * η₁ ^ 2) := by
  classical
  let h := simplexMeshDiam mesh
  have hh : 0 < h := simplexMeshDiam_pos hne
  have hη₁ : 0 < η₁ := hqu.1; have hη₂ : 0 < η₂ := hsr.1
  let S := {K ∈ mesh | τ.1 ∈ K.closedInterior}
  let Box : Set TaylorHood.Vec2 :=
    {x | x 0 ∈ Icc (τ.1 0 - h) (τ.1 0 + h) ∧ x 1 ∈ Icc (τ.1 1 - h) (τ.1 1 + h)}
  have ⟨hBox_fin, hBox_vol⟩ := volume_real_coord_square τ.1 hh.le
  have hsub_Box : (⋃ K ∈ S, interior K.closedInterior) ⊆ Box := fun x hx ↦ by
    obtain ⟨K, hKS, hxK⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hKm, hτK⟩ := Finset.mem_filter.mp hKS
    have hdist : ‖x - τ.1‖ ≤ h := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem K.isCompact_closedInterior.isBounded
        (interior_subset hxK) hτK).trans (le_simplexMeshDiam hKm)
    have hc0 : |x 0 - τ.1 0| ≤ h :=
      by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - τ.1) 0).trans hdist
    have hc1 : |x 1 - τ.1 1| ≤ h :=
      by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - τ.1) 1).trans hdist
    exact ⟨⟨by linarith [(abs_le.mp hc0).1], by linarith [(abs_le.mp hc0).2]⟩,
      ⟨by linarith [(abs_le.mp hc1).1], by linarith [(abs_le.mp hc1).2]⟩⟩
  have hdisj : (S : Set (Affine.Triangle ℝ TaylorHood.Vec2)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior) :=
    fun K₁ h₁ K₂ h₂ hneK ↦
      hconf.2.1 K₁ (Finset.mem_filter.mp h₁).1 K₂ (Finset.mem_filter.mp h₂).1 hneK
  have hvol_int : ∀ T : Affine.Triangle ℝ TaylorHood.Vec2,
      (volume : Measure TaylorHood.Vec2).real (interior T.closedInterior) = triArea T := fun T ↦ by
    rw [measureReal_congr (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset],
      volume_closedInterior_diff_interior T⟩), ← triArea_eq_volume_real]
  have hsum_le : ∑ K ∈ S, triArea K ≤ 4 * h ^ 2 := by
    rw [show ∑ K ∈ S, triArea K =
        (volume : Measure TaylorHood.Vec2).real (⋃ K ∈ S, interior K.closedInterior) by
      rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ isOpen_interior.measurableSet)
        (fun K hKS ↦ ne_top_of_le_ne_top hBox_fin (measure_mono
          ((Set.subset_biUnion_of_mem (u := fun T ↦ interior T.closedInterior) hKS).trans
            hsub_Box)))]
      exact Finset.sum_congr rfl fun K _ ↦ (hvol_int K).symm, ← hBox_vol]
    exact measureReal_mono hsub_Box hBox_fin
  have hcard_mul : (S.card : ℝ) * ((η₂ * η₁ ^ 2 / 2) * h ^ 2) ≤ 4 * h ^ 2 :=
    calc (S.card : ℝ) * ((η₂ * η₁ ^ 2 / 2) * h ^ 2)
        = ∑ _K ∈ S, (η₂ * η₁ ^ 2 / 2) * h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ K ∈ S, triArea K := Finset.sum_le_sum fun K hKS ↦ by
          have hd := abs_det_triChart_ge hqu hsr (Finset.mem_filter.mp hKS).1
          rw [abs_det_triChart_linear] at hd; linarith
      _ ≤ 4 * h ^ 2 := hsum_le
  have hval : (nodalValence mesh τ : ℝ) = (S.card : ℝ) := rfl
  rw [hval]
  calc (S.card : ℝ)
      ≤ (4 * h ^ 2) / ((η₂ * η₁ ^ 2 / 2) * h ^ 2) := (le_div_iff₀ (by positivity)).mpr hcard_mul
    _ = 8 / (η₂ * η₁ ^ 2) := by field_simp [hh.ne', hη₁.ne', hη₂.ne']; ring

end MeshNodesAndValence

/-! ### 2. Reference and Global Conforming Lagrange Basis Functions -/

section LagrangeBasisAndExpansion

/-- Reference degree-`r` Lagrange basis polynomial `x ↦ eval x.ofLp (simplicialRefLagrange α)`. -/
noncomputable def refLagrangeBasis (r : ℕ) (α : MvPolynomial.PrincipalLattice 2 r)
    (x : TaylorHood.Vec2) : ℝ :=
  MvPolynomial.eval x.ofLp (MvPolynomial.simplicialRefLagrange α)

theorem refLagrangeBasis_def (r : ℕ) (α : MvPolynomial.PrincipalLattice 2 r) :
    refLagrangeBasis r α =
      fun x ↦ MvPolynomial.eval x.ofLp (MvPolynomial.simplicialRefLagrange α) := by rfl

@[simp, grind =]
theorem refLagrangeBasis_apply (r : ℕ) (α : MvPolynomial.PrincipalLattice 2 r)
    (x : TaylorHood.Vec2) :
    refLagrangeBasis r α x =
      MvPolynomial.eval x.ofLp (MvPolynomial.simplicialRefLagrange α) := by rfl

/-- Every `refLagrangeBasis r α` belongs to `Module.polyFunSubmodule TaylorHood.Vec2 r`. -/
theorem refLagrangeBasis_mem_polyFunSubmodule (r : ℕ) (α : MvPolynomial.PrincipalLattice 2 r) :
    refLagrangeBasis r α ∈ Module.polyFunSubmodule TaylorHood.Vec2 r :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨MvPolynomial.simplicialRefLagrange α,
      MvPolynomial.simplicialRefLagrange_mem_restrictTotalDegree α, fun _ ↦ rfl⟩

private lemma stdRefTriangle2D_principalNode_ofLp {r : ℕ} (hr : 0 < r)
    (β : MvPolynomial.PrincipalLattice 2 r) :
    (stdRefTriangle2D.principalNode β).ofLp = MvPolynomial.refSimplexNode β := by
  have h := stdRefTriangle2D.refAffineEquiv_refSimplexNode finrank_euclideanSpace_fin hr β
  have hchart := congrArg (fun f : TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2 ↦
    f (WithLp.toLp 2 (MvPolynomial.refSimplexNode β))) triChart_stdRefTriangle2D
  simpa [triChart_def, h] using congrArg WithLp.ofLp hchart

/-- Kronecker delta property of `refLagrangeBasis` at `stdRefTriangle2D.principalNode`. -/
theorem refLagrangeBasis_principalNode (r : ℕ) (α β : MvPolynomial.PrincipalLattice 2 r) :
    refLagrangeBasis r α (stdRefTriangle2D.principalNode β) = if α = β then 1 else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [Subsingleton.elim α β]
  · rw [refLagrangeBasis_apply, stdRefTriangle2D_principalNode_ofLp (Nat.pos_of_ne_zero hr),
      MvPolynomial.eval_simplicialRefLagrange_refSimplexNode]

/-- Partition of unity `∑ α, refLagrangeBasis r α x = 1` on `TaylorHood.Vec2`. -/
theorem sum_refLagrangeBasis (r : ℕ) (x : TaylorHood.Vec2) :
    ∑ α : MvPolynomial.PrincipalLattice 2 r, refLagrangeBasis r α x = 1 := by
  simp_rw [refLagrangeBasis_apply, ← map_sum, MvPolynomial.sum_simplicialRefLagrange, map_one]

/-- Explicit barycentric formula for the `P₁` reference Lagrange basis on `stdRefTriangle2D`. -/
theorem refLagrangeBasis_one_eq (α : MvPolynomial.PrincipalLattice 2 1)
    (x : TaylorHood.Vec2) :
    refLagrangeBasis 1 α x =
      if α.1 0 = 1 then x 0 else if α.1 1 = 1 then x 1 else 1 - x 0 - x 1 := by
  let L : TaylorHood.Vec2 → ℝ :=
    fun y ↦ if α.1 0 = 1 then y 0 else if α.1 1 = 1 then y 1 else 1 - y 0 - y 1
  have hcoord : ∀ i : Fin 2, (fun y : TaylorHood.Vec2 ↦ y i) ∈
      Module.polyFunSubmodule TaylorHood.Vec2 1 := fun i ↦
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.X i,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (MvPolynomial.totalDegree_X i).le,
      fun _ ↦ by simp⟩
  have h1 : (fun _ : TaylorHood.Vec2 ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule TaylorHood.Vec2 1 :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨1,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr
        (by rw [MvPolynomial.totalDegree_one]; omega), fun _ ↦ by simp⟩
  have hL_mem : L ∈ Module.polyFunSubmodule TaylorHood.Vec2 1 := by
    by_cases h0 : α.1 0 = 1
    · exact (show L = fun y ↦ y 0 by ext y; simp [L, h0]) ▸ hcoord 0
    · by_cases h1' : α.1 1 = 1
      · exact (show L = fun y ↦ y 1 by ext y; simp [L, h0, h1']) ▸ hcoord 1
      · exact (show L = fun y ↦ 1 - y 0 - y 1 by ext y; simp [L, h0, h1']) ▸
          Submodule.sub_mem _ (Submodule.sub_mem _ h1 (hcoord 0)) (hcoord 1)
  have hdiff : refLagrangeBasis 1 α - L = 0 := by
    refine stdRefTriangle2D.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero
      (Submodule.sub_mem _ (refLagrangeBasis_mem_polyFunSubmodule 1 α) hL_mem) fun β ↦ ?_
    have hα : α.1 0 + α.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using α.2
    have hβ : β.1 0 + β.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using β.2
    have hnode : ∀ j : Fin 2, stdRefTriangle2D.principalNode β j = (β.1 j : ℝ) := fun j ↦ by
      simpa [MvPolynomial.refSimplexNode_apply_of_pos one_pos] using
        congrFun (stdRefTriangle2D_principalNode_ofLp one_pos β) j
    have heq_iff : α = β ↔ α.1 0 = β.1 0 ∧ α.1 1 = β.1 1 :=
      ⟨fun h ↦ ⟨congrFun (congrArg Subtype.val h) 0, congrFun (congrArg Subtype.val h) 1⟩,
        fun ⟨h0, h1⟩ ↦ Subtype.ext (_root_.funext fun j ↦ by fin_cases j <;> assumption)⟩
    rw [Pi.sub_apply, sub_eq_zero, refLagrangeBasis_principalNode]
    simp only [heq_iff, L]; rw [hnode 0, hnode 1]
    rcases (by omega : (α.1 0 = 1 ∧ α.1 1 = 0) ∨ (α.1 0 = 0 ∧ α.1 1 = 1) ∨
        (α.1 0 = 0 ∧ α.1 1 = 0)) with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
      rcases (by omega : (β.1 0 = 1 ∧ β.1 1 = 0) ∨ (β.1 0 = 0 ∧ β.1 1 = 1) ∨
        (β.1 0 = 0 ∧ β.1 1 = 0)) with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      simp [ha0, ha1, hb0, hb1]
  exact sub_eq_zero.mp (congrFun hdiff x)

/-- On `stdRefTriangle2D.closedInterior`, every `P₁` reference basis function is nonnegative. -/
theorem refLagrangeBasis_one_nonneg (α : MvPolynomial.PrincipalLattice 2 1)
    {x : TaylorHood.Vec2} (hx : x ∈ stdRefTriangle2D.closedInterior) :
    0 ≤ refLagrangeBasis 1 α x := by
  obtain ⟨hx0, hx1, hsum⟩ := (mem_stdRefTriangle2D_closedInterior_iff x).mp hx
  rw [refLagrangeBasis_one_eq]; split_ifs <;> linarith

private lemma triChart_principalNode (K : Affine.Triangle ℝ TaylorHood.Vec2) {r : ℕ}
    (β : MvPolynomial.PrincipalLattice 2 r) :
    triChart K (stdRefTriangle2D.principalNode β) = K.principalNode β := by
  rw [Affine.Simplex.principalNode_def, Affine.Simplex.principalNode_def]
  change (triChart K).toAffineMap (Finset.univ.affineCombination ℝ stdRefTriangle2D.points
    (Affine.Simplex.principalWeights 2 r β)) = _
  rw [Finset.map_affineCombination Finset.univ stdRefTriangle2D.points
    (Affine.Simplex.principalWeights 2 r β) (Affine.Simplex.sum_principalWeights β)
    (triChart K).toAffineMap,
    show (triChart K).toAffineMap ∘ stdRefTriangle2D.points = K.points from
      _root_.funext (triChart_points K)]

private lemma triChart_symm_principalNode (K : Affine.Triangle ℝ TaylorHood.Vec2) {r : ℕ}
    (β : MvPolynomial.PrincipalLattice 2 r) :
    (triChart K).symm (K.principalNode β) = stdRefTriangle2D.principalNode β :=
  (triChart K).symm_apply_eq.mpr (triChart_principalNode K β).symm

private noncomputable def elemLagrangeBasis (K : Affine.Triangle ℝ TaylorHood.Vec2)
    (r : ℕ) (z x : TaylorHood.Vec2) : ℝ := by
  classical exact ∑ α : MvPolynomial.PrincipalLattice 2 r,
    (if K.principalNode α = z then 1 else 0) * refLagrangeBasis r α ((triChart K).symm x)

/-- Precomposition by any planar affine equivalence preserves `Module.polyFunSubmodule`. -/
theorem polyFunSubmodule_comp_affineEquiv {r : ℕ} {q : TaylorHood.Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule TaylorHood.Vec2 r)
    (A : TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2) :
    (fun x ↦ q (A x)) ∈ Module.polyFunSubmodule TaylorHood.Vec2 r := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  obtain ⟨P, hP, hqP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e)).mpr ⟨P, hP, fun x ↦ hqP (A x)⟩

private lemma elemLagrangeBasis_mem_polyFunSubmodule (K : Affine.Triangle ℝ TaylorHood.Vec2)
    (r : ℕ) (z : TaylorHood.Vec2) :
    elemLagrangeBasis K r z ∈ Module.polyFunSubmodule TaylorHood.Vec2 r := by
  classical
  rw [show elemLagrangeBasis K r z = ∑ α : MvPolynomial.PrincipalLattice 2 r,
      (if K.principalNode α = z then (1 : ℝ) else 0) •
        (fun x ↦ refLagrangeBasis r α ((triChart K).symm x)) by
    ext x; simp [elemLagrangeBasis, ite_mul, ite_apply, one_mul, zero_mul]]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _
    (polyFunSubmodule_comp_affineEquiv
      (refLagrangeBasis_mem_polyFunSubmodule r α) (triChart K).symm)

private lemma elemLagrangeBasis_principalNode (K : Affine.Triangle ℝ TaylorHood.Vec2)
    (r : ℕ) (z : TaylorHood.Vec2) (β : MvPolynomial.PrincipalLattice 2 r) :
    elemLagrangeBasis K r z (K.principalNode β) =
      by classical exact if K.principalNode β = z then 1 else 0 := by
  classical dsimp only [elemLagrangeBasis]
  simp_rw [triChart_symm_principalNode, refLagrangeBasis_principalNode]; simp

private lemma edgePoint_eq_principalNode (T : Affine.Triangle ℝ TaylorHood.Vec2)
    {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂) {r m : ℕ} (hr : 0 < r) (hm : m ≤ r) :
    ∃ γ : MvPolynomial.PrincipalLattice 2 r,
      T.principalNode γ = T.points i₁ + ((m : ℝ) / (r : ℝ)) • (T.points i₂ - T.points i₁) := by
  have hi₁ : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 := by fin_cases i₁ <;> simp
  have hi₂ : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 := by fin_cases i₂ <;> simp
  let w : Fin 3 → ℕ := fun k ↦ if k = i₁ then r - m else if k = i₂ then m else 0
  have hw_le : w 0 + w 1 ≤ r := by
    rcases hi₁ with rfl | rfl | rfl <;> rcases hi₂ with rfl | rfl | rfl <;>
      (try exact (hi rfl).elim) <;> dsimp only [w] <;> norm_num <;> omega
  let γ : MvPolynomial.PrincipalLattice 2 r :=
    ⟨![w 0, w 1], by simpa [Fin.sum_univ_two] using hw_le⟩
  have hslack : MvPolynomial.barycentricSlack γ = w 2 := by
    rw [MvPolynomial.barycentricSlack_def]
    rcases hi₁ with rfl | rfl | rfl <;> rcases hi₂ with rfl | rfl | rfl <;>
      (try exact (hi rfl).elim) <;>
      simp only [γ, w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> norm_num <;> omega
  have hwt : ∀ k : Fin 3, Affine.Simplex.principalWeights 2 r γ k = (w k : ℝ) / (r : ℝ) := by
    intro k; fin_cases k
    · simpa [γ] using Affine.Simplex.principalWeights_castSucc_of_pos hr γ 0
    · simpa [γ] using Affine.Simplex.principalWeights_castSucc_of_pos hr γ 1
    · simpa [hslack] using Affine.Simplex.principalWeights_last_of_pos hr γ
  refine ⟨γ, ?_⟩
  rw [T.principalNode_eq_sum_smul γ, Fin.sum_univ_three, hwt 0, hwt 1, hwt 2]
  have hdiv : ((r - m : ℕ) : ℝ) / (r : ℝ) = 1 - (m : ℝ) / (r : ℝ) := by
    rw [Nat.cast_sub hm, sub_div, div_self (Nat.cast_ne_zero.mpr hr.ne')]
  rcases hi₁ with rfl | rfl | rfl <;> rcases hi₂ with rfl | rfl | rfl <;>
    (try exact (hi rfl).elim) <;> dsimp only [w] <;> norm_num <;>
    rw [hdiv, sub_smul, one_smul, smul_sub] <;> abel

private lemma exists_degreeLE_comp_line {r : ℕ} {q : TaylorHood.Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule TaylorHood.Vec2 r) (a v : TaylorHood.Vec2) :
    ∃ P ∈ Polynomial.degreeLE ℝ r, ∀ t : ℝ, q (a + t • v) = P.eval t := by
  obtain ⟨Q, hQ, hqQ⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  let φ : Fin 2 → MvPolynomial (Fin 1) ℝ :=
    fun i ↦ MvPolynomial.C (a i) + MvPolynomial.C (v i) * MvPolynomial.X 0
  have hφ : ∀ i : Fin 2, (φ i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; omega)
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))
  let Q₁ := MvPolynomial.aeval φ Q
  have hQ₁ := MvPolynomial.aeval_mem_restrictTotalDegree hφ hQ
  refine ⟨MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) Q₁,
    Polynomial.mem_restrictTotalDegree_fin_one_iff_uniqueAlgEquiv.mp hQ₁, fun t ↦ ?_⟩
  rw [Polynomial.eval_uniqueAlgEquiv_fin_one, hqQ,
    show Q₁ = MvPolynomial.aeval φ Q from rfl, ← MvPolynomial.aeval_eq_eval (fun _ : Fin 1 ↦ t),
    MvPolynomial.comp_aeval_apply]
  simp_rw [MvPolynomial.aeval_eq_eval]
  rw [show (fun i : Fin 2 ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t) (φ i)) = (a + t • v).ofLp by
    ext i; simp [φ, mul_comm]]

private lemma elemLagrangeBasis_eq_of_mem_inter {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    {K₁ K₂ : Affine.Triangle ℝ TaylorHood.Vec2} (hK₁ : K₁ ∈ mesh) (hK₂ : K₂ ∈ mesh)
    (z : TaylorHood.Vec2) {x : TaylorHood.Vec2}
    (hx₁ : x ∈ K₁.closedInterior) (hx₂ : x ∈ K₂.closedInterior) :
    elemLagrangeBasis K₁ r z x = elemLagrangeBasis K₂ r z x := by
  by_cases hK : K₁ = K₂
  · subst hK; rfl
  · rcases hconf.2.2 K₁ hK₁ K₂ hK₂ hK with hemp | ⟨i, j, hij_pt, hinter⟩ |
        ⟨i₁, i₂, j₁, j₂, hi, hj, hpt₁, hpt₂, hinter⟩
    · exact False.elim (Set.notMem_empty x (hemp ▸ ⟨hx₁, hx₂⟩))
    · have hx_eq : x = K₁.points i := Set.mem_singleton_iff.mp (hinter ▸ ⟨hx₁, hx₂⟩)
      obtain ⟨γ₁, hγ₁⟩ := edgePoint_eq_principalNode K₁ (i₁ := i) (i₂ := i + 1)
        (by fin_cases i <;> decide) hr (Nat.zero_le r)
      obtain ⟨γ₂, hγ₂⟩ := edgePoint_eq_principalNode K₂ (i₁ := j) (i₂ := j + 1)
        (by fin_cases j <;> decide) hr (Nat.zero_le r)
      simp only [Nat.cast_zero, zero_div, zero_smul, add_zero] at hγ₁ hγ₂
      rw [hx_eq, ← hγ₁, elemLagrangeBasis_principalNode, hγ₁, hij_pt, ← hγ₂,
        elemLagrangeBasis_principalNode, hγ₂]
    · obtain ⟨t, _, rfl⟩ := segment_eq_image ℝ (K₁.points i₁) (K₁.points i₂) ▸
        (hinter ▸ ⟨hx₁, hx₂⟩ : x ∈ segment ℝ (K₁.points i₁) (K₁.points i₂))
      dsimp only
      rw [show (1 - t) • K₁.points i₁ + t • K₁.points i₂ =
          K₁.points i₁ + t • (K₁.points i₂ - K₁.points i₁) by
        rw [sub_smul, one_smul, smul_sub]; abel]
      obtain ⟨P, hP_deg, hP_eval⟩ := exists_degreeLE_comp_line
        (Submodule.sub_mem _ (elemLagrangeBasis_mem_polyFunSubmodule K₁ r z)
          (elemLagrangeBasis_mem_polyFunSubmodule K₂ r z))
        (K₁.points i₁) (K₁.points i₂ - K₁.points i₁)
      have hP_zero : P = 0 := by
        let S₀₁ := Affine.Simplex.intervalSimplex 0 1 zero_ne_one
        refine Polynomial.eq_zero_of_forall_eval_principalNode_eq_zero S₀₁ hP_deg fun β ↦ ?_
        let m := MvPolynomial.barycentricSlack β
        have hm : m ≤ r := MvPolynomial.barycentricSlack_le β
        rw [show S₀₁.principalNode β = (m : ℝ) / (r : ℝ) by
            simpa [S₀₁, m] using Affine.Simplex.principalNode_fin_one_of_pos S₀₁ hr β, ← hP_eval]
        obtain ⟨γ₁, hγ₁⟩ := edgePoint_eq_principalNode K₁ hi hr hm
        obtain ⟨γ₂, hγ₂⟩ := edgePoint_eq_principalNode K₂ hj hr hm
        rw [← hpt₁, ← hpt₂] at hγ₂
        rw [Pi.sub_apply, sub_eq_zero, ← hγ₁, elemLagrangeBasis_principalNode, hγ₁,
          ← hγ₂, elemLagrangeBasis_principalNode, hγ₂]
      exact sub_eq_zero.mp ((hP_eval t).trans (by simp [hP_zero]))

/-- Global degree-`r` Lagrange nodal basis function associated with `τ : LagrangeNode mesh r`,
vanishing outside `meshDomain mesh`. -/
noncomputable def lagrangeBasis (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (τ : LagrangeNode mesh r) (x : TaylorHood.Vec2) : ℝ := by
  classical
  let S := {K ∈ mesh | x ∈ K.closedInterior}
  exact (S.card : ℝ)⁻¹ * ∑ K ∈ S, elemLagrangeBasis K r τ.1 x

/-- Global finite element expansion `x ↦ ∑ τ, c τ * lagrangeBasis mesh r τ x`. -/
@[expose]
noncomputable def lagrangeExpansion (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (c : LagrangeNode mesh r → ℝ) (x : TaylorHood.Vec2) : ℝ :=
  ∑ τ : LagrangeNode mesh r, c τ * lagrangeBasis mesh r τ x

theorem lagrangeExpansion_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (c : LagrangeNode mesh r → ℝ) :
    lagrangeExpansion mesh r c = fun x ↦ ∑ τ, c τ * lagrangeBasis mesh r τ x := rfl

@[simp, grind =]
theorem lagrangeExpansion_apply (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (c : LagrangeNode mesh r → ℝ) (x : TaylorHood.Vec2) :
    lagrangeExpansion mesh r c x = ∑ τ, c τ * lagrangeBasis mesh r τ x := rfl

/-- Outside `meshDomain mesh`, `lagrangeBasis mesh r τ` vanishes identically. -/
theorem lagrangeBasis_of_notMem_meshDomain {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {r : ℕ} (τ : LagrangeNode mesh r) {x : TaylorHood.Vec2} (hx : x ∉ meshDomain mesh) :
    lagrangeBasis mesh r τ x = 0 := by
  classical
  have hemp : {K ∈ mesh | x ∈ K.closedInterior} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun K hK ↦ hx (mem_meshDomain_iff.mpr ⟨K, (Finset.mem_filter.mp hK).1,
      (Finset.mem_filter.mp hK).2⟩)
  simp [lagrangeBasis, hemp]

private lemma lagrangeBasis_eqOn_elem {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (τ : LagrangeNode mesh r) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh) :
    Set.EqOn (lagrangeBasis mesh r τ) (elemLagrangeBasis K r τ.1) K.closedInterior := fun x hx ↦ by
  classical
  let S := {T ∈ mesh | x ∈ T.closedInterior}
  have hcard_ne : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨hK, hx⟩⟩).ne'
  change (S.card : ℝ)⁻¹ * ∑ T ∈ S, elemLagrangeBasis T r τ.1 x = _
  rw [Finset.sum_congr rfl fun T hTS ↦ elemLagrangeBasis_eq_of_mem_inter hconf hr
      (Finset.mem_filter.mp hTS).1 hK τ.1 (Finset.mem_filter.mp hTS).2 hx,
    Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]

/-- On every triangle `K ∈ mesh` of a conforming triangulation (`0 < r`), `lagrangeBasis mesh r τ`
agrees on `K.closedInterior` with the pushed-forward reference Lagrange polynomial. -/
theorem lagrangeBasis_eq_sum_refLagrangeBasis {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (τ : LagrangeNode mesh r) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh)
    {x : TaylorHood.Vec2} (hx : x ∈ K.closedInterior) :
    lagrangeBasis mesh r τ x =
      ∑ α : MvPolynomial.PrincipalLattice 2 r,
        (if localNode mesh r hK α = τ then 1 else 0) *
          refLagrangeBasis r α ((triChart K).symm x) := by
  classical
  rw [lagrangeBasis_eqOn_elem hconf hr τ hK hx, elemLagrangeBasis]
  exact Finset.sum_congr rfl fun α _ ↦ by
    simp [show (K.principalNode α = τ.1) ↔ (localNode mesh r hK α = τ) from
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩]

/-- On every triangle `K ∈ mesh` of a conforming triangulation (`0 < r`), `lagrangeExpansion`
agrees on `K.closedInterior` with the local reference-basis expansion. -/
theorem lagrangeExpansion_eq_sum_refLagrangeBasis {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh)
    {x : TaylorHood.Vec2} (hx : x ∈ K.closedInterior) :
    lagrangeExpansion mesh r c x =
      ∑ α : MvPolynomial.PrincipalLattice 2 r,
        c (localNode mesh r hK α) * refLagrangeBasis r α ((triChart K).symm x) := by
  rw [lagrangeExpansion_apply]
  simp_rw [lagrangeBasis_eq_sum_refLagrangeBasis hconf hr _ hK hx, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul, mul_ite]

/-- Global cardinal Kronecker duality `lagrangeBasis mesh r τ σ.1 = if τ = σ then 1 else 0`. -/
theorem lagrangeBasis_node {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (τ σ : LagrangeNode mesh r) :
    lagrangeBasis mesh r τ σ.1 = if τ = σ then 1 else 0 := by
  obtain ⟨K, hK, β, hβ⟩ := mem_lagrangeNodeFinset_iff.mp σ.2
  rw [← hβ, lagrangeBasis_eq_sum_refLagrangeBasis hconf hr τ hK
    (K.principalNode_mem_closedInterior β)]
  simp_rw [triChart_symm_principalNode, refLagrangeBasis_principalNode]
  simp [show localNode mesh r hK β = σ from Subtype.ext hβ, eq_comm]

/-- Nodal evaluation `lagrangeExpansion mesh r c τ.1 = c τ` on a conforming triangulation. -/
theorem lagrangeExpansion_node {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) (τ : LagrangeNode mesh r) :
    lagrangeExpansion mesh r c τ.1 = c τ := by
  rw [lagrangeExpansion_apply]; simp [lagrangeBasis_node hconf hr _ τ]

/-- Every global Lagrange basis function on a conforming triangulation (`0 < r`) belongs to
`TaylorHood.lagrangeFESubmodule D (meshCells mesh) r`. -/
theorem lagrangeBasis_mem_lagrangeFESubmodule {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (τ : LagrangeNode mesh r) :
    lagrangeBasis mesh r τ ∈ TaylorHood.lagrangeFESubmodule D (meshCells mesh) r := by
  have hcont_sub : ∀ s : Finset (Affine.Triangle ℝ TaylorHood.Vec2), s ⊆ mesh →
      ContinuousOn (lagrangeBasis mesh r τ) (⋃ K ∈ s, K.closedInterior) := fun s hs ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert K t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((TaylorHood.continuous_of_mem_polyFunSubmodule
        (elemLagrangeBasis_mem_polyFunSubmodule K r τ.1)).continuousOn.congr
          (lagrangeBasis_eqOn_elem hconf hr τ (hs (Finset.mem_insert_self K t)))).union_of_isClosed
        (ih ((Finset.subset_insert K t).trans hs)) K.isCompact_closedInterior.isClosed
        (t.finite_toSet.isClosed_biUnion fun T _ ↦ T.isCompact_closedInterior.isClosed)
  exact ⟨by rw [← hconf.1]; exact hcont_sub mesh Subset.rfl,
    fun _ ⟨K, hK, hG⟩ ↦ hG ▸ ⟨elemLagrangeBasis K r τ.1,
      elemLagrangeBasis_mem_polyFunSubmodule K r τ.1, lagrangeBasis_eqOn_elem hconf hr τ hK⟩⟩

/-- Every `lagrangeExpansion mesh r c` on a conforming triangulation (`0 < r`) belongs to
`TaylorHood.lagrangeFESubmodule D (meshCells mesh) r`. -/
theorem lagrangeExpansion_mem_lagrangeFESubmodule {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) :
    lagrangeExpansion mesh r c ∈ TaylorHood.lagrangeFESubmodule D (meshCells mesh) r := by
  rw [show lagrangeExpansion mesh r c = ∑ τ, c τ • lagrangeBasis mesh r τ by ext; simp]
  exact Submodule.sum_mem _ fun τ _ ↦
    Submodule.smul_mem _ _ (lagrangeBasis_mem_lagrangeFESubmodule hconf hr τ)

/-- Global partition of unity `∑ τ, lagrangeBasis mesh r τ x = 1` on `meshDomain mesh`. -/
theorem sum_lagrangeBasis {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)} {r : ℕ}
    {x : TaylorHood.Vec2} (hx : x ∈ meshDomain mesh) :
    ∑ τ : LagrangeNode mesh r, lagrangeBasis mesh r τ x = 1 := by
  classical
  obtain ⟨K₀, hK₀, hx₀⟩ := mem_meshDomain_iff.mp hx
  let S := {K ∈ mesh | x ∈ K.closedInterior}
  have hcard_ne : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨K₀, Finset.mem_filter.mpr ⟨hK₀, hx₀⟩⟩).ne'
  have helem_sum : ∀ K ∈ S, ∑ τ : LagrangeNode mesh r, elemLagrangeBasis K r τ.1 x = 1 :=
    fun K hKS ↦ by
      have hKm : K ∈ mesh := (Finset.mem_filter.mp hKS).1
      simp only [elemLagrangeBasis]; rw [Finset.sum_comm]
      have hinner : ∀ α : MvPolynomial.PrincipalLattice 2 r,
          ∑ τ : LagrangeNode mesh r, (if K.principalNode α = τ.1 then (1 : ℝ) else 0) *
            refLagrangeBasis r α ((triChart K).symm x) =
            refLagrangeBasis r α ((triChart K).symm x) := fun α ↦ by
        simp [show ∀ τ : LagrangeNode mesh r, (K.principalNode α = τ.1) ↔
            (τ = localNode mesh r hKm α) from
          fun _ ↦ ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩]
      simp_rw [hinner]; exact sum_refLagrangeBasis r ((triChart K).symm x)
  change ∑ τ : LagrangeNode mesh r, (S.card : ℝ)⁻¹ * ∑ K ∈ S, elemLagrangeBasis K r τ.1 x = 1
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl helem_sum]
  simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hcard_ne]

/-- Every `P₁` global Lagrange basis function is nonnegative everywhere on `TaylorHood.Vec2`. -/
theorem lagrangeBasis_one_nonneg (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (τ : LagrangeNode mesh 1) (x : TaylorHood.Vec2) :
    0 ≤ lagrangeBasis mesh 1 τ x := by
  classical
  dsimp only [lagrangeBasis]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun K hKS ↦ ?_)
  obtain ⟨u, hu, rfl⟩ := triChart_image_closedInterior K ▸ (Finset.mem_filter.mp hKS).2
  dsimp only [elemLagrangeBasis]
  refine Finset.sum_nonneg fun α _ ↦ mul_nonneg (by split_ifs <;> norm_num) ?_
  simpa using refLagrangeBasis_one_nonneg α hu

end LagrangeBasisAndExpansion

/-! ### 3. Global Mass, Stiffness, and Weighted Mass Matrices and Quadratic Forms -/

section GlobalMatrices

/-- Global `L²` mass matrix on `meshDomain mesh`. -/
noncomputable def meshMassMatrix (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) :
    Matrix (LagrangeNode mesh r) (LagrangeNode mesh r) ℝ :=
  Matrix.of fun τ σ ↦ ∫ x in meshDomain mesh, lagrangeBasis mesh r τ x * lagrangeBasis mesh r σ x

theorem meshMassMatrix_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) :
    meshMassMatrix mesh r = Matrix.of fun τ σ ↦
      ∫ x in meshDomain mesh, lagrangeBasis mesh r τ x * lagrangeBasis mesh r σ x := by rfl

@[simp, grind =]
theorem meshMassMatrix_apply (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ)
    (τ σ : LagrangeNode mesh r) :
    meshMassMatrix mesh r τ σ =
      ∫ x in meshDomain mesh, lagrangeBasis mesh r τ x * lagrangeBasis mesh r σ x := by rfl

/-- `meshMassMatrix mesh r` is symmetric. -/
theorem isSymm_meshMassMatrix (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) :
    (meshMassMatrix mesh r).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [meshMassMatrix_apply, mul_comm]

/-- Global `H¹`-seminorm stiffness matrix on `meshDomain mesh`. -/
noncomputable def meshStiffnessMatrix (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) : Matrix (LagrangeNode mesh r) (LagrangeNode mesh r) ℝ :=
  Matrix.of fun τ σ ↦ ∫ x in meshDomain mesh,
    ⟪TaylorHood.grad2D (lagrangeBasis mesh r τ) x, TaylorHood.grad2D (lagrangeBasis mesh r σ) x⟫_ℝ

theorem meshStiffnessMatrix_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) :
    meshStiffnessMatrix mesh r = Matrix.of fun τ σ ↦ ∫ x in meshDomain mesh,
      ⟪TaylorHood.grad2D (lagrangeBasis mesh r τ) x,
        TaylorHood.grad2D (lagrangeBasis mesh r σ) x⟫_ℝ := by rfl

@[simp, grind =]
theorem meshStiffnessMatrix_apply (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ)
    (τ σ : LagrangeNode mesh r) :
    meshStiffnessMatrix mesh r τ σ = ∫ x in meshDomain mesh,
      ⟪TaylorHood.grad2D (lagrangeBasis mesh r τ) x,
        TaylorHood.grad2D (lagrangeBasis mesh r σ) x⟫_ℝ := by rfl

/-- `meshStiffnessMatrix mesh r` is symmetric. -/
theorem isSymm_meshStiffnessMatrix (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (r : ℕ) :
    (meshStiffnessMatrix mesh r).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [meshStiffnessMatrix_apply, real_inner_comm]

/-- Global `w`-weighted mass matrix on `meshDomain mesh`. -/
noncomputable def meshWeightedMassMatrix (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (w : TaylorHood.Vec2 → ℝ) : Matrix (LagrangeNode mesh r) (LagrangeNode mesh r) ℝ :=
  Matrix.of fun τ σ ↦
    ∫ x in meshDomain mesh, w x * lagrangeBasis mesh r τ x * lagrangeBasis mesh r σ x

theorem meshWeightedMassMatrix_def (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (w : TaylorHood.Vec2 → ℝ) :
    meshWeightedMassMatrix mesh r w = Matrix.of fun τ σ ↦
      ∫ x in meshDomain mesh, w x * lagrangeBasis mesh r τ x * lagrangeBasis mesh r σ x := by rfl

@[simp, grind =]
theorem meshWeightedMassMatrix_apply (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (w : TaylorHood.Vec2 → ℝ) (τ σ : LagrangeNode mesh r) :
    meshWeightedMassMatrix mesh r w τ σ =
      ∫ x in meshDomain mesh, w x * lagrangeBasis mesh r τ x * lagrangeBasis mesh r σ x := by rfl

/-- `meshWeightedMassMatrix mesh r w` is symmetric. -/
theorem isSymm_meshWeightedMassMatrix (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (w : TaylorHood.Vec2 → ℝ) : (meshWeightedMassMatrix mesh r w).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [meshWeightedMassMatrix_apply, mul_right_comm]

/-- Domain-integral bridge: when `closure D = meshDomain mesh` and `volume (closure D \ D) = 0`,
integrating over `D` equals integrating over `meshDomain mesh`. -/
theorem setIntegral_eq_setIntegral_meshDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)} (hcov : closure D = meshDomain mesh)
    (hnull : (volume : Measure TaylorHood.Vec2) (closure D \ D) = 0) (g : TaylorHood.Vec2 → E) :
    ∫ x in D, g x = ∫ x in meshDomain mesh, g x := by
  rw [← hcov]
  exact setIntegral_congr_set (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure],
    hnull⟩)

private lemma ae_eq_biUnion_interior (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) :
    (⋃ K ∈ mesh, interior K.closedInterior : Set TaylorHood.Vec2) =ᵐ[volume] meshDomain mesh := by
  let U : Set TaylorHood.Vec2 := ⋃ K ∈ mesh, interior K.closedInterior
  have hsub1 : U ⊆ meshDomain mesh := by
    rw [meshDomain_def]; exact Set.iUnion₂_mono fun _ _ ↦ interior_subset
  have hsub2 : meshDomain mesh \ U ⊆
      ⋃ K ∈ mesh, (K.closedInterior \ interior K.closedInterior) := fun x ⟨hxD, hxU⟩ ↦
    let ⟨K, hK, hxK⟩ := mem_meshDomain_iff.mp hxD
    Set.mem_iUnion₂.mpr ⟨K, hK, hxK, fun hxint ↦ hxU (Set.mem_iUnion₂.mpr ⟨K, hK, hxint⟩)⟩
  have hnull : (volume : Measure TaylorHood.Vec2)
      (⋃ K ∈ mesh, (K.closedInterior \ interior K.closedInterior)) = 0 :=
    (measure_biUnion_null_iff mesh.countable_toSet).mpr fun K _ ↦
      volume_closedInterior_diff_interior K
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty],
    measure_mono_null hsub2 hnull⟩

/-- Elementwise decomposition of `∫ x in meshDomain mesh, g x` over triangle interiors for any
conforming planar triangulation. -/
theorem setIntegral_meshDomain_eq_sum {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {g : TaylorHood.Vec2 → ℝ}
    (hg : ∀ K ∈ mesh, IntegrableOn g (interior K.closedInterior) volume) :
    ∫ x in meshDomain mesh, g x = ∑ K ∈ mesh, ∫ x in interior K.closedInterior, g x := by
  rw [← setIntegral_congr_set (ae_eq_biUnion_interior mesh),
    MeasureTheory.integral_biUnion_finset mesh (fun _ _ ↦ isOpen_interior.measurableSet)
      hconf.2.1 hg]

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure TaylorHood.Vec2}
    {f : ι → TaylorHood.Vec2 → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure TaylorHood.Vec2}
    {f : ι → TaylorHood.Vec2 → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_biUnion_finset {ι : Type*} (s : Finset ι)
    {t : ι → Set TaylorHood.Vec2} {f : TaylorHood.Vec2 → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn f (t i) volume) : IntegrableOn f (⋃ i ∈ s, t i) volume := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a u _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a u)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dotProduct_mulVec_eq_integral {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    {μ : Measure TaylorHood.Vec2} {B : I → I → TaylorHood.Vec2 → ℝ}
    (hM : ∀ i j, M i j = ∫ x, B i j x ∂μ) (hB : ∀ i j, Integrable (B i j) μ) (c : I → ℝ) :
    dotProduct c (M *ᵥ c) = ∫ x, (∑ i, ∑ j, c i * (c j * B i j x)) ∂μ := by
  let g : I → I → TaylorHood.Vec2 → ℝ := fun i j x ↦ c i * (c j * B i j x)
  have hg : ∀ i j, Integrable (g i j) μ := fun i j ↦ ((hB i j).const_mul (c j)).const_mul (c i)
  calc dotProduct c (M *ᵥ c)
      = ∑ i, ∑ j, ∫ x, g i j x ∂μ := by
        simp only [dotProduct, Matrix.mulVec, hM, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [g]; rw [integral_const_mul, integral_const_mul]; ring
    _ = ∑ i, ∫ x, (∑ j, g i j x) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ (integral_sum_finset Finset.univ fun j _ ↦ hg i j).symm
    _ = ∫ x, (∑ i, ∑ j, g i j x) ∂μ :=
        (integral_sum_finset Finset.univ fun i _ ↦
          integrable_sum_finset Finset.univ fun j _ ↦ hg i j).symm

/-- Local agreement `φ =ᶠ[nhds x] ψ` implies `TaylorHood.grad2D φ x = TaylorHood.grad2D ψ x`. -/
theorem grad2D_eq_of_eventuallyEq {φ ψ : TaylorHood.Vec2 → ℝ} {x : TaylorHood.Vec2}
    (h : φ =ᶠ[nhds x] ψ) : TaylorHood.grad2D φ x = TaylorHood.grad2D ψ x := by
  have hslice : ∀ i : Fin 2,
      (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) =ᶠ[nhds 0]
        fun s ↦ ψ (x + s • EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    let g : ℝ → TaylorHood.Vec2 := fun s ↦ x + s • EuclideanSpace.single i (1 : ℝ)
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have ht : Filter.Tendsto g (nhds 0) (nhds x) := by
      simpa [g] using (hg.continuousAt (x := 0)).tendsto
    exact h.comp_tendsto ht
  exact congrArg₂ TaylorHood.vec2 (hslice 0).deriv_eq (hslice 1).deriv_eq

private lemma inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule {r : ℕ}
    {p : TaylorHood.Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule TaylorHood.Vec2 r)
    (x v : TaylorHood.Vec2) : ⟪TaylorHood.grad2D p x, v⟫_ℝ = fderiv ℝ p x v := by
  have hdiff := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1
  have hpx : TaylorHood.partialX p x =
      fderiv ℝ p x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa using
        (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add x
    have hp0 : HasFDerivAt p (fderiv ℝ p x)
        (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simpa using (hdiff x).hasFDerivAt
    exact (hp0.comp_hasDerivAt 0 hγ).deriv
  have hpy : TaylorHood.partialY p x =
      fderiv ℝ p x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
      simpa using
        (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add x
    have hp0 : HasFDerivAt p (fderiv ℝ p x)
        (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      simpa using (hdiff x).hasFDerivAt
    exact (hp0.comp_hasDerivAt 0 hγ).deriv
  conv_rhs => rw [show v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
    v 1 • EuclideanSpace.single 1 (1 : ℝ) by ext j; fin_cases j <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, TaylorHood.inner_eq_coord_sum,
    TaylorHood.grad2D_zero, TaylorHood.grad2D_one, hpx, hpy]; ring

/-- For any polynomial `p ∈ Module.polyFunSubmodule TaylorHood.Vec2 r`, `TaylorHood.grad2D p`
is continuous on `TaylorHood.Vec2`. -/
theorem continuous_grad2D_of_mem_polyFunSubmodule {r : ℕ} {p : TaylorHood.Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule TaylorHood.Vec2 r) : Continuous (TaylorHood.grad2D p) := by
  have hcf := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).2
  rw [show TaylorHood.grad2D p = fun x ↦ TaylorHood.vec2
      (fderiv ℝ p x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (fderiv ℝ p x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) by
    ext x i; fin_cases i
    · have h0 := inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule hp x
        (EuclideanSpace.single (0 : Fin 2) 1)
      rw [TaylorHood.inner_eq_coord_sum] at h0; simpa using h0
    · have h1 := inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule hp x
        (EuclideanSpace.single (1 : Fin 2) 1)
      rw [TaylorHood.inner_eq_coord_sum] at h1; simpa using h1]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i <;> exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp hcf)

/-- For any polynomial `p ∈ Module.polyFunSubmodule TaylorHood.Vec2 r`,
`‖TaylorHood.grad2D p x‖ = ‖fderiv ℝ p x‖`. -/
theorem norm_grad2D_eq_norm_fderiv_of_mem_polyFunSubmodule {r : ℕ}
    {p : TaylorHood.Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule TaylorHood.Vec2 r)
    (x : TaylorHood.Vec2) : ‖TaylorHood.grad2D p x‖ = ‖fderiv ℝ p x‖ := by
  apply le_antisymm
  · have hsq : ‖TaylorHood.grad2D p x‖ ^ 2 ≤ ‖fderiv ℝ p x‖ * ‖TaylorHood.grad2D p x‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule hp]
      exact (le_abs_self _).trans (ContinuousLinearMap.le_opNorm (fderiv ℝ p x) _)
    by_cases hg : ‖TaylorHood.grad2D p x‖ = 0
    · rw [hg]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa [sq, mul_comm] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [Real.norm_eq_abs, ← inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule hp]
    exact abs_real_inner_le_norm _ _

/-- Linearity of `TaylorHood.grad2D` over finite linear combinations of polynomials in
`Module.polyFunSubmodule TaylorHood.Vec2 r`. -/
theorem grad2D_sum_of_mem_polyFunSubmodule {ι : Type*} [Fintype ι] {r : ℕ}
    (c : ι → ℝ) {q : ι → TaylorHood.Vec2 → ℝ}
    (hq : ∀ i, q i ∈ Module.polyFunSubmodule TaylorHood.Vec2 r) (x : TaylorHood.Vec2) :
    TaylorHood.grad2D (fun y ↦ ∑ i, c i * q i y) x = ∑ i, c i • TaylorHood.grad2D (q i) x := by
  have hmem : (fun y ↦ ∑ i, c i * q i y) ∈ Module.polyFunSubmodule TaylorHood.Vec2 r := by
    rw [show (fun y ↦ ∑ i, c i * q i y) = ∑ i, c i • q i by ext; simp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hq i)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hd : ∀ i, DifferentiableAt ℝ (q i) x :=
    fun i ↦ (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (hq i)).1 x
  rw [inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule hmem, sum_inner,
    fderiv_fun_sum fun i _ ↦ DifferentiableAt.const_mul (hd i) (c i)]
  simp only [FunLike.coe_sum, Finset.sum_apply, real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_const_mul (hd i), smul_apply, smul_eq_mul,
    inner_grad2D_eq_fderiv_of_mem_polyFunSubmodule (hq i)]

/-- **Weighted mass quadratic form identity**: on a conforming triangulation (`0 < r`) with
`ContinuousOn w (meshDomain mesh)`,
`c ⬝ᵥ (M_w *ᵥ c) = ∫ x in meshDomain mesh, w x * (lagrangeExpansion mesh r c x) ^ 2`. -/
theorem dotProduct_mulVec_meshWeightedMassMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    {w : TaylorHood.Vec2 → ℝ} (hw : ContinuousOn w (meshDomain mesh))
    (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshWeightedMassMatrix mesh r w *ᵥ c) =
      ∫ x in meshDomain mesh, w x * (lagrangeExpansion mesh r c x) ^ 2 := by
  have hcont : ∀ τ : LagrangeNode mesh r,
      ContinuousOn (lagrangeBasis mesh r τ) (meshDomain mesh) := fun τ ↦ by
    rw [meshDomain_eq_closure hconf]; exact (lagrangeBasis_mem_lagrangeFESubmodule hconf hr τ).1
  rw [dotProduct_mulVec_eq_integral (fun τ σ ↦ meshWeightedMassMatrix_apply mesh r w τ σ)
    (fun τ σ ↦ ((hw.mul (hcont τ)).mul (hcont σ)).integrableOn_compact (isCompact_meshDomain mesh))
    c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [lagrangeExpansion_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Mass quadratic form identity**: on a conforming triangulation (`0 < r`),
`c ⬝ᵥ (M *ᵥ c) = ∫ x in meshDomain mesh, (lagrangeExpansion mesh r c x) ^ 2`. -/
theorem dotProduct_mulVec_meshMassMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshMassMatrix mesh r *ᵥ c) =
      ∫ x in meshDomain mesh, (lagrangeExpansion mesh r c x) ^ 2 := by
  have heq : meshMassMatrix mesh r = meshWeightedMassMatrix mesh r (fun _ ↦ 1) := by ext; simp
  simpa only [heq, one_mul] using
    dotProduct_mulVec_meshWeightedMassMatrix hconf hr (continuousOn_const (c := (1 : ℝ))) c

/-- On the open interior `interior K.closedInterior` of every mesh triangle `K ∈ mesh`,
`TaylorHood.grad2D (lagrangeExpansion mesh r c)` expands as
`∑ τ, c τ • TaylorHood.grad2D (lagrangeBasis mesh r τ)`. -/
theorem grad2D_lagrangeExpansion_of_mem_interior {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh)
    {x : TaylorHood.Vec2} (hx : x ∈ interior K.closedInterior) :
    TaylorHood.grad2D (lagrangeExpansion mesh r c) x =
      ∑ τ : LagrangeNode mesh r, c τ • TaylorHood.grad2D (lagrangeBasis mesh r τ) x := by
  have hgrad_basis : ∀ τ : LagrangeNode mesh r,
      TaylorHood.grad2D (lagrangeBasis mesh r τ) x =
        TaylorHood.grad2D (elemLagrangeBasis K r τ.1) x := fun τ ↦
    grad2D_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy ↦ lagrangeBasis_eqOn_elem hconf hr τ hK (interior_subset hy))
  rw [lagrangeExpansion_def,
    grad2D_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy ↦ Finset.sum_congr rfl fun τ _ ↦ congrArg (c τ * ·)
        (lagrangeBasis_eqOn_elem hconf hr τ hK (interior_subset hy))),
    grad2D_sum_of_mem_polyFunSubmodule c
      (fun τ ↦ elemLagrangeBasis_mem_polyFunSubmodule K r τ.1) x]
  exact Finset.sum_congr rfl fun τ _ ↦ congrArg (c τ • ·) (hgrad_basis τ).symm

/-- For any function `f` continuous on `meshDomain mesh` and any nodes `τ, σ : LagrangeNode mesh r`
on a conforming triangulation (`0 < r`), `x ↦ ⟪∇ψ_τ(x), ∇ψ_σ(x)⟫_ℝ * f x` is integrable on
`meshDomain mesh` (and on `⋃ K ∈ mesh, interior K.closedInterior`). -/
theorem integrableOn_inner_grad2D_lagrangeBasis_mul {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (τ σ : LagrangeNode mesh r) {f : TaylorHood.Vec2 → ℝ}
    (hf : ContinuousOn f (meshDomain mesh)) :
    IntegrableOn
      (fun x ↦ ⟪TaylorHood.grad2D (lagrangeBasis mesh r τ) x,
        TaylorHood.grad2D (lagrangeBasis mesh r σ) x⟫_ℝ * f x)
      (meshDomain mesh) volume := by
  have hgrad_basis : ∀ K ∈ mesh, ∀ ν : LagrangeNode mesh r, ∀ x ∈ interior K.closedInterior,
      TaylorHood.grad2D (lagrangeBasis mesh r ν) x =
        TaylorHood.grad2D (elemLagrangeBasis K r ν.1) x := fun K hK ν x hx ↦
    grad2D_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy ↦ lagrangeBasis_eqOn_elem hconf hr ν hK (interior_subset hy))
  have hint_U : IntegrableOn
      (fun x ↦ ⟪TaylorHood.grad2D (lagrangeBasis mesh r τ) x,
        TaylorHood.grad2D (lagrangeBasis mesh r σ) x⟫_ℝ * f x)
      (⋃ K ∈ mesh, interior K.closedInterior) volume :=
    integrableOn_biUnion_finset mesh fun K hK ↦
      (((((continuous_grad2D_of_mem_polyFunSubmodule
        (elemLagrangeBasis_mem_polyFunSubmodule K r τ.1)).inner
        (continuous_grad2D_of_mem_polyFunSubmodule
          (elemLagrangeBasis_mem_polyFunSubmodule K r σ.1))).continuousOn.mul
        (hf.mono (Set.subset_biUnion_of_mem hK))).integrableOn_compact
        K.isCompact_closedInterior).mono_set interior_subset).congr_fun
        (fun x hx ↦ by rw [Pi.mul_apply, hgrad_basis K hK τ x hx, hgrad_basis K hK σ x hx])
        isOpen_interior.measurableSet
  exact hint_U.congr_set_ae (ae_eq_biUnion_interior mesh).symm

/-- **Stiffness quadratic form identity**: on a conforming triangulation (`0 < r`),
`c ⬝ᵥ (K *ᵥ c) = ∫ x in meshDomain mesh, ‖grad2D (lagrangeExpansion mesh r c) x‖ ^ 2`. -/
theorem dotProduct_mulVec_meshStiffnessMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshStiffnessMatrix mesh r *ᵥ c) =
      ∫ x in meshDomain mesh, ‖TaylorHood.grad2D (lagrangeExpansion mesh r c) x‖ ^ 2 := by
  let U : Set TaylorHood.Vec2 := ⋃ K ∈ mesh, interior K.closedInterior
  have hgrad_basis : ∀ K ∈ mesh, ∀ τ : LagrangeNode mesh r, ∀ x ∈ interior K.closedInterior,
      TaylorHood.grad2D (lagrangeBasis mesh r τ) x =
        TaylorHood.grad2D (elemLagrangeBasis K r τ.1) x := fun K hK τ x hx ↦
    grad2D_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy ↦ lagrangeBasis_eqOn_elem hconf hr τ hK (interior_subset hy))
  have hgrad_exp : ∀ K ∈ mesh, ∀ x ∈ interior K.closedInterior,
      TaylorHood.grad2D (lagrangeExpansion mesh r c) x =
        ∑ τ : LagrangeNode mesh r, c τ • TaylorHood.grad2D (lagrangeBasis mesh r τ) x :=
    fun K hK x hx ↦ grad2D_lagrangeExpansion_of_mem_interior hconf hr c hK hx
  have hint_U : ∀ τ σ : LagrangeNode mesh r,
      IntegrableOn (fun x ↦ ⟪TaylorHood.grad2D (lagrangeBasis mesh r τ) x,
        TaylorHood.grad2D (lagrangeBasis mesh r σ) x⟫_ℝ) U volume := fun τ σ ↦
    integrableOn_biUnion_finset mesh fun K hK ↦
      ((((continuous_grad2D_of_mem_polyFunSubmodule
        (elemLagrangeBasis_mem_polyFunSubmodule K r τ.1)).inner
        (continuous_grad2D_of_mem_polyFunSubmodule
          (elemLagrangeBasis_mem_polyFunSubmodule K r σ.1))).continuousOn.integrableOn_compact
        K.isCompact_closedInterior).mono_set interior_subset).congr_fun
        (fun x hx ↦ by rw [hgrad_basis K hK τ x hx, hgrad_basis K hK σ x hx])
        isOpen_interior.measurableSet
  rw [dotProduct_mulVec_eq_integral (fun τ σ ↦ by
      rw [meshStiffnessMatrix_apply, setIntegral_congr_set (ae_eq_biUnion_interior mesh)]) hint_U c,
    ← setIntegral_congr_set (ae_eq_biUnion_interior mesh)]
  refine setIntegral_congr_fun
    (mesh.measurableSet_biUnion fun _ _ ↦ isOpen_interior.measurableSet) fun x hx ↦ ?_
  obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hx
  rw [hgrad_exp K hK x hxK, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]

end GlobalMatrices


end FiniteElement

end
