module

public import PaperLib.Geometry.DiscreteDifferential.DiscreteExterior.CochainHodgeLaplacian
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cotangent Dirichlet Energy, Discrete Harmonic Minimizers, and P1/CR Gradient Equivalence

Variational theory of the Pinkall--Polthier cotangent Dirichlet energy on embedded non-obtuse
triangulated surfaces `(K, emb)`, plus single-triangle `P1` and Crouzeix--Raviart medial-triangle
gradient energy equivalences on general Euclidean affine spaces (`NormedAddTorsor V P`).

## Main declarations

- `cotanDirichletEnergy`, `cotanDirichletBilin`, `cotanDirichletEnergy_nonneg`,
  `cotanDirichletBilin_eq_sum_dualVol_mul_neg_decScalarLaplacian`,
  `cotanDirichletEnergy_eq_hodgeInner`, `cotanDirichletBilin_eq_hodgeInner`: energy, polarized
  form, scalar Laplacian pairing, and DEC Hodge inner-product agreement.
- `ZeroBoundarySubmodule`, `IsDirichletMinimizer`, `IsDiscreteHarmonicOn`,
  `cotanDirichlet_eulerLagrange_iff`, `exists_cotanDirichlet_harmonicMinimizer`,
  `unique_cotanDirichlet_minimizer_of_reachable`, `unique_cotanDirichlet_minimizer_of_connected`:
  Euler--Lagrange equivalence, `Submodule.starProjection` existence, and reachability uniqueness.
- `triangleCotanEnergy`, `triangleAffGrad`, `inner_triangleAffGrad_vsub`, `triangleAffGrad_unique`,
  `volume_mul_norm_sq_triangleAffGrad_eq_triangleCotanEnergy`,
  `sum_volume_mul_norm_sq_triangleAffGrad_eq_cotanDirichletEnergy`, `triangleAffGrad_medial`,
  `volume_mul_norm_sq_triangleAffGrad_medial`, `triangleAffGrad_faceOppositeCentroid_of_nodalAvg`,
  `medial_grad_of_nodalAvg`, `medial_energy_of_nodalAvg`: barycentric-gradient `P1` and
  Crouzeix--Raviart medial gradient energy equivalences.
- `discreteCotanDirichlet_harmonicMinimizer`: bundled discrete cotangent Dirichlet theorem.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace EuclideanGeometry
  PaperLib.AbstractSimplicialComplex

namespace PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds

open PaperLib.Geometry.PoissonDiscreteDiff
open PaperLib.Affine.Simplex (IsNonObtuseTriangle isNonObtuseTriangle_iff
  isNonObtuseTriangle_reindex circumcentricDualHalfEdge circumcentricDualHalfEdge_reindex
  circumcentricDualHalfEdge_eq_half_dist_mul_cot circumcentricDualHalfEdge_nonneg
  circumcentricKiteArea circumcentricKiteArea_def circumcentricKiteArea_nonneg)
open PaperLib.AbstractSimplicialComplex (extDeriv extDeriv_zero_apply vertexCochainEquiv
  vertexCochainEquiv_apply_vertex vertex_bijective HodgeVolumes)
open PaperLib.EuclideanGeometry (equilateralTriangle2D equilateralTriangle2D_isAcuteTriangle
  equilateralTriangle2D_equilateral equilateralTriangle2D_circumcentricDualHalfEdge)

private lemma cot_nonneg_of_nonObtuse {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {t : Affine.Triangle ℝ P} (ht : IsNonObtuseTriangle t) {i j : Fin 3} (hij : i ≠ j) :
    0 ≤ Real.cot (∠ (t.points i) (t.points (0 - i - j)) (t.points j)) := by
  obtain ⟨hik, hjk⟩ := fin_three_ne_of_sub hij
  have hge := EuclideanGeometry.angle_nonneg (t.points i) (t.points (0 - i - j)) (t.points j)
  have hle := (isNonObtuseTriangle_iff t).mp ht i j (0 - i - j) hij hik hjk
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [Real.pi_pos]))

/-! ### 1. Cotangent Dirichlet energy, polarized bilinear form, and DEC Hodge equivalence -/

section CotanDirichletEnergy

variable {ι P : Type*} [Fintype ι] [LinearOrder ι]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Pinkall--Polthier cotangent Dirichlet energy on an embedded triangulated complex `(K, emb)`. -/
noncomputable def cotanDirichletEnergy (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (f : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ t : K.RealizationCell 2, ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
    (1 / 2) * Real.cot (∠ ((triangleOfCell K emb hInd t).points i)
      ((triangleOfCell K emb hInd t).points (0 - i - j))
      ((triangleOfCell K emb hInd t).points j)) *
      (f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) ^ 2 else 0

/-- Definitional equation for `cotanDirichletEnergy`. -/
theorem cotanDirichletEnergy_def (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f : ι → ℝ) :
    cotanDirichletEnergy K emb hInd f =
      (1 / 2) * ∑ t : K.RealizationCell 2, ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
        (1 / 2) * Real.cot (∠ (emb (t.vertexEmbedding i))
          (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) *
          (f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) ^ 2 else 0 := by rfl

/-- Polarized cotangent Dirichlet symmetric bilinear form on vertex scalar fields. -/
noncomputable def cotanDirichletBilin (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (f g : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ t : K.RealizationCell 2, ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
    (1 / 2) * Real.cot (∠ ((triangleOfCell K emb hInd t).points i)
      ((triangleOfCell K emb hInd t).points (0 - i - j))
      ((triangleOfCell K emb hInd t).points j)) *
      ((f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) *
        (g (t.vertexEmbedding j) - g (t.vertexEmbedding i))) else 0

/-- Definitional equation for `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_def (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f g : ι → ℝ) :
    cotanDirichletBilin K emb hInd f g =
      (1 / 2) * ∑ t : K.RealizationCell 2, ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
        (1 / 2) * Real.cot (∠ (emb (t.vertexEmbedding i))
          (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) *
          ((f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) *
            (g (t.vertexEmbedding j) - g (t.vertexEmbedding i))) else 0 := by rfl

/-- Evaluating `cotanDirichletBilin` on `(f, f)` recovers `cotanDirichletEnergy`. -/
@[simp, grind =]
theorem cotanDirichletBilin_self (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f : ι → ℝ) :
    cotanDirichletBilin K emb hInd f f = cotanDirichletEnergy K emb hInd f := by
  simp only [cotanDirichletBilin_def, cotanDirichletEnergy_def, sq]

/-- Symmetry of `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_comm (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f g : ι → ℝ) :
    cotanDirichletBilin K emb hInd f g = cotanDirichletBilin K emb hInd g f := by
  simp only [cotanDirichletBilin_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Left additivity of `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_add_left (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f₁ f₂ g : ι → ℝ) :
    cotanDirichletBilin K emb hInd (f₁ + f₂) g =
      cotanDirichletBilin K emb hInd f₁ g + cotanDirichletBilin K emb hInd f₂ g := by
  rw [cotanDirichletBilin_def, cotanDirichletBilin_def, cotanDirichletBilin_def, ← mul_add]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> [simp only [Pi.add_apply]; skip] <;> ring

/-- Right additivity of `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_add_right (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f g₁ g₂ : ι → ℝ) :
    cotanDirichletBilin K emb hInd f (g₁ + g₂) =
      cotanDirichletBilin K emb hInd f g₁ + cotanDirichletBilin K emb hInd f g₂ := by
  rw [cotanDirichletBilin_comm, cotanDirichletBilin_add_left,
    cotanDirichletBilin_comm K emb hInd g₁ f, cotanDirichletBilin_comm K emb hInd g₂ f]

/-- Left homogeneity of `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_smul_left (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (c : ℝ) (f g : ι → ℝ) :
    cotanDirichletBilin K emb hInd (c • f) g = c * cotanDirichletBilin K emb hInd f g := by
  simp only [cotanDirichletBilin_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Right homogeneity of `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_smul_right (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (c : ℝ) (f g : ι → ℝ) :
    cotanDirichletBilin K emb hInd f (c • g) = c * cotanDirichletBilin K emb hInd f g := by
  rw [cotanDirichletBilin_comm, cotanDirichletBilin_smul_left, cotanDirichletBilin_comm]

/-- Left subtraction of `cotanDirichletBilin`. -/
theorem cotanDirichletBilin_sub_left (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f₁ f₂ g : ι → ℝ) :
    cotanDirichletBilin K emb hInd (f₁ - f₂) g =
      cotanDirichletBilin K emb hInd f₁ g - cotanDirichletBilin K emb hInd f₂ g := by
  rw [sub_eq_add_neg, cotanDirichletBilin_add_left,
    show -f₂ = (-1 : ℝ) • f₂ by ext x; simp, cotanDirichletBilin_smul_left]; ring

/-- Quadratic expansion `E(f + c • g) = E(f) + 2 c B(f, g) + c² E(g)`. -/
theorem cotanDirichletEnergy_add_smul (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f g : ι → ℝ) (c : ℝ) :
    cotanDirichletEnergy K emb hInd (f + c • g) =
      cotanDirichletEnergy K emb hInd f + 2 * c * cotanDirichletBilin K emb hInd f g +
        c ^ 2 * cotanDirichletEnergy K emb hInd g := by
  rw [← cotanDirichletBilin_self, cotanDirichletBilin_add_left, cotanDirichletBilin_add_right,
    cotanDirichletBilin_add_right, cotanDirichletBilin_smul_left, cotanDirichletBilin_smul_right,
    cotanDirichletBilin_smul_right, cotanDirichletBilin_smul_left,
    cotanDirichletBilin_comm K emb hInd g f, cotanDirichletBilin_self, cotanDirichletBilin_self]
  ring

/-- Nonnegativity of `cotanDirichletEnergy` on any non-obtuse triangulated complex. -/
theorem cotanDirichletEnergy_nonneg (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t)) (f : ι → ℝ) :
    0 ≤ cotanDirichletEnergy K emb hInd f := by
  rw [cotanDirichletEnergy_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs with hij
  · exact mul_nonneg (mul_nonneg (by norm_num) (cot_nonneg_of_nonObtuse (hNonObtuse t) hij))
      (sq_nonneg _)
  · exact le_rfl

private lemma sum_dualVol_mul_neg_decScalarLaplacian_symm (K : AbstractSimplicialComplex ι)
    (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hDualPos : ∀ v : ι, 0 < (cotangentHodgeVolumes K emb hInd).dualVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v)) (f g : ι → ℝ) :
    ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        g v * (- (cotangentHodgeVolumes K emb hInd).decScalarLaplacian f v) =
      ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        f v * (- (cotangentHodgeVolumes K emb hInd).decScalarLaplacian g v) := by
  set vol := cotangentHodgeVolumes K emb hInd
  have h2sum : ∀ a b : ι → ℝ,
      2 * (∑ v : ι, vol.dualVol 0 (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        b v * (- vol.decScalarLaplacian a v)) =
      ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (a w - a v) * (b w - b v) := fun a b ↦ by
    have hterm : ∀ v : ι, vol.dualVol 0 (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        b v * (- vol.decScalarLaplacian a v) =
        ∑ w : ι, vol.edgeConductance v w * (- b v * (a w - a v)) := fun v ↦ by
      rw [show vol.dualVol 0 (AbstractSimplicialComplex.RealizationCell.vertex K v) * b v *
          (- vol.decScalarLaplacian a v) = (- b v) * (vol.dualVol 0
          (AbstractSimplicialComplex.RealizationCell.vertex K v) * vol.decScalarLaplacian a v) by
        ring, vol.decScalarLaplacian_apply (cotangentHodgeVolumes_primalVol_zero K emb hInd) a v,
        mul_inv_cancel_left₀ (hDualPos v).ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    simp_rw [hterm]
    set S : ℝ := ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (- b v * (a w - a v))
    have hS : S = ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (b w * (a w - a v)) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by
        rw [vol.edgeConductance_comm v w]; ring)
    have h2 : S + S = ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (a w - a v) * (b w - b v) := by
      conv_lhs => rhs; rw [hS]
      simp only [S, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    linarith
  have hfg := h2sum f g; have hgf := h2sum g f
  have hcomm : (∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (f w - f v) * (g w - g v)) =
      ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (g w - g v) * (f w - f v) :=
    Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  linarith

/-- Exact pairing identity between `cotanDirichletBilin` and the DEC scalar cotangent Laplacian. -/
theorem cotanDirichletBilin_eq_sum_dualVol_mul_neg_decScalarLaplacian
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hDualPos : ∀ v : ι, 0 < (cotangentHodgeVolumes K emb hInd).dualVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v)) (f g : ι → ℝ) :
    cotanDirichletBilin K emb hInd f g =
      ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        g v * (- (cotangentHodgeVolumes K emb hInd).decScalarLaplacian f v) := by
  set vol := cotangentHodgeVolumes K emb hInd
  let L : (ι → ℝ) → (ι → ℝ) → ℝ := fun a b ↦
    ∑ v : ι, vol.dualVol 0 (AbstractSimplicialComplex.RealizationCell.vertex K v) *
      b v * (- vol.decScalarLaplacian a v)
  have hdiag : ∀ h : ι → ℝ, L h h = cotanDirichletEnergy K emb hInd h := fun h ↦
    pinkallPolthier_cotangent_dirichletEnergy K emb hInd hNonObtuse hDualPos h
  have hadd_fg : L (f + g) (f + g) = L f f + L f g + L g f + L g g := by
    simp only [L, map_add, Pi.add_apply, neg_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hsymm : L g f = L f g :=
    (sum_dualVol_mul_neg_decScalarLaplacian_symm K emb hInd hDualPos f g).symm
  have hQ := cotanDirichletEnergy_add_smul K emb hInd f g 1
  simp only [one_smul, mul_one, one_pow, one_mul] at hQ
  rw [← hdiag (f + g), ← hdiag f, ← hdiag g, hadd_fg, hsymm] at hQ
  change cotanDirichletBilin K emb hInd f g = L f g; linarith

/-- Diagonal scalar Laplacian energy identity for `cotanDirichletEnergy`. -/
theorem cotanDirichletEnergy_eq_sum_dualVol_mul_neg_decScalarLaplacian
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hDualPos : ∀ v : ι, 0 < (cotangentHodgeVolumes K emb hInd).dualVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v)) (f : ι → ℝ) :
    cotanDirichletEnergy K emb hInd f =
      ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        f v * (- (cotangentHodgeVolumes K emb hInd).decScalarLaplacian f v) :=
  (pinkallPolthier_cotangent_dirichletEnergy K emb hInd hNonObtuse hDualPos f).symm

private lemma hodgeInner_zero_eq_sum_dualVol_mul_neg_decScalarLaplacian
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f g : ι → ℝ) :
    (cotangentHodgeVolumes K emb hInd).hodgeInner 0 (vertexCochainEquiv K ℝ g)
        ((cotangentHodgeVolumes K emb hInd).decHodgeLaplacian 0 (vertexCochainEquiv K ℝ f)) =
      ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        g v * (- (cotangentHodgeVolumes K emb hInd).decScalarLaplacian f v) := by
  set vol := cotangentHodgeVolumes K emb hInd
  rw [HodgeVolumes.hodgeInner_def]; symm
  refine Fintype.sum_bijective (AbstractSimplicialComplex.RealizationCell.vertex K)
    (vertex_bijective K) _ _ fun v ↦ ?_
  rw [HodgeVolumes.hodgeRatio_apply,
    cotangentHodgeVolumes_primalVol_zero, div_one, vertexCochainEquiv_apply_vertex,
    vol.decScalarLaplacian_eq_neg_decHodgeLaplacian f v, neg_neg]

/-- Exact equality between `cotanDirichletEnergy` and `C.volumes.hodgeInner 1 (d₀ f) (d₀ f)`. -/
theorem cotanDirichletEnergy_eq_hodgeInner (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive) (f : ι → ℝ) :
    let C : DiscreteExteriorComplex ι := ⟨K, cotangentHodgeVolumes K emb hInd, hPos⟩
    cotanDirichletEnergy K emb hInd f =
      C.volumes.hodgeInner 1 (extDeriv K ℝ 0 (vertexCochainEquiv K ℝ f))
        (extDeriv K ℝ 0 (vertexCochainEquiv K ℝ f)) := by
  intro C
  rw [cotanDirichletEnergy_eq_sum_dualVol_mul_neg_decScalarLaplacian K emb hInd hNonObtuse
      (fun v ↦ hPos.dualVol_pos 0 _), ← hodgeInner_zero_eq_sum_dualVol_mul_neg_decScalarLaplacian]
  exact hPos.isAdmissible.hodgeInner_decHodgeLaplacian_zero_eq
    (vertexCochainEquiv K ℝ f) (vertexCochainEquiv K ℝ f)

/-- Exact equality between `cotanDirichletBilin` and `C.volumes.hodgeInner 1 (d₀ f) (d₀ g)`. -/
theorem cotanDirichletBilin_eq_hodgeInner (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive) (f g : ι → ℝ) :
    let C : DiscreteExteriorComplex ι := ⟨K, cotangentHodgeVolumes K emb hInd, hPos⟩
    cotanDirichletBilin K emb hInd f g =
      C.volumes.hodgeInner 1 (extDeriv K ℝ 0 (vertexCochainEquiv K ℝ f))
        (extDeriv K ℝ 0 (vertexCochainEquiv K ℝ g)) := by
  intro C
  rw [cotanDirichletBilin_eq_sum_dualVol_mul_neg_decScalarLaplacian K emb hInd hNonObtuse
      (fun v ↦ hPos.dualVol_pos 0 _), ← hodgeInner_zero_eq_sum_dualVol_mul_neg_decScalarLaplacian,
    hPos.isAdmissible.hodgeInner_decHodgeLaplacian_zero_eq,
    HodgeVolumes.hodgeInner_comm]

end CotanDirichletEnergy

/-! ### 2. Discrete Dirichlet boundary problem, Euler--Lagrange, existence, and uniqueness -/

section DirichletBoundaryProblem

/-- Submodule of vertex scalar fields vanishing on a prescribed Dirichlet boundary set `B`. -/
def ZeroBoundarySubmodule (ι : Type*) (B : Set ι) : Submodule ℝ (ι → ℝ) where
  carrier := {η | ∀ v ∈ B, η v = 0}
  add_mem' h₁ h₂ v hv := by simp [h₁ v hv, h₂ v hv]
  zero_mem' _ _ := rfl
  smul_mem' c _ h v hv := by simp [h v hv]

/-- Definitional equation for `ZeroBoundarySubmodule`. -/
theorem ZeroBoundarySubmodule_def (ι : Type*) (B : Set ι) :
    (ZeroBoundarySubmodule ι B : Set (ι → ℝ)) = {η | ∀ v ∈ B, η v = 0} := by rfl

/-- Membership characterization for `ZeroBoundarySubmodule`. -/
@[grind =]
theorem mem_zeroBoundarySubmodule_iff {ι : Type*} {B : Set ι} {η : ι → ℝ} :
    η ∈ ZeroBoundarySubmodule ι B ↔ ∀ v ∈ B, η v = 0 := by rfl

variable {ι P : Type*} [Fintype ι] [LinearOrder ι]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Predicate asserting `u` minimizes `cotanDirichletEnergy` among fields agreeing with `g` on
`B`. -/
def IsDirichletMinimizer (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (B : Set ι) (g u : ι → ℝ) : Prop :=
  (∀ b ∈ B, u b = g b) ∧
    ∀ v : ι → ℝ, (∀ b ∈ B, v b = g b) →
      cotanDirichletEnergy K emb hInd u ≤ cotanDirichletEnergy K emb hInd v

/-- Definitional equation for `IsDirichletMinimizer`. -/
theorem isDirichletMinimizer_def (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (B : Set ι) (g u : ι → ℝ) :
    IsDirichletMinimizer K emb hInd B g u =
      ((∀ b ∈ B, u b = g b) ∧
        ∀ v : ι → ℝ, (∀ b ∈ B, v b = g b) →
          cotanDirichletEnergy K emb hInd u ≤ cotanDirichletEnergy K emb hInd v) := by rfl

/-- Unfolding characterization of `IsDirichletMinimizer`. -/
@[grind =]
theorem isDirichletMinimizer_iff (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (B : Set ι) (g u : ι → ℝ) :
    IsDirichletMinimizer K emb hInd B g u ↔
      (∀ b ∈ B, u b = g b) ∧
        ∀ v : ι → ℝ, (∀ b ∈ B, v b = g b) →
          cotanDirichletEnergy K emb hInd u ≤ cotanDirichletEnergy K emb hInd v := by rfl

/-- Predicate asserting `u` is discrete cotangent-harmonic on the interior `Bᶜ`. -/
def IsDiscreteHarmonicOn (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (B : Set ι) (u : ι → ℝ) : Prop :=
  ∀ v ∉ B, (cotangentHodgeVolumes K emb hInd).decScalarLaplacian u v = 0

/-- Definitional equation for `IsDiscreteHarmonicOn`. -/
theorem isDiscreteHarmonicOn_def (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (B : Set ι) (u : ι → ℝ) :
    IsDiscreteHarmonicOn K emb hInd B u =
      (∀ v ∉ B, (cotangentHodgeVolumes K emb hInd).decScalarLaplacian u v = 0) := by rfl

/-- Unfolding characterization of `IsDiscreteHarmonicOn`. -/
@[grind =]
theorem isDiscreteHarmonicOn_iff (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (B : Set ι) (u : ι → ℝ) :
    IsDiscreteHarmonicOn K emb hInd B u ↔
      ∀ v ∉ B, (cotangentHodgeVolumes K emb hInd).decScalarLaplacian u v = 0 := by rfl

/-- **Variational / Euler--Lagrange Equivalence**: on a non-obtuse triangulated complex with
positive dual vertex areas, for `u` matching `g` on `B`, minimizing `cotanDirichletEnergy`,
`B(u, η) = 0` for all `η ∈ ZeroBoundarySubmodule ι B`, and `Δ u = 0` on `Bᶜ` are equivalent. -/
theorem cotanDirichlet_eulerLagrange_iff (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hDualPos : ∀ v : ι, 0 < (cotangentHodgeVolumes K emb hInd).dualVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v))
    (B : Set ι) (g u : ι → ℝ) (huB : ∀ b ∈ B, u b = g b) :
    ((∀ v : ι → ℝ, (∀ b ∈ B, v b = g b) →
        cotanDirichletEnergy K emb hInd u ≤ cotanDirichletEnergy K emb hInd v) ↔
      (∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0)) ∧
    ((∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0) ↔
      (∀ v ∉ B, (cotangentHodgeVolumes K emb hInd).decScalarLaplacian u v = 0)) := by
  classical
  refine ⟨⟨fun hmin η hη ↦ ?_, fun horth v hvB ↦ ?_⟩,
    ⟨fun horth v hvB ↦ ?_, fun hharm η hη ↦ ?_⟩⟩
  · set b := cotanDirichletBilin K emb hInd u η
    set e := cotanDirichletEnergy K emb hInd η
    have he_nonneg : 0 ≤ e := cotanDirichletEnergy_nonneg K emb hInd hNonObtuse η
    set M : ℝ := e + 1; have hM_pos : 0 < M := by linarith
    set t : ℝ := -b / M
    have hle := hmin (u + t • η) fun x hx ↦ by
      simp [huB x hx, (mem_zeroBoundarySubmodule_iff.mp hη) x hx]
    rw [cotanDirichletEnergy_add_smul] at hle
    have hnum : 2 * t * b + t ^ 2 * e = b ^ 2 * (e - 2 * M) / M ^ 2 := by
      dsimp only [t]; field_simp [hM_pos.ne']; ring
    have hprod_nn : 0 ≤ b ^ 2 * (e - 2 * M) := by
      have hm := mul_nonneg (hnum ▸ show 0 ≤ 2 * t * b + t ^ 2 * e by linarith) (sq_nonneg M)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hM_pos.ne')] at hm
    have hb_sq : b ^ 2 ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact absurd (mul_neg_of_pos_of_neg hgt (by dsimp only [M]; linarith)) (not_lt_of_ge hprod_nn)
    exact sq_eq_zero_iff.mp (le_antisymm hb_sq (sq_nonneg b))
  · have hη : v - u ∈ ZeroBoundarySubmodule ι B := by
      rw [mem_zeroBoundarySubmodule_iff]; intro b hb; simp [hvB b hb, huB b hb]
    rw [show v = u + (1 : ℝ) • (v - u) by ext x; simp, cotanDirichletEnergy_add_smul,
      horth (v - u) hη]
    linarith [cotanDirichletEnergy_nonneg K emb hInd hNonObtuse (v - u)]
  · let η : ι → ℝ := Pi.single v (1 : ℝ)
    have hη : η ∈ ZeroBoundarySubmodule ι B := by
      rw [mem_zeroBoundarySubmodule_iff]; intro b hb
      simp [η, show b ≠ v from fun h ↦ hvB (h ▸ hb)]
    have h0 := horth η hη
    rw [cotanDirichletBilin_eq_sum_dualVol_mul_neg_decScalarLaplacian
      K emb hInd hNonObtuse hDualPos u η,
      Finset.sum_eq_single v (fun w _ hwv ↦ by simp [η, hwv])
        (fun hm ↦ absurd (Finset.mem_univ v) hm)] at h0
    simp only [η, Pi.single_eq_same, mul_one] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (hDualPos v).ne']
  · rw [cotanDirichletBilin_eq_sum_dualVol_mul_neg_decScalarLaplacian
      K emb hInd hNonObtuse hDualPos u η]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hvB : v ∈ B
    · simp [(mem_zeroBoundarySubmodule_iff.mp hη) v hvB]
    · simp [hharm v hvB]

/-- **Existence of Discrete Harmonic Dirichlet Minimizer** via `Submodule.starProjection` in
`HodgeCochainSpace C 1`. -/
theorem exists_cotanDirichlet_harmonicMinimizer (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive)
    (B : Set ι) (g : ι → ℝ) :
    ∃ u : ι → ℝ,
      IsDirichletMinimizer K emb hInd B g u ∧
      IsDiscreteHarmonicOn K emb hInd B u ∧
      (∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0) := by
  let C : DiscreteExteriorComplex ι := ⟨K, cotangentHodgeVolumes K emb hInd, hPos⟩
  let T : (ι → ℝ) →ₗ[ℝ] HodgeCochainSpace C 1 :=
    (HodgeCochainSpace.dOp C 0).comp
      ((HodgeCochainSpace.linearEquiv C 0).symm.toLinearMap.comp
        (vertexCochainEquiv K ℝ).toLinearMap)
  let W : Submodule ℝ (HodgeCochainSpace C 1) := Submodule.map T (ZeroBoundarySubmodule ι B)
  have hp_mem : W.starProjection (T g) ∈ W := by
    rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _
  obtain ⟨η₀, hη₀_mem, hTη₀⟩ := Submodule.mem_map.mp hp_mem
  let u : ι → ℝ := g - η₀
  have huB : ∀ b ∈ B, u b = g b := fun b hb ↦ by
    simp [u, (mem_zeroBoundarySubmodule_iff.mp hη₀_mem) b hb]
  have horth : ∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0 := by
    intro η hη
    have hTu_mem : T u ∈ Wᗮ := by
      rw [show T u = T g - W.starProjection (T g) by rw [show u = g - η₀ from rfl, map_sub, hTη₀]]
      exact Submodule.sub_starProjection_mem_orthogonal (T g)
    have hinner : ⟪T u, T η⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W (T u)).mp hTu_mem (T η) (Submodule.mem_map_of_mem hη)
    have hT_eq : ∀ f : ι → ℝ, (T f).toCochain = extDeriv K ℝ 0 (vertexCochainEquiv K ℝ f) :=
      fun _ ↦ rfl
    rw [cotanDirichletBilin_eq_hodgeInner K emb hInd hNonObtuse hPos u η]
    simpa only [HodgeCochainSpace.inner_def, hT_eq] using hinner
  have hDualPos : ∀ v : ι, 0 < (cotangentHodgeVolumes K emb hInd).dualVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v) :=
    fun v ↦ hPos.dualVol_pos 0 (AbstractSimplicialComplex.RealizationCell.vertex K v)
  have hEL := cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse hDualPos B g u huB
  exact ⟨u, ⟨huB, hEL.1.mpr horth⟩, hEL.2.mp horth, horth⟩

/-- **Uniqueness under Boundary Reachability**: if every vertex is reachable in `K.oneSkeleton`
from some vertex of `B`, then the discrete Dirichlet minimizer is unique. -/
theorem unique_cotanDirichlet_minimizer_of_reachable (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive)
    (B : Set ι) (g : ι → ℝ)
    (hReach : ∀ v : ι, ∃ b ∈ B, K.oneSkeleton.Reachable v b) :
    ∃! u : ι → ℝ, IsDirichletMinimizer K emb hInd B g u := by
  obtain ⟨u, hu, _, _⟩ :=
    exists_cotanDirichlet_harmonicMinimizer K emb hInd hNonObtuse hPos B g
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  have hu_orth := (cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse
    (fun x ↦ hPos.dualVol_pos 0 _) B g u hu.1).1.mp hu.2
  have hv_orth := (cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse
    (fun x ↦ hPos.dualVol_pos 0 _) B g v hv.1).1.mp hv.2
  let w : ι → ℝ := v - u
  have hw_mem : w ∈ ZeroBoundarySubmodule ι B := by
    rw [mem_zeroBoundarySubmodule_iff]; intro b hb; simp [w, hv.1 b hb, hu.1 b hb]
  have hw_energy : cotanDirichletEnergy K emb hInd w = 0 := by
    rw [← cotanDirichletBilin_self, show w = v - u from rfl,
      cotanDirichletBilin_sub_left, hv_orth w hw_mem, hu_orth w hw_mem, sub_zero]
  let C : DiscreteExteriorComplex ι := ⟨K, cotangentHodgeVolumes K emb hInd, hPos⟩
  rw [cotanDirichletEnergy_eq_hodgeInner K emb hInd hNonObtuse hPos w,
    HodgeVolumes.hodgeInner_def] at hw_energy
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e (_ : e ∈ Finset.univ) ↦ by
    have hr := (hPos.hodgeRatio_pos 1 e).le
    have _hsq := mul_self_nonneg (extDeriv K ℝ 0 (vertexCochainEquiv K ℝ w) e); nlinarith).mp
      hw_energy
  have hadj_eq : ∀ {x y : ι}, K.oneSkeleton.Adj x y → w x = w y := by
    intro x y hadj
    let e : K.RealizationCell 1 := HodgeVolumes.edgeCellOfAdj hadj
    have he0 := hall_zero e (Finset.mem_univ e)
    have hd0 : extDeriv K ℝ 0 (vertexCochainEquiv K ℝ w) e = 0 := mul_self_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : C.volumes.hodgeRatio 1 e * (extDeriv K ℝ 0
        (vertexCochainEquiv K ℝ w) e * extDeriv K ℝ 0 (vertexCochainEquiv K ℝ w) e) =
          0)).resolve_left (hPos.hodgeRatio_pos 1 e).ne')
    rw [extDeriv_zero_apply, vertexCochainEquiv_apply_vertex,
      vertexCochainEquiv_apply_vertex] at hd0
    have hweq : w (e.vertexEmbedding 1) = w (e.vertexEmbedding 0) := sub_eq_zero.mp hd0
    have he_set : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) = {x, y} := by
      refine (Eq.trans ?_ (HodgeVolumes.coe_edgeCellOfAdj hadj))
      rw [← e.image_vertexEmbedding]; ext z
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
    have hx_mem : x ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) :=
      he_set ▸ Set.mem_insert x {y}
    have hy_mem : y ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) :=
      he_set ▸ Set.mem_insert_of_mem x rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hy_mem
    rcases hx_mem with hx | hx <;> rcases hy_mem with hy | hy
    · exact absurd (hx.trans hy.symm) hadj.ne
    · rw [hx, hy]; exact hweq.symm
    · rw [hx, hy]; exact hweq
    · exact absurd (hx.trans hy.symm) hadj.ne
  have hwalk_eq : ∀ {x y : ι}, K.oneSkeleton.Reachable x y → w x = w y := by
    intro x y ⟨p⟩; induction p with | nil => rfl | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  ext x; obtain ⟨b, hbB, hrb⟩ := hReach x
  have hwx : w x = 0 := (hwalk_eq hrb).trans ((mem_zeroBoundarySubmodule_iff.mp hw_mem) b hbB)
  change v x - u x = 0 at hwx; linarith

/-- Uniqueness corollary when `K.oneSkeleton` is connected and `B` is nonempty. -/
theorem unique_cotanDirichlet_minimizer_of_connected (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive)
    (B : Set ι) (g : ι → ℝ) (hconn : K.oneSkeleton.Connected) (hB : B.Nonempty) :
    ∃! u : ι → ℝ, IsDirichletMinimizer K emb hInd B g u :=
  unique_cotanDirichlet_minimizer_of_reachable K emb hInd hNonObtuse hPos B g fun v ↦
    let ⟨b, hb⟩ := hB; ⟨b, hb, hconn v b⟩

end DirichletBoundaryProblem

/-! ### 3. P1 / Crouzeix--Raviart triangle gradient energy equivalence -/

section TriangleGradientEquivalence

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Local cotangent Dirichlet energy on a single Euclidean triangle `t : Affine.Triangle ℝ P`. -/
noncomputable def triangleCotanEnergy (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
    (1 / 2) * Real.cot (∠ (t.points i) (t.points (0 - i - j)) (t.points j)) * (f j - f i) ^ 2
  else 0

/-- Definitional equation for `triangleCotanEnergy`. -/
theorem triangleCotanEnergy_def (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) :
    triangleCotanEnergy t f = (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
      (1 / 2) * Real.cot (∠ (t.points i) (t.points (0 - i - j)) (t.points j)) * (f j - f i) ^ 2
    else 0 := by rfl

/-- Nonnegativity of `triangleCotanEnergy` on a non-obtuse Euclidean triangle. -/
theorem triangleCotanEnergy_nonneg {t : Affine.Triangle ℝ P} (ht : IsNonObtuseTriangle t)
    (f : Fin 3 → ℝ) : 0 ≤ triangleCotanEnergy t f := by
  rw [triangleCotanEnergy_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs with hij
  · exact mul_nonneg (mul_nonneg (by norm_num) (cot_nonneg_of_nonObtuse ht hij)) (sq_nonneg _)
  · exact le_rfl

/-- Tangent-plane gradient `∇u_t ∈ vectorSpan ℝ (Set.range t.points)` of the affine interpolant
of vertex values `f : Fin 3 → ℝ` on triangle `t`, expressed via barycentric gradients
`t.barycentricGrad`. -/
noncomputable def triangleAffGrad (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) : V :=
  ∑ i : Fin 3, f i • t.barycentricGrad i

/-- Definitional equation for `triangleAffGrad`. -/
theorem triangleAffGrad_def (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) :
    triangleAffGrad t f = ∑ i : Fin 3, f i • t.barycentricGrad i := by rfl

/-- `triangleAffGrad t f` lies in `vectorSpan ℝ (Set.range t.points)`. -/
theorem triangleAffGrad_mem_vectorSpan (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) :
    triangleAffGrad t f ∈ vectorSpan ℝ (Set.range t.points) := by
  rw [triangleAffGrad_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (f i) (t.barycentricGrad_mem_vectorSpan i)

/-- Edge-difference pairing identity: `⟪triangleAffGrad t f, t.points j -ᵥ t.points i⟫ = f j - f i`.
-/
@[simp, grind =]
theorem inner_triangleAffGrad_vsub (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) (i j : Fin 3) :
    ⟪triangleAffGrad t f, t.points j -ᵥ t.points i⟫_ℝ = f j - f i := by
  rw [triangleAffGrad_def, sum_inner]
  simp only [real_inner_smul_left, Affine.Simplex.inner_barycentricGrad_vsub_points,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Uniqueness of `triangleAffGrad` in `vectorSpan ℝ (Set.range t.points)`. -/
theorem triangleAffGrad_unique (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) {g : V}
    (hg_span : g ∈ vectorSpan ℝ (Set.range t.points))
    (hg_edge : ∀ i j : Fin 3, ⟪g, t.points j -ᵥ t.points i⟫_ℝ = f j - f i) :
    g = triangleAffGrad t f := by
  set d := g - triangleAffGrad t f
  have hd_orth : ∀ v ∈ vectorSpan ℝ (Set.range t.points), ⟪d, v⟫_ℝ = 0 := by
    intro v hv; rw [vectorSpan_range_eq_span_range_vsub_right ℝ t.points 0] at hv
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
    obtain ⟨i, rfl⟩ := hx; dsimp only [d]
    rw [inner_sub_left, hg_edge 0 i, inner_triangleAffGrad_vsub, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (hd_orth d (Submodule.sub_mem _ hg_span (triangleAffGrad_mem_vectorSpan t f))))

/-- **Exact Triangle P1 Gradient Energy Equivalence**: for every Euclidean triangle `t` (even
obtuse), `t.volume * ‖triangleAffGrad t f‖² = triangleCotanEnergy t f`. -/
theorem volume_mul_norm_sq_triangleAffGrad_eq_triangleCotanEnergy
    (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) :
    t.volume * ‖triangleAffGrad t f‖ ^ 2 = triangleCotanEnergy t f := by
  set g := t.barycentricGrad
  have hterm : ∀ i j : Fin 3,
      (if i ≠ j then (1 / 2) * Real.cot (∠ (t.points i) (t.points (0 - i - j)) (t.points j)) *
          (f j - f i) ^ 2 else 0) =
        -(t.volume * ⟪g i, g j⟫_ℝ) * (f j - f i) ^ 2 := fun i j ↦ by
    split_ifs with hij
    · obtain ⟨hik, hjk⟩ := fin_three_ne_of_sub hij
      linarith [congrArg (· * (f j - f i) ^ 2)
        (t.triangle_volume_mul_inner_barycentricGrad hij hik hjk)]
    · push Not at hij; subst hij; simp
  have hzero_l : ∑ i : Fin 3, ∑ j : Fin 3, ⟪g i, g j⟫_ℝ * f j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← sum_inner, t.sum_barycentricGrad, inner_zero_left, zero_mul]
  have hzero_r : ∑ i : Fin 3, ∑ j : Fin 3, ⟪g i, g j⟫_ℝ * f i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.sum_mul, ← inner_sum, t.sum_barycentricGrad, inner_zero_right, zero_mul]
  have hcross : ∑ i : Fin 3, ∑ j : Fin 3, ⟪g i, g j⟫_ℝ * (f i * f j) =
      ‖triangleAffGrad t f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, triangleAffGrad_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hexpand : ∑ i : Fin 3, ∑ j : Fin 3, ⟪g i, g j⟫_ℝ * (f j - f i) ^ 2 =
      -2 * ‖triangleAffGrad t f‖ ^ 2 := by
    have hsplit : ∀ i j : Fin 3, ⟪g i, g j⟫_ℝ * (f j - f i) ^ 2 =
        ⟪g i, g j⟫_ℝ * f j ^ 2 + ⟪g i, g j⟫_ℝ * f i ^ 2 + (-2) * (⟪g i, g j⟫_ℝ * (f i * f j)) :=
      fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hzero_l, hzero_r, hcross]; ring
  rw [triangleCotanEnergy_def]
  simp_rw [hterm, neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hexpand]; ring

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

/-- Exact Crouzeix--Raviart gradient identity on the medial triangle `t.medial`:
the affine interpolant of midpoint values `m` has gradient `-2 • triangleAffGrad t m`. -/
theorem triangleAffGrad_medial (t : Affine.Triangle ℝ P) (m : Fin 3 → ℝ) :
    triangleAffGrad t.medial m = (-2 : ℝ) • triangleAffGrad t m := by
  symm
  have hspan : (-2 : ℝ) • triangleAffGrad t m ∈ vectorSpan ℝ (Set.range t.medial.points) := by
    rw [← direction_affineSpan, t.affineSpan_range_medial, direction_affineSpan]
    exact Submodule.smul_mem _ (-2 : ℝ) (triangleAffGrad_mem_vectorSpan t m)
  refine triangleAffGrad_unique t.medial m hspan fun i j ↦ ?_
  rw [t.medial_points, t.medial_points, t.faceOppositeCentroid_vsub_faceOppositeCentroid,
    real_inner_smul_left, real_inner_smul_right, inner_triangleAffGrad_vsub]
  norm_num; ring

/-- Local Crouzeix--Raviart medial-triangle energy in terms of the cotangent form. -/
theorem volume_mul_norm_sq_triangleAffGrad_medial
    (t : Affine.Triangle ℝ P) (m : Fin 3 → ℝ) :
    t.volume * ‖triangleAffGrad t.medial m‖ ^ 2 = 4 * triangleCotanEnergy t m := by
  rw [triangleAffGrad_medial, norm_smul, Real.norm_of_nonpos (by norm_num),
    mul_pow, ← volume_mul_norm_sq_triangleAffGrad_eq_triangleCotanEnergy]; ring

/-- For edge-midpoint averages `m i = (f (i + 1) + f (i + 2)) / 2` evaluated at
`t.faceOppositeCentroid i`, `triangleAffGrad t m = -(1 / 2) • triangleAffGrad t f`. -/
theorem triangleAffGrad_faceOppositeCentroid_of_nodalAvg (t : Affine.Triangle ℝ P)
    (f : Fin 3 → ℝ) :
    triangleAffGrad t (fun i ↦ (f (i + 1) + f (i + 2)) / 2) =
      (-(1 / 2 : ℝ)) • triangleAffGrad t f := by
  symm
  refine triangleAffGrad_unique t _ (Submodule.smul_mem _ _ (triangleAffGrad_mem_vectorSpan t f))
    fun i j ↦ ?_
  rw [real_inner_smul_left, inner_triangleAffGrad_vsub]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide,
      show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
      show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] <;> ring

/-- Exact Crouzeix--Raviart gradient recovery on edge-midpoint averages of `P1` nodal values. -/
theorem medial_grad_of_nodalAvg (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) :
    (-2 : ℝ) • triangleAffGrad t (fun i ↦ (f (i + 1) + f (i + 2)) / 2) = triangleAffGrad t f ∧
    triangleAffGrad t.medial (fun i ↦ (f (i + 1) + f (i + 2)) / 2) = triangleAffGrad t f := by
  have h1 : (-2 : ℝ) • triangleAffGrad t (fun i ↦ (f (i + 1) + f (i + 2)) / 2) =
      triangleAffGrad t f := by
    rw [triangleAffGrad_faceOppositeCentroid_of_nodalAvg t f, smul_smul]; norm_num
  exact ⟨h1, (triangleAffGrad_medial t _).trans h1⟩

/-- Exact local Dirichlet energy agreement between the Crouzeix--Raviart medial interpolant of
edge averages and `triangleCotanEnergy`. -/
theorem medial_energy_of_nodalAvg (t : Affine.Triangle ℝ P) (f : Fin 3 → ℝ) :
    t.volume *
        ‖triangleAffGrad t.medial (fun i ↦ (f (i + 1) + f (i + 2)) / 2)‖ ^ 2 =
      triangleCotanEnergy t f := by
  rw [(medial_grad_of_nodalAvg t f).2,
    volume_mul_norm_sq_triangleAffGrad_eq_triangleCotanEnergy]

end TriangleGradientEquivalence

section GlobalTriangleEnergy

variable {ι P : Type*} [Fintype ι] [LinearOrder ι]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- `cotanDirichletEnergy` is the sum of `triangleCotanEnergy` over all `2`-simplices of `K`. -/
theorem cotanDirichletEnergy_eq_sum_triangleCotanEnergy
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) (f : ι → ℝ) :
    cotanDirichletEnergy K emb hInd f =
      ∑ t : K.RealizationCell 2,
        triangleCotanEnergy (triangleOfCell K emb hInd t) (fun j ↦ f (t.vertexEmbedding j)) := by
  simp only [cotanDirichletEnergy_def, triangleCotanEnergy_def, Finset.mul_sum]; rfl

/-- Global mesh P1 Dirichlet energy equivalence: `∑_t Area(t) * ‖∇u_t‖² = cotanDirichletEnergy`. -/
theorem sum_volume_mul_norm_sq_triangleAffGrad_eq_cotanDirichletEnergy
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (f : ι → ℝ) :
    ∑ t : K.RealizationCell 2,
        (triangleOfCell K emb hInd t).volume *
          ‖triangleAffGrad (triangleOfCell K emb hInd t) (fun j ↦ f (t.vertexEmbedding j))‖ ^ 2 =
      cotanDirichletEnergy K emb hInd f := by
  rw [cotanDirichletEnergy_eq_sum_triangleCotanEnergy]
  exact Finset.sum_congr rfl fun t _ ↦
    volume_mul_norm_sq_triangleAffGrad_eq_triangleCotanEnergy
      (triangleOfCell K emb hInd t) (fun j ↦ f (t.vertexEmbedding j))

end GlobalTriangleEnergy

/-! ### 4. Bundled Discrete Cotangent Dirichlet Theorem -/

section BundledMainTheorem

/-- **Discrete Cotangent Dirichlet Variational & Harmonic Minimizer Theorem**:
combines existence via orthogonal projection, Euler--Lagrange / harmonicity equivalence,
uniqueness under boundary reachability, and global `P1` triangle gradient energy equivalence. -/
theorem discreteCotanDirichlet_harmonicMinimizer {ι P : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive)
    (B : Set ι) (g : ι → ℝ) :
    (∃ u : ι → ℝ,
      IsDirichletMinimizer K emb hInd B g u ∧
      IsDiscreteHarmonicOn K emb hInd B u ∧
      (∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0)) ∧
    (∀ u : ι → ℝ, (∀ b ∈ B, u b = g b) →
      (IsDirichletMinimizer K emb hInd B g u ↔
        (∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0)) ∧
      ((∀ η ∈ ZeroBoundarySubmodule ι B, cotanDirichletBilin K emb hInd u η = 0) ↔
        IsDiscreteHarmonicOn K emb hInd B u)) ∧
    ((∀ v : ι, ∃ b ∈ B, K.oneSkeleton.Reachable v b) →
      ∃! u : ι → ℝ, IsDirichletMinimizer K emb hInd B g u) ∧
    (∀ f : ι → ℝ,
      ∑ t : K.RealizationCell 2,
          (triangleOfCell K emb hInd t).volume *
            ‖triangleAffGrad (triangleOfCell K emb hInd t)
              (fun j ↦ f (t.vertexEmbedding j))‖ ^ 2 =
        cotanDirichletEnergy K emb hInd f) := by
  refine ⟨exists_cotanDirichlet_harmonicMinimizer K emb hInd hNonObtuse hPos B g, fun u huB ↦ ?_,
    unique_cotanDirichlet_minimizer_of_reachable K emb hInd hNonObtuse hPos B g,
    sum_volume_mul_norm_sq_triangleAffGrad_eq_cotanDirichletEnergy K emb hInd⟩
  have hEL := cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse
    (fun v ↦ hPos.dualVol_pos 0 _) B g u huB
  exact ⟨⟨fun hmin ↦ hEL.1.mp hmin.2, fun horth ↦ ⟨huB, hEL.1.mpr horth⟩⟩, hEL.2⟩

end BundledMainTheorem

/-! ### 5. Concrete positive and negative sharpness witnesses -/

section SharpnessWitnesses

private lemma equilateralTriangle_reindex_isNonObtuse (e : Fin 3 ≃ Fin 3) :
    IsNonObtuseTriangle (equilateralTriangle2D.reindex e) := by
  rw [isNonObtuseTriangle_reindex]
  exact equilateralTriangle2D_isAcuteTriangle.isNonObtuseTriangle

private noncomputable def cellEquivFin3 {K : AbstractSimplicialComplex (Fin 3)}
    (t : K.RealizationCell 2) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective t.vertexEmbedding
    ((Fintype.bijective_iff_injective_and_card t.vertexEmbedding).mpr
      ⟨t.vertexEmbedding.injective, by simp⟩)

private theorem triangleOfCell_equilateral_reindex {K : AbstractSimplicialComplex (Fin 3)}
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ equilateralTriangle2D.points
        (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) :
    triangleOfCell K equilateralTriangle2D.points hInd t =
      equilateralTriangle2D.reindex (cellEquivFin3 t).symm :=
  Affine.Simplex.ext fun j ↦ by rw [triangleOfCell_points]; rfl

private lemma equilateralTop_hInd
    (t : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2) :
    AffineIndependent ℝ
      (fun j : Fin 3 ↦ equilateralTriangle2D.points (t.vertexEmbedding j)) :=
  equilateralTriangle2D.independent.comp_embedding
    ⟨t.vertexEmbedding, t.vertexEmbedding.injective⟩

private theorem equilateralMesh_cotangent_witness :
    (∀ t : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell ⊤ equilateralTriangle2D.points
        equilateralTop_hInd t)) ∧
    (cotangentHodgeVolumes (⊤ : AbstractSimplicialComplex (Fin 3))
      equilateralTriangle2D.points equilateralTop_hInd).IsPositive := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let emb : Fin 3 → EuclideanSpace ℝ (Fin 2) := equilateralTriangle2D.points
  have hNonObtuse : ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb equilateralTop_hInd t) := fun t ↦ by
    rw [triangleOfCell_equilateral_reindex equilateralTop_hInd t]
    exact equilateralTriangle_reindex_isNonObtuse (cellEquivFin3 t).symm
  let ht0 : K.RealizationCell 2 :=
    ⟨⟨Finset.univ, by change Finset.Nonempty (Finset.univ : Finset (Fin 3)); simp⟩, by simp⟩
  let e : Fin 3 ≃ Fin 3 := (cellEquivFin3 ht0).symm
  have hreindex : triangleOfCell K emb equilateralTop_hInd ht0 =
      equilateralTriangle2D.reindex e :=
    triangleOfCell_equilateral_reindex equilateralTop_hInd ht0
  have hhalf_pos : ∀ i j : Fin 3, i ≠ j →
      0 < circumcentricDualHalfEdge (triangleOfCell K emb equilateralTop_hInd ht0) i j :=
    fun i j hij ↦ by
      rw [hreindex, circumcentricDualHalfEdge_reindex,
        equilateralTriangle2D_circumcentricDualHalfEdge (e.symm.injective.ne hij)]
      positivity
  refine ⟨hNonObtuse, HodgeVolumes.isPositive_iff.mpr fun k σ ↦ ?_⟩
  rcases k with _ | _ | _ | k
  · refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
    change 0 < ∑ t : K.RealizationCell 2,
      if h : σ.vertexEmbedding 0 ∈ t.1.1 then
        circumcentricKiteArea (triangleOfCell K emb equilateralTop_hInd t) (localVertexIdx t h)
      else 0
    have hmem0 : σ.vertexEmbedding 0 ∈ ht0.1.1 := Finset.mem_univ _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun t _ ↦ by
      split_ifs
      · exact circumcentricKiteArea_nonneg (triangleOfCell K emb equilateralTop_hInd t) _
      · exact le_rfl) (Finset.mem_univ ht0))
    rw [dite_eq_left hmem0,
      circumcentricKiteArea_def (triangleOfCell K emb equilateralTop_hInd ht0)]
    have hne : ∀ d : Fin 3, d ≠ 0 → localVertexIdx ht0 hmem0 ≠ localVertexIdx ht0 hmem0 + d :=
      fun d hd h ↦ hd (by have := congrArg (· - localVertexIdx ht0 hmem0) h; simpa using this.symm)
    have h1 := hne 1 (by decide); have h2 := hne 2 (by decide)
    have hd1 : 0 < dist
        ((triangleOfCell K emb equilateralTop_hInd ht0).points (localVertexIdx ht0 hmem0))
        ((triangleOfCell K emb equilateralTop_hInd ht0).points (localVertexIdx ht0 hmem0 + 1)) :=
      dist_pos.mpr ((equilateralTop_hInd ht0).injective.ne h1)
    have hd2 : 0 < dist
        ((triangleOfCell K emb equilateralTop_hInd ht0).points (localVertexIdx ht0 hmem0))
        ((triangleOfCell K emb equilateralTop_hInd ht0).points (localVertexIdx ht0 hmem0 + 2)) :=
      dist_pos.mpr ((equilateralTop_hInd ht0).injective.ne h2)
    have hh1 := hhalf_pos _ _ h1; have hh2 := hhalf_pos _ _ h2; positivity
  · constructor
    · change 0 < dist (emb (σ.vertexEmbedding 0)) (emb (σ.vertexEmbedding 1))
      exact dist_pos.mpr (equilateralTriangle2D.independent.injective.ne
        (σ.vertexEmbedding.injective.ne (by decide)))
    · change 0 < ∑ t : K.RealizationCell 2,
        if h : σ.vertexEmbedding 0 ∈ t.1.1 ∧ σ.vertexEmbedding 1 ∈ t.1.1 then
          circumcentricDualHalfEdge (triangleOfCell K emb equilateralTop_hInd t)
            (localVertexIdx t h.1) (localVertexIdx t h.2)
        else 0
      have hmem0 : σ.vertexEmbedding 0 ∈ ht0.1.1 ∧ σ.vertexEmbedding 1 ∈ ht0.1.1 :=
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun t _ ↦ by
        split_ifs
        · exact circumcentricDualHalfEdge_nonneg (triangleOfCell K emb equilateralTop_hInd t) _ _
        · exact le_rfl) (Finset.mem_univ ht0))
      rw [dite_eq_left hmem0]
      have hij : localVertexIdx ht0 hmem0.1 ≠ localVertexIdx ht0 hmem0.2 := fun hij' ↦
        σ.vertexEmbedding.injective.ne (by decide)
          ((vertexEmbedding_localVertexIdx ht0 hmem0.1).symm.trans
            ((congrArg ht0.vertexEmbedding hij').trans
              (vertexEmbedding_localVertexIdx ht0 hmem0.2)))
      exact hhalf_pos _ _ hij
  · refine ⟨?_, by change (0 : ℝ) < 1; norm_num⟩
    change 0 < (triangleOfCell K emb equilateralTop_hInd σ).volume
    rw [triangleOfCell_equilateral_reindex equilateralTop_hInd σ, Affine.Simplex.volume_reindex]
    exact equilateralTriangle2D.volume_pos
  · exact ⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num⟩

private theorem exists_obtuse_negative_cotangent_witness :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ IsNonObtuseTriangle t ∧
        Real.cot (∠ (t.points 0) (t.points 2) (t.points 1)) < 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 3]
  have hind : AffineIndependent ℝ ![p₀, p₁, p₂] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0,
      Fintype.linearIndependent_iff]
    intro g hg i
    have huniv :
        (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨y, hy⟩; fin_cases y <;> simp at hy ⊢
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hg0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hg1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p₀, p₁, p₂] at hg0 hg1
    have hg2_zero : g ⟨2, by decide⟩ = 0 := by linarith
    have hg1_zero : g ⟨1, by decide⟩ = 0 := by linarith
    rcases i with ⟨x, hx⟩; fin_cases x
    · contradiction
    · exact hg1_zero
    · exact hg2_zero
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p₀, p₁, p₂], hind⟩
  have hdist_lp : ∀ x₁ y₁ x₂ y₂ : ℝ,
      dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) =
        √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := fun x₁ y₁ x₂ y₂ ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
  have h01 : dist (t.points 0) (t.points 1) = 2 := by
    change dist p₀ p₁ = 2
    rw [hdist_lp, show ((0 : ℝ) - 2) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have h02 : dist (t.points 0) (t.points 2) = √(10 / 9) := by
    change dist p₀ p₂ = √(10 / 9); rw [hdist_lp]; norm_num
  have h12 : dist (t.points 1) (t.points 2) = √(10 / 9) := by
    change dist p₁ p₂ = √(10 / 9); rw [hdist_lp]; norm_num
  have hlaw := EuclideanGeometry.law_cos (t.points 0) (t.points 2) (t.points 1)
  rw [h01, h02, h12] at hlaw
  have hsqrt : √(10 / 9) * √(10 / 9) = 10 / 9 := Real.mul_self_sqrt (by norm_num)
  have hcos_neg : Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) < 0 := by nlinarith
  have hgt_pi_div_two : Real.pi / 2 < ∠ (t.points 0) (t.points 2) (t.points 1) := by
    rw [← Real.cos_pi_div_two] at hcos_neg
    by_contra hle; push Not at hle
    have hmono := Real.strictAntiOn_cos.antitoneOn
      ⟨EuclideanGeometry.angle_nonneg _ _ _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    linarith
  have hnot : ¬ IsNonObtuseTriangle t := fun hno ↦
    not_le_of_gt hgt_pi_div_two ((isNonObtuseTriangle_iff t).mp hno 0 1 2
      (by decide) (by decide) (by decide))
  have hsin_pos : 0 < Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) :=
    EuclideanGeometry.sin_pos_of_not_collinear
      ((affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)).mp t.independent)
  refine ⟨t, hnot, ?_⟩
  rw [Real.cot_eq_cos_div_sin]
  exact div_neg_of_neg_of_pos hcos_neg hsin_pos

/-- **Positive Witness (Equilateral Triangle Dirichlet Problem)**:
On `K = ⊤ : AbstractSimplicialComplex (Fin 3)` embedded on `equilateralTriangle2D` with
`B = {0, 1}` and `g 0 = 0, g 1 = 1`, the unique harmonic minimizer is `u = ![0, 1, 1 / 2]` and
every nonzero interior perturbation strictly increases `cotanDirichletEnergy`. -/
private theorem equilateralTriangle_dirichlet_positive_witness :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let emb : Fin 3 → EuclideanSpace ℝ (Fin 2) := equilateralTriangle2D.points
    let hInd : ∀ t : K.RealizationCell 2,
        AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)) := equilateralTop_hInd
    let B : Set (Fin 3) := {0, 1}
    let g : Fin 3 → ℝ := ![0, 1, 0]
    let u : Fin 3 → ℝ := ![0, 1, 1 / 2]
    (∀ t : K.RealizationCell 2, IsNonObtuseTriangle (triangleOfCell K emb hInd t)) ∧
    (cotangentHodgeVolumes K emb hInd).IsPositive ∧
    IsDirichletMinimizer K emb hInd B g u ∧
    IsDiscreteHarmonicOn K emb hInd B u ∧
    (cotangentHodgeVolumes K emb hInd).decScalarLaplacian u 2 = 0 ∧
    (∀ u' : Fin 3 → ℝ, IsDirichletMinimizer K emb hInd B g u' → u' = u) ∧
    (∀ t : ℝ, t ≠ 0 →
      cotanDirichletEnergy K emb hInd u <
        cotanDirichletEnergy K emb hInd (u + t • (Pi.single 2 1 : Fin 3 → ℝ))) := by
  intro K emb hInd B g u
  obtain ⟨hNonObtuse, hPos⟩ := equilateralMesh_cotangent_witness
  have hAngle : ∀ t : K.RealizationCell 2, ∀ i j : Fin 3, i ≠ j →
      Real.cot (∠ (emb (t.vertexEmbedding i))
        (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) = 1 / √3 := by
    intro t i j hij; obtain ⟨hik, hjk⟩ := fin_three_ne_of_sub hij
    have hang := equilateralTriangle2D_equilateral.angle_eq_pi_div_three
      (t.vertexEmbedding.injective.ne hik) (t.vertexEmbedding.injective.ne hij)
      (t.vertexEmbedding.injective.ne hjk).symm
    change Real.cot (∠ (equilateralTriangle2D.points (t.vertexEmbedding i))
      (equilateralTriangle2D.points (t.vertexEmbedding (0 - i - j)))
      (equilateralTriangle2D.points (t.vertexEmbedding j))) = 1 / √3
    rw [hang, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hs3 : (√3 : ℝ) ≠ 0 := by positivity
    field_simp [hs3]
  let t₀ : K.RealizationCell 2 := ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩
  have henergy : ∀ f : Fin 3 → ℝ, cotanDirichletEnergy K emb hInd f =
      (1 / (2 * √3)) * ((f 1 - f 0) ^ 2 + (f 2 - f 0) ^ 2 + (f 2 - f 1) ^ 2) := fun f ↦ by
    rw [cotanDirichletEnergy_def]
    have h1 : (∑ t : K.RealizationCell 2, ∑ i : Fin 3, ∑ j : Fin 3,
        if i ≠ j then (1 / 2) * Real.cot (∠ (emb (t.vertexEmbedding i))
          (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) *
          (f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) ^ 2 else 0) =
      ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then (1 / 2) * (1 / √3) *
          (f (t₀.vertexEmbedding j) - f (t₀.vertexEmbedding i)) ^ 2 else 0 := by
      rw [Finset.sum_eq_single t₀
        (fun t _ hne ↦ absurd (AbstractSimplicialComplex.RealizationCell.ext
          (Finset.eq_univ_of_card t.1.1 (by simp [t.2]))) hne)
        (fun hm ↦ absurd (Finset.mem_univ t₀) hm)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij <;> [rw [hAngle t₀ i j hij]; rfl]
    have hbij := (Fintype.bijective_iff_injective_and_card t₀.vertexEmbedding).mpr
      ⟨t₀.vertexEmbedding.injective, by simp⟩
    have h2 : (∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then (1 / 2) * (1 / √3) *
          (f (t₀.vertexEmbedding j) - f (t₀.vertexEmbedding i)) ^ 2 else 0) =
        ∑ a : Fin 3, ∑ b : Fin 3, if a ≠ b then (1 / 2) * (1 / √3) * (f b - f a) ^ 2 else 0 := by
      refine Fintype.sum_bijective t₀.vertexEmbedding hbij _ _ fun i ↦
        Fintype.sum_bijective t₀.vertexEmbedding hbij _ _ fun j ↦ ?_
      by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, t₀.vertexEmbedding.injective.ne]
    rw [h1, h2, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ite_eq_right (not_not.mpr rfl), ite_eq_left (by decide : (0 : Fin 3) ≠ 1),
      ite_eq_left (by decide : (0 : Fin 3) ≠ 2), ite_eq_left (by decide : (1 : Fin 3) ≠ 0),
      ite_eq_left (by decide : (1 : Fin 3) ≠ 2), ite_eq_left (by decide : (2 : Fin 3) ≠ 0),
      ite_eq_left (by decide : (2 : Fin 3) ≠ 1)]; ring
  have huB : ∀ b ∈ B, u b = g b := fun b hb ↦ by rcases hb with rfl | rfl <;> simp [u, g]
  have hEL_min : IsDirichletMinimizer K emb hInd B g u := ⟨huB, fun v hvB ↦ by
    rw [henergy u, henergy v, hvB 0 (Set.mem_insert _ _), hvB 1 (Set.mem_insert_of_mem _ rfl)]
    have hdiff : (1 / (2 * √3)) * ((g 1 - g 0) ^ 2 + (v 2 - g 0) ^ 2 + (v 2 - g 1) ^ 2) -
        (1 / (2 * √3)) * ((u 1 - u 0) ^ 2 + (u 2 - u 0) ^ 2 + (u 2 - u 1) ^ 2) =
        (1 / √3) * (v 2 - 1 / 2) ^ 2 := by
      simp only [u, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    linarith [show 0 ≤ (1 / √3) * (v 2 - 1 / 2) ^ 2 by positivity]⟩
  have hEL_harm : IsDiscreteHarmonicOn K emb hInd B u :=
    ((cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse (fun v ↦ hPos.dualVol_pos 0 _)
      B g u huB).2.mp ((cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse
        (fun v ↦ hPos.dualVol_pos 0 _) B g u huB).1.mp hEL_min.2))
  have huniq : ∀ u' : Fin 3 → ℝ, IsDirichletMinimizer K emb hInd B g u' → u' = u := by
    obtain ⟨_, _, huniq₀⟩ := unique_cotanDirichlet_minimizer_of_reachable K emb hInd hNonObtuse hPos
      B g fun v ↦ ⟨0, Set.mem_insert _ _, by
        rw [show K.oneSkeleton = ⊤ from AbstractSimplicialComplex.oneSkeleton_top]
        exact SimpleGraph.connected_top v 0⟩
    exact fun u' hu' ↦ (huniq₀ u' hu').trans (huniq₀ u hEL_min).symm
  have hstrict : ∀ t : ℝ, t ≠ 0 → cotanDirichletEnergy K emb hInd u <
        cotanDirichletEnergy K emb hInd (u + t • (Pi.single 2 1 : Fin 3 → ℝ)) := fun t ht ↦ by
    rw [henergy u, henergy (u + t • (Pi.single 2 1 : Fin 3 → ℝ)),
      show (u + t • (Pi.single 2 1 : Fin 3 → ℝ)) 0 = 0 by simp [u],
      show (u + t • (Pi.single 2 1 : Fin 3 → ℝ)) 1 = 1 by simp [u],
      show (u + t • (Pi.single 2 1 : Fin 3 → ℝ)) 2 = 1 / 2 + t by simp [u]]
    have hdiff : (1 / (2 * √3)) * ((1 - 0 : ℝ) ^ 2 + (1 / 2 + t - 0) ^ 2 +
          (1 / 2 + t - 1) ^ 2) - (1 / (2 * √3)) *
          ((u 1 - u 0) ^ 2 + (u 2 - u 0) ^ 2 + (u 2 - u 1) ^ 2) = (1 / √3) * t ^ 2 := by
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    linarith [show 0 < (1 / √3) * t ^ 2 by positivity]
  exact ⟨hNonObtuse, hPos, hEL_min, hEL_harm, hEL_harm 2 (by simp [B]), huniq, hstrict⟩

/-- **Negative Sharpness Witness 1 (Obtuse Triangle Negative Cotangent Weight)**:
On `K = ⊤ : AbstractSimplicialComplex (Fin 3)` embedded on the obtuse triangle `(0,0), (2,0),
(1, 1/3)`, `hNonObtuse` fails and the apex angle has `Real.cot < 0`. -/
private theorem obtuseTriangle_negative_cotan_sharpness_witness :
    ∃ (emb : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (hInd : ∀ t : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2,
        AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))),
      (¬ ∀ t : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2,
        IsNonObtuseTriangle (triangleOfCell ⊤ emb hInd t)) ∧
      (∃ t : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2,
        ∃ i j : Fin 3, i ≠ j ∧
          Real.cot (∠ (emb (t.vertexEmbedding i))
            (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) < 0) := by
  obtain ⟨t_obt, ht_not, hcot_neg⟩ := exists_obtuse_negative_cotangent_witness
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let emb : Fin 3 → EuclideanSpace ℝ (Fin 2) := t_obt.points
  have hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)) := fun t ↦
    t_obt.independent.comp_embedding ⟨t.vertexEmbedding, t.vertexEmbedding.injective⟩
  let t₀ : K.RealizationCell 2 := ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective t₀.vertexEmbedding
    ((Fintype.bijective_iff_injective_and_card t₀.vertexEmbedding).mpr
      ⟨t₀.vertexEmbedding.injective, by simp⟩)
  have hnot_nonObtuse : ¬ ∀ t : K.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell K emb hInd t) := fun hno ↦ by
    have hreidx : t_obt = (triangleOfCell K emb hInd t₀).reindex e := Affine.Simplex.ext fun j ↦ by
      change t_obt.points j = t_obt.points (e (e.symm j)); rw [e.apply_symm_apply]
    rw [hreidx, isNonObtuseTriangle_reindex] at ht_not
    exact ht_not (hno t₀)
  refine ⟨emb, hInd, hnot_nonObtuse, t₀, e.symm 0, e.symm 1, e.symm.injective.ne (by decide), ?_⟩
  have hsum : e.symm 0 + e.symm 1 + e.symm 2 = 0 := by
    have hbij := Equiv.sum_comp e.symm (fun x : Fin 3 ↦ x)
    rw [Fin.sum_univ_three] at hbij; simpa [Fin.sum_univ_three] using hbij
  rw [show (0 : Fin 3) - e.symm 0 - e.symm 1 = e.symm 2 by
    calc (0 : Fin 3) - e.symm 0 - e.symm 1
        = (e.symm 0 + e.symm 1 + e.symm 2) - e.symm 0 - e.symm 1 :=
          congrArg (· - e.symm 0 - e.symm 1) hsum.symm
      _ = e.symm 2 := by abel]
  change Real.cot (∠ (emb (e (e.symm 0))) (emb (e (e.symm 2))) (emb (e (e.symm 1)))) < 0
  rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]; exact hcot_neg

/-- **Negative Sharpness Witness 2a (Empty Boundary Non-Uniqueness)**:
When `B = ∅` on `K = ⊤` with `equilateralTriangle2D`, both `hNonObtuse` and `hPos` hold, yet
every constant function is a discrete harmonic minimizer. -/
private theorem emptyBoundary_nonuniqueness_witness :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let emb : Fin 3 → EuclideanSpace ℝ (Fin 2) := equilateralTriangle2D.points
    let hInd : ∀ t : K.RealizationCell 2,
        AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)) := equilateralTop_hInd
    let g : Fin 3 → ℝ := fun _ ↦ 0
    (∀ t : K.RealizationCell 2, IsNonObtuseTriangle (triangleOfCell K emb hInd t)) ∧
    (cotangentHodgeVolumes K emb hInd).IsPositive ∧
    ∃ u₁ u₂ : Fin 3 → ℝ, u₁ ≠ u₂ ∧
      IsDirichletMinimizer K emb hInd ∅ g u₁ ∧
      IsDirichletMinimizer K emb hInd ∅ g u₂ ∧
      IsDiscreteHarmonicOn K emb hInd ∅ u₁ ∧
      IsDiscreteHarmonicOn K emb hInd ∅ u₂ := by
  intro K emb hInd g
  obtain ⟨hNonObtuse, hPos⟩ := equilateralMesh_cotangent_witness
  have hmin_const : ∀ c : ℝ, IsDirichletMinimizer K emb hInd ∅ g (fun _ ↦ c) := fun c ↦
    ⟨fun _ hb ↦ hb.elim, fun v _ ↦ by
      rw [show cotanDirichletEnergy K emb hInd (fun _ ↦ c) = 0 by simp [cotanDirichletEnergy_def]]
      exact cotanDirichletEnergy_nonneg K emb hInd hNonObtuse v⟩
  have hharm_const : ∀ c : ℝ, IsDiscreteHarmonicOn K emb hInd ∅ (fun _ ↦ c) := fun c ↦
    (cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse (fun v ↦ hPos.dualVol_pos 0 _)
      ∅ g (fun _ ↦ c) (fun _ hb ↦ hb.elim)).2.mp
      ((cotanDirichlet_eulerLagrange_iff K emb hInd hNonObtuse (fun v ↦ hPos.dualVol_pos 0 _)
        ∅ g (fun _ ↦ c) (fun _ hb ↦ hb.elim)).1.mp (hmin_const c).2)
  exact ⟨hNonObtuse, hPos, fun _ ↦ 0, fun _ ↦ 1,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    hmin_const 0, hmin_const 1, hharm_const 0, hharm_const 1⟩

private def twoTriComplex : AbstractSimplicialComplex (Fin 6) where
  faces := {s : Finset (Fin 6) | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {3, 4, 5})}
  isRelLowerSet_faces := fun {_} ⟨hs, hor⟩ ↦ ⟨hs, fun _ hτs hτ ↦
    ⟨hτ, hor.elim (fun h ↦ Or.inl (hτs.trans h)) (fun h ↦ Or.inr (hτs.trans h))⟩⟩
  singleton_mem v := by
    fin_cases v <;> first
      | exact ⟨Finset.singleton_nonempty _, Or.inl (by decide)⟩
      | exact ⟨Finset.singleton_nonempty _, Or.inr (by decide)⟩

private noncomputable def twoTriShiftVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]

private noncomputable def twoTriEmb (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  if hi : (i : ℕ) < 3 then equilateralTriangle2D.points ⟨i, hi⟩
  else equilateralTriangle2D.points ⟨(i : ℕ) - 3, by omega⟩ + twoTriShiftVec

private def twoTriShiftIdx (i : Fin 6) : Fin 3 :=
  if hi : (i : ℕ) < 3 then ⟨i, hi⟩ else ⟨(i : ℕ) - 3, by omega⟩

private lemma twoTriCell_cases (t : twoTriComplex.RealizationCell 2) :
    t.1.1 = {0, 1, 2} ∨ t.1.1 = {3, 4, 5} := by
  have hcard : t.1.1.card = 3 := by simpa using t.2
  exact t.1.2.2.elim (fun h1 ↦ Or.inl (Finset.eq_of_subset_of_card_le h1 (by rw [hcard]; decide)))
    (fun h2 ↦ Or.inr (Finset.eq_of_subset_of_card_le h2 (by rw [hcard]; decide)))

private lemma twoTri_cell_shiftIdx_inj (t : twoTriComplex.RealizationCell 2) :
    Function.Injective (fun j : Fin 3 ↦ twoTriShiftIdx (t.vertexEmbedding j)) := by
  intro j₁ j₂ heq; apply t.vertexEmbedding.injective
  have hL : ∀ a ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ b ∈ ({0, 1, 2} : Finset (Fin 6)),
      twoTriShiftIdx a = twoTriShiftIdx b → a = b := by decide
  have hR : ∀ a ∈ ({3, 4, 5} : Finset (Fin 6)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 6)),
      twoTriShiftIdx a = twoTriShiftIdx b → a = b := by decide
  rcases twoTriCell_cases t with h1 | h2
  · exact hL _ (h1 ▸ t.vertexEmbedding_mem j₁) _ (h1 ▸ t.vertexEmbedding_mem j₂) heq
  · exact hR _ (h2 ▸ t.vertexEmbedding_mem j₁) _ (h2 ▸ t.vertexEmbedding_mem j₂) heq

private lemma twoTriEmb_eq_left {a : Fin 6} (ha : a ∈ ({0, 1, 2} : Finset (Fin 6))) :
    twoTriEmb a = equilateralTriangle2D.points (twoTriShiftIdx a) := by
  rcases (by simpa using ha : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> rfl

private lemma twoTriEmb_eq_right {a : Fin 6} (ha : a ∈ ({3, 4, 5} : Finset (Fin 6))) :
    twoTriEmb a =
      twoTriShiftVec +ᵥ equilateralTriangle2D.points (twoTriShiftIdx a) := by
  rw [vadd_eq_add, add_comm]
  rcases (by simpa using ha : a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl <;> rfl

private lemma twoTri_hInd (t : twoTriComplex.RealizationCell 2) :
    AffineIndependent ℝ (fun j : Fin 3 ↦ twoTriEmb (t.vertexEmbedding j)) := by
  refine (twoTriCell_cases t).elim (fun h1 ↦ ?_) (fun h2 ↦ ?_)
  · rw [show (fun j : Fin 3 ↦ twoTriEmb (t.vertexEmbedding j)) = fun j ↦
        equilateralTriangle2D.points (twoTriShiftIdx (t.vertexEmbedding j)) from
      funext fun j ↦ twoTriEmb_eq_left (h1 ▸ t.vertexEmbedding_mem j)]
    exact equilateralTriangle2D.independent.comp_embedding
      ⟨_, twoTri_cell_shiftIdx_inj t⟩
  · rw [show (fun j : Fin 3 ↦ twoTriEmb (t.vertexEmbedding j)) = twoTriShiftVec +ᵥ (fun j ↦
        equilateralTriangle2D.points (twoTriShiftIdx (t.vertexEmbedding j))) from
      funext fun j ↦ twoTriEmb_eq_right (h2 ▸ t.vertexEmbedding_mem j), affineIndependent_vadd]
    exact equilateralTriangle2D.independent.comp_embedding
      ⟨_, twoTri_cell_shiftIdx_inj t⟩

private lemma twoTri_triangle_isEquilateral_geom (t : twoTriComplex.RealizationCell 2) :
    IsNonObtuseTriangle (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t) ∧
    (∀ {i j : Fin 3}, i ≠ j →
      0 < circumcentricDualHalfEdge (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t)
        i j) := by
  let hequiv := Equiv.ofBijective (fun j : Fin 3 ↦ twoTriShiftIdx (t.vertexEmbedding j))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨twoTri_cell_shiftIdx_inj t, rfl⟩)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), ∀ r : Fin 3,
      (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t).points r =
        v +ᵥ equilateralTriangle2D.points (hequiv r) :=
    (twoTriCell_cases t).elim (fun h1 ↦ ⟨0, fun r ↦ by
      rw [zero_vadd, triangleOfCell_points, twoTriEmb_eq_left (h1 ▸ t.vertexEmbedding_mem r)]; rfl⟩)
      (fun h2 ↦ ⟨twoTriShiftVec, fun r ↦ by
        rw [triangleOfCell_points, twoTriEmb_eq_right (h2 ▸ t.vertexEmbedding_mem r)]; rfl⟩)
  have hno : IsNonObtuseTriangle (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t) := by
    rw [isNonObtuseTriangle_iff]; intro i j k hij hik hjk
    rw [hv i, hv k, hv j, EuclideanGeometry.angle_const_vadd]
    exact (isNonObtuseTriangle_iff _).mp
      equilateralTriangle2D_isAcuteTriangle.isNonObtuseTriangle (hequiv i)
      (hequiv j) (hequiv k) (hequiv.injective.ne hij) (hequiv.injective.ne hik)
      (hequiv.injective.ne hjk)
  refine ⟨hno, fun {i j} hij ↦ ?_⟩
  obtain ⟨hik, hjk⟩ := fin_three_ne_of_sub hij
  set T := triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t
  have hd_pos : 0 < dist (T.points i) (T.points j) :=
    dist_pos.mpr ((twoTri_hInd t).injective.ne hij)
  have hcot_pos : 0 < Real.cot (∠ (T.points i) (T.points (0 - i - j)) (T.points j)) := by
    rw [hv i, hv (0 - i - j), hv j, EuclideanGeometry.angle_const_vadd,
      equilateralTriangle2D_equilateral.angle_eq_pi_div_three
        (hequiv.injective.ne hik) (hequiv.injective.ne hij) (hequiv.injective.ne hjk).symm,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]; positivity
  rw [circumcentricDualHalfEdge_eq_half_dist_mul_cot hno hij hik hjk]; positivity

private lemma twoTri_hPos :
    (cotangentHodgeVolumes twoTriComplex twoTriEmb twoTri_hInd).IsPositive := by
  let tL : twoTriComplex.RealizationCell 2 :=
    ⟨⟨{0, 1, 2}, ⟨0, by decide⟩, Or.inl (Finset.Subset.refl _)⟩, by decide⟩
  let tR : twoTriComplex.RealizationCell 2 :=
    ⟨⟨{3, 4, 5}, ⟨3, by decide⟩, Or.inr (Finset.Subset.refl _)⟩, by decide⟩
  rw [HodgeVolumes.isPositive_iff]
  intro k σ; rcases k with _ | _ | _ | k
  · refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
    change 0 < ∑ s : twoTriComplex.RealizationCell 2,
      if h' : σ.vertexEmbedding 0 ∈ s.1.1 then
        circumcentricKiteArea (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd s)
          (localVertexIdx s h') else 0
    have hmem : σ.vertexEmbedding 0 ∈ tL.1.1 ∨ σ.vertexEmbedding 0 ∈ tR.1.1 := by
      generalize σ.vertexEmbedding 0 = v₀; fin_cases v₀ <;> simp [tL, tR]
    obtain ⟨t, ht⟩ : ∃ t : twoTriComplex.RealizationCell 2, σ.vertexEmbedding 0 ∈ t.1.1 :=
      hmem.elim (fun h ↦ ⟨tL, h⟩) (fun h ↦ ⟨tR, h⟩)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ ↦ by
      split_ifs
      · exact circumcentricKiteArea_nonneg (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd s) _
      · exact le_rfl) (Finset.mem_univ t))
    set T := triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t
    rw [dite_eq_left ht, circumcentricKiteArea_def T]
    have hne : ∀ d : Fin 3, d ≠ 0 → localVertexIdx t ht ≠ localVertexIdx t ht + d := fun d hd he ↦
      hd (by have := congrArg (· - localVertexIdx t ht) he; simpa using this.symm)
    have h1 := hne 1 (by decide); have h2 := hne 2 (by decide)
    have hd1 : 0 < dist (T.points (localVertexIdx t ht)) (T.points (localVertexIdx t ht + 1)) :=
      dist_pos.mpr ((twoTri_hInd t).injective.ne h1)
    have hd2 : 0 < dist (T.points (localVertexIdx t ht)) (T.points (localVertexIdx t ht + 2)) :=
      dist_pos.mpr ((twoTri_hInd t).injective.ne h2)
    obtain ⟨_, hh⟩ := twoTri_triangle_isEquilateral_geom t
    have hh1 := hh h1; have hh2 := hh h2; positivity
  · obtain ⟨t, ht⟩ : ∃ t : twoTriComplex.RealizationCell 2, σ.1.1 ⊆ t.1.1 :=
      σ.1.2.2.elim (fun h ↦ ⟨tL, h⟩) (fun h ↦ ⟨tR, h⟩)
    have h0 := ht (σ.vertexEmbedding_mem 0); have h1 := ht (σ.vertexEmbedding_mem 1)
    have hij : localVertexIdx t h0 ≠ localVertexIdx t h1 := fun he ↦
      σ.vertexEmbedding.injective.ne (by decide : (0 : Fin 2) ≠ 1)
        ((vertexEmbedding_localVertexIdx t h0).symm.trans
          ((congrArg t.vertexEmbedding he).trans (vertexEmbedding_localVertexIdx t h1)))
    constructor
    · change 0 < dist (twoTriEmb (σ.vertexEmbedding 0)) (twoTriEmb (σ.vertexEmbedding 1))
      refine dist_pos.mpr fun heq ↦ (twoTri_hInd t).injective.ne hij ?_
      rw [vertexEmbedding_localVertexIdx, vertexEmbedding_localVertexIdx]; exact heq
    · change 0 < ∑ s : twoTriComplex.RealizationCell 2,
        if h : σ.vertexEmbedding 0 ∈ s.1.1 ∧ σ.vertexEmbedding 1 ∈ s.1.1 then
          circumcentricDualHalfEdge (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd s)
            (localVertexIdx s h.1) (localVertexIdx s h.2) else 0
      refine lt_of_lt_of_le (by rw [dite_eq_left ⟨h0, h1⟩]; exact
        (twoTri_triangle_isEquilateral_geom t).2 hij) (Finset.single_le_sum (fun s _ ↦ by
          split_ifs
          · exact circumcentricDualHalfEdge_nonneg (triangleOfCell twoTriComplex twoTriEmb
              twoTri_hInd s) _ _
          · exact le_rfl) (Finset.mem_univ t))
  · refine ⟨?_, by change (0 : ℝ) < 1; norm_num⟩
    change 0 < (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd σ).volume
    exact Affine.Simplex.volume_pos _
  · exact ⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num⟩

/-- **Negative Sharpness Witness 2b (Disconnected Component Missing Boundary Non-Uniqueness)**:
On two disjoint equilateral triangles on `Fin 6` with **nonempty** boundary `B = {0, 1, 2}`, both
`hNonObtuse` and `hPos` hold, yet uniqueness fails because adding `1` on `{3, 4, 5}` yields a
second harmonic minimizer. -/
private theorem disconnectedMesh_nonuniqueness_witness :
    ∃ (K : AbstractSimplicialComplex (Fin 6)) (emb : Fin 6 → EuclideanSpace ℝ (Fin 2))
      (hInd : ∀ t : K.RealizationCell 2,
        AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
      (B : Set (Fin 6)) (g : Fin 6 → ℝ),
      B.Nonempty ∧
      (¬ ∀ v : Fin 6, ∃ b ∈ B, K.oneSkeleton.Reachable v b) ∧
      (∀ t : K.RealizationCell 2, IsNonObtuseTriangle (triangleOfCell K emb hInd t)) ∧
      (cotangentHodgeVolumes K emb hInd).IsPositive ∧
      ∃ u₁ u₂ : Fin 6 → ℝ, u₁ ≠ u₂ ∧
        IsDirichletMinimizer K emb hInd B g u₁ ∧
        IsDirichletMinimizer K emb hInd B g u₂ ∧
        IsDiscreteHarmonicOn K emb hInd B u₁ ∧
        IsDiscreteHarmonicOn K emb hInd B u₂ := by
  let B : Set (Fin 6) := {0, 1, 2}; let g : Fin 6 → ℝ := fun _ ↦ 0
  let u₁ : Fin 6 → ℝ := fun _ ↦ 0; let u₂ : Fin 6 → ℝ := fun i ↦ if (i : ℕ) < 3 then 0 else 1
  have hNonObtuse : ∀ t : twoTriComplex.RealizationCell 2,
      IsNonObtuseTriangle (triangleOfCell twoTriComplex twoTriEmb twoTri_hInd t) :=
    fun t ↦ (twoTri_triangle_isEquilateral_geom t).1
  have hPos := twoTri_hPos
  have hDualPos : ∀ v : Fin 6,
    0 < (cotangentHodgeVolumes twoTriComplex twoTriEmb twoTri_hInd).dualVol
      0 (AbstractSimplicialComplex.RealizationCell.vertex twoTriComplex v) :=
    fun v ↦ hPos.dualVol_pos 0 _
  have hdisj : ∀ z : Fin 6, z ∈ ({3, 4, 5} : Finset (Fin 6)) →
      z ∉ ({0, 1, 2} : Finset (Fin 6)) := by decide
  have hnot_reach : ¬ ∀ v : Fin 6, ∃ b ∈ B, twoTriComplex.oneSkeleton.Reachable v b := by
    intro hreach; obtain ⟨b, hbB, ⟨p⟩⟩ := hreach 3
    have hcomp : ∀ {x y : Fin 6}, twoTriComplex.oneSkeleton.Walk x y →
        x ∈ ({3, 4, 5} : Finset (Fin 6)) → y ∈ ({3, 4, 5} : Finset (Fin 6)) := fun {x y} w ↦ by
      induction w with
      | nil => exact id
      | @cons x z _y hadj _ ih =>
        intro hx; apply ih; obtain ⟨_, σ, hσ, hset⟩ := hadj
        exact hσ.2.elim
          (fun hL ↦ absurd (hL (by rw [← Finset.mem_coe, hset]; exact Set.mem_insert x {z}))
            (hdisj x hx))
          (fun hR ↦ hR (by rw [← Finset.mem_coe, hset]; exact Set.mem_insert_of_mem x rfl))
    have hb_right := hcomp p (by decide)
    rcases hbB with rfl | rfl | rfl <;> exact hdisj _ hb_right (by decide)
  have he1 : cotanDirichletEnergy twoTriComplex twoTriEmb twoTri_hInd u₁ = 0 := by
    simp [cotanDirichletEnergy_def, u₁]
  have he2 : cotanDirichletEnergy twoTriComplex twoTriEmb twoTri_hInd u₂ = 0 := by
    rw [cotanDirichletEnergy_def, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · have hlt3 : ∀ z ∈ ({0, 1, 2} : Finset (Fin 6)), (z : ℕ) < 3 := by decide
      have hge3 : ∀ z ∈ ({3, 4, 5} : Finset (Fin 6)), ¬ (z : ℕ) < 3 := by decide
      rcases twoTriCell_cases t with h1 | h2
      · simp [u₂, hlt3 _ (h1 ▸ t.vertexEmbedding_mem i), hlt3 _ (h1 ▸ t.vertexEmbedding_mem j)]
      · simp [u₂, hge3 _ (h2 ▸ t.vertexEmbedding_mem i), hge3 _ (h2 ▸ t.vertexEmbedding_mem j)]
    · rfl
  have hmin1 : IsDirichletMinimizer twoTriComplex twoTriEmb twoTri_hInd B g u₁ := ⟨fun _ _ ↦ rfl,
    fun v _ ↦ by rw [he1]; exact cotanDirichletEnergy_nonneg _ _ _ hNonObtuse v⟩
  have hu2B : ∀ b ∈ B, u₂ b = g b := fun b hb ↦ by rcases hb with rfl | rfl | rfl <;> simp [u₂, g]
  have hmin2 : IsDirichletMinimizer twoTriComplex twoTriEmb twoTri_hInd B g u₂ := ⟨hu2B,
    fun v _ ↦ by rw [he2]; exact cotanDirichletEnergy_nonneg _ _ _ hNonObtuse v⟩
  have hharm : ∀ w : Fin 6 → ℝ, (∀ b ∈ B, w b = g b) →
      IsDirichletMinimizer twoTriComplex twoTriEmb twoTri_hInd B g w →
      IsDiscreteHarmonicOn twoTriComplex twoTriEmb twoTri_hInd B w := fun w hwB hm ↦
    ((cotanDirichlet_eulerLagrange_iff _ _ twoTri_hInd hNonObtuse hDualPos B g w hwB).2.mp
      ((cotanDirichlet_eulerLagrange_iff _ _ twoTri_hInd hNonObtuse hDualPos B g w hwB).1.mp hm.2))
  refine ⟨twoTriComplex, twoTriEmb, twoTri_hInd, B, g, ⟨0, by simp [B]⟩, hnot_reach,
    hNonObtuse, hPos, u₁, u₂, fun h ↦ by have h3 := congrFun h 3; norm_num [u₁, u₂] at h3,
    hmin1, hmin2, hharm u₁ (fun _ _ ↦ rfl) hmin1, hharm u₂ hu2B hmin2⟩

end SharpnessWitnesses

end PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds
