module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Geometry.Euclidean.RigidMotion

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# General Stress Divergence Integration by Parts and Infinitesimal Rigid Motion Rigidity

Reusable mathematical infrastructure in `Elasticity` for general (possibly non-symmetric)
matrix-field divergence integration by parts on bounded sets of locally finite perimeter,
Euclidean ball finite perimeter, and infinitesimal rigid-motion kernel rigidity (Liouville /
Killing theorem):

1. **General matrix-field divergence integration by parts**:
   pointwise divergence identity `Elasticity.spatialDiv_apply_transpose_toEuclideanLin` for any
   entrywise differentiable matrix field `σ` and differentiable vector field `v`, De Giorgi–
   Gauss–Green integration by parts
   `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix`
   without symmetry assumptions on `σ`, and mixed-boundary partition vanishing
   `Elasticity.integral_reducedBoundary_eq_zero_of_partition` /
   `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix_of_partition`.
2. **Euclidean ball finite perimeter**:
   `Elasticity.hasLocallyFinitePerimeterOn_ball` showing every open ball `Metric.ball c R`
   (`0 < R`) in a finite-dimensional real inner product space has locally finite perimeter on `⊤`.
3. **Infinitesimal rigid motion rigidity (Liouville / Korn kernel theorem)**:
   vanishing of all second partial derivatives
   `Elasticity.partialDeriv_partialDeriv_eq_zero_of_symmGrad_eq_zero`,
   affine skew-symmetric representation on connected open sets
   `Elasticity.exists_affine_skew_of_symmGrad_eq_zero` and up to the closure
   `Elasticity.exists_affine_skew_of_symmGrad_eq_zero_closure`, bridges to
   `EuclideanGeometry.IsInfinitesimalRigidMotion`
   (`Elasticity.isSkewSymmetricLinearMap_toEuclideanLin_of_transpose_eq_neg`,
   `Elasticity.isInfinitesimalRigidMotion_of_skew_affine`,
   `Elasticity.exists_isInfinitesimalRigidMotion_eqOn_of_symmGrad_eq_zero`),
   codimension-one skew-matrix vanishing
   `Elasticity.skew_matrix_eq_zero_of_mulVec_eq_zero_on_codim_le_one`,
   affinely independent point uniqueness
   `Elasticity.affine_skew_eq_zero_of_eq_zero_affineIndependent`
   and `Elasticity.eq_zero_of_symmGrad_eq_zero_of_affineIndependent`, and existence of `d`
   affinely independent points on any nonempty open sphere patch
   `Elasticity.exists_affineIndependent_of_nonempty_open_sphere` together with ball uniqueness
   `Elasticity.eq_zero_of_symmGrad_eq_zero_on_ball_of_open_sphere`.
4. **Nontrivial `Fin 2` and `Fin 3` witnesses**:
   nontrivial planar spin field
   `Elasticity.planarRigidRotation_symmGrad_eq_zero_and_gradMatrix_ne_zero`,
   ball open-sphere uniqueness witnesses `Elasticity.ball_fin_two_open_sphere_uniqueness` and
   `Elasticity.ball_fin_three_open_sphere_uniqueness`, and 3D `z`-axis sharpness counterexample
   `Elasticity.rigidRotation_fin_three_vanishes_on_zAxis_ne_zero`.

## Main declarations

- `Elasticity.spatialDiv_apply_transpose_toEuclideanLin`,
  `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix`,
  `Elasticity.integral_reducedBoundary_eq_zero_of_partition`,
  `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix_of_partition`.
- `Elasticity.hasLocallyFinitePerimeterOn_ball`.
- `Elasticity.partialDeriv_partialDeriv_eq_zero_of_symmGrad_eq_zero`,
  `Elasticity.exists_affine_skew_of_symmGrad_eq_zero`,
  `Elasticity.exists_affine_skew_of_symmGrad_eq_zero_closure`,
  `Elasticity.isSkewSymmetricLinearMap_toEuclideanLin_of_transpose_eq_neg`,
  `Elasticity.isInfinitesimalRigidMotion_of_skew_affine`,
  `Elasticity.exists_isInfinitesimalRigidMotion_eqOn_of_symmGrad_eq_zero`,
  `Elasticity.skew_matrix_eq_zero_of_mulVec_eq_zero_on_codim_le_one`,
  `Elasticity.affine_skew_eq_zero_of_eq_zero_affineIndependent`,
  `Elasticity.eq_zero_of_symmGrad_eq_zero_of_affineIndependent`,
  `Elasticity.exists_affineIndependent_of_nonempty_open_sphere`,
  `Elasticity.eq_zero_of_symmGrad_eq_zero_on_ball_of_open_sphere`.
- `Elasticity.planarRigidRotation_symmGrad_eq_zero_and_gradMatrix_ne_zero`,
  `Elasticity.ball_fin_two_open_sphere_uniqueness`,
  `Elasticity.ball_fin_three_open_sphere_uniqueness`,
  `Elasticity.rigidRotation_fin_three_vanishes_on_zAxis_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace Elasticity

open InnerProductSpace Matrix MeasureTheory Metric Module PaperLib.Analysis.PDE Set TauCeti
  TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. General Matrix-Field Divergence Integration by Parts -/

section GeneralDivergenceIBP

variable {d : ℕ}

private lemma integrableOn_of_continuousOn_closure {F : Type*} [NormedAddCommGroup F]
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs_bdd : Bornology.IsBounded s) (hsub : closure s ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContinuousOn f U) :
    IntegrableOn f s volume :=
  ((hf.mono hsub).integrableOn_compact hs_bdd.isCompact_closure).mono_set subset_closure

private lemma nullMeasurableSet_of_perimeter {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) : NullMeasurableSet s volume := by
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    hs.nullMeasurableSet_restrict

/-- Pointwise divergence identity for a general (not necessarily symmetric) matrix field `σ`
contracted via its transpose against a vector field `v`:
`spatialDiv (fun y ↦ (σ y)ᵀ.toEuclideanLin (v y)) x =
  ⟪divMatrix σ x, v x⟫_ℝ + ⟪σ x, gradMatrix v x⟫_ℝ`. -/
theorem spatialDiv_apply_transpose_toEuclideanLin
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hσ_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hv_diff : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ (σ y)ᵀ.toEuclideanLin (v y)) x =
      ⟪divMatrix σ x, v x⟫_ℝ + ⟪σ x, gradMatrix v x⟫_ℝ := by
  have hvi : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv_diff
  rw [spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct,
    frobenius_real_inner_eq_sum_mul]
  simp only [star_trivial, dotProduct, divMatrix_apply, gradMatrix_apply]
  have hcoord : ∀ j : Fin d,
      partialDeriv j (fun y ↦ (σ y)ᵀ.toEuclideanLin (v y) j) x =
        ∑ i : Fin d, (partialDeriv j (fun y ↦ σ y i j) x * v x i +
          σ x i j * partialDeriv j (fun y ↦ v y i) x) := by
    intro j
    have hfun : (fun y ↦ (σ y)ᵀ.toEuclideanLin (v y) j) =
        fun y ↦ ∑ i : Fin d, σ y i j * v y i := by
      funext y
      change ((σ y)ᵀ.mulVec (v y)) j = ∑ i : Fin d, σ y i j * v y i
      simp [Matrix.mulVec, dotProduct]
    have hmul_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ σ y i j * v y i) x := fun i ↦
      (hσ_diff i j).mul (hvi i)
    rw [hfun, partialDeriv_sum Finset.univ j fun i _ ↦ hmul_diff i]
    refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_fun_mul j (hσ_diff i j) (hvi i)
  simp_rw [hcoord, Finset.sum_add_distrib]
  have hterm1 : ∑ j : Fin d, ∑ i : Fin d, partialDeriv j (fun y ↦ σ y i j) x * v x i =
      ∑ i : Fin d, v x i * ∑ j : Fin d, partialDeriv j (fun y ↦ σ y i j) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hterm2 : ∑ j : Fin d, ∑ i : Fin d, σ x i j * partialDeriv j (fun y ↦ v y i) x =
      ∑ i : Fin d, ∑ j : Fin d, σ x i j * partialDeriv j (fun y ↦ v y i) x :=
    Finset.sum_comm
  rw [hterm1, hterm2]

/-- **General matrix-field integration by parts on bounded sets of locally finite perimeter**:
without any symmetry hypothesis on `σ`, for `σ ∈ C¹(U; M_{d × d}(ℝ))` and `v ∈ C¹(U; ℝ^d)` on an
open neighborhood `U` of `closure Ω`,
`-(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) = (∫ x in Ω, ⟪σ x, gradMatrix v x⟫_ℝ) -
  ∫ y in reducedBoundary volume ⊤ Ω,
    ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1]`. -/
theorem neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hv : ContDiffOn ℝ 1 v U) :
    -(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) =
      (∫ x in Ω, ⟪σ x, gradMatrix v x⟫_ℝ) -
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] := by
  have hsm := nullMeasurableSet_of_perimeter hΩ
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (σ y)ᵀ.toEuclideanLin (v y)
  have hσij_cd : ∀ i j : Fin d, ContDiffOn ℝ 1 (fun y ↦ σ y i j) U := fun i j ↦ by
    let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact ev.contDiff.contDiffOn.comp hσ (mapsTo_univ _ _)
  have hvi_cd : ∀ i : Fin d, ContDiffOn ℝ 1 (fun y ↦ v y i) U := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv (mapsTo_univ _ _)
  have hφ_cd : ContDiffOn ℝ 1 φ U := by
    have hcoord : ContDiffOn ℝ 1 (fun y (j : Fin d) ↦ ∑ i : Fin d, σ y i j * v y i) U :=
      contDiffOn_pi.mpr fun j ↦ ContDiffOn.sum fun i _ ↦ (hσij_cd i j).mul (hvi_cd i)
    have heq : φ = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm ∘
        (fun y (j : Fin d) ↦ ∑ i : Fin d, σ y i j * v y i) := by
      funext y
      ext j
      change ((σ y)ᵀ.mulVec (v y)) j = ∑ i : Fin d, σ y i j * v y i
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact (WithLp.linearEquiv 2 ℝ
      (Fin d → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn.comp
      hcoord (mapsTo_univ _ _)
  have hdivσ_cont : ContinuousOn (divMatrix σ) U := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ (ContDiffOn.sum fun j _ ↦
      ContDiffOn.partialDeriv (hσij_cd i j) hU (m := 0) (by norm_num) j).continuousOn
  have hgrad_cont : ContinuousOn (gradMatrix v) U := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hij := (ContDiffOn.partialDeriv (hvi_cd i) hU (m := 0) (by norm_num) j).continuousOn
    simpa only [gradMatrix_apply] using hij
  have hint1 : IntegrableOn (fun x ↦ ⟪divMatrix σ x, v x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hsub (hdivσ_cont.inner hv.continuousOn)
  have hint2 : IntegrableOn (fun x ↦ ⟪σ x, gradMatrix v x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hsub (hσ.continuousOn.inner hgrad_cont)
  have hGG := integral_spatialDiv_eq_integral_inner_outerNormal hΩ hΩ_bdd hU hsub hφ_cd
  have hpt : ∫ x in Ω, spatialDiv φ x =
      ∫ x in Ω, (⟪divMatrix σ x, v x⟫_ℝ + ⟪σ x, gradMatrix v x⟫_ℝ) := by
    refine setIntegral_congr_ae₀ hsm ?_
    filter_upwards with x hx
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hσ_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ σ y i j) x := fun i j ↦
      ((hσij_cd i j).contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hv_diff : DifferentiableAt ℝ v x :=
      (hv.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    exact spatialDiv_apply_transpose_toEuclideanLin hσ_diff hv_diff
  have hbdy_eq :
      (∫ y in reducedBoundary volume ⊤ Ω, ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1]) =
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] := by
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, φ]
    change (outerNormal volume ⊤ Ω y).ofLp ⬝ᵥ (σ y)ᵀ.mulVec (v y).ofLp =
      (v y).ofLp ⬝ᵥ (σ y).mulVec (outerNormal volume ⊤ Ω y).ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rw [hpt, integral_add hint1 hint2, hbdy_eq] at hGG
  linarith

/-- Partition vanishing on the reduced boundary: if `Γu ∪ Γs = reducedBoundary volume ⊤ Ω`, `v`
vanishes on `Γu`, and the traction `(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y)` vanishes on
`Γs`, then the boundary traction integral over `reducedBoundary volume ⊤ Ω` equals `0`. -/
theorem integral_reducedBoundary_eq_zero_of_partition
    {Ω Γu Γs : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : Γu ∪ Γs = reducedBoundary volume ⊤ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv_zero : ∀ y ∈ Γu, v y = 0)
    (htrac_zero : ∀ y ∈ Γs, (σ y).toEuclideanLin (outerNormal volume ⊤ Ω y) = 0) :
    ∫ y in reducedBoundary volume ⊤ Ω,
      ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hy_union : y ∈ Γu ∪ Γs := hpart ▸ hy
  rcases hy_union with hyu | hys
  · rw [hv_zero y hyu, inner_zero_right]
  · rw [htrac_zero y hys, inner_zero_left]

/-- Mixed-boundary integration by parts for a general (possibly non-symmetric) matrix field `σ`:
when `Γu ∪ Γs = reducedBoundary volume ⊤ Ω` with `v = 0` on `Γu` and
`(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y) = 0` on `Γs`,
`-(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) = ∫ x in Ω, ⟪σ x, gradMatrix v x⟫_ℝ`. -/
theorem neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix_of_partition
    {Ω U Γu Γs : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (hpart : Γu ∪ Γs = reducedBoundary volume ⊤ Ω)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hv : ContDiffOn ℝ 1 v U)
    (hv_zero : ∀ y ∈ Γu, v y = 0)
    (htrac_zero : ∀ y ∈ Γs, (σ y).toEuclideanLin (outerNormal volume ⊤ Ω y) = 0) :
    -(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) = ∫ x in Ω, ⟪σ x, gradMatrix v x⟫_ℝ := by
  have h := neg_integral_inner_divMatrix_eq_integral_inner_gradMatrix hΩ hΩ_bdd hU hsub hσ hv
  have hbdy := integral_reducedBoundary_eq_zero_of_partition hpart hv_zero htrac_zero
  linarith

end GeneralDivergenceIBP

/-! ### 2. Public Euclidean Ball Finite-Perimeter Helper -/

section BallPerimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every open Euclidean ball `Metric.ball c R` (`0 < R`) in a finite-dimensional real inner
product space `E` has locally finite perimeter on `(⊤ : Opens E)`. -/
theorem hasLocallyFinitePerimeterOn_ball (c : E) {R : ℝ} (hR : 0 < R) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (Metric.ball c R) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
    rw [TauCeti.perimeter_ball hR]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne

end BallPerimeter

/-! ### 3. Infinitesimal Rigid Motion Rigidity (Liouville / Korn Kernel Theorem) -/

section RigidMotionRigidity

variable {d : ℕ}

/-- **Liouville / Killing second-derivative vanishing**: if `u` is `C²` on an open set
`Ω ⊆ ℝ^d` and `symmGrad u = 0` on `Ω`, then all second partial derivatives of every component of
`u` vanish throughout `Ω`. -/
theorem partialDeriv_partialDeriv_eq_zero_of_symmGrad_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) (hε : ∀ x ∈ Ω, symmGrad u x = 0) :
    ∀ x ∈ Ω, ∀ i j k : Fin d, partialDeriv j (partialDeriv k (fun y ↦ u y i)) x = 0 := by
  intro x hx i j k
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hcoord_cd : ∀ a : Fin d, ContDiffAt ℝ 2 (fun y ↦ u y a) x := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp x hux
  have hderiv_diff : ∀ a b : Fin d, DifferentiableAt ℝ (partialDeriv b (fun y ↦ u y a)) x :=
    fun a b ↦ (ContDiffAt.partialDeriv (hcoord_cd a) (m := 1) (by norm_num) b).differentiableAt
      one_ne_zero
  let D : Fin d → Fin d → Fin d → ℝ :=
    fun a b c ↦ partialDeriv c (partialDeriv b (fun y ↦ u y a)) x
  have hanti : ∀ a b c : Fin d, D a b c = -D b a c := by
    intro a b c
    have hev : (fun y ↦ partialDeriv b (fun z ↦ u z a) y +
        partialDeriv a (fun z ↦ u z b) y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have h0 : symmGrad u y a b = 0 := by rw [hε y hy]; rfl
      rw [symmGrad_apply] at h0
      rw [Pi.zero_apply]
      linarith
    have hsum0 : D a b c + D b a c = 0 := by
      calc D a b c + D b a c
          = partialDeriv c (fun y ↦ partialDeriv b (fun z ↦ u z a) y +
              partialDeriv a (fun z ↦ u z b) y) x :=
            (partialDeriv_add c (hderiv_diff a b) (hderiv_diff b a)).symm
        _ = partialDeriv c (0 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
            partialDeriv_congr_nhds c hev
        _ = 0 := partialDeriv_zero c x
    linarith
  have hsym : ∀ a b c : Fin d, D a b c = D a c b := fun a b c ↦
    partialDeriv_comm (hcoord_cd a) c b
  have hbraid : D i k j = -D i k j := calc
    D i k j = -D k i j := hanti i k j
    _ = -D k j i := by rw [hsym k i j]
    _ = D j k i := by rw [hanti k j i, neg_neg]
    _ = D j i k := hsym j k i
    _ = -D i j k := hanti j i k
    _ = -D i k j := by rw [hsym i j k]
  change D i k j = 0
  linarith

private lemma fderiv_eq_zero_of_forall_partialDeriv_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin d, partialDeriv k f x = 0) : fderiv ℝ f x = 0 := by
  ext1 v
  have hv : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, ← partialDeriv_apply, hf k, smul_zero]

/-- **Infinitesimal rigid motion characterization (Liouville / Killing theorem)**: if `Ω ⊆ ℝ^d`
is open and preconnected, `u ∈ C²(Ω; ℝ^d)`, and `symmGrad u = 0` on `Ω`, then there exist
`a : EuclideanSpace ℝ (Fin d)` and a skew-symmetric matrix `B : Matrix (Fin d) (Fin d) ℝ`
(`Bᵀ = -B`) such that `u x = a + B.toEuclideanLin x` for all `x ∈ Ω`. -/
theorem exists_affine_skew_of_symmGrad_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) (hε : ∀ x ∈ Ω, symmGrad u x = 0) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ),
      Bᵀ = -B ∧ ∀ x ∈ Ω, u x = a + B.toEuclideanLin x := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, by simp, fun _ hx ↦ hx.elim⟩
  have hsecond := partialDeriv_partialDeriv_eq_zero_of_symmGrad_eq_zero hΩ hu hε
  have hgrad_const : ∀ i k : Fin d, ∀ x ∈ Ω,
      partialDeriv k (fun y ↦ u y i) x = partialDeriv k (fun y ↦ u y i) x₀ := by
    intro i k x hx
    have hcd2 : ContDiffOn ℝ 2 (fun y ↦ u y i) Ω :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (mapsTo_univ _ _)
    have hcd1 : ContDiffOn ℝ 1 (partialDeriv k (fun y ↦ u y i)) Ω :=
      ContDiffOn.partialDeriv hcd2 hΩ (m := 1) (by norm_num) k
    exact IsOpen.is_const_of_fderiv_eq_zero hΩ hconn (hcd1.differentiableOn one_ne_zero)
      (fun y hy ↦ fderiv_eq_zero_of_forall_partialDeriv_eq_zero fun j ↦ hsecond y hy i j k)
      hx hx₀
  let B : Matrix (Fin d) (Fin d) ℝ := gradMatrix u x₀
  have hB_skew : Bᵀ = -B := by
    ext i j
    have h0 : symmGrad u x₀ j i = 0 := by rw [hε x₀ hx₀]; rfl
    rw [symmGrad_apply] at h0
    simp only [transpose_apply, Matrix.neg_apply, B, gradMatrix_apply]
    linarith
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ u y - B.toEuclideanLin y
  have hw_diff : DifferentiableOn ℝ w Ω :=
    (hu.differentiableOn (by norm_num)).sub
      B.toEuclideanLin.toContinuousLinearMap.differentiable.differentiableOn
  have hw_fderiv : ∀ x ∈ Ω, fderiv ℝ w x = 0 := fun x hx ↦ by
    refine fderiv_eq_zero_of_forall_partialDeriv_eq_zero fun k ↦ ?_
    have hux : DifferentiableAt ℝ u x :=
      (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
    have hBx : DifferentiableAt ℝ (fun y ↦ B.toEuclideanLin y) x :=
      B.toEuclideanLin.toContinuousLinearMap.differentiableAt
    have hwx : DifferentiableAt ℝ w x := hux.sub hBx
    ext i
    have hwi : (fun y ↦ w y i) = fun y ↦ u y i - (B.toEuclideanLin y) i := rfl
    have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hux
    have hBi : DifferentiableAt ℝ (fun y ↦ (B.toEuclideanLin y) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hBx
    rw [← partialDeriv_proj k i hwx, hwi, partialDeriv_sub k hui hBi,
      hgrad_const i k x hx]
    have hB_grad := congrFun (congrFun (gradMatrix_toEuclideanLin B x) i) k
    rw [gradMatrix_apply] at hB_grad
    rw [hB_grad]
    simp [B, gradMatrix_apply]
  refine ⟨w x₀, B, hB_skew, fun x hx ↦ ?_⟩
  have hwx : w x = w x₀ := IsOpen.is_const_of_fderiv_eq_zero hΩ hconn hw_diff hw_fderiv hx hx₀
  calc u x = w x + B.toEuclideanLin x := (sub_add_cancel _ _).symm
    _ = w x₀ + B.toEuclideanLin x := by rw [hwx]

/-- Extension of `exists_affine_skew_of_symmGrad_eq_zero` to `closure Ω` when `u` is continuous
on `closure Ω`. -/
theorem exists_affine_skew_of_symmGrad_eq_zero_closure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hε : ∀ x ∈ Ω, symmGrad u x = 0) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ),
      Bᵀ = -B ∧ ∀ x ∈ closure Ω, u x = a + B.toEuclideanLin x := by
  obtain ⟨a, B, hB_skew, hΩ_eq⟩ := exists_affine_skew_of_symmGrad_eq_zero hΩ hconn hu hε
  refine ⟨a, B, hB_skew, fun x hx ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ a + B.toEuclideanLin y
  have hg_cont : Continuous g :=
    continuous_const.add B.toEuclideanLin.toContinuousLinearMap.continuous
  have hdiff_cont : ContinuousOn (fun y ↦ u y - g y) (closure Ω) :=
    hu_cont.sub hg_cont.continuousOn
  have hclosed :
      IsClosed (closure Ω ∩ (fun y ↦ u y - g y) ⁻¹' {(0 : EuclideanSpace ℝ (Fin d))}) :=
    hdiff_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hsub : Ω ⊆ closure Ω ∩ (fun y ↦ u y - g y) ⁻¹' {(0 : EuclideanSpace ℝ (Fin d))} :=
    fun y hy ↦ ⟨subset_closure hy, by simp [g, hΩ_eq y hy]⟩
  have hmem := (closure_minimal hsub hclosed hx).2
  simpa [g, sub_eq_zero] using hmem

private lemma inner_toEuclideanLin_skew {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪B.toEuclideanLin x, y⟫_ℝ = -⟪x, B.toEuclideanLin y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change y.ofLp ⬝ᵥ B.mulVec x.ofLp = -(B.mulVec y.ofLp ⬝ᵥ x.ofLp)
  rw [dotProduct_mulVec, ← mulVec_transpose, hB, neg_mulVec, neg_dotProduct]

/-- A skew-symmetric real `d × d` matrix (`Bᵀ = -B`) induces a skew-symmetric linear operator
`EuclideanGeometry.IsSkewSymmetricLinearMap B.toEuclideanLin`. -/
theorem isSkewSymmetricLinearMap_toEuclideanLin_of_transpose_eq_neg
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B) :
    EuclideanGeometry.IsSkewSymmetricLinearMap B.toEuclideanLin :=
  fun x y ↦ by rw [inner_toEuclideanLin_skew hB, neg_add_cancel]

/-- An affine map `x ↦ a + B.toEuclideanLin x` with `Bᵀ = -B` is an infinitesimal rigid motion
in the sense of `EuclideanGeometry.IsInfinitesimalRigidMotion`. -/
theorem isInfinitesimalRigidMotion_of_skew_affine (a : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B) :
    EuclideanGeometry.IsInfinitesimalRigidMotion (fun x ↦ a + B.toEuclideanLin x) := by
  simpa only [add_comm a] using
    EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const
      (isSkewSymmetricLinearMap_toEuclideanLin_of_transpose_eq_neg hB) a

/-- Every `C²` zero-strain field `u` on a connected open set `Ω ⊆ ℝ^d` agrees on `Ω` with a
global `EuclideanGeometry.IsInfinitesimalRigidMotion`. -/
theorem exists_isInfinitesimalRigidMotion_eqOn_of_symmGrad_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) (hε : ∀ x ∈ Ω, symmGrad u x = 0) :
    ∃ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      EuclideanGeometry.IsInfinitesimalRigidMotion v ∧ ∀ x ∈ Ω, u x = v x := by
  obtain ⟨a, B, hB, hΩ_eq⟩ := exists_affine_skew_of_symmGrad_eq_zero hΩ hconn hu hε
  exact ⟨fun x ↦ a + B.toEuclideanLin x, isInfinitesimalRigidMotion_of_skew_affine a hB, hΩ_eq⟩

/-- A skew-symmetric real `d × d` matrix whose Euclidean linear action vanishes on a subspace `W`
with `Module.finrank ℝ Wᗮ ≤ 1` must be zero. -/
theorem skew_matrix_eq_zero_of_mulVec_eq_zero_on_codim_le_one
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hcodim : Module.finrank ℝ Wᗮ ≤ 1)
    (hvan : ∀ w ∈ W, B.toEuclideanLin w = 0) :
    B = 0 := by
  have hB_orth : ∀ z ∈ Wᗮ, B.toEuclideanLin z = 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz_ne
    · simp
    have hBz_mem : B.toEuclideanLin z ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [real_inner_comm, inner_toEuclideanLin_skew hB, hvan w hw, inner_zero_right, neg_zero]
    have hz_sub_ne : (⟨z, hz⟩ : Wᗮ) ≠ 0 := fun h ↦ hz_ne (congrArg Subtype.val h)
    have hspan_top : Submodule.span ℝ ({(⟨z, hz⟩ : Wᗮ)} : Set Wᗮ) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [finrank_span_singleton hz_sub_ne]
      exact hcodim
    have hmem_span : (⟨B.toEuclideanLin z, hBz_mem⟩ : Wᗮ) ∈
        Submodule.span ℝ ({(⟨z, hz⟩ : Wᗮ)} : Set Wᗮ) := hspan_top ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hcz : c • z = B.toEuclideanLin z := congrArg Subtype.val hc
    have hself : ⟪B.toEuclideanLin z, z⟫_ℝ = 0 := by
      have h1 := inner_toEuclideanLin_skew hB z z
      rw [real_inner_comm (B.toEuclideanLin z) z] at h1
      linarith
    rw [← hcz, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at hself
    have hc0 : c = 0 := hself.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne))
    rw [← hcz, hc0, zero_smul]
  have hlin_zero : B.toEuclideanLin = 0 := by
    ext x
    have hx : x ∈ W ⊔ Wᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      exact Submodule.mem_top
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hx
    rw [← hwz, map_add, hvan w hw, hB_orth z hz, add_zero, LinearMap.zero_apply]
  exact Matrix.toEuclideanLin.injective (by simpa only [map_zero] using hlin_zero)

/-- An infinitesimal rigid motion `x ↦ a + B.toEuclideanLin x` (`Bᵀ = -B`) vanishing at `d`
affinely independent points in `ℝ^d` must satisfy `a = 0` and `B = 0`. -/
theorem affine_skew_eq_zero_of_eq_zero_affineIndependent
    {a : EuclideanSpace ℝ (Fin d)} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : Bᵀ = -B) {p : Fin d → EuclideanSpace ℝ (Fin d)}
    (hp : AffineIndependent ℝ p) (hvan : ∀ k : Fin d, a + B.toEuclideanLin (p k) = 0) :
    a = 0 ∧ B = 0 := by
  cases d with
  | zero => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n =>
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      Submodule.span ℝ (Set.range fun k : {k : Fin (n + 1) // k ≠ 0} ↦ p k - p 0)
    have hlin : LinearIndependent ℝ (fun k : {k : Fin (n + 1) // k ≠ 0} ↦ p k - p 0) := by
      simpa only [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hp
    have hfin_W : Module.finrank ℝ W = n := by
      rw [finrank_span_eq_card hlin]
      have h1 : Fintype.card {k : Fin (n + 1) // k = 0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
      have hcompl : Fintype.card {k : Fin (n + 1) // k ≠ 0} = Fintype.card (Fin (n + 1)) - 1 := by
        rw [Fintype.card_subtype_compl, h1]
      rw [hcompl, Fintype.card_fin]
      omega
    have hcodim : Module.finrank ℝ Wᗮ ≤ 1 := by
      have hadd := W.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hfin_W] at hadd
      omega
    have hvan_W : ∀ w ∈ W, B.toEuclideanLin w = 0 := by
      intro w hw
      refine Submodule.span_induction (fun z hz ↦ ?_) (map_zero _)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
      obtain ⟨k, rfl⟩ := hz
      rw [map_sub, sub_eq_zero]
      have hk := eq_neg_of_add_eq_zero_right (hvan k)
      have h0 := eq_neg_of_add_eq_zero_right (hvan 0)
      rw [hk, h0]
    have hB0 : B = 0 := skew_matrix_eq_zero_of_mulVec_eq_zero_on_codim_le_one hB hcodim hvan_W
    have ha0 : a = 0 := by
      have h0 := hvan 0
      rwa [hB0, map_zero, LinearMap.zero_apply, add_zero] at h0
    exact ⟨ha0, hB0⟩

/-- **Boundary-point rigidity for zero-strain fields**: if `u` is `C²` on an open preconnected
domain `Ω ⊆ ℝ^d`, continuous on `closure Ω`, satisfies `symmGrad u = 0` on `Ω`, and vanishes at
`d` affinely independent points in `closure Ω`, then `u = 0` everywhere on `closure Ω`. -/
theorem eq_zero_of_symmGrad_eq_zero_of_affineIndependent
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hε : ∀ x ∈ Ω, symmGrad u x = 0)
    (hpin : ∃ p : Fin d → EuclideanSpace ℝ (Fin d),
      AffineIndependent ℝ p ∧ ∀ k : Fin d, p k ∈ closure Ω ∧ u (p k) = 0) :
    ∀ x ∈ closure Ω, u x = 0 := by
  obtain ⟨a, B, hB_skew, hcl⟩ :=
    exists_affine_skew_of_symmGrad_eq_zero_closure hΩ hconn hu hu_cont hε
  obtain ⟨p, hp_ind, hp_mem⟩ := hpin
  obtain ⟨rfl, rfl⟩ := affine_skew_eq_zero_of_eq_zero_affineIndependent hB_skew hp_ind
    fun k ↦ by rw [← hcl (p k) (hp_mem k).1]; exact (hp_mem k).2
  intro x hx
  simp [hcl x hx]

/-- Any nonempty open subset of a positive-radius Euclidean sphere in `ℝ^d` (`1 ≤ d`) contains `d`
affinely independent points. -/
theorem exists_affineIndependent_of_nonempty_open_sphere
    (hd : 1 ≤ d) {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hne : (V ∩ Metric.sphere c R).Nonempty) :
    ∃ p : Fin d → EuclideanSpace ℝ (Fin d),
      AffineIndependent ℝ p ∧ ∀ k : Fin d, p k ∈ V ∩ Metric.sphere c R := by
  obtain ⟨x₀, hx₀V, hx₀S⟩ := hne
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx₀V)
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let u₀ : EuclideanSpace ℝ (Fin d) := R⁻¹ • (x₀ - c)
  have hx₀_norm : ‖x₀ - c‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hx₀S
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, abs_of_pos hR, hx₀_norm, inv_mul_cancel₀ hR.ne']
  have he₀S : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_sphere_zero_iff_norm.mpr he₀_norm
  have hu₀S : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_sphere_zero_iff_norm.mpr hu₀_norm
  obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (⟨e₀, he₀S⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (⟨u₀, hu₀S⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hQ_apply : Q e₀ = u₀ := by
    have h := congrArg Subtype.val hQ
    simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using h
  let b : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ Q (EuclideanSpace.single k (1 : ℝ))
  have hb_inner : ∀ i j : Fin d, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    simp only [b, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij, Ne.symm hij]
  have hb_norm : ∀ i : Fin d, ‖b i‖ = 1 := fun i ↦ by
    have h1 : ‖b i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hb_inner i i]; simp
    nlinarith [norm_nonneg (b i)]
  let t : ℝ := min (1 / 2) (δ / (4 * R))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht_le : t ≤ δ / (4 * R) := min_le_right _ _
  let ct : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  let st : ℝ := (2 * t) / (1 + t ^ 2)
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hst_pos : 0 < st := div_pos (by linarith) hden_pos
  have hcs : ct ^ 2 + st ^ 2 = 1 := by
    dsimp only [ct, st]
    field_simp
    ring
  have hcs_diff : (ct - 1) ^ 2 + st ^ 2 ≤ 4 * t ^ 2 := by
    have hid : (ct - 1) ^ 2 + st ^ 2 = (4 * t ^ 2) / (1 + t ^ 2) := by
      dsimp only [ct, st]
      field_simp
      ring
    rw [hid]
    exact div_le_self (by positivity) (by linarith [sq_nonneg t])
  let y : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦
    if k = i₀ then R • b i₀ else R • (ct • b i₀ + st • b k)
  let p : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ c + y k
  have hy_norm : ∀ k : Fin d, ‖y k‖ = R := fun k ↦ by
    by_cases hk : k = i₀
    · simp [y, hk, norm_smul, abs_of_pos hR, hb_norm]
    · have hcomb : ‖ct • b i₀ + st • b k‖ = 1 := by
        have hsq : ‖ct • b i₀ + st • b k‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, hb_norm i₀, hb_norm k, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
            real_inner_smul_right, hb_inner i₀ k]
          simp only [Ne.symm hk, ↓reduceIte]
          linarith
        nlinarith [norm_nonneg (ct • b i₀ + st • b k)]
      simp only [y, hk, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg hR.le, hcomb, mul_one]
  have hp_mem : ∀ k : Fin d, p k ∈ V ∩ Metric.sphere c R := by
    intro k
    refine ⟨hδV ?_, ?_⟩
    · by_cases hk : k = i₀
      · have hpi₀ : p k = x₀ := by
          simp only [p, y, hk, ↓reduceIte]
          change c + R • (Q e₀) = x₀
          rw [hQ_apply, smul_inv_smul₀ hR.ne', add_sub_cancel]
        rw [hpi₀]
        exact Metric.mem_ball_self hδ
      · have hbi₀ : R • b i₀ = x₀ - c := by
          change R • (Q e₀) = x₀ - c
          rw [hQ_apply, smul_inv_smul₀ hR.ne']
        have hdist_sq : dist (p k) x₀ ^ 2 ≤ (2 * R * t) ^ 2 := by
          have hsub : p k - x₀ = R • ((ct - 1) • b i₀ + st • b k) := by
            simp only [p, y, hk, ↓reduceIte]
            calc c + R • (ct • b i₀ + st • b k) - x₀
                = R • (ct • b i₀ + st • b k) - (x₀ - c) := by module
              _ = R • (ct • b i₀ + st • b k) - R • b i₀ := by rw [hbi₀]
              _ = R • ((ct - 1) • b i₀ + st • b k) := by module
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hR.le, mul_pow, norm_add_sq_real,
            norm_smul, norm_smul, hb_norm i₀, hb_norm k, mul_one, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
            hb_inner i₀ k]
          simp only [Ne.symm hk, ↓reduceIte, mul_zero, add_zero]
          calc R ^ 2 * ((ct - 1) ^ 2 + st ^ 2)
              ≤ R ^ 2 * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hcs_diff (sq_nonneg R)
            _ = (2 * R * t) ^ 2 := by ring
        have hdist_le : dist (p k) x₀ ≤ 2 * R * t :=
          (sq_le_sq₀ dist_nonneg (by positivity)).mp hdist_sq
        have hlt : dist (p k) x₀ < δ := by
          have h1 : 2 * R * t ≤ δ / 2 := by
            calc 2 * R * t ≤ 2 * R * (δ / (4 * R)) :=
                  mul_le_mul_of_nonneg_left ht_le (by positivity)
              _ = δ / 2 := by field_simp [hR.ne']; norm_num
          linarith
        exact Metric.mem_ball.mpr hlt
    · simp only [p, mem_sphere, dist_eq_norm, add_sub_cancel_left, hy_norm k]
  have hp_ind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p i₀, Fintype.linearIndependent_iff]
    intro α hsum k
    have hdot := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, b k.1⟫_ℝ) hsum
    rw [inner_zero_left, sum_inner] at hdot
    have hterm : ∀ m : {m : Fin d // m ≠ i₀},
        ⟪α m • (p m.1 -ᵥ p i₀), b k.1⟫_ℝ =
          if m = k then α k * (R * st) else 0 := fun m ↦ by
      have hvsub : p m.1 -ᵥ p i₀ = R • ((ct - 1) • b i₀ + st • b m.1) := by
        simp only [vsub_eq_sub, p, y, m.2, ↓reduceIte]
        module
      rw [hvsub, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hb_inner i₀ k.1, hb_inner m.1 k.1]
      simp only [k.2.symm, ↓reduceIte, mul_zero, zero_add]
      by_cases hmk : m = k
      · subst hmk; simp
      · have hne : m.1 ≠ k.1 := fun heq ↦ hmk (Subtype.ext heq)
        simp [hmk, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (mul_pos hR hst_pos).ne'
  exact ⟨p, hp_ind, hp_mem⟩

/-- **Sphere-patch boundary uniqueness on open Euclidean balls**: if `1 ≤ d`, `0 < R`, `V` is an
open set meeting `Metric.sphere c R`, and `u` is `C²` on `Metric.ball c R` with `symmGrad u = 0`,
continuous on `Metric.closedBall c R`, and vanishes on `V ∩ Metric.sphere c R`, then `u = 0` on
`Metric.closedBall c R`. -/
theorem eq_zero_of_symmGrad_eq_zero_on_ball_of_open_sphere
    (hd : 1 ≤ d) {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hne : (V ∩ Metric.sphere c R).Nonempty)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u (Metric.ball c R))
    (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (hε : ∀ x ∈ Metric.ball c R, symmGrad u x = 0)
    (hbdy : ∀ y ∈ V ∩ Metric.sphere c R, u y = 0) :
    ∀ x ∈ Metric.closedBall c R, u x = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hcl : closure (Metric.ball c R) = Metric.closedBall c R := closure_ball c hR.ne'
  obtain ⟨p, hp_ind, hp_mem⟩ := exists_affineIndependent_of_nonempty_open_sphere hd hR hV hne
  have hu_cl : ∀ x ∈ closure (Metric.ball c R), u x = 0 :=
    eq_zero_of_symmGrad_eq_zero_of_affineIndependent isOpen_ball (convex_ball c R).isPreconnected
      hu (hcl ▸ hu_cont) hε
      ⟨p, hp_ind, fun k ↦ ⟨hcl ▸ sphere_subset_closedBall (hp_mem k).2, hbdy (p k) (hp_mem k)⟩⟩
  intro x hx
  exact hu_cl x (hcl ▸ hx)

end RigidMotionRigidity

/-! ### 4. Nontrivial `Fin 2` and `Fin 3` Witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the infinitesimal planar rotation
`x ↦ ![-x 1, x 0]` is smooth, has identically zero symmetric gradient (`symmGrad u x = 0`), and
has nonzero gradient matrix (`gradMatrix u x ≠ 0`) everywhere. -/
theorem planarRigidRotation_symmGrad_eq_zero_and_gradMatrix_ne_zero :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
    ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin 2), symmGrad u x = 0 ∧ gradMatrix u x ≠ 0 := by
  intro u
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hu_eq : u = fun x ↦ B.toEuclideanLin x := by
    funext x
    ext i
    fin_cases i
    · change -x 1 = ∑ j : Fin 2, B 0 j * x j
      simp [B]
    · change x 0 = ∑ j : Fin 2, B 1 j * x j
      simp [B]
  have hB_skew : Bᵀ = -B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    simp [B] at h10
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hu_eq]
    exact B.toEuclideanLin.toContinuousLinearMap.contDiff
  · rw [hu_eq, symmGrad_toEuclideanLin, gradMatrix_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hB_skew]
    exact ⟨rfl, hB_ne⟩

/-- Uniqueness witness on `ball (0 : EuclideanSpace ℝ (Fin 2)) 1`: the unit ball has locally
finite perimeter and every `C²` zero-strain field continuous on `closedBall 0 1` vanishing on the
open hemisphere patch `{x | 0 < x 0} ∩ sphere 0 1` vanishes identically on `closedBall 0 1`. -/
theorem ball_fin_two_open_sphere_uniqueness :
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (Metric.ball 0 1) ∧
      IsOpen V ∧ (V ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ 2 u (Metric.ball 0 1) →
        ContinuousOn u (Metric.closedBall 0 1) →
        (∀ x ∈ Metric.ball 0 1, symmGrad u x = 0) →
        (∀ y ∈ V ∩ Metric.sphere 0 1, u y = 0) →
        ∀ x ∈ Metric.closedBall 0 1, u x = 0 := by
  intro V
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hne : (V ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp [V],
      by simp [PiLp.norm_single]⟩
  exact ⟨hasLocallyFinitePerimeterOn_ball 0 one_pos, hV_open, hne,
    fun u hu hu_cont hε hbdy ↦
      eq_zero_of_symmGrad_eq_zero_on_ball_of_open_sphere (by omega) one_pos hV_open hne
        hu hu_cont hε hbdy⟩

/-- Uniqueness witness on `ball (0 : EuclideanSpace ℝ (Fin 3)) 1`: the unit ball has locally
finite perimeter and every `C²` zero-strain field continuous on `closedBall 0 1` vanishing on the
open hemisphere patch `{x | 0 < x 0} ∩ sphere 0 1` vanishes identically on `closedBall 0 1`. -/
theorem ball_fin_three_open_sphere_uniqueness :
    let V : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 0}
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Metric.ball 0 1) ∧
      IsOpen V ∧ (V ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty ∧
      ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiffOn ℝ 2 u (Metric.ball 0 1) →
        ContinuousOn u (Metric.closedBall 0 1) →
        (∀ x ∈ Metric.ball 0 1, symmGrad u x = 0) →
        (∀ y ∈ V ∩ Metric.sphere 0 1, u y = 0) →
        ∀ x ∈ Metric.closedBall 0 1, u x = 0 := by
  intro V
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hne : (V ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp [V],
      by simp [PiLp.norm_single]⟩
  exact ⟨hasLocallyFinitePerimeterOn_ball 0 one_pos, hV_open, hne,
    fun u hu hu_cont hε hbdy ↦
      eq_zero_of_symmGrad_eq_zero_on_ball_of_open_sphere (by omega) one_pos hV_open hne
        hu hu_cont hε hbdy⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 3)`: the infinitesimal rotation around the
`z`-axis `x ↦ ![-x 1, x 0, 0]` is smooth, satisfies `symmGrad u x = 0` everywhere, vanishes along
the entire infinite `z`-axis (and hence on `2 < 3` affinely independent points in `closedBall 0 1`),
yet is nonzero at `(1 / 2, 0, 0) ∈ ball 0 1`. -/
theorem rigidRotation_fin_three_vanishes_on_zAxis_ne_zero :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
    ContDiff ℝ 2 u ∧ (∀ x : EuclideanSpace ℝ (Fin 3), symmGrad u x = 0) ∧
      (∀ t : ℝ, u (WithLp.toLp 2 ![0, 0, t]) = 0) ∧
      (∃ q : Fin 2 → EuclideanSpace ℝ (Fin 3),
        AffineIndependent ℝ q ∧ ∀ k : Fin 2, q k ∈ Metric.closedBall 0 1 ∧ u (q k) = 0) ∧
      u (WithLp.toLp 2 ![1 / 2, 0, 0]) ≠ 0 := by
  intro u
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hu_eq : u = fun x ↦ B.toEuclideanLin x := by
    funext x
    ext i
    fin_cases i
    · change -x 1 = ∑ j : Fin 3, B 0 j * x j
      simp [B]
    · change x 0 = ∑ j : Fin 3, B 1 j * x j
      simp [B]
    · change (0 : ℝ) = ∑ j : Fin 3, B 2 j * x j
      simp [B]
  have hB_skew : Bᵀ = -B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hcd : ContDiff ℝ 2 u := by
    rw [hu_eq]
    exact B.toEuclideanLin.toContinuousLinearMap.contDiff
  have hε : ∀ x : EuclideanSpace ℝ (Fin 3), symmGrad u x = 0 := fun x ↦ by
    rw [hu_eq, symmGrad_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hB_skew]
  have hz : ∀ t : ℝ, u (WithLp.toLp 2 ![0, 0, t]) = 0 := fun t ↦ by
    ext i; fin_cases i <;> simp [u]
  let q : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 0, 1]]
  have hq_ind : AffineIndependent ℝ q := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ q 0, Fintype.linearIndependent_iff]
    intro α hsum k
    have hk1 : k.1 = 1 := by
      have hk2 := k.1.isLt
      have hk0 : k.1 ≠ 0 := k.2
      omega
    have hsum1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum
    rw [Finset.sum_eq_single k] at hsum1
    · simp only [PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul,
        PiLp.zero_apply] at hsum1
      have hdiff : q k.1 2 - q 0 2 = 1 := by simp [q, hk1]
      rw [hdiff, mul_one] at hsum1
      exact hsum1
    · intro m _ hm
      have hm1 : m.1 = 1 := by
        have hm2 := m.1.isLt
        have hm0 : m.1 ≠ 0 := m.2
        omega
      exact absurd (Subtype.ext (hm1.trans hk1.symm)) hm
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hq_mem : ∀ k : Fin 2, q k ∈ Metric.closedBall 0 1 ∧ u (q k) = 0 := fun k ↦ by
    fin_cases k <;> dsimp
    · have h0 : q 0 = 0 := by ext i; fin_cases i <;> simp [q]
      rw [h0]
      exact ⟨Metric.mem_closedBall_self zero_le_one, hz 0⟩
    · refine ⟨?_, hz 1⟩
      rw [mem_closedBall_zero_iff]
      have hq1 : q 1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [q, EuclideanSpace.single]
      rw [hq1, PiLp.norm_single, norm_one]
  have hne : u (WithLp.toLp 2 ![1 / 2, 0, 0]) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp [u] at h1
  exact ⟨hcd, hε, hz, ⟨q, hq_ind, hq_mem⟩, hne⟩

end Witnesses

end Elasticity

end
