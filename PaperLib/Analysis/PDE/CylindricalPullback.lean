/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.FermiChart
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryStraightening
import PaperLib.Analysis.NonlinearParabolicRegularity.DivergenceC1Regularity
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cylindrical Boundary-Chart Pullbacks of Divergence-Form Elliptic Operators

Pullbacks of scalar weighted divergence-form elliptic operators `c(y) • I` and weak mixed-boundary
critical points under cylindrical boundary-flattening charts, together with the cylindrical lift
of cross-sectional `C²` Fermi charts (`CrossFermiChart`), their pulled-back principal coefficient
matrices, reflection symmetries, uniform ellipticity, and `1/2`-Hölder regularity under standard
Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.CrossFermiChart.cylΦ`, `PaperLib.Analysis.PDE.CrossFermiChart.cylΨ`:
  cylindrical lift of a cross-sectional Fermi chart and its inverse fixing the axial coordinate.
* `PaperLib.Analysis.PDE.CrossFermiChart.cylTubeBig`,
  `PaperLib.Analysis.PDE.CrossFermiChart.cylTube`,
  `PaperLib.Analysis.PDE.CrossFermiChart.cylImageBig`: open and closed infinite cylindrical
  coordinate tubes and the open image cylinder.
* `PaperLib.Analysis.PDE.CrossFermiChart.cylA`, `PaperLib.Analysis.PDE.CrossFermiChart.cylAEven`:
  pulled-back principal coefficient matrix of the Laplacian under `cylΦ` and its even reflection
  across `{y_{last} = 0}`.

## Main results

* `PaperLib.Analysis.PDE.matrixBilinearForm_one_eq_inner`,
  `PaperLib.Analysis.PDE.pullbackPrincipal_scalar_isSymm`,
  `PaperLib.Analysis.PDE.pullbackPrincipal_scalar_block_diag`: identity bilinear form, symmetry
  preservation, and Gauss-orthogonality block-diagonality of pulled-back scalar principal matrices.
* `PaperLib.Analysis.PDE.holderOnWith_matrixBilinearForm_pullbackPrincipal_exp`,
  `PaperLib.Analysis.PDE.pullback_weak_cyl_critical_point`: `1/2`-Hölder regularity of pulled-back
  exponentially weighted operators and full pullback of `IsWeakMixedCylCriticalPoint` (uniform
  ellipticity, `1/2`-Hölder coefficients, symmetry, block-diagonality, `W^{1,2}` regularity,
  pulled-back weak PDE, and left/right cap `L²` zero-trace limits).
* `PaperLib.Analysis.PDE.CrossFermiChart.fderiv_cylΦ_apply`,
  `PaperLib.Analysis.PDE.CrossFermiChart.adjoint_fderiv_cylΦ_apply`,
  `PaperLib.Analysis.PDE.CrossFermiChart.det_fderiv_cylΦ`: block-diagonal derivative, adjoint, and
  Jacobian determinant identities for `cylΦ`.
* `PaperLib.Analysis.PDE.CrossFermiChart.matrixBilinearForm_cylA_reflect_zero`,
  `PaperLib.Analysis.PDE.CrossFermiChart.matrixBilinearForm_cylA_reflect_last`,
  `PaperLib.Analysis.PDE.CrossFermiChart.matrixBilinearForm_cylAEven_reflect_zero`,
  `PaperLib.Analysis.PDE.CrossFermiChart.matrixBilinearForm_cylAEven_reflect_last`: axial and
  normal reflection invariance of the pulled-back and evenly reflected bilinear forms.
* `PaperLib.Analysis.PDE.CrossFermiChart.uniformlyEllipticOn_cylA`,
  `PaperLib.Analysis.PDE.CrossFermiChart.uniformlyEllipticOn_cylAEven`,
  `PaperLib.Analysis.PDE.CrossFermiChart.exists_holderOnWith_cylAEven`: uniform ellipticity and
  global `1/2`-Hölder regularity on `cylTube`.

## References

* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl.
  Math. **12** (1959), no. 4, 623–727, `doi:10.1002/cpa.3160120405`.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural′ceva, *Linear and Quasilinear Equations of
  Parabolic Type*, Transl. Math. Monogr. 23, AMS, Providence, RI, 1968, `doi:10.1090/mmono/023`.
* G. M. Lieberman, *Mixed boundary value problems for elliptic and parabolic differential equations
  of second order*, J. Math. Anal. Appl. **113** (1986), no. 2, 422–440,
  `doi:10.1016/0022-247x(86)90314-8`.
* H. Berestycki and L. Nirenberg, *Travelling fronts in cylinders*, Ann. Inst. H. Poincaré C
  Anal. Non Linéaire **9** (1992), no. 5, 497–572, `doi:10.1016/s0294-1449(16)30229-3`.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, River Edge,
  NJ, 1996, `doi:10.1142/3302`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, `doi:10.1007/978-3-642-61798-0`.
* E. Colorado and I. Peral, *Semilinear elliptic problems with mixed Dirichlet–Neumann boundary
  conditions*, J. Funct. Anal. **199** (2003), no. 2, 468–507,
  `doi:10.1016/s0022-1236(02)00101-5`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal

namespace PaperLib.Analysis.PDE

open TauCeti.PDE

/-! ### Section 1: General pullback bilinear forms and regularity -/

section PullbackCoefficients

variable {m : ℕ}

/-- The bilinear form of the identity matrix equals the Euclidean inner product. -/
theorem matrixBilinearForm_one_eq_inner {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    matrixBilinearForm (1 : Matrix (Fin k) (Fin k) ℝ) η ξ = ⟪η, ξ⟫_ℝ := by
  rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- Pulling back a scalar multiple of the identity matrix preserves symmetry. -/
theorem pullbackPrincipal_scalar_isSymm
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (pullbackPrincipal Φ (fun y ↦ c y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x).IsSymm := by
  rw [Matrix.IsSymm, pullbackPrincipal_apply]
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.mul_assoc]

/-- Under Gauss orthogonality in coordinate `k` at a point `x` with `(fderiv ℝ Φ x).det ≠ 0`,
the pulled-back scalar principal matrix is block-diagonal in coordinate `k` (all off-diagonal
entries in row `k` and column `k` vanish). -/
theorem pullbackPrincipal_scalar_block_diag
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hdet : (fderiv ℝ Φ x).det ≠ 0) {k : Fin (m + 1)}
    (horth : ∀ v, ⟪fderiv ℝ Φ x v, fderiv ℝ Φ x (EuclideanSpace.single k 1)⟫_ℝ =
      ⟪v, EuclideanSpace.single k 1⟫_ℝ) :
    ∀ j : Fin (m + 1), j ≠ k →
      pullbackPrincipal Φ (fun y ↦ c y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x k j = 0 ∧
      pullbackPrincipal Φ
        (fun y ↦ c y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x j k = 0 := by
  let A := pullbackPrincipal Φ (fun y ↦ c y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x
  have hsymm : A.IsSymm := pullbackPrincipal_scalar_isSymm Φ c x
  let ek : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single k (1 : ℝ)
  have hadj_ek : (fderiv ℝ Φ x).adjoint (fderiv ℝ Φ x ek) = ek :=
    ext_inner_left ℝ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; exact horth v
  have hadj_surj : Function.Surjective (fderiv ℝ Φ x).adjoint := by
    obtain ⟨L, hL⟩ := continuousLinearEquiv_of_det_ne_zero hdet
    refine fun y ↦ ⟨L.symm.toContinuousLinearMap.adjoint y, ext_inner_left ℝ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      (congrArg (fun T : _ →L[ℝ] _ ↦ T v) hL).symm]
    exact congrArg (⟪·, y⟫_ℝ) (L.symm_apply_apply v)
  intro j hjk
  let ej : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨ζ, hζ⟩ := hadj_surj ej
  have hζ_orth : ⟪fderiv ℝ Φ x ek, ζ⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hζ]
    simp [ek, ej, EuclideanSpace.inner_single_right, hjk]
  have hAkj : A k j = 0 := by
    have hbil : matrixBilinearForm A ek ej = A k j := by
      rw [matrixBilinearForm_apply]; simp [ek, ej, dotProduct, Matrix.mulVec]
    have hdot : (fderiv ℝ Φ x ek).ofLp ⬝ᵥ ζ.ofLp = ⟪fderiv ℝ Φ x ek, ζ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hbil, ← hadj_ek, ← hζ, matrixBilinearForm_pullbackPrincipal _ hdet,
      matrixBilinearForm_smul_one_apply, hdot, hζ_orth, mul_zero, mul_zero]
  exact ⟨hAkj, by change A j k = 0; rw [← Matrix.IsSymm.apply hsymm j k, hAkj]⟩

private lemma fderiv_symm_comp_fderiv_eq_id {k : ℕ}
    {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))}
    {x₀ : EuclideanSpace ℝ (Fin k)} {r₀ : ℝ}
    (hball_s : ball x₀ r₀ ⊆ Φ.source) (hΦ_cd : ContDiffOn ℝ ∞ Φ (ball x₀ r₀))
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm (Φ '' ball x₀ r₀))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ ball x₀ r₀) :
    (fderiv ℝ Φ.symm (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ _ := by
  have hV_open : IsOpen (Φ '' ball x₀ r₀) :=
    (Φ.isOpen_image_iff_of_subset_source hball_s).2 isOpen_ball
  have hΦ := (hΦ_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hΦs := (hΦs_cd.contDiffAt (hV_open.mem_nhds ⟨x, hx, rfl⟩)).differentiableAt (by simp)
  have hid : HasFDerivAt (fun z ↦ Φ.symm (Φ z)) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦ Φ.left_inv (hball_s hz))
  exact (hΦs.hasFDerivAt.comp x hΦ.hasFDerivAt).unique hid

private lemma contDiffOn_real_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → ℝ} {g : E → F}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) :
    ContDiffOn ℝ 1 (fun q ↦ f q • g q) U :=
  hf.smul hg

private lemma contDiffOn_matrixBilinearForm_pullbackPrincipal_scalar {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → EuclideanSpace ℝ (Fin k)}
    {Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k) → ℝ}
    {N : E → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))}
    (hDΦ_c1 : ContDiffOn ℝ 1 (fun q ↦ fderiv ℝ Φ (g q)) U)
    (hdet : ∀ q ∈ U, (fderiv ℝ Φ (g q)).det ≠ 0)
    (hc_c1 : ContDiffOn ℝ 1 (fun q ↦ c (Φ (g q))) U)
    (hN_c1 : ContDiffOn ℝ 1 N U)
    (hN_comp : ∀ q ∈ U, (N q).comp (fderiv ℝ Φ (g q)) = ContinuousLinearMap.id ℝ _) :
    ContDiffOn ℝ 1
      (fun q ↦ matrixBilinearForm (pullbackPrincipal Φ (fun y ↦ c y • 1) (g q))) U := by
  have habs_c1 : ContDiffOn ℝ 1 (fun q ↦ |(fderiv ℝ Φ (g q)).det|) U := by
    have hdet_c1 : ContDiffOn ℝ 1 (fun q ↦ (fderiv ℝ Φ (g q)).det) U :=
      ContinuousLinearMap.contDiff_det.comp_contDiffOn hDΦ_c1
    intro q hq
    simpa only [Real.norm_eq_abs] using (hdet_c1 q hq).norm ℝ (hdet q hq)
  have hNadj_c1 : ContDiffOn ℝ 1 (fun q ↦ (N q).adjoint) U :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k))
      (F := EuclideanSpace ℝ (Fin k))).contDiff.comp_contDiffOn hN_c1
  let F : E → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) := fun q ↦
    (|(fderiv ℝ Φ (g q)).det| * c (Φ (g q))) •
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin k))).comp ((N q).comp (N q).adjoint))
  have hF_c1 : ContDiffOn ℝ 1 F U :=
    contDiffOn_real_smul (habs_c1.mul hc_c1) (contDiffOn_const.clm_comp (hN_c1.clm_comp hNadj_c1))
  refine hF_c1.congr fun q hq ↦ ?_
  have hadj_inv : ∀ η : EuclideanSpace ℝ (Fin k),
      (fderiv ℝ Φ (g q)).adjoint ((N q).adjoint η) = η := fun η ↦ by
    have h1 : (fderiv ℝ Φ (g q)).adjoint.comp (N q).adjoint =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
      rw [← ContinuousLinearMap.adjoint_comp, hN_comp q hq, ContinuousLinearMap.adjoint_id]
    exact congrArg (fun L ↦ L η) h1
  ext η ξ
  have h1 := matrixBilinearForm_pullbackPrincipal (Φ := Φ)
    (fun y ↦ c y • (1 : Matrix (Fin k) (Fin k) ℝ)) (hdet q hq)
    ((N q).adjoint η) ((N q).adjoint ξ)
  rw [hadj_inv η, hadj_inv ξ, matrixBilinearForm_smul_one_apply] at h1
  rw [h1]
  simp only [F, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [show ((N q).adjoint η).ofLp ⬝ᵥ ((N q).adjoint ξ).ofLp =
      ⟪(N q).adjoint η, (N q).adjoint ξ⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
    ContinuousLinearMap.adjoint_inner_right, mul_assoc]

private lemma lipschitzOnWith_of_contDiffOn_closedBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : E} {r₁ r₀ : ℝ} (hr : r₁ < r₀) {f : E → F}
    (hf : ContDiffOn ℝ 1 f (ball x₀ r₀)) :
    ∃ M : ℝ≥0, LipschitzOnWith M f (closedBall x₀ r₁) := by
  have hsub : closedBall x₀ r₁ ⊆ ball x₀ r₀ := closedBall_subset_ball hr
  obtain ⟨L, hL⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub)
  refine ⟨L.toNNReal, (convex_closedBall x₀ r₁).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z hz ↦ (hf.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt one_ne_zero)
    fun z hz ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hL z hz).trans (le_max_left _ _)

private lemma holderOnWith_half_of_lipschitzOnWith {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {s : Set X} {t : Set Y} {f : Y → Z} {π : X → Y} {M : ℝ≥0} {D : ℝ} (hD : 0 < D)
    (hf : LipschitzOnWith M f t) (hπ_maps : MapsTo π s t)
    (hπ_lip : ∀ x ∈ s, ∀ y ∈ s, dist (π x) (π y) ≤ dist x y)
    (hπ_diam : ∀ x ∈ s, ∀ y ∈ s, dist (π x) (π y) ≤ D) :
    HolderOnWith (M * (Real.sqrt D).toNNReal) (1 / 2) (f ∘ π) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h1 := hf.dist_le_mul (π x) (hπ_maps hx) (π y) (hπ_maps hy)
  have h2 : dist (π x) (π y) ≤ Real.sqrt D * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [← Real.mul_self_sqrt dist_nonneg, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ← Real.sqrt_eq_rpow]
    exact mul_le_mul (Real.sqrt_le_sqrt (hπ_diam x hx y hy))
      (Real.sqrt_le_sqrt (hπ_lip x hx y hy)) (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hD).le
  calc dist ((f ∘ π) x) ((f ∘ π) y) ≤ (M : ℝ) * dist (π x) (π y) := h1
    _ ≤ (M : ℝ) * (Real.sqrt D * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 M.coe_nonneg
    _ = ((M * (Real.sqrt D).toNNReal : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        simp [mul_assoc]

/-- For a smooth local diffeomorphism `Φ` on `ball x₀ r₀` with nonvanishing Jacobian determinant
and a `C²` potential `H`, the map `x ↦ matrixBilinearForm (pullbackPrincipal Φ (e^{-H} I) x)`
is `1/2`-Hölder continuous on any smaller ball `ball x₀ r₁` (`0 < r₁ < r₀`). -/
theorem holderOnWith_matrixBilinearForm_pullbackPrincipal_exp
    {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hball_s : ball x₀ r₀ ⊆ Φ.source)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ (ball x₀ r₀))
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm (Φ '' ball x₀ r₀))
    (hΦ_det : ∀ x ∈ ball x₀ r₀, (fderiv ℝ Φ x).det ≠ 0)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hH_cd : ContDiff ℝ 2 H) :
    ∃ Ka : ℝ≥0,
      HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
        (fun x ↦ matrixBilinearForm
          (pullbackPrincipal Φ (fun y ↦ Real.exp (-H y) • 1) x)) (ball x₀ r₁) := by
  have hV_open : IsOpen (Φ '' ball x₀ r₀) :=
    (Φ.isOpen_image_iff_of_subset_source hball_s).2 isOpen_ball
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (ball x₀ r₀) := hΦ_cd.of_le (by simp)
  have hA_c1 : ContDiffOn ℝ 1 (fun x ↦ matrixBilinearForm
      (pullbackPrincipal Φ (fun y ↦ Real.exp (-H y) • 1) x)) (ball x₀ r₀) :=
    contDiffOn_matrixBilinearForm_pullbackPrincipal_scalar (g := id)
      (hΦ_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by simp)) hΦ_det
      (Real.contDiff_exp.comp_contDiffOn
        (((hH_cd.of_le (by norm_num)).neg.contDiffOn).comp hΦ_c1 (mapsTo_univ _ _)))
      ((hΦs_cd.fderiv_of_isOpen hV_open (m := 1) (by simp)).comp hΦ_c1
        (mapsTo_image Φ (ball x₀ r₀)))
      (fun _ hx ↦ fderiv_symm_comp_fderiv_eq_id hball_s hΦ_cd hΦs_cd hx)
  obtain ⟨L, hlip⟩ := lipschitzOnWith_of_contDiffOn_closedBall hr₁₀ hA_c1
  have hhol := holderOnWith_half_of_lipschitzOnWith (π := id) (D := 2 * r₁) (by positivity) hlip
    (fun _ hx ↦ ball_subset_closedBall hx) (fun _ _ _ _ ↦ le_rfl) fun x hx y hy ↦ by
      have hxb : dist x x₀ ≤ r₁ := ball_subset_closedBall hx
      have hyb : dist y x₀ ≤ r₁ := ball_subset_closedBall hy
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ 2 * r₁ := by linarith
  have hexp : (1 / 2 : ℝ≥0) = (1 / 2 : ℝ).toNNReal := by ext; simp
  exact ⟨L * (Real.sqrt (2 * r₁)).toNNReal, hexp ▸ hhol⟩

end PullbackCoefficients

/-! ### Section 2: Pullback of weak mixed-boundary cylindrical critical points -/

section PullbackWeakCriticalPoint

variable {m : ℕ}

private theorem hasFDerivAt_innerSL_gradient_dim {φ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 2))} (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x :=
  h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply])

private lemma tendsto_pullback_cap_trace
    {Φ : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))} {r₀ r₁ c_det Mdet : ℝ}
    {U_s V_0 : Set (EuclideanSpace ℝ (Fin (m + 2)))}
    {S T : ℝ → Set (EuclideanSpace ℝ (Fin (m + 2)))}
    {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} {δ : ℝ} (hδ : 0 < δ) (hc_det : 0 < c_det)
    (hball_sub : ball x₀ r₁ ⊆ ball x₀ r₀) (hU_sub : U_s ⊆ ball x₀ r₁)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ (ball x₀ r₀)) (hΦ_inj : InjOn Φ U_s)
    (hdet_lb : ∀ x ∈ closedBall x₀ r₁, c_det ≤ |(fderiv ℝ Φ x).det|)
    (hdet_ub : ∀ x ∈ closedBall x₀ r₁, |(fderiv ℝ Φ x).det| ≤ Mdet)
    (hS_sub : ∀ h > 0, S h ⊆ U_s) (hS_meas : ∀ h > 0, MeasurableSet (S h))
    (hS_maps : ∀ h ∈ Ioo 0 δ, Φ '' S h ⊆ T h) (hT_sub : ∀ h ∈ Ioo 0 δ, T h ⊆ V_0)
    (hg_lp : MemLp g 2 (volume.restrict V_0))
    (hgt_lp : MemLp (fun x ↦ g (Φ x)) 2 (volume.restrict U_s))
    (htr : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in T h, g y ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in S h, (g (Φ x)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hΦ_diff : DifferentiableOn ℝ Φ (ball x₀ r₀) :=
    (hΦ_cd.of_le (by simp)).differentiableOn one_ne_zero
  refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using htr.const_mul c_det⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_nonneg (inv_nonneg.2 hh.le)
      (setIntegral_nonneg (hS_meas h hh) fun _ _ ↦ sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hSh_subU : S h ⊆ U_s := hS_sub h hh.1
    have hSh_meas : MeasurableSet (S h) := hS_meas h hh.1
    have hg_sq_int : IntegrableOn (fun y ↦ g y ^ 2) (T h) volume :=
      IntegrableOn.mono_set (MemLp.integrable_sq hg_lp) (hT_sub h hh)
    have hgt_sq_int : IntegrableOn (fun x ↦ (g (Φ x)) ^ 2) (S h) volume :=
      IntegrableOn.mono_set (MemLp.integrable_sq hgt_lp) hSh_subU
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hSh_meas
      (fun x hx ↦ ((hΦ_diff x (hball_sub (hU_sub (hSh_subU hx)))).differentiableAt
        (isOpen_ball.mem_nhds (hball_sub (hU_sub (hSh_subU hx))))).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hSh_subU) (fun y ↦ g y ^ 2)
    have hdet_sq_int : IntegrableOn (fun x ↦ |(fderiv ℝ Φ x).det| * (g (Φ x)) ^ 2)
        (S h) volume := by
      refine (hgt_sq_int.const_mul Mdet).mono'
        (((ContinuousLinearMap.continuous_det.comp_continuousOn
          (hΦ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).abs.mono
          (hSh_subU.trans (hU_sub.trans hball_sub))).aestronglyMeasurable
          hSh_meas |>.mul hgt_sq_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hSh_meas] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (g (Φ x)))]
      exact mul_le_mul_of_nonneg_right
        (hdet_ub x (ball_subset_closedBall (hU_sub (hSh_subU hx)))) (sq_nonneg _)
    have hle1 : c_det * ∫ x in S h, (g (Φ x)) ^ 2 ≤ ∫ y in Φ '' S h, g y ^ 2 := by
      rw [← integral_const_mul, hcov]
      exact setIntegral_mono_on (hgt_sq_int.const_mul c_det) hdet_sq_int hSh_meas fun x hx ↦
        mul_le_mul_of_nonneg_right
          (hdet_lb x (ball_subset_closedBall (hU_sub (hSh_subU hx)))) (sq_nonneg _)
    have hle2 : ∫ y in Φ '' S h, g y ^ 2 ≤ ∫ y in T h, g y ^ 2 :=
      setIntegral_mono_set hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hS_maps h hh).eventuallySubset
    have hle3 : ∫ x in S h, (g (Φ x)) ^ 2 ≤ c_det⁻¹ * ∫ y in T h, g y ^ 2 :=
      (le_inv_mul_iff₀ hc_det).2 (hle1.trans hle2)
    calc h⁻¹ * ∫ x in S h, (g (Φ x)) ^ 2
        ≤ h⁻¹ * (c_det⁻¹ * ∫ y in T h, g y ^ 2) :=
          mul_le_mul_of_nonneg_left hle3 (inv_nonneg.2 hh.1.le)
      _ = c_det⁻¹ * (h⁻¹ * ∫ y in T h, g y ^ 2) := by ring

/-- **Pullback of `IsWeakMixedCylCriticalPoint` under a cylindrical boundary chart.**
Given a smooth connected domain `Ω`, `C²` potential `H`, `C¹` reaction `f`, `R < a`, a weak
mixed-boundary critical point `(w, G)` on `cylSlab Ω R a`, and a smooth cylindrical boundary chart
`Φ` on `ball x₀ r₀` (`0 < r₁ < r₀`) preserving `axialCoord`, straightening `cylDomain Ω` to
`{x | 0 < x 1}`, and satisfying Gauss orthogonality in coordinates `0` and `1`, let
`U_s = ball x₀ r₁ ∩ {x | 0 < x 1 ∧ R < x 0 ∧ x 0 < a}`. Then the pulled-back principal matrix
`A`, solution `wtilde`, gradient `Gtilde`, and right-hand side `htilde` satisfy:
1. `UniformlyEllipticOn (ball x₀ r₁) A lam Lam` with `0 < lam`, `lam ≤ Lam`,
2. `HolderOnWith Ka (1/2) (matrixBilinearForm ∘ A) (ball x₀ r₁)`,
3. symmetry and simultaneous block-diagonality in coordinates `0` and `1` on `ball x₀ r₁`,
4. `MemLp wtilde 2`, `MemLp Gtilde 2`, and `HasWeakFDerivOn` on `U_s`,
5. `AEStronglyMeasurable htilde` and `|htilde| ≤ M` a.e. on `U_s` (`0 ≤ M`),
6. pulled-back weak PDE on `U_s` for all `C_c^∞(ball x₀ r₁)` test functions vanishing near
   `x 0 = R` and `x 0 = a`,
7. pulled-back left (`0`) and right (`1`) cap `L²` trace limits on `U_s`. -/
theorem pullback_weak_cyl_critical_point
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a)
    {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 2))) (EuclideanSpace ℝ (Fin (m + 2)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))} {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hball_s : ball x₀ r₀ ⊆ Φ.source)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ (ball x₀ r₀))
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm (Φ '' ball x₀ r₀))
    (hΦ_det : ∀ x ∈ ball x₀ r₀, (fderiv ℝ Φ x).det ≠ 0)
    (hΦ_ax : ∀ x ∈ ball x₀ r₀, axialCoord (Φ x) = axialCoord x)
    (hΦ_dom : ∀ x ∈ ball x₀ r₀, Φ x ∈ cylDomain Ω ↔ 0 < x 1)
    (hΦ_orth0 : ∀ x ∈ ball x₀ r₀, ∀ v,
      ⟪fderiv ℝ Φ x v, fderiv ℝ Φ x (EuclideanSpace.single 0 1)⟫_ℝ =
        ⟪v, EuclideanSpace.single 0 1⟫_ℝ)
    (hΦ_orth1 : ∀ x ∈ ball x₀ r₀, ∀ v,
      ⟪fderiv ℝ Φ x v, fderiv ℝ Φ x (EuclideanSpace.single 1 1)⟫_ℝ =
        ⟪v, EuclideanSpace.single 1 1⟫_ℝ) :
    let U_s : Set (EuclideanSpace ℝ (Fin (m + 2))) :=
      ball x₀ r₁ ∩ {x | 0 < x 1 ∧ R < x 0 ∧ x 0 < a}
    let A : EuclideanSpace ℝ (Fin (m + 2)) → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      pullbackPrincipal Φ (fun y ↦ Real.exp (-H y) • 1)
    let wtilde : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun x ↦ w (Φ x)
    let Gtilde : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2)) :=
      fun x ↦ (fderiv ℝ Φ x).adjoint (G (Φ x))
    let htilde : EuclideanSpace ℝ (Fin (m + 2)) → ℝ :=
      pullbackDensity Φ (fun y ↦ f (w y) * Real.exp (-H y))
    ∃ (lam Lam M : ℝ) (Ka : ℝ≥0) (hU_open : IsOpen U_s),
      0 < lam ∧ lam ≤ Lam ∧ 0 ≤ M ∧
      UniformlyEllipticOn (ball x₀ r₁) A lam Lam ∧
      HolderOnWith Ka ((1 / 2 : ℝ).toNNReal) (fun x ↦ matrixBilinearForm (A x)) (ball x₀ r₁) ∧
      (∀ x ∈ ball x₀ r₁, (A x).IsSymm) ∧
      (∀ x ∈ ball x₀ r₁, ∀ j : Fin (m + 2), j ≠ 0 → A x 0 j = 0 ∧ A x j 0 = 0) ∧
      (∀ x ∈ ball x₀ r₁, ∀ j : Fin (m + 2), j ≠ 1 → A x 1 j = 0 ∧ A x j 1 = 0) ∧
      MemLp wtilde 2 (volume.restrict U_s) ∧
      MemLp Gtilde 2 (volume.restrict U_s) ∧
      TauCeti.HasWeakFDerivOn volume ⟨U_s, hU_open⟩ wtilde (fun x ↦ innerSL ℝ (Gtilde x)) ∧
      AEStronglyMeasurable htilde (volume.restrict U_s) ∧
      (∀ᵐ x ∂volume.restrict U_s, |htilde x| ≤ M) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball x₀ r₁ →
        (∃ ε > 0, ∀ x ∈ U_s, (x 0 ≤ R + ε ∨ a - ε ≤ x 0) → ψ x = 0) →
        ∫ x in U_s, matrixBilinearForm (A x) (gradient ψ x) (Gtilde x) =
          ∫ x in U_s, htilde x * ψ x) ∧
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in U_s ∩ {x | x 0 < R + h}, wtilde x ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in U_s ∩ {x | a - h < x 0}, (wtilde x - 1) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  intro U_s A wtilde Gtilde htilde
  have hn : 0 < m + 2 := by omega
  have hU_open : IsOpen U_s := by
    have heq : {x : EuclideanSpace ℝ (Fin (m + 2)) | 0 < x 1 ∧ R < x 0 ∧ x 0 < a} =
        {x | (0 : ℝ) < x 1} ∩ ({x | R < x 0} ∩ {x | x 0 < a}) := by ext x; simp
    refine isOpen_ball.inter (heq ▸ (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous).inter
      ((isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous continuous_const)))
  have hV_open : IsOpen (Φ '' ball x₀ r₀) :=
    (Φ.isOpen_image_iff_of_subset_source hball_s).2 isOpen_ball
  have hcb_sub : closedBall x₀ r₁ ⊆ ball x₀ r₀ := closedBall_subset_ball hr₁₀
  have hball_sub : ball x₀ r₁ ⊆ ball x₀ r₀ := ball_subset_closedBall.trans hcb_sub
  have hV1_open : IsOpen (Φ '' ball x₀ r₁) :=
    (Φ.isOpen_image_iff_of_subset_source (hball_sub.trans hball_s)).2 isOpen_ball
  have hslab_open : IsOpen (cylSlab (n := m + 2) Ω R a) := by
    rw [cylSlab_def]; exact isOpen_cylSlice (n := m + 2) hΩ.isOpen isOpen_Ioo
  have hΦ_maps_slab : MapsTo Φ U_s (cylSlab Ω R a) := fun x hx ↦ by
    have hxr₀ : x ∈ ball x₀ r₀ := hball_sub hx.1
    refine mem_cylSlab_iff.2 ⟨(hΦ_dom x hxr₀).2 hx.2.1, ?_⟩
    rw [hΦ_ax x hxr₀, axialCoord_of_pos hn]; exact hx.2.2
  have hΦ_img_U_s : Φ '' U_s = (Φ '' ball x₀ r₁) ∩ cylSlab Ω R a := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, hΦ_maps_slab hx⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hy_slab⟩
      obtain ⟨hy_dom, hy_ax⟩ := mem_cylSlab_iff.1 hy_slab
      refine ⟨x, ⟨hx1, (hΦ_dom x (hball_sub hx1)).1 hy_dom, ?_⟩, rfl⟩
      rwa [hΦ_ax x (hball_sub hx1), axialCoord_of_pos hn] at hy_ax
  -- Step 1: Compactness bounds on `closedBall x₀ r₁` and `Φ '' closedBall x₀ r₁`.
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (ball x₀ r₀) := hΦ_cd.of_le (by simp)
  have hΦ_diff : DifferentiableOn ℝ Φ (ball x₀ r₀) := hΦ_c1.differentiableOn one_ne_zero
  obtain ⟨c_det, L_Φ, hc_det, hdet_lb, hDΦ_ub⟩ := exists_det_bounds_of_isCompact isOpen_ball
    hΦ_c1 (isCompact_closedBall x₀ r₁) hcb_sub (fun x hx ↦ hΦ_det x (hcb_sub hx))
  have hK_img : IsCompact (Φ '' closedBall x₀ r₁) :=
    (isCompact_closedBall x₀ r₁).image_of_continuousOn (hΦ_c1.continuousOn.mono hcb_sub)
  obtain ⟨L_inv0, hL_inv0⟩ := hK_img.exists_bound_of_continuousOn
    ((hΦs_cd.continuousOn_fderiv_of_isOpen hV_open (by simp)).mono (image_mono hcb_sub))
  let L_inv : ℝ := max L_inv0 1
  have hinv_lb : ∀ x ∈ ball x₀ r₁, ∀ v, ‖v‖ ≤ L_inv * ‖fderiv ℝ Φ x v‖ := fun x hx v ↦ by
    have hv : fderiv ℝ Φ.symm (Φ x) (fderiv ℝ Φ x v) = v := congrArg (fun T : _ →L[ℝ] _ ↦ T v)
      (fderiv_symm_comp_fderiv_eq_id hball_s hΦ_cd hΦs_cd (hball_sub hx))
    calc ‖v‖ = ‖fderiv ℝ Φ.symm (Φ x) (fderiv ℝ Φ x v)‖ := by rw [hv]
      _ ≤ ‖fderiv ℝ Φ.symm (Φ x)‖ * ‖fderiv ℝ Φ x v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L_inv * ‖fderiv ℝ Φ x v‖ := mul_le_mul_of_nonneg_right
          ((hL_inv0 (Φ x) ⟨x, ball_subset_closedBall hx, rfl⟩).trans (le_max_left _ _))
          (norm_nonneg _)
  -- Step 2: Uniform ellipticity and `1/2`-Hölder continuity of `A` on `ball x₀ r₁`.
  obtain ⟨MH, hMH⟩ := hK_img.exists_bound_of_continuousOn hH_cd.continuous.continuousOn
  let M_H : ℝ := max MH 0
  have hMH_ge : ∀ y ∈ Φ '' closedBall x₀ r₁, |H y| ≤ M_H := fun y hy ↦ by
    have h := hMH y hy; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have ha_ell_orig : UniformlyEllipticOn (Φ '' closedBall x₀ r₁)
      (fun y ↦ Real.exp (-H y) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))
      (Real.exp (-M_H)) (Real.exp M_H) :=
    uniformlyEllipticOn_iff.2 ⟨Real.exp_pos _, Real.exp_le_exp.2 (by linarith [le_max_right MH 0]),
      fun y hy ↦ ⟨fun ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, ← matrixBilinearForm_apply,
          matrixBilinearForm_smul_one_apply, show ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial]]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hMH_ge y hy)).2])) (sq_nonneg _),
      fun η ξ ↦ by
        rw [← matrixBilinearForm_apply, matrixBilinearForm_smul_one_apply,
          show η.ofLp ⬝ᵥ ξ.ofLp = ⟪ξ, η⟫_ℝ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
          abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-H y) * |⟪ξ, η⟫_ℝ|
            ≤ Real.exp M_H * (‖ξ‖ * ‖η‖) :=
              mul_le_mul (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hMH_ge y hy)).1]))
                (abs_real_inner_le_norm ξ η) (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp M_H * ‖η‖ * ‖ξ‖ := by ring⟩⟩
  have hA_ell := ha_ell_orig.pullbackPrincipal (Φ := Φ) (s := ball x₀ r₁)
    (fun x hx ↦ ⟨x, ball_subset_closedBall hx, rfl⟩) ⟨x₀, Metric.mem_ball_self hr₁⟩
    (fun x hx ↦ hDΦ_ub x (ball_subset_closedBall hx)) hinv_lb hc_det
    (fun x hx ↦ hdet_lb x (ball_subset_closedBall hx))
  obtain ⟨Ka, hA_hol⟩ := holderOnWith_matrixBilinearForm_pullbackPrincipal_exp
    hr₁ hr₁₀ hball_s hΦ_cd hΦs_cd hΦ_det hH_cd
  -- Step 3: Pullback of `w, G` into `W^{1,2}(U_s)` and boundedness of `htilde`.
  obtain ⟨hw_lp, hG_lp, hcoord, hw_icc, hEL, htrL, htrR⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
  have hΦ_inj : InjOn Φ U_s := Φ.injOn.mono (inter_subset_left.trans (hball_sub.trans hball_s))
  have hwtilde_lp : MemLp wtilde 2 (volume.restrict U_s) :=
    (hw_lp.mono_measure (Measure.restrict_mono (hΦ_maps_slab.image_subset) le_rfl)
      ).comp_restrict_of_le_abs_det isOpen_ball hΦ_diff hΦ_inj
      (inter_subset_left.trans hball_sub) hU_open.measurableSet hc_det
      (fun x hx ↦ hdet_lb x (ball_subset_closedBall hx.1))
  have hGtilde_lp : MemLp Gtilde 2 (volume.restrict U_s) := by
    have hD_lp : MemLp (fun y ↦ innerSL ℝ (G y)) 2 (volume.restrict (Φ '' U_s)) :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin (m + 2)))).comp_memLp'
        (hG_lp.mono_measure (Measure.restrict_mono (hΦ_maps_slab.image_subset) le_rfl))
    have hcomp_lp := hD_lp.comp_fderiv_restrict_of_le_abs_det isOpen_ball hΦ_diff hΦ_inj
      (inter_subset_left.trans hball_sub) hU_open.measurableSet hc_det
      (fun x hx ↦ hdet_lb x (ball_subset_closedBall hx.1))
      (fun x hx ↦ hDΦ_ub x (ball_subset_closedBall hx.1))
    let dualInv := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 2)))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hdual_lp := dualInv.comp_memLp' hcomp_lp
    have heq : (⇑dualInv ∘ fun x ↦ (innerSL ℝ (G (Φ x))).comp (fderiv ℝ Φ x)) = Gtilde := by
      funext x; refine ext_inner_right ℝ fun v ↦ ?_
      change ⟪(InnerProductSpace.toDual ℝ _).symm
        ((innerSL ℝ (G (Φ x))).comp (fderiv ℝ Φ x)), v⟫_ℝ = ⟪Gtilde x, v⟫_ℝ
      rw [InnerProductSpace.toDual_symm_apply]
      simp [Gtilde, ContinuousLinearMap.adjoint_inner_left]
    rwa [heq] at hdual_lp
  have hwtilde_weak : TauCeti.HasWeakFDerivOn volume ⟨U_s, hU_open⟩ wtilde
      (fun x ↦ innerSL ℝ (Gtilde x)) := by
    have h1 := (PaperLib.hasWeakFDerivOn_of_coord_weak_deriv hslab_open
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hw_lp.locallyIntegrable one_le_two))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hG_lp.locallyIntegrable one_le_two))
      hcoord).comp_contDiffOn_diffeo (U := ⟨U_s, hU_open⟩)
      (hΦ_c1.mono (inter_subset_left.trans hball_sub)) hΦ_inj
      (fun x hx ↦ hΦ_det x (hball_sub hx.1)) hΦ_maps_slab
    have heq : (fun x ↦ (innerSL ℝ (G (Φ x))).comp (fderiv ℝ Φ x)) =
        fun x ↦ innerSL ℝ (Gtilde x) := by
      funext x; ext v; simp [Gtilde, ContinuousLinearMap.adjoint_inner_left]
    simpa only [heq] using h1
  have hmap_ac : (volume.restrict U_s).map Φ ≪ volume.restrict (cylSlab Ω R a) :=
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_image_of_differentiableOn volume isOpen_ball hΦ_diff
        hΦ_inj (inter_subset_left.trans hball_sub) hU_open.measurableSet hc_det
        (fun x hx ↦ hdet_lb x (ball_subset_closedBall hx.1)))).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hΦ_maps_slab.image_subset le_rfl))
  have hwtilde_icc : ∀ᵐ x ∂volume.restrict U_s, wtilde x ∈ Icc (0 : ℝ) 1 :=
    ae_comp_of_map_absolutelyContinuous
      ((hΦ_c1.continuousOn.mono (inter_subset_left.trans hball_sub)).aemeasurable
        hU_open.measurableSet) hmap_ac hw_icc
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  let Mf : ℝ := max Mf0 0
  obtain ⟨Mdet0, hMdet0⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΦ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).abs.mono hcb_sub)
  let Mdet : ℝ := max Mdet0 0
  have hdet_ub : ∀ x ∈ closedBall x₀ r₁, |(fderiv ℝ Φ x).det| ≤ Mdet := fun x hxcb ↦ by
    have h := hMdet0 x hxcb; rw [Real.norm_eq_abs, abs_abs] at h; exact h.trans (le_max_left _ _)
  let M_rhs : ℝ := Mdet * Mf * Real.exp M_H
  have hM_rhs_nn : 0 ≤ M_rhs :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (Real.exp_pos _).le
  have hhtilde_meas : AEStronglyMeasurable htilde (volume.restrict U_s) := by
    have hdet_m : AEStronglyMeasurable (fun x ↦ |(fderiv ℝ Φ x).det|) (volume.restrict U_s) :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (hΦ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).abs.mono
        (inter_subset_left.trans hball_sub)).aestronglyMeasurable hU_open.measurableSet
    have hexp_m : AEStronglyMeasurable (fun x ↦ Real.exp (-H (Φ x))) (volume.restrict U_s) :=
      ((Real.continuous_exp.comp (hH_cd.continuous.neg)).comp_continuousOn
        (hΦ_c1.continuousOn.mono (inter_subset_left.trans hball_sub))).aestronglyMeasurable
        hU_open.measurableSet
    rw [show htilde = (fun x ↦ |(fderiv ℝ Φ x).det|) *
        ((fun x ↦ f (wtilde x)) * (fun x ↦ Real.exp (-H (Φ x)))) by
      funext x; simp [htilde, pullbackDensity_apply, wtilde]]
    exact hdet_m.mul
      ((hf_cd.continuous.comp_aestronglyMeasurable hwtilde_lp.aestronglyMeasurable).mul hexp_m)
  have hhtilde_bdd : ∀ᵐ x ∂volume.restrict U_s, |htilde x| ≤ M_rhs := by
    filter_upwards [hwtilde_icc, ae_restrict_mem hU_open.measurableSet] with x hx_icc hxU
    have hxcb : x ∈ closedBall x₀ r₁ := ball_subset_closedBall hxU.1
    have h2 : |f (wtilde x)| ≤ Mf := by
      have h := hMf0 (wtilde x) hx_icc; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    have h3 : Real.exp (-H (Φ x)) ≤ Real.exp M_H :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hMH_ge (Φ x) ⟨x, hxcb, rfl⟩)).1])
    simp only [htilde, pullbackDensity_apply, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    calc |(fderiv ℝ Φ x).det| * (|f (wtilde x)| * Real.exp (-H (Φ x)))
        ≤ Mdet * (Mf * Real.exp M_H) :=
          mul_le_mul (hdet_ub x hxcb) (mul_le_mul h2 h3 (Real.exp_pos _).le (le_max_right _ _))
            (by positivity) (le_max_right _ _)
      _ = M_rhs := by ring
  -- Step 4: Pulled-back weak PDE on `U_s`.
  have hweak_pde : ∀ ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ r₁ →
      (∃ ε > 0, ∀ x ∈ U_s, (x 0 ≤ R + ε ∨ a - ε ≤ x 0) → ψ x = 0) →
      ∫ x in U_s, matrixBilinearForm (A x) (gradient ψ x) (Gtilde x) =
        ∫ x in U_s, htilde x * ψ x := fun ψ hψ_cd hψ_supp hψ_ts ⟨ε, hε, hψ_cap⟩ ↦ by
    let φ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ :=
      Set.indicator (Φ '' ball x₀ r₁) (fun y ↦ ψ (Φ.symm y))
    have hKψ_comp : IsCompact (Φ '' tsupport ψ) :=
      hψ_supp.image_of_continuousOn (hΦ_c1.continuousOn.mono (hψ_ts.trans hball_sub))
    have hKψ_sub : Φ '' tsupport ψ ⊆ Φ '' ball x₀ r₁ := image_mono hψ_ts
    have hφ_eval : ∀ x ∈ ball x₀ r₁, φ (Φ x) = ψ x := fun x hx1 ↦ by
      dsimp only [φ]
      rw [Set.indicator_of_mem (mem_image_of_mem Φ hx1), Φ.left_inv (hball_s (hball_sub hx1))]
    have hφ_zero_off : ∀ y, y ∉ Φ '' tsupport ψ → φ y = 0 := fun y hy ↦ by
      by_cases hyV : y ∈ Φ '' ball x₀ r₁
      · obtain ⟨x, hx1, rfl⟩ := hyV
        rw [hφ_eval x hx1]; exact image_eq_zero_of_notMem_tsupport fun hxts ↦ hy ⟨x, hxts, rfl⟩
      · exact Set.indicator_of_notMem hyV _
    have hφ_cd : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun y ↦ by
      by_cases hyV : y ∈ Φ '' ball x₀ r₁
      · exact (hψ_cd.contDiffAt.comp y (hΦs_cd.contDiffAt (hV_open.mem_nhds
          (image_mono hball_sub hyV)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV1_open.mem_nhds hyV) fun z hz ↦ Set.indicator_of_mem hz _)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hKψ_comp.isClosed.isOpen_compl.mem_nhds
            fun h ↦ hyV (hKψ_sub h)) hφ_zero_off)
    have hφ_cap : ∃ ε' > 0, ∀ y ∈ cylSlab Ω R a,
        (axialCoord y ≤ R + ε' ∨ a - ε' ≤ axialCoord y) → φ y = 0 := ⟨ε, hε, fun y hy hcap ↦ by
      by_cases hyV : y ∈ Φ '' ball x₀ r₁
      · obtain ⟨x, hx1, rfl⟩ := hyV
        obtain ⟨hy_dom, hy_ax⟩ := mem_cylSlab_iff.1 hy
        have hxU : x ∈ U_s := ⟨hx1, (hΦ_dom x (hball_sub hx1)).1 hy_dom,
          by rwa [hΦ_ax x (hball_sub hx1), axialCoord_of_pos hn] at hy_ax⟩
        rw [hφ_eval x hx1]
        exact hψ_cap x hxU (by rwa [hΦ_ax x (hball_sub hx1), axialCoord_of_pos hn] at hcap)
      · exact Set.indicator_of_notMem hyV _⟩
    have hgrad_zero_off : ∀ y, y ∉ Φ '' tsupport ψ → gradient φ y = 0 := fun y hy ↦ by
      have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hKψ_comp.isClosed.isOpen_compl.mem_nhds hy) hφ_zero_off
      rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    have hEL_sub : ∫ y in Φ '' U_s,
        (⟪G y, gradient φ y⟫_ℝ - f (w y) * φ y) * Real.exp (-H y) = 0 := by
      rw [← hEL φ hφ_cd hφ_cap]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hslab_open.measurableSet
        hΦ_maps_slab.image_subset fun y ⟨hy_slab, hy_not⟩ ↦ ?_).symm
      have hy_notK : y ∉ Φ '' tsupport ψ :=
        fun h ↦ hy_not (hΦ_img_U_s.symm ▸ ⟨hKψ_sub h, hy_slab⟩)
      rw [hφ_zero_off y hy_notK, hgrad_zero_off y hy_notK]; simp
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU_open.measurableSet
      (fun x hx ↦ ((hΦ_diff x (hball_sub hx.1)).differentiableAt
        (isOpen_ball.mem_nhds (hball_sub hx.1))).hasFDerivAt.hasFDerivWithinAt)
      hΦ_inj (fun y ↦ (⟪G y, gradient φ y⟫_ℝ - f (w y) * φ y) * Real.exp (-H y))] at hEL_sub
    have hgrad_chain : ∀ x ∈ U_s, gradient ψ x = (fderiv ℝ Φ x).adjoint (gradient φ (Φ x)) :=
      fun x hx ↦ by
        have hfd1 := (hasFDerivAt_innerSL_gradient_dim (hφ_cd.differentiable (by simp) (Φ x))).comp
          x ((hΦ_diff x (hball_sub hx.1)).differentiableAt
            (isOpen_ball.mem_nhds (hball_sub hx.1))).hasFDerivAt
        have hfd2 := (hasFDerivAt_innerSL_gradient_dim
          (hψ_cd.differentiable (by simp) x)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx.1) hφ_eval)
        refine ext_inner_right ℝ fun v ↦ ?_
        simpa [ContinuousLinearMap.adjoint_inner_left] using
          congrArg (fun L : _ →L[ℝ] ℝ ↦ L v) (hfd2.unique hfd1)
    have hdiff_zero : ∫ x in U_s,
        (matrixBilinearForm (A x) (gradient ψ x) (Gtilde x) - htilde x * ψ x) = 0 := by
      refine hEL_sub ▸ setIntegral_congr_fun hU_open.measurableSet fun x hx ↦ Eq.symm ?_
      have hA_eq := matrixBilinearForm_pullbackPrincipal (Φ := Φ)
        (fun y ↦ Real.exp (-H y) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))
        (hΦ_det x (hball_sub hx.1)) (gradient φ (Φ x)) (G (Φ x))
      rw [← hgrad_chain x hx, matrixBilinearForm_smul_one_apply,
        show (gradient φ (Φ x)).ofLp ⬝ᵥ (G (Φ x)).ofLp = ⟪G (Φ x), gradient φ (Φ x)⟫_ℝ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]] at hA_eq
      simp only [smul_eq_mul, hφ_eval x hx.1, hA_eq, Gtilde, A, htilde, pullbackDensity_apply]
      ring
    have : IsFiniteMeasure (volume.restrict U_s) :=
      ⟨by simpa using (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
    have hint_A : IntegrableOn (fun x ↦ matrixBilinearForm (A x) (gradient ψ x) (Gtilde x))
        U_s volume := by
      obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
        (contDiff_gradient_of_contDiff hψ_cd).continuous.continuousOn
      have hmeas := aestronglyMeasurable_matrixBilinearForm_apply
        (((hA_hol.continuousOn (by norm_num)).mono inter_subset_left).aestronglyMeasurable
          hU_open.measurableSet)
        (contDiff_gradient_of_contDiff hψ_cd).continuous.aestronglyMeasurable
        hGtilde_lp.aestronglyMeasurable
      refine ((hGtilde_lp.integrable one_le_two).norm.const_mul
        (|L_Φ ^ Fintype.card (Fin (m + 2)) * L_inv ^ 2 * Real.exp M_H| *
          max Mψ 0)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      have h1 := hA_ell.upper_bound hx.1 (gradient ψ x) (Gtilde x)
      rw [← matrixBilinearForm_apply] at h1
      have h2 := (hMψ x (ball_subset_closedBall hx.1)).trans (le_max_left _ 0)
      calc |matrixBilinearForm (A x) (gradient ψ x) (Gtilde x)|
          ≤ (L_Φ ^ Fintype.card (Fin (m + 2)) * L_inv ^ 2 * Real.exp M_H) *
              ‖gradient ψ x‖ * ‖Gtilde x‖ := h1
        _ ≤ |L_Φ ^ Fintype.card (Fin (m + 2)) * L_inv ^ 2 * Real.exp M_H| *
              max Mψ 0 * ‖Gtilde x‖ := by gcongr; exact le_abs_self _
    have hint_h : IntegrableOn (fun x ↦ htilde x * ψ x) U_s volume := by
      obtain ⟨Mψ0, hMψ0⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
        hψ_cd.continuous.continuousOn
      refine (integrable_const (M_rhs * max Mψ0 0)).mono'
        (hhtilde_meas.mul hψ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [hhtilde_bdd, ae_restrict_mem hU_open.measurableSet] with x hxh hx
      rw [Real.norm_eq_abs, abs_mul]
      have hψ_le : |ψ x| ≤ max Mψ0 0 := by
        have := hMψ0 x (ball_subset_closedBall hx.1)
        rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      exact mul_le_mul hxh hψ_le (abs_nonneg _) hM_rhs_nn
    rw [integral_sub hint_A hint_h] at hdiff_zero; linarith
  -- Step 5: Pulled-back left and right cap zero-trace limits.
  have htrL_pull : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in U_s ∩ {x | x 0 < R + h}, wtilde x ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_pullback_cap_trace (Φ := Φ) (T := fun h ↦ cylSlab Ω R (R + h)) (g := w)
      (sub_pos.2 hRa) hc_det hball_sub inter_subset_left hΦ_cd hΦ_inj hdet_lb hdet_ub
      (fun _ _ ↦ inter_subset_left)
      (fun _ _ ↦ hU_open.measurableSet.inter (isOpen_lt
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous continuous_const).measurableSet)
      (fun _ _ ↦ by
        rintro y ⟨x, ⟨hxU, hxh⟩, rfl⟩
        refine mem_cylSlab_iff.2 ⟨(hΦ_dom x (hball_sub hxU.1)).2 hxU.2.1, ?_⟩
        rw [hΦ_ax x (hball_sub hxU.1), axialCoord_of_pos hn]; exact ⟨hxU.2.2.1, hxh⟩)
      (fun _ hh _ hy ↦ by
        obtain ⟨hy1, hy2, hy3⟩ := mem_cylSlab_iff.1 hy
        exact mem_cylSlab_iff.2 ⟨hy1, hy2, hy3.trans (by linarith [hh.2])⟩)
      hw_lp hwtilde_lp htrL
  have htrR_pull : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in U_s ∩ {x | a - h < x 0}, (wtilde x - 1) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hvol_slab : volume (cylSlab (n := m + 2) Ω R a) < ⊤ := by
      obtain ⟨C_Ω, hC_Ω⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      refine (measure_mono (t := closedBall 0 (|C_Ω| + max |R| |a|)) fun y hy ↦ ?_).trans_lt
        measure_closedBall_lt_top
      obtain ⟨hy_dom, hy_lo, hy_hi⟩ := mem_cylSlab_iff.1 hy
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖cylCrossProj y‖ ≤ |C_Ω| := by
        have := hC_Ω (mem_cylDomain_iff.1 hy_dom).2
        rw [mem_closedBall, dist_zero_right] at this; exact this.trans (le_abs_self _)
      have h2 : |axialCoord y| ≤ max |R| |a| := abs_le.2
        ⟨by linarith [hy_lo, neg_abs_le R, le_max_left |R| |a|],
         by linarith [hy_hi, le_abs_self a, le_max_right |R| |a|]⟩
      have hsq : ‖y‖ ^ 2 = ‖cylCrossProj y‖ ^ 2 + (axialCoord y) ^ 2 := by
        conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn y]
        exact norm_cylCoordInsert_sq hn _ _
      have hnn : 0 ≤ |C_Ω| + max |R| |a| := by positivity
      nlinarith [norm_nonneg y, norm_nonneg (cylCrossProj y), abs_nonneg (axialCoord y),
        sq_abs (axialCoord y)]
    have : IsFiniteMeasure (volume.restrict (cylSlab Ω R a)) := ⟨by simpa using hvol_slab⟩
    have : IsFiniteMeasure (volume.restrict U_s) :=
      ⟨by simpa using (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
    exact tendsto_pullback_cap_trace (Φ := Φ) (T := fun h ↦ cylSlab Ω (a - h) a)
      (g := fun y ↦ w y - 1) (sub_pos.2 hRa) hc_det hball_sub
      inter_subset_left hΦ_cd hΦ_inj hdet_lb hdet_ub (fun _ _ ↦ inter_subset_left)
      (fun _ _ ↦ hU_open.measurableSet.inter (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous).measurableSet)
      (fun _ _ ↦ by
        rintro y ⟨x, ⟨hxU, hxh⟩, rfl⟩
        refine mem_cylSlab_iff.2 ⟨(hΦ_dom x (hball_sub hxU.1)).2 hxU.2.1, ?_⟩
        rw [hΦ_ax x (hball_sub hxU.1), axialCoord_of_pos hn]; exact ⟨hxh, hxU.2.2.2⟩)
      (fun h hh _ hy ↦ by
        obtain ⟨hy1, hy2, hy3⟩ := mem_cylSlab_iff.1 hy
        exact mem_cylSlab_iff.2 ⟨hy1, (by linarith [hh.2] : R < a - h).trans hy2, hy3⟩)
      (hw_lp.sub (memLp_const 1)) (hwtilde_lp.sub (memLp_const 1)) htrR
  obtain ⟨hA_lo, hA_le, _⟩ := uniformlyEllipticOn_iff.1 hA_ell
  exact ⟨c_det * Real.exp (-M_H) / L_Φ ^ 2,
    L_Φ ^ Fintype.card (Fin (m + 2)) * L_inv ^ 2 * Real.exp M_H, M_rhs, Ka, hU_open,
    hA_lo, hA_le, hM_rhs_nn, hA_ell, hA_hol,
    fun x _ ↦ pullbackPrincipal_scalar_isSymm Φ _ x,
    fun x hx ↦ pullbackPrincipal_scalar_block_diag (hΦ_det x (hball_sub hx))
      (hΦ_orth0 x (hball_sub hx)),
    fun x hx ↦ pullbackPrincipal_scalar_block_diag (hΦ_det x (hball_sub hx))
      (hΦ_orth1 x (hball_sub hx)),
    hwtilde_lp, hGtilde_lp, hwtilde_weak, hhtilde_meas, hhtilde_bdd, hweak_pde,
    htrL_pull, htrR_pull⟩

end PullbackWeakCriticalPoint

/-! ### Section 3: Cylindrical lift of cross-sectional Fermi charts -/

namespace CrossFermiChart

section CylindricalLift

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
  {y₀ : EuclideanSpace ℝ (Fin (d + 1))}

/-- Cylindrical lift `y ↦ (y₀, C.Φ (y'))` of a cross-sectional Fermi chart `C`. -/
def cylΦ (C : TauCeti.PDE.CrossFermiChart Ω y₀) (y : EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  cylCoordInsert (C.Φ (cylCrossProj y)) (axialCoord y)

/-- Cylindrical lift `x ↦ (x₀, C.Ψ (x'))` of the inverse chart `C.Ψ`. -/
def cylΨ (C : TauCeti.PDE.CrossFermiChart Ω y₀) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  cylCoordInsert (C.Ψ (cylCrossProj x)) (axialCoord x)

/-- Open infinite coordinate tube `ℝ × B(0, 2r)` where `cylΦ C` is a `C²` diffeomorphism. -/
def cylTubeBig (C : TauCeti.PDE.CrossFermiChart Ω y₀) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {y | cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r)}

/-- Closed infinite inner coordinate tube `ℝ × closedBall(0, 3r/2)` where `cylAEven C` is
globally `1/2`-Hölder. -/
def cylTube (C : TauCeti.PDE.CrossFermiChart Ω y₀) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {y | cylCrossProj y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 * C.r / 2)}

/-- Open infinite image cylinder `ℝ × C.U = cylΦ C '' cylTubeBig C`. -/
def cylImageBig (C : TauCeti.PDE.CrossFermiChart Ω y₀) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {x | cylCrossProj x ∈ C.U}

/-- Pulled-back principal coefficient matrix of the Laplacian under `cylΦ C`. -/
def cylA (C : TauCeti.PDE.CrossFermiChart Ω y₀) :
    EuclideanSpace ℝ (Fin (d + 2)) → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  pullbackPrincipal (cylΦ C) (fun _ ↦ 1)

/-- Definitional equality for the pulled-back principal coefficient matrix `cylA C`. -/
theorem cylA_eq (C : TauCeti.PDE.CrossFermiChart Ω y₀) :
    cylA C = pullbackPrincipal (cylΦ C) (fun _ ↦ 1) := by rfl

/-- Even reflection of `cylA C` across `{y_{last} = 0}`. -/
def cylAEven (C : TauCeti.PDE.CrossFermiChart Ω y₀) (y : EuclideanSpace ℝ (Fin (d + 2))) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  cylA C (absCoord (Fin.last (d + 1)) y)

variable (C : TauCeti.PDE.CrossFermiChart Ω y₀)

/-- The cylindrical lift `cylΦ C` preserves the axial coordinate. -/
theorem axialCoord_cylΦ (y : EuclideanSpace ℝ (Fin (d + 2))) :
    axialCoord (cylΦ C y) = axialCoord y :=
  axialCoord_cylCoordInsert (Nat.succ_pos _) _ _

/-- Cross-sectional projection of `cylΦ C y` applies `C.Φ` to `cylCrossProj y`. -/
@[simp] theorem cylCrossProj_cylΦ (y : EuclideanSpace ℝ (Fin (d + 2))) :
    cylCrossProj (cylΦ C y) = C.Φ (cylCrossProj y) :=
  cylCrossProj_cylCoordInsert (Nat.succ_pos _) _ _

/-- The inverse cylindrical lift `cylΨ C` preserves the axial coordinate. -/
theorem axialCoord_cylΨ (x : EuclideanSpace ℝ (Fin (d + 2))) :
    axialCoord (cylΨ C x) = axialCoord x :=
  axialCoord_cylCoordInsert (Nat.succ_pos _) _ _

/-- Cross-sectional projection of `cylΨ C x` applies `C.Ψ` to `cylCrossProj x`. -/
@[simp] theorem cylCrossProj_cylΨ (x : EuclideanSpace ℝ (Fin (d + 2))) :
    cylCrossProj (cylΨ C x) = C.Ψ (cylCrossProj x) :=
  cylCrossProj_cylCoordInsert (Nat.succ_pos _) _ _

/-- Membership characterization for the open coordinate tube `cylTubeBig C`. -/
@[simp] theorem mem_cylTubeBig_iff {y : EuclideanSpace ℝ (Fin (d + 2))} :
    y ∈ cylTubeBig C ↔ cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
  Iff.rfl

/-- Membership characterization for the closed inner coordinate tube `cylTube C`. -/
@[simp] theorem mem_cylTube_iff {y : EuclideanSpace ℝ (Fin (d + 2))} :
    y ∈ cylTube C ↔
      cylCrossProj y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 * C.r / 2) :=
  Iff.rfl

/-- Membership characterization for the open image cylinder `cylImageBig C`. -/
@[simp] theorem mem_cylImageBig_iff {x : EuclideanSpace ℝ (Fin (d + 2))} :
    x ∈ cylImageBig C ↔ cylCrossProj x ∈ C.U :=
  Iff.rfl

/-- The infinite coordinate tube `cylTubeBig C` is open. -/
theorem isOpen_cylTubeBig : IsOpen (cylTubeBig C) := isOpen_ball.preimage continuous_cylCrossProj

/-- The infinite image cylinder `cylImageBig C` is open. -/
theorem isOpen_cylImageBig : IsOpen (cylImageBig C) := C.hU_open.preimage continuous_cylCrossProj

/-- The closed inner tube `cylTube C` is contained in the open tube `cylTubeBig C`. -/
theorem cylTube_subset_cylTubeBig : cylTube C ⊆ cylTubeBig C := fun _ hy ↦
  closedBall_subset_ball (by linarith [C.hr]) hy

/-- `cylΦ C` maps `cylTubeBig C` into `cylImageBig C`. -/
theorem cylΦ_mapsTo : MapsTo (cylΦ C) (cylTubeBig C) (cylImageBig C) := fun y hy ↦ by
  change cylCrossProj (cylΦ C y) ∈ C.U
  rw [cylCrossProj_cylΦ C, ← C.hU_eq]; exact ⟨cylCrossProj y, hy, rfl⟩

/-- `cylΨ C` maps `cylImageBig C` into `cylTubeBig C`. -/
theorem cylΨ_mapsTo : MapsTo (cylΨ C) (cylImageBig C) (cylTubeBig C) := fun x hx ↦ by
  change cylCrossProj (cylΨ C x) ∈ ball 0 (2 * C.r)
  rw [cylCrossProj_cylΨ C]; exact C.hΨ_maps hx

/-- `cylΨ C` is a left inverse of `cylΦ C` on `cylTubeBig C`. -/
theorem cylΨ_cylΦ : LeftInvOn (cylΨ C) (cylΦ C) (cylTubeBig C) := fun y hy ↦ by
  change cylCoordInsert (C.Ψ (cylCrossProj (cylΦ C y))) (axialCoord (cylΦ C y)) = y
  rw [cylCrossProj_cylΦ C, axialCoord_cylΦ C, C.hΨΦ hy,
    cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos _)]

/-- `cylΨ C` is a right inverse of `cylΦ C` on `cylImageBig C`. -/
theorem cylΦ_cylΨ : RightInvOn (cylΨ C) (cylΦ C) (cylImageBig C) := fun x hx ↦ by
  change cylCoordInsert (C.Φ (cylCrossProj (cylΨ C x))) (axialCoord (cylΨ C x)) = x
  rw [cylCrossProj_cylΨ C, axialCoord_cylΨ C, C.hΦΨ hx,
    cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos _)]

/-- `cylΦ C` is injective on `cylTubeBig C`. -/
theorem cylΦ_injOn : InjOn (cylΦ C) (cylTubeBig C) := (cylΨ_cylΦ C).injOn

/-- The image of `cylTubeBig C` under `cylΦ C` equals `cylImageBig C`. -/
theorem cylΦ_image_cylTubeBig : cylΦ C '' cylTubeBig C = cylImageBig C :=
  Subset.antisymm (cylΦ_mapsTo C).image_subset ((cylΦ_cylΨ C).surjOn (cylΨ_mapsTo C))

private lemma fin_last_succ_eq :
    (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
  Fin.ext (by simp [Fin.val_last])

/-- `cylΦ C` flattens `cylDomain Ω` to `{0 < y (Fin.last (d + 1))}` on `cylTubeBig C`. -/
theorem cylΦ_mem_cylDomain_iff {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    cylΦ C y ∈ cylDomain Ω ↔ 0 < y (Fin.last (d + 1)) := by
  rw [mem_cylDomain_iff, cylCrossProj_cylΦ C, C.hmem_Ω _ hy,
    cylCrossProj_apply (Nat.succ_pos _), fin_last_succ_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_pos _, h⟩⟩

/-- `cylΦ C` flattens `closure (cylDomain Ω)` to `{0 ≤ y (Fin.last (d + 1))}` on
`cylTubeBig C`. -/
theorem cylΦ_mem_closure_cylDomain_iff {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) : cylΦ C y ∈ closure (cylDomain Ω) ↔ 0 ≤ y (Fin.last (d + 1)) := by
  rw [closure_cylDomain (Nat.succ_pos _), Set.mem_preimage, cylCrossProj_cylΦ C,
    C.hmem_closure _ hy, cylCrossProj_apply (Nat.succ_pos _), fin_last_succ_eq]

/-- `cylΦ C` flattens `cylLateralBoundary Ω` to `{y (Fin.last (d + 1)) = 0}` on
`cylTubeBig C`. -/
theorem cylΦ_mem_cylLateralBoundary_iff {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) : cylΦ C y ∈ cylLateralBoundary Ω ↔ y (Fin.last (d + 1)) = 0 := by
  rw [mem_cylLateralBoundary_iff, cylCrossProj_cylΦ C, C.hmem_frontier _ hy,
    cylCrossProj_apply (Nat.succ_pos _), fin_last_succ_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_pos _, h⟩⟩

/-- Folding the last coordinate preserves membership in `cylTubeBig C`. -/
theorem absCoord_mem_cylTubeBig {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    absCoord (Fin.last (d + 1)) y ∈ cylTubeBig C := by
  change cylCrossProj (absCoord (Fin.last (d + 1)) y) ∈ ball 0 (2 * C.r)
  rw [cylCrossProj_absCoord_last, mem_ball, dist_zero_right, norm_absCoord]
  simpa [cylTubeBig, mem_ball, dist_zero_right] using hy

/-- Linear reflection of the last coordinate preserves membership in `cylTubeBig C`. -/
theorem reflectCoordLinear_last_mem_cylTubeBig {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) : reflectCoordLinear (Fin.last (d + 1)) y ∈ cylTubeBig C := by
  change cylCrossProj (reflectCoordLinear (Fin.last (d + 1)) y) ∈ ball 0 (2 * C.r)
  rw [cylCrossProj_reflectCoordLinear_last, mem_ball, dist_zero_right,
    LinearIsometryEquiv.norm_map]
  simpa [cylTubeBig, mem_ball, dist_zero_right] using hy

/-- Affine reflection of the axial coordinate preserves membership in `cylTubeBig C`. -/
theorem reflectCoordAt_zero_mem_cylTubeBig (a : ℝ) {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) : reflectCoordAt (0 : Fin (d + 2)) a y ∈ cylTubeBig C := by
  change cylCrossProj (reflectCoordAt (0 : Fin (d + 2)) a y) ∈ ball 0 (2 * C.r)
  rw [cylCrossProj_reflectCoordAt_zero]; exact hy

private lemma cylLift_eq_split
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))} :
    (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
        cylCoordInsert (n := d + 2) (f (cylCrossProj y)) (axialCoord y)) =
      fun y ↦ (cylSplitEquiv (Nat.succ_pos (d + 1))).symm
        (Prod.map f id (cylSplitEquiv (Nat.succ_pos (d + 1)) y)) := by
  funext y
  rw [cylSplitEquiv_apply (Nat.succ_pos (d + 1)), Prod.map_apply, id_eq,
    cylSplitEquiv_symm_apply (Nat.succ_pos (d + 1))]

private lemma contDiffOn_cylLift
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hf : ContDiffOn ℝ 2 f s) :
    ContDiffOn ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
        cylCoordInsert (n := d + 2) (f (cylCrossProj y)) (axialCoord y))
      {y | cylCrossProj y ∈ s} := by
  let S := cylSplitEquiv (n := d + 2) (Nat.succ_pos (d + 1))
  rw [cylLift_eq_split]
  refine S.symm.contDiff.comp_contDiffOn
    ((hf.prodMap (contDiff_id.contDiffOn (s := univ))).comp S.contDiff.contDiffOn fun y hy ↦ ?_)
  exact ⟨by rwa [cylSplitEquiv_apply (Nat.succ_pos (d + 1))], trivial⟩

private lemma hasFDerivAt_cylLift
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : cylCrossProj y ∈ s) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦
        cylCoordInsert (n := d + 2) (f (cylCrossProj z)) (axialCoord z))
      (((cylSplitEquiv (Nat.succ_pos (d + 1))).symm.toContinuousLinearMap).comp
        (((fderiv ℝ f (cylCrossProj y)).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
          (cylSplitEquiv (Nat.succ_pos (d + 1))).toContinuousLinearMap)) y := by
  let S := cylSplitEquiv (n := d + 2) (Nat.succ_pos (d + 1))
  have hSy : S y = (cylCrossProj y, axialCoord y) := cylSplitEquiv_apply (Nat.succ_pos (d + 1)) y
  have hfd : HasFDerivAt f (fderiv ℝ f (cylCrossProj y)) (cylCrossProj y) :=
    ((hf.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  have hpm : HasFDerivAt (Prod.map f (id : ℝ → ℝ))
      ((fderiv ℝ f (cylCrossProj y)).prodMap (ContinuousLinearMap.id ℝ ℝ)) (S y) :=
    hSy ▸ HasFDerivAt.prodMap (cylCrossProj y, axialCoord y) hfd (hasFDerivAt_id (axialCoord y))
  rw [cylLift_eq_split, ← ContinuousLinearMap.comp_assoc]
  exact (S.symm.toContinuousLinearMap.hasFDerivAt.comp (S y) hpm).comp y
    S.toContinuousLinearMap.hasFDerivAt

private lemma fderiv_cylLift_apply
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : cylCrossProj y ∈ s)
    (v : EuclideanSpace ℝ (Fin (d + 2))) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦
        cylCoordInsert (n := d + 2) (f (cylCrossProj z)) (axialCoord z)) y v =
      cylCoordInsert (n := d + 2)
        (fderiv ℝ f (cylCrossProj y) (cylCrossProj v)) (axialCoord v) := by
  rw [(hasFDerivAt_cylLift hs hf hy).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    cylSplitEquiv_apply (Nat.succ_pos (d + 1)), cylSplitEquiv_symm_apply (Nat.succ_pos (d + 1))]
  rfl

/-- `cylΦ C` is `C²` on `cylTubeBig C`. -/
theorem contDiffOn_cylΦ : ContDiffOn ℝ 2 (cylΦ C) (cylTubeBig C) := contDiffOn_cylLift C.hΦ_cd

/-- `cylΨ C` is `C²` on `cylImageBig C`. -/
theorem contDiffOn_cylΨ : ContDiffOn ℝ 2 (cylΨ C) (cylImageBig C) := contDiffOn_cylLift C.hΨ_cd

/-- `cylΦ C` is differentiable on `cylTubeBig C`. -/
theorem differentiableOn_cylΦ : DifferentiableOn ℝ (cylΦ C) (cylTubeBig C) :=
  (contDiffOn_cylΦ C).differentiableOn (by norm_num)

/-- `cylΨ C` is differentiable on `cylImageBig C`. -/
theorem differentiableOn_cylΨ : DifferentiableOn ℝ (cylΨ C) (cylImageBig C) :=
  (contDiffOn_cylΨ C).differentiableOn (by norm_num)

/-- Block-diagonal Fréchet derivative of `cylΦ C` at any `y ∈ cylTubeBig C`. -/
theorem hasFDerivAt_cylΦ {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    HasFDerivAt (cylΦ C)
      (((cylSplitEquiv (Nat.succ_pos (d + 1))).symm.toContinuousLinearMap).comp
        (((fderiv ℝ C.Φ (cylCrossProj y)).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
          (cylSplitEquiv (Nat.succ_pos (d + 1))).toContinuousLinearMap)) y :=
  hasFDerivAt_cylLift isOpen_ball C.hΦ_cd hy

/-- Block-diagonal Fréchet derivative of `cylΨ C` at any `x ∈ cylImageBig C`. -/
theorem hasFDerivAt_cylΨ {x : EuclideanSpace ℝ (Fin (d + 2))} (hx : x ∈ cylImageBig C) :
    HasFDerivAt (cylΨ C)
      (((cylSplitEquiv (Nat.succ_pos (d + 1))).symm.toContinuousLinearMap).comp
        (((fderiv ℝ C.Ψ (cylCrossProj x)).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
          (cylSplitEquiv (Nat.succ_pos (d + 1))).toContinuousLinearMap)) x :=
  hasFDerivAt_cylLift C.hU_open C.hΨ_cd hx

/-- Explicit action of `fderiv ℝ (cylΦ C) y` in cylindrical coordinates. -/
theorem fderiv_cylΦ_apply {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C)
    (v : EuclideanSpace ℝ (Fin (d + 2))) :
    fderiv ℝ (cylΦ C) y v =
      cylCoordInsert (fderiv ℝ C.Φ (cylCrossProj y) (cylCrossProj v)) (axialCoord v) :=
  fderiv_cylLift_apply isOpen_ball C.hΦ_cd hy v

/-- Explicit action of `fderiv ℝ (cylΨ C) x` in cylindrical coordinates. -/
theorem fderiv_cylΨ_apply {x : EuclideanSpace ℝ (Fin (d + 2))} (hx : x ∈ cylImageBig C)
    (v : EuclideanSpace ℝ (Fin (d + 2))) :
    fderiv ℝ (cylΨ C) x v =
      cylCoordInsert (fderiv ℝ C.Ψ (cylCrossProj x) (cylCrossProj v)) (axialCoord v) :=
  fderiv_cylLift_apply C.hU_open C.hΨ_cd hx v

/-- `fderiv ℝ (cylΦ C) y` depends only on the cross-sectional projection `cylCrossProj y`. -/
theorem fderiv_cylΦ_eq_of_cylCrossProj_eq {y₁ y₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hy₁ : y₁ ∈ cylTubeBig C) (hy₂ : y₂ ∈ cylTubeBig C) (h : cylCrossProj y₁ = cylCrossProj y₂) :
    fderiv ℝ (cylΦ C) y₁ = fderiv ℝ (cylΦ C) y₂ := by
  ext v; rw [fderiv_cylΦ_apply C hy₁, fderiv_cylΦ_apply C hy₂, h]

/-- Explicit action of `(fderiv ℝ (cylΦ C) y).adjoint` in cylindrical coordinates. -/
theorem adjoint_fderiv_cylΦ_apply {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C)
    (v : EuclideanSpace ℝ (Fin (d + 2))) :
    (fderiv ℝ (cylΦ C) y).adjoint v =
      cylCoordInsert ((fderiv ℝ C.Φ (cylCrossProj y)).adjoint (cylCrossProj v)) (axialCoord v) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fderiv_cylΦ_apply C hy]
  conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos (d + 1)) v]
  conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos (d + 1)) w]
  rw [inner_cylCoordInsert (Nat.succ_pos _), inner_cylCoordInsert (Nat.succ_pos _),
    ContinuousLinearMap.adjoint_inner_right]

private lemma cylCrossProj_single_zero :
    cylCrossProj (EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ)) = 0 := by
  ext j
  rw [cylCrossProj_apply (Nat.succ_pos _), PiLp.ofLp_single]
  have hne : (⟨j.1 + 1, by omega⟩ : Fin (d + 2)) ≠ (0 : Fin (d + 2)) :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

private lemma axialCoord_single_zero :
    axialCoord (EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ)) = 1 := by
  rw [axialCoord_of_pos (Nat.succ_pos _), PiLp.ofLp_single]
  exact Pi.single_eq_same (M := fun _ : Fin (d + 2) ↦ ℝ) (0 : Fin (d + 2)) (1 : ℝ)

private lemma cylCrossProj_single_succ (j : Fin (d + 1)) :
    cylCrossProj (EuclideanSpace.single j.succ (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
  ext l
  rw [cylCrossProj_apply (Nat.succ_pos _), PiLp.ofLp_single, PiLp.ofLp_single]
  have hl : (⟨l.1 + 1, by omega⟩ : Fin (d + 2)) = l.succ := rfl
  rw [hl]
  by_cases hlj : l = j
  · subst hlj; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (fun h ↦ hlj (Fin.succ_injective _ h)), Pi.single_eq_of_ne hlj]

private lemma axialCoord_single_succ (j : Fin (d + 1)) :
    axialCoord (EuclideanSpace.single j.succ (1 : ℝ)) = 0 := by
  rw [axialCoord_of_pos (Nat.succ_pos _), PiLp.ofLp_single]
  exact Pi.single_eq_of_ne (M := fun _ : Fin (d + 2) ↦ ℝ) (Fin.succ_ne_zero j).symm (1 : ℝ)

/-- `fderiv ℝ (cylΦ C) y` fixes the axial unit vector `e₀` on `cylTubeBig C`. -/
theorem fderiv_cylΦ_single_zero {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    fderiv ℝ (cylΦ C) y (EuclideanSpace.single (0 : Fin (d + 2)) 1) =
      EuclideanSpace.single (0 : Fin (d + 2)) 1 := by
  rw [fderiv_cylΦ_apply C hy, cylCrossProj_single_zero, map_zero, axialCoord_single_zero,
    cylCoordInsert_zero_left (Nat.succ_pos _)]; simp

/-- `(fderiv ℝ (cylΦ C) y).adjoint` fixes the axial unit vector `e₀` on `cylTubeBig C`. -/
theorem adjoint_fderiv_cylΦ_single_zero {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) :
    (fderiv ℝ (cylΦ C) y).adjoint (EuclideanSpace.single (0 : Fin (d + 2)) 1) =
      EuclideanSpace.single (0 : Fin (d + 2)) 1 := by
  rw [adjoint_fderiv_cylΦ_apply C hy, cylCrossProj_single_zero, map_zero, axialCoord_single_zero,
    cylCoordInsert_zero_left (Nat.succ_pos _)]; simp

/-- `fderiv ℝ (cylΦ C) y` sends `e_{last}` to the lifted inward unit normal on `cylTubeBig C`. -/
theorem fderiv_cylΦ_single_last {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    fderiv ℝ (cylΦ C) y (EuclideanSpace.single (Fin.last (d + 1)) 1) =
      cylLiftNormal (C.ν (cylCrossProj y)) := by
  have hlast : Fin.last (d + 1) = (Fin.last d).succ := fin_last_succ_eq.symm
  rw [fderiv_cylΦ_apply C hy, hlast, cylCrossProj_single_succ, axialCoord_single_succ,
    C.hΦ_fderiv_last _ hy, cylLiftNormal_def]

/-- `(fderiv ℝ (cylΦ C) y).adjoint` sends the lifted inward normal to `e_{last}` on
`cylTubeBig C`. -/
theorem adjoint_fderiv_cylΦ_liftNormal {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) :
    (fderiv ℝ (cylΦ C) y).adjoint (cylLiftNormal (C.ν (cylCrossProj y))) =
      EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  have hlast : Fin.last (d + 1) = (Fin.last d).succ := fin_last_succ_eq.symm
  rw [adjoint_fderiv_cylΦ_apply C hy, cylLiftNormal_def,
    cylCrossProj_cylCoordInsert (Nat.succ_pos _), axialCoord_cylCoordInsert (Nat.succ_pos _),
    C.hΦ_adjoint_ν _ hy, hlast, ← cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos (d + 1))
      (EuclideanSpace.single (Fin.last d).succ (1 : ℝ)),
    cylCrossProj_single_succ, axialCoord_single_succ]

private lemma opNorm_le_two_of_cylBlock
    {T : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))}
    {S : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hT : ∀ v, T v = cylCoordInsert (S (cylCrossProj v)) (axialCoord v)) (hS : ‖S‖ ≤ 2) :
    ‖T‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖T v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [hT v, norm_cylCoordInsert_sq (Nat.succ_pos _)]
    have hv : ‖v‖ ^ 2 = ‖cylCrossProj v‖ ^ 2 + (axialCoord v) ^ 2 := by
      conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos (d + 1)) v]
      exact norm_cylCoordInsert_sq (Nat.succ_pos _) _ _
    have hSv := (S.le_opNorm (cylCrossProj v)).trans
      (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    have hSv2 : ‖S (cylCrossProj v)‖ ^ 2 ≤ 4 * ‖cylCrossProj v‖ ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hSv; linarith
    rw [mul_pow, hv]; nlinarith [sq_nonneg (axialCoord v)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Uniform operator norm bound `‖fderiv ℝ (cylΦ C) y‖ ≤ 2` on `cylTubeBig C`. -/
theorem norm_fderiv_cylΦ_le {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    ‖fderiv ℝ (cylΦ C) y‖ ≤ 2 :=
  opNorm_le_two_of_cylBlock (fderiv_cylΦ_apply C hy) (C.hLΦ _ hy)

/-- Uniform operator norm bound `‖fderiv ℝ (cylΨ C) x‖ ≤ 2` on `cylImageBig C`. -/
theorem norm_fderiv_cylΨ_le {x : EuclideanSpace ℝ (Fin (d + 2))} (hx : x ∈ cylImageBig C) :
    ‖fderiv ℝ (cylΨ C) x‖ ≤ 2 :=
  opNorm_le_two_of_cylBlock (fderiv_cylΨ_apply C hx) (C.hLΨ _ hx)

/-- Chain-rule inverse identity `(D(cylΨ C) (cylΦ C y)) ∘ (D(cylΦ C) y) = id` on
`cylTubeBig C`. -/
theorem fderiv_cylΨ_comp_fderiv_cylΦ {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) :
    (fderiv ℝ (cylΨ C) (cylΦ C y)).comp (fderiv ℝ (cylΦ C) y) = ContinuousLinearMap.id ℝ _ := by
  have h := TauCeti.fderiv_comp_fderiv_eq_id_of_invOn
    (U := ⟨cylImageBig C, isOpen_cylImageBig C⟩) (V := ⟨cylTubeBig C, isOpen_cylTubeBig C⟩)
    (Φ := cylΨ C) (Ψ := cylΦ C) (differentiableOn_cylΨ C) (cylΨ_mapsTo C)
    (differentiableOn_cylΦ C) (cylΨ_cylΦ C) (cylΦ_cylΨ C) (cylΦ_mapsTo C hy)
  simpa [cylΨ_cylΦ C hy] using h

/-- Uniform coercivity bound `‖v‖ ≤ 2 * ‖fderiv ℝ (cylΦ C) y v‖` on `cylTubeBig C`. -/
theorem norm_le_two_mul_fderiv_cylΦ {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (v : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖v‖ ≤ 2 * ‖fderiv ℝ (cylΦ C) y v‖ := by
  have hcomp := congrArg (fun L ↦ L v) (fderiv_cylΨ_comp_fderiv_cylΦ C hy)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
  conv_lhs => rw [← hcomp]
  exact ((fderiv ℝ (cylΨ C) (cylΦ C y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_cylΨ_le C (cylΦ_mapsTo C hy)) (norm_nonneg _))

private lemma toEuclideanCLM_symm_apply {k : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L i j = (L (EuclideanSpace.single j (1 : ℝ))) i := by
  have h1 := congrArg (fun T ↦ (T (EuclideanSpace.single j (1 : ℝ))) i)
    (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ)) L)
  rw [Matrix.toEuclideanCLM_apply_apply] at h1; simpa using h1

/-- The Jacobian determinant of `cylΦ C` equals that of `C.Φ` at `cylCrossProj y`. -/
theorem det_fderiv_cylΦ {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    (fderiv ℝ (cylΦ C) y).det = (fderiv ℝ C.Φ (cylCrossProj y)).det := by
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (cylΦ C) y)
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ C.Φ (cylCrossProj y))
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = fderiv ℝ (cylΦ C) y :=
    StarAlgEquiv.apply_symm_apply _ _
  have hN : Matrix.toEuclideanCLM (𝕜 := ℝ) N = fderiv ℝ C.Φ (cylCrossProj y) :=
    StarAlgEquiv.apply_symm_apply _ _
  have hM_entry : ∀ i j : Fin (d + 2),
      M i j = (fderiv ℝ (cylΦ C) y (EuclideanSpace.single j (1 : ℝ))) i :=
    toEuclideanCLM_symm_apply _
  have hN_entry : ∀ i j : Fin (d + 1),
      N i j = (fderiv ℝ C.Φ (cylCrossProj y) (EuclideanSpace.single j (1 : ℝ))) i :=
    toEuclideanCLM_symm_apply _
  have hrow0 : ∀ j : Fin (d + 2), M 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    rw [hM_entry]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [fderiv_cylΦ_single_zero C hy, PiLp.ofLp_single, Pi.single_eq_same]; simp
    · rw [fderiv_cylΦ_apply C hy, show (0 : Fin (d + 2)) = ⟨0, Nat.succ_pos _⟩ from rfl,
        cylCoordInsert_apply_zero (Nat.succ_pos _), axialCoord_single_succ]
      simp [Fin.succ_ne_zero]
  have hsub : M.submatrix Fin.succ Fin.succ = N := by
    ext i j
    simp only [Matrix.submatrix_apply, hM_entry, hN_entry]
    rw [fderiv_cylΦ_apply C hy, show i.succ = ⟨i.1 + 1, by omega⟩ from rfl,
      cylCoordInsert_apply_succ (Nat.succ_pos _), cylCrossProj_single_succ]
  rw [← hM, ← hN, Matrix.det_toEuclideanCLM, Matrix.det_toEuclideanCLM,
    Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
  have hrest : ∑ k : Fin (d + 1),
      (-1 : ℝ) ^ (k.succ : ℕ) * M 0 k.succ * (M.submatrix Fin.succ k.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hrow0 k.succ]; simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul]
  rw [hrest, add_zero, hrow0 0]
  simp only [↓reduceIte, Fin.succAbove_zero, hsub, Fin.val_zero, pow_zero, one_mul]

/-- Uniform lower bound `1 / 2 ≤ |(fderiv ℝ (cylΦ C) y).det|` on `cylTubeBig C`. -/
theorem half_le_abs_det_fderiv_cylΦ {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    1 / 2 ≤ |(fderiv ℝ (cylΦ C) y).det| := by
  rw [det_fderiv_cylΦ C hy]; exact C.hdet _ hy

/-- Nonvanishing of the Jacobian determinant `(fderiv ℝ (cylΦ C) y).det` on `cylTubeBig C`. -/
theorem det_fderiv_cylΦ_ne_zero {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    (fderiv ℝ (cylΦ C) y).det ≠ 0 :=
  abs_pos.1 (lt_of_lt_of_le (by norm_num) (half_le_abs_det_fderiv_cylΦ C hy))

/-- Uniform upper bound `|(fderiv ℝ (cylΦ C) y).det| ≤ 2 ^ (d + 2)` on `cylTubeBig C`. -/
theorem abs_det_fderiv_cylΦ_le {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C) :
    |(fderiv ℝ (cylΦ C) y).det| ≤ (2 : ℝ) ^ (d + 2) := by
  refine ((fderiv ℝ (cylΦ C) y).abs_det_le_opNorm_pow).trans ?_
  rw [finrank_euclideanSpace, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_cylΦ_le C hy) _

/-- The pulled-back matrix `cylA C y` depends only on `cylCrossProj y` on `cylTubeBig C`. -/
theorem cylA_eq_of_cylCrossProj_eq {y₁ y₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hy₁ : y₁ ∈ cylTubeBig C) (hy₂ : y₂ ∈ cylTubeBig C) (h : cylCrossProj y₁ = cylCrossProj y₂) :
    cylA C y₁ = cylA C y₂ := by
  dsimp only [cylA]
  rw [pullbackPrincipal_apply, pullbackPrincipal_apply,
    fderiv_cylΦ_eq_of_cylCrossProj_eq C hy₁ hy₂ h]

/-- `cylA C` is invariant under affine reflection of the axial coordinate on `cylTubeBig C`. -/
theorem cylA_reflectCoordAt_zero (a : ℝ) {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) : cylA C (reflectCoordAt (0 : Fin (d + 2)) a y) = cylA C y :=
  cylA_eq_of_cylCrossProj_eq C (reflectCoordAt_zero_mem_cylTubeBig C a hy) hy
    (cylCrossProj_reflectCoordAt_zero a y)

/-- `cylAEven C` is invariant under affine reflection of the axial coordinate on
`cylTubeBig C`. -/
theorem cylAEven_reflectCoordAt_zero (a : ℝ) {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) :
    cylAEven C (reflectCoordAt (0 : Fin (d + 2)) a y) = cylAEven C y := by
  rw [cylAEven, cylAEven]
  refine cylA_eq_of_cylCrossProj_eq C
    (absCoord_mem_cylTubeBig C (reflectCoordAt_zero_mem_cylTubeBig C a hy))
    (absCoord_mem_cylTubeBig C hy) ?_
  rw [cylCrossProj_absCoord_last, cylCrossProj_absCoord_last, cylCrossProj_reflectCoordAt_zero]

/-- `cylAEven C` is invariant under linear reflection of the last coordinate. -/
theorem cylAEven_reflectCoordLinear_last (y : EuclideanSpace ℝ (Fin (d + 2))) :
    cylAEven C (reflectCoordLinear (Fin.last (d + 1)) y) = cylAEven C y := by simp [cylAEven]

/-- `cylAEven C` agrees with `cylA C` on the upper half-space `{0 ≤ y (Fin.last (d + 1))}`. -/
theorem cylAEven_eq_cylA {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : 0 ≤ y (Fin.last (d + 1))) :
    cylAEven C y = cylA C y := by rw [cylAEven, absCoord_eq_self hy]

/-- Symmetry of the pulled-back bilinear form `matrixBilinearForm (cylA C y)` on
`cylTubeBig C`. -/
theorem matrixBilinearForm_cylA_symm {y : EuclideanSpace ℝ (Fin (d + 2))}
    (_hy : y ∈ cylTubeBig C) (η ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) η ξ = matrixBilinearForm (cylA C y) ξ η := by
  have hsymm : (cylA C y).IsSymm := by
    simpa [cylA] using pullbackPrincipal_scalar_isSymm (cylΦ C) (fun _ ↦ (1 : ℝ)) y
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, Matrix.dotProduct_mulVec,
    dotProduct_comm, ← Matrix.mulVec_transpose, hsymm.eq]

private lemma matrixBilinearForm_cylA_single_left {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) {i : Fin (d + 2)} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hfd : fderiv ℝ (cylΦ C) y (EuclideanSpace.single i 1) = u)
    (hadj : (fderiv ℝ (cylΦ C) y).adjoint u = EuclideanSpace.single i 1)
    (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) (EuclideanSpace.single i 1) ξ =
      |(fderiv ℝ (cylΦ C) y).det| * ξ i := by
  have hdet := det_fderiv_cylΦ_ne_zero C hy
  have hunit : IsUnit (fderiv ℝ (cylΦ C) y) := ContinuousLinearMap.isUnit_iff_bijective.2 <|
    (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.isUnit)
  obtain ⟨ζ, hζ, -⟩ := (fderiv ℝ (cylΦ C) y).exists_adjoint_apply_eq_and_norm_le hunit
    (by norm_num) (norm_le_two_mul_fderiv_cylΦ C hy) ξ
  rw [← hζ, ← hadj, cylA, matrixBilinearForm_pullbackPrincipal _ hdet,
    matrixBilinearForm_one_eq_inner]
  congr 1
  calc ⟪u, ζ⟫_ℝ
      = ⟪fderiv ℝ (cylΦ C) y (EuclideanSpace.single i 1), ζ⟫_ℝ := by rw [hfd]
    _ = ⟪EuclideanSpace.single i 1, (fderiv ℝ (cylΦ C) y).adjoint ζ⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ((fderiv ℝ (cylΦ C) y).adjoint ζ) i := by rw [EuclideanSpace.inner_single_left]; simp

/-- Block-diagonal action of `cylA C y` on the axial basis vector `e₀` in the first slot. -/
theorem matrixBilinearForm_cylA_single_zero_left {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) (EuclideanSpace.single (0 : Fin (d + 2)) 1) ξ =
      |(fderiv ℝ (cylΦ C) y).det| * ξ 0 :=
  matrixBilinearForm_cylA_single_left C hy (fderiv_cylΦ_single_zero C hy)
    (adjoint_fderiv_cylΦ_single_zero C hy) ξ

/-- Block-diagonal action of `cylA C y` on the axial basis vector `e₀` in the second slot. -/
theorem matrixBilinearForm_cylA_single_zero_right {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (η : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) η (EuclideanSpace.single (0 : Fin (d + 2)) 1) =
      |(fderiv ℝ (cylΦ C) y).det| * η 0 := by
  rw [matrixBilinearForm_cylA_symm C hy, matrixBilinearForm_cylA_single_zero_left C hy]

/-- Block-diagonal action of `cylA C y` on `e_{last}` in the first slot by Gauss orthogonality. -/
theorem matrixBilinearForm_cylA_single_last_left {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) (EuclideanSpace.single (Fin.last (d + 1)) 1) ξ =
      |(fderiv ℝ (cylΦ C) y).det| * ξ (Fin.last (d + 1)) :=
  matrixBilinearForm_cylA_single_left C hy (fderiv_cylΦ_single_last C hy)
    (adjoint_fderiv_cylΦ_liftNormal C hy) ξ

/-- Block-diagonal action of `cylA C y` on `e_{last}` in the second slot by Gauss
orthogonality. -/
theorem matrixBilinearForm_cylA_single_last_right {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (η : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) η (EuclideanSpace.single (Fin.last (d + 1)) 1) =
      |(fderiv ℝ (cylΦ C) y).det| * η (Fin.last (d + 1)) := by
  rw [matrixBilinearForm_cylA_symm C hy, matrixBilinearForm_cylA_single_last_left C hy]

private lemma matrixBilinearForm_reflect_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {i : Fin k}
    {c : ℝ} (hL : ∀ ξ, matrixBilinearForm A (EuclideanSpace.single i 1) ξ = c * ξ i)
    (hR : ∀ η, matrixBilinearForm A η (EuclideanSpace.single i 1) = c * η i)
    (η ξ : EuclideanSpace ℝ (Fin k)) :
    matrixBilinearForm A (reflectCoordLinear i η) (reflectCoordLinear i ξ) =
      matrixBilinearForm A η ξ := by
  have h1 : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by rw [PiLp.ofLp_single, Pi.single_eq_same]
  simp only [reflectCoordLinear_eq_sub_smul, map_sub, map_smul, sub_apply, smul_apply,
    hL, hR, h1, smul_eq_mul]; ring

/-- Invariance of `matrixBilinearForm (cylA C y)` under reflection in coordinate `0`. -/
theorem matrixBilinearForm_cylA_reflect_zero {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (η ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) (reflectCoordLinear (0 : Fin (d + 2)) η)
        (reflectCoordLinear (0 : Fin (d + 2)) ξ) =
      matrixBilinearForm (cylA C y) η ξ :=
  matrixBilinearForm_reflect_eq (matrixBilinearForm_cylA_single_zero_left C hy)
    (matrixBilinearForm_cylA_single_zero_right C hy) η ξ

/-- Invariance of `matrixBilinearForm (cylA C y)` under reflection in coordinate `last`. -/
theorem matrixBilinearForm_cylA_reflect_last {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (η ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylA C y) (reflectCoordLinear (Fin.last (d + 1)) η)
        (reflectCoordLinear (Fin.last (d + 1)) ξ) =
      matrixBilinearForm (cylA C y) η ξ :=
  matrixBilinearForm_reflect_eq (matrixBilinearForm_cylA_single_last_left C hy)
    (matrixBilinearForm_cylA_single_last_right C hy) η ξ

/-- Invariance of `matrixBilinearForm (cylAEven C y)` under reflection in coordinate `0`. -/
theorem matrixBilinearForm_cylAEven_reflect_zero {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (η ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylAEven C y) (reflectCoordLinear (0 : Fin (d + 2)) η)
        (reflectCoordLinear (0 : Fin (d + 2)) ξ) =
      matrixBilinearForm (cylAEven C y) η ξ :=
  matrixBilinearForm_cylA_reflect_zero C (absCoord_mem_cylTubeBig C hy) η ξ

/-- Invariance of `matrixBilinearForm (cylAEven C y)` under reflection in coordinate `last`. -/
theorem matrixBilinearForm_cylAEven_reflect_last {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hy : y ∈ cylTubeBig C) (η ξ : EuclideanSpace ℝ (Fin (d + 2))) :
    matrixBilinearForm (cylAEven C y) (reflectCoordLinear (Fin.last (d + 1)) η)
        (reflectCoordLinear (Fin.last (d + 1)) ξ) =
      matrixBilinearForm (cylAEven C y) η ξ :=
  matrixBilinearForm_cylA_reflect_last C (absCoord_mem_cylTubeBig C hy) η ξ

/-- Uniform ellipticity of `cylA C` on `cylTubeBig C` with constants
`(1 / 8, 2 ^ (d + 2) * 4)`. -/
theorem uniformlyEllipticOn_cylA :
    UniformlyEllipticOn (cylTubeBig C) (cylA C) (1 / 8) ((2 : ℝ) ^ (d + 2) * 4) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin (d + 2))) ∈ cylTubeBig C := by
    change cylCrossProj (0 : EuclideanSpace ℝ (Fin (d + 2))) ∈ ball 0 (2 * C.r)
    rw [cylCrossProj_zero, mem_ball, dist_self]; linarith [C.hr]
  have h := (uniformlyEllipticOn_const_one_one (n := Fin (d + 2)) (Ω := univ)).pullbackPrincipal
    (Φ := cylΦ C) (L := 2) (L' := 2) (c := 1 / 2) (mapsTo_univ _ _) ⟨0, h0⟩
    (fun _ hy ↦ norm_fderiv_cylΦ_le C hy) (fun _ hy v ↦ norm_le_two_mul_fderiv_cylΦ C hy v)
    (by norm_num) (fun _ hy ↦ half_le_abs_det_fderiv_cylΦ C hy)
  simpa [cylA, Fintype.card_fin] using h.mono_constants (by norm_num) (by norm_num) (by norm_num)

/-- Uniform ellipticity of `cylAEven C` on `cylTubeBig C` with constants
`(1 / 8, 2 ^ (d + 2) * 4)`. -/
theorem uniformlyEllipticOn_cylAEven :
    UniformlyEllipticOn (cylTubeBig C) (cylAEven C) (1 / 8) ((2 : ℝ) ^ (d + 2) * 4) := by
  obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 (uniformlyEllipticOn_cylA C)
  exact uniformlyEllipticOn_iff.2 ⟨h1, h2, fun _ hy ↦ h3 (absCoord_mem_cylTubeBig C hy)⟩

private lemma contDiffOn_cylA_slice :
    ContDiffOn ℝ 1
      (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
        matrixBilinearForm (cylA C (cylCoordInsert (n := d + 2) q 0)))
      (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r)) := by
  let ins : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    ((cylSplitEquiv (Nat.succ_pos (d + 1))).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
  have hins_eq : (ins : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 2))) =
      fun q ↦ cylCoordInsert (n := d + 2) q 0 := funext fun q ↦ by
    dsimp only [ins]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe]
    exact cylSplitEquiv_symm_apply (Nat.succ_pos (d + 1)) (q, 0)
  have hins_maps : MapsTo ins (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r))
      (cylTubeBig C) := fun q hq ↦ by
    change cylCrossProj (ins q) ∈ ball 0 (2 * C.r)
    rw [hins_eq, cylCrossProj_cylCoordInsert (Nat.succ_pos _)]; exact hq
  have h1 := contDiffOn_matrixBilinearForm_pullbackPrincipal_scalar
    (g := ins) (Φ := cylΦ C) (c := fun _ ↦ (1 : ℝ))
    (N := fun q ↦ fderiv ℝ (cylΨ C) (cylΦ C (ins q)))
    ((contDiffOn_cylΦ C |>.fderiv_of_isOpen (m := 1) (isOpen_cylTubeBig C) (by norm_num)).comp
      ins.contDiff.contDiffOn hins_maps)
    (fun _ hq ↦ det_fderiv_cylΦ_ne_zero C (hins_maps hq)) contDiffOn_const
    ((contDiffOn_cylΨ C |>.fderiv_of_isOpen (m := 1) (isOpen_cylImageBig C) (by norm_num)).comp
      (((contDiffOn_cylΦ C).of_le one_le_two).comp ins.contDiff.contDiffOn hins_maps)
      (fun _ hq ↦ cylΦ_mapsTo C (hins_maps hq)))
    (fun _ hq ↦ fderiv_cylΨ_comp_fderiv_cylΦ C (hins_maps hq))
  have h1_eq : (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      (1 : ℝ) • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)) = fun _ ↦ 1 :=
    funext fun _ ↦ one_smul ℝ 1
  rw [h1_eq, hins_eq] at h1
  exact h1

private lemma dist_cylCrossProj_le (y₁ y₂ : EuclideanSpace ℝ (Fin (d + 2))) :
    dist (cylCrossProj y₁) (cylCrossProj y₂) ≤ dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, show cylCrossProj y₁ - cylCrossProj y₂ =
    cylCrossProj (y₁ - y₂) by
      rw [sub_eq_add_neg, sub_eq_add_neg, cylCrossProj_add,
        show -cylCrossProj y₂ = cylCrossProj (-y₂) by
          simpa using (cylCrossProj_smul (-1 : ℝ) y₂).symm]]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord (Nat.succ_pos (d + 1)) (y₁ - y₂)]
  rw [norm_cylCoordInsert_sq (Nat.succ_pos _)]; nlinarith [sq_nonneg (axialCoord (y₁ - y₂))]

/-- Global `1/2`-Hölder continuity of `y ↦ matrixBilinearForm (cylAEven C y)` on the infinite
inner coordinate tube `cylTube C`. -/
theorem exists_holderOnWith_cylAEven :
    ∃ Ka : ℝ≥0,
      HolderOnWith Ka (1 / 2) (fun y ↦ matrixBilinearForm (cylAEven C y)) (cylTube C) := by
  obtain ⟨M₀, hG_lip⟩ :=
    lipschitzOnWith_of_contDiffOn_closedBall (r₁ := 3 * C.r / 2) (by linarith [C.hr])
      (contDiffOn_cylA_slice C)
  let π : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y ↦ absCoord (Fin.last d) (cylCrossProj y)
  have hπ_maps : MapsTo π (cylTube C)
      (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 * C.r / 2)) := fun y hy ↦ by
    have hy' : cylCrossProj y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 * C.r / 2) := hy
    rw [mem_closedBall, dist_zero_right] at hy' ⊢
    rwa [norm_absCoord]
  have hπ_lip : ∀ y₁ ∈ cylTube C, ∀ y₂ ∈ cylTube C, dist (π y₁) (π y₂) ≤ dist y₁ y₂ :=
    fun y₁ _ y₂ _ ↦ by
      have h1 : dist (π y₁) (π y₂) ≤ dist (cylCrossProj y₁) (cylCrossProj y₂) := by
        simpa [π] using (lipschitzWith_absCoord (Fin.last d)).dist_le_mul
          (cylCrossProj y₁) (cylCrossProj y₂)
      exact h1.trans (dist_cylCrossProj_le y₁ y₂)
  have hπ_diam : ∀ y₁ ∈ cylTube C, ∀ y₂ ∈ cylTube C, dist (π y₁) (π y₂) ≤ 3 * C.r :=
    fun y₁ hy₁ y₂ hy₂ ↦ by
      have h1 : dist (π y₁) 0 ≤ 3 * C.r / 2 := by simpa [mem_closedBall] using hπ_maps hy₁
      have h2 : dist (π y₂) 0 ≤ 3 * C.r / 2 := by simpa [mem_closedBall] using hπ_maps hy₂
      calc dist (π y₁) (π y₂) ≤ dist (π y₁) 0 + dist 0 (π y₂) := dist_triangle _ _ _
        _ = dist (π y₁) 0 + dist (π y₂) 0 := by rw [dist_comm 0 (π y₂)]
        _ ≤ 3 * C.r := by linarith
  have hhol := holderOnWith_half_of_lipschitzOnWith (D := 3 * C.r) (by linarith [C.hr])
    hG_lip hπ_maps hπ_lip hπ_diam
  refine ⟨M₀ * (Real.sqrt (3 * C.r)).toNNReal, hhol.congr fun y hy ↦ ?_⟩
  dsimp only [Function.comp_apply, cylAEven, π]; congr 1
  have hins_mem : cylCoordInsert (n := d + 2) (absCoord (Fin.last d) (cylCrossProj y)) 0 ∈
      cylTubeBig C := by
    change cylCrossProj (cylCoordInsert (n := d + 2) _ 0) ∈ ball 0 (2 * C.r)
    rw [cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
    exact closedBall_subset_ball (by linarith [C.hr]) (hπ_maps hy)
  refine cylA_eq_of_cylCrossProj_eq C hins_mem
    (absCoord_mem_cylTubeBig C (cylTube_subset_cylTubeBig C hy)) ?_
  rw [cylCrossProj_cylCoordInsert (Nat.succ_pos _), cylCrossProj_absCoord_last]

end CylindricalLift

end CrossFermiChart

end PaperLib.Analysis.PDE
