/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import PaperLib.Analysis.StokesOseenExterior.StokesHalfSpace

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Boundary `H² × H¹` Regularity for the 3D Stationary Stokes System

Transports `TauCeti.PDE.exists_flattened_stokes_h2_flatBox` to any curved $C^{3,0}$ boundary
chart of an open domain $D \subset \mathbb{R}^3$: rigid-motion invariance (`Section 1–2`),
graph-flattening pullback and zero-trace transfer (`Section 3`), and the curved boundary ball
estimate `TauCeti.PDE.exists_boundary_stokes_h2_ball` on $D \cap B(z, r_0/(4(M+1)))$ (`Section 4`).
-/

public section

noncomputable section

namespace TauCeti.PDE
open PaperLib.Analysis.StokesOseenExterior
open Filter Function _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal BigOperators
section BoundaryStokesRegularity
/-! ## Section 1: Affine Isometries, Orthogonal Matrices, and `Fin 3` Helpers -/

private lemma lp_coeFn_sum_fin3 {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    (u : Fin 3 → Lp E 2 μ) :
    ((∑ i : Fin 3, u i : Lp E 2 μ) : Euclid3 → E) =ᵐ[μ]
      fun x ↦ ∑ i : Fin 3, (u i : Euclid3 → E) x := by
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (u 0 + u 1) (u 2), Lp.coeFn_add (u 0) (u 1)] with x h1 h2
  rw [Fin.sum_univ_three, h1, Pi.add_apply, h2, Pi.add_apply]

private lemma integral_sum_fin3 {μ : Measure Euclid3} (f : Fin 3 → Euclid3 → ℝ)
    (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    (∫ x, ∑ i : Fin 3, f i x ∂μ) = ∑ i : Fin 3, ∫ x, f i x ∂μ := by
  have h1 : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x :=
    funext fun x ↦ Fin.sum_univ_three (fun i ↦ f i x)
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  rw [h1, Fin.sum_univ_three, integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

private lemma integrable_inner_lp {μ : Measure Euclid3} (u v : Lp Euclid3 2 μ) :
    Integrable (fun x ↦ ⟪(u : Euclid3 → Euclid3) x, (v : Euclid3 → Euclid3) x⟫_ℝ) μ := by
  have hm : AEStronglyMeasurable
      (fun x ↦ ⟪(u : Euclid3 → Euclid3) x, (v : Euclid3 → Euclid3) x⟫_ℝ) μ :=
    (Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v)
  refine ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).mono' hm
    (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (Real.norm_eq_abs _).le.trans (abs_real_inner_le_norm _ _)

private def orthMat (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) : ℝ :=
  e.symm (EuclideanSpace.basisFun (Fin 3) ℝ j) i

private lemma orthMat_eq_inner (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    orthMat e i j =
      ⟪e.symm (EuclideanSpace.basisFun (Fin 3) ℝ j),
        EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ := by
  simp only [orthMat, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial]

private lemma orthMat_eq_apply (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    orthMat e i j = e (EuclideanSpace.basisFun (Fin 3) ℝ i) j := by
  rw [orthMat_eq_inner, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul]

private lemma abs_orthMat_le_one (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    |orthMat e i j| ≤ 1 := by
  have h1 : |orthMat e i j| ≤ ‖e.symm (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ := by
    simpa only [orthMat, Real.norm_eq_abs] using
      PiLp.norm_apply_le (e.symm (EuclideanSpace.basisFun (Fin 3) ℝ j)) i
  rw [e.symm.norm_map, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j] at h1
  exact h1

private lemma orthMat_sum_col (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (j k : Fin 3) :
    ∑ i : Fin 3, orthMat e i j * orthMat e i k = if j = k then 1 else 0 := by
  have h1 : ⟪e.symm (EuclideanSpace.basisFun (Fin 3) ℝ j),
      e.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)⟫_ℝ =
      ∑ i : Fin 3, orthMat e i j * orthMat e i k := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [orthMat, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← h1, e.symm.inner_map_map]
  exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal j k

private lemma orthMat_sum_row (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i l : Fin 3) :
    ∑ j : Fin 3, orthMat e i j * orthMat e l j = if i = l then 1 else 0 := by
  have h1 : ⟪e (EuclideanSpace.basisFun (Fin 3) ℝ i),
      e (EuclideanSpace.basisFun (Fin 3) ℝ l)⟫_ℝ =
      ∑ j : Fin 3, orthMat e i j * orthMat e l j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [orthMat_eq_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← h1, e.inner_map_map]
  exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i l

private lemma orthMat_sum_smul_symm_basis (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (i : Fin 3) :
    ∑ j : Fin 3, orthMat e i j • e.symm (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext l
  rw [Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : orthMat e i 0 * e.symm (EuclideanSpace.basisFun (Fin 3) ℝ 0) l +
      orthMat e i 1 * e.symm (EuclideanSpace.basisFun (Fin 3) ℝ 1) l +
      orthMat e i 2 * e.symm (EuclideanSpace.basisFun (Fin 3) ℝ 2) l =
      ∑ j : Fin 3, orthMat e i j * orthMat e l j := by rw [Fin.sum_univ_three]; rfl
  rw [hsum, orthMat_sum_row, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  by_cases hil : i = l
  · subst hil; simp
  · simp [hil, Ne.symm hil]

private lemma orthMat_inner_symm_basis (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (v : Euclid3) (i : Fin 3) :
    ⟪e.symm v, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ =
      ∑ k : Fin 3, orthMat e i k * ⟪v, EuclideanSpace.basisFun (Fin 3) ℝ k⟫_ℝ := by
  rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  have he : e (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ∑ k : Fin 3, orthMat e i k • EuclideanSpace.basisFun (Fin 3) ℝ k := by
    ext k; rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    fin_cases k <;> simp [orthMat_eq_apply]
  rw [he, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]

private lemma abs_det_linearIsometryEquiv (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    |(e : Euclid3 →L[ℝ] Euclid3).det| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (e : Euclid3 →L[ℝ] Euclid3).toLinearMap
  have hMij : ∀ i j : Fin 3, M i j = orthMat e j i := fun i j ↦ by
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    exact (orthMat_eq_apply e j i).symm
  have hMtM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hMij]
    simpa only [mul_comm] using orthMat_sum_row e i j
  have hdet_sq : M.det * M.det = 1 :=
    calc M.det * M.det = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hMtM, Matrix.det_one]
  have hdet_eq : (e : Euclid3 →L[ℝ] Euclid3).det = M.det := (LinearMap.det_toMatrix b _).symm
  rw [hdet_eq]
  nlinarith [abs_mul_abs_self M.det, abs_nonneg M.det]

private lemma linearIsometryEquiv_symm_eq (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3) :
    g.symm.linearIsometryEquiv = g.linearIsometryEquiv.symm := by
  ext v
  have h1 : g (g.symm (v +ᵥ g 0)) = v +ᵥ g 0 := g.apply_symm_apply _
  have h2 : g.symm (v +ᵥ g 0) = g.symm.linearIsometryEquiv v +ᵥ (0 : Euclid3) := by
    simpa only [g.symm_apply_apply] using g.symm.map_vadd (g 0) v
  rw [h2, g.map_vadd] at h1
  have h3 : g.linearIsometryEquiv (g.symm.linearIsometryEquiv v) = v :=
    add_right_cancel (by simpa only [vadd_eq_add] using h1)
  exact congrArg (fun w : Euclid3 ↦ w _)
    (g.linearIsometryEquiv.injective (by rw [h3, LinearIsometryEquiv.apply_symm_apply]))

private lemma fderiv_affineIsometryEquiv (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3) (x : Euclid3) :
    fderiv ℝ g x = (g.linearIsometryEquiv : Euclid3 →L[ℝ] Euclid3) := by
  have hg : ⇑g = fun y ↦ g.linearIsometryEquiv y + g 0 := funext fun y ↦ by
    simpa using g.map_vadd 0 y
  rw [hg]
  exact ((g.linearIsometryEquiv : Euclid3 →L[ℝ] Euclid3).hasFDerivAt.add_const _).fderiv

private lemma isChangeOfVariables_two_affineIsometryEquiv (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hmaps : MapsTo g U V) :
    Wkp.IsChangeOfVariables 2 U V g 1 1 := by
  have hg : ⇑g = fun y ↦ (g.linearIsometryEquiv : Euclid3 →L[ℝ] Euclid3) y + g 0 :=
    funext fun y ↦ by simpa using g.map_vadd 0 y
  refine
    { contDiffOn := by
        rw [hg]
        exact ((g.linearIsometryEquiv : Euclid3 →L[ℝ] Euclid3).contDiff.add
          contDiff_const).contDiffOn
      differentiableOn := by
        rw [hg]
        exact ((g.linearIsometryEquiv :
          Euclid3 →L[ℝ] Euclid3).differentiable.add_const _).differentiableOn
      injOn := g.injective.injOn
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi1 hi2 x _ ↦ by
        have hfd : fderiv ℝ g = fun _ ↦ (g.linearIsometryEquiv : Euclid3 →L[ℝ] Euclid3) :=
          funext (fderiv_affineIsometryEquiv g)
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl
        · rw [norm_iteratedFDeriv_one, fderiv_affineIsometryEquiv]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            simp [g.linearIsometryEquiv.norm_map]
        · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, hfd,
            iteratedFDeriv_const_of_ne one_ne_zero]
          simp
      pos := one_pos
      le_abs_det := fun x _ ↦ by
        rw [fderiv_affineIsometryEquiv, abs_det_linearIsometryEquiv] }

private lemma measurePreserving_restrict_affineIsometryEquiv (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3)) :
    MeasurePreserving g (volume.restrict (U : Set Euclid3)) (volume.restrict (V : Set Euclid3)) :=
  hUV ▸ g.measurePreserving.restrict_preimage V.isOpen.measurableSet

/-! ## Section 2: Rigid-Motion Invariance of Weak Stokes Solutions -/

private lemma preimage_symm_of_eq_preimage (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3)) :
    (V : Set Euclid3) = g.symm ⁻¹' (U : Set Euclid3) := by
  ext x; rw [mem_preimage, hUV, mem_preimage, g.apply_symm_apply]

private lemma norm_sum_orthMat_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (v : Fin 3 → E) (i : Fin 3) :
    ‖∑ j : Fin 3, orthMat e i j • v j‖ ≤ ∑ j : Fin 3, ‖v j‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_orthMat_le_one e i j) (norm_nonneg _)).trans_eq
      (one_mul _)

private lemma rigid_motion_div_eq (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3))
    {h : W1p volume V 2} {u : Fin 3 → W1p volume V 2}
    (hdiv : ∑ j : Fin 3, w1pPartialDerivL (Ω := V) j (u j) = W1p.value h) :
    let e := g.linearIsometryEquiv
    let u_U : Fin 3 → W1p volume U 2 := fun i ↦
      ∑ j : Fin 3, orthMat e i j • W1p.compAffineIsometryEquivL g hUV (u j)
    let h_U : W1p volume U 2 := W1p.compAffineIsometryEquivL g hUV h
    ∑ i : Fin 3, w1pPartialDerivL (Ω := U) i (u_U i) = W1p.value h_U := by
  intro e u_U h_U
  have hg_mp := measurePreserving_restrict_affineIsometryEquiv g hUV
  have hdiv_V : ∀ᵐ x ∂volume.restrict (V : Set Euclid3),
      (∑ j : Fin 3, ⟪W1p.gradient (u j) x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ) =
        W1p.value h x := by
    have hcomp_ae : ∀ j : Fin 3,
        (w1pPartialDerivL (Ω := V) j (u j) : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
          fun x ↦ ⟪W1p.gradient (u j) x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ := fun j ↦ by
      filter_upwards [w1pPartialDerivL_apply_ae (Ω := V) j (u j)] with x hx
      rw [hx, EuclideanSpace.basisFun_apply]
    filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ w1pPartialDerivL (Ω := V) j (u j)),
      ae_all_iff.2 hcomp_ae] with x h1 h2
    have h3 : ((∑ j : Fin 3, w1pPartialDerivL (Ω := V) j (u j) :
        Lp ℝ 2 (volume.restrict (V : Set Euclid3))) : Euclid3 → ℝ) x =
        W1p.value h x := congrFun (congrArg (fun z : Lp ℝ 2 _ ↦ (z : Euclid3 → ℝ)) hdiv) x
    rw [← h3, h1]
    exact Finset.sum_congr rfl fun j _ ↦ (h2 j).symm
  have hpart_i : ∀ i : Fin 3,
      (w1pPartialDerivL (Ω := U) i (u_U i) : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
        fun y ↦ ∑ j : Fin 3, orthMat e i j *
          ⟪e.symm (W1p.gradient (u j) (g y)), EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ := fun i ↦ by
    have hlin : w1pPartialDerivL (Ω := U) i (u_U i) =
        ∑ j : Fin 3, orthMat e i j •
          w1pPartialDerivL (Ω := U) i (W1p.compAffineIsometryEquivL g hUV (u j)) := by
      simp only [u_U, map_sum, map_smul]
    rw [hlin]
    have hsmul_ae : ∀ j : Fin 3,
        ((orthMat e i j • w1pPartialDerivL (Ω := U) i
            (W1p.compAffineIsometryEquivL g hUV (u j)) :
              Lp ℝ 2 (volume.restrict (U : Set Euclid3))) : Euclid3 → ℝ)
          =ᵐ[volume.restrict (U : Set Euclid3)]
          fun y ↦ orthMat e i j *
            ⟪e.symm (W1p.gradient (u j) (g y)), EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (orthMat e i j)
          (w1pPartialDerivL (Ω := U) i (W1p.compAffineIsometryEquivL g hUV (u j))),
        w1pPartialDerivL_apply_ae (Ω := U) i (W1p.compAffineIsometryEquivL g hUV (u j)),
        W1p.gradient_compAffineIsometryEquivL_ae g hUV (u j)] with y h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, EuclideanSpace.basisFun_apply]
    filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ orthMat e i j •
        w1pPartialDerivL (Ω := U) i (W1p.compAffineIsometryEquivL g hUV (u j))),
      ae_all_iff.2 hsmul_ae] with y h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  apply Lp.ext
  filter_upwards [lp_coeFn_sum_fin3 (fun i ↦ w1pPartialDerivL (Ω := U) i (u_U i)),
    ae_all_iff.2 hpart_i, hg_mp.quasiMeasurePreserving.ae hdiv_V,
    W1p.value_compAffineIsometryEquivL_ae g hUV h] with y h1 h2 h3 h4
  rw [h1, h4]
  calc ∑ i : Fin 3, (w1pPartialDerivL (Ω := U) i (u_U i) : Euclid3 → ℝ) y
      = ∑ i : Fin 3, ∑ j : Fin 3, orthMat e i j *
          ∑ k : Fin 3, orthMat e i k *
            ⟪W1p.gradient (u j) (g y), EuclideanSpace.basisFun (Fin 3) ℝ k⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h2 i]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [orthMat_inner_symm_basis e]
    _ = ∑ j : Fin 3, ∑ k : Fin 3, (∑ i : Fin 3, orthMat e i j * orthMat e i k) *
          ⟪W1p.gradient (u j) (g y), EuclideanSpace.basisFun (Fin 3) ℝ k⟫_ℝ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : Fin 3, ⟪W1p.gradient (u j) (g y), EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [orthMat_sum_col e j, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
    _ = W1p.value h (g y) := h3

private lemma rigid_motion_dirichlet (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3))
    (u : Fin 3 → W1p volume V 2) (φ : W1p volume U 2) (i : Fin 3) :
    let e := g.linearIsometryEquiv
    let hVU := preimage_symm_of_eq_preimage g hUV
    let ψV : W1p volume V 2 := W1p.compAffineIsometryEquivL g.symm hVU φ
    let u_U : W1p volume U 2 :=
      ∑ j : Fin 3, orthMat e i j • W1p.compAffineIsometryEquivL g hUV (u j)
    (∫ y in (U : Set Euclid3), ⟪W1p.gradient u_U y, W1p.gradient φ y⟫_ℝ) =
      ∑ j : Fin 3, orthMat e i j *
        ∫ x in (V : Set Euclid3), ⟪W1p.gradient (u j) x, W1p.gradient ψV x⟫_ℝ := by
  intro e hVU ψV u_U
  let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hUV
  have hψV_grad_g : (fun y ↦ W1p.gradient ψV (g y)) =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ e (W1p.gradient φ y) := by
    filter_upwards [hg_mp.quasiMeasurePreserving.ae
      (W1p.gradient_compAffineIsometryEquivL_ae g.symm hVU φ)] with y hy
    rw [hy, linearIsometryEquiv_symm_eq, LinearIsometryEquiv.symm_symm, g.symm_apply_apply]
  have hgrad_uU : W1p.gradient u_U =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ ∑ j : Fin 3, orthMat e i j • e.symm (W1p.gradient (u j) (g y)) := by
    have hlin : W1p.gradient u_U =
        ∑ j : Fin 3, orthMat e i j • W1p.gradient (W1p.compAffineIsometryEquivL g hUV (u j)) := by
      simp only [u_U, ← W1p.gradientL_apply, map_sum, map_smul]
    rw [hlin]
    have hsm_ae : ∀ j : Fin 3,
        ((orthMat e i j • W1p.gradient (W1p.compAffineIsometryEquivL g hUV (u j)) :
            Lp Euclid3 2 (volume.restrict (U : Set Euclid3))) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict (U : Set Euclid3)]
          fun y ↦ orthMat e i j • e.symm (W1p.gradient (u j) (g y)) := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (orthMat e i j)
          (W1p.gradient (W1p.compAffineIsometryEquivL g hUV (u j))),
        W1p.gradient_compAffineIsometryEquivL_ae g hUV (u j)] with y h1 h2
      rw [h1, Pi.smul_apply, h2]
    filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ orthMat e i j •
        W1p.gradient (W1p.compAffineIsometryEquivL g hUV (u j))),
      ae_all_iff.2 hsm_ae] with y h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hrew : (∫ y in (U : Set Euclid3), ⟪W1p.gradient u_U y, W1p.gradient φ y⟫_ℝ) =
      ∫ y in (U : Set Euclid3), ∑ j : Fin 3, orthMat e i j *
        ⟪W1p.gradient (u j) (g y), W1p.gradient ψV (g y)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_uU, hψV_grad_g] with y h1 h2
    rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, LinearIsometryEquiv.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm, h2]
  rw [hrew, integral_sum_fin3]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact hg_mp.integral_comp g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ ⟪W1p.gradient (u j) x, W1p.gradient ψV x⟫_ℝ)
  · intro j
    have hint := integrable_inner_lp (W1p.gradient (u j)) (W1p.gradient ψV)
    exact (hg_mp.integrable_comp_of_integrable hint).const_mul _

private lemma rigid_motion_pressure (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3))
    (p : Lp ℝ 2 (volume.restrict (V : Set Euclid3))) (φ : W1p volume U 2) (i : Fin 3) :
    let e := g.linearIsometryEquiv
    let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hUV
    let hVU := preimage_symm_of_eq_preimage g hUV
    let ψV : W1p volume V 2 := W1p.compAffineIsometryEquivL g.symm hVU φ
    let p_U : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := Lp.compMeasurePreserving g hg_mp p
    (∫ y in (U : Set Euclid3),
        (p_U : Euclid3 → ℝ) y * (w1pPartialDerivL (Ω := U) i φ : Euclid3 → ℝ) y) =
      ∑ j : Fin 3, orthMat e i j *
        ∫ x in (V : Set Euclid3),
          (p : Euclid3 → ℝ) x * (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) x := by
  intro e hg_mp hVU ψV p_U
  have hψV_grad_g : (fun y ↦ W1p.gradient ψV (g y)) =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ e (W1p.gradient φ y) := by
    filter_upwards [hg_mp.quasiMeasurePreserving.ae
      (W1p.gradient_compAffineIsometryEquivL_ae g.symm hVU φ)] with y hy
    rw [hy, linearIsometryEquiv_symm_eq, LinearIsometryEquiv.symm_symm, g.symm_apply_apply]
  have hdiv_φ : (fun y ↦ (w1pPartialDerivL (Ω := U) i φ : Euclid3 → ℝ) y)
      =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ ∑ j : Fin 3,
        orthMat e i j * (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) (g y) := by
    have hpv : ∀ j : Fin 3,
        (fun y ↦ (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) (g y))
          =ᵐ[volume.restrict (U : Set Euclid3)]
          fun y ↦ ⟪W1p.gradient ψV (g y), EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ := fun j ↦ by
      filter_upwards [hg_mp.quasiMeasurePreserving.ae
        (w1pPartialDerivL_apply_ae (Ω := V) j ψV)] with y hy
      rw [hy, EuclideanSpace.basisFun_apply]
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := U) i φ, hψV_grad_g,
      ae_all_iff.2 hpv] with y h1 h2 h3
    rw [h1, ← EuclideanSpace.basisFun_apply, ← orthMat_sum_smul_symm_basis e i, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, h3 j, h2, LinearIsometryEquiv.inner_map_eq_flip]
  have hrew : (∫ y in (U : Set Euclid3),
        (p_U : Euclid3 → ℝ) y * (w1pPartialDerivL (Ω := U) i φ : Euclid3 → ℝ) y) =
      ∫ y in (U : Set Euclid3), ∑ j : Fin 3, orthMat e i j *
        ((p : Euclid3 → ℝ) (g y) * (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) (g y)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving p hg_mp, hdiv_φ] with y h1 h2
    rw [h1, Function.comp_apply, h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, integral_sum_fin3]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact hg_mp.integral_comp g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ (p : Euclid3 → ℝ) x * (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) x)
  · intro j
    have hint : Integrable (fun x ↦ (p : Euclid3 → ℝ) x *
          (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) x)
        (volume.restrict (V : Set Euclid3)) :=
      (Lp.memLp p).integrable_mul (Lp.memLp (w1pPartialDerivL (Ω := V) j ψV))
    exact (hg_mp.integrable_comp_of_integrable hint).const_mul _

private lemma rigid_motion_rhs (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3))
    (f : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3))) (φ : W1p volume U 2) (i : Fin 3) :
    let e := g.linearIsometryEquiv
    let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hUV
    let hVU := preimage_symm_of_eq_preimage g hUV
    let ψV : W1p volume V 2 := W1p.compAffineIsometryEquivL g.symm hVU φ
    let f_U : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) :=
      ∑ j : Fin 3, orthMat e i j • Lp.compMeasurePreserving g hg_mp (f j)
    (∫ y in (U : Set Euclid3), (f_U : Euclid3 → ℝ) y * W1p.value φ y) =
      ∑ j : Fin 3, orthMat e i j *
        ∫ x in (V : Set Euclid3), (f j : Euclid3 → ℝ) x * W1p.value ψV x := by
  intro e hg_mp hVU ψV f_U
  have hψV_val_g : (fun y ↦ W1p.value ψV (g y)) =ᵐ[volume.restrict (U : Set Euclid3)]
      W1p.value φ := by
    filter_upwards [hg_mp.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae g.symm hVU φ)] with y hy
    simpa only [ψV, g.symm_apply_apply] using hy
  have hfU_ae : (f_U : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ ∑ j : Fin 3, orthMat e i j * (f j : Euclid3 → ℝ) (g y) := by
    have hsm_ae : ∀ j : Fin 3,
        ((orthMat e i j • Lp.compMeasurePreserving g hg_mp (f j) :
            Lp ℝ 2 (volume.restrict (U : Set Euclid3))) : Euclid3 → ℝ)
          =ᵐ[volume.restrict (U : Set Euclid3)]
          fun y ↦ orthMat e i j * (f j : Euclid3 → ℝ) (g y) := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (orthMat e i j) (Lp.compMeasurePreserving g hg_mp (f j)),
        Lp.coeFn_compMeasurePreserving (f j) hg_mp] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Function.comp_apply]
    filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ orthMat e i j •
        Lp.compMeasurePreserving g hg_mp (f j)), ae_all_iff.2 hsm_ae] with y h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hrew : (∫ y in (U : Set Euclid3), (f_U : Euclid3 → ℝ) y * W1p.value φ y) =
      ∫ y in (U : Set Euclid3), ∑ j : Fin 3, orthMat e i j *
        ((f j : Euclid3 → ℝ) (g y) * W1p.value ψV (g y)) := by
    refine integral_congr_ae ?_
    filter_upwards [hfU_ae, hψV_val_g] with y h1 h2
    rw [h1, ← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, integral_sum_fin3]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact hg_mp.integral_comp g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ (f j : Euclid3 → ℝ) x * W1p.value ψV x)
  · intro j
    have hint : Integrable (fun x ↦ (f j : Euclid3 → ℝ) x * W1p.value ψV x)
        (volume.restrict (V : Set Euclid3)) :=
      (Lp.memLp (f j)).integrable_mul (Lp.memLp (W1p.value ψV))
    exact (hg_mp.integrable_comp_of_integrable hint).const_mul _

private lemma isWeakStokesOn_affineIsometryEquiv (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3))
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3))}
    {h : W1p volume V 2} {u : Fin 3 → W1p volume V 2}
    {p : Lp ℝ 2 (volume.restrict (V : Set Euclid3))}
    (hs : IsWeakStokesOn V f (W1p.value h) u p) :
    let e := g.linearIsometryEquiv
    let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hUV
    let f_U : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := fun i ↦
      ∑ j : Fin 3, orthMat e i j • Lp.compMeasurePreserving g hg_mp (f j)
    let h_U : W1p volume U 2 := W1p.compAffineIsometryEquivL g hUV h
    let u_U : Fin 3 → W1p volume U 2 := fun i ↦
      ∑ j : Fin 3, orthMat e i j • W1p.compAffineIsometryEquivL g hUV (u j)
    let p_U : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := Lp.compMeasurePreserving g hg_mp p
    IsWeakStokesOn U f_U (W1p.value h_U) u_U p_U ∧
      ((∀ j : Fin 3, u j ∈ w1p0Submodule volume V 2) →
        ∀ i : Fin 3, u_U i ∈ w1p0Submodule volume U 2) ∧
      (∀ i : Fin 3, ‖f_U i‖ ≤ ∑ j : Fin 3, ‖f j‖) ∧
      ‖h_U‖ ≤ ‖h‖ ∧
      (∀ i : Fin 3, ‖u_U i‖ ≤ ∑ j : Fin 3, ‖u j‖) := by
  intro e hg_mp f_U h_U u_U p_U
  let hVU := preimage_symm_of_eq_preimage g hUV
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isWeakStokesOn_iff]
    refine ⟨rigid_motion_div_eq g hUV ((isWeakStokesOn_iff.1 hs).1), fun i φ ↦ ?_⟩
    let φw : W1p volume U 2 := W1p.ofTestFunctionₗ volume U 2 φ
    let ψV : W1p volume V 2 := W1p.compAffineIsometryEquivL g.symm hVU φw
    have hψV_mem : ψV ∈ w1p0Submodule volume V 2 :=
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hVU
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
    change ⟪W1p.gradient (u_U i), W1p.gradient φw⟫_ℝ -
        ⟪p_U, w1pPartialDerivL (Ω := U) i φw⟫_ℝ = ⟪f_U i, W1p.value φw⟫_ℝ
    rw [L2.inner_def, inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
    have h1 : (∫ y in (U : Set Euclid3), ⟪W1p.gradient (u_U i) y, W1p.gradient φw y⟫_ℝ) =
        ∑ j : Fin 3, orthMat e i j *
          ∫ x in (V : Set Euclid3), ⟪W1p.gradient (u j) x, W1p.gradient ψV x⟫_ℝ :=
      rigid_motion_dirichlet g hUV u φw i
    have h2 : (∫ y in (U : Set Euclid3), (p_U : Euclid3 → ℝ) y *
          (w1pPartialDerivL (Ω := U) i φw : Euclid3 → ℝ) y) =
        ∑ j : Fin 3, orthMat e i j * ∫ x in (V : Set Euclid3),
          (p : Euclid3 → ℝ) x * (w1pPartialDerivL (Ω := V) j ψV : Euclid3 → ℝ) x :=
      rigid_motion_pressure g hUV p φw i
    have h3 : (∫ y in (U : Set Euclid3), (f_U i : Euclid3 → ℝ) y * W1p.value φw y) =
        ∑ j : Fin 3, orthMat e i j *
          ∫ x in (V : Set Euclid3), (f j : Euclid3 → ℝ) x * W1p.value ψV x :=
      rigid_motion_rhs g hUV f φw i
    refine (congrArg₂ (· - ·) h1 h2).trans ((Finset.sum_sub_distrib _ _).symm.trans ?_)
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h3.symm
    have hj := hs.test_w1p0 j hψV_mem
    rw [L2.inner_def, inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real] at hj
    exact (mul_sub _ _ _).symm.trans (congrArg (orthMat e i j * ·) hj)
  · intro hu0 i
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV (hu0 j))
  · intro i
    refine (norm_sum_orthMat_smul_le e (fun j ↦ Lp.compMeasurePreserving g hg_mp (f j)) i).trans ?_
    exact Finset.sum_le_sum fun j _ ↦ by rw [Lp.norm_compMeasurePreserving]
  · exact W1p.norm_compAffineIsometryEquivL_le g hUV h
  · intro i
    refine (norm_sum_orthMat_smul_le e
      (fun j ↦ W1p.compAffineIsometryEquivL g hUV (u j)) i).trans ?_
    exact Finset.sum_le_sum fun j _ ↦ W1p.norm_compAffineIsometryEquivL_le g hUV (u j)

/-! ## Section 3: Flattening Pullback to `flatBoxOpen r₀` and Zero-Trace Transfer -/

private lemma abs_profile_le_mul_norm {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (h0 : ψ 0 = 0) (y' : EuclideanSpace ℝ (Fin 2)) :
    |ψ y'| ≤ M * ‖y'‖ := by
  have hd : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ ψ x :=
    (hψ.contDiff.of_le (by norm_num)).differentiable one_ne_zero
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ ψ x‖ ≤ M := fun x ↦ by
    rw [← norm_iteratedFDeriv_one]; exact hψ.deriv_le 1 (by norm_num) x
  simpa only [Real.norm_eq_abs, h0, sub_zero] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd x) (fun x _ ↦ hfd x)
      (mem_univ 0) (mem_univ y')

private lemma continuous_flattenPsi {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) : Continuous (flattenPsi ψ) := by
  rw [flattenPsi_eq_flattenPhi_neg]
  exact (contDiff_flattenPhi hψ.neg.contDiff).continuous

private lemma fderiv_flattenPhi_apply {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (y v : Euclid3) :
    fderiv ℝ (flattenPhi ψ) y v =
      v + fderiv ℝ ψ (tangentialCoord y) (tangentialCoord v) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hψd : DifferentiableAt ℝ ψ (tangentialCoordCLM y) := by
    rw [tangentialCoordCLM_apply]
    exact (hψ.contDiff.differentiable (by norm_num)) _
  have hphi : flattenPhi ψ = fun z : Euclid3 ↦
      z + ψ (tangentialCoordCLM z) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext z i; fin_cases i
    · have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (tangentialCoord_flattenPhi ψ z)
      simp only [tangentialCoord_apply] at h
      simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using h
    · have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (tangentialCoord_flattenPhi ψ z)
      simp only [tangentialCoord_apply] at h
      simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using h
    · simp [tangentialCoordCLM_apply, PiLp.add_apply, PiLp.smul_apply, flattenPhi_apply_two]
  have hcomp : HasFDerivAt (fun z : Euclid3 ↦ ψ (tangentialCoordCLM z))
      ((fderiv ℝ ψ (tangentialCoordCLM y)).comp tangentialCoordCLM) y :=
    hψd.hasFDerivAt.comp y tangentialCoordCLM.hasFDerivAt
  have hfd : fderiv ℝ (flattenPhi ψ) y = ContinuousLinearMap.id ℝ Euclid3 +
      ((fderiv ℝ ψ (tangentialCoordCLM y)).comp tangentialCoordCLM).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    rw [hphi]; exact ((hasFDerivAt_id y).add (hcomp.smul_const _)).fderiv
  rw [hfd]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, tangentialCoordCLM_apply]

private lemma fderiv_profile_tangential_single {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (y : Euclid3) (j : Fin 3) :
    fderiv ℝ ψ (tangentialCoord y) (tangentialCoord (EuclideanSpace.single j (1 : ℝ))) =
      flatSlope3 ψ j y := by
  let hψd := hψ.contDiff.differentiable (by norm_num)
  have hJ : ∀ i k : Fin 3, flattenJacMatrix (-ψ) y i k =
      (fderiv ℝ (flattenPhi (-ψ)) y (EuclideanSpace.single k (1 : ℝ))) i := fun i k ↦ by
    rw [fderiv_flattenPhi_eq_toEuclideanCLM hψd.neg y, Matrix.toEuclideanCLM_apply_apply]
    simp [PiLp.single_apply]
  fin_cases j
  · have h02 := flatPrincipal_entry_02 hψd y
    rw [flatPrincipal_apply hψd y, Matrix.mul_apply, Fin.sum_univ_three] at h02
    simp only [Matrix.transpose_apply, hJ, fderiv_flattenPhi_apply hψ.neg, fderiv_neg,
      neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h02
    change fderiv ℝ ψ (tangentialCoord y)
        (tangentialCoord (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = flatSlope3 ψ 0 y
    rw [flatSlope3_zero]; linarith
  · have h12 := flatPrincipal_entry_12 hψd y
    rw [flatPrincipal_apply hψd y, Matrix.mul_apply, Fin.sum_univ_three] at h12
    simp only [Matrix.transpose_apply, hJ, fderiv_flattenPhi_apply hψ.neg, fderiv_neg,
      neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h12
    change fderiv ℝ ψ (tangentialCoord y)
        (tangentialCoord (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = flatSlope3 ψ 1 y
    rw [flatSlope3_one]; linarith
  · change fderiv ℝ ψ (tangentialCoord y)
        (tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = flatSlope3 ψ 2 y
    rw [flatSlope3_two, show tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0
      from by simpa using tangentialCoord_single_two 1, map_zero]

private lemma fderiv_flattenPhi_flatDir {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (y : Euclid3) (j : Fin 3) :
    fderiv ℝ (flattenPhi ψ) y
        (EuclideanSpace.single j (1 : ℝ) -
          flatSlope3 ψ j y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  rw [fderiv_flattenPhi_apply hψ y]
  have htan : tangentialCoord (EuclideanSpace.single j (1 : ℝ) -
      flatSlope3 ψ j y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      tangentialCoord (EuclideanSpace.single j (1 : ℝ)) := by
    rw [← tangentialCoordCLM_apply, map_sub, map_smul, tangentialCoordCLM_apply,
      tangentialCoordCLM_apply, show tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0
        from by simpa using tangentialCoord_single_two 1, smul_zero, sub_zero]
  rw [htan, fderiv_profile_tangential_single hψ y j, sub_add_cancel]

private lemma flatDerivL_compL_flattenPhi_ae {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U V : Opens Euclid3}
    (hmaps : MapsTo (flattenPhi ψ) U V) (j : Fin 3) (w : W1p volume V 2) :
    let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hmaps
    (flatDerivL hψ U j (W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
        hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det w) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ (w1pPartialDerivL (Ω := V) j w : Euclid3 → ℝ) (flattenPhi ψ y) := by
  intro hΦ
  let wU := W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
    hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det w
  have hpart_pull := hΦ.ae_comp (w1pPartialDerivL_apply_ae (Ω := V) j w)
  filter_upwards [flatDerivL_apply_ae hψ (Ω := U) j wU,
    W1p.gradient_compL_ae (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
      hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det w, hpart_pull] with y h1 h2 h3
  rw [h1, h2, h3]
  have hdir : ⟪(fderiv ℝ (flattenPhi ψ) y).adjoint (W1p.gradient w (flattenPhi ψ y)),
        EuclideanSpace.single j (1 : ℝ) -
          flatSlope3 ψ j y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ =
      ⟪W1p.gradient w (flattenPhi ψ y), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, fderiv_flattenPhi_flatDir hψ y j]
  rw [← hdir, inner_sub_right, real_inner_smul_right]

private lemma cov_flattenPhi_integral {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U V : Opens Euclid3}
    (hmaps : MapsTo (flattenPhi ψ) U V) (hPsi_maps : MapsTo (flattenPsi ψ) V U)
    (G : Euclid3 → ℝ) :
    (∫ y in (U : Set Euclid3), G (flattenPhi ψ y)) = ∫ x in (V : Set Euclid3), G x := by
  have himage : flattenPhi ψ '' (U : Set Euclid3) = (V : Set Euclid3) :=
    Subset.antisymm hmaps.image_subset fun x hxV ↦
      ⟨flattenPsi ψ x, hPsi_maps hxV, flattenPhi_flattenPsi ψ x⟩
  have hfd : ∀ y ∈ (U : Set Euclid3),
      HasFDerivWithinAt (flattenPhi ψ) (fderiv ℝ (flattenPhi ψ) y) (U : Set Euclid3) y :=
    fun y _ ↦ ((contDiff_flattenPhi hψ.contDiff).differentiable (by norm_num) y).hasFDerivAt
      |>.hasFDerivWithinAt
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet
    hfd (flattenPhi_injective ψ).injOn G
  rw [himage] at h1
  rw [h1]
  refine setIntegral_congr_ae U.isOpen.measurableSet (Filter.Eventually.of_forall fun y _ ↦ ?_)
  rw [det_fderiv_flattenPhi (hψ.contDiff.differentiable (by norm_num)) y, abs_one, one_smul]

private lemma matrixBilinearForm_flatPrincipal_eq {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (y a b a' b' : Euclid3)
    (ha : ∀ k : Fin 3, a k - flatSlope3 ψ k y * a 2 = a' k)
    (hb : ∀ k : Fin 3, b k - flatSlope3 ψ k y * b 2 = b' k) :
    matrixBilinearForm (flatPrincipal ψ y) a b = ⟪a', b'⟫_ℝ := by
  rw [matrixBilinearForm_flatPrincipal (hψ.contDiff.differentiable (by norm_num))]
  have ha0 := ha 0; rw [flatSlope3_zero] at ha0
  have ha1 := ha 1; rw [flatSlope3_one] at ha1
  have ha2 := ha 2; rw [flatSlope3_two, zero_mul, sub_zero] at ha2
  have hb0 := hb 0; rw [flatSlope3_zero] at hb0
  have hb1 := hb 1; rw [flatSlope3_one] at hb1
  have hb2 := hb 2; rw [flatSlope3_two, zero_mul, sub_zero] at hb2
  rw [ha0, ha1, ha2, hb0, hb1, hb2, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma energyFormH1_flatPrincipal_compL_flattenPhi {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {U V : Opens Euclid3}
    (hmaps : MapsTo (flattenPhi ψ) U V) (hPsi_maps : MapsTo (flattenPsi ψ) V U)
    (u w : W1p volume V 2) :
    let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hmaps
    energyFormH1 (flatPrincipal ψ) 0 0
      (W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
        hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det u)
      (W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
        hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det w) =
      ∫ x in (V : Set Euclid3), ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ := by
  intro hΦ
  let uU := W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
    hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det u
  let wU := W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
    hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det w
  change energyFormH1 (flatPrincipal ψ) 0 0 uU wU = _
  rw [energyFormH1_def, ← cov_flattenPhi_integral hψ hmaps hPsi_maps
    (fun x ↦ ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ)]
  refine integral_congr_ae ?_
  have hu_fd := fun k : Fin 3 ↦ flatDerivL_compL_flattenPhi_ae hψ hmaps k u
  have hw_fd := fun k : Fin 3 ↦ flatDerivL_compL_flattenPhi_ae hψ hmaps k w
  have hu_fl := fun k : Fin 3 ↦ flatDerivL_apply_ae hψ (Ω := U) k uU
  have hw_fl := fun k : Fin 3 ↦ flatDerivL_apply_ae hψ (Ω := U) k wU
  have hu_p := fun k : Fin 3 ↦ hΦ.ae_comp (w1pPartialDerivL_apply_ae (Ω := V) k u)
  have hw_p := fun k : Fin 3 ↦ hΦ.ae_comp (w1pPartialDerivL_apply_ae (Ω := V) k w)
  filter_upwards [ae_all_iff.2 hu_fd, ae_all_iff.2 hw_fd, ae_all_iff.2 hu_fl, ae_all_iff.2 hw_fl,
    ae_all_iff.2 hu_p, ae_all_iff.2 hw_p] with y h1 h2 h3 h4 h5 h6
  have hcoord : ∀ (v : Euclid3) (k : Fin 3),
      ⟪v, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = v k := fun v k ↦ by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  simp only [Pi.zero_apply, energyIntegrand_apply, jetField_apply, driftForm_apply,
    massForm_apply, inner_zero_left, zero_mul, add_zero]
  rw [real_inner_comm]
  refine matrixBilinearForm_flatPrincipal_eq hψ y _ _ _ _ (fun k ↦ ?_) (fun k ↦ ?_)
  · have ha := h4 k; have hb := h2 k; have hc := h6 k
    rw [hcoord, hcoord] at ha; rw [hcoord] at hc; rw [← ha, hb, hc]
  · have ha := h3 k; have hb := h1 k; have hc := h5 k
    rw [hcoord, hcoord] at ha; rw [hcoord] at hc; rw [← ha, hb, hc]

private lemma wkp_compL0_ae {U V : Opens Euclid3} {Φ : Euclid3 → Euclid3} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables 2 U V Φ L c) (g : Lp ℝ 2 (volume.restrict (V : Set Euclid3))) :
    ((Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top g :
        Lp ℝ 2 (volume.restrict (U : Set Euclid3))) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (U : Set Euclid3)] fun y ↦ (g : Euclid3 → ℝ) (Φ y) := by
  let g0 : Wkp volume V 2 0 := g
  have h1 := Wkp.value_compL_ae (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top g0
  have h2 : Wkp.value 0 (Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top g0) =
      Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top g0 := Wkp.value_zero _
  have h3 : Wkp.value 0 g0 = g0 := Wkp.value_zero _
  rw [h2, h3] at h1; exact h1

private lemma inner_compL0_flattenPhi_eq {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U V : Opens Euclid3}
    (hmaps : MapsTo (flattenPhi ψ) U V) (hPsi_maps : MapsTo (flattenPsi ψ) V U)
    (hΦ : Wkp.IsChangeOfVariables 2 U V (flattenPhi ψ) (1 + M) 1)
    (g : Lp ℝ 2 (volume.restrict (V : Set Euclid3)))
    (a : Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (b : Lp ℝ 2 (volume.restrict (V : Set Euclid3)))
    (hab : (a : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
      fun y ↦ (b : Euclid3 → ℝ) (flattenPhi ψ y)) :
    ⟪Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top g, a⟫_ℝ = ⟪g, b⟫_ℝ := by
  rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real,
    ← cov_flattenPhi_integral hψ hmaps hPsi_maps
      (fun x ↦ (g : Euclid3 → ℝ) x * (b : Euclid3 → ℝ) x)]
  refine integral_congr_ae ?_
  filter_upwards [wkp_compL0_ae hΦ g, hab] with y h1 h2; rw [h1, h2]

private lemma isWeakFlattenedStokesOn_pullback_flattenPhi {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ) {U V : Opens Euclid3}
    (hmaps : MapsTo (flattenPhi ψ) U V) (hPsi_maps : MapsTo (flattenPsi ψ) V U)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3))}
    {h : W1p volume V 2} {u : Fin 3 → W1p volume V 2}
    {p : Lp ℝ 2 (volume.restrict (V : Set Euclid3))}
    (hs : IsWeakStokesOn V f (W1p.value h) u p) :
    let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hmaps
    let fU : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := fun j ↦
      Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top (f j)
    let hU : W1p volume U 2 := W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn
      hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det h
    let uU : Fin 3 → W1p volume U 2 := fun j ↦
      W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn hΦ.mapsTo
        hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det (u j)
    let pU : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) :=
      Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top p
    IsWeakFlattenedStokesOn hψ U fU hU uU pU := by
  intro hΦ fU hU uU pU
  let hΨ := hψ.isChangeOfVariables_two_flattenPsi (by norm_num) hPsi_maps
  rw [isWeakFlattenedStokesOn_iff hψ]
  refine ⟨?_, fun j φ ↦ ?_⟩
  · apply Lp.ext
    have hdivV := (isWeakStokesOn_iff.1 hs).1
    have hsum_V : ∀ᵐ x ∂volume.restrict (V : Set Euclid3),
        (∑ j : Fin 3, (w1pPartialDerivL (Ω := V) j (u j) : Euclid3 → ℝ) x) = W1p.value h x := by
      filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ w1pPartialDerivL (Ω := V) j (u j))] with x hx
      have h3 : ((∑ j : Fin 3, w1pPartialDerivL (Ω := V) j (u j) :
          Lp ℝ 2 (volume.restrict (V : Set Euclid3))) : Euclid3 → ℝ) x =
          W1p.value h x := congrFun (congrArg (fun z : Lp ℝ 2 _ ↦ (z : Euclid3 → ℝ)) hdivV) x
      rw [← h3, hx]
    filter_upwards [lp_coeFn_sum_fin3 (fun j ↦ flatDerivL hψ U j (uU j)),
      ae_all_iff.2 (fun j ↦ flatDerivL_compL_flattenPhi_ae hψ hmaps j (u j)),
      hΦ.ae_comp hsum_V, W1p.value_compL_ae (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn
        hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det h] with y h1 h2 h3 h4
    rw [h1, h4, ← h3]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  · let φV : W1p volume V 2 := W1p.compL (flattenPsi ψ) ENNReal.ofNat_ne_top hΨ.differentiableOn
      hΨ.injOn hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det (φ : W1p volume U 2)
    have hφV_mem : φV ∈ w1p0Submodule volume V 2 :=
      W1p.compL_mem_w1p0Submodule_of_leftInvOn (flattenPsi ψ) ENNReal.ofNat_ne_top
        hΨ.differentiableOn hΨ.injOn hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det
        hΦ.differentiableOn.continuousOn hΦ.mapsTo (fun x _ ↦ flattenPhi_flattenPsi ψ x) φ.2
    have hφ_eq : W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
        hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det φV = (φ : W1p volume U 2) :=
      W1p.compL_compL_of_leftInvOn (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn
        hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det hΨ.differentiableOn hΨ.injOn
        hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det (fun y _ ↦ flattenPsi_flattenPhi ψ y)
        (φ : W1p volume U 2)
    have hdir : energyFormH1 (flatPrincipal ψ) 0 0 (uU j) (φ : W1p volume U 2) =
        ⟪W1p.gradient (u j), W1p.gradient φV⟫_ℝ := by
      rw [L2.inner_def, ← hφ_eq]
      exact energyFormH1_flatPrincipal_compL_flattenPhi hψ hmaps hPsi_maps (u j) φV
    have hfd := flatDerivL_compL_flattenPhi_ae hψ hmaps j φV
    dsimp only at hfd; rw [hφ_eq] at hfd
    have hpress : ⟪pU, flatDerivL hψ U j (φ : W1p volume U 2)⟫_ℝ =
        ⟪p, w1pPartialDerivL (Ω := V) j φV⟫_ℝ :=
      inner_compL0_flattenPhi_eq hψ hmaps hPsi_maps hΦ p _ _ hfd
    have hval := W1p.value_compL_ae (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn
      hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det φV
    rw [hφ_eq] at hval
    have hrhs : ⟪fU j, W1p.value (φ : W1p volume U 2)⟫_ℝ = ⟪f j, W1p.value φV⟫_ℝ :=
      inner_compL0_flattenPhi_eq hψ hmaps hPsi_maps hΦ (f j) _ _ hval
    exact (congrArg₂ (Sub.sub : ℝ → ℝ → ℝ) hdir hpress).trans
      ((hs.test_w1p0 j hφV_mem).trans hrhs.symm)

private def chartRigidMap (C : BoundaryGraphChart 3) : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 :=
  C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Euclid3 C.center)

private lemma chartRigidMap_apply (C : BoundaryGraphChart 3) (y : Euclid3) :
    chartRigidMap C y = C.fromCoord y := by
  simp only [chartRigidMap, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    BoundaryGraphChart.fromCoord_apply, vadd_eq_add]

private lemma chartRigidMap_zero (C : BoundaryGraphChart 3) : chartRigidMap C 0 = C.center := by
  rw [chartRigidMap_apply, BoundaryGraphChart.fromCoord_apply, map_zero, add_zero]

private lemma mapsTo_flattenPhi_flatBox_rot {M r₀ : ℝ} (hr₀ : 0 < r₀)
    {D : Opens Euclid3} {C : BoundaryGraphChart 3}
    (hψ : IsFlatGraphProfile 3 M C.profile) (h0 : C.profile 0 = 0)
    (hmatch : C.MatchesCylinder r₀ M (D : Set Euclid3)) :
    let D_rot : Opens Euclid3 :=
      ⟨chartRigidMap C ⁻¹' (D : Set Euclid3), D.isOpen.preimage (chartRigidMap C).continuous⟩
    MapsTo (flattenPhi C.profile) (flatBox r₀) (D_rot : Set Euclid3) := by
  intro D_rot y hy
  rw [mem_flatBox] at hy
  have habs_ψ : |C.profile (tangentialCoord y)| ≤ M * r₀ :=
    (abs_profile_le_mul_norm hψ h0 (tangentialCoord y)).trans
      (mul_le_mul_of_nonneg_left hy.1.le hψ.pos.le)
  have hvert : verticalCoord (flattenPhi C.profile y) = y 2 + C.profile (tangentialCoord y) := by
    rw [verticalCoord_apply_of_pos (by norm_num : 0 < 3)]; exact flattenPhi_apply_two C.profile y
  have hcyl : flattenPhi C.profile y ∈ boundaryCylinder 3 r₀ M := by
    rw [mem_boundaryCylinder, tangentialCoord_flattenPhi, hvert]
    refine ⟨hy.1, ?_⟩
    have h1 := abs_add_le (y 2) (C.profile (tangentialCoord y))
    rw [abs_of_pos hy.2.1] at h1; nlinarith [hψ.pos]
  have hgt : C.profile (tangentialCoord (flattenPhi C.profile y)) <
      verticalCoord (flattenPhi C.profile y) := by
    rw [tangentialCoord_flattenPhi, hvert]; linarith
  have hmem : flattenPhi C.profile y ∈
      C.toCoord '' (D : Set Euclid3) ∩ boundaryCylinder 3 r₀ M := by
    rw [(BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1]; exact ⟨hcyl, hgt⟩
  have hD : C.fromCoord (flattenPhi C.profile y) ∈ (D : Set Euclid3) :=
    C.mem_image_toCoord.1 hmem.1
  change chartRigidMap C (flattenPhi C.profile y) ∈ (D : Set Euclid3)
  rw [chartRigidMap_apply]; exact hD

private lemma exists_c1_bounds_of_contDiff_compact {η : Euclid3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) :
    ∃ Mη : ℝ, 0 ≤ Mη ∧ (∀ x : Euclid3, |η x| ≤ Mη) ∧ (∀ x : Euclid3, ‖gradient η x‖ ≤ Mη) := by
  have h1 := hη_cd.continuous.bounded_above_of_compact_support hη_cs
  have hη1 : ContDiff ℝ 1 η := hη_cd.of_le (WithTop.coe_le_coe.2 le_top)
  have hg_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp (hη1.continuous_fderiv one_ne_zero)
  have hg_cs : HasCompactSupport (gradient η) := by
    refine HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun x hx ↦ ?_
    by_contra hnot
    have hzero : η =ᶠ[nhds x] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ η x = 0 := by rw [hzero.fderiv_eq]; simp
    exact hx (by simp [gradient, hfd])
  rcases h1 with ⟨C₁, hC₁⟩
  rcases hg_cont.bounded_above_of_compact_support hg_cs with ⟨C₂, hC₂⟩
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (show |η x| = ‖η x‖ from (Real.norm_eq_abs _).symm).trans_le
      ((hC₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hC₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma zero_trace_pullback_flattenPhi {M r₀ : ℝ} (hr₀ : 0 < r₀)
    {D : Opens Euclid3} {C : BoundaryGraphChart 3}
    (hψ : IsFlatGraphProfile 3 M C.profile) (h0 : C.profile 0 = 0)
    (hmatch : C.MatchesCylinder r₀ M (D : Set Euclid3)) :
    let D_rot : Opens Euclid3 :=
      ⟨chartRigidMap C ⁻¹' (D : Set Euclid3), D.isOpen.preimage (chartRigidMap C).continuous⟩
    let V_img : Opens Euclid3 :=
      ⟨flattenPsi C.profile ⁻¹' flatBox r₀,
        (isOpen_flatBox r₀).preimage (continuous_flattenPsi hψ)⟩
    have hV_le : V_img ≤ D_rot := fun x hx ↦ by
      have h1 := mapsTo_flattenPhi_flatBox_rot hr₀ hψ h0 hmatch hx
      rwa [flattenPhi_flattenPsi] at h1
    have hmaps : MapsTo (flattenPhi C.profile) (flatBoxOpen r₀) V_img := fun y hy ↦ by
      change flattenPsi C.profile (flattenPhi C.profile y) ∈ flatBox r₀
      rwa [flattenPsi_flattenPhi]
    let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hmaps
    ∀ (u : W1p volume D_rot 2), u ∈ w1p0Submodule volume D_rot 2 →
      ∀ (η : Euclid3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ ball (0 : Euclid3) r₀ →
        ∃ v : W1p0 volume (flatBoxOpen r₀) 2,
          W1p.value (v : W1p volume (flatBoxOpen r₀) 2) =ᵐ[volume.restrict (flatBox r₀)]
            fun x ↦ η x *
              W1p.value (W1p.compL (flattenPhi C.profile) ENNReal.ofNat_ne_top
                hΦ.differentiableOn hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det
                (W1p.restrictL hV_le u)) x := by
  intro D_rot V_img hV_le hmaps hΦ u hu η hη_cd hη_cs hη_ts
  obtain ⟨Mη, hMη, hη_bd, hη_gbd⟩ := exists_c1_bounds_of_contDiff_compact hη_cd hη_cs
  have hη1 : ContDiff ℝ 1 η := hη_cd.of_le (WithTop.coe_le_coe.2 le_top)
  let compOp : W1p volume D_rot 2 →L[ℝ] W1p volume (flatBoxOpen r₀) 2 :=
    (W1p.compL (p := (2 : ℝ≥0∞)) (flattenPhi C.profile) ENNReal.ofNat_ne_top hΦ.differentiableOn
      hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det).comp (W1p.restrictL hV_le)
  let T : W1p volume D_rot 2 →L[ℝ] W1p volume (flatBoxOpen r₀) 2 :=
    (w1pC1SMulL η hη1 hMη hMη (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_gbd x)).comp compOp
  have hT_mem : T u ∈ w1p0Submodule volume (flatBoxOpen r₀) 2 := by
    have hcl : IsClosed (T ⁻¹' (w1p0Submodule volume (flatBoxOpen r₀) 2 :
        Set (W1p volume (flatBoxOpen r₀) 2))) :=
      (w1p0Submodule volume (flatBoxOpen r₀) 2).isClosed.preimage T.continuous
    refine w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ ?_) hu
    let K : Set Euclid3 := tsupport η ∩ flattenPsi C.profile '' tsupport (φ : Euclid3 → ℝ)
    have hK_comp : IsCompact K :=
      hη_cs.isCompact.inter_right
        (φ.hasCompactSupport.isCompact.image (continuous_flattenPsi hψ)).isClosed
    have hK_sub : K ⊆ (flatBoxOpen r₀ : Set Euclid3) := fun y ⟨hyη, x, hxφ, hxy⟩ ↦ by
      have hy_ball : ‖y‖ < r₀ := by simpa only [mem_ball_zero_iff] using hη_ts hyη
      have hy_tan : ‖tangentialCoord y‖ < r₀ := (norm_tangentialCoord_le y).trans_lt hy_ball
      have hy2_abs : |y 2| < r₀ :=
        (show |y 2| = ‖y 2‖ from (Real.norm_eq_abs _).symm).trans_lt
          ((PiLp.norm_apply_le y (2 : Fin 3)).trans_lt hy_ball)
      have hx_eq : x = flattenPhi C.profile y := by rw [← hxy, flattenPhi_flattenPsi]
      have hx_img : x ∈ C.toCoord '' (D : Set Euclid3) := by
        rw [C.mem_image_toCoord, ← chartRigidMap_apply]; exact φ.tsupport_subset hxφ
      have habs_ψ : |C.profile (tangentialCoord y)| ≤ M * r₀ :=
        (abs_profile_le_mul_norm hψ h0 (tangentialCoord y)).trans
          (mul_le_mul_of_nonneg_left hy_tan.le hψ.pos.le)
      have hvert : verticalCoord (flattenPhi C.profile y) =
          y 2 + C.profile (tangentialCoord y) := by
        rw [verticalCoord_apply_of_pos (by norm_num : 0 < 3)]
        exact flattenPhi_apply_two C.profile y
      have hx_cyl : x ∈ boundaryCylinder 3 r₀ M := by
        rw [hx_eq, mem_boundaryCylinder, tangentialCoord_flattenPhi, hvert]
        refine ⟨hy_tan, ?_⟩
        have h1 := abs_add_le (y 2) (C.profile (tangentialCoord y))
        nlinarith [hψ.pos]
      have hmem : x ∈ {w : Euclid3 | w ∈ boundaryCylinder 3 r₀ M ∧
          C.profile (tangentialCoord w) < verticalCoord w} := by
        rw [← (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1]; exact ⟨hx_img, hx_cyl⟩
      have hgt : C.profile (tangentialCoord x) < verticalCoord x := hmem.2
      rw [hx_eq, tangentialCoord_flattenPhi, hvert] at hgt
      rw [coe_flatBoxOpen, mem_flatBox]
      exact ⟨hy_tan, by linarith, (le_abs_self (y 2)).trans_lt hy2_abs⟩
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK_comp hK_sub ?_
    have hval1 := value_w1pC1SMul_ae (Ω := flatBoxOpen r₀) hη1 hMη hMη
      (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_gbd x) (compOp (W1p.ofTestFunctionₗ volume D_rot 2 φ))
    have hval2 := W1p.value_compL_ae (flattenPhi C.profile) ENNReal.ofNat_ne_top
      hΦ.differentiableOn hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det
      (W1p.restrictL hV_le (W1p.ofTestFunctionₗ volume D_rot 2 φ))
    have hval3 := hΦ.ae_comp (W1p.value_restrictL_ae hV_le (W1p.ofTestFunctionₗ volume D_rot 2 φ))
    have hval4 := hΦ.ae_comp ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).filter_mono
      (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV_le) le_rfl)))
    filter_upwards [hval1, hval2, hval3, hval4] with y h1 h2 h3 h4 hyK
    have hTval : W1p.value (T (W1p.ofTestFunctionₗ volume D_rot 2 φ)) y =
        η y * φ (flattenPhi C.profile y) := by
      change W1p.value (w1pC1SMulL η hη1 hMη hMη (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_gbd x)
        (compOp (W1p.ofTestFunctionₗ volume D_rot 2 φ))) y = _
      rw [w1pC1SMulL_apply, h1, smul_eq_mul]; dsimp only [compOp, ContinuousLinearMap.comp_apply]
      rw [h2, h3, h4]
    rw [hTval]
    by_cases hηy : y ∈ tsupport η
    · have hφy : flattenPhi C.profile y ∉ tsupport (φ : Euclid3 → ℝ) := fun hm ↦
        hyK ⟨hηy, flattenPhi C.profile y, hm, flattenPsi_flattenPhi C.profile y⟩
      rw [image_eq_zero_of_notMem_tsupport hφy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hηy, zero_mul]
  refine ⟨⟨T u, hT_mem⟩, ?_⟩; rw [← coe_flatBoxOpen]
  simpa only [T, ContinuousLinearMap.comp_apply, w1pC1SMulL_apply, compOp, smul_eq_mul] using
    value_w1pC1SMul_ae (Ω := flatBoxOpen r₀) hη1 hMη hMη
      (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_gbd x) (compOp u)

/-! ## Section 4: Local Boundary `H² × H¹` Regularity on `D ∩ ball z ρ` -/

private lemma wkp_restrict0_ae {U V : Opens Euclid3} (hUV : U ≤ V)
    (g : Lp ℝ 2 (volume.restrict (V : Set Euclid3))) :
    ((Wkp.restrictL hUV 0 g : Lp ℝ 2 (volume.restrict (U : Set Euclid3))) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (U : Set Euclid3)] (g : Euclid3 → ℝ) := by
  let g0 : Wkp volume V 2 0 := g
  have h1 := Wkp.value_restrictL_ae hUV 0 g0
  have h2 : Wkp.value 0 (Wkp.restrictL hUV 0 g0) = Wkp.restrictL hUV 0 g0 := Wkp.value_zero _
  have h3 : Wkp.value 0 g0 = g0 := Wkp.value_zero _
  rw [h2, h3] at h1; exact h1

private lemma w1p_value_lowerOrder_eq {B : Opens Euclid3} (W : Wkp volume B 2 2) :
    W1p.value (Wkp.lowerOrder 1 W) = Wkp.value 2 W := by
  rw [← Wkp.value_one, Wkp.value_succ 1 W]

private lemma mapsTo_flattenPsi_ball_flatBox {M r₀ : ℝ} (hr₀ : 0 < r₀)
    {D : Opens Euclid3} {C : BoundaryGraphChart 3}
    (hψ : IsFlatGraphProfile 3 M C.profile) (h0 : C.profile 0 = 0)
    (hmatch : C.MatchesCylinder r₀ M (D : Set Euclid3)) :
    let ρ : ℝ := r₀ / (4 * (M + 1))
    let B : Opens Euclid3 := ⟨(D : Set Euclid3) ∩ ball C.center ρ, D.isOpen.inter isOpen_ball⟩
    let B_rot : Opens Euclid3 :=
      ⟨chartRigidMap C ⁻¹' (B : Set Euclid3), B.isOpen.preimage (chartRigidMap C).continuous⟩
    MapsTo (flattenPsi C.profile) (B_rot : Set Euclid3) (flatBox (r₀ / 4)) := by
  intro ρ B B_rot x hx
  have hMpos : 0 < M := hψ.pos
  have hx_norm : ‖x‖ < ρ := by
    have hball : dist (chartRigidMap C x) C.center < ρ := hx.2
    rw [← chartRigidMap_zero C, (chartRigidMap C).isometry.dist_eq, dist_zero_right] at hball
    exact hball
  have hx_tan : ‖tangentialCoord x‖ < ρ := (norm_tangentialCoord_le x).trans_lt hx_norm
  have hρ_lt : ρ < r₀ / 4 := by
    dsimp only [ρ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hx_tan4 : ‖tangentialCoord x‖ < r₀ / 4 := hx_tan.trans hρ_lt
  have hx2_abs : |x 2| < ρ :=
    (show |x 2| = ‖x 2‖ from (Real.norm_eq_abs _).symm).trans_lt
      ((PiLp.norm_apply_le x (2 : Fin 3)).trans_lt hx_norm)
  have hvert : verticalCoord x = x 2 := verticalCoord_apply_of_pos (by norm_num : 0 < 3) x
  have hx_cyl : x ∈ boundaryCylinder 3 r₀ M := by
    rw [mem_boundaryCylinder, hvert]
    exact ⟨hx_tan4.trans (by linarith), hx2_abs.trans (by nlinarith)⟩
  have hx_img : x ∈ C.toCoord '' (D : Set Euclid3) := by
    rw [C.mem_image_toCoord, ← chartRigidMap_apply]; exact hx.1
  have hmem : x ∈ {w : Euclid3 | w ∈ boundaryCylinder 3 r₀ M ∧
      C.profile (tangentialCoord w) < verticalCoord w} := by
    rw [← (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1]; exact ⟨hx_img, hx_cyl⟩
  have hgt : C.profile (tangentialCoord x) < x 2 := hvert ▸ hmem.2
  have habs_ψ : |C.profile (tangentialCoord x)| ≤ M * ρ :=
    (abs_profile_le_mul_norm hψ h0 (tangentialCoord x)).trans
      (mul_le_mul_of_nonneg_left hx_tan.le hMpos.le)
  have hupper : x 2 - C.profile (tangentialCoord x) < r₀ / 4 := by
    have h1 : x 2 - C.profile (tangentialCoord x) ≤ |x 2| + |C.profile (tangentialCoord x)| := by
      linarith [le_abs_self (x 2), neg_le_abs (C.profile (tangentialCoord x))]
    have h2 : (1 + M) * ρ = r₀ / 4 := by
      dsimp only [ρ]; field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]; ring
    linarith
  rw [mem_flatBox, tangentialCoord_flattenPsi, flattenPsi_apply_two]
  exact ⟨hx_tan4, by linarith, hupper⟩

private lemma norm_gradient_compL_flattenPsi_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U V : Opens Euclid3}
    (hmaps : MapsTo (flattenPsi ψ) U V) (P : W1p volume V 2) :
    let hΨ := hψ.isChangeOfVariables_two_flattenPsi (by norm_num) hmaps
    ‖W1p.gradient (W1p.compL (flattenPsi ψ) ENNReal.ofNat_ne_top hΨ.differentiableOn hΨ.injOn
      hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det P)‖ ≤ (1 + M) * ‖W1p.gradient P‖ := by
  intro hΨ
  have h1M : 0 ≤ 1 + M := by linarith [hψ.pos]
  have hle_ae : ∀ᵐ y ∂volume.restrict (U : Set Euclid3),
      ‖W1p.gradient (W1p.compL (flattenPsi ψ) ENNReal.ofNat_ne_top hΨ.differentiableOn hΨ.injOn
        hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det P) y‖ ≤
        (1 + M) * ‖W1p.gradient P (flattenPsi ψ y)‖ := by
    filter_upwards [W1p.gradient_compL_ae (flattenPsi ψ) ENNReal.ofNat_ne_top hΨ.differentiableOn
      hΨ.injOn hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det P,
      ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
    rw [hy]
    refine ((fderiv ℝ (flattenPsi ψ) y).adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hΨ.norm_fderiv_le y hyU) (norm_nonneg _)
  have hmap_le : (volume.restrict (U : Set Euclid3)).map (flattenPsi ψ) ≤
      volume.restrict (V : Set Euclid3) := by
    simpa only [ENNReal.ofReal_one, inv_one, one_smul] using hΨ.map_restrict_le volume
  have hcomp_eLp : eLpNorm (fun y ↦ ‖W1p.gradient P (flattenPsi ψ y)‖) 2
        (volume.restrict (U : Set Euclid3)) ≤
      eLpNorm (W1p.gradient P) 2 (volume.restrict (V : Set Euclid3)) := by
    have haesm : AEStronglyMeasurable (fun z ↦ ‖W1p.gradient P z‖)
        ((volume.restrict (U : Set Euclid3)).map (flattenPsi ψ)) :=
      (Lp.aestronglyMeasurable (W1p.gradient P)).norm.mono_ac
        (Measure.absolutelyContinuous_of_le hmap_le)
    have h1 := (eLpNorm_map_measure (p := 2) haesm hΨ.aemeasurable).symm
    exact h1.le.trans ((eLpNorm_mono_measure _ hmap_le).trans_eq
      (eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient P))))
  have heLp : eLpNorm (W1p.gradient (W1p.compL (flattenPsi ψ) ENNReal.ofNat_ne_top
        hΨ.differentiableOn hΨ.injOn hΨ.mapsTo hΨ.norm_fderiv_le hΨ.pos hΨ.le_abs_det P)) 2
        (volume.restrict (U : Set Euclid3)) ≤
      ENNReal.ofReal (1 + M) * eLpNorm (W1p.gradient P) 2 (volume.restrict (V : Set Euclid3)) := by
    calc eLpNorm _ 2 (volume.restrict (U : Set Euclid3))
        ≤ eLpNorm (fun y ↦ (1 + M) * ‖W1p.gradient P (flattenPsi ψ y)‖) 2
            (volume.restrict (U : Set Euclid3)) :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hle_ae
      _ = ENNReal.ofReal (1 + M) * eLpNorm (fun y ↦ ‖W1p.gradient P (flattenPsi ψ y)‖) 2
            (volume.restrict (U : Set Euclid3)) := by
          change eLpNorm ((1 + M) • fun y ↦ ‖W1p.gradient P (flattenPsi ψ y)‖) 2 _ = _
          simpa only [Real.eNorm_eq_ofReal h1M] using
            eLpNorm_const_smul (1 + M) (fun y ↦ ‖W1p.gradient P (flattenPsi ψ y)‖) 2
              (volume.restrict (U : Set Euclid3))
      _ ≤ ENNReal.ofReal (1 + M) * eLpNorm (W1p.gradient P) 2
            (volume.restrict (V : Set Euclid3)) := by gcongr
  rw [Lp.norm_def, Lp.norm_def]
  have hne : eLpNorm (W1p.gradient P) 2 (volume.restrict (V : Set Euclid3)) ≠ ⊤ :=
    (Lp.memLp (W1p.gradient P)).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) heLp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1M] at htoReal

private lemma norm_gradient_compAffineIsometryEquivL_le (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    {U V : Opens Euclid3} (hUV : (U : Set Euclid3) = g ⁻¹' (V : Set Euclid3))
    (P : W1p volume V 2) :
    ‖W1p.gradient (W1p.compAffineIsometryEquivL g hUV P)‖ ≤ ‖W1p.gradient P‖ := by
  have hg_mp := measurePreserving_restrict_affineIsometryEquiv g hUV
  have h1 : eLpNorm (W1p.gradient (W1p.compAffineIsometryEquivL g hUV P)) 2
        (volume.restrict (U : Set Euclid3)) =
      eLpNorm (W1p.gradient P) 2 (volume.restrict (V : Set Euclid3)) := by
    rw [eLpNorm_congr_ae (W1p.gradient_compAffineIsometryEquivL_ae g hUV P)]
    have hgm : AEStronglyMeasurable (fun x ↦ W1p.gradient P (g x))
        (volume.restrict (U : Set Euclid3)) :=
      (Lp.aestronglyMeasurable (W1p.gradient P)).comp_measurePreserving hg_mp
    have hnorm : eLpNorm (fun x ↦ g.linearIsometryEquiv.symm (W1p.gradient P (g x))) 2
          (volume.restrict (U : Set Euclid3)) =
        eLpNorm (fun x ↦ W1p.gradient P (g x)) 2 (volume.restrict (U : Set Euclid3)) :=
      eLpNorm_congr_norm_ae
        (g.linearIsometryEquiv.symm.continuous.comp_aestronglyMeasurable hgm) hgm
        (Eventually.of_forall fun x ↦ g.linearIsometryEquiv.symm.norm_map _)
    rw [hnorm]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.gradient P)) hg_mp
  rw [Lp.norm_def, Lp.norm_def, h1]

private lemma pullback_velocity_wkp2 {M r₀ : ℝ} {D B B_rot D_rot V_img Q₄ : Opens Euclid3}
    (hBD : B ≤ D) (hV_le : V_img ≤ D_rot) (hBrot_le_V : B_rot ≤ V_img)
    (hQ₄ : Q₄ ≤ flatBoxOpen r₀) (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    (hDrot : (D_rot : Set Euclid3) = g ⁻¹' (D : Set Euclid3))
    (hBBrot : (B : Set Euclid3) = g.symm ⁻¹' (B_rot : Set Euclid3))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (hPhi_maps : MapsTo (flattenPhi ψ) (flatBoxOpen r₀) V_img)
    (hPsi_B_maps : MapsTo (flattenPsi ψ) B_rot Q₄)
    (hgs_maps : MapsTo g.symm B B_rot)
    {u : Fin 3 → W1p volume D 2}
    {W_flat : Fin 3 → Wkp volume Q₄ 2 2}
    (hW_flat_lo : ∀ i : Fin 3,
      let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hPhi_maps
      let u_rot : W1p volume D_rot 2 :=
        ∑ k : Fin 3, orthMat g.linearIsometryEquiv i k • W1p.compAffineIsometryEquivL g hDrot (u k)
      Wkp.lowerOrder 1 (W_flat i) = W1p.restrictL hQ₄
        (W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
          hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det (W1p.restrictL hV_le u_rot)))
    (j : Fin 3) :
    let e := g.linearIsometryEquiv
    let hΨ_B := hψ.isChangeOfVariables_two_flattenPsi (by norm_num) hPsi_B_maps
    let hg_symm_B := isChangeOfVariables_two_affineIsometryEquiv g.symm hgs_maps
    let W_B_rot : Fin 3 → Wkp volume B 2 2 := fun i ↦
      Wkp.compL hg_symm_B ENNReal.ofNat_ne_top (Wkp.compL hΨ_B ENNReal.ofNat_ne_top (W_flat i))
    let W_B : Wkp volume B 2 2 := ∑ i : Fin 3, orthMat e i j • W_B_rot i
    Wkp.lowerOrder 1 W_B = W1p.restrictL hBD (u j) := by
  intro e hΨ_B hg_symm_B W_B_rot W_B
  let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hPhi_maps
  let hgs_mp := measurePreserving_restrict_affineIsometryEquiv g.symm hBBrot
  let u_rot : Fin 3 → W1p volume D_rot 2 := fun i ↦
    ∑ k : Fin 3, orthMat e i k • W1p.compAffineIsometryEquivL g hDrot (u k)
  refine W1p.ext_value (Lp.ext ?_)
  rw [w1p_value_lowerOrder_eq]
  have hval_WB : (Wkp.value 2 W_B : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
      fun x ↦ ∑ i : Fin 3, orthMat e i j * (Wkp.value 2 (W_B_rot i) : Euclid3 → ℝ) x := by
    have hlin : Wkp.value 2 W_B = ∑ i : Fin 3, orthMat e i j • Wkp.value 2 (W_B_rot i) := by
      simp only [W_B, ← Wkp.valueL_apply, map_sum, map_smul]
    rw [hlin]
    have hsm_ae : ∀ i : Fin 3,
        ((orthMat e i j • Wkp.value 2 (W_B_rot i) :
            Lp ℝ 2 (volume.restrict (B : Set Euclid3))) : Euclid3 → ℝ)
          =ᵐ[volume.restrict (B : Set Euclid3)]
          fun x ↦ orthMat e i j * (Wkp.value 2 (W_B_rot i) : Euclid3 → ℝ) x := fun i ↦ by
      filter_upwards [Lp.coeFn_smul (orthMat e i j) (Wkp.value 2 (W_B_rot i))] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [lp_coeFn_sum_fin3 (fun i ↦ orthMat e i j • Wkp.value 2 (W_B_rot i)),
      ae_all_iff.2 hsm_ae] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
  have hval_rot : ∀ i : Fin 3,
      (Wkp.value 2 (W_B_rot i) : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
        fun x ↦ W1p.value (u_rot i) (g.symm x) := fun i ↦ by
    have h1 := Wkp.value_compL_ae hg_symm_B ENNReal.ofNat_ne_top
      (Wkp.compL hΨ_B ENNReal.ofNat_ne_top (W_flat i))
    have h2 := hg_symm_B.ae_comp (Wkp.value_compL_ae hΨ_B ENNReal.ofNat_ne_top (W_flat i))
    have h3 : (Wkp.value 2 (W_flat i) : Euclid3 → ℝ) =ᵐ[volume.restrict (Q₄ : Set Euclid3)]
        fun y ↦ W1p.value (u_rot i) (flattenPhi ψ y) := by
      rw [← w1p_value_lowerOrder_eq (W_flat i), hW_flat_lo i]
      have ha := W1p.value_restrictL_ae hQ₄ (W1p.compL (flattenPhi ψ) ENNReal.ofNat_ne_top
        hΦ.differentiableOn hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det
        (W1p.restrictL hV_le (u_rot i)))
      have hb := (W1p.value_compL_ae (flattenPhi ψ) ENNReal.ofNat_ne_top hΦ.differentiableOn
        hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det
        (W1p.restrictL hV_le (u_rot i))).trans (hΦ.ae_comp (W1p.value_restrictL_ae hV_le (u_rot i)))
      exact ha.trans (hb.filter_mono
        (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hQ₄) le_rfl)))
    filter_upwards [h1, h2, hg_symm_B.ae_comp (hΨ_B.ae_comp h3)] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, flattenPhi_flattenPsi]
  have hu_rot_val : ∀ i : Fin 3,
      (fun x ↦ W1p.value (u_rot i) (g.symm x)) =ᵐ[volume.restrict (B : Set Euclid3)]
        fun x ↦ ∑ k : Fin 3, orthMat e i k * W1p.value (u k) x := fun i ↦ by
    have hlin : W1p.value (u_rot i) =
        ∑ k : Fin 3, orthMat e i k •
          W1p.value (W1p.compAffineIsometryEquivL g hDrot (u k)) := by
      simp only [u_rot, ← W1p.valueL_apply, map_sum, map_smul]
    have hsm_ae : ∀ k : Fin 3,
        ((orthMat e i k • W1p.value (W1p.compAffineIsometryEquivL g hDrot (u k)) :
            Lp ℝ 2 (volume.restrict (D_rot : Set Euclid3))) : Euclid3 → ℝ)
          =ᵐ[volume.restrict (D_rot : Set Euclid3)]
          fun y ↦ orthMat e i k * W1p.value (u k) (g y) := fun k ↦ by
      filter_upwards [Lp.coeFn_smul (orthMat e i k)
          (W1p.value (W1p.compAffineIsometryEquivL g hDrot (u k))),
        W1p.value_compAffineIsometryEquivL_ae g hDrot (u k)] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hDrot_ae : W1p.value (u_rot i) =ᵐ[volume.restrict (D_rot : Set Euclid3)]
        fun y ↦ ∑ k : Fin 3, orthMat e i k * W1p.value (u k) (g y) := by
      rw [hlin]
      filter_upwards [lp_coeFn_sum_fin3 (fun k ↦ orthMat e i k •
          W1p.value (W1p.compAffineIsometryEquivL g hDrot (u k))),
        ae_all_iff.2 hsm_ae] with y h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ h2 k
    have hBrot_ae := hDrot_ae.filter_mono (ae_mono
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hBrot_le_V.trans hV_le)) le_rfl))
    filter_upwards [hgs_mp.quasiMeasurePreserving.ae hBrot_ae] with x hx
    simpa only [g.apply_symm_apply] using hx
  filter_upwards [hval_WB, ae_all_iff.2 hval_rot, ae_all_iff.2 hu_rot_val,
    W1p.value_restrictL_ae hBD (u j)] with x h1 h2 h3 h4
  rw [h1, h4]
  calc ∑ i : Fin 3, orthMat e i j * (Wkp.value 2 (W_B_rot i) : Euclid3 → ℝ) x
      = ∑ i : Fin 3, orthMat e i j * ∑ k : Fin 3, orthMat e i k * W1p.value (u k) x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [h2 i, h3 i]
    _ = ∑ k : Fin 3, (∑ i : Fin 3, orthMat e i j * orthMat e i k) * W1p.value (u k) x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]; exact Finset.sum_comm
    _ = W1p.value (u j) x := by
        simp_rw [orthMat_sum_col e j, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

private lemma pullback_pressure_value {M r₀ : ℝ} {D B B_rot D_rot V_img Q₄ : Opens Euclid3}
    (hBD : B ≤ D) (hV_le : V_img ≤ D_rot) (hBrot_le_V : B_rot ≤ V_img)
    (hQ₄ : Q₄ ≤ flatBoxOpen r₀) (g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3)
    (hDrot : (D_rot : Set Euclid3) = g ⁻¹' (D : Set Euclid3))
    (hBBrot : (B : Set Euclid3) = g.symm ⁻¹' (B_rot : Set Euclid3))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (hPhi_maps : MapsTo (flattenPhi ψ) (flatBoxOpen r₀) V_img)
    (hPsi_B_maps : MapsTo (flattenPsi ψ) B_rot Q₄)
    {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {P_flat : W1p volume Q₄ 2}
    (hP_flat_val :
      let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hDrot
      let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hPhi_maps
      W1p.value P_flat = Wkp.restrictL hQ₄ 0
        (Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top
          (Wkp.restrictL hV_le 0 (Lp.compMeasurePreserving g hg_mp p)))) :
    let hΨ_B := hψ.isChangeOfVariables_two_flattenPsi (by norm_num) hPsi_B_maps
    let P_rot : W1p volume B_rot 2 := W1p.compL (flattenPsi ψ) ENNReal.ofNat_ne_top
      hΨ_B.differentiableOn hΨ_B.injOn hΨ_B.mapsTo hΨ_B.norm_fderiv_le hΨ_B.pos
      hΨ_B.le_abs_det P_flat
    W1p.value (W1p.compAffineIsometryEquivL g.symm hBBrot P_rot) = Wkp.restrictL hBD 0 p := by
  intro hΨ_B P_rot
  let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hDrot
  let hgs_mp := measurePreserving_restrict_affineIsometryEquiv g.symm hBBrot
  let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hPhi_maps
  let p_rot := Lp.compMeasurePreserving g hg_mp p
  let p_flat := Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top
    (Wkp.restrictL hV_le 0 p_rot)
  apply Lp.ext
  have hp_flat_ae : (p_flat : Euclid3 → ℝ) =ᵐ[volume.restrict (flatBox r₀)]
      fun y ↦ (p_rot : Euclid3 → ℝ) (flattenPhi ψ y) :=
    (wkp_compL0_ae hΦ (Wkp.restrictL hV_le 0 p_rot)).trans
      (hΦ.ae_comp (wkp_restrict0_ae hV_le p_rot))
  have hp_Q4_ae : (W1p.value P_flat : Euclid3 → ℝ) =ᵐ[volume.restrict (Q₄ : Set Euclid3)]
      fun y ↦ (p_rot : Euclid3 → ℝ) (flattenPhi ψ y) := by
    rw [hP_flat_val]
    exact (wkp_restrict0_ae hQ₄ p_flat).trans (hp_flat_ae.filter_mono
      (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hQ₄) le_rfl)))
  have hp_rot_ae : (fun x ↦ (p_rot : Euclid3 → ℝ) (g.symm x))
      =ᵐ[volume.restrict (B : Set Euclid3)] (p : Euclid3 → ℝ) := by
    have h1 := (Lp.coeFn_compMeasurePreserving p hg_mp).filter_mono (ae_mono
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hBrot_le_V.trans hV_le)) le_rfl))
    filter_upwards [hgs_mp.quasiMeasurePreserving.ae h1] with x hx
    simpa only [Function.comp_apply, g.apply_symm_apply] using hx
  have hP1 := W1p.value_compAffineIsometryEquivL_ae g.symm hBBrot P_rot
  have hP2 := hgs_mp.quasiMeasurePreserving.ae (W1p.value_compL_ae (flattenPsi ψ)
    ENNReal.ofNat_ne_top hΨ_B.differentiableOn hΨ_B.injOn hΨ_B.mapsTo hΨ_B.norm_fderiv_le
    hΨ_B.pos hΨ_B.le_abs_det P_flat)
  have hP3 := hgs_mp.quasiMeasurePreserving.ae (hΨ_B.ae_comp hp_Q4_ae)
  filter_upwards [hP1, hP2, hP3, hp_rot_ae, wkp_restrict0_ae hBD p] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, flattenPhi_flattenPsi, h4, h5]

private lemma exists_boundary_stokes_h2_ball_of_chart {D : Opens Euclid3} {r₀ M C_fb : ℝ}
    (hr₀ : 0 < r₀) (hC_fb : 0 < C_fb)
    {C : BoundaryGraphChart 3} (hψ : IsFlatGraphProfile 3 M C.profile) (h0 : C.profile 0 = 0)
    (hmatch : C.MatchesCylinder r₀ M (D : Set Euclid3))
    (hfb : ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r₀))}
        {h : W1p volume (flatBoxOpen r₀) 2} {u : Fin 3 → W1p volume (flatBoxOpen r₀) 2}
        {p : Lp ℝ 2 (volume.restrict (flatBox r₀))},
        IsWeakFlattenedStokesOn hψ (flatBoxOpen r₀) f h u p →
        (∀ (η : Euclid3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ ball (0 : Euclid3) r₀ →
          ∀ j : Fin 3, ∃ v : W1p0 volume (flatBoxOpen r₀) 2,
            W1p.value (v : W1p volume (flatBoxOpen r₀) 2) =ᵐ[volume.restrict (flatBox r₀)]
              fun x ↦ η x * W1p.value (u j) x) →
        let Q₄ := flatBoxOpen (r₀ / 4)
        let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
        (∀ j : Fin 3, ∃ W : Wkp volume Q₄ 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL hQ₄ (u j) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C_fb * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
        (∃ P : W1p volume Q₄ 2,
          W1p.value P = Wkp.restrictL hQ₄ 0 p ∧
          ‖W1p.gradient P‖ ≤ C_fb * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)))
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {h : W1p volume D 2} {u : Fin 3 → W1p volume D 2}
    {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    (hs : IsWeakStokesOn D f (W1p.value h) u p)
    (hu0 : ∀ j : Fin 3, u j ∈ w1p0Submodule volume D 2) :
    let ρ : ℝ := r₀ / (4 * (M + 1))
    let B : Opens Euclid3 := ⟨(D : Set Euclid3) ∩ ball C.center ρ, D.isOpen.inter isOpen_ball⟩
    let hBD : B ≤ D := Set.inter_subset_left
    let K₀ : ℝ := Wkp.compLBound 2 0 (1 + M) 1
    let K₁ : ℝ := 1 + M
    let K₂ : ℝ := Wkp.compLBound 2 2 1 1 * Wkp.compLBound 2 2 (1 + M) 1
    let C_in : ℝ := max (3 * K₀) (max K₁ (3 * K₁))
    let C_out : ℝ := max (3 * K₂ * (K₁ + C_fb * C_in)) ((1 + M) * C_fb * C_in) + 1
    (∀ j : Fin 3, ∃ W : Wkp volume B 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL hBD (u j) ∧
      ‖Wkp.iteratedGradient 1 W‖ ≤ C_out * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
    (∃ P : W1p volume B 2,
      W1p.value P = Wkp.restrictL hBD 0 p ∧
      ‖W1p.gradient P‖ ≤ C_out * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  intro ρ B hBD K₀ K₁ K₂ C_in C_out
  let g := chartRigidMap C; let e := g.linearIsometryEquiv
  let D_rot : Opens Euclid3 := ⟨g ⁻¹' (D : Set Euclid3), D.isOpen.preimage g.continuous⟩
  have hDrot : (D_rot : Set Euclid3) = g ⁻¹' (D : Set Euclid3) := rfl
  let hg_mp := measurePreserving_restrict_affineIsometryEquiv g hDrot
  let f_rot : Fin 3 → Lp ℝ 2 (volume.restrict (D_rot : Set Euclid3)) := fun i ↦
    ∑ j : Fin 3, orthMat e i j • Lp.compMeasurePreserving g hg_mp (f j)
  let h_rot : W1p volume D_rot 2 := W1p.compAffineIsometryEquivL g hDrot h
  let u_rot : Fin 3 → W1p volume D_rot 2 := fun i ↦
    ∑ j : Fin 3, orthMat e i j • W1p.compAffineIsometryEquivL g hDrot (u j)
  let p_rot : Lp ℝ 2 (volume.restrict (D_rot : Set Euclid3)) := Lp.compMeasurePreserving g hg_mp p
  obtain ⟨hs_rot, hu_rot0, hf_rot_n, hh_rot_n, hu_rot_n⟩ :=
    isWeakStokesOn_affineIsometryEquiv g hDrot hs
  let V_img : Opens Euclid3 :=
    ⟨flattenPsi C.profile ⁻¹' flatBox r₀, (isOpen_flatBox r₀).preimage (continuous_flattenPsi hψ)⟩
  have hV_le : V_img ≤ D_rot := fun x hx ↦ by
    have h1 := mapsTo_flattenPhi_flatBox_rot hr₀ hψ h0 hmatch hx; rwa [flattenPhi_flattenPsi] at h1
  have hPhi_maps : MapsTo (flattenPhi C.profile) (flatBoxOpen r₀) V_img := fun y hy ↦ by
    change flattenPsi C.profile (flattenPhi C.profile y) ∈ flatBox r₀; rwa [flattenPsi_flattenPhi]
  have hPsi_maps : MapsTo (flattenPsi C.profile) V_img (flatBoxOpen r₀) := fun _ hx ↦ hx
  let hΦ := hψ.isChangeOfVariables_two_flattenPhi (by norm_num) hPhi_maps
  let f_flat : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r₀)) := fun i ↦
    Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top (Wkp.restrictL hV_le 0 (f_rot i))
  let h_flat : W1p volume (flatBoxOpen r₀) 2 :=
    W1p.compL (flattenPhi C.profile) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
      hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det (W1p.restrictL hV_le h_rot)
  let u_flat : Fin 3 → W1p volume (flatBoxOpen r₀) 2 := fun i ↦
    W1p.compL (flattenPhi C.profile) ENNReal.ofNat_ne_top hΦ.differentiableOn hΦ.injOn
      hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det (W1p.restrictL hV_le (u_rot i))
  let p_flat : Lp ℝ 2 (volume.restrict (flatBox r₀)) :=
    Wkp.compL (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top (Wkp.restrictL hV_le 0 p_rot)
  have hh_rot_val := Lp.ext <|
    (wkp_restrict0_ae hV_le (W1p.value h_rot)).trans (W1p.value_restrictL_ae hV_le h_rot).symm
  have hs_flat : IsWeakFlattenedStokesOn hψ (flatBoxOpen r₀) f_flat h_flat u_flat p_flat :=
    isWeakFlattenedStokesOn_pullback_flattenPhi hψ hPhi_maps hPsi_maps
      (hh_rot_val ▸ hs_rot.restrict hV_le)
  have hu_flat0 : ∀ (η : Euclid3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ ball (0 : Euclid3) r₀ →
      ∀ j : Fin 3, ∃ v : W1p0 volume (flatBoxOpen r₀) 2,
        W1p.value (v : W1p volume (flatBoxOpen r₀) 2) =ᵐ[volume.restrict (flatBox r₀)]
          fun x ↦ η x * W1p.value (u_flat j) x := fun η hη1 hη2 hη3 j ↦
    zero_trace_pullback_flattenPhi hr₀ hψ h0 hmatch (u_rot j) (hu_rot0 hu0 j) η hη1 hη2 hη3
  have hK₀_nn : 0 ≤ K₀ := Wkp.compLBound_nonneg (p := (2 : ℝ≥0∞)) 0 (1 + M) one_pos
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; linarith [hψ.pos]
  have hK₂_nn : 0 ≤ K₂ := mul_nonneg (Wkp.compLBound_nonneg (p := (2 : ℝ≥0∞)) 2 1 one_pos)
    (Wkp.compLBound_nonneg (p := (2 : ℝ≥0∞)) 2 (1 + M) one_pos)
  have hmax1 : max (1 : ℝ) (1 + M) * ((1 : ℝ)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) = K₁ := by
    simp only [inv_one, Real.one_rpow, mul_one, K₁]; exact max_eq_right (by linarith [hψ.pos])
  have hf_flat_n : ∀ i : Fin 3, ‖f_flat i‖ ≤ K₀ * ∑ l : Fin 3, ‖f l‖ := fun i ↦
    (Wkp.norm_compL_le (hΦ.mono (Nat.zero_le 2)) ENNReal.ofNat_ne_top
        (Wkp.restrictL hV_le 0 (f_rot i))).trans
      (mul_le_mul_of_nonneg_left
        ((Wkp.norm_restrictL_le hV_le 0 (f_rot i)).trans (hf_rot_n i)) hK₀_nn)
  have hh_flat_n : ‖h_flat‖ ≤ K₁ * ‖h‖ := by
    have h1 := W1p.norm_compL_le (flattenPhi C.profile) ENNReal.ofNat_ne_top hΦ.differentiableOn
      hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det (W1p.restrictL hV_le h_rot)
    rw [hmax1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((W1p.norm_restrictL_le hV_le h_rot).trans hh_rot_n) hK₁_nn)
  have hu_flat_n : ∀ i : Fin 3, ‖u_flat i‖ ≤ K₁ * ∑ l : Fin 3, ‖u l‖ := fun i ↦ by
    have h1 := W1p.norm_compL_le (flattenPhi C.profile) ENNReal.ofNat_ne_top hΦ.differentiableOn
      hΦ.injOn hΦ.mapsTo hΦ.norm_fderiv_le hΦ.pos hΦ.le_abs_det (W1p.restrictL hV_le (u_rot i))
    rw [hmax1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((W1p.norm_restrictL_le hV_le (u_rot i)).trans (hu_rot_n i)) hK₁_nn)
  let E_D := ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖
  have hf_sum_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu_sum_nn : 0 ≤ ∑ l : Fin 3, ‖u l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hED_nn : 0 ≤ E_D := by dsimp only [E_D]; linarith [norm_nonneg h]
  have hE_flat_le : ∑ l : Fin 3, ‖f_flat l‖ + ‖h_flat‖ + ∑ l : Fin 3, ‖u_flat l‖ ≤ C_in * E_D := by
    have hf_sum : ∑ l : Fin 3, ‖f_flat l‖ ≤ (3 * K₀) * ∑ l : Fin 3, ‖f l‖ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hf_flat_n l
    have hu_sum : ∑ l : Fin 3, ‖u_flat l‖ ≤ (3 * K₁) * ∑ l : Fin 3, ‖u l‖ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hu_flat_n l
    have h1 : ∑ l : Fin 3, ‖f_flat l‖ ≤ C_in * ∑ l : Fin 3, ‖f l‖ :=
      hf_sum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf_sum_nn)
    have h2 : ‖h_flat‖ ≤ C_in * ‖h‖ := hh_flat_n.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg h))
    have h3 : ∑ l : Fin 3, ‖u_flat l‖ ≤ C_in * ∑ l : Fin 3, ‖u l‖ := hu_sum.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hu_sum_nn)
    dsimp only [E_D]; linarith
  obtain ⟨hW_flat, P_flat, hP_flat_val, hP_flat_grad⟩ := hfb hs_flat hu_flat0
  choose W_flat hW_flat_lo hW_flat_n using hW_flat
  let Q₄ := flatBoxOpen (r₀ / 4)
  let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
  let B_rot : Opens Euclid3 := ⟨g ⁻¹' (B : Set Euclid3), B.isOpen.preimage g.continuous⟩
  have hBBrot : (B : Set Euclid3) = g.symm ⁻¹' (B_rot : Set Euclid3) :=
    preimage_symm_of_eq_preimage g rfl
  have hPsi_B_maps : MapsTo (flattenPsi C.profile) B_rot Q₄ :=
    mapsTo_flattenPsi_ball_flatBox hr₀ hψ h0 hmatch
  let hΨ_B := hψ.isChangeOfVariables_two_flattenPsi (by norm_num) hPsi_B_maps
  have hgs_maps : MapsTo g.symm B B_rot := fun x hx ↦ by
    change g (g.symm x) ∈ (B : Set Euclid3); rwa [g.apply_symm_apply]
  let hg_symm_B := isChangeOfVariables_two_affineIsometryEquiv g.symm hgs_maps
  have hBrot_le_V : B_rot ≤ V_img := fun x hx ↦ flatBox_mono (by linarith) (hPsi_B_maps hx)
  refine ⟨fun j ↦ ?_, ?_⟩
  · let W_B_rot : Fin 3 → Wkp volume B 2 2 := fun i ↦
      Wkp.compL hg_symm_B ENNReal.ofNat_ne_top (Wkp.compL hΨ_B ENNReal.ofNat_ne_top (W_flat i))
    let W_B : Wkp volume B 2 2 := ∑ i : Fin 3, orthMat e i j • W_B_rot i
    refine ⟨W_B, pullback_velocity_wkp2 hBD hV_le hBrot_le_V hQ₄ g hDrot hBBrot hψ hPhi_maps
      hPsi_B_maps hgs_maps hW_flat_lo j, ?_⟩
    have hW_flat_full : ∀ i : Fin 3, ‖W_flat i‖ ≤ (K₁ + C_fb * C_in) * E_D := fun i ↦ by
      have h1 : ‖W_flat i‖ ≤ ‖W1p.restrictL hQ₄ (u_flat i)‖ + ‖Wkp.iteratedGradient 1 (W_flat i)‖ :=
        hW_flat_lo i ▸ Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (W_flat i)
      have hlo : ‖W1p.restrictL hQ₄ (u_flat i)‖ ≤ K₁ * E_D :=
        ((W1p.norm_restrictL_le hQ₄ _).trans (hu_flat_n i)).trans
          (mul_le_mul_of_nonneg_left (by dsimp only [E_D]; linarith [norm_nonneg h]) hK₁_nn)
      have hhi : ‖Wkp.iteratedGradient 1 (W_flat i)‖ ≤ (C_fb * C_in) * E_D := by
        rw [mul_assoc]; exact (hW_flat_n i).trans (mul_le_mul_of_nonneg_left hE_flat_le hC_fb.le)
      linarith
    have hWB_i : ∀ i : Fin 3, ‖W_B_rot i‖ ≤ K₂ * ((K₁ + C_fb * C_in) * E_D) := fun i ↦ by
      have h1 := (Wkp.norm_compL_le hg_symm_B ENNReal.ofNat_ne_top
          (Wkp.compL hΨ_B ENNReal.ofNat_ne_top (W_flat i))).trans
        (mul_le_mul_of_nonneg_left (Wkp.norm_compL_le hΨ_B ENNReal.ofNat_ne_top (W_flat i))
          (Wkp.compLBound_nonneg (p := (2 : ℝ≥0∞)) 2 1 one_pos))
      rw [← mul_assoc] at h1; exact h1.trans (mul_le_mul_of_nonneg_left (hW_flat_full i) hK₂_nn)
    have hstep1 : ‖Wkp.iteratedGradient 1 W_B‖ ≤ ∑ i : Fin 3, ‖W_B_rot i‖ :=
      (Wkp.norm_iteratedGradient_le 1 W_B).trans <| (norm_sum_le _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (abs_orthMat_le_one e i j) (norm_nonneg _)).trans_eq
            (one_mul _)
    have hstep2 : ∑ i : Fin 3, ‖W_B_rot i‖ ≤ (3 * K₂ * (K₁ + C_fb * C_in)) * E_D := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hWB_i i
    have hC_le : 3 * K₂ * (K₁ + C_fb * C_in) ≤ C_out :=
      le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one
    exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_right hC_le hED_nn)
  · let P_rot : W1p volume B_rot 2 := W1p.compL (flattenPsi C.profile) ENNReal.ofNat_ne_top
      hΨ_B.differentiableOn hΨ_B.injOn hΨ_B.mapsTo hΨ_B.norm_fderiv_le hΨ_B.pos
      hΨ_B.le_abs_det P_flat
    refine ⟨W1p.compAffineIsometryEquivL g.symm hBBrot P_rot,
      pullback_pressure_value hBD hV_le hBrot_le_V hQ₄ g hDrot hBBrot hψ hPhi_maps hPsi_B_maps
        hP_flat_val, ?_⟩
    have h1 := (norm_gradient_compAffineIsometryEquivL_le g.symm hBBrot P_rot).trans
      (norm_gradient_compL_flattenPsi_le hψ hPsi_B_maps P_flat)
    have h3 : (1 + M) * ‖W1p.gradient P_flat‖ ≤ ((1 + M) * C_fb * C_in) * E_D := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left
        (hP_flat_grad.trans (mul_le_mul_of_nonneg_left hE_flat_le hC_fb.le)) hK₁_nn
    have hC_le : (1 + M) * C_fb * C_in ≤ C_out :=
      le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one
    exact (h1.trans h3).trans (mul_le_mul_of_nonneg_right hC_le hED_nn)

/-- **Quantitative Local Boundary Stokes `H² × H¹` Regularity**: on any open `C^{3,0}` domain
`D ⊂ ℝ³` and `z ∈ frontier D`, weak Stokes solutions `(u, p)` with `u_j ∈ W^{1,2}_0(D)` lie in
`H² × H¹` on `D ∩ B(z, r₀ / (4 (M + 1)))` with bounds independent of `‖p‖_{L²(D)}`. -/
theorem exists_boundary_stokes_h2_ball {D : Opens Euclid3} {r₀ M : ℝ}
    (hD : HasCkHolderBoundary 3 0 r₀ M (D : Set Euclid3))
    {z : Euclid3} (hz : z ∈ frontier (D : Set Euclid3)) :
    let ρ : ℝ := r₀ / (4 * (M + 1))
    let B : Opens Euclid3 := ⟨(D : Set Euclid3) ∩ ball z ρ, D.isOpen.inter isOpen_ball⟩
    let hBD : B ≤ D := Set.inter_subset_left
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
        {h : W1p volume D 2} {u : Fin 3 → W1p volume D 2}
        {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))},
        IsWeakStokesOn D f (W1p.value h) u p →
        (∀ j : Fin 3, u j ∈ w1p0Submodule volume D 2) →
        (∀ j : Fin 3, ∃ W : Wkp volume B 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL hBD (u j) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
        (∃ P : W1p volume B 2,
          W1p.value P = Wkp.restrictL hBD 0 p ∧
          ‖W1p.gradient P‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  rcases hasCkHolderBoundary_iff.1 hD with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  have hψ : IsFlatGraphProfile 3 M C.profile := ⟨hM, hcd, hbd⟩
  obtain ⟨C_fb, hC_fb, hfb⟩ := exists_flattened_stokes_h2_flatBox hr₀ hψ
  subst hcent
  let K₀ : ℝ := Wkp.compLBound 2 0 (1 + M) 1; let K₁ : ℝ := 1 + M
  let K₂ : ℝ := Wkp.compLBound 2 2 1 1 * Wkp.compLBound 2 2 (1 + M) 1
  let C_in : ℝ := max (3 * K₀) (max K₁ (3 * K₁))
  let C_out : ℝ := max (3 * K₂ * (K₁ + C_fb * C_in)) ((1 + M) * C_fb * C_in) + 1
  have hK₀_nn : 0 ≤ K₀ := Wkp.compLBound_nonneg (p := (2 : ℝ≥0∞)) 0 (1 + M) one_pos
  have hC_in_nn : 0 ≤ C_in := le_trans (by linarith) (le_max_left (3 * K₀) (max K₁ (3 * K₁)))
  have hC_out_pos : 0 < C_out := add_pos_of_nonneg_of_pos
    (le_trans (by positivity) (le_max_right _ _)) one_pos
  exact ⟨C_out, hC_out_pos, fun hs hu0 ↦
    exists_boundary_stokes_h2_ball_of_chart hr₀ hC_fb hψ h0 hmatch hfb hs hu0⟩

end BoundaryStokesRegularity
end TauCeti.PDE
