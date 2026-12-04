/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicSiegelLemma

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Bombieri–Vaaler Kernel Covolume Bounds and Integral Matrix Siegel Lemma

Building on `AdelicSiegelLemma` and Hadamard's Gram-determinant inequality (`TauCeti`), this
module establishes:

* **Covolume monotonicity under core domination**: `HermitianLattice.covolume_le_of_core_le`
  shows that enlarging the underlying $\mathcal{O}_K$-lattice and shrinking fiber inner-product
  cores decreases covolume.
* **Kernel covolume bounds**: `HermitianLattice.covolume_subspace_ker_le_of_surjective` and
  `HermitianLattice.covolume_subspace_ker_le` bound the covolume of
  `((standardLattice K n).subspace (LinearMap.ker T))` for integral matrices
  `A : Matrix (Fin m) (Fin n) (𝓞 K)`.
* **Integral matrix Bombieri–Vaaler Siegel lemma**:
  `HermitianLattice.exists_linearIndependent_ker_matrix_le_of_surjective` and
  `HermitianLattice.exists_linearIndependent_ker_matrix_le` produce full-rank `K`-linearly
  independent integral solutions in `ker A` with explicit archimedean norm-product bounds.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_le_of_core_le`: covolume
  monotonicity under lattice inclusion and core domination.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_subspace_ker_le_of_surjective`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_subspace_ker_le`: kernel
  covolume upper bounds.
- In `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`:
  `exists_linearIndependent_ker_matrix_le_of_surjective` and
  `exists_linearIndependent_ker_matrix_le` (Bombieri–Vaaler integral matrix kernel Siegel bounds).

## References

* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11--32.
* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped ComplexConjugate Pointwise RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section LinearAlgebraHelpers

private lemma algebra_norm_real_complex (z : ℂ) : Algebra.norm ℝ z = Complex.normSq z := by
  rw [Algebra.norm_eq_matrix_det Complex.basisOneI z, Matrix.det_fin_two, Complex.normSq_apply]
  simp_rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  simp [Complex.basisOneI]

private lemma rCLike_norm_det_sq_le {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) 𝕜) :
    ‖B.det‖ ^ 2 ≤ ∏ i : Fin k, ∑ t : Fin k, ‖B i t‖ ^ 2 := by
  let v : Fin k → EuclideanSpace 𝕜 (Fin k) := fun i ↦ WithLp.toLp 2 (B i)
  have hgram : Matrix.gram 𝕜 v = (B * B.conjTranspose).transpose := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply, Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [RCLike.inner_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  have hhad := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := 𝕜) v
  rw [hgram, Matrix.det_transpose, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hhad
  refine hhad.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact EuclideanSpace.norm_sq_eq (v i)

private lemma bessel_orthonormal_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {k : ℕ} {u : Fin k → H} (hu : Orthonormal 𝕜 u) (r : H) :
    ∑ j : Fin k, ‖inner 𝕜 (u j) r‖ ^ 2 ≤ ‖r‖ ^ 2 := by
  let p : H := ∑ j : Fin k, inner 𝕜 (u j) r • u j
  have hp_inner : ∀ j : Fin k, inner 𝕜 (u j) (r - p) = 0 := fun j ↦ by
    rw [inner_sub_right, hu.inner_right_fintype, sub_self]
  have h_orth : inner 𝕜 p (r - p) = 0 := by
    change inner 𝕜 (∑ j : Fin k, inner 𝕜 (u j) r • u j) (r - p) = 0
    rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_left, hp_inner j, mul_zero]
  have hpyth : ‖r‖ ^ 2 = ‖p‖ ^ 2 + ‖r - p‖ ^ 2 := by
    have hr : r = p + (r - p) := (add_sub_cancel p r).symm
    conv_lhs => rw [hr]
    have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (r - p) h_orth
    simp_rw [← sq] at h0
    exact h0
  have hp_norm : ‖p‖ ^ 2 = ∑ j : Fin k, ‖inner 𝕜 (u j) r‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜)]
    change RCLike.re (inner 𝕜 (∑ j : Fin k, inner 𝕜 (u j) r • u j) p) = _
    rw [sum_inner]
    simp_rw [inner_smul_left]
    dsimp only [p]
    simp_rw [hu.inner_right_fintype]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith [sq_nonneg ‖r - p‖]

end LinearAlgebraHelpers

section KernelSiegel

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def standardLatticeRealEquiv
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal}) :
    ArchRealFiber (standardLattice K n).metric w ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { ((ArchRealFiber.linearEquiv (standardLattice K n).metric w).trans
      (placeFiberPi (w.1.embedding_of_isReal w.2))).trans
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm with
    norm_map' := fun z ↦ by
      rcases z with ⟨z⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      conv_rhs =>
        rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq]
      simp only [LinearEquiv.trans_apply, ArchRealFiber.linearEquiv_apply]
      change ‖WithLp.toLp 2 (placeFiberPi (w.1.embedding_of_isReal w.2) z)‖ ^ 2 =
        ((standardLattice K n).metric.realCore w).inner z z
      rw [EuclideanSpace.norm_sq_eq, standardLattice_realCore_inner K n w]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq] }

private noncomputable def standardLatticeComplexEquiv
    (n : ℕ) (w : {w : InfinitePlace K // w.IsComplex}) :
    ArchComplexFiber (standardLattice K n).metric w ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  { ((ArchComplexFiber.linearEquiv (standardLattice K n).metric w).trans
      (placeFiberPi w.1.embedding)).trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm with
    norm_map' := fun z ↦ by
      rcases z with ⟨z⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq]
      simp only [LinearEquiv.trans_apply, ArchComplexFiber.linearEquiv_apply]
      change ‖WithLp.toLp 2 (placeFiberPi w.1.embedding z)‖ ^ 2 =
        RCLike.re (((standardLattice K n).metric.complexCore w).inner z z)
      rw [EuclideanSpace.norm_sq_eq, standardLattice_complexCore_inner K n w, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re] }

private lemma standardLatticeRealEquiv_apply
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal})
    (x : ArchRealFiber (standardLattice K n).metric w) (i : Fin n) :
    (standardLatticeRealEquiv n w x).ofLp i =
      placeFiberPi (w.1.embedding_of_isReal w.2) x.val i := by
  dsimp only [standardLatticeRealEquiv]
  simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply, ArchRealFiber.linearEquiv_apply]
  rfl

private lemma standardLatticeComplexEquiv_apply
    (n : ℕ) (w : {w : InfinitePlace K // w.IsComplex})
    (x : ArchComplexFiber (standardLattice K n).metric w) (i : Fin n) :
    (standardLatticeComplexEquiv n w x).ofLp i = placeFiberPi w.1.embedding x.val i := by
  dsimp only [standardLatticeComplexEquiv]
  simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
    ArchComplexFiber.linearEquiv_apply]
  rfl

private lemma linearMap_det_block_ambient {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M₁ : HermitianMetric K V)
    (A_r : ∀ w : {w : InfinitePlace K // w.IsReal},
      ArchRealFiber M₁ w →ₗ[ℝ] ArchRealFiber M₁ w)
    (A_wc : ∀ w : {w : InfinitePlace K // w.IsComplex},
      WeightedComplexFiber M₁ w →ₗ[ℝ] WeightedComplexFiber M₁ w) :
    let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
    let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
    let A_tot : ambientArchSpace M₁ →ₗ[ℝ] ambientArchSpace M₁ :=
      { toFun := fun z ↦ ⟨fun w ↦ A_r w (z.realPart w), fun w ↦ A_wc w (z.complexPart w)⟩
        map_add' := fun _ _ ↦ ambientArchSpace.ext (funext fun w ↦ (A_r w).map_add _ _)
          (funext fun w ↦ (A_wc w).map_add _ _)
        map_smul' := fun _ _ ↦ ambientArchSpace.ext (funext fun w ↦ (A_r w).map_smul _ _)
          (funext fun w ↦ (A_wc w).map_smul _ _) }
    LinearMap.det A_tot =
      (∏ w : {w : InfinitePlace K // w.IsReal}, LinearMap.det (A_r w)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, LinearMap.det (A_wc w)) := by
  classical
  intro _ _ A_tot
  let e0 : ambientArchSpace M₁ ≃ₗ[ℝ]
      ((w : {w : InfinitePlace K // w.IsReal}) → ArchRealFiber M₁ w) ×
      ((w : {w : InfinitePlace K // w.IsComplex}) → WeightedComplexFiber M₁ w) :=
    { toFun := fun z ↦ (z.realPart, z.complexPart), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let br := fun w : {w : InfinitePlace K // w.IsReal} ↦ Free.chooseBasis ℝ (ArchRealFiber M₁ w)
  let bc := fun w : {w : InfinitePlace K // w.IsComplex} ↦
    Free.chooseBasis ℝ (WeightedComplexFiber M₁ w)
  let b_tot := ((Pi.basis br).prod (Pi.basis bc)).map e0.symm
  have hmat : LinearMap.toMatrix b_tot b_tot A_tot =
      Matrix.fromBlocks
        (Matrix.blockDiagonal' fun w ↦ LinearMap.toMatrix (br w) (br w) (A_r w)) 0 0
        (Matrix.blockDiagonal' fun w ↦ LinearMap.toMatrix (bc w) (bc w) (A_wc w)) := by
    ext k l
    rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply]
    rcases k with (⟨w₁, i₁⟩ | ⟨w₁, i₁⟩) <;> rcases l with (⟨w₂, i₂⟩ | ⟨w₂, i₂⟩)
    · rw [Module.Basis.prod_apply, Sum.elim_inl]
      dsimp only [Function.comp_apply]
      rw [Pi.basis_apply, LinearMap.inl_apply]
      have hev : e0 (A_tot (e0.symm (Pi.single w₂ (br w₂ i₂), 0))) =
          (fun w ↦ A_r w (Pi.single w₂ (br w₂ i₂) w), 0) := by
        ext w <;> simp [A_tot, e0]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_symm]
      dsimp only
      rw [hev, Module.Basis.prod_repr_inl, Pi.basis_repr,
        Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal'_apply]
      by_cases hw : w₂ = w₁
      · subst hw; simp [LinearMap.toMatrix_apply]
      · simp [Ne.symm hw]
    · rw [Module.Basis.prod_apply, Sum.elim_inr]
      dsimp only [Function.comp_apply]
      rw [Pi.basis_apply, LinearMap.inr_apply]
      have hev : e0 (A_tot (e0.symm (0, Pi.single w₂ (bc w₂ i₂)))) =
          (0, fun w ↦ A_wc w (Pi.single w₂ (bc w₂ i₂) w)) := by
        ext w <;> simp [A_tot, e0]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_symm]
      dsimp only
      rw [hev, Module.Basis.prod_repr_inl, Pi.basis_repr]
      simp [Matrix.fromBlocks_apply₁₂]
    · rw [Module.Basis.prod_apply, Sum.elim_inl]
      dsimp only [Function.comp_apply]
      rw [Pi.basis_apply, LinearMap.inl_apply]
      have hev : e0 (A_tot (e0.symm (Pi.single w₂ (br w₂ i₂), 0))) =
          (fun w ↦ A_r w (Pi.single w₂ (br w₂ i₂) w), 0) := by
        ext w <;> simp [A_tot, e0]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_symm]
      dsimp only
      rw [hev, Module.Basis.prod_repr_inr, Pi.basis_repr]
      simp [Matrix.fromBlocks_apply₂₁]
    · rw [Module.Basis.prod_apply, Sum.elim_inr]
      dsimp only [Function.comp_apply]
      rw [Pi.basis_apply, LinearMap.inr_apply]
      have hev : e0 (A_tot (e0.symm (0, Pi.single w₂ (bc w₂ i₂)))) =
          (0, fun w ↦ A_wc w (Pi.single w₂ (bc w₂ i₂) w)) := by
        ext w <;> simp [A_tot, e0]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_symm]
      dsimp only
      rw [hev, Module.Basis.prod_repr_inr, Pi.basis_repr,
        Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
      by_cases hw : w₂ = w₁
      · subst hw; simp [LinearMap.toMatrix_apply]
      · simp [Ne.symm hw]
  rw [← LinearMap.det_toMatrix b_tot A_tot, hmat, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_blockDiagonal', Matrix.det_blockDiagonal']
  congr 1 <;> exact Finset.prod_congr rfl fun w _ ↦ LinearMap.det_toMatrix _ _

private noncomputable def fiberIwc {V : Type*}
    [AddCommGroup V] [Module K V] (M₁ M₂ : HermitianMetric K V)
    (Ic : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ArchComplexFiber M₂ w ≃ₗᵢ[ℂ] ArchComplexFiber M₁ w)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    WeightedComplexFiber M₂ w ≃ₗᵢ[ℝ] WeightedComplexFiber M₁ w where
  toFun z := WeightedComplexFiber.of ((Ic w (ArchComplexFiber.of z.val)).val)
  invFun z := WeightedComplexFiber.of (((Ic w).symm (ArchComplexFiber.of z.val)).val)
  left_inv z := WeightedComplexFiber.ext
    (congrArg ArchComplexFiber.val ((Ic w).symm_apply_apply (ArchComplexFiber.of z.val)))
  right_inv z := WeightedComplexFiber.ext
    (congrArg ArchComplexFiber.val ((Ic w).apply_symm_apply (ArchComplexFiber.of z.val)))
  map_add' x y := WeightedComplexFiber.ext
    (congrArg ArchComplexFiber.val
      ((Ic w).map_add (ArchComplexFiber.of x.val) (ArchComplexFiber.of y.val)))
  map_smul' r z := WeightedComplexFiber.ext (by
    change ((Ic w) ((r : ℂ) • ArchComplexFiber.of z.val)).val =
      r • ((Ic w) (ArchComplexFiber.of z.val)).val
    rw [(Ic w).map_smul (r : ℂ) (ArchComplexFiber.of z.val)]
    change (r : ℂ) • ((Ic w) (ArchComplexFiber.of z.val)).val =
      r • ((Ic w) (ArchComplexFiber.of z.val)).val
    rw [← algebraMap_smul ℂ r _, Complex.coe_algebraMap])
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WeightedComplexFiber.norm_of_sq_eq,
      WeightedComplexFiber.norm_of_sq_eq]
    change 2 * ‖Ic w (ArchComplexFiber.of z.val)‖ ^ 2 = 2 * ‖ArchComplexFiber.of z.val‖ ^ 2
    rw [(Ic w).norm_map]

private noncomputable def fiberIeq {V : Type*}
    [AddCommGroup V] [Module K V] (M₁ M₂ : HermitianMetric K V)
    (Ir : ∀ w : {w : InfinitePlace K // w.IsReal},
      ArchRealFiber M₂ w ≃ₗᵢ[ℝ] ArchRealFiber M₁ w)
    (Ic : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ArchComplexFiber M₂ w ≃ₗᵢ[ℂ] ArchComplexFiber M₁ w) :
    ambientArchSpace M₂ ≃ₗᵢ[ℝ] ambientArchSpace M₁ where
  toFun z := ⟨fun w ↦ Ir w (z.realPart w), fun w ↦ fiberIwc M₁ M₂ Ic w (z.complexPart w)⟩
  invFun z := ⟨fun w ↦ (Ir w).symm (z.realPart w),
    fun w ↦ (fiberIwc M₁ M₂ Ic w).symm (z.complexPart w)⟩
  left_inv _ := ambientArchSpace.ext (funext fun w ↦ (Ir w).symm_apply_apply _)
    (funext fun w ↦ (fiberIwc M₁ M₂ Ic w).symm_apply_apply _)
  right_inv _ := ambientArchSpace.ext (funext fun w ↦ (Ir w).apply_symm_apply _)
    (funext fun w ↦ (fiberIwc M₁ M₂ Ic w).apply_symm_apply _)
  map_add' _ _ := ambientArchSpace.ext (funext fun w ↦ (Ir w).map_add _ _)
    (funext fun w ↦ (fiberIwc M₁ M₂ Ic w).map_add _ _)
  map_smul' _ _ := ambientArchSpace.ext (funext fun w ↦ (Ir w).map_smul _ _)
    (funext fun w ↦ (fiberIwc M₁ M₂ Ic w).map_smul _ _)
  norm_map' z := by
    let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
    let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
      ambientArchSpace.norm_sq_eq]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
      (Finset.sum_congr rfl fun w _ ↦ ?_)
    · change ‖Ir w (z.realPart w)‖ ^ 2 = ‖z.realPart w‖ ^ 2; rw [(Ir w).norm_map]
    · change ‖fiberIwc M₁ M₂ Ic w (z.complexPart w)‖ ^ 2 = ‖z.complexPart w‖ ^ 2
      rw [(fiberIwc M₁ M₂ Ic w).norm_map]

private noncomputable def fiberMapReal {V : Type*}
    [AddCommGroup V] [Module K V] (M₁ M₂ : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsReal})
    (Ir : ArchRealFiber M₂ w ≃ₗᵢ[ℝ] ArchRealFiber M₁ w) :
    ArchRealFiber M₁ w →ₗ[ℝ] ArchRealFiber M₁ w where
  toFun z := Ir (ArchRealFiber.of z.val)
  map_add' x y := Ir.map_add (ArchRealFiber.of x.val) (ArchRealFiber.of y.val)
  map_smul' r z := by
    change Ir (r • ArchRealFiber.of z.val) = r • Ir (ArchRealFiber.of z.val)
    exact Ir.map_smul r (ArchRealFiber.of z.val)

private noncomputable def fiberMapWeightedComplex {V : Type*}
    [AddCommGroup V] [Module K V] (M₁ M₂ : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsComplex})
    (Ic : ArchComplexFiber M₂ w ≃ₗᵢ[ℂ] ArchComplexFiber M₁ w) :
    WeightedComplexFiber M₁ w →ₗ[ℝ] WeightedComplexFiber M₁ w where
  toFun z := WeightedComplexFiber.of ((Ic (ArchComplexFiber.of z.val)).val)
  map_add' x y := WeightedComplexFiber.ext
    (congrArg ArchComplexFiber.val
      (Ic.map_add (ArchComplexFiber.of x.val) (ArchComplexFiber.of y.val)))
  map_smul' r z := WeightedComplexFiber.ext (by
    change (Ic ((r : ℂ) • ArchComplexFiber.of z.val)).val =
      r • (Ic (ArchComplexFiber.of z.val)).val
    rw [Ic.map_smul (r : ℂ) (ArchComplexFiber.of z.val)]
    change (r : ℂ) • (Ic (ArchComplexFiber.of z.val)).val =
      r • (Ic (ArchComplexFiber.of z.val)).val
    rw [← algebraMap_smul ℂ r _, Complex.coe_algebraMap])

private lemma det_fiberMapReal {V : Type*} [AddCommGroup V] [Module K V]
    (M₁ M₂ : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsReal}) {k : ℕ}
    (b₁ : OrthonormalBasis (Fin k) ℝ (ArchRealFiber M₁ w))
    (b₂ : OrthonormalBasis (Fin k) ℝ (ArchRealFiber M₂ w)) :
    LinearMap.det (fiberMapReal M₁ M₂ w (b₂.equiv b₁ (Equiv.refl _))) =
      (Matrix.of fun i j ↦ inner ℝ (b₂ i) (ArchRealFiber.of (b₁ j).val)).det := by
  let Ir := b₂.equiv b₁ (Equiv.refl _)
  rw [← LinearMap.det_toMatrix b₁.toBasis (fiberMapReal M₁ M₂ w Ir)]
  refine congrArg Matrix.det ?_
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  have hI : Ir (b₂ i) = b₁ i := by
    simp [Ir, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_self]
  rw [← hI]
  change inner ℝ (Ir (b₂ i)) (Ir (ArchRealFiber.of (b₁ j).val)) = _
  rw [Ir.inner_map_map]
  simp [Matrix.of_apply]

private lemma det_fiberMapWeightedComplex {V : Type*} [AddCommGroup V] [Module K V]
    (M₁ M₂ : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsComplex}) {k : ℕ}
    (b₁ : OrthonormalBasis (Fin k) ℂ (ArchComplexFiber M₁ w))
    (b₂ : OrthonormalBasis (Fin k) ℂ (ArchComplexFiber M₂ w)) :
    LinearMap.det (fiberMapWeightedComplex M₁ M₂ w (b₂.equiv b₁ (Equiv.refl _))) =
      ‖(Matrix.of fun i j ↦ inner ℂ (b₂ i) (ArchComplexFiber.of (b₁ j).val)).det‖ ^ 2 := by
  let Ic := b₂.equiv b₁ (Equiv.refl _)
  let ew : WeightedComplexFiber M₁ w ≃ₗ[ℝ] ArchComplexFiber M₁ w :=
    { toFun := fun z ↦ ArchComplexFiber.of z.val
      invFun := fun z ↦ WeightedComplexFiber.of z.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A_c : ArchComplexFiber M₁ w →ₗ[ℂ] ArchComplexFiber M₁ w :=
    { toFun := fun z ↦ Ic (ArchComplexFiber.of z.val)
      map_add' := fun x y ↦ Ic.map_add (ArchComplexFiber.of x.val) (ArchComplexFiber.of y.val)
      map_smul' := fun c z ↦ by
        change Ic (c • ArchComplexFiber.of z.val) = c • Ic (ArchComplexFiber.of z.val)
        exact Ic.map_smul c (ArchComplexFiber.of z.val) }
  have hconj : fiberMapWeightedComplex M₁ M₂ w Ic =
      (ew.symm.toLinearMap).comp ((A_c.restrictScalars ℝ).comp ew.symm.symm.toLinearMap) := by
    ext1 z
    apply WeightedComplexFiber.ext
    dsimp only [fiberMapWeightedComplex, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.coe_restrictScalars, A_c, ew]
    rfl
  have hdet_eq : LinearMap.det (fiberMapWeightedComplex M₁ M₂ w Ic) =
      Algebra.norm ℝ (LinearMap.det A_c) := by
    rw [hconj, LinearMap.det_conj (A_c.restrictScalars ℝ) ew.symm, LinearMap.det_restrictScalars]
  rw [hdet_eq, algebra_norm_real_complex, Complex.normSq_eq_norm_sq,
    ← LinearMap.det_toMatrix b₁.toBasis A_c]
  refine congrArg (fun M ↦ ‖Matrix.det M‖ ^ 2) ?_
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  have hI : Ic (b₂ i) = b₁ i := by
    simp [Ic, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_self]
  rw [← hI]
  change inner ℂ (Ic (b₂ i)) (Ic (ArchComplexFiber.of (b₁ j).val)) = _
  rw [Ic.inner_map_map]
  simp [Matrix.of_apply]

private lemma covolume_eq_det_prod_of_fiber_isom {V : Type*}
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {F₁ F₂ : HermitianLattice K V} (hlat : F₁.lattice = F₂.lattice)
    (Ir : ∀ w : {w : InfinitePlace K // w.IsReal},
      ArchRealFiber F₂.metric w ≃ₗᵢ[ℝ] ArchRealFiber F₁.metric w)
    (Ic : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ArchComplexFiber F₂.metric w ≃ₗᵢ[ℂ] ArchComplexFiber F₁.metric w) :
    let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
    let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
    F₂.covolume =
      (∏ w : {w : InfinitePlace K // w.IsReal},
        |LinearMap.det (fiberMapReal F₁.metric F₂.metric w (Ir w))|) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        |LinearMap.det (fiberMapWeightedComplex F₁.metric F₂.metric w (Ic w))|) *
      F₁.covolume := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice F₁.lattice
  let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
  let I_eq := fiberIeq F₁.metric F₂.metric Ir Ic
  let Φ : ambientArchSpace F₁.metric ≃ₗ[ℝ] ambientArchSpace F₂.metric :=
    { toFun := fun z ↦ ⟨fun w ↦ ArchRealFiber.of (z.realPart w).val,
        fun w ↦ WeightedComplexFiber.of (z.complexPart w).val⟩
      invFun := fun z ↦ ⟨fun w ↦ ArchRealFiber.of (z.realPart w).val,
        fun w ↦ WeightedComplexFiber.of (z.complexPart w).val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A_lin : ambientArchSpace F₁.metric ≃ₗ[ℝ] ambientArchSpace F₁.metric :=
    Φ.trans I_eq.toLinearEquiv
  let A : ambientArchSpace F₁.metric ≃L[ℝ] ambientArchSpace F₁.metric :=
    { toLinearEquiv := A_lin
      continuous_toFun := A_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := A_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hlat_comap : F₁.realLattice =
      ZLattice.comap ℝ
        (ZLattice.comap ℝ F₂.realLattice
          (I_eq.symm.toContinuousLinearEquiv :
            ambientArchSpace F₁.metric →ₗ[ℝ] ambientArchSpace F₂.metric))
        A.toLinearMap := by
    ext z
    rw [mem_realLattice, ← SetLike.mem_coe, ZLattice.coe_comap, ZLattice.coe_comap,
      Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, mem_realLattice, ← hlat]
    have hIA : ∀ x : ambientArchSpace F₁.metric, I_eq.symm (A x) = Φ x := fun x ↦
      I_eq.symm_apply_apply (Φ x)
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, hv, ?_⟩
      change F₂.archEmbed v = I_eq.symm (A (F₁.archEmbed v))
      rw [hIA]
      exact ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext (by
        change ((F₂.archEmbed v).realPart w).val = ((F₁.archEmbed v).realPart w).val
        rw [archEmbed_realPart, archEmbed_realPart]))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          change ((F₂.archEmbed v).complexPart w).val = ((F₁.archEmbed v).complexPart w).val
          rw [archEmbed_complexPart, archEmbed_complexPart]))
    · rintro ⟨v, hv, heq⟩
      refine ⟨v, hv, ?_⟩
      change F₂.archEmbed v = I_eq.symm (A z) at heq
      apply Φ.injective
      rw [← hIA z, ← heq]
      exact ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext (by
        change ((F₁.archEmbed v).realPart w).val = ((F₂.archEmbed v).realPart w).val
        rw [archEmbed_realPart, archEmbed_realPart]))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          change ((F₁.archEmbed v).complexPart w).val = ((F₂.archEmbed v).complexPart w).val
          rw [archEmbed_complexPart, archEmbed_complexPart]))
  have hcov_rel : F₂.covolume = |LinearMap.det A.toLinearMap| * F₁.covolume := by
    have h1 : F₁.covolume = |LinearMap.det A.toLinearMap|⁻¹ * F₂.covolume := by
      rw [covolume_def, covolume_def, hlat_comap, ambientVolume_def, ambientVolume_def,
        ZLattice.covolume_comap_continuousLinearEquiv _ A volume,
        ZLattice.covolume_comap F₂.realLattice volume volume
          (e := I_eq.symm.toContinuousLinearEquiv) I_eq.symm.measurePreserving]
    have hdet_ne : LinearMap.det A.toLinearMap ≠ 0 := by
      intro h0
      have hc : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ A.apply_symm_apply x
      have hdet1 := congrArg LinearMap.det hc
      rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at hdet1
      exact zero_ne_one hdet1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), one_mul]
  let A_r := fun w ↦ fiberMapReal F₁.metric F₂.metric w (Ir w)
  let A_wc := fun w ↦ fiberMapWeightedComplex F₁.metric F₂.metric w (Ic w)
  let A_tot : ambientArchSpace F₁.metric →ₗ[ℝ] ambientArchSpace F₁.metric :=
    { toFun := fun z ↦ ⟨fun w ↦ A_r w (z.realPart w), fun w ↦ A_wc w (z.complexPart w)⟩
      map_add' := fun _ _ ↦ ambientArchSpace.ext (funext fun w ↦ (A_r w).map_add _ _)
        (funext fun w ↦ (A_wc w).map_add _ _)
      map_smul' := fun _ _ ↦ ambientArchSpace.ext (funext fun w ↦ (A_r w).map_smul _ _)
        (funext fun w ↦ (A_wc w).map_smul _ _) }
  have hA_eq : A.toLinearMap = A_tot :=
    LinearMap.ext fun z ↦ ambientArchSpace.ext
      (funext fun w ↦ ArchRealFiber.ext (by
        dsimp only [A, A_lin, A_tot, A_r, Φ, I_eq, fiberIeq, fiberMapReal]; rfl))
      (funext fun w ↦ WeightedComplexFiber.ext (by
        dsimp only [A, A_lin, A_tot, A_wc, Φ, I_eq, fiberIeq, fiberIwc, fiberMapWeightedComplex]
        rfl))
  have hblock := linearMap_det_block_ambient F₁.metric A_r A_wc
  rw [hcov_rel, hA_eq, hblock, abs_mul, Finset.abs_prod, Finset.abs_prod]

private lemma covolume_le_prod_of_fiber_bases {V : Type*}
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {F₁ F₂ : HermitianLattice K V} (hlat : F₁.lattice = F₂.lattice)
    (C : InfinitePlace K → ℝ) (hC : ∀ w, 0 ≤ C w)
    (hr : ∀ w : {w : InfinitePlace K // w.IsReal},
      ∃ (b₁ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₁.metric w))
        (b₂ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₂.metric w)),
        |(Matrix.of fun i j ↦ inner ℝ (b₂ i) (ArchRealFiber.of (b₁ j).val)).det| ≤ C w.1)
    (hc : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ∃ (b₁ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₁.metric w))
        (b₂ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₂.metric w)),
        ‖(Matrix.of fun i j ↦ inner ℂ (b₂ i) (ArchComplexFiber.of (b₁ j).val)).det‖ ^ 2 ≤
          C w.1 ^ 2) :
    F₂.covolume ≤ (∏ w : InfinitePlace K, C w ^ w.mult) * F₁.covolume := by
  classical
  choose b₁r b₂r hbr using hr
  choose b₁c b₂c hbc using hc
  let Ir : ∀ w : {w : InfinitePlace K // w.IsReal},
      ArchRealFiber F₂.metric w ≃ₗᵢ[ℝ] ArchRealFiber F₁.metric w :=
    fun w ↦ (b₂r w).equiv (b₁r w) (Equiv.refl _)
  let Ic : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ArchComplexFiber F₂.metric w ≃ₗᵢ[ℂ] ArchComplexFiber F₁.metric w :=
    fun w ↦ (b₂c w).equiv (b₁c w) (Equiv.refl _)
  let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
  have hcov := covolume_eq_det_prod_of_fiber_isom hlat Ir Ic
  have hr_det : ∀ w : {w : InfinitePlace K // w.IsReal},
      |LinearMap.det (fiberMapReal F₁.metric F₂.metric w (Ir w))| ≤ C w.1 := fun w ↦ by
    rw [det_fiberMapReal F₁.metric F₂.metric w (b₁r w) (b₂r w)]
    exact hbr w
  have hc_det : ∀ w : {w : InfinitePlace K // w.IsComplex},
      |LinearMap.det (fiberMapWeightedComplex F₁.metric F₂.metric w (Ic w))| ≤ C w.1 ^ 2 :=
    fun w ↦ by
      rw [det_fiberMapWeightedComplex F₁.metric F₂.metric w (b₁c w) (b₂c w),
        abs_of_nonneg (sq_nonneg _)]
      exact hbc w
  have hprod_le :
      (∏ w : {w : InfinitePlace K // w.IsReal},
        |LinearMap.det (fiberMapReal F₁.metric F₂.metric w (Ir w))|) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        |LinearMap.det (fiberMapWeightedComplex F₁.metric F₂.metric w (Ic w))|) ≤
      ∏ w : InfinitePlace K, C w ^ w.mult := by
    have hr_le := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (_ : {w : InfinitePlace K // w.IsReal}) _ ↦ abs_nonneg _)
      fun w _ ↦ hr_det w
    have hc_le := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (_ : {w : InfinitePlace K // w.IsComplex}) _ ↦ abs_nonneg _)
      fun w _ ↦ hc_det w
    have hmul := mul_le_mul hr_le hc_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun w _ ↦ hC w.1)
    refine hmul.trans_eq ?_
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun w ↦ w.IsReal)]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Finset.prod_subtype (p := fun w : InfinitePlace K ↦ w.IsReal)
        (Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal))
        (fun _ ↦ by simp) (fun w ↦ C w ^ w.mult)]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [InfinitePlace.mult_isReal w, pow_one]
    · rw [Finset.prod_subtype (p := fun w : InfinitePlace K ↦ w.IsComplex)
        (Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal))
        (fun _ ↦ by simp [InfinitePlace.not_isReal_iff_isComplex])
        (fun w ↦ C w ^ w.mult)]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [InfinitePlace.mult_isComplex w]
  rw [hcov]
  exact mul_le_mul_of_nonneg_right hprod_le F₁.covolume_pos.le

private lemma quotientRealEquiv_placeFiberMap_mkQ {V : Type*}
    [AddCommGroup V] [Module K V]
    (M : HermitianMetric K V) (U : Submodule K V) (w : {w : InfinitePlace K // w.IsReal})
    (x : PlaceFiber (w.1.embedding_of_isReal w.2) V) :
    HermitianMetric.quotientRealEquiv M U w
        (placeFiberMap (w.1.embedding_of_isReal w.2) U.mkQ x) =
      Submodule.Quotient.mk (ArchRealFiber.of x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [placeFiberMap_tmul, HermitianMetric.quotientRealEquiv_tmul_mk]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    rfl

private lemma quotientComplexEquiv_placeFiberMap_mkQ {V : Type*}
    [AddCommGroup V] [Module K V]
    (M : HermitianMetric K V) (U : Submodule K V) (w : {w : InfinitePlace K // w.IsComplex})
    (x : PlaceFiber w.1.embedding V) :
    HermitianMetric.quotientComplexEquiv M U w
        (placeFiberMap w.1.embedding U.mkQ x) =
      Submodule.Quotient.mk (ArchComplexFiber.of x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [placeFiberMap_tmul, HermitianMetric.quotientComplexEquiv_tmul_mk]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    rfl

private lemma placeFiberEquiv_apply_symm {𝕜 V W : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (y : PlaceFiber φ W) :
    placeFiberEquiv φ e (placeFiberEquiv φ e.symm y) = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => rw [placeFiberEquiv_tmul, placeFiberEquiv_tmul, e.apply_symm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma placeFiberEquiv_apply_eq_map {𝕜 V W : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (x : PlaceFiber φ V) :
    placeFiberEquiv φ e x = placeFiberMap φ e.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rw [placeFiberEquiv_tmul, placeFiberMap_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Covolume monotonicity under enlarging the underlying `𝓞 K`-lattice and shrinking the
archimedean Hermitian cores: if `F₁.lattice ≤ F₂.lattice` and `(F₂.metric)` has smaller fiber
inner products than `(F₁.metric)` at every infinite place, then `F₂.covolume ≤ F₁.covolume`. -/
theorem covolume_le_of_core_le {V : Type*}
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {F₁ F₂ : HermitianLattice K V} (hlat : F₁.lattice ≤ F₂.lattice)
    (hr_core : ∀ (w : {w : InfinitePlace K // w.IsReal})
      (z : PlaceFiber (w.1.embedding_of_isReal w.2) V),
      (F₂.metric.realCore w).inner z z ≤ (F₁.metric.realCore w).inner z z)
    (hc_core : ∀ (w : {w : InfinitePlace K // w.IsComplex})
      (z : PlaceFiber w.1.embedding V),
      RCLike.re ((F₂.metric.complexCore w).inner z z) ≤
        RCLike.re ((F₁.metric.complexCore w).inner z z)) :
    F₂.covolume ≤ F₁.covolume := by
  classical
  let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice F₁.lattice
  let F_mid : HermitianLattice K V :=
    { lattice := F₁.lattice, isLattice := F₁.isLattice, metric := F₂.metric }
  have h_mid : F₂.covolume ≤ F_mid.covolume := by
    have hrel := covolume_of_lattice_le (E₁ := F_mid) (E₂ := F₂) rfl hlat
    have hpos : (1 : ℝ) ≤ Nat.card (F₂.lattice ⧸ F_mid.lattice.submoduleOf F₂.lattice) := by
      exact_mod_cast natCard_quotient_pos_of_lattice_le (E₁ := F_mid) (E₂ := F₂) rfl hlat
    have hmul : 1 * F₂.covolume ≤ F_mid.covolume := by
      rw [hrel]
      exact mul_le_mul_of_nonneg_right hpos F₂.covolume_pos.le
    linarith
  have hr : ∀ w : {w : InfinitePlace K // w.IsReal},
      ∃ (b₁ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₁.metric w))
        (b₂ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F_mid.metric w)),
        |(Matrix.of fun i j ↦ inner ℝ (b₂ i) (ArchRealFiber.of (b₁ j).val)).det| ≤ 1 := by
    intro w
    have hrk₁ : Module.finrank ℝ (ArchRealFiber F₁.metric w) = F₁.rank := by
      rw [(ArchRealFiber.linearEquiv F₁.metric w).finrank_eq]
      let e_K := Module.finBasis K V
      exact (((placeFiberEquiv (w.1.embedding_of_isReal w.2) e_K.equivFun).trans
        (placeFiberPi (w.1.embedding_of_isReal w.2))).finrank_eq).trans
        (by rw [Module.finrank_fin_fun, rank_def])
    have hrk₂ : Module.finrank ℝ (ArchRealFiber F_mid.metric w) = F₁.rank := by
      rw [(ArchRealFiber.linearEquiv F_mid.metric w).finrank_eq,
        ← (ArchRealFiber.linearEquiv F₁.metric w).finrank_eq]
      exact hrk₁
    let b₁ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₁.metric w) :=
      (stdOrthonormalBasis ℝ (ArchRealFiber F₁.metric w)).reindex (finCongr hrk₁)
    let b₂ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F_mid.metric w) :=
      (stdOrthonormalBasis ℝ (ArchRealFiber F_mid.metric w)).reindex (finCongr hrk₂)
    refine ⟨b₁, b₂, ?_⟩
    let M : Matrix (Fin F₁.rank) (Fin F₁.rank) ℝ :=
      Matrix.of fun i j ↦ inner ℝ (b₂ i) (ArchRealFiber.of (b₁ j).val)
    change |M.det| ≤ 1
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, one_pow, sq_abs, ← Matrix.det_transpose]
    have hhad := rCLike_norm_det_sq_le M.transpose
    rw [Real.norm_eq_abs, sq_abs] at hhad
    refine hhad.trans ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
    have hcol : ∑ i : Fin F₁.rank, ‖M.transpose j i‖ ^ 2 =
        ‖ArchRealFiber.of (M := F_mid.metric) (b₁ j).val‖ ^ 2 := by
      simp_rw [Matrix.transpose_apply, M, Matrix.of_apply, b₂.sum_sq_norm_inner_right]
    rw [hcol, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq]
    have hle := hr_core w (b₁ j).val
    refine hle.trans_eq ?_
    change (F₁.metric.realCore w).inner (b₁ j).val (b₁ j).val = 1
    rw [← ArchRealFiber.inner_of_eq (M := F₁.metric) (w := w)]
    have hb1 : ArchRealFiber.of (M := F₁.metric) (w := w) (b₁ j).val = b₁ j := rfl
    rw [hb1, real_inner_self_eq_norm_sq, b₁.orthonormal.1 j, one_pow]
  have hc : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ∃ (b₁ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₁.metric w))
        (b₂ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F_mid.metric w)),
        ‖(Matrix.of fun i j ↦ inner ℂ (b₂ i) (ArchComplexFiber.of (b₁ j).val)).det‖ ^ 2 ≤
          1 ^ 2 := by
    intro w
    have hrk₁ : Module.finrank ℂ (ArchComplexFiber F₁.metric w) = F₁.rank := by
      rw [(ArchComplexFiber.linearEquiv F₁.metric w).finrank_eq]
      let e_K := Module.finBasis K V
      exact (((placeFiberEquiv w.1.embedding e_K.equivFun).trans
        (placeFiberPi w.1.embedding)).finrank_eq).trans
        (by rw [Module.finrank_fin_fun, rank_def])
    have hrk₂ : Module.finrank ℂ (ArchComplexFiber F_mid.metric w) = F₁.rank := by
      rw [(ArchComplexFiber.linearEquiv F_mid.metric w).finrank_eq,
        ← (ArchComplexFiber.linearEquiv F₁.metric w).finrank_eq]
      exact hrk₁
    let b₁ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₁.metric w) :=
      (stdOrthonormalBasis ℂ (ArchComplexFiber F₁.metric w)).reindex (finCongr hrk₁)
    let b₂ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F_mid.metric w) :=
      (stdOrthonormalBasis ℂ (ArchComplexFiber F_mid.metric w)).reindex (finCongr hrk₂)
    refine ⟨b₁, b₂, ?_⟩
    let M : Matrix (Fin F₁.rank) (Fin F₁.rank) ℂ :=
      Matrix.of fun i j ↦ inner ℂ (b₂ i) (ArchComplexFiber.of (b₁ j).val)
    change ‖M.det‖ ^ 2 ≤ 1 ^ 2
    rw [one_pow, ← Matrix.det_transpose]
    have hhad := rCLike_norm_det_sq_le M.transpose
    refine hhad.trans ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
    have hcol : ∑ i : Fin F₁.rank, ‖M.transpose j i‖ ^ 2 =
        ‖ArchComplexFiber.of (M := F_mid.metric) (b₁ j).val‖ ^ 2 := by
      simp_rw [Matrix.transpose_apply, M, Matrix.of_apply, b₂.sum_sq_norm_inner_right]
    rw [hcol, norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq]
    have hle := hc_core w (b₁ j).val
    refine hle.trans_eq ?_
    change RCLike.re ((F₁.metric.complexCore w).inner (b₁ j).val (b₁ j).val) = 1
    rw [← ArchComplexFiber.inner_of_eq (M := F₁.metric) (w := w)]
    have hb1 : ArchComplexFiber.of (M := F₁.metric) (w := w) (b₁ j).val = b₁ j := rfl
    rw [hb1, ← norm_sq_eq_re_inner (𝕜 := ℂ), b₁.orthonormal.1 j, one_pow]
  have hcov_mid := covolume_le_prod_of_fiber_bases (F₁ := F₁) (F₂ := F_mid) rfl
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) hr hc
  simp only [one_pow, Finset.prod_const_one, one_mul] at hcov_mid
  exact h_mid.trans hcov_mid

/-- **Bombieri–Vaaler Kernel Covolume Bound (Surjective Matrix)**: for any matrix
`A : Matrix (Fin m) (Fin n) (𝓞 K)` whose induced `K`-linear map `T` is surjective, the kernel
lattice `(standardLattice K n).subspace (LinearMap.ker T)` has covolume at most
$\lvert \Delta_K \rvert^{(n - m)/2} \prod_{i=1}^m \prod_{w \mid \infty}
\left(\sum_{j=1}^n \lvert A_{i,j} \rvert_w^2\right)^{n_w / 2}$. -/
theorem covolume_subspace_ker_le_of_surjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝓞 K))
    (hsurj : Function.Surjective (A.map (algebraMap (𝓞 K) K)).mulVecLin) :
    ((standardLattice K n).subspace
      (LinearMap.ker (A.map (algebraMap (𝓞 K) K)).mulVecLin)).covolume ≤
      Real.sqrt |(NumberField.discr K : ℝ)| ^ (n - m) *
        ∏ i : Fin m, ∏ w : InfinitePlace K,
          Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult := by
  classical
  let T : (Fin n → K) →ₗ[K] (Fin m → K) := (A.map (algebraMap (𝓞 K) K)).mulVecLin
  let U : Submodule K (Fin n → K) := LinearMap.ker T
  let e : ((Fin n → K) ⧸ U) ≃ₗ[K] (Fin m → K) := T.quotKerEquivOfSurjective hsurj
  let EQ : HermitianLattice K (Fin m → K) := ((standardLattice K n).quotient U).comapEquiv e.symm
  have hle_lat : EQ.lattice ≤ (standardLattice K m).lattice := by
    intro y hy
    rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, mem_quotient_lattice] at hy
    obtain ⟨x, hx, hxq⟩ := hy
    rw [mem_standardLattice_lattice] at hx ⊢
    have hy_eq : y = T x := by
      have h1 : e (U.mkQ x) = e (e.symm y) := congrArg e hxq
      rw [e.apply_symm_apply] at h1
      exact h1.symm.trans (LinearMap.quotKerEquivOfSurjective_apply_mk T hsurj x)
    intro i
    rw [hy_eq]
    change ∑ j : Fin n, algebraMap (𝓞 K) K (A i j) * x j ∈ Set.range (algebraMap (𝓞 K) K)
    choose c hc using hx
    refine ⟨∑ j : Fin n, A i j * c j, ?_⟩
    simp [map_sum, map_mul, hc]
  let F₁ : HermitianLattice K (Fin m → K) :=
    { lattice := (standardLattice K m).lattice
      isLattice := (standardLattice K m).isLattice
      metric := EQ.metric }
  let F₂ : HermitianLattice K (Fin m → K) := standardLattice K m
  have hF₁_rk : F₁.rank = m := by rw [rank_def, Module.finrank_fin_fun]
  have hF₁_le_EQ : F₁.covolume ≤ EQ.covolume := by
    have hrel := covolume_of_lattice_le (E₁ := EQ) (E₂ := F₁) rfl hle_lat
    have hpos : (1 : ℝ) ≤ Nat.card (F₁.lattice ⧸ EQ.lattice.submoduleOf F₁.lattice) := by
      exact_mod_cast natCard_quotient_pos_of_lattice_le (E₁ := EQ) (E₂ := F₁) rfl hle_lat
    have hmul : 1 * F₁.covolume ≤ EQ.covolume := by
      rw [hrel]
      exact mul_le_mul_of_nonneg_right hpos F₁.covolume_pos.le
    linarith
  let C : InfinitePlace K → ℝ := fun w ↦
    ∏ i : Fin m, Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2)
  have hC : ∀ w, 0 ≤ C w := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hr : ∀ w : {w : InfinitePlace K // w.IsReal},
      ∃ (b₁ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₁.metric w))
        (b₂ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₂.metric w)),
        |(Matrix.of fun i j ↦ inner ℝ (b₂ i) (ArchRealFiber.of (b₁ j).val)).det| ≤ C w.1 := by
    intro w
    let φ := w.1.embedding_of_isReal w.2
    let S := HermitianMetric.quotientRealSub (standardLattice K n).metric U w
    let _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
    let iso_Q : ArchRealFiber F₁.metric w ≃ₗᵢ[ℝ] ↥Sᗮ :=
      { toLinearEquiv :=
          ((ArchRealFiber.linearEquiv F₁.metric w).trans (placeFiberEquiv φ e.symm)).trans
            ((HermitianMetric.quotientRealEquiv (standardLattice K n).metric U w).trans
              S.quotientEquivOrthogonal.toLinearEquiv)
        norm_map' := fun z ↦ by
          rcases z with ⟨z⟩
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
            norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, RCLike.re_to_real,
            ArchRealFiber.inner_of_eq]
          dsimp only [F₁, EQ]
          rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
            quotient_metric, HermitianMetric.quotient_realCore_inner]
          simp only [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
            ArchRealFiber.linearEquiv_apply]
          rfl }
    have hS_rk : Module.finrank ℝ ↥Sᗮ = F₁.rank := by
      rw [← iso_Q.toLinearEquiv.finrank_eq, (ArchRealFiber.linearEquiv F₁.metric w).finrank_eq,
        (placeFiberPi φ).finrank_eq, Module.finrank_fin_fun, hF₁_rk]
    let u_S : OrthonormalBasis (Fin F₁.rank) ℝ ↥Sᗮ :=
      (stdOrthonormalBasis ℝ ↥Sᗮ).reindex (finCongr hS_rk)
    let b₁ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₁.metric w) :=
      u_S.map iso_Q.symm
    let isom_m := standardLatticeRealEquiv m w
    let isom_n := standardLatticeRealEquiv n w
    let b₂_m : OrthonormalBasis (Fin m) ℝ (ArchRealFiber F₂.metric w) :=
      (EuclideanSpace.basisFun (Fin m) ℝ).map isom_m.symm
    let b₂ : OrthonormalBasis (Fin F₁.rank) ℝ (ArchRealFiber F₂.metric w) :=
      b₂_m.reindex (finCongr hF₁_rk.symm)
    refine ⟨b₁, b₂, ?_⟩
    let e_rk : Fin m ≃ Fin F₁.rank := finCongr hF₁_rk.symm
    let M0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ inner ℝ (b₂_m i) (ArchRealFiber.of (b₁ (e_rk j)).val)
    let M1 : Matrix (Fin F₁.rank) (Fin F₁.rank) ℝ :=
      Matrix.of fun i j ↦ inner ℝ (b₂ i) (ArchRealFiber.of (b₁ j).val)
    have hM_eq : M1 = Matrix.reindex e_rk e_rk M0 := by
      ext i j; simp [M1, M0, b₂, e_rk]
    change |M1.det| ≤ C w.1
    rw [hM_eq, Matrix.det_reindex_self, ← sq_le_sq₀ (abs_nonneg _) (hC w.1), sq_abs]
    have hhad := rCLike_norm_det_sq_le M0
    rw [Real.norm_eq_abs, sq_abs] at hhad
    refine hhad.trans ?_
    have hCsq : C w.1 ^ 2 = ∏ i : Fin m, ∑ t : Fin n, w.1 (algebraMap (𝓞 K) K (A i t)) ^ 2 := by
      change (∏ i : Fin m, Real.sqrt (∑ j : Fin n, w.1 (algebraMap (𝓞 K) K (A i j)) ^ 2)) ^ 2 = _
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hCsq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
    let u_vec : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ isom_n (u_S (e_rk j) : ArchRealFiber _ w)
    have hu_orth : Orthonormal ℝ u_vec :=
      (isom_n.toLinearIsometry.comp (Submodule.subtypeₗᵢ Sᗮ)).orthonormal_comp_iff.mpr
        (u_S.orthonormal.comp e_rk e_rk.injective)
    have hrow : ∀ j : Fin m, M0 i j = inner ℝ (u_vec j)
        (WithLp.toLp 2 fun t : Fin n ↦ φ (algebraMap (𝓞 K) K (A i t))) := by
      intro j
      let z_j : ArchRealFiber (standardLattice K n).metric w :=
        (u_S (e_rk j) : ArchRealFiber _ w)
      have hz_T : placeFiberMap φ T z_j.val = (b₁ (e_rk j)).val := by
        have hq : HermitianMetric.quotientRealEquiv (standardLattice K n).metric U w
            (placeFiberEquiv φ e.symm (b₁ (e_rk j)).val) = Submodule.Quotient.mk z_j := by
          have h1_raw : iso_Q (b₁ (e_rk j)) = u_S (e_rk j) := by
            change iso_Q (iso_Q.symm (u_S (e_rk j))) = u_S (e_rk j)
            exact iso_Q.apply_symm_apply (u_S (e_rk j))
          have h1 : S.quotientEquivOrthogonal
              (HermitianMetric.quotientRealEquiv (standardLattice K n).metric U w
                (placeFiberEquiv φ e.symm (b₁ (e_rk j)).val)) = u_S (e_rk j) := by
            rw [← ArchRealFiber.linearEquiv_apply (M := F₁.metric) (w := w) (b₁ (e_rk j))]
            simpa only [iso_Q, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
              LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv] using h1_raw
          have h2 : S.quotientEquivOrthogonal (Submodule.Quotient.mk z_j) = u_S (e_rk j) :=
            Submodule.quotientEquivOfIsCompl_apply_mk_right S.isCompl_orthogonal (u_S (e_rk j))
          exact S.quotientEquivOrthogonal.injective (h1.trans h2.symm)
        have hmk : HermitianMetric.quotientRealEquiv (standardLattice K n).metric U w
            (placeFiberMap φ U.mkQ z_j.val) = Submodule.Quotient.mk z_j :=
          quotientRealEquiv_placeFiberMap_mkQ (standardLattice K n).metric U w z_j.val
        have heq_q : placeFiberEquiv φ e.symm (b₁ (e_rk j)).val = placeFiberMap φ U.mkQ z_j.val :=
          (HermitianMetric.quotientRealEquiv (standardLattice K n).metric U w).injective
            (hq.trans hmk.symm)
        have heq_v := congrArg (placeFiberEquiv φ e) heq_q
        rw [placeFiberEquiv_apply_symm] at heq_v
        rw [heq_v, placeFiberEquiv_apply_eq_map, ← LinearMap.comp_apply, ← placeFiberMap_comp]
        congr 1
      have hcoord : M0 i j = placeFiberPi φ (placeFiberMap φ T z_j.val) i := by
        dsimp only [M0]
        rw [hz_T]
        change inner ℝ (isom_m.symm (EuclideanSpace.basisFun (Fin m) ℝ i))
          (ArchRealFiber.of (b₁ (e_rk j)).val) = _
        have h_iso : inner ℝ (isom_m.symm (EuclideanSpace.basisFun (Fin m) ℝ i))
            (ArchRealFiber.of (b₁ (e_rk j)).val) =
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
            (isom_m (ArchRealFiber.of (b₁ (e_rk j)).val)) := by
          rw [← isom_m.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        rw [h_iso, ← (EuclideanSpace.basisFun (Fin m) ℝ).repr_apply_apply,
          EuclideanSpace.basisFun_repr]
        dsimp only [isom_m]
        rw [standardLatticeRealEquiv_apply]
      rw [hcoord]
      have hpi_T : ∀ v : PlaceFiber φ (Fin n → K),
          placeFiberPi φ (placeFiberMap φ T v) i =
            ∑ t : Fin n, φ (algebraMap (𝓞 K) K (A i t)) * placeFiberPi φ v t := fun v ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul a x =>
          rw [placeFiberMap_tmul, placeFiberPi_tmul]
          simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            map_sum, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [placeFiberPi_tmul]; ring
        | add _ _ hx hy =>
          rw [map_add, (placeFiberPi φ).map_add, Pi.add_apply, hx, hy]
          simp_rw [(placeFiberPi φ).map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hpi_T z_j.val, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      dsimp only [u_vec, isom_n]
      rw [standardLatticeRealEquiv_apply]
    simp_rw [Real.norm_eq_abs, sq_abs, hrow]
    have hbes := bessel_orthonormal_le (𝕜 := ℝ) hu_orth
      (WithLp.toLp 2 fun t : Fin n ↦ φ (algebraMap (𝓞 K) K (A i t)))
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le (hbes.trans_eq ?_)
    · rw [Real.norm_eq_abs, sq_abs]
    · rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ‖φ (algebraMap (𝓞 K) K (A i t))‖ ^ 2 = w.1 (algebraMap (𝓞 K) K (A i t)) ^ 2
      rw [← NumberField.InfinitePlace.norm_embedding_of_isReal w.2]
  have hc : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ∃ (b₁ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₁.metric w))
        (b₂ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₂.metric w)),
        ‖(Matrix.of fun i j ↦ inner ℂ (b₂ i) (ArchComplexFiber.of (b₁ j).val)).det‖ ^ 2 ≤
          C w.1 ^ 2 := by
    intro w
    let φ := w.1.embedding
    let S := HermitianMetric.quotientComplexSub (standardLattice K n).metric U w
    let _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ _
    let iso_Q : ArchComplexFiber F₁.metric w ≃ₗᵢ[ℂ] ↥Sᗮ :=
      { toLinearEquiv :=
          ((ArchComplexFiber.linearEquiv F₁.metric w).trans (placeFiberEquiv φ e.symm)).trans
            ((HermitianMetric.quotientComplexEquiv (standardLattice K n).metric U w).trans
              S.quotientEquivOrthogonal.toLinearEquiv)
        norm_map' := fun z ↦ by
          rcases z with ⟨z⟩
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
            norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq]
          dsimp only [F₁, EQ]
          rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner,
            quotient_metric, HermitianMetric.quotient_complexCore_inner]
          simp only [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
            ArchComplexFiber.linearEquiv_apply]
          rfl }
    have hS_rk : Module.finrank ℂ ↥Sᗮ = F₁.rank := by
      rw [← iso_Q.toLinearEquiv.finrank_eq, (ArchComplexFiber.linearEquiv F₁.metric w).finrank_eq,
        (placeFiberPi φ).finrank_eq, Module.finrank_fin_fun, hF₁_rk]
    let u_S : OrthonormalBasis (Fin F₁.rank) ℂ ↥Sᗮ :=
      (stdOrthonormalBasis ℂ ↥Sᗮ).reindex (finCongr hS_rk)
    let b₁ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₁.metric w) :=
      u_S.map iso_Q.symm
    let isom_m := standardLatticeComplexEquiv m w
    let isom_n := standardLatticeComplexEquiv n w
    let b₂_m : OrthonormalBasis (Fin m) ℂ (ArchComplexFiber F₂.metric w) :=
      (EuclideanSpace.basisFun (Fin m) ℂ).map isom_m.symm
    let b₂ : OrthonormalBasis (Fin F₁.rank) ℂ (ArchComplexFiber F₂.metric w) :=
      b₂_m.reindex (finCongr hF₁_rk.symm)
    refine ⟨b₁, b₂, ?_⟩
    let e_rk : Fin m ≃ Fin F₁.rank := finCongr hF₁_rk.symm
    let M0 : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i j ↦ inner ℂ (b₂_m i) (ArchComplexFiber.of (b₁ (e_rk j)).val)
    let M1 : Matrix (Fin F₁.rank) (Fin F₁.rank) ℂ :=
      Matrix.of fun i j ↦ inner ℂ (b₂ i) (ArchComplexFiber.of (b₁ j).val)
    have hM_eq : M1 = Matrix.reindex e_rk e_rk M0 := by
      ext i j; simp [M1, M0, b₂, e_rk]
    change ‖M1.det‖ ^ 2 ≤ C w.1 ^ 2
    rw [hM_eq, Matrix.det_reindex_self]
    have hhad := rCLike_norm_det_sq_le M0
    refine hhad.trans ?_
    have hCsq : C w.1 ^ 2 = ∏ i : Fin m, ∑ t : Fin n, w.1 (algebraMap (𝓞 K) K (A i t)) ^ 2 := by
      change (∏ i : Fin m, Real.sqrt (∑ j : Fin n, w.1 (algebraMap (𝓞 K) K (A i j)) ^ 2)) ^ 2 = _
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hCsq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
    let u_vec : Fin m → EuclideanSpace ℂ (Fin n) :=
      fun j ↦ isom_n (u_S (e_rk j) : ArchComplexFiber _ w)
    have hu_orth : Orthonormal ℂ u_vec :=
      (isom_n.toLinearIsometry.comp (Submodule.subtypeₗᵢ Sᗮ)).orthonormal_comp_iff.mpr
        (u_S.orthonormal.comp e_rk e_rk.injective)
    have hrow : ∀ j : Fin m, M0 i j = star (inner ℂ (u_vec j)
        (WithLp.toLp 2 fun t : Fin n ↦ star (φ (algebraMap (𝓞 K) K (A i t))))) := by
      intro j
      let z_j : ArchComplexFiber (standardLattice K n).metric w :=
        (u_S (e_rk j) : ArchComplexFiber _ w)
      have hz_T : placeFiberMap φ T z_j.val = (b₁ (e_rk j)).val := by
        have hq : HermitianMetric.quotientComplexEquiv (standardLattice K n).metric U w
            (placeFiberEquiv φ e.symm (b₁ (e_rk j)).val) = Submodule.Quotient.mk z_j := by
          have h1_raw : iso_Q (b₁ (e_rk j)) = u_S (e_rk j) := by
            change iso_Q (iso_Q.symm (u_S (e_rk j))) = u_S (e_rk j)
            exact iso_Q.apply_symm_apply (u_S (e_rk j))
          have h1 : S.quotientEquivOrthogonal
              (HermitianMetric.quotientComplexEquiv (standardLattice K n).metric U w
                (placeFiberEquiv φ e.symm (b₁ (e_rk j)).val)) = u_S (e_rk j) := by
            rw [← ArchComplexFiber.linearEquiv_apply (M := F₁.metric) (w := w) (b₁ (e_rk j))]
            simpa only [iso_Q, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
              LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv] using h1_raw
          have h2 : S.quotientEquivOrthogonal (Submodule.Quotient.mk z_j) = u_S (e_rk j) :=
            Submodule.quotientEquivOfIsCompl_apply_mk_right S.isCompl_orthogonal (u_S (e_rk j))
          exact S.quotientEquivOrthogonal.injective (h1.trans h2.symm)
        have hmk : HermitianMetric.quotientComplexEquiv (standardLattice K n).metric U w
            (placeFiberMap φ U.mkQ z_j.val) = Submodule.Quotient.mk z_j :=
          quotientComplexEquiv_placeFiberMap_mkQ (standardLattice K n).metric U w z_j.val
        have heq_q : placeFiberEquiv φ e.symm (b₁ (e_rk j)).val = placeFiberMap φ U.mkQ z_j.val :=
          (HermitianMetric.quotientComplexEquiv (standardLattice K n).metric U w).injective
            (hq.trans hmk.symm)
        have heq_v := congrArg (placeFiberEquiv φ e) heq_q
        rw [placeFiberEquiv_apply_symm] at heq_v
        rw [heq_v, placeFiberEquiv_apply_eq_map, ← LinearMap.comp_apply, ← placeFiberMap_comp]
        congr 1
      have hcoord : M0 i j = placeFiberPi φ (placeFiberMap φ T z_j.val) i := by
        dsimp only [M0]
        rw [hz_T]
        change inner ℂ (isom_m.symm (EuclideanSpace.basisFun (Fin m) ℂ i))
          (ArchComplexFiber.of (b₁ (e_rk j)).val) = _
        have h_iso : inner ℂ (isom_m.symm (EuclideanSpace.basisFun (Fin m) ℂ i))
            (ArchComplexFiber.of (b₁ (e_rk j)).val) =
          inner ℂ (EuclideanSpace.basisFun (Fin m) ℂ i)
            (isom_m (ArchComplexFiber.of (b₁ (e_rk j)).val)) := by
          rw [← isom_m.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        rw [h_iso, ← (EuclideanSpace.basisFun (Fin m) ℂ).repr_apply_apply,
          EuclideanSpace.basisFun_repr]
        dsimp only [isom_m]
        rw [standardLatticeComplexEquiv_apply]
      rw [hcoord]
      have hpi_T : ∀ v : PlaceFiber φ (Fin n → K),
          placeFiberPi φ (placeFiberMap φ T v) i =
            ∑ t : Fin n, φ (algebraMap (𝓞 K) K (A i t)) * placeFiberPi φ v t := fun v ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul a x =>
          rw [placeFiberMap_tmul, placeFiberPi_tmul]
          simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            map_sum, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [placeFiberPi_tmul]; ring
        | add x y hx hy =>
          rw [map_add, (placeFiberPi φ).map_add, Pi.add_apply, hx, hy]
          simp_rw [(placeFiberPi φ).map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hpi_T z_j.val, PiLp.inner_apply, star_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.star_def, starRingEnd_apply, star_mul', star_star]
      dsimp only [u_vec, isom_n]
      rw [standardLatticeComplexEquiv_apply, ← RCLike.star_def, star_star, mul_comm]
    have hnorm_row : ∀ j : Fin m, ‖M0 i j‖ = ‖inner ℂ (u_vec j)
        (WithLp.toLp 2 fun t : Fin n ↦ star (φ (algebraMap (𝓞 K) K (A i t))))‖ := fun j ↦ by
      rw [hrow j, norm_star]
    simp_rw [hnorm_row]
    have hbes := bessel_orthonormal_le (𝕜 := ℂ) hu_orth
      (WithLp.toLp 2 fun t : Fin n ↦ star (φ (algebraMap (𝓞 K) K (A i t))))
    refine hbes.trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [norm_star, NumberField.InfinitePlace.norm_embedding_eq]
  have hcov_F2 := covolume_le_prod_of_fiber_bases (F₁ := F₁) (F₂ := F₂) rfl C hC hr hc
  have hprod_swap : ∏ w : InfinitePlace K, C w ^ w.mult =
      ∏ i : Fin m, ∏ w : InfinitePlace K,
        Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult := by
    have hCpow : ∀ w : InfinitePlace K, C w ^ w.mult =
        ∏ i : Fin m, Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult :=
      fun w ↦ (Finset.prod_pow _ _ _).symm
    simp_rw [hCpow]
    exact Finset.prod_comm
  rw [hprod_swap, show F₂.covolume = Real.sqrt |(NumberField.discr K : ℝ)| ^ m from
    covolume_standardLattice K m] at hcov_F2
  have hΔ_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hmn : m ≤ n := by
    have hfin := Submodule.finrank_quotient_add_finrank U
    have he_rk : Module.finrank K ((Fin n → K) ⧸ U) = m := by
      rw [e.finrank_eq, Module.finrank_fin_fun]
    rw [Module.finrank_fin_fun] at hfin
    omega
  have hcov_exact : ((standardLattice K n).subspace U).covolume *
      ((standardLattice K n).quotient U).covolume = Real.sqrt |(NumberField.discr K : ℝ)| ^ n := by
    rw [← covolume_exact (standardLattice K n) U, covolume_standardLattice K n]
  have hle_mul : ((standardLattice K n).subspace U).covolume *
      Real.sqrt |(NumberField.discr K : ℝ)| ^ m ≤
      (∏ i : Fin m, ∏ w : InfinitePlace K,
        Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult) *
      Real.sqrt |(NumberField.discr K : ℝ)| ^ n := by
    calc ((standardLattice K n).subspace U).covolume * Real.sqrt |(NumberField.discr K : ℝ)| ^ m
        ≤ ((standardLattice K n).subspace U).covolume *
            ((∏ i : Fin m, ∏ w : InfinitePlace K,
              Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult) *
            F₁.covolume) :=
          mul_le_mul_of_nonneg_left hcov_F2 ((standardLattice K n).subspace U).covolume_pos.le
      _ ≤ ((standardLattice K n).subspace U).covolume *
            ((∏ i : Fin m, ∏ w : InfinitePlace K,
              Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult) *
            ((standardLattice K n).quotient U).covolume) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hF₁_le_EQ.trans (covolume_comapEquiv ((standardLattice K n).quotient U) e.symm).le)
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
              pow_nonneg (Real.sqrt_nonneg _) _))
            ((standardLattice K n).subspace U).covolume_pos.le
      _ = (∏ i : Fin m, ∏ w : InfinitePlace K,
              Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult) *
            (((standardLattice K n).subspace U).covolume *
              ((standardLattice K n).quotient U).covolume) := by ring
      _ = _ := by rw [hcov_exact]
  have hpow : Real.sqrt |(NumberField.discr K : ℝ)| ^ n =
      Real.sqrt |(NumberField.discr K : ℝ)| ^ (n - m) *
        Real.sqrt |(NumberField.discr K : ℝ)| ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [hpow, ← mul_assoc, mul_comm (∏ i, _) _] at hle_mul
  exact le_of_mul_le_mul_right hle_mul (pow_pos hΔ_pos m)

/-- **Bombieri–Vaaler Kernel Covolume Bound (General Matrix)**: for any matrix
`A : Matrix (Fin m) (Fin n) (𝓞 K)` with kernel
`U = LinearMap.ker (A.map (algebraMap (𝓞 K) K)).mulVecLin`,
$\mathrm{covol}(\overline{\mathcal{O}}_K^{\oplus n} \cap U) \le
\lvert \Delta_K \rvert^{\dim_K(U)/2} \prod_{i=1}^m \max\!\left(1,\, \prod_{w \mid \infty}
\left(\sum_{j=1}^n \lvert A_{i,j} \rvert_w^2\right)^{n_w/2}\right)$. -/
theorem covolume_subspace_ker_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝓞 K)) :
    ((standardLattice K n).subspace
      (LinearMap.ker (A.map (algebraMap (𝓞 K) K)).mulVecLin)).covolume ≤
      Real.sqrt |(NumberField.discr K : ℝ)| ^
        Module.finrank K (LinearMap.ker (A.map (algebraMap (𝓞 K) K)).mulVecLin) *
        ∏ i : Fin m, max 1 (∏ w : InfinitePlace K,
          Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult) := by
  classical
  let T : (Fin n → K) →ₗ[K] (Fin m → K) := (A.map (algebraMap (𝓞 K) K)).mulVecLin
  let U : Submodule K (Fin n → K) := LinearMap.ker T
  let f : Fin m → Module.Dual K (Fin n → K) := fun i ↦ (LinearMap.proj i).comp T
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range f)
  have hb_fin : b.Finite := hb_li.finite
  let s : Finset (Module.Dual K (Fin n → K)) := hb_fin.toFinset
  let r : ℕ := s.card
  let e_s : Fin r ≃ s := s.equivFin.symm
  have hmem_range : ∀ t : Fin r, ∃ i : Fin m, f i = (e_s t).1 := fun t ↦
    hb_sub (hb_fin.mem_toFinset.mp (e_s t).2)
  choose rows hrows using hmem_range
  have hrows_inj : Function.Injective rows := fun t₁ t₂ h ↦ by
    have heq : (e_s t₁).1 = (e_s t₂).1 := by rw [← hrows t₁, ← hrows t₂, h]
    exact e_s.injective (Subtype.ext heq)
  let A_sub : Matrix (Fin r) (Fin n) (𝓞 K) := fun t j ↦ A (rows t) j
  let T_sub : (Fin n → K) →ₗ[K] (Fin r → K) := (A_sub.map (algebraMap (𝓞 K) K)).mulVecLin
  have hsub_surj : Function.Surjective T_sub := by
    by_contra hns
    have hlt : LinearMap.range T_sub < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hns (LinearMap.range_eq_top.mp htop)
    obtain ⟨φ, hφ0, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range T_sub) hlt
    have hsum_zero : ∑ t : Fin r, φ (Pi.single t 1) • (e_s t).1 = 0 := by
      apply LinearMap.ext; intro x
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      simp_rw [LinearMap.smul_apply, smul_eq_mul]
      rw [← hφ_ker (LinearMap.mem_range_self T_sub x)]
      have hTx : T_sub x = ∑ t : Fin r, T_sub x t • Pi.single t (1 : K) := by
        ext t'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hTx, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm (φ _), ← hrows t]
      rfl
    have hli_es : LinearIndependent K (fun t : Fin r ↦ (e_s t).1) :=
      hb_li.comp (fun t ↦ ⟨(e_s t).1, hb_fin.mem_toFinset.mp (e_s t).2⟩) fun t₁ t₂ h ↦ by
        exact e_s.injective (Subtype.ext (congrArg (fun z : b ↦ (z : Module.Dual K (Fin n → K))) h))
    have hcoeff := Fintype.linearIndependent_iff.mp hli_es (fun t ↦ φ (Pi.single t 1)) hsum_zero
    apply hφ0
    apply LinearMap.ext; intro y
    have hy : y = ∑ t : Fin r, y t • Pi.single t (1 : K) := by
      ext t'; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [map_smul, hcoeff t, smul_zero]
  have hker_eq : LinearMap.ker T_sub = U := by
    ext x
    simp only [LinearMap.mem_ker, U]
    constructor
    · intro hx
      have hb_x : ∀ g ∈ b, g x = 0 := fun g hg ↦ by
        obtain ⟨t, ht⟩ := e_s.surjective ⟨g, hb_fin.mem_toFinset.mpr hg⟩
        have hgt : g = f (rows t) := by
          rw [hrows t]
          exact congrArg Subtype.val ht.symm
        rw [hgt]
        have hx_t : T_sub x t = 0 := congrFun hx t
        simpa [T_sub, A_sub, T, f, Matrix.mulVec, dotProduct, Matrix.map] using hx_t
      have hspan_x : ∀ g ∈ Submodule.span K b, g x = 0 := fun g hg ↦ by
        induction hg using Submodule.span_induction with
        | mem g hg => exact hb_x g hg
        | zero => rfl
        | add _ _ _ _ ha hb => simp [ha, hb]
        | smul _ _ _ ha => simp [ha]
      ext i
      exact hspan_x (f i) (hb_span.symm ▸ Submodule.subset_span (Set.mem_range_self i))
    · intro hx
      ext t
      have hx_r : T x (rows t) = 0 := congrFun hx (rows t)
      simpa [T_sub, A_sub, T, Matrix.mulVec, dotProduct, Matrix.map] using hx_r
  have hfin_U : Module.finrank K U = n - r := by
    have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker T_sub)
    have hq : Module.finrank K ((Fin n → K) ⧸ LinearMap.ker T_sub) = r := by
      rw [(T_sub.quotKerEquivOfSurjective hsub_surj).finrank_eq, Module.finrank_fin_fun]
    rw [Module.finrank_fin_fun, hq, hker_eq] at hadd
    omega
  have hbound := covolume_subspace_ker_le_of_surjective A_sub hsub_surj
  rw [hker_eq, ← hfin_U] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _))
  let g : Fin m → ℝ := fun i ↦
    ∏ w : InfinitePlace K, Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult
  have hg_nn : ∀ i, 0 ≤ g i := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _
  calc ∏ t : Fin r, g (rows t)
      = ∏ i ∈ Finset.univ.image rows, g i := (Finset.prod_image fun _ _ _ _ h ↦ hrows_inj h).symm
    _ ≤ ∏ i ∈ Finset.univ.image rows, max 1 (g i) :=
        Finset.prod_le_prod₀ (fun i _ ↦ hg_nn i) fun i _ ↦ le_max_right 1 (g i)
    _ ≤ ∏ i : Fin m, max 1 (g i) := by
        have hsub : Finset.univ.image rows ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
        rw [← Finset.prod_sdiff hsub]
        refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one
          (le_max_left 1 _)) ?_
        exact Finset.prod_induction _ (fun x ↦ 1 ≤ x)
          (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun _ _ ↦ le_max_left 1 _

/-- **Bombieri–Vaaler Kernel Siegel Lemma (Surjective Matrix)**: if
`A : Matrix (Fin m) (Fin n) (𝓞 K)` has `m < n` and surjective `K`-linear map
`T = (A.map (algebraMap (𝓞 K) K)).mulVecLin`, there exist `n - m` `K`-linearly independent
vectors `v t ∈ (𝓞 K)^n` in `ker T` satisfying
$\prod_{t=1}^{n-m} \left(\max_{w \mid \infty} \lVert v_t \rVert_w\right)^{[K:\mathbb{Q}]} \le
\frac{2^{[K:\mathbb{Q}](n-m)}}{\mathrm{polydiscVolumeFactor}(K, n-m)}
\lvert \Delta_K \rvert^{(n-m)/2}
\prod_{i=1}^m \prod_{w \mid \infty}
\left(\sum_{j=1}^n \lvert A_{i,j} \rvert_w^2\right)^{n_w / 2}$. -/
theorem exists_linearIndependent_ker_matrix_le_of_surjective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (𝓞 K)) (hm : m < n)
    (hsurj : Function.Surjective (A.map (algebraMap (𝓞 K) K)).mulVecLin) :
    ∃ v : Fin (n - m) → (Fin n → K),
      LinearIndependent K v ∧
      (∀ t j, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = v t j) ∧
      (∀ t, (A.map (algebraMap (𝓞 K) K)).mulVec (v t) = 0) ∧
      ∏ t : Fin (n - m),
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace K ↦ Real.sqrt (∑ j : Fin n, w (v t j) ^ 2))) ^
          Module.finrank ℚ K ≤
        2 ^ (Module.finrank ℚ K * (n - m)) / polydiscVolumeFactor K (n - m) *
          (Real.sqrt |(NumberField.discr K : ℝ)| ^ (n - m) *
            ∏ i : Fin m, ∏ w : InfinitePlace K,
              Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult) := by
  classical
  let T : (Fin n → K) →ₗ[K] (Fin m → K) := (A.map (algebraMap (𝓞 K) K)).mulVecLin
  let U : Submodule K (Fin n → K) := LinearMap.ker T
  let E : HermitianLattice K U := (standardLattice K n).subspace U
  have hfin_U : E.rank = n - m := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    have hq : Module.finrank K ((Fin n → K) ⧸ U) = m := by
      rw [(T.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_fin_fun]
    rw [rank_def, Module.finrank_fin_fun] at *
    omega
  have hrk : 0 < E.rank := by rw [hfin_U]; omega
  obtain ⟨u, hu_li, hu_bd⟩ := E.exists_linearIndependent_smallSections_prod_supNorm_le hrk
  let e_rk : Fin (n - m) ≃ Fin E.rank := finCongr hfin_U.symm
  let v : Fin (n - m) → (Fin n → K) := fun t ↦ ((u (e_rk t) : U) : Fin n → K)
  refine ⟨v, (LinearMap.linearIndependent_iff U.subtype U.ker_subtype).mpr
    (hu_li.comp e_rk e_rk.injective), fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have hmem := (u (e_rk t)).2
    rw [mem_subspace_lattice, mem_standardLattice_lattice] at hmem
    exact hmem
  · exact (u (e_rk t) : U).2
  · have hV_pos : 0 < polydiscVolumeFactor K (n - m) := polydiscVolumeFactor_pos K (n - m)
    have hE_cov : E.covolume ≤ Real.sqrt |(NumberField.discr K : ℝ)| ^ (n - m) *
        ∏ i : Fin m, ∏ w : InfinitePlace K,
          Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult :=
      covolume_subspace_ker_le_of_surjective A hsurj
    have hprod_eq :
        ∏ t : Fin (n - m),
          (Finset.univ.sup' Finset.univ_nonempty
            (fun w : InfinitePlace K ↦ Real.sqrt (∑ j : Fin n, w (v t j) ^ 2))) ^
            Module.finrank ℚ K =
        ∏ k : Fin E.rank,
          (Finset.univ.sup' Finset.univ_nonempty
            (fun w : InfinitePlace K ↦ E.placeNorm w (u k : U))) ^ Module.finrank ℚ K := by
      refine Fintype.prod_equiv e_rk _ _ fun t ↦ ?_
      congr 1
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun w _ ↦ ?_
      rw [placeNorm_subspace, ← Real.sqrt_sq (placeNorm_nonneg _ w _),
        placeNorm_standardLattice_sq]
    rw [hprod_eq]
    refine hu_bd.trans ?_
    rw [hfin_U]
    exact mul_le_mul_of_nonneg_left hE_cov (div_nonneg (pow_nonneg zero_le_two _) hV_pos.le)

/-- **Bombieri–Vaaler Kernel Siegel Lemma (General Matrix)**: for any matrix
`A : Matrix (Fin m) (Fin n) (𝓞 K)` with `m < n` and kernel
`U = LinearMap.ker (A.map (algebraMap (𝓞 K) K)).mulVecLin`, there exist `k = dim_K(U)`
`K`-linearly independent vectors `v t ∈ (𝓞 K)^n` in `ker A` satisfying
$\prod_{t=1}^k \left(\max_{w \mid \infty} \lVert v_t \rVert_w\right)^{[K:\mathbb{Q}]} \le
\frac{2^{[K:\mathbb{Q}] k}}{\mathrm{polydiscVolumeFactor}(K, k)} \lvert \Delta_K \rvert^{k / 2}
\prod_{i=1}^m \max\!\left(1,\, \prod_{w \mid \infty} \left(\sum_{j=1}^n \lvert A_{i,j} \rvert_w^2
\right)^{n_w / 2}\right)$. -/
theorem exists_linearIndependent_ker_matrix_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝓞 K))
    (hm : m < n) :
    let U := LinearMap.ker (A.map (algebraMap (𝓞 K) K)).mulVecLin
    let k := Module.finrank K U
    ∃ v : Fin k → (Fin n → K),
      LinearIndependent K v ∧
      (∀ t j, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = v t j) ∧
      (∀ t, (A.map (algebraMap (𝓞 K) K)).mulVec (v t) = 0) ∧
      ∏ t : Fin k,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace K ↦ Real.sqrt (∑ j : Fin n, w (v t j) ^ 2))) ^
          Module.finrank ℚ K ≤
        2 ^ (Module.finrank ℚ K * k) / polydiscVolumeFactor K k *
          (Real.sqrt |(NumberField.discr K : ℝ)| ^ k *
            ∏ i : Fin m, max 1 (∏ w : InfinitePlace K,
              Real.sqrt (∑ j : Fin n, w (algebraMap (𝓞 K) K (A i j)) ^ 2) ^ w.mult)) := by
  classical
  let T : (Fin n → K) →ₗ[K] (Fin m → K) := (A.map (algebraMap (𝓞 K) K)).mulVecLin
  let U : Submodule K (Fin n → K) := LinearMap.ker T
  let E : HermitianLattice K U := (standardLattice K n).subspace U
  have hE_rk : E.rank = Module.finrank K U := rank_def E
  have hrk : 0 < E.rank := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    have h1 := (T.quotKerEquivRange).finrank_eq
    have h2 := Submodule.finrank_le (LinearMap.range T)
    rw [Module.finrank_fin_fun] at h2
    have hq_le : Module.finrank K ((Fin n → K) ⧸ U) ≤ m := by
      change Module.finrank K ((Fin n → K) ⧸ LinearMap.ker T) ≤ m
      rw [h1]
      exact h2
    rw [rank_def, Module.finrank_fin_fun] at *
    omega
  obtain ⟨u, hu_li, hu_bd⟩ := E.exists_linearIndependent_smallSections_prod_supNorm_le hrk
  let e_rk : Fin (Module.finrank K U) ≃ Fin E.rank := finCongr hE_rk.symm
  let v : Fin (Module.finrank K U) → (Fin n → K) := fun t ↦ ((u (e_rk t) : U) : Fin n → K)
  refine ⟨v, (LinearMap.linearIndependent_iff U.subtype U.ker_subtype).mpr
    (hu_li.comp e_rk e_rk.injective), fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have hmem := (u (e_rk t)).2
    rw [mem_subspace_lattice, mem_standardLattice_lattice] at hmem
    exact hmem
  · exact (u (e_rk t) : U).2
  · have hV_pos : 0 < polydiscVolumeFactor K (Module.finrank K U) :=
      polydiscVolumeFactor_pos K (Module.finrank K U)
    have hE_cov := covolume_subspace_ker_le A
    have hprod_eq :
        ∏ t : Fin (Module.finrank K U),
          (Finset.univ.sup' Finset.univ_nonempty
            (fun w : InfinitePlace K ↦ Real.sqrt (∑ j : Fin n, w (v t j) ^ 2))) ^
            Module.finrank ℚ K =
        ∏ l : Fin E.rank,
          (Finset.univ.sup' Finset.univ_nonempty
            (fun w : InfinitePlace K ↦ E.placeNorm w (u l : U))) ^ Module.finrank ℚ K := by
      refine Fintype.prod_equiv e_rk _ _ fun t ↦ ?_
      congr 1
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun w _ ↦ ?_
      rw [placeNorm_subspace, ← Real.sqrt_sq (placeNorm_nonneg _ w _),
        placeNorm_standardLattice_sq]
    rw [hprod_eq]
    refine hu_bd.trans ?_
    rw [hE_rk]
    exact mul_le_mul_of_nonneg_left hE_cov (div_nonneg (pow_nonneg zero_le_two _) hV_pos.le)

end KernelSiegel

section Witness

/-- Non-degeneracy witness for `KernelSiegelBounds`: `standardLattice ℚ 2` restricted to
`ker ![1, 1]` yields a nonzero integral solution with bounded norm and kernel covolume `≤ √2`. -/
private theorem exists_nondegenerate_kernel_siegel_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) (𝓞 ℚ)) (v : Fin 1 → (Fin 2 → ℚ)),
      Function.Surjective (A.map (algebraMap (𝓞 ℚ) ℚ)).mulVecLin ∧
      LinearIndependent ℚ v ∧
      (∀ j, ∃ a : 𝓞 ℚ, algebraMap (𝓞 ℚ) ℚ a = v 0 j) ∧
      (A.map (algebraMap (𝓞 ℚ) ℚ)).mulVec (v 0) = 0 ∧
      ((standardLattice ℚ 2).subspace
        (LinearMap.ker (A.map (algebraMap (𝓞 ℚ) ℚ)).mulVecLin)).covolume ≤ Real.sqrt 2 := by
  classical
  let A : Matrix (Fin 1) (Fin 2) (𝓞 ℚ) := ![![1, 1]]
  have hsurj : Function.Surjective (A.map (algebraMap (𝓞 ℚ) ℚ)).mulVecLin := fun y ↦ by
    refine ⟨![y 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct, Matrix.map]
  obtain ⟨v, hv_li, hv_int, hv_ker, _⟩ :=
    exists_linearIndependent_ker_matrix_le_of_surjective A (by omega : 1 < 2) hsurj
  have hcov := covolume_subspace_ker_le_of_surjective A hsurj
  refine ⟨A, v, hsurj, hv_li, hv_int 0, hv_ker 0, hcov.trans_eq ?_⟩
  have hdiscr : |(NumberField.discr ℚ : ℝ)| = 1 := by
    rw [NumberField.discr_rat]; norm_num
  have hsum : ∑ w : InfinitePlace ℚ, w.mult = 1 := by
    rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
  have hge1 : ∀ w : InfinitePlace ℚ, 1 ≤ w.mult := fun w ↦ by
    by_cases hw : w.IsReal
    · rw [InfinitePlace.mult_isReal ⟨w, hw⟩]
    · rw [InfinitePlace.mult_isComplex ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩]; omega
  have hcard_le : Fintype.card (InfinitePlace ℚ) ≤ 1 := by
    calc Fintype.card (InfinitePlace ℚ)
        = ∑ _ : InfinitePlace ℚ, 1 := by simp
      _ ≤ ∑ w : InfinitePlace ℚ, w.mult := Finset.sum_le_sum fun w _ ↦ hge1 w
      _ = 1 := hsum
  have hcard : Fintype.card (InfinitePlace ℚ) = 1 := le_antisymm hcard_le Fintype.card_pos
  have hmult : ∀ w : InfinitePlace ℚ, w.mult = 1 := fun w ↦ by
    have h1 := Finset.single_le_sum (fun u _ ↦ Nat.zero_le u.mult) (Finset.mem_univ w)
    have h2 := hge1 w
    omega
  rw [hdiscr, Real.sqrt_one, one_pow, one_mul, Fin.prod_univ_one]
  calc ∏ w : InfinitePlace ℚ,
        Real.sqrt (∑ j : Fin 2, w (algebraMap (𝓞 ℚ) ℚ (A 0 j)) ^ 2) ^ w.mult
      = ∏ _ : InfinitePlace ℚ, Real.sqrt 2 := by
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [hmult w, pow_one, Fin.sum_univ_two]
          simp [A]
          norm_num
    _ = Real.sqrt 2 := by
          rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]

end Witness

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
