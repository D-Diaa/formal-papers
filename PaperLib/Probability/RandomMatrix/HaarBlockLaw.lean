/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.HaarBlockProjection
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Constructions
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Integral
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Probability.Distributions.Wishart.Nonsingular
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Jiang's Marginal Block Density Law for Haar Orthogonal and Stiefel Matrices

In Lean with standard axioms, this module proves Jiang's marginal block density theorem for
`m × k` submatrices (`m + k ≤ N`) of `N × N` Haar-distributed real orthogonal matrices
(`MeasureTheory.orthogonalHaarProbMeasure N`) and `m × N` row-orthonormal Stiefel Haar matrices
(`Matrix.stiefelRowHaarProb m N hm`), via Gaussian polar projection `G ↦ (CFC.sqrt (G * Gᵀ))⁻¹ * G`,
Wishart marginalization, and affine rescaling.

## Main declarations

- `TauCeti.Probability.map_leftColsBlock_stiefelRowHaarProb`: pushing
  `Matrix.stiefelRowHaarProb m N hm` forward under `Matrix.leftColsBlock k hk` yields
  `volume.withDensity (TauCeti.Probability.haarBlockPDF N m k)`.
- `TauCeti.Probability.map_upperLeftBlock_orthogonalHaarProb`: pushing
  `MeasureTheory.orthogonalHaarProbMeasure N` forward under
  `fun g => Matrix.upperLeftBlock m k hm hk g.1` yields
  `volume.withDensity (TauCeti.Probability.haarBlockPDF N m k)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder

namespace TauCeti.Probability

private abbrev SymMat (m : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)

private lemma measurable_matrix_transpose_real (m n : ℕ) :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    Matrix.measurable_apply (i := j) (j := i)

private lemma measurable_matrix_mul_real {X ι κ τ : Type*} [MeasurableSpace X] [Fintype κ]
    {f : X → Matrix ι κ ℝ} {g : X → Matrix κ τ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x :=
  Measurable.of_eval_matrix _ fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (hf.eval_matrix (i := i) (j := k)).mul (hg.eval_matrix (i := k) (j := j))

private lemma measurable_matrix_transpose_comp {X ι κ : Type*} [MeasurableSpace X]
    {f : X → Matrix ι κ ℝ} (hf : Measurable f) : Measurable fun x => (f x)ᵀ :=
  Measurable.of_eval_matrix _ fun i j => hf.eval_matrix (i := j) (j := i)

private lemma measurable_matrix_add_comp {X ι κ : Type*} [MeasurableSpace X]
    {f g : X → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x + g x :=
  Measurable.of_eval_matrix _ fun i j =>
    (hf.eval_matrix (i := i) (j := j)).add (hg.eval_matrix (i := i) (j := j))

private lemma measurable_matrix_sub_comp {X ι κ : Type*} [MeasurableSpace X]
    {f g : X → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x - g x :=
  Measurable.of_eval_matrix _ fun i j =>
    (hf.eval_matrix (i := i) (j := j)).sub (hg.eval_matrix (i := i) (j := j))

private lemma measurable_matrix_det_comp {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [DecidableEq ι] {f : X → Matrix ι ι ℝ} (hf : Measurable f) : Measurable fun x => (f x).det :=
  (Continuous.matrix_det continuous_id).measurable.comp hf

private lemma measurable_matrix_trace_comp {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {f : X → Matrix ι ι ℝ} (hf : Measurable f) : Measurable fun x => (f x).trace :=
  Finset.measurable_sum _ fun i _ => hf.eval_matrix (i := i) (j := i)

private lemma measurable_cfcSqrt (m : ℕ) :
    Measurable (CFC.sqrt : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  classical
  have hpiece : (CFC.sqrt : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) =
      {A : Matrix (Fin m) (Fin m) ℝ | A.PosSemidef}.piecewise (cfc Real.sqrt) 0 := by
    ext1 A; by_cases hA : A.PosSemidef
    · have hA' : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
      rw [Set.piecewise_eq_of_mem _ _ _ hA, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA']
      congr 1; ext x; rcases le_or_gt 0 x with hx | hx
      · simp [Real.coe_toNNReal x hx]
      · simp [Real.toNNReal_of_nonpos hx.le, Real.sqrt_eq_zero_of_nonpos hx.le]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hA,
        CFC.sqrt_of_not_nonneg (fun h => hA (Matrix.nonneg_iff_posSemidef.mp h))]; rfl
  rw [hpiece]
  have hclosed : IsClosed {A : Matrix (Fin m) (Fin m) ℝ | A.PosSemidef} := by
    have heq : {A : Matrix (Fin m) (Fin m) ℝ | A.PosSemidef} =
        {A | (0 : Matrix (Fin m) (Fin m) ℝ) ≤ A} := by
      ext A; exact Matrix.nonneg_iff_posSemidef.symm
    rw [heq]; exact isClosed_le continuous_const continuous_id
  exact ((TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono
    (fun _ hA => Matrix.PosSemidef.isHermitian hA)).measurable_piecewise
    continuousOn_const hclosed.measurableSet

private lemma cfcSqrt_props {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A ∧ CFC.sqrt A * CFC.sqrt A = A ∧ 0 < (CFC.sqrt A).det ∧
      (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 ∧ CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 := by
  set L := CFC.sqrt A
  have hL_psd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hL_symm : Lᵀ = L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hL_psd.isHermitian.eq
  have hLL : L * L = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet_sq : L.det ^ 2 = A.det := by rw [sq, ← Matrix.det_mul, hLL]
  have hdet_ne : L.det ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hdet_sq; exact hA.det_pos.ne hdet_sq
  exact ⟨hL_symm, hLL, lt_of_le_of_ne hL_psd.det_nonneg hdet_ne.symm,
    Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hdet_ne),
    Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hdet_ne)⟩

private def gaussPolar {m N : ℕ} (G : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin N) ℝ :=
  (CFC.sqrt (G * Gᵀ))⁻¹ * G

private lemma measurable_gaussPolar (m N : ℕ) : Measurable (gaussPolar (m := m) (N := N)) :=
  measurable_matrix_mul_real (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
    (measurable_matrix_mul_real measurable_id (measurable_matrix_transpose_comp measurable_id))))
    measurable_id

private lemma gaussPolar_mul_orthogonal {m N : ℕ} (G : Matrix (Fin m) (Fin N) ℝ)
    (Q : Matrix.orthogonalGroup (Fin N) ℝ) :
    gaussPolar (G * (Q : Matrix (Fin N) (Fin N) ℝ)) =
      gaussPolar G * (Q : Matrix (Fin N) (Fin N) ℝ) := by
  have hQQ : (Q : Matrix (Fin N) (Fin N) ℝ) * (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp Q.2)
  have hgram : (G * (Q : Matrix (Fin N) (Fin N) ℝ)) *
      (G * (Q : Matrix (Fin N) (Fin N) ℝ))ᵀ = G * Gᵀ := by
    calc (G * (Q : Matrix (Fin N) (Fin N) ℝ)) * (G * (Q : Matrix (Fin N) (Fin N) ℝ))ᵀ
        = G * ((Q : Matrix (Fin N) (Fin N) ℝ) * (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ) * Gᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G * Gᵀ := by rw [hQQ, Matrix.mul_one]
  simp only [gaussPolar, hgram, Matrix.mul_assoc]

private lemma gaussPolar_mul_transpose_self {m N : ℕ} {G : Matrix (Fin m) (Fin N) ℝ}
    (hG : (G * Gᵀ).PosDef) : gaussPolar G * (gaussPolar G)ᵀ = 1 := by
  obtain ⟨hL_symm, hLL, _, hinv_mul, hmul_inv⟩ := cfcSqrt_props hG
  set L := CFC.sqrt (G * Gᵀ)
  have hLinv_symm : (L⁻¹)ᵀ = L⁻¹ := by rw [Matrix.transpose_nonsing_inv, hL_symm]
  change (L⁻¹ * G) * (L⁻¹ * G)ᵀ = 1
  calc (L⁻¹ * G) * (L⁻¹ * G)ᵀ
      = L⁻¹ * (G * Gᵀ) * L⁻¹ := by simp [Matrix.transpose_mul, hLinv_symm, Matrix.mul_assoc]
    _ = (L⁻¹ * L) * (L * L⁻¹) := by rw [← hLL]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one]

private lemma map_gaussPolar_stdGaussianMatrix {m N : ℕ} (hm : m ≤ N) :
    (stdGaussianMatrix m N).map (gaussPolar (m := m) (N := N)) =
      Matrix.stiefelRowHaarProb m N hm := by
  set μ := (stdGaussianMatrix m N).map (gaussPolar (m := m) (N := N))
  set ν := Matrix.stiefelRowHaarProb m N hm
  set σ := MeasureTheory.orthogonalHaarProbMeasure N
  have hμ_orth : ∀ᵐ V ∂μ, V * Vᵀ = 1 := by
    have hclosed : MeasurableSet {V : Matrix (Fin m) (Fin N) ℝ | V * Vᵀ = 1} :=
      (isClosed_eq (continuous_id.matrix_mul (Continuous.matrix_transpose continuous_id))
        continuous_const).measurableSet
    exact (ae_map_iff (measurable_gaussPolar m N).aemeasurable hclosed).mpr
      ((ae_posDef_mul_transpose_stdGaussianMatrix hm).mono fun _ hG =>
        gaussPolar_mul_transpose_self hG)
  have hμ_right : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      μ.map (fun V => V * (Q : Matrix (Fin N) (Fin N) ℝ)) = μ := fun Q => by
    have hQQ : (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Q : Matrix (Fin N) (Fin N) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff'.mp Q.2)
    have hmp := measurePreserving_mul_right_stdGaussianMatrix (m := m) hQQ
    have hcomm : (fun V : Matrix (Fin m) (Fin N) ℝ => V * (Q : Matrix (Fin N) (Fin N) ℝ)) ∘
        gaussPolar = gaussPolar ∘ fun G => G * (Q : Matrix (Fin N) (Fin N) ℝ) :=
      funext fun G => (gaussPolar_mul_orthogonal G Q).symm
    rw [Measure.map_map (by fun_prop) (measurable_gaussPolar m N), hcomm,
      ← Measure.map_map (measurable_gaussPolar m N) hmp.measurable, hmp.map_eq]
  let E : Matrix (Fin m) (Fin N) ℝ :=
    (1 : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id
  have hE_mul : ∀ Q : Matrix (Fin N) (Fin N) ℝ,
      E * Q = Q.submatrix (Fin.castLE hm) id := fun Q => by
    ext i j; simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hν_eq : ν = σ.map (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
      E * (g : Matrix (Fin N) (Fin N) ℝ)) := by
    have hcomp : (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        E * (g : Matrix (Fin N) (Fin N) ℝ)) =
        fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
          (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id :=
      funext fun g => hE_mul g.1
    rw [hcomp, ← Matrix.stiefelRowHaarProb_def]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hact_meas : Measurable (fun p : Matrix (Fin m) (Fin N) ℝ ×
      Matrix.orthogonalGroup (Fin N) ℝ => f (p.1 * (p.2 : Matrix (Fin N) (Fin N) ℝ))) :=
    hf.comp (measurable_matrix_mul_real measurable_fst (measurable_subtype_coe.comp measurable_snd))
  have h1 : ∫⁻ V, f V ∂μ = ∫⁻ Q, (∫⁻ V, f (V * (Q : Matrix (Fin N) (Fin N) ℝ)) ∂μ) ∂σ := by
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        ∫⁻ V, f (V * (Q : Matrix (Fin N) (Fin N) ℝ)) ∂μ = ∫⁻ V, f V ∂μ := fun Q => by
      rw [← lintegral_map hf (by fun_prop), hμ_right Q]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have h3 : ∀ᵐ V ∂μ, (∫⁻ Q, f (V * (Q : Matrix (Fin N) (Fin N) ℝ)) ∂σ) = ∫⁻ W, f W ∂ν := by
    filter_upwards [hμ_orth] with V hV
    obtain ⟨Q₀, hQ₀, hQ₀_sub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq V
      (Fin.castLE_injective hm) (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV)
    let g₀ : Matrix.orthogonalGroup (Fin N) ℝ := ⟨Q₀, (Matrix.mem_unitaryGroup_iff).mpr hQ₀⟩
    have hVg₀ : V = E * (g₀ : Matrix (Fin N) (Fin N) ℝ) := by rw [hE_mul]; exact hQ₀_sub.symm
    have hmeas_E : Measurable (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        E * (g : Matrix (Fin N) (Fin N) ℝ)) := by fun_prop
    have hcongr : (∫⁻ Q, f (V * (Q : Matrix (Fin N) (Fin N) ℝ)) ∂σ) =
        ∫⁻ Q, f (E * ((g₀ * Q : Matrix.orthogonalGroup (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ)) ∂σ :=
      lintegral_congr_ae (ae_of_all _ fun Q => by
        dsimp only; rw [hVg₀, Submonoid.coe_mul, ← Matrix.mul_assoc])
    rw [hcongr]
    change ∫⁻ Q, (f ∘ fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        E * (g : Matrix (Fin N) (Fin N) ℝ)) (g₀ * Q) ∂σ = _
    rw [← lintegral_map (hf.comp hmeas_E) (by fun_prop), map_mul_left_eq_self σ g₀]
    dsimp only [Function.comp_def]; rw [← lintegral_map hf hmeas_E, hν_eq]
  rw [h1, (lintegral_lintegral_swap hact_meas.aemeasurable).symm,
    lintegral_congr_ae h3, lintegral_const, measure_univ, mul_one]

private lemma lintegral_comp_mul_left_volume {m k : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : 0 < L.det)
    {h : Matrix (Fin m) (Fin k) ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ X : Matrix (Fin m) (Fin k) ℝ, h X ∂volume =
      ENNReal.ofReal (L.det ^ k) * ∫⁻ Z : Matrix (Fin m) (Fin k) ℝ, h (L * Z) ∂volume := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin k) (α := ℝ) 2
  have he : MeasurePreserving e volume volume := TauCeti.volume_preserving_matrixVecMeasurableEquiv
  let M : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ := (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ L
  have hM_det : M.det = L.det ^ k := by simp [M, Matrix.det_kronecker]
  let T : EuclideanSpace ℝ (Fin k × Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin k × Fin m) :=
    M.toEuclideanCLE (by rw [hM_det]; exact (pow_pos hL k).ne')
  have hdetT : |LinearMap.det (T : EuclideanSpace ℝ (Fin k × Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k × Fin m))| = L.det ^ k := by
    rw [Matrix.det_toEuclideanCLE, hM_det, abs_of_pos (pow_pos hL k)]
  have hmapT : (volume : Measure (EuclideanSpace ℝ (Fin k × Fin m))).map T =
      ENNReal.ofReal (L.det ^ k)⁻¹ • volume := by
    simpa [hdetT] using Measure.map_affine_addHaar_eq_smul
      (volume : Measure (EuclideanSpace ℝ (Fin k × Fin m))) T 0
  have hact : ∀ Z : Matrix (Fin m) (Fin k) ℝ, e.symm (T (e Z)) = L * Z := fun Z => by
    apply e.injective; rw [e.apply_symm_apply]; ext ⟨j, i⟩
    have hkv := congrFun (Matrix.vec_mul_eq_mulVec L Z) (j, i)
    simp only [M, T, Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply]
    rw [TauCeti.matrixVecMeasurableEquiv_apply, TauCeti.matrixVecMeasurableEquiv_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    exact hkv.symm
  have h1 : ∫⁻ Z : Matrix (Fin m) (Fin k) ℝ, h (L * Z) ∂volume =
      ENNReal.ofReal (L.det ^ k)⁻¹ * ∫⁻ X : Matrix (Fin m) (Fin k) ℝ, h X ∂volume := by
    rw [show (fun Z : Matrix (Fin m) (Fin k) ℝ => h (L * Z)) = fun Z => (h ∘ e.symm ∘ T) (e Z)
      from funext fun Z => by simp [Function.comp_apply, hact Z],
      ← lintegral_map (hh.comp (e.symm.measurable.comp T.continuous.measurable)) e.measurable,
      he.map_eq]
    change ∫⁻ x, (h ∘ e.symm) (T x) ∂volume = _
    rw [← lintegral_map (hh.comp e.symm.measurable) T.continuous.measurable, hmapT,
      lintegral_smul_measure, smul_eq_mul]
    dsimp only [Function.comp_def]; rw [← lintegral_map hh e.symm.measurable, he.symm.map_eq]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hL k).le,
    mul_inv_cancel₀ (pow_pos hL k).ne', ENNReal.ofReal_one, one_mul]

private lemma measurePreserving_splitCols_stdGaussianMatrix (m k n : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin (k + n)) ℝ =>
        (G.submatrix id (Fin.castAdd n), G.submatrix id (Fin.natAdd k)))
      (stdGaussianMatrix m (k + n))
      ((stdGaussianMatrix m k).prod (stdGaussianMatrix m n)) := by
  have hcomp : (fun G : Matrix (Fin m) (Fin (k + n)) ℝ =>
      (G.submatrix id (Fin.castAdd n), G.submatrix id (Fin.natAdd k))) =
      Prod.map Matrix.transpose Matrix.transpose ∘
        (fun H : Matrix (Fin (k + n)) (Fin m) ℝ =>
          (H.submatrix (Fin.castAdd n) id, H.submatrix (Fin.natAdd k) id)) ∘
        Matrix.transpose := by funext G; ext i j <;> rfl
  rw [hcomp]
  have ht1 : MeasurePreserving Matrix.transpose (stdGaussianMatrix m (k + n))
      (stdGaussianMatrix (k + n) m) :=
    ⟨measurable_matrix_transpose_real m (k + n), map_transpose_stdGaussianMatrix m (k + n)⟩
  have htk : MeasurePreserving Matrix.transpose
      (stdGaussianMatrix k m) (stdGaussianMatrix m k) :=
    ⟨measurable_matrix_transpose_real k m, map_transpose_stdGaussianMatrix k m⟩
  have htn : MeasurePreserving Matrix.transpose
      (stdGaussianMatrix n m) (stdGaussianMatrix m n) :=
    ⟨measurable_matrix_transpose_real n m, map_transpose_stdGaussianMatrix n m⟩
  exact (htk.prod htn).comp ((measurePreserving_splitRows_stdGaussianMatrix k n m).comp ht1)

private lemma mul_transpose_splitCols {m k n : ℕ} (G : Matrix (Fin m) (Fin (k + n)) ℝ) :
    G * Gᵀ = (G.submatrix id (Fin.castAdd n)) * (G.submatrix id (Fin.castAdd n))ᵀ +
      (G.submatrix id (Fin.natAdd k)) * (G.submatrix id (Fin.natAdd k))ᵀ := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.submatrix_apply,
    id_eq]
  exact Fin.sum_univ_add (fun j : Fin (k + n) => G i j * G i' j)

private lemma map_leftColsBlock_gaussPolar_eq_add {N m k n : ℕ} (hk : k ≤ N) (hkn : k + n = N) :
    (stdGaussianMatrix m N).map (fun G => Matrix.leftColsBlock k hk (gaussPolar G)) =
      (stdGaussianMatrix m (k + n)).map
        (fun G => (CFC.sqrt (G * Gᵀ))⁻¹ * G.submatrix id (Fin.castAdd n)) := by
  have hadd : (stdGaussianMatrix m (k + n)).map
      (fun G => Matrix.leftColsBlock k (Nat.le_add_right k n) (gaussPolar G)) =
      (stdGaussianMatrix m (k + n)).map
        (fun G => (CFC.sqrt (G * Gᵀ))⁻¹ * G.submatrix id (Fin.castAdd n)) := by congr 1
  rw [← hadd]
  let e : Fin (k + n) ≃ Fin N := finCongr hkn
  let P : Matrix (Fin N) (Fin (k + n)) ℝ := Matrix.of fun i j => if i = e j then 1 else 0
  have hPPt : P * Pᵀ = 1 := by
    ext i i'
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp [e.apply_symm_apply, eq_comm]
    · intro j _ hj; simp [show i ≠ e j from fun h => hj ((Equiv.symm_apply_eq e).mpr h).symm]
    · intro hmem; exact absurd (Finset.mem_univ (e.symm i)) hmem
  have hPtP : Pᵀ * P = 1 := by
    ext j j'
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e j)]
    · simp [e.injective.eq_iff]
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ (e j)) hmem
  have hmp := measurePreserving_mul_right_stdGaussianMatrix (m := m) hPtP
  have hGP_gram : ∀ G : Matrix (Fin m) (Fin N) ℝ, (G * P) * (G * P)ᵀ = G * Gᵀ := fun G => by
    calc (G * P) * (G * P)ᵀ = G * (P * Pᵀ) * Gᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G * Gᵀ := by rw [hPPt, Matrix.mul_one]
  have hGP_left : ∀ V : Matrix (Fin m) (Fin N) ℝ,
      Matrix.leftColsBlock k (Nat.le_add_right k n) (V * P) = Matrix.leftColsBlock k hk V := by
    intro V; ext i j
    simp only [Matrix.leftColsBlock_apply, Matrix.mul_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castLE hk j)]
    · have hej : e (Fin.castLE (Nat.le_add_right k n) j) = Fin.castLE hk j := by ext; simp [e]
      simp [hej]
    · intro a _ ha
      simp [show a ≠ e (Fin.castLE (Nat.le_add_right k n) j) from fun h =>
        ha (by rw [h]; ext; simp [e])]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hmeas_lhs_map : Measurable (fun G : Matrix (Fin m) (Fin (k + n)) ℝ =>
      Matrix.leftColsBlock k (Nat.le_add_right k n) (gaussPolar G)) :=
    (Matrix.measurable_leftColsBlock k (Nat.le_add_right k n)).comp
      (measurable_gaussPolar m (k + n))
  have hcomp : (fun G : Matrix (Fin m) (Fin (k + n)) ℝ =>
      Matrix.leftColsBlock k (Nat.le_add_right k n) (gaussPolar G)) ∘ (fun G => G * P) =
      fun G : Matrix (Fin m) (Fin N) ℝ => Matrix.leftColsBlock k hk (gaussPolar G) := by
    funext G
    have hpolar : gaussPolar (G * P) = gaussPolar G * P := by
      simp only [gaussPolar, hGP_gram, Matrix.mul_assoc]
    simp only [Function.comp_apply, hpolar, hGP_left]
  conv_rhs => rw [← hmp.map_eq]
  rw [Measure.map_map hmeas_lhs_map hmp.measurable, hcomp]

private lemma jiang_inner_rescaling {N m k n : ℕ} (hkn : k + n = N) (C₀ : ℝ)
    {f : Matrix (Fin m) (Fin k) ℝ → ℝ≥0∞} (hf : Measurable f)
    {S : SymMat m} (hS : (S : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    (∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
      ({X₁ : Matrix (Fin m) (Fin k) ℝ |
          ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
        (fun X₁ => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
            (((n : ℝ) - (m : ℝ) - 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) X₁) *
        f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁) ∂volume) =
    ENNReal.ofReal ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
      Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2)) *
      (∫⁻ Z : Matrix (Fin m) (Fin k) ℝ,
        ({Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef}.indicator
          (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
            (((n : ℝ) - (m : ℝ) - 1) / 2))) Z) * f Z ∂volume) := by
  obtain ⟨hL_symm, hLL, hL_det_pos, hL_inv_mul, _⟩ := cfcSqrt_props hS
  set L : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ)
  set D_S : Set (Matrix (Fin m) (Fin k) ℝ) :=
    {X₁ | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}
  set D_1 : Set (Matrix (Fin m) (Fin k) ℝ) := {Z | (1 - Z * Zᵀ).PosDef}
  let h_inner : Matrix (Fin m) (Fin k) ℝ → ℝ≥0∞ := fun X₁ =>
    (D_S.indicator (fun X₁ => ENNReal.ofReal (C₀ *
      ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^ (((n : ℝ) - (m : ℝ) - 1) / 2) *
      Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) X₁) * f (L⁻¹ * X₁)
  have hmeas_inner : Measurable h_inner := by
    have hdiff : Measurable (fun X₁ : Matrix (Fin m) (Fin k) ℝ =>
        (S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ) :=
      measurable_matrix_sub_comp measurable_const
        (measurable_matrix_mul_real measurable_id (measurable_matrix_transpose_comp measurable_id))
    exact (((measurable_const.mul ((measurable_matrix_det_comp hdiff).pow_const _)).mul
      measurable_const).ennreal_ofReal.indicator (hdiff TauCeti.measurableSet_setOfPred_posDef)).mul
      (hf.comp (measurable_matrix_mul_real measurable_const measurable_id))
  change ∫⁻ X₁, h_inner X₁ ∂volume = _
  rw [lintegral_comp_mul_left_volume hL_det_pos hmeas_inner]
  have hL_det_rpow : L.det ^ k = (S : Matrix (Fin m) (Fin m) ℝ).det ^ ((k : ℝ) / 2) := by
    have hsq : L.det ^ 2 = (S : Matrix (Fin m) (Fin m) ℝ).det := by rw [sq, ← Matrix.det_mul, hLL]
    rw [show L.det = (S : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / 2) from by
      rw [← Real.sqrt_sq hL_det_pos.le, hsq, Real.sqrt_eq_rpow],
      ← Real.rpow_natCast ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / 2)) k,
      ← Real.rpow_mul hS.det_pos.le]
    congr 1; ring
  have hL_unit : IsUnit L :=
    (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hL_det_pos.ne')
  have hZ_congr : ∀ Z : Matrix (Fin m) (Fin k) ℝ,
      ENNReal.ofReal (L.det ^ k) * h_inner (L * Z) =
        ENNReal.ofReal ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2)) *
        (D_1.indicator (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
          (((n : ℝ) - (m : ℝ) - 1) / 2))) Z * f Z) := fun Z => by
    have hLZ_sub : (S : Matrix (Fin m) (Fin m) ℝ) - (L * Z) * (L * Z)ᵀ =
        L * (1 - Z * Zᵀ) * Lᵀ := by
      rw [Matrix.transpose_mul, hL_symm, ← hLL]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hpos_iff : L * Z ∈ D_S ↔ Z ∈ D_1 := by
      change ((S : Matrix (Fin m) (Fin m) ℝ) - (L * Z) * (L * Z)ᵀ).PosDef ↔ (1 - Z * Zᵀ).PosDef
      rw [hLZ_sub, ← Matrix.conjTranspose_eq_transpose_of_trivial L,
        ← Matrix.star_eq_conjTranspose L]
      exact Matrix.IsUnit.posDef_star_right_conjugate_iff hL_unit
    have hinv_Z : L⁻¹ * (L * Z) = Z := by rw [← Matrix.mul_assoc, hL_inv_mul, Matrix.one_mul]
    by_cases hZ : Z ∈ D_1
    · have hLZ_pos : L * Z ∈ D_S := hpos_iff.mpr hZ
      have hdet_LZ : ((S : Matrix (Fin m) (Fin m) ℝ) - (L * Z) * (L * Z)ᵀ).det =
          (S : Matrix (Fin m) (Fin m) ℝ).det * (1 - Z * Zᵀ).det := by
        rw [hLZ_sub, Matrix.det_mul, Matrix.det_mul, hL_symm]
        have hsq : L.det * L.det = (S : Matrix (Fin m) (Fin m) ℝ).det := by
          rw [← Matrix.det_mul, hLL]
        linear_combination (1 - Z * Zᵀ).det * hsq
      have hS_pow_nn : 0 ≤ (S : Matrix (Fin m) (Fin m) ℝ).det ^
          ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2) :=
        mul_nonneg (Real.rpow_nonneg hS.det_pos.le _) (Real.exp_nonneg _)
      dsimp only [h_inner]
      rw [Set.indicator_of_mem hLZ_pos, Set.indicator_of_mem hZ, hinv_Z, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_pos hL_det_pos k).le, ← ENNReal.ofReal_mul hS_pow_nn]
      congr 2
      rw [hL_det_rpow, hdet_LZ, Real.mul_rpow hS.det_pos.le (Matrix.PosDef.det_pos hZ).le]
      have hexp : (S : Matrix (Fin m) (Fin m) ℝ).det ^ ((k : ℝ) / 2) *
          (S : Matrix (Fin m) (Fin m) ℝ).det ^ (((n : ℝ) - (m : ℝ) - 1) / 2) =
          (S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) := by
        rw [← Real.rpow_add hS.det_pos]; congr 1
        have hkn_real : (k : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hkn
        linarith
      linear_combination
        (C₀ * (1 - Z * Zᵀ).det ^ (((n : ℝ) - (m : ℝ) - 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2)) * hexp
    · dsimp only [h_inner]
      rw [Set.indicator_of_notMem (fun h => hZ (hpos_iff.mp h)), Set.indicator_of_notMem hZ]; simp
  have hmeas_lhs : Measurable (fun Z : Matrix (Fin m) (Fin k) ℝ => h_inner (L * Z)) :=
    hmeas_inner.comp (measurable_matrix_mul_real measurable_const measurable_id)
  have hmeas_rhs : Measurable (fun Z : Matrix (Fin m) (Fin k) ℝ =>
      D_1.indicator (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
        (((n : ℝ) - (m : ℝ) - 1) / 2))) Z * f Z) := by
    have hgram : Measurable (fun Z : Matrix (Fin m) (Fin k) ℝ => 1 - Z * Zᵀ) :=
      measurable_matrix_sub_comp measurable_const
        (measurable_matrix_mul_real measurable_id (measurable_matrix_transpose_comp measurable_id))
    exact ((measurable_const.mul ((measurable_matrix_det_comp hgram).pow_const
      _)).ennreal_ofReal.indicator (hgram TauCeti.measurableSet_setOfPred_posDef)).mul hf
  rw [← lintegral_const_mul _ hmeas_lhs, ← lintegral_const_mul _ hmeas_rhs]
  exact lintegral_congr_ae (ae_of_all _ hZ_congr)

private lemma jiang_wishart_shift_swap {m k n : ℕ} (C₀ : ℝ)
    {f : Matrix (Fin m) (Fin k) ℝ → ℝ≥0∞} (hf : Measurable f)
    (hdens_prod : ∀ (X₁ : Matrix (Fin m) (Fin k) ℝ) (W₂ : SymMat m),
      matrixNormalPDF (0 : Matrix (Fin m) (Fin k) ℝ) 1 1 X₁ *
          nonsingularWishartPDF (p := m) (n : ℝ) 1 W₂ =
        ({W₂ : SymMat m | (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef}.indicator
          (fun W₂ => ENNReal.ofReal (C₀ * (W₂ : Matrix (Fin m) (Fin m) ℝ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2) *
            Real.exp (-((X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)).trace) / 2))) W₂)) :
    (∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ, ∫⁻ W₂ : SymMat m,
      f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)
      ∂((symmetricLebesgue m).withDensity (nonsingularWishartPDF (p := m) (n : ℝ) 1))
      ∂(volume.withDensity (matrixNormalPDF 0 1 1))) =
      ∫⁻ S : SymMat m, ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
        ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
          (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2) *
            Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
          f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)
        ∂volume ∂(symmetricLebesgue m) := by
  have hmeas_fX₁ : ∀ X₁ : Matrix (Fin m) (Fin k) ℝ, Measurable (fun W₂ : SymMat m =>
      f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)) := fun X₁ =>
    hf.comp (measurable_matrix_mul_real (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
      (measurable_matrix_add_comp measurable_const measurable_subtype_coe))) measurable_const)
  have hmeas_outer : Measurable (fun X₁ : Matrix (Fin m) (Fin k) ℝ => ∫⁻ W₂ : SymMat m,
      f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)
      ∂((symmetricLebesgue m).withDensity (nonsingularWishartPDF (p := m) (n : ℝ) 1))) := by
    have hmeas_joint : Measurable (fun p : Matrix (Fin m) (Fin k) ℝ × SymMat m =>
        nonsingularWishartPDF (p := m) (n : ℝ) 1 p.2 *
          f ((CFC.sqrt (p.1 * p.1ᵀ + (p.2 : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * p.1)) :=
      ((measurable_nonsingularWishartPDF (p := m) (n : ℝ) 1).comp measurable_snd).mul
        (hf.comp (measurable_matrix_mul_real
          (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
            (measurable_matrix_add_comp (measurable_matrix_mul_real measurable_fst
              (measurable_matrix_transpose_comp measurable_fst))
              (measurable_subtype_coe.comp measurable_snd))))
          measurable_fst))
    have hcongr_fn : (fun X₁ : Matrix (Fin m) (Fin k) ℝ => ∫⁻ W₂ : SymMat m,
        f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)
        ∂((symmetricLebesgue m).withDensity (nonsingularWishartPDF (p := m) (n : ℝ) 1))) =
        fun X₁ => ∫⁻ W₂ : SymMat m, nonsingularWishartPDF (p := m) (n : ℝ) 1 W₂ *
          f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)
          ∂(symmetricLebesgue m) := funext fun X₁ => by
      rw [lintegral_withDensity_eq_lintegral_mul (symmetricLebesgue m)
        (measurable_nonsingularWishartPDF (p := m) (n : ℝ) 1) (hmeas_fX₁ X₁)]
      simp only [Pi.mul_apply]
    rw [hcongr_fn]
    exact hmeas_joint.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_matrixNormalPDF 0 1 1) hmeas_outer]
  simp only [Pi.mul_apply]
  have hshift : (∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ, matrixNormalPDF 0 1 1 X₁ *
      ∫⁻ W₂ : SymMat m,
        f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)
        ∂((symmetricLebesgue m).withDensity (nonsingularWishartPDF (p := m) (n : ℝ) 1)) ∂volume) =
      ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ, ∫⁻ S : SymMat m,
        ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
          (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2) *
            Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
          f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)
        ∂(symmetricLebesgue m) ∂volume := by
    refine lintegral_congr_ae (ae_of_all _ fun X₁ => ?_)
    dsimp only
    rw [lintegral_withDensity_eq_lintegral_mul (symmetricLebesgue m)
        (measurable_nonsingularWishartPDF (p := m) (n : ℝ) 1) (hmeas_fX₁ X₁)]
    simp only [Pi.mul_apply]
    have hmeas_prod_W₂ : Measurable (fun W₂ : SymMat m =>
        nonsingularWishartPDF (p := m) (n : ℝ) 1 W₂ *
          f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)) :=
      (measurable_nonsingularWishartPDF (p := m) (n : ℝ) 1).mul (hmeas_fX₁ X₁)
    rw [← lintegral_const_mul (matrixNormalPDF 0 1 1 X₁) hmeas_prod_W₂]
    have hW₂_eq : (∫⁻ W₂ : SymMat m, matrixNormalPDF 0 1 1 X₁ *
        (nonsingularWishartPDF (p := m) (n : ℝ) 1 W₂ *
          f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁))
        ∂(symmetricLebesgue m)) =
        ∫⁻ W₂ : SymMat m,
          ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
            (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
                (((n : ℝ) - (m : ℝ) - 1) / 2) *
              Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) (gramSym X₁ + W₂)) *
            f ((CFC.sqrt ((gramSym X₁ + W₂ : SymMat m) :
              Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)
          ∂(symmetricLebesgue m) := by
      refine lintegral_congr_ae (ae_of_all _ fun W₂ => ?_)
      dsimp only; rw [← mul_assoc, hdens_prod X₁ W₂]
      have hcoe : ((gramSym X₁ + W₂ : SymMat m) : Matrix (Fin m) (Fin m) ℝ) =
          X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ) := by rw [Submodule.coe_add, coe_gramSym]
      by_cases hW : (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef
      · have hW' : gramSym X₁ + W₂ ∈
            {S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef} := by
          change ((gramSym X₁ + W₂ : SymMat m) : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ |>.PosDef
          rw [hcoe, add_sub_cancel_left]; exact hW
        rw [Set.indicator_of_mem (show W₂ ∈ {W₂ : SymMat m |
            (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef} from hW),
          Set.indicator_of_mem hW', hcoe, add_sub_cancel_left]
      · have hW' : gramSym X₁ + W₂ ∉
            {S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef} := fun h => hW (by
          change ((gramSym X₁ + W₂ : SymMat m) : Matrix (Fin m) (Fin m) ℝ) -
            X₁ * X₁ᵀ |>.PosDef at h
          rwa [hcoe, add_sub_cancel_left] at h)
        rw [Set.indicator_of_notMem (show W₂ ∉ {W₂ : SymMat m |
            (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef} from hW),
          Set.indicator_of_notMem hW', zero_mul, zero_mul]
    rw [hW₂_eq]
    exact lintegral_add_left_eq_self (μ := symmetricLebesgue m) (fun S : SymMat m =>
      ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
        (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
            (((n : ℝ) - (m : ℝ) - 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
        f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)) (gramSym X₁)
  rw [hshift]
  have hmeas_swap : Measurable (fun p : Matrix (Fin m) (Fin k) ℝ × SymMat m =>
      ({q : Matrix (Fin m) (Fin k) ℝ × SymMat m |
          ((q.2 : Matrix (Fin m) (Fin m) ℝ) - q.1 * q.1ᵀ).PosDef}.indicator
        (fun q => ENNReal.ofReal (C₀ * ((q.2 : Matrix (Fin m) (Fin m) ℝ) - q.1 * q.1ᵀ).det ^
            (((n : ℝ) - (m : ℝ) - 1) / 2) *
          Real.exp (-(q.2 : Matrix (Fin m) (Fin m) ℝ).trace / 2))) p) *
        f ((CFC.sqrt (p.2 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * p.1)) := by
    have hdiff_meas : Measurable (fun p : Matrix (Fin m) (Fin k) ℝ × SymMat m =>
        (p.2 : Matrix (Fin m) (Fin m) ℝ) - p.1 * p.1ᵀ) :=
      measurable_matrix_sub_comp (measurable_subtype_coe.comp measurable_snd)
        (measurable_matrix_mul_real measurable_fst
          (measurable_matrix_transpose_comp measurable_fst))
    exact (((measurable_const.mul ((measurable_matrix_det_comp hdiff_meas).pow_const _)).mul
      (Real.measurable_exp.comp
        ((measurable_matrix_trace_comp (measurable_subtype_coe.comp measurable_snd)).neg.div_const
          2))).ennreal_ofReal.indicator (hdiff_meas TauCeti.measurableSet_setOfPred_posDef)).mul
      (hf.comp (measurable_matrix_mul_real (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
        (measurable_subtype_coe.comp measurable_snd))) measurable_fst))
  exact lintegral_lintegral_swap hmeas_swap.aemeasurable

private lemma haarBlock_const_eq {N m k n : ℕ} (hkn : k + n = N) (d : ℝ) :
    ((2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) * TauCeti.multivariateGamma m ((N : ℝ) / 2)) *
      (((2 * Real.pi) ^ (-((m : ℝ) * (k : ℝ)) / 2) /
        ((2 : ℝ) ^ ((n : ℝ) * (m : ℝ) / 2) * TauCeti.multivariateGamma m ((n : ℝ) / 2))) *
        d ^ (((n : ℝ) - (m : ℝ) - 1) / 2)) =
      TauCeti.multivariateGamma m ((N : ℝ) / 2) /
        (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
          TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
        d ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2) := by
  have hkn_real : (k : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hkn
  have h2_pow : (2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) *
      (2 * Real.pi) ^ (-((m : ℝ) * (k : ℝ)) / 2) / (2 : ℝ) ^ ((n : ℝ) * (m : ℝ) / 2) =
      Real.pi ^ (-((m : ℝ) * (k : ℝ)) / 2) := by
    rw [Real.mul_rpow two_pos.le pi_pos.le]
    have h2exp : (2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) * (2 : ℝ) ^ (-((m : ℝ) * (k : ℝ)) / 2) /
        (2 : ℝ) ^ ((n : ℝ) * (m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
      have hexp0 : (m : ℝ) * ((N : ℝ) / 2) + -((m : ℝ) * (k : ℝ)) / 2 -
          (n : ℝ) * (m : ℝ) / 2 = 0 := by linear_combination ((m : ℝ) / 2) * hkn_real.symm
      rw [hexp0, Real.rpow_zero]
    linear_combination Real.pi ^ (-((m : ℝ) * (k : ℝ)) / 2) * h2exp
  have hn_real : (n : ℝ) = (N : ℝ) - (k : ℝ) := by linarith
  rw [hn_real]
  calc ((2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) * TauCeti.multivariateGamma m ((N : ℝ) / 2)) *
        (((2 * Real.pi) ^ (-((m : ℝ) * (k : ℝ)) / 2) /
          ((2 : ℝ) ^ (((N : ℝ) - (k : ℝ)) * (m : ℝ) / 2) *
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2))) *
          d ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2))
      = ((2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) * (2 * Real.pi) ^ (-((m : ℝ) * (k : ℝ)) / 2) /
          (2 : ℝ) ^ (((N : ℝ) - (k : ℝ)) * (m : ℝ) / 2)) *
          (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          d ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2) := by ring
    _ = Real.pi ^ (-((m : ℝ) * (k : ℝ)) / 2) *
          (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          d ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2) := by rw [← hn_real, h2_pow]
    _ = TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          d ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2) := by
        rw [show -((m : ℝ) * (k : ℝ)) / 2 = -(((m : ℝ) * (k : ℝ)) / 2) by ring,
          Real.rpow_neg pi_pos.le, inv_eq_one_div]; ring

private lemma jiang_outer_S_eval {N m k n : ℕ} (hmk : m + k ≤ N) (hkn : k + n = N)
    (hmN_lt : ((m : ℝ) - 1) / 2 < (N : ℝ) / 2)
    {f : Matrix (Fin m) (Fin k) ℝ → ℝ≥0∞} (hf : Measurable f) :
    let C₀ : ℝ := (2 * Real.pi) ^ (-((m : ℝ) * (k : ℝ)) / 2) /
      ((2 : ℝ) ^ ((n : ℝ) * (m : ℝ) / 2) * TauCeti.multivariateGamma m ((n : ℝ) / 2))
    (∫⁻ S in {S : SymMat m | (S : Matrix (Fin m) (Fin m) ℝ).PosDef},
        ENNReal.ofReal ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2)) *
        (∫⁻ Z : Matrix (Fin m) (Fin k) ℝ,
          ({Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef}.indicator
            (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2))) Z) * f Z ∂volume)
        ∂(symmetricLebesgue m)) =
      ∫⁻ Z : Matrix (Fin m) (Fin k) ℝ, haarBlockPDF N m k Z * f Z ∂volume := by
  intro C₀
  have hS_int_val : (∫⁻ S in {S : SymMat m | (S : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
        Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2)) ∂(symmetricLebesgue m)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) *
        TauCeti.multivariateGamma m ((N : ℝ) / 2)) := by
    have hscale := Matrix.PosDef.lintegral_det_rpow_mul_exp_neg_trace_inv_mul_div_two
      (p := m) (S := (1 : Matrix (Fin m) (Fin m) ℝ)) Matrix.PosDef.one ((N : ℝ) / 2)
    simp only [inv_one, one_mul, Matrix.det_one, Real.one_rpow, mul_one] at hscale
    rw [hscale, TauCeti.lintegral_posDef_multivariateGamma hmN_lt,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
  set I_Z : ℝ≥0∞ := ∫⁻ Z : Matrix (Fin m) (Fin k) ℝ,
    ({Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef}.indicator
      (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
        (((n : ℝ) - (m : ℝ) - 1) / 2))) Z) * f Z ∂volume
  have hmeas_S : Measurable (fun S : SymMat m =>
      ENNReal.ofReal ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
        Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) :=
    (((measurable_matrix_det_comp measurable_subtype_coe).pow_const _).mul
      (Real.measurable_exp.comp
        ((measurable_matrix_trace_comp measurable_subtype_coe).neg.div_const 2))).ennreal_ofReal
  have hmeas_Z : Measurable (fun Z : Matrix (Fin m) (Fin k) ℝ =>
      ({Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef}.indicator
        (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
          (((n : ℝ) - (m : ℝ) - 1) / 2))) Z) * f Z) := by
    have hgram_Z : Measurable (fun Z : Matrix (Fin m) (Fin k) ℝ => 1 - Z * Zᵀ) :=
      measurable_matrix_sub_comp measurable_const
        (measurable_matrix_mul_real measurable_id (measurable_matrix_transpose_comp measurable_id))
    exact ((measurable_const.mul ((measurable_matrix_det_comp hgram_Z).pow_const
      _)).ennreal_ofReal.indicator (hgram_Z TauCeti.measurableSet_setOfPred_posDef)).mul hf
  rw [lintegral_mul_const I_Z hmeas_S, hS_int_val]
  dsimp only [I_Z]
  rw [← lintegral_const_mul _ hmeas_Z]
  refine lintegral_congr_ae (ae_of_all _ fun Z => ?_)
  dsimp only; rw [← mul_assoc]; congr 1; rw [haarBlockPDF_def]
  by_cases hZ : (1 - Z * Zᵀ).PosDef
  · have hmem : Z ∈ {Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef} := hZ
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Z * Zᵀ)‖ < 1 :=
      (posDef_one_sub_mul_transpose_iff_norm_lt_one Z).mp hZ
    have hconst_nn : 0 ≤ (2 : ℝ) ^ ((m : ℝ) * ((N : ℝ) / 2)) *
        TauCeti.multivariateGamma m ((N : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg two_pos.le _) (TauCeti.multivariateGamma_pos hmN_lt).le
    rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul hconst_nn,
      haarBlockPDFReal_of_norm_lt hmk hnorm]
    congr 1; exact haarBlock_const_eq hkn (1 - Z * Zᵀ).det
  · have hnot_mem : Z ∉ {Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef} := hZ
    have hnot : ¬ (m + k ≤ N ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Z * Zᵀ)‖ < 1) := fun h =>
      hZ ((posDef_one_sub_mul_transpose_iff_norm_lt_one Z).mpr h.2)
    rw [Set.indicator_of_notMem hnot_mem, mul_zero, haarBlockPDFReal_of_not_norm_lt hnot,
      ENNReal.ofReal_zero]

/-- **Jiang's marginal block density theorem (Stiefel form)**: for `m + k ≤ N`, pushing the
row-orthonormal Stiefel Haar measure `Matrix.stiefelRowHaarProb m N hm` forward under the left
`k`-column projection `Matrix.leftColsBlock k hk` yields
`volume.withDensity (haarBlockPDF N m k)`. -/
theorem map_leftColsBlock_stiefelRowHaarProb {N m k : ℕ} (hmk : m + k ≤ N) :
    let hm : m ≤ N := by omega
    let hk : k ≤ N := by omega
    (Matrix.stiefelRowHaarProb m N hm).map (Matrix.leftColsBlock k hk) =
      volume.withDensity (haarBlockPDF N m k) := by
  intro hm hk
  set n : ℕ := N - k
  have hkn : k + n = N := by omega
  have hmn : m ≤ n := by omega
  have hm_r : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hmN_lt : ((m : ℝ) - 1) / 2 < (N : ℝ) / 2 := by linarith
  have hmn_lt : (m : ℝ) - 1 < (n : ℝ) := by linarith
  rw [← map_gaussPolar_stdGaussianMatrix hm,
    Measure.map_map (Matrix.measurable_leftColsBlock k hk) (measurable_gaussPolar m N)]
  change Measure.map (fun G => Matrix.leftColsBlock k hk (gaussPolar G))
      (stdGaussianMatrix m N) = _
  rw [map_leftColsBlock_gaussPolar_eq_add hk hkn]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hsplit_mp := measurePreserving_splitCols_stdGaussianMatrix m k n
  have hmeas_phi : Measurable (fun G : Matrix (Fin m) (Fin (k + n)) ℝ =>
      (CFC.sqrt (G * Gᵀ))⁻¹ * G.submatrix id (Fin.castAdd n)) :=
    measurable_matrix_mul_real (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
      (measurable_matrix_mul_real measurable_id (measurable_matrix_transpose_comp measurable_id))))
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        Matrix.measurable_apply (i := i) (j := Fin.castAdd n j))
  have hmeas_pair : Measurable (fun p : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin n) ℝ =>
      f ((CFC.sqrt (p.1 * p.1ᵀ + p.2 * p.2ᵀ))⁻¹ * p.1)) :=
    hf.comp (measurable_matrix_mul_real (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
      (measurable_matrix_add_comp (measurable_matrix_mul_real measurable_fst
        (measurable_matrix_transpose_comp measurable_fst))
        (measurable_matrix_mul_real measurable_snd
          (measurable_matrix_transpose_comp measurable_snd)))))
      measurable_fst)
  have h1 : ∫⁻ A, f A ∂((stdGaussianMatrix m (k + n)).map
      (fun G => (CFC.sqrt (G * Gᵀ))⁻¹ * G.submatrix id (Fin.castAdd n))) =
      ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ, ∫⁻ W₂ : SymMat m,
        f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)
        ∂(nonsingularWishartMeasure (p := m) (n : ℝ) 1) ∂(stdGaussianMatrix m k) := by
    rw [lintegral_map hf hmeas_phi]
    have hphi_pt : ∀ G : Matrix (Fin m) (Fin (k + n)) ℝ,
        f ((CFC.sqrt (G * Gᵀ))⁻¹ * G.submatrix id (Fin.castAdd n)) =
        (fun p : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin n) ℝ =>
          f ((CFC.sqrt (p.1 * p.1ᵀ + p.2 * p.2ᵀ))⁻¹ * p.1))
          (G.submatrix id (Fin.castAdd n), G.submatrix id (Fin.natAdd k)) := fun G => by
      simp only [mul_transpose_splitCols]
    simp_rw [hphi_pt]
    rw [← lintegral_map hmeas_pair hsplit_mp.measurable,
      hsplit_mp.map_eq, lintegral_prod _ hmeas_pair.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun X₁ => ?_)
    dsimp only
    have hmeas_w : Measurable (fun W₂ : SymMat m =>
        f ((CFC.sqrt (X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)))⁻¹ * X₁)) :=
      hf.comp (measurable_matrix_mul_real (measurable_matrix_inv.comp ((measurable_cfcSqrt m).comp
        (measurable_matrix_add_comp measurable_const measurable_subtype_coe))) measurable_const)
    rw [← map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hmn,
      lintegral_map hmeas_w (measurable_gramSym m n)]
    simp only [coe_gramSym]
  have hstd_k : stdGaussianMatrix m k =
      volume.withDensity (matrixNormalPDF (0 : Matrix (Fin m) (Fin k) ℝ) 1 1) := by
    rw [stdGaussianMatrix_def,
      matrixNormalMeasure_eq_withDensity (0 : Matrix (Fin m) (Fin k) ℝ)
        Matrix.PosDef.one Matrix.PosDef.one]
  rw [hstd_k, nonsingularWishartMeasure_of_posDef
    (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef) hmn_lt] at h1
  let C₀ : ℝ := (2 * Real.pi) ^ (-((m : ℝ) * (k : ℝ)) / 2) /
    ((2 : ℝ) ^ ((n : ℝ) * (m : ℝ) / 2) * TauCeti.multivariateGamma m ((n : ℝ) / 2))
  have hdens_prod : ∀ (X₁ : Matrix (Fin m) (Fin k) ℝ) (W₂ : SymMat m),
      matrixNormalPDF (0 : Matrix (Fin m) (Fin k) ℝ) 1 1 X₁ *
          nonsingularWishartPDF (p := m) (n : ℝ) 1 W₂ =
        ({W₂ : SymMat m | (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef}.indicator
          (fun W₂ => ENNReal.ofReal (C₀ * (W₂ : Matrix (Fin m) (Fin m) ℝ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2) *
            Real.exp (-((X₁ * X₁ᵀ + (W₂ : Matrix (Fin m) (Fin m) ℝ)).trace) / 2))) W₂) := by
    intro X₁ W₂
    rw [matrixNormalPDF_eq_ofReal]; dsimp only
    rw [matrixNormalPDFReal_of_posDef 0 X₁ Matrix.PosDef.one Matrix.PosDef.one]
    by_cases hW₂ : (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef
    · have hmem : W₂ ∈ {W₂ : SymMat m | (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef} := hW₂
      rw [nonsingularWishartPDF_of_posDef (n : ℝ) 1 hW₂, Set.indicator_of_mem hmem,
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (by norm_num) _)) (Real.exp_nonneg _))]
      congr 1
      have htr : ((1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ * (X₁ - 0)ᵀ *
          (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (X₁ - 0)).trace = (X₁ * X₁ᵀ).trace := by
        simp [Matrix.trace_mul_comm X₁ᵀ X₁]
      rw [htr]
      simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, inv_one, one_mul,
        Matrix.trace_add]
      dsimp only [C₀]
      rw [show -((X₁ * X₁ᵀ).trace + (W₂ : Matrix (Fin m) (Fin m) ℝ).trace) / 2 =
          -(X₁ * X₁ᵀ).trace / 2 + -(W₂ : Matrix (Fin m) (Fin m) ℝ).trace / 2 by ring,
        Real.exp_add]
      ring
    · have hnot : W₂ ∉ {W₂ : SymMat m | (W₂ : Matrix (Fin m) (Fin m) ℝ).PosDef} := hW₂
      rw [nonsingularWishartPDF_of_not_posDef (n : ℝ) 1 hW₂, Set.indicator_of_notMem hnot, mul_zero]
  have h2 := jiang_wishart_shift_swap C₀ hf hdens_prod
  have h3 : (∫⁻ S : SymMat m, ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
      ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
        (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
            (((n : ℝ) - (m : ℝ) - 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
        f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)
      ∂volume ∂(symmetricLebesgue m)) =
      ∫⁻ S in {S : SymMat m | (S : Matrix (Fin m) (Fin m) ℝ).PosDef},
        ENNReal.ofReal ((S : Matrix (Fin m) (Fin m) ℝ).det ^ ((N : ℝ) / 2 - ((m : ℝ) + 1) / 2) *
          Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2)) *
        (∫⁻ Z : Matrix (Fin m) (Fin k) ℝ,
          ({Z : Matrix (Fin m) (Fin k) ℝ | (1 - Z * Zᵀ).PosDef}.indicator
            (fun Z => ENNReal.ofReal (C₀ * (1 - Z * Zᵀ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2))) Z) * f Z ∂volume)
      ∂(symmetricLebesgue m) := by
    have hcone_eq : (∫⁻ S : SymMat m, ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
        ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
          (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2) *
            Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
          f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)
        ∂volume ∂(symmetricLebesgue m)) =
        ∫⁻ S in {S : SymMat m | (S : Matrix (Fin m) (Fin m) ℝ).PosDef},
          ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
            ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
              (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
                  (((n : ℝ) - (m : ℝ) - 1) / 2) *
                Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
              f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁)
            ∂volume ∂(symmetricLebesgue m) := by
      symm
      refine setLIntegral_eq_of_support_subset fun S hS => ?_
      by_contra hnot
      have hzero : ∀ X₁ : Matrix (Fin m) (Fin k) ℝ,
          ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
            (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
                (((n : ℝ) - (m : ℝ) - 1) / 2) *
              Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
            f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁) = 0 := fun X₁ => by
        have hnot' : S ∉ {S : SymMat m |
            ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef} :=
          fun hsub => hnot (by
            change (S : Matrix (Fin m) (Fin m) ℝ).PosDef
            simpa only [sub_add_cancel] using
              Matrix.PosDef.add_posSemidef hsub (posSemidef_mul_transpose_self X₁))
        simp [Set.indicator_of_notMem hnot']
      exact hS (by dsimp only; simp_rw [hzero]; exact lintegral_zero)
    rw [hcone_eq]
    refine setLIntegral_congr_fun (TauCeti.measurableSet_posDefMatrix m) fun S hS => ?_
    have hind : (∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
        ({S : SymMat m | ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
          (fun S => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
              (((n : ℝ) - (m : ℝ) - 1) / 2) *
            Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) S) *
          f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁) ∂volume) =
        ∫⁻ X₁ : Matrix (Fin m) (Fin k) ℝ,
          ({X₁ : Matrix (Fin m) (Fin k) ℝ |
              ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).PosDef}.indicator
            (fun X₁ => ENNReal.ofReal (C₀ * ((S : Matrix (Fin m) (Fin m) ℝ) - X₁ * X₁ᵀ).det ^
                (((n : ℝ) - (m : ℝ) - 1) / 2) *
              Real.exp (-(S : Matrix (Fin m) (Fin m) ℝ).trace / 2))) X₁) *
            f ((CFC.sqrt (S : Matrix (Fin m) (Fin m) ℝ))⁻¹ * X₁) ∂volume := by
      refine lintegral_congr_ae (ae_of_all _ fun X₁ => ?_)
      simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [hind]
    exact jiang_inner_rescaling hkn C₀ hf hS
  have h4 := jiang_outer_S_eval hmk hkn hmN_lt hf
  rw [h1, h2, h3, h4,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_haarBlockPDF N m k) hf]
  rfl

/-- **Jiang's marginal block density theorem (Orthogonal form)**: for `m + k ≤ N`, pushing the
normalized orthogonal Haar measure `MeasureTheory.orthogonalHaarProbMeasure N` forward under the
upper-left `m × k` block projection `Matrix.upperLeftBlock m k hm hk` yields
`volume.withDensity (haarBlockPDF N m k)`. -/
theorem map_upperLeftBlock_orthogonalHaarProb {N m k : ℕ} (hmk : m + k ≤ N) :
    let hm : m ≤ N := by omega
    let hk : k ≤ N := by omega
    (MeasureTheory.orthogonalHaarProbMeasure N).map (fun g => Matrix.upperLeftBlock m k hm hk g.1) =
      volume.withDensity (haarBlockPDF N m k) := by
  intro hm hk
  rw [← Matrix.map_leftColsBlock_stiefelRowHaarProb_eq_map_upperLeftBlock_orthogonalHaarProb hm hk]
  exact map_leftColsBlock_stiefelRowHaarProb hmk

end TauCeti.Probability
