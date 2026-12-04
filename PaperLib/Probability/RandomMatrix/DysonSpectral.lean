module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Spectral Theorem and Conjugation Invariance on Dyson Hermitian Matrix Spaces

Spectral decomposition, unitary conjugation volume invariance, and spectral evaluation of the
regularized inverse-determinant path integral on `ProbabilityTheory.DysonHermMatrix` across the
three classical Dyson symmetry classes $\beta \in \{1, 2, 4\}$ (real symmetric, complex Hermitian,
and quaternion self-dual Hermitian), proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonConjLinearEquiv`: real linear equivalence on
  `DysonHermMatrix β N` induced by unitary conjugation $H \mapsto U H U^*$ for
  `U : DysonUnitaryGroup β N`.

## Main results

* `PaperLib.ProbabilityTheory.dysonConjLinearEquiv_def` and
  `PaperLib.ProbabilityTheory.dysonConjLinearEquiv_coe`: evaluation lemmas for unitary conjugation.
* `PaperLib.ProbabilityTheory.measurePreserving_dysonConj`: unitary conjugation preserves the
  canonical Dyson Hermitian Lebesgue volume measure `dysonHermVolume β N`.
* `PaperLib.ProbabilityTheory.exists_dysonUnitaryGroup_conj_dysonDiagBlock`: Dyson spectral
  theorem (including Kramers degeneracy for $\beta = 4$).
* `PaperLib.ProbabilityTheory.dysonDetInvShift_eval_spectral`: spectral evaluation of the
  regularized inverse-determinant path integral on `DysonHermMatrix β N`.

## References

* F. J. Dyson, *The threefold way: Algebraic structure of symmetry groups and ensembles in quantum
  mechanics*, J. Math. Phys. **3** (1962), 1199--1215.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics **142**, Elsevier, 2004.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs **34**,
  Princeton University Press, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Section 1: Unitary Conjugation Equivalence and Measure Preservation -/

private abbrev DysonMat (β : DysonIndex) (N : ℕ) : Type :=
  Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ

private lemma conj_mem_dysonHerm (β : DysonIndex) {N : ℕ}
    (U : DysonUnitaryGroup β N) (H : DysonHermMatrix β N) :
    (U : DysonMat β N) * (H : DysonMat β N) * star (U : DysonMat β N) ∈
      dysonHermSubmodule β N := by
  let Um : DysonMat β N := U; let Hm : DysonMat β N := H
  rw [mem_dysonHermSubmodule_iff]; refine ⟨?_, ?_⟩
  · change (Um * Hm * star Um)ᴴ = Um * Hm * star Um
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    change (star Um)ᴴ * (Hmᴴ * Umᴴ) = Um * Hm * star Um
    rw [H.isHermitian.eq, ← Matrix.star_eq_conjTranspose, star_star,
      ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  · rcases β.eq_cases with rfl | rfl | rfl
    · have hUmem := DysonUnitaryGroup.mem_carrier_iff.mp U.2
      rw [dysonUnitaryCarrier_def] at hUmem; simp only [DysonIndex.orthogonal_val,
        ↓reduceIte] at hUmem
      have hstarUt : (star Um)ᵀ = Um := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_transpose, hUmem.2]
      have hUstarT : Umᵀ = star Um := by
        rw [← Matrix.transpose_inj, Matrix.transpose_transpose]; exact hstarUt.symm
      change IsDysonSelfDual DysonIndex.orthogonal N (Um * Hm * star Um)
      rw [isDysonSelfDual_orthogonal_iff, Matrix.transpose_mul, Matrix.transpose_mul, hstarUt,
        (isDysonSelfDual_orthogonal_iff Hm).mp H.isDysonSelfDual, hUstarT, Matrix.mul_assoc]
    · exact isDysonSelfDual_unitary _
    · have hUmem := DysonUnitaryGroup.mem_carrier_iff.mp U.2
      rw [dysonUnitaryCarrier_def] at hUmem; simp only [DysonIndex.symplectic_val,
        ↓reduceIte] at hUmem
      let J := dysonSymplecticForm DysonIndex.symplectic N
      have hUsymp : Um * J * Umᵀ = J := hUmem.2
      have hJT : Jᵀ = -J := by
        dsimp only [J]; rw [dysonSymplecticForm_transpose, DysonIndex.symplectic_val]; simp
      have hJsq : J * J = -1 := by
        dsimp only [J]; rw [dysonSymplecticForm_sq, DysonIndex.symplectic_val]; simp
      have hJtJ : Jᵀ * J = 1 := by rw [hJT, neg_mul, hJsq, neg_neg]
      have hUtstar : Umᵀ * (star Um)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, DysonUnitaryGroup.star_mul_self U, Matrix.transpose_one]
      have hstarUt : (star Um)ᵀ = J * Um * Jᵀ := by
        calc (star Um)ᵀ = Jᵀ * (Um * J * Umᵀ) * (star Um)ᵀ := by rw [hUsymp, hJtJ, Matrix.one_mul]
          _ = Jᵀ * Um * J * (Umᵀ * (star Um)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = J * Um * Jᵀ := by rw [hUtstar, Matrix.mul_one, hJT]; simp
      have hUT : Umᵀ = Jᵀ * star Um * J := by
        calc Umᵀ = Jᵀ * ((star Um * Um) * J * Umᵀ) := by
              rw [DysonUnitaryGroup.star_mul_self U, Matrix.one_mul, ← Matrix.mul_assoc, hJtJ,
                Matrix.one_mul]
          _ = Jᵀ * star Um * (Um * J * Umᵀ) := by simp only [Matrix.mul_assoc]
          _ = Jᵀ * star Um * J := by rw [hUsymp]
      have hJTsq : Jᵀ * Jᵀ = -1 := by rw [hJT, neg_mul, mul_neg, neg_neg, hJsq]
      change IsDysonSelfDual DysonIndex.symplectic N (Um * Hm * star Um)
      rw [isDysonSelfDual_symplectic_iff, Matrix.transpose_mul, Matrix.transpose_mul, hstarUt,
        (isDysonSelfDual_symplectic_iff Hm).mp H.isDysonSelfDual, hUT]
      calc J * Um * Jᵀ * (J * Hm * Jᵀ * (Jᵀ * star Um * J))
          = J * Um * (Jᵀ * J) * Hm * (Jᵀ * Jᵀ) * star Um * J := by simp only [Matrix.mul_assoc]
        _ = J * (Um * Hm * star Um) * Jᵀ := by
              rw [hJtJ, hJTsq, hJT]
              simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Real linear equivalence given by unitary conjugation $H \mapsto U H U^{*}$ on
`DysonHermMatrix β N` for `U : DysonUnitaryGroup β N`. -/
def dysonConjLinearEquiv (β : DysonIndex) (N : ℕ) (U : DysonUnitaryGroup β N) :
    DysonHermMatrix β N ≃ₗ[ℝ] DysonHermMatrix β N where
  toFun H :=
    ⟨(U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ),
      by exact conj_mem_dysonHerm β U H⟩
  invFun H :=
    ⟨((U⁻¹ : DysonUnitaryGroup β N) : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        star ((U⁻¹ : DysonUnitaryGroup β N) :
          Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ),
      by exact conj_mem_dysonHerm β U⁻¹ H⟩
  map_add' H₁ H₂ := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c H := by ext i j; simp
  left_inv H := by
    apply Subtype.ext; change ((U⁻¹ : DysonUnitaryGroup β N) : DysonMat β N) *
      ((U : DysonMat β N) * (H : DysonMat β N) * star (U : DysonMat β N)) *
      star ((U⁻¹ : DysonUnitaryGroup β N) : DysonMat β N) = (H : DysonMat β N)
    rw [DysonUnitaryGroup.coe_inv, star_star]
    simp only [Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self U, Matrix.mul_one]
    rw [← Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
  right_inv H := by
    apply Subtype.ext; change (U : DysonMat β N) * (((U⁻¹ : DysonUnitaryGroup β N) : DysonMat β N) *
      (H : DysonMat β N) * star ((U⁻¹ : DysonUnitaryGroup β N) : DysonMat β N)) *
      star (U : DysonMat β N) = (H : DysonMat β N)
    rw [DysonUnitaryGroup.coe_inv, star_star]
    simp only [Matrix.mul_assoc, DysonUnitaryGroup.mul_star_self U, Matrix.mul_one]
    rw [← Matrix.mul_assoc, DysonUnitaryGroup.mul_star_self U, Matrix.one_mul]

theorem dysonConjLinearEquiv_def (β : DysonIndex) (N : ℕ) (U : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) :
    ((dysonConjLinearEquiv β N U H : DysonHermMatrix β N) :
        Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by rfl

@[simp] theorem dysonConjLinearEquiv_coe (β : DysonIndex) (N : ℕ) (U : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) :
    ((dysonConjLinearEquiv β N U H : DysonHermMatrix β N) :
        Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by rfl

private def weightScalingEquiv (β : DysonIndex) (N : ℕ) :
    (Fin (β.realDimHerm N) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (β.realDimHerm N)) where
  toFun x := WithLp.toLp 2 fun i ↦ Real.sqrt (dysonHermTraceWeight β N i) * x i
  invFun y i := (Real.sqrt (dysonHermTraceWeight β N i))⁻¹ * y i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by ext i; simp [(Real.sqrt_pos.mpr (dysonHermTraceWeight_pos β N i)).ne']
  right_inv y := by ext i; simp [(Real.sqrt_pos.mpr (dysonHermTraceWeight_pos β N i)).ne']

private lemma abs_det_linearIsometryEquiv {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    |LinearMap.det T.toLinearMap| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b T.toLinearMap
  have horth : Mᵀ * M = 1 := by
    ext i j; rw [Matrix.mul_apply]
    have hM : ∀ k r, M k r = T (EuclideanSpace.basisFun (Fin m) ℝ r) k := fun k r ↦ by
      simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    simp_rw [Matrix.transpose_apply, hM]
    have hinner : (∑ k : Fin m, T (EuclideanSpace.basisFun (Fin m) ℝ i) k *
        T (EuclideanSpace.basisFun (Fin m) ℝ j) k) =
        ⟪T (EuclideanSpace.basisFun (Fin m) ℝ i), T (EuclideanSpace.basisFun (Fin m) ℝ j)⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hinner, T.inner_map_map,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal i j]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = Mᵀ.det * M.det := by rw [sq, Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [horth, Matrix.det_one]
  rw [← LinearMap.det_toMatrix b T.toLinearMap]
  change |M.det| = 1
  rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]

/-- Unitary conjugation by `U : DysonUnitaryGroup β N` preserves the canonical Lebesgue volume
measure `dysonHermVolume β N` on `DysonHermMatrix β N`. -/
theorem measurePreserving_dysonConj (β : DysonIndex) (N : ℕ) (U : DysonUnitaryGroup β N) :
    MeasurePreserving (dysonConjLinearEquiv β N U) (dysonHermVolume β N) (dysonHermVolume β N) := by
  let e := DysonHermMatrix.coordEquiv β N
  let L := e.symm.trans ((dysonConjLinearEquiv β N U).trans e)
  let W := weightScalingEquiv β N
  let Tlin := W.symm.trans (L.trans W)
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin (β.realDimHerm N)), ‖Tlin x‖ = ‖x‖ := by
    intro x; let H := e.symm (W.symm x)
    have hnorm_sq : ∀ A : DysonHermMatrix β N,
        ‖W (e A)‖ ^ 2 = (Matrix.trace ((A : DysonMat β N) * (A : DysonMat β N))).re := by
      intro A
      rw [EuclideanSpace.norm_sq_eq, DysonHermMatrix.trace_mul_eq_sum_coordEquiv, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [W, weightScalingEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.ofReal_re, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (dysonHermTraceWeight_pos β N i).le]; ring
    have htr : Matrix.trace (((dysonConjLinearEquiv β N U H : DysonHermMatrix β N) :
          DysonMat β N) * ((dysonConjLinearEquiv β N U H : DysonHermMatrix β N) : DysonMat β N)) =
        Matrix.trace ((H : DysonMat β N) * (H : DysonMat β N)) := by
      let Um : DysonMat β N := U; let Hm : DysonMat β N := H
      rw [dysonConjLinearEquiv_coe]
      change Matrix.trace ((Um * Hm * star Um) * (Um * Hm * star Um)) = Matrix.trace (Hm * Hm)
      have h1 : (Um * Hm * star Um) * (Um * Hm * star Um) = Um * (Hm * Hm) * star Um := by
        calc (Um * Hm * star Um) * (Um * Hm * star Um)
            = Um * Hm * (star Um * Um) * Hm * star Um := by simp only [Matrix.mul_assoc]
          _ = Um * (Hm * Hm) * star Um := by
                rw [DysonUnitaryGroup.star_mul_self U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm (Um * (Hm * Hm)) (star Um), ← Matrix.mul_assoc,
        DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
    have hsq : ‖Tlin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [show Tlin x = W (e (dysonConjLinearEquiv β N U H)) by simp [Tlin, L, H],
        show x = W (e H) by simp [H], hnorm_sq, hnorm_sq, htr]
    nlinarith [norm_nonneg (Tlin x), norm_nonneg x]
  let Tiso : EuclideanSpace ℝ (Fin (β.realDimHerm N)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (β.realDimHerm N)) := { Tlin with norm_map' := hnorm }
  have hdet_abs : |LinearMap.det L.toLinearMap| = 1 := by
    have hcomp : Tiso.toLinearMap = W.toLinearMap ∘ₗ L.toLinearMap ∘ₗ W.symm.toLinearMap := by
      ext x; rfl
    rw [← LinearMap.det_conj L.toLinearMap W, ← hcomp]
    exact abs_det_linearIsometryEquiv Tiso
  have hdet_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs
  have hL_map : Measure.map L volume = volume := by
    have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := L.toLinearMap) hdet_ne
    rwa [abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  have hcont_conj : Continuous (dysonConjLinearEquiv β N U) :=
    (dysonConjLinearEquiv β N U).continuous_of_finiteDimensional
  have hcont_L : Continuous L := L.continuous_of_finiteDimensional
  refine ⟨hcont_conj.measurable, ?_⟩
  rw [dysonHermVolume_def, Measure.map_map hcont_conj.measurable
    (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable]
  change Measure.map ((dysonConjLinearEquiv β N U) ∘ e.symm) volume = Measure.map e.symm volume
  rw [show ((dysonConjLinearEquiv β N U) ∘ e.symm) = e.symm ∘ L by ext x; simp [L],
    ← Measure.map_map (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable
      hcont_L.measurable, hL_map]

/-! ### Section 2: Dyson Spectral Theorem -/

private lemma exists_spectral_orthogonal (N : ℕ) (H : DysonHermMatrix DysonIndex.orthogonal N) :
    ∃ (U : DysonUnitaryGroup DysonIndex.orthogonal N) (r : Fin N → ℝ),
      (H : DysonMat DysonIndex.orthogonal N) = (U : DysonMat DysonIndex.orthogonal N) *
        dysonDiagBlock DysonIndex.orthogonal (fun i ↦ (r i : ℂ)) *
        star (U : DysonMat DysonIndex.orthogonal N) := by
  let e : Fin N ≃ Fin (DysonIndex.orthogonal.gamma2 * N) :=
    (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).symm
  let Hm : DysonMat DysonIndex.orthogonal N := H
  have hHt : Hmᵀ = Hm := (isDysonSelfDual_orthogonal_iff Hm).mp H.isDysonSelfDual
  have hHim : ∀ i j, (Hm i j).im = 0 := fun i j ↦ by
    have h1 : star (Hm j i) = Hm i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun H.isHermitian.eq i) j
    have h2 : Hm j i = Hm i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hHt i) j
    rwa [h2, Complex.star_def, Complex.conj_eq_iff_im] at h1
  let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (Hm (e i) (e j)).re
  have hR : R.IsHermitian := by
    change Rᴴ = R; ext i j
    simp only [R, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [show Hm (e j) (e i) = Hm (e i) (e j) by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hHt (e i)) (e j)]
  let Q : Matrix (Fin N) (Fin N) ℝ := hR.eigenvectorUnitary; let r : Fin N → ℝ := hR.eigenvalues
  have hQQ : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hR.eigenvectorUnitary.2
  have hspec : R = Q * Matrix.diagonal r * Qᵀ := by
    simpa [Q, r, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hR.spectral_theorem
  let Um : DysonMat DysonIndex.orthogonal N := Matrix.reindex e e (Q.map Complex.ofRealHom)
  have hUstar : star Um = Matrix.reindex e e (Qᵀ.map Complex.ofRealHom) := by
    ext i j; simp [Um, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hUmem : Um ∈ DysonUnitaryGroup DysonIndex.orthogonal N := by
    rw [DysonUnitaryGroup.mem_carrier_iff, dysonUnitaryCarrier_def]; refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, hUstar]
      change Matrix.reindexAlgEquiv ℂ ℂ e (Complex.ofRealHom.mapMatrix Q) *
        Matrix.reindexAlgEquiv ℂ ℂ e (Complex.ofRealHom.mapMatrix Qᵀ) = 1
      rw [← map_mul, ← map_mul, hQQ, map_one, map_one]
    · simp only [DysonIndex.orthogonal_val, ↓reduceIte]
      ext i j; simp [Um, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine ⟨⟨Um, hUmem⟩, r, ?_⟩
  have hD : dysonDiagBlock DysonIndex.orthogonal (fun i ↦ (r i : ℂ)) =
      Matrix.reindex e e ((Matrix.diagonal r).map Complex.ofRealHom) := by
    ext i j; rw [dysonDiagBlock_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij; have hlt : i.1 < N := by simpa [DysonIndex.gamma2_orthogonal] using i.isLt
      simp only [Matrix.diagonal_apply_eq]; congr 2; ext
      change i.1 % N = (e.symm i).1; rw [Nat.mod_eq_of_lt hlt]; rfl
    · simp [hij, e.symm.injective.ne hij]
  have hHm_eq : Hm = Matrix.reindex e e (R.map Complex.ofRealHom) := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, R,
      Matrix.of_apply, Equiv.apply_symm_apply]; exact Complex.ext rfl (hHim i j)
  change Hm = Um * dysonDiagBlock DysonIndex.orthogonal (fun i ↦ (r i : ℂ)) * star Um
  rw [hHm_eq, hD, hUstar]
  change Matrix.reindexAlgEquiv ℂ ℂ e (Complex.ofRealHom.mapMatrix R) =
    Matrix.reindexAlgEquiv ℂ ℂ e (Complex.ofRealHom.mapMatrix Q) *
    Matrix.reindexAlgEquiv ℂ ℂ e (Complex.ofRealHom.mapMatrix (Matrix.diagonal r)) *
    Matrix.reindexAlgEquiv ℂ ℂ e (Complex.ofRealHom.mapMatrix Qᵀ)
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hspec]

private lemma exists_spectral_unitary (N : ℕ) (H : DysonHermMatrix DysonIndex.unitary N) :
    ∃ (U : DysonUnitaryGroup DysonIndex.unitary N) (r : Fin N → ℝ),
      (H : DysonMat DysonIndex.unitary N) = (U : DysonMat DysonIndex.unitary N) *
        dysonDiagBlock DysonIndex.unitary (fun i ↦ (r i : ℂ)) *
        star (U : DysonMat DysonIndex.unitary N) := by
  let e : Fin N ≃ Fin (DysonIndex.unitary.gamma2 * N) :=
    (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).symm
  let Um : DysonMat DysonIndex.unitary N := H.isHermitian.eigenvectorUnitary
  have hUmem : Um ∈ DysonUnitaryGroup DysonIndex.unitary N := by
    rw [DysonUnitaryGroup.mem_carrier_iff, dysonUnitaryCarrier_def]
    exact ⟨H.isHermitian.eigenvectorUnitary.2, by simp [DysonIndex.unitary_val]⟩
  let r : Fin N → ℝ := fun i ↦ H.isHermitian.eigenvalues (e i)
  refine ⟨⟨Um, hUmem⟩, r, ?_⟩
  have hD : dysonDiagBlock DysonIndex.unitary (fun i ↦ (r i : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ H.isHermitian.eigenvalues) := by
    ext i j; rw [dysonDiagBlock_def]; by_cases hij : i = j
    · subst hij; have hlt : i.1 < N := by simpa [DysonIndex.gamma2_unitary] using i.isLt
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, r]
      congr 2; ext; simpa [e] using Nat.mod_eq_of_lt hlt
    · simp [hij]
  rw [hD]; simpa [Um, Unitary.conjStarAlgAut_apply] using H.isHermitian.spectral_theorem

private lemma star_symplecticJ_mulVec (N : ℕ) (v : Fin (2 * N) → ℂ) :
    star (dysonSymplecticJ N *ᵥ star v) = dysonSymplecticJ N *ᵥ v := by
  have hJmap : (dysonSymplecticJ N).map star = dysonSymplecticJ N := by
    rw [← Matrix.transpose_inj, show ((dysonSymplecticJ N).map star)ᵀ = star (dysonSymplecticJ N)
      by ext i j; simp [Matrix.star_apply], dysonSymplecticJ_star, dysonSymplecticJ_transpose]
  ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show star (dysonSymplecticJ N i j) = dysonSymplecticJ N i j by
    simpa [Matrix.map_apply] using congrFun (congrFun hJmap i) j]

private def kramersMap (N : ℕ) (v : EuclideanSpace ℂ (Fin (2 * N))) :
    EuclideanSpace ℂ (Fin (2 * N)) :=
  WithLp.toLp 2 (dysonSymplecticJ N *ᵥ star (WithLp.ofLp v))

private lemma kramersMap_smul (N : ℕ) (c : ℂ) (v : EuclideanSpace ℂ (Fin (2 * N))) :
    kramersMap N (c • v) = (star c) • kramersMap N v := by
  ext i; simp [kramersMap, Matrix.mulVec_smul]

private lemma kramersMap_kramersMap (N : ℕ) (v : EuclideanSpace ℂ (Fin (2 * N))) :
    kramersMap N (kramersMap N v) = -v := by
  ext i
  simp only [kramersMap, WithLp.ofLp_toLp, star_symplecticJ_mulVec, Matrix.mulVec_mulVec,
    dysonSymplecticJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, PiLp.neg_apply]

private lemma inner_kramersMap_kramersMap (N : ℕ) (u v : EuclideanSpace ℂ (Fin (2 * N))) :
    ⟪kramersMap N u, kramersMap N v⟫_ℂ = ⟪v, u⟫_ℂ := by
  have hJtJ : (dysonSymplecticJ N)ᵀ * dysonSymplecticJ N = 1 := by
    rw [dysonSymplecticJ_transpose, Matrix.neg_mul, dysonSymplecticJ_sq, neg_neg]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (WithLp.ofLp (kramersMap N v)) (star (WithLp.ofLp (kramersMap N u))) =
    dotProduct (WithLp.ofLp u) (star (WithLp.ofLp v))
  simp only [kramersMap, WithLp.ofLp_toLp, star_symplecticJ_mulVec]
  rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hJtJ, Matrix.vecMul_one]

private lemma inner_self_kramersMap (N : ℕ) (v : EuclideanSpace ℂ (Fin (2 * N))) :
    ⟪v, kramersMap N v⟫_ℂ = 0 := by
  have h1 := inner_kramersMap_kramersMap N (kramersMap N v) v
  rw [kramersMap_kramersMap, inner_neg_left] at h1
  exact CharZero.eq_neg_self_iff.mp h1.symm

private lemma inner_kramersMap_eq_zero_iff (N : ℕ) (u v : EuclideanSpace ℂ (Fin (2 * N))) :
    ⟪u, kramersMap N v⟫_ℂ = 0 ↔ ⟪kramersMap N u, v⟫_ℂ = 0 := by
  have h1 := inner_kramersMap_kramersMap N (kramersMap N u) v
  rw [kramersMap_kramersMap, inner_neg_left] at h1
  constructor <;> intro h
  · have h2 : ⟪v, kramersMap N u⟫_ℂ = 0 := by rw [← h1, h, neg_zero]
    rw [← inner_conj_symm, h2, map_zero]
  · have h2 : ⟪v, kramersMap N u⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
    rw [h2] at h1; exact neg_eq_zero.mp h1

private lemma kramersMap_comm_mulVec (N : ℕ) {M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ}
    (hH : M.IsHermitian) (hSD : Mᵀ = dysonSymplecticJ N * M * (dysonSymplecticJ N)ᵀ)
    (u : EuclideanSpace ℂ (Fin (2 * N))) :
    WithLp.toLp 2 (M *ᵥ WithLp.ofLp (kramersMap N u)) =
      kramersMap N (WithLp.toLp 2 (M *ᵥ WithLp.ofLp u)) := by
  have hMJ : M * dysonSymplecticJ N = dysonSymplecticJ N * Mᵀ := by
    rw [hSD, dysonSymplecticJ_transpose, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (dysonSymplecticJ N) (dysonSymplecticJ N) M,
      dysonSymplecticJ_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg]
  have hMstar : M.map star = Mᵀ := by
    have h1 : Mᴴ = (M.map star)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [← Matrix.transpose_inj, ← h1, hH.eq, Matrix.transpose_transpose]
  have hstarMu : star (M *ᵥ WithLp.ofLp u) = Mᵀ *ᵥ star (WithLp.ofLp u) := by
    ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show star (M i j) = Mᵀ i j by
      simpa [Matrix.map_apply] using congrFun (congrFun hMstar i) j]
  ext i
  simp only [kramersMap, WithLp.ofLp_toLp, hstarMu, Matrix.mulVec_mulVec, hMJ]

private lemma exists_kramers_eigenvectors (N : ℕ) (M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)
    (hH : M.IsHermitian) (hSD : Mᵀ = dysonSymplecticJ N * M * (dysonSymplecticJ N)ᵀ) :
    ∀ k ≤ N,
      ∃ (v : Fin k → EuclideanSpace ℂ (Fin (2 * N))) (r : Fin k → ℝ),
        (∀ j, WithLp.toLp 2 (M *ᵥ WithLp.ofLp (v j)) = (r j : ℂ) • v j) ∧
        (∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) ∧
        (∀ i j, ⟪v i, kramersMap N (v j)⟫_ℂ = 0) := by
  let T : EuclideanSpace ℂ (Fin (2 * N)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 * N)) :=
    Matrix.toEuclideanLin M
  have hT_symm : T.IsSymmetric := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (WithLp.ofLp y) (star (M *ᵥ WithLp.ofLp x)) =
      dotProduct (M *ᵥ WithLp.ofLp y) (star (WithLp.ofLp x))
    rw [Matrix.star_mulVec, hH.eq, dotProduct_comm (WithLp.ofLp y), ← Matrix.dotProduct_mulVec,
      dotProduct_comm]
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨v, r, hv_eig, hv_orth, hv_kram⟩ := ih (Nat.le_of_succ_le hk)
    let gen : Fin k ⊕ Fin k → EuclideanSpace ℂ (Fin (2 * N)) :=
      Sum.elim v (fun j ↦ kramersMap N (v j))
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) := Submodule.span ℂ (Set.range gen)
    have hS_inv : ∀ s ∈ S, T s ∈ S := by
      intro s hs
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
        (fun c x _ hx ↦ by rw [map_smul]; exact S.smul_mem c hx) hs
      rintro _ ⟨j | j, rfl⟩
      · change WithLp.toLp 2 (M *ᵥ WithLp.ofLp (v j)) ∈ S
        rw [hv_eig j]; exact S.smul_mem _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
      · change WithLp.toLp 2 (M *ᵥ WithLp.ofLp (kramersMap N (v j))) ∈ S
        rw [kramersMap_comm_mulVec N hH hSD, hv_eig j, kramersMap_smul, Complex.star_def,
          Complex.conj_ofReal]
        exact S.smul_mem _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    have hSorth_inv : ∀ u ∈ Sᗮ, T u ∈ Sᗮ := fun u hu ↦ by
      rw [Submodule.mem_orthogonal] at hu ⊢
      intro s hs; rw [← hT_symm s u]; exact hu (T s) (hS_inv s hs)
    have hS_finrank : Module.finrank ℂ S ≤ 2 * k := by
      calc Module.finrank ℂ S = Set.finrank ℂ (Set.range gen) := rfl
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := finrank_range_le_card gen
        _ = 2 * k := by simp [two_mul]
    have hSorth_pos : 0 < Module.finrank ℂ Sᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal S
      have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin (2 * N))) = 2 * N := by simp
      omega
    let Tsub : Sᗮ →ₗ[ℂ] Sᗮ := T.restrict hSorth_inv
    have hTsub_symm : Tsub.IsSymmetric := fun x y ↦ hT_symm x.1 y.1
    let idx0 : Fin (Module.finrank ℂ Sᗮ) := ⟨0, hSorth_pos⟩
    let u0 : Sᗮ := hTsub_symm.eigenvectorBasis rfl idx0
    let lam0 : ℝ := hTsub_symm.eigenvalues rfl idx0
    let vnew : EuclideanSpace ℂ (Fin (2 * N)) := u0.1
    have hvnew_eig : WithLp.toLp 2 (M *ᵥ WithLp.ofLp vnew) = (lam0 : ℂ) • vnew := by
      have hT_apply : ∀ u, T u = WithLp.toLp 2 (M *ᵥ WithLp.ofLp u) := fun _ ↦ rfl
      have h := congrArg Subtype.val (hTsub_symm.apply_eigenvectorBasis rfl idx0)
      simpa only [Tsub, LinearMap.restrict_apply, SetLike.val_smul, vnew, u0, lam0,
        hT_apply, RCLike.ofReal_eq_complex_ofReal] using h
    have hvnew_norm : ⟪vnew, vnew⟫_ℂ = 1 := by
      have h := orthonormal_iff_ite.mp (hTsub_symm.eigenvectorBasis rfl).orthonormal idx0 idx0
      simpa only [↓reduceIte, Submodule.coe_inner] using h
    have hvnew_orth_v : ∀ j : Fin k, ⟪v j, vnew⟫_ℂ = 0 := fun j ↦
      (Submodule.mem_orthogonal S vnew).mp u0.2 (v j) (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
    have hvnew_orth_kv : ∀ j : Fin k, ⟪kramersMap N (v j), vnew⟫_ℂ = 0 := fun j ↦
      (Submodule.mem_orthogonal S vnew).mp u0.2 (kramersMap N (v j))
        (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    refine ⟨Fin.snoc v vnew, Fin.snoc r lam0, ?_, ?_, ?_⟩
    · intro j; refine Fin.lastCases ?_ (fun i ↦ by simpa using hv_eig i) j
      simpa using hvnew_eig
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.lastCases (by simpa using hvnew_norm) (fun j' ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte]
        rw [← inner_conj_symm, hvnew_orth_v j', map_zero]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne, ↓reduceIte]
        exact hvnew_orth_v i'
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]; exact hv_orth i' j'
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.lastCases (by simpa using inner_self_kramersMap N vnew) (fun j' ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [← inner_conj_symm, hvnew_orth_kv j', map_zero]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (inner_kramersMap_eq_zero_iff N (v i') vnew).mpr (hvnew_orth_kv i')
      · simp only [Fin.snoc_castSucc]; exact hv_kram i' j'

private lemma exists_spectral_symplectic (N : ℕ) (H : DysonHermMatrix DysonIndex.symplectic N) :
    ∃ (U : DysonUnitaryGroup DysonIndex.symplectic N) (r : Fin N → ℝ),
      (H : DysonMat DysonIndex.symplectic N) =
        (U : DysonMat DysonIndex.symplectic N) *
          dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ)) *
          star (U : DysonMat DysonIndex.symplectic N) := by
  let e : Fin (2 * N) ≃ Fin (DysonIndex.symplectic.gamma2 * N) :=
    finCongr (by rw [DysonIndex.gamma2_symplectic])
  let Hm : DysonMat DysonIndex.symplectic N := H
  let M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := Matrix.reindex e.symm e.symm Hm
  have hH : M.IsHermitian := by
    change (Matrix.reindex e.symm e.symm Hm)ᴴ = Matrix.reindex e.symm e.symm Hm
    rw [Matrix.conjTranspose_reindex, H.isHermitian.eq]
  have hJe : Matrix.reindex e e (dysonSymplecticJ N) =
      dysonSymplecticForm DysonIndex.symplectic N := by
    rw [dysonSymplecticForm_def]; simp only [DysonIndex.symplectic_val, ↓reduceDIte]; rfl
  have hSD : Mᵀ = dysonSymplecticJ N * M * (dysonSymplecticJ N)ᵀ := by
    have h1 := congrArg (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
      ((isDysonSelfDual_symplectic_iff Hm).mp H.isDysonSelfDual)
    simp only [map_mul, Matrix.coe_reindexAlgEquiv] at h1
    have hJinv : Matrix.reindex e.symm e.symm (dysonSymplecticForm DysonIndex.symplectic N) =
        dysonSymplecticJ N := by rw [← hJe]; ext a b; simp
    rw [← Matrix.transpose_reindex, hJinv,
      show Matrix.reindex e.symm e.symm (dysonSymplecticForm DysonIndex.symplectic N)ᵀ =
        (dysonSymplecticJ N)ᵀ by rw [← Matrix.transpose_reindex, hJinv]] at h1
    exact h1
  obtain ⟨v, r, hv_eig, hv_orth, hv_kram⟩ := exists_kramers_eigenvectors N M hH hSD N le_rfl
  let col : Fin (2 * N) → EuclideanSpace ℂ (Fin (2 * N)) :=
    fun a ↦ Sum.elim v (fun j ↦ kramersMap N (v j)) ((dysonSplitEquiv N).symm a)
  let Um : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := Matrix.of fun i a ↦ col a i
  have hU_unitary : Um ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b; rw [Matrix.mul_apply]
    have hinner : (∑ i : Fin (2 * N), (star Um) a i * Um i b) = ⟪col a, col b⟫_ℂ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Um, Matrix.star_apply, mul_comm]
    rw [hinner]
    rcases ha : (dysonSplitEquiv N).symm a with i | i <;>
      rcases hb : (dysonSplitEquiv N).symm b with j | j
    · have hab : a = b ↔ i = j := by rw [← (dysonSplitEquiv N).symm.injective.eq_iff, ha, hb]; simp
      simp [col, ha, hb, hv_orth, Matrix.one_apply, hab]
    · have hab : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
      simp [col, ha, hb, hv_kram, hab]
    · have hab : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
      simp only [col, ha, hb, Sum.elim_inr, Sum.elim_inl, Matrix.one_apply, hab, ↓reduceIte]
      rw [← inner_conj_symm, hv_kram j i, map_zero]
    · have hab : a = b ↔ i = j := by rw [← (dysonSplitEquiv N).symm.injective.eq_iff, ha, hb]; simp
      simp only [col, ha, hb, Sum.elim_inr, inner_kramersMap_kramersMap, hv_orth, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [hab.mpr rfl]
      · simp [Ne.symm hij, mt hab.mp hij]
  have hU_mul_J : Um * dysonSymplecticJ N = dysonSymplecticJ N * Um.map star := by
    ext i b; rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [show (∑ c : Fin (2 * N), dysonSymplecticJ N i c * (Um.map star) c b) =
      kramersMap N (col b) i by simp [kramersMap, Matrix.mulVec, dotProduct, Um]]
    have hsum_eq : (∑ c : Fin (2 * N), Um i c * dysonSymplecticJ N c b) =
        ∑ x : Fin N ⊕ Fin N, Um i (dysonSplitEquiv N x) *
          Matrix.J (Fin N) ℂ x ((dysonSplitEquiv N).symm b) := by
      rw [← Equiv.sum_comp (dysonSplitEquiv N)]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp [dysonSymplecticJ_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hsum_eq, Fintype.sum_sum_type]
    rcases hb : (dysonSplitEquiv N).symm b with j | j
    · simp only [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [Um, col, hb]
    · simp only [Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.one_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_neg,
        mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [Um, col, hb, kramersMap_kramersMap]
  have hU_symp : Um * dysonSymplecticJ N * Umᵀ = dysonSymplecticJ N := by
    have h2 := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp hU_unitary)
    rw [Matrix.transpose_mul, Matrix.transpose_one,
      show (star Um)ᵀ = Um.map star by ext i j; simp [Matrix.star_apply]] at h2
    rw [hU_mul_J, Matrix.mul_assoc, h2, Matrix.mul_one]
  let Umat : Matrix (Fin (DysonIndex.symplectic.gamma2 * N)) _ ℂ := Matrix.reindex e e Um
  have hUstar : star Umat = Matrix.reindex e e (star Um) := by
    ext i j; simp [Umat, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hUmem : Umat ∈ DysonUnitaryGroup DysonIndex.symplectic N := by
    rw [DysonUnitaryGroup.mem_carrier_iff, dysonUnitaryCarrier_def]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, hUstar]
      change Matrix.reindexAlgEquiv ℂ ℂ e Um * Matrix.reindexAlgEquiv ℂ ℂ e (star Um) = 1
      rw [← map_mul, Matrix.mem_unitaryGroup_iff.mp hU_unitary, map_one]
    · simp only [DysonIndex.symplectic_val, ↓reduceIte]
      rw [← hJe, show Umatᵀ = Matrix.reindex e e Umᵀ by rw [Matrix.transpose_reindex]]
      change Matrix.reindexAlgEquiv ℂ ℂ e Um * Matrix.reindexAlgEquiv ℂ ℂ e (dysonSymplecticJ N) *
        Matrix.reindexAlgEquiv ℂ ℂ e Umᵀ = Matrix.reindexAlgEquiv ℂ ℂ e (dysonSymplecticJ N)
      rw [← map_mul, ← map_mul, hU_symp]
  refine ⟨⟨Umat, hUmem⟩, r, ?_⟩
  let D2 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.diagonal fun a : Fin (2 * N) ↦ r ⟨a.1 % N, Nat.mod_lt a.1
      (Nat.pos_of_ne_zero fun hN ↦ Nat.not_lt_zero a.1 (by simpa [hN] using a.isLt))⟩
  have hMD : M * Um = Um * D2 := by
    ext i a; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    change (M *ᵥ WithLp.ofLp (col a)) i = _
    have hN : 0 < N := Nat.pos_of_ne_zero fun hN ↦ Nat.not_lt_zero a.1 (by simpa [hN] using a.isLt)
    rcases ha : (dysonSplitEquiv N).symm a with j | j
    · have ha_eq : a = dysonSplitEquiv N (Sum.inl j) := (Equiv.symm_apply_eq _).mp ha
      have hidx : (⟨a.1 % N, Nat.mod_lt a.1 hN⟩ : Fin N) = j := Fin.ext <| by
        change a.1 % N = j.1; rw [ha_eq, dysonSplitEquiv_inl_val, Nat.mod_eq_of_lt j.isLt]
      have heig := congrArg (fun x : EuclideanSpace ℂ (Fin (2 * N)) ↦ x i) (hv_eig j)
      simpa [col, ha, Um, D2, hidx, mul_comm] using heig
    · have ha_eq : a = dysonSplitEquiv N (Sum.inr j) := (Equiv.symm_apply_eq _).mp ha
      have hidx : (⟨a.1 % N, Nat.mod_lt a.1 hN⟩ : Fin N) = j := Fin.ext <| by
        change a.1 % N = j.1
        rw [ha_eq, dysonSplitEquiv_inr_val, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
      have hk_eig : WithLp.toLp 2 (M *ᵥ WithLp.ofLp (kramersMap N (v j))) =
          (r j : ℂ) • kramersMap N (v j) := by
        rw [kramersMap_comm_mulVec N hH hSD, hv_eig j, kramersMap_smul, Complex.star_def,
          Complex.conj_ofReal]
      have heig := congrArg (fun x : EuclideanSpace ℂ (Fin (2 * N)) ↦ x i) hk_eig
      simpa [col, ha, Um, D2, hidx, mul_comm] using heig
  have hM_eq : M = Um * D2 * star Um := by
    calc M = M * (Um * star Um) := by rw [Matrix.mem_unitaryGroup_iff.mp hU_unitary, Matrix.mul_one]
      _ = Um * D2 * star Um := by rw [← Matrix.mul_assoc, hMD]
  have hD_eq : dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ)) =
      Matrix.reindex e e D2 := by
    ext i j; rw [dysonDiagBlock_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, D2]; rfl
    · simp [D2, hij, e.symm.injective.ne hij]
  change Hm = Umat * dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ)) * star Umat
  rw [show Hm = Matrix.reindex e e M by ext i j; simp [M], hD_eq, hUstar]
  change Matrix.reindexAlgEquiv ℂ ℂ e M = Matrix.reindexAlgEquiv ℂ ℂ e Um *
    Matrix.reindexAlgEquiv ℂ ℂ e D2 * Matrix.reindexAlgEquiv ℂ ℂ e (star Um)
  rw [← map_mul, ← map_mul, hM_eq]

/-- Spectral theorem for Dyson Hermitian matrices across all three symmetry classes
$\beta \in \{1, 2, 4\}$: every `H : DysonHermMatrix β N` is diagonalized by conjugation with an
element `U : DysonUnitaryGroup β N` into `dysonDiagBlock β (fun i ↦ (r i : ℂ))` for real
eigenvalues `r : Fin N → ℝ` (with Kramers multiplicity $2$ when $\beta = 4$). -/
theorem exists_dysonUnitaryGroup_conj_dysonDiagBlock (β : DysonIndex) (N : ℕ)
    (H : DysonHermMatrix β N) :
    ∃ (U : DysonUnitaryGroup β N) (r : Fin N → ℝ),
      (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
        (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
          dysonDiagBlock β (fun i ↦ (r i : ℂ)) *
          star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by
  rcases β.eq_cases with rfl | rfl | rfl
  · exact exists_spectral_orthogonal N H
  · exact exists_spectral_unitary N H
  · exact exists_spectral_symplectic N H

/-! ### Section 3: Spectral Evaluation of the Regularized Inverse-Determinant Path Integral -/

private lemma dysonDiagBlock_mul (β : DysonIndex) {d : ℕ} (f g : Fin d → ℂ) :
    dysonDiagBlock β f * dysonDiagBlock β g = dysonDiagBlock β (fun k ↦ f k * g k) := by
  rw [dysonDiagBlock_def, dysonDiagBlock_def, dysonDiagBlock_def, Matrix.diagonal_mul_diagonal]

private lemma integral_div_sub_I_mul {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t in (0 : ℝ)..1, ((x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) =
      Complex.I * (Complex.log ((ε : ℂ) - Complex.I * (x : ℂ)) - Complex.log (ε : ℂ)) := by
  have hz_ne : ∀ t : ℝ, (ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ) ≠ 0 := fun t ht ↦ by
    have hre := congrArg Complex.re ht; simp at hre; linarith
  have hcurve : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (ε : ℂ) - Complex.I * (s : ℂ) * (x : ℂ))
      (-Complex.I * (x : ℂ)) t := fun t ↦ by
    convert (hasDerivAt_const t (ε : ℂ)).sub
      ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (x : ℂ))) using 1
    · funext s; dsimp only [id, Pi.sub_apply]; ring
    · simp
  have hlogDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log ((ε : ℂ) - Complex.I * (s : ℂ) * (x : ℂ)))
        ((-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) t := fun t _ ↦
    (hcurve t).clog_real (by rw [Complex.mem_slitPlane_iff]; left; simp [hε])
  have hint_deriv : IntervalIntegrable (fun t : ℝ ↦
      (-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) volume 0 1 :=
    (Continuous.continuousOn (continuous_const.div (continuous_const.sub
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      hz_ne)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogDeriv hint_deriv
  have hrewrite : (fun t : ℝ ↦ (x : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) =
      fun t : ℝ ↦ Complex.I *
        ((-Complex.I * (x : ℂ)) / ((ε : ℂ) - Complex.I * (t : ℂ) * (x : ℂ))) := by
    ext t; rw [← mul_div_assoc]; congr 1
    calc (x : ℂ) = -(Complex.I * Complex.I) * (x : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = Complex.I * (-Complex.I * (x : ℂ)) := by ring
  rw [hrewrite, intervalIntegral.integral_const_mul]
  simpa [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_zero] using
    congrArg (fun z ↦ Complex.I * z) hftc

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      clear ih hf hks
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s' hms' ihs' =>
        simp_rw [Finset.sum_insert hms']
        exact (hs m (Finset.mem_insert_self m s')).add
          (ihs' fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hks]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum, ih hs]

/-- Spectral evaluation of the branch-cut-free regularized inverse-determinant path integral
$\det(-i(H + i\varepsilon I))^{-a/\gamma_1(\beta)}$ for a diagonalized Dyson Hermitian matrix
$H = U D_{\beta}(r) U^{*}$. -/
theorem dysonDetInvShift_eval_spectral (β : DysonIndex) (c a : ℕ) {ε : ℝ} (hε : 0 < ε)
    (U : DysonUnitaryGroup β c) (r : Fin c → ℝ) (H : DysonHermMatrix β c)
    (hH : (H : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) =
      (U : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
        dysonDiagBlock β (fun i ↦ (r i : ℂ)) *
        star (U : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)) :
    (((Real.rpow ε (-((β.gamma2 * c * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ)) *
      Complex.exp (((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I *
        ∫ t in (0 : ℝ)..1, Matrix.trace
          (((ε : ℂ) • 1 - (t : ℂ) • (Complex.I •
            (H : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))⁻¹ *
            (H : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ))) =
      ∏ k : Fin c,
        ((ε : ℂ) - Complex.I * (r k : ℂ)) ^ (-((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) := by
  let Um : DysonMat β c := U; let Dr := dysonDiagBlock β (fun i ↦ (r i : ℂ))
  have hz_ne : ∀ (t : ℝ) (k : Fin c), (ε : ℂ) - Complex.I * (t : ℂ) * (r k : ℂ) ≠ 0 := by
    intro t k ht; have hre := congrArg Complex.re ht; simp at hre; linarith
  have htr : ∀ t : ℝ, Matrix.trace (((ε : ℂ) • 1 - (t : ℂ) • (Complex.I • (H : DysonMat β c)))⁻¹ *
        (H : DysonMat β c)) =
      (β.gamma2 : ℂ) * ∑ k : Fin c, (r k : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (r k : ℂ)) := by
    intro t; let z : Fin c → ℂ := fun k ↦ (ε : ℂ) - Complex.I * (t : ℂ) * (r k : ℂ)
    have hshift : (ε : ℂ) • (1 : DysonMat β c) - (t : ℂ) • (Complex.I • (H : DysonMat β c)) =
        Um * dysonDiagBlock β z * star Um := by
      have hDz : dysonDiagBlock β z =
          (ε : ℂ) • (1 : DysonMat β c) - (t : ℂ) • (Complex.I • Dr) := by
        ext i j; dsimp only [Dr]
        rw [dysonDiagBlock_def, dysonDiagBlock_def, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.smul_apply, Matrix.smul_apply]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul,
            mul_one, z]; ring
        · simp [hij]
      rw [hH, hDz, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        DysonUnitaryGroup.mul_star_self U]
    have hinv : (Um * dysonDiagBlock β z * star Um)⁻¹ =
        Um * dysonDiagBlock β (fun k ↦ (z k)⁻¹) * star Um := by
      apply Matrix.inv_eq_right_inv
      calc (Um * dysonDiagBlock β z * star Um) * (Um * dysonDiagBlock β (fun k ↦ (z k)⁻¹) * star Um)
          = Um * (dysonDiagBlock β z * (star Um * Um) * dysonDiagBlock β (fun k ↦ (z k)⁻¹)) *
              star Um := by simp only [Matrix.mul_assoc]
        _ = Um * (1 : DysonMat β c) * star Um := by
              rw [DysonUnitaryGroup.star_mul_self U, Matrix.mul_one, dysonDiagBlock_mul,
                show (fun k : Fin c ↦ z k * (z k)⁻¹) = fun _ ↦ 1 by
                  ext k; exact mul_inv_cancel₀ (hz_ne t k), dysonDiagBlock_one]
        _ = 1 := by rw [Matrix.mul_one, DysonUnitaryGroup.mul_star_self U]
    rw [hshift, hinv, hH]
    have hprod : (Um * dysonDiagBlock β (fun k ↦ (z k)⁻¹) * star Um) * (Um * Dr * star Um) =
        Um * dysonDiagBlock β (fun k ↦ (r k : ℂ) / z k) * star Um := by
      calc (Um * dysonDiagBlock β (fun k ↦ (z k)⁻¹) * star Um) * (Um * Dr * star Um)
          = Um * (dysonDiagBlock β (fun k ↦ (z k)⁻¹) * (star Um * Um) * Dr) * star Um := by
              simp only [Matrix.mul_assoc]
        _ = Um * dysonDiagBlock β (fun k ↦ (r k : ℂ) / z k) * star Um := by
              rw [DysonUnitaryGroup.star_mul_self U, Matrix.mul_one]; dsimp only [Dr]
              rw [dysonDiagBlock_mul, show (fun k : Fin c ↦ (z k)⁻¹ * (r k : ℂ)) =
                fun k ↦ (r k : ℂ) / z k by ext k; rw [div_eq_inv_mul]]
    rw [hprod, Matrix.trace_mul_comm (Um * dysonDiagBlock β (fun k ↦ (r k : ℂ) / z k)) (star Um),
      ← Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self U, Matrix.one_mul, trace_dysonDiagBlock]
  simp_rw [htr]; rw [intervalIntegral.integral_const_mul]
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin c)), IntervalIntegrable
      (fun t : ℝ ↦ (r k : ℂ) / ((ε : ℂ) - Complex.I * (t : ℂ) * (r k : ℂ))) volume 0 1 :=
    fun k _ ↦ (Continuous.continuousOn (continuous_const.div (continuous_const.sub
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      (fun t ↦ hz_ne t k))).intervalIntegrable
  rw [intervalIntegral_finset_sum Finset.univ hint_k]; simp_rw [integral_div_sub_I_mul hε]
  set w : ℂ := -((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))
  have hexp_arg : ((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I * ((β.gamma2 : ℂ) * ∑ k : Fin c,
        Complex.I * (Complex.log ((ε : ℂ) - Complex.I * (r k : ℂ)) - Complex.log (ε : ℂ))) =
      ∑ k : Fin c, (Complex.log ((ε : ℂ) - Complex.I * (r k : ℂ)) * w -
        Complex.log (ε : ℂ) * w) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [w]
    calc ((a : ℂ) / (β.gamma1 : ℂ)) * Complex.I * ((β.gamma2 : ℂ) * (Complex.I *
          (Complex.log ((ε : ℂ) - Complex.I * (r k : ℂ)) - Complex.log (ε : ℂ))))
        = (Complex.I * Complex.I) * ((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ)) *
            (Complex.log ((ε : ℂ) - Complex.I * (r k : ℂ)) - Complex.log (ε : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hexp_arg, Complex.exp_sum]
  have hterm : ∀ k : Fin c,
      Complex.exp (Complex.log ((ε : ℂ) - Complex.I * (r k : ℂ)) * w - Complex.log (ε : ℂ) * w) =
        ((ε : ℂ) - Complex.I * (r k : ℂ)) ^ w / (ε : ℂ) ^ w := fun k ↦ by
    rw [Complex.exp_sub, ← Complex.cpow_def_of_ne_zero (by simpa using hz_ne 1 k),
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')]
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpre : (((Real.rpow ε (-((β.gamma2 * c * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ)) =
      ((ε : ℂ) ^ w) ^ c := by
    change ((ε ^ (-((β.gamma2 * c * a : ℝ) / (β.gamma1 : ℝ))) : ℝ) : ℂ) = ((ε : ℂ) ^ w) ^ c
    rw [Complex.ofReal_cpow hε.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'), ← Complex.exp_nat_mul]
    congr 1; dsimp only [w]; push_cast; ring
  rw [hpre, mul_div_cancel₀ _
    (pow_ne_zero c (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hε.ne'))))]

end PaperLib.ProbabilityTheory

end
