module

public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.DeBrangesHilbert
public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.CanonicalSystemMonodromy
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Canonical Hermite–Biehler Functions, Matrix Bridges, and the Weyl Transform

This module establishes bridge identities between `liftRealMatrix`, `CFC.sqrt`, and
`Matrix.hermitianRangeProj`, constructs the canonical Hermite–Biehler entire function
`PaperLib.CanonicalSystem.deBrangesE` associated with a $2\times 2$ canonical differential system
on $[a, x] \subseteq [a, b]$ together with its sharp Hermite–Biehler characterization and exact
reproducing kernel formula, specializes `Matrix.weightedL2RangeSubmodule` to the canonical
weighted Hilbert space `PaperLib.CanonicalSystem.WeightedL2H`, constructs the Weyl–Titchmarsh
partial isometry `PaperLib.CanonicalSystem.weylTransform` and unitary equivalence
`PaperLib.CanonicalSystem.weylTransformEquiv` onto `PaperLib.DeBranges.DeBrangesSpace`, and
exhibits non-vacuity and sharpness witnesses, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CanonicalSystem.deBrangesE`: canonical entire function $E_{a,x}(z) = M_{00} - i M_{10}$.
* `PaperLib.CanonicalSystem.canonicalMeasure`, `PaperLib.CanonicalSystem.WeightedL2H`,
  `PaperLib.CanonicalSystem.WeightedL2H.basisVec`: canonical weighted measure
  $\pi^{-1}\mathbf{1}_{[a, x]}\,dt$, canonical weighted Hilbert space $L^2_H([a, x])$ via
  `Matrix.weightedL2RangeSubmodule`, and reproducing kernel basis vectors.
* `PaperLib.CanonicalSystem.weylTransformFun`, `PaperLib.CanonicalSystem.weylTransform`,
  `PaperLib.CanonicalSystem.weylTransformEquiv`: scalar and bounded Weyl–Titchmarsh transforms
  and unitary equivalence onto `PaperLib.DeBranges.DeBrangesSpace`.

## Main results

* `PaperLib.CanonicalSystem.hermitianRangeProj_liftRealMatrix`,
  `PaperLib.CanonicalSystem.liftRealMatrix_cfc_sqrt`,
  `PaperLib.CanonicalSystem.inner_liftRealMatrix_cfc_sqrt`: compatibility of `liftRealMatrix` with
  `Matrix.hermitianRangeProj`, `CFC.sqrt`, and complex inner products.
* `PaperLib.CanonicalSystem.isHermiteBiehler_deBrangesE_iff`: sharp Hermite–Biehler criterion
  `IsHermiteBiehler (deBrangesE H a x) ↔ 0 < ∫ t in a..x, H t 0 0`.
* `PaperLib.CanonicalSystem.deBrangesKernel_deBrangesE`: exact integral representation of the
  de Branges reproducing kernel via $M(a, t; \cdot)$ and $H(t)$.
* `PaperLib.CanonicalSystem.WeightedL2H.inner_basisVec`,
  `PaperLib.CanonicalSystem.weylTransform_apply`, `PaperLib.CanonicalSystem.ker_weylTransform`,
  `PaperLib.CanonicalSystem.weylTransformEquiv_apply`: reproducing kernel inner product identity,
  kernel characterization, and unitary equivalence onto `PaperLib.DeBranges.DeBrangesSpace`.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, Englewood Cliffs, NJ, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70,
  De Gruyter, Berlin, 2018.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal
  UpperHalfPlane

open CanonicalSystem

namespace PaperLib.CanonicalSystem

section Helpers

private lemma posSemidef_liftRealMatrix_of_posSemidef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) : (liftRealMatrix A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · have hT : Aᵀ = A := by simpa using hA.isHermitian.eq
    rw [Matrix.IsHermitian, liftRealMatrix_conjTranspose, hT]
  · let vr : Fin 2 → ℝ := fun i ↦ (v i).re; let vi : Fin 2 → ℝ := fun i ↦ (v i).im
    have hsym : A 1 0 = A 0 1 := congrFun₂ hA.isHermitian.eq 0 1
    have hq (u : Fin 2 → ℝ) : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 u
    have hval : star v ⬝ᵥ (liftRealMatrix A *ᵥ v) =
        ((vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, liftRealMatrix_apply,
        Pi.star_apply, Complex.star_def]
      apply Complex.ext <;> simp [vr, vi, hsym] <;> ring
    rw [hval, Complex.le_def]; exact ⟨by simpa using add_nonneg (hq vr) (hq vi), by simp⟩

private lemma norm_toLp_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖WithLp.toLp 2 (liftRealMatrix A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := by
  have hns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  let xr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ (v i).re
  let xi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ (v i).im
  have hv_sq : ‖v‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, xr, xi, Real.norm_eq_abs, sq_abs, hns]
    change (v.ofLp 0).re ^ 2 + (v.ofLp 0).im ^ 2 + ((v.ofLp 1).re ^ 2 + (v.ofLp 1).im ^ 2) =
      (v.ofLp 0).re ^ 2 + (v.ofLp 1).re ^ 2 + ((v.ofLp 0).im ^ 2 + (v.ofLp 1).im ^ 2); ring
  have hAv_sq : ‖WithLp.toLp 2 (liftRealMatrix A *ᵥ v.ofLp)‖ ^ 2 =
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ xr.ofLp)‖ ^ 2 +
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ xi.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hc (u : Fin 2 → ℝ) (i : Fin 2) :
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm u).ofLp i = u i := rfl
    simp only [hc, hns, Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply, xr, xi]
    change _ = _
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero]; ring
  exact le_of_sq_le_sq (calc ‖WithLp.toLp 2 (liftRealMatrix A *ᵥ v.ofLp)‖ ^ 2 = _ := hAv_sq
    _ ≤ (‖A‖ * ‖xr‖) ^ 2 + (‖A‖ * ‖xi‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xr) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xi) 2)
    _ = (‖A‖ * ‖v‖) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, ← hv_sq, mul_pow])
    (mul_nonneg (norm_nonneg A) (norm_nonneg v))

private lemma norm_liftRealMatrix_le (A : Matrix (Fin 2) (Fin 2) ℝ) : ‖liftRealMatrix A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_toLp_mulVec_le A)

private lemma norm_transferMatrix_le_exp {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) :
    ‖transferMatrix H a t z‖ ≤ Real.exp (‖z‖ * ∫ s in a..b, ‖symplecticJReal * H s‖) := by
  rw [transferMatrix_def]; have hsum := summable_transferMatrix hH ht z
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  have hexp : Real.exp (‖z‖ * ∫ s in a..b, ‖symplecticJReal * H s‖) =
      ∑' n : ℕ, (‖z‖ * ∫ s in a..b, ‖symplecticJReal * H s‖) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    exact tsum_congr fun n ↦ by rw [smul_eq_mul, inv_mul_eq_div]
  rw [hexp]; refine hsum.norm.tsum_le_tsum (fun n ↦ ?_) (Real.summable_pow_div_factorial _)
  rw [norm_smul, norm_pow, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((norm_liftRealMatrix_le _).trans (norm_picardVolterraTerm_le_endpoint hH n ht)) (by positivity)

private def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def liftRealMatrixCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := liftRealMatrix, map_add' := liftRealMatrix_add,
      map_smul' := fun r A ↦ by simp [liftRealMatrix_smul] }

private def conjMatrixCLE : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A ↦ A.map (starRingEnd ℂ), invFun := fun A ↦ A.map (starRingEnd ℂ),
      map_add' := fun _ _ ↦ by ext i j; simp, map_smul' := fun (_ : ℝ) _ ↦ by ext i j; simp,
      left_inv := fun _ ↦ by ext i j; simp, right_inv := fun _ ↦ by ext i j; simp }

private lemma integrableOn_mul_continuousOn_matrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hA : IntegrableOn A (Icc a b)) (hM : ContinuousOn M (Icc a b)) :
    IntegrableOn (fun s ↦ A s * M s) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  refine (hA.norm.mul_const (max C 0)).mono' (continuous_mul.comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk (hM.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_mul_le (A s) (M s)).trans
    (mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))

private lemma intervalIntegrable_transferMatrix_mul_H
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w z : ℂ) :
    IntervalIntegrable (fun t ↦
      (transferMatrix H a t w)ᴴ * liftRealMatrix (H t) * transferMatrix H a t z) volume a x := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr ?_
  let conjT : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
        map_smul' := fun (r : ℝ) A ↦ by rw [Matrix.conjTranspose_smul, star_trivial]; rfl }
  have hMH : IntegrableOn (fun t ↦ (transferMatrix H a t w)ᴴ * liftRealMatrix (H t)) (Icc a b) :=
    (conjT.integrable_comp (integrableOn_mul_continuousOn_matrix hH.integrableOn_liftRealMatrix
      (continuousOn_transferMatrix hH w))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change (liftRealMatrix (H t) * transferMatrix H a t w)ᴴ = _
      rw [Matrix.conjTranspose_mul, liftRealMatrix_conjTranspose, hH.transpose_eq ht])
  exact (integrableOn_mul_continuousOn_matrix hMH (continuousOn_transferMatrix hH z)).mono_set
    (Icc_subset_Icc_right hx.2)

private lemma aestronglyMeasurable_matrix_of_entries
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ : Measure ℝ}
    (h : ∀ i j, AEStronglyMeasurable (fun t ↦ F t i j) μ) : AEStronglyMeasurable F μ := by
  have hdecomp : F = fun t ↦ F t 0 0 • Matrix.of ![![(1 : ℝ), 0], ![0, 0]] +
      F t 0 1 • Matrix.of ![![0, 1], ![0, 0]] + F t 1 0 • Matrix.of ![![0, 0], ![1, 0]] +
      F t 1 1 • Matrix.of ![![0, 0], ![0, 1]] := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  exact hdecomp ▸ (((((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 0 0)).add
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 0 1))).add
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 1 0))).add
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 1 1)))

private lemma continuous_mulVec_toLp :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) ↦
      WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv (j : Fin 2) := (EuclideanSpace.proj j).continuous.comp
    (continuous_snd : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) ↦ p.2)
  have hm (j : Fin 2) := (continuous_apply_apply i j).comp
    (continuous_fst : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) ↦ p.1)
  exact ((hm 0).mul (hv 0)).add ((hm 1).mul (hv 1))

end Helpers

/-! ### 1. Compatibility Bridges for `liftRealMatrix`, `CFC.sqrt`, and `hermitianRangeProj` -/

section MatrixBridges

/-- `liftRealMatrix` commutes with `Matrix.hermitianPseudoInverse` on Hermitian real
$2\times 2$ matrices. -/
theorem hermitianPseudoInverse_liftRealMatrix {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) :
    (liftRealMatrix A).hermitianPseudoInverse = liftRealMatrix A.hermitianPseudoInverse := by
  have hL : (liftRealMatrix A).IsHermitian := by
    rw [Matrix.IsHermitian, liftRealMatrix_conjTranspose]; simpa using congrArg liftRealMatrix hA.eq
  symm; refine Matrix.eq_hermitianPseudoInverse_of_penrose hL ?_ ?_ ?_ ?_
  · rw [← liftRealMatrix_mul, ← liftRealMatrix_mul, Matrix.mul_hermitianPseudoInverse_mul hA]
  · rw [← liftRealMatrix_mul, ← liftRealMatrix_mul, Matrix.hermitianPseudoInverse_mul_self_mul]
  · rw [Matrix.IsHermitian, ← liftRealMatrix_mul, liftRealMatrix_conjTranspose]
    exact congrArg liftRealMatrix (Matrix.isHermitian_mul_hermitianPseudoInverse A).eq
  · rw [Matrix.IsHermitian, ← liftRealMatrix_mul, liftRealMatrix_conjTranspose]
    exact congrArg liftRealMatrix (Matrix.isHermitian_hermitianPseudoInverse_mul A).eq

/-- `liftRealMatrix` commutes with `Matrix.hermitianRangeProj` on Hermitian real
$2\times 2$ matrices. -/
theorem hermitianRangeProj_liftRealMatrix {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    (liftRealMatrix A).hermitianRangeProj = liftRealMatrix A.hermitianRangeProj := by
  rw [Matrix.hermitianRangeProj_def, Matrix.hermitianRangeProj_def,
    hermitianPseudoInverse_liftRealMatrix hA, liftRealMatrix_mul]

/-- `liftRealMatrix` commutes with `CFC.sqrt` on positive semidefinite real $2\times 2$ matrices. -/
theorem liftRealMatrix_cfc_sqrt {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef) :
    liftRealMatrix (CFC.sqrt A) = CFC.sqrt (liftRealMatrix A) := by
  have hLA : (liftRealMatrix A).PosSemidef := posSemidef_liftRealMatrix_of_posSemidef hA
  rw [hA.sqrt_fin_two, hLA.sqrt_fin_two]
  have htr : RCLike.re (liftRealMatrix A).trace = A.trace := by
    simp [Matrix.trace_fin_two, liftRealMatrix_apply]
  have hdet : RCLike.re (liftRealMatrix A).det = A.det := by
    simp [Matrix.det_fin_two, liftRealMatrix_apply]
  rw [htr, hdet]; ext i j; simp only [liftRealMatrix_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp; ring

/-- Complex inner product identity for `liftRealMatrix (CFC.sqrt A)` against `liftRealMatrix A`
when `A` is positive semidefinite. -/
theorem inner_liftRealMatrix_cfc_sqrt {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪WithLp.toLp 2 (liftRealMatrix (CFC.sqrt A) *ᵥ u.ofLp),
      WithLp.toLp 2 (liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp)⟫_ℂ =
      ⟪u, WithLp.toLp 2 (liftRealMatrix A *ᵥ v.ofLp)⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_eq_star_dotProduct]
  have hS_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS : (liftRealMatrix (CFC.sqrt A))ᴴ = liftRealMatrix (CFC.sqrt A) := by
    rw [liftRealMatrix_conjTranspose]; simpa using congrArg liftRealMatrix hS_h.eq
  have hS2 : liftRealMatrix (CFC.sqrt A) * liftRealMatrix (CFC.sqrt A) = liftRealMatrix A := by
    rw [← liftRealMatrix_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [dotProduct_comm _ (star _), Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hS, hS2, dotProduct_comm]

private lemma liftRealMatrix_mulVec_eq_zero_of_dotProduct_re_eq_zero
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef) {v : Fin 2 → ℂ}
    (hv : (star v ⬝ᵥ (liftRealMatrix A *ᵥ v)).re = 0) : liftRealMatrix A *ᵥ v = 0 := by
  have h0 : ‖WithLp.toLp 2 (liftRealMatrix (CFC.sqrt A) *ᵥ v)‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_liftRealMatrix_cfc_sqrt hA (WithLp.toLp 2 v) (WithLp.toLp 2 v),
      EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    simpa only [RCLike.re_eq_complex_re] using hv
  have hsv : liftRealMatrix (CFC.sqrt A) *ᵥ v = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, liftRealMatrix_mul, ← Matrix.mulVec_mulVec, hsv,
    Matrix.mulVec_zero]

end MatrixBridges

/-! ### 2. Canonical Hermite–Biehler Function `deBrangesE` and Exact Kernel Identity -/

section DeBrangesE

/-- The canonical Hermite–Biehler entire function `E(z) = M₀₀(a, x; z) - i M₁₀(a, x; z)`
associated with a canonical differential system `J u' = -z H u` on `[a, x]`. -/
@[expose] def deBrangesE (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) (z : ℂ) : ℂ :=
  transferMatrix H a x z 0 0 - Complex.I * transferMatrix H a x z 1 0

/-- Defining formula `deBrangesE H a x z = M₀₀(a, x; z) - i M₁₀(a, x; z)`. -/
theorem deBrangesE_def (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) (z : ℂ) :
    deBrangesE H a x z = transferMatrix H a x z 0 0 - Complex.I * transferMatrix H a x z 1 0 := rfl

/-- Entrywise conjugate symmetry of `transferMatrix` under `starRingEnd ℂ`. -/
theorem transferMatrix_conj (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) (z : ℂ) :
    transferMatrix H a x (starRingEnd ℂ z) = (transferMatrix H a x z).map (starRingEnd ℂ) := by
  rw [transferMatrix_def, transferMatrix_def]
  change _ = conjMatrixCLE (∑' n : ℕ, z ^ n • liftRealMatrix (picardVolterraTerm H a n x))
  rw [conjMatrixCLE.map_tsum]; refine tsum_congr fun n ↦ ?_; ext i j
  change _ = ((z ^ n • liftRealMatrix (picardVolterraTerm H a n x)).map (starRingEnd ℂ)) i j; simp

/-- Symmetric de Branges component `deBrangesA (deBrangesE H a x) z` equals `M₀₀(a, x; z)`. -/
theorem deBrangesA_deBrangesE (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) (z : ℂ) :
    DeBranges.deBrangesA (deBrangesE H a x) z = transferMatrix H a x z 0 0 := by
  rw [DeBranges.deBrangesA_def, Complex.conjMirror_apply, deBrangesE_def, deBrangesE_def,
    transferMatrix_conj]
  simp only [Matrix.map_apply, map_sub, map_mul, Complex.conj_I, neg_mul, sub_neg_eq_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

/-- Antisymmetric de Branges component `deBrangesB (deBrangesE H a x) z` equals `M₁₀(a, x; z)`. -/
theorem deBrangesB_deBrangesE (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) (z : ℂ) :
    DeBranges.deBrangesB (deBrangesE H a x) z = transferMatrix H a x z 1 0 := by
  rw [DeBranges.deBrangesB_def, Complex.conjMirror_apply, deBrangesE_def, deBrangesE_def,
    transferMatrix_conj]
  simp only [Matrix.map_apply, map_sub, map_mul, Complex.conj_I, neg_mul, sub_neg_eq_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  linear_combination -(transferMatrix H a x z 1 0) * Complex.I_sq

/-- Entire complex differentiability of `deBrangesE H a x` on `ℂ`. -/
theorem differentiable_deBrangesE {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    Differentiable ℂ (deBrangesE H a x) :=
  (differentiable_transferMatrix hH hx 0 0).sub
    ((differentiable_transferMatrix hH hx 1 0).const_mul Complex.I)

/-- Nonvanishing of `deBrangesE H a x` at real points `t : ℝ`. -/
theorem deBrangesE_ne_zero_ofReal {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (t : ℝ) :
    deBrangesE H a x (t : ℂ) ≠ 0 := by
  intro h0; rw [deBrangesE_def] at h0
  have hdet := det_transferMatrix hH hx (t : ℂ); rw [Matrix.det_fin_two] at hdet
  have hre0 := congrArg Complex.re h0; have him0 := congrArg Complex.im h0
  have h00_im := transferMatrix_ofReal_im H a x t 0 0
  have h10_im := transferMatrix_ofReal_im H a x t 1 0
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    h10_im, sub_zero, Complex.zero_re] at hre0
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    h00_im, Complex.zero_im] at him0
  have hz00 : transferMatrix H a x (t : ℂ) 0 0 = 0 := Complex.ext hre0 h00_im
  have hz10 : transferMatrix H a x (t : ℂ) 1 0 = 0 :=
    Complex.ext (by rw [Complex.zero_re]; linarith) h10_im
  rw [hz00, hz10, zero_mul, mul_zero, sub_self] at hdet; exact zero_ne_one hdet

private lemma transferMatrix_jForm_zero_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (jFormMatrix M) 0 0 = 2 * ((starRingEnd ℂ (M 0 0) * M 1 0).im : ℂ) := by
  rw [jFormMatrix_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def, symplecticJ_zero_zero,
    symplecticJ_zero_one, symplecticJ_one_zero, symplecticJ_one_one, mul_neg, mul_one, sub_zero]
  apply Complex.ext <;> simp <;> ring

private lemma transferMatrix_col0_eq_one_add_intervalIntegral
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ} (hH : IsCanonicalHamiltonianOn H a b)
    (hx : x ∈ Icc a b) (z : ℂ) {y : ℝ} (hy : y ∈ Icc a x) :
    (fun i ↦ transferMatrix H a y z i 0) = ![1, 0] + z • ∫ s in a..y,
      (symplecticJ * liftRealMatrix (H s)) *ᵥ (fun i ↦ transferMatrix H a s z i 0) := by
  have hyb : y ∈ Icc a b := ⟨hy.1, hy.2.trans hx.2⟩
  let col0CLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ ![1, 0], map_add' := fun M N ↦ Matrix.add_mulVec M N ![1, 0],
      map_smul' := fun (r : ℝ) M ↦ by simp [Matrix.smul_mulVec] }
  let jHCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ symplecticJ * liftRealMatrix A, map_add' := fun A B ↦ by simp [mul_add],
        map_smul' := fun (r : ℝ) A ↦ by ext i j; simp }
  have hi : IntervalIntegrable
      (fun s ↦ (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z) volume a y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy.1).mpr
      ((integrableOn_mul_continuousOn_matrix (jHCLM.integrable_comp hH.integrableOn)
        (continuousOn_transferMatrix hH z)).mono_set (Icc_subset_Icc_right hyb.2))
  have hcol (M : Matrix (Fin 2) (Fin 2) ℂ) : col0CLM M = fun i ↦ M i 0 := by
    ext i; fin_cases i <;> simp [col0CLM]
  rw [← hcol (transferMatrix H a y z), transferMatrix_eq_one_add_intervalIntegral hH z y hyb,
    map_add]
  have h1 : col0CLM 1 = ![1, 0] := by ext i; fin_cases i <;> simp [col0CLM]
  have hz : col0CLM (z • ∫ s in a..y, (symplecticJ * liftRealMatrix (H s)) *
      transferMatrix H a s z) = z • col0CLM (∫ s in a..y, (symplecticJ * liftRealMatrix (H s)) *
      transferMatrix H a s z) := by
    ext i; change ((z • ∫ s in a..y, _) *ᵥ ![1, 0]) i = z * ((∫ s in a..y, _) *ᵥ ![1, 0]) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1, hz, ← col0CLM.intervalIntegral_comp_comm hi]; congr 2
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ext i; fin_cases i <;> simp [col0CLM, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fin.sum_univ_two]

/-- Sharp Hermite–Biehler characterization: `IsHermiteBiehler (deBrangesE H a x)` iff
`0 < ∫ t in a..x, H t 0 0`. -/
theorem isHermiteBiehler_deBrangesE_iff {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    DeBranges.IsHermiteBiehler (deBrangesE H a x) ↔ 0 < ∫ t in a..x, H t 0 0 := by
  let e00 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hH00_int : IntervalIntegrable (fun t ↦ H t 0 0) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (IntegrableOn.mono_set (e00.integrable_comp hH.integrableOn) (Icc_subset_Icc_right hx.2))
  have hH00_nonneg : 0 ≤ᵐ[volume.restrict (Ioc a x)] fun t ↦ H t 0 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      (hH.posSemidef ⟨ht.1.le, ht.2.trans hx.2⟩).diag_nonneg
  have hint_nonneg : 0 ≤ ∫ t in a..x, H t 0 0 := intervalIntegral.integral_nonneg hx.1 fun t ht ↦
    (hH.posSemidef ⟨ht.1, ht.2.trans hx.2⟩).diag_nonneg
  rw [DeBranges.isHermiteBiehler_iff_im_star_deBrangesA_mul_deBrangesB_pos]; constructor
  · rintro ⟨_, him⟩; by_contra hnpos
    have hint_zero : ∫ t in a..x, H t 0 0 = 0 := le_antisymm (not_lt.mp hnpos) hint_nonneg
    rw [intervalIntegral.integral_of_le hx.1] at hint_zero
    have hae_icc : ∀ᵐ t ∂volume.restrict (Icc a x), H t 0 0 = 0 := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (integral_eq_zero_iff_of_nonneg_ae hH00_nonneg
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hx.1).mp hH00_int)).mp
          hint_zero
    have hH_ae : ∀ᵐ t ∂volume.restrict (Icc a x),
        (symplecticJ * liftRealMatrix (H t)) *ᵥ (![1, 0] : Fin 2 → ℂ) = 0 := by
      filter_upwards [hae_icc, ae_restrict_mem measurableSet_Icc] with t ht0 htm
      have hpsd := hH.posSemidef ⟨htm.1, htm.2.trans hx.2⟩
      have hsym : H t 1 0 = H t 0 1 := congrFun₂ hpsd.isHermitian.eq 0 1
      have hdet := hpsd.det_nonneg; rw [Matrix.det_fin_two, ht0, hsym] at hdet
      have ht01 : H t 0 1 = 0 := by nlinarith
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, ht0, ht01,
          hsym.trans ht01]
    let u : ℝ → Fin 2 → ℂ := fun _ ↦ ![1, 0]
    have hsol : ∀ y ∈ Icc a x, u y = u a + Complex.I •
        ∫ s in a..y, (symplecticJ * liftRealMatrix (H s)) *ᵥ u s := fun y hy ↦ by
      have hint0 : ∫ s in a..y, (symplecticJ * liftRealMatrix (H s)) *ᵥ u s = 0 := by
        rw [intervalIntegral.integral_of_le hy.1]
        exact integral_eq_zero_of_ae (ae_mono (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)) le_rfl) hH_ae)
      rw [hint0, smul_zero, add_zero]
    have heq := eq_transferMatrix_mulVec (hH.mono le_rfl hx.1 hx.2) Complex.I
      continuousOn_const hsol x (right_mem_Icc.mpr hx.1)
    have h00 : transferMatrix H a x Complex.I 0 0 = 1 := by
      have h0 := congrFun heq 0; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      change (1 : ℂ) = transferMatrix H a x Complex.I 0 0 * 1 +
        transferMatrix H a x Complex.I 0 1 * 0 at h0; simpa using h0.symm
    have h10 : transferMatrix H a x Complex.I 1 0 = 0 := by
      have h1 := congrFun heq 1; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
      change (0 : ℂ) = transferMatrix H a x Complex.I 1 0 * 1 +
        transferMatrix H a x Complex.I 1 1 * 0 at h1; simpa using h1.symm
    have hposI := him Complex.I (by simp)
    rw [deBrangesA_deBrangesE, deBrangesB_deBrangesE, h00, h10] at hposI; simp at hposI
  · intro hpos; refine ⟨differentiable_deBrangesE hH hx, fun z hz ↦ ?_⟩
    rw [deBrangesA_deBrangesE, deBrangesB_deBrangesE]
    let v : ℝ → Fin 2 → ℂ := fun t i ↦ transferMatrix H a t z i 0
    let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ (transferMatrix H a t z)ᴴ * liftRealMatrix (H t) * transferMatrix H a t z
    have hF_int := intervalIntegrable_transferMatrix_mul_H hH hx z z
    have hj := congrFun₂ (jFormMatrix_transferMatrix hH hx z) 0 0
    rw [transferMatrix_jForm_zero_zero, Matrix.smul_apply, Complex.real_smul] at hj
    have hent : (∫ t in a..x, F t) 0 0 = entryCLM 0 0 (∫ t in a..x, F t) := rfl
    rw [hent, ← (entryCLM 0 0).intervalIntegral_comp_comm hF_int] at hj
    let q : ℝ → ℝ := fun t ↦ (F t 0 0).re
    have hF00_eq : ∀ t ∈ Icc a x, F t 0 0 = star (v t) ⬝ᵥ (liftRealMatrix (H t) *ᵥ v t) :=
      fun t _ ↦ by simp only [F, Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Pi.star_apply, v]; ring
    have hF00_nonneg : ∀ t ∈ Icc a x, 0 ≤ q t := fun t ht ↦ by
      dsimp only [q]; rw [hF00_eq t ht]
      exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (posSemidef_liftRealMatrix_of_posSemidef (hH.posSemidef ⟨ht.1, ht.2.trans hx.2⟩))).2
          (v t))).1
    have hF00_int : IntervalIntegrable (fun t ↦ entryCLM 0 0 (F t)) volume a x :=
      ⟨(entryCLM 0 0).integrable_comp hF_int.1, (entryCLM 0 0).integrable_comp hF_int.2⟩
    have hq_int : IntervalIntegrable q volume a x :=
      ⟨Complex.reCLM.integrable_comp hF00_int.1, Complex.reCLM.integrable_comp hF00_int.2⟩
    have him_eq : (starRingEnd ℂ (transferMatrix H a x z 0 0) *
        transferMatrix H a x z 1 0).im = z.im * ∫ t in a..x, q t := by
      have hre := congrArg Complex.re hj
      have hre_comm : (∫ t in a..x, entryCLM 0 0 (F t)).re = ∫ t in a..x, q t :=
        (Complex.reCLM.intervalIntegral_comp_comm hF00_int).symm
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      rw [hre_comm] at hre; linarith
    have hprod_nonneg : 0 ≤ (starRingEnd ℂ (transferMatrix H a x z 0 0) *
        transferMatrix H a x z 1 0).im :=
      him_eq.symm ▸ mul_nonneg hz.le (intervalIntegral.integral_nonneg hx.1 hF00_nonneg)
    by_contra hnot
    have hzero_im : (starRingEnd ℂ (transferMatrix H a x z 0 0) *
        transferMatrix H a x z 1 0).im = 0 := le_antisymm (not_lt.mp hnot) hprod_nonneg
    have hq_int_zero : ∫ t in a..x, q t = 0 :=
      (mul_eq_zero.mp (hzero_im ▸ him_eq).symm).resolve_left hz.ne'
    rw [intervalIntegral.integral_of_le hx.1] at hq_int_zero
    have hq_ae_icc : ∀ᵐ t ∂volume.restrict (Icc a x), q t = 0 := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun t ht ↦ hF00_nonneg t (Ioc_subset_Icc_self ht)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hx.1).mp hq_int)).mp
          hq_int_zero
    have hHv_ae : ∀ᵐ t ∂volume.restrict (Icc a x), liftRealMatrix (H t) *ᵥ v t = 0 := by
      filter_upwards [hq_ae_icc, ae_restrict_mem measurableSet_Icc] with t ht0 htm
      exact liftRealMatrix_mulVec_eq_zero_of_dotProduct_re_eq_zero
        (hH.posSemidef ⟨htm.1, htm.2.trans hx.2⟩) ((hF00_eq t htm).symm ▸ ht0)
    have hv_const : ∀ y ∈ Icc a x, v y = ![1, 0] := fun y hy ↦ by
      have hvy := transferMatrix_col0_eq_one_add_intervalIntegral hH hx z hy
      have hae_y : ∀ᵐ s ∂volume.restrict (Ioc a y),
          (symplecticJ * liftRealMatrix (H s)) *ᵥ v s = 0 := by
        filter_upwards [ae_mono (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)) le_rfl) hHv_ae] with s hs
        rw [← Matrix.mulVec_mulVec, hs, Matrix.mulVec_zero]
      have hint0 : ∫ s in a..y, (symplecticJ * liftRealMatrix (H s)) *ᵥ v s = 0 := by
        rw [intervalIntegral.integral_of_le hy.1]; exact integral_eq_zero_of_ae hae_y
      change v y = _ at hvy; rw [hvy, hint0, smul_zero, add_zero]
    have hH00_ae : ∀ᵐ t ∂volume.restrict (Icc a x), H t 0 0 = 0 := by
      filter_upwards [hHv_ae, ae_restrict_mem measurableSet_Icc] with t ht htm
      rw [hv_const t htm] at ht
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply] using congrFun ht 0
    have hint_zero : ∫ t in a..x, H t 0 0 = 0 := by
      rw [intervalIntegral.integral_of_le hx.1,
        Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc]
      exact integral_eq_zero_of_ae hH00_ae
    linarith

/-- Exact integral representation of `deBrangesKernel (deBrangesE H a x) w z` over `[a, x]`. -/
theorem deBrangesKernel_deBrangesE {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w z : ℂ) :
    DeBranges.deBrangesKernel (deBrangesE H a x) w z =
      (Real.pi : ℂ)⁻¹ * ∫ t in a..x,
        starRingEnd ℂ (transferMatrix H a t w 0 0) *
          ((H t 0 0 : ℂ) * transferMatrix H a t z 0 0 +
            (H t 0 1 : ℂ) * transferMatrix H a t z 1 0) +
        starRingEnd ℂ (transferMatrix H a t w 1 0) *
          ((H t 1 0 : ℂ) * transferMatrix H a t z 0 0 +
            (H t 1 1 : ℂ) * transferMatrix H a t z 1 0) := by
  let integrand : ℂ → ℝ → ℂ := fun u t ↦
    starRingEnd ℂ (transferMatrix H a t w 0 0) * ((H t 0 0 : ℂ) * transferMatrix H a t u 0 0 +
      (H t 0 1 : ℂ) * transferMatrix H a t u 1 0) + starRingEnd ℂ (transferMatrix H a t w 1 0) *
      ((H t 1 0 : ℂ) * transferMatrix H a t u 0 0 + (H t 1 1 : ℂ) * transferMatrix H a t u 1 0)
  have hint_mat (u : ℂ) (t : ℝ) :
      ((transferMatrix H a t w)ᴴ * liftRealMatrix (H t) * transferMatrix H a t u) 0 0 =
        integrand u t := by
    simp only [integrand, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, liftRealMatrix_apply]; ring
  have hF_int (u : ℂ) := intervalIntegrable_transferMatrix_mul_H hH hx w u
  have h_ne : ∀ u : ℂ, u ≠ starRingEnd ℂ w →
      DeBranges.deBrangesKernel (deBrangesE H a x) w u =
        (Real.pi : ℂ)⁻¹ * ∫ t in a..x, integrand u t := fun u hu ↦ by
    rw [DeBranges.deBrangesKernel_of_ne_deBrangesAB (deBrangesE H a x) hu, deBrangesA_deBrangesE,
      deBrangesB_deBrangesE, deBrangesA_deBrangesE, deBrangesB_deBrangesE, transferMatrix_conj]
    have hlg := congrFun₂ (lagrangeGreen_transferMatrix hH hx w u) 0 0
    have hlhs : ((transferMatrix H a x w)ᴴ * symplecticJ * transferMatrix H a x u -
        symplecticJ) 0 0 = -(transferMatrix H a x u 1 0 *
        starRingEnd ℂ (transferMatrix H a x w 0 0) -
        transferMatrix H a x u 0 0 * starRingEnd ℂ (transferMatrix H a x w 1 0)) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.star_def, symplecticJ_zero_zero, symplecticJ_zero_one, symplecticJ_one_zero,
        symplecticJ_one_one, mul_neg, mul_one, sub_zero]; ring
    have hrhs : ((starRingEnd ℂ w - u) • ∫ t in a..x, (transferMatrix H a t w)ᴴ *
        liftRealMatrix (H t) * transferMatrix H a t u) 0 0 =
        -(u - starRingEnd ℂ w) * ∫ t in a..x, integrand u t := by
      rw [Matrix.smul_apply, smul_eq_mul]
      have hent : (∫ t in a..x, (transferMatrix H a t w)ᴴ * liftRealMatrix (H t) *
          transferMatrix H a t u) 0 0 = entryCLM 0 0 (∫ t in a..x,
          (transferMatrix H a t w)ᴴ * liftRealMatrix (H t) * transferMatrix H a t u) := rfl
      rw [hent, ← (entryCLM 0 0).intervalIntegral_comp_comm (hF_int u),
        show (∫ t in a..x, entryCLM 0 0 ((transferMatrix H a t w)ᴴ * liftRealMatrix (H t) *
          transferMatrix H a t u)) = ∫ t in a..x, integrand u t from
          intervalIntegral.integral_congr fun t _ ↦ hint_mat u t]
      ring
    rw [hlhs, hrhs] at hlg; have hsub_ne : u - starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr hu
    have hdiv : (transferMatrix H a x u 1 0 * starRingEnd ℂ (transferMatrix H a x w 0 0) -
        transferMatrix H a x u 0 0 * starRingEnd ℂ (transferMatrix H a x w 1 0)) /
        (u - starRingEnd ℂ w) = ∫ t in a..x, integrand u t := by
      rw [div_eq_iff hsub_ne]; linear_combination -hlg
    simp only [Matrix.map_apply]; rw [← hdiv]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hsub_ne]
  by_cases hz : z = starRingEnd ℂ w
  · subst hz
    have hLHS_cont : ContinuousAt (fun u ↦ DeBranges.deBrangesKernel (deBrangesE H a x) w u)
        (starRingEnd ℂ w) :=
      (DeBranges.differentiable_deBrangesKernel (differentiable_deBrangesE hH hx) w).continuous
        |>.continuousAt
    have hRHS_cont : ContinuousAt (fun u ↦ (Real.pi : ℂ)⁻¹ * ∫ t in a..x, integrand u t)
        (starRingEnd ℂ w) := by
      refine ContinuousAt.const_mul ?_ _
      let R : ℝ := ‖starRingEnd ℂ w‖ + 1; let L : ℝ := ∫ s in a..b, ‖symplecticJReal * H s‖
      let Cw : ℝ := Real.exp (‖w‖ * L); let Cu : ℝ := Real.exp (R * L)
      refine intervalIntegral.continuousAt_of_dominated_interval
          (bound := fun t ↦ 4 * Cw * Cu * ‖H t‖) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun u ↦ ?_
        rw [show integrand u = fun t ↦ entryCLM 0 0 ((transferMatrix H a t w)ᴴ *
          liftRealMatrix (H t) * transferMatrix H a t u) from funext fun t ↦ (hint_mat u t).symm,
          uIoc_of_le hx.1]
        exact ((entryCLM 0 0).integrable_comp (hF_int u).1).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds (starRingEnd ℂ w) one_pos] with u hu
        refine ae_of_all _ fun t ht ↦ ?_
        rw [uIoc_of_le hx.1] at ht; have htb : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
        have hu_le : ‖u‖ ≤ R := by
          have := mem_closedBall_iff_norm.mp hu; linarith [norm_sub_norm_le u (starRingEnd ℂ w)]
        have hMu : ‖transferMatrix H a t u‖ ≤ Cu := (norm_transferMatrix_le_exp hH htb u).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu_le
            (intervalIntegral.integral_nonneg hH.le fun _ _ ↦ norm_nonneg _)))
        have hnorm_mat : ‖(transferMatrix H a t w)ᴴ * liftRealMatrix (H t) *
            transferMatrix H a t u‖ ≤ Cw * ‖H t‖ * Cu := by
          refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hMu
            (norm_nonneg _) (by positivity))
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul (norm_transferMatrix_le_exp hH htb w) (norm_liftRealMatrix_le _)
            (norm_nonneg _) (by positivity)
        rw [← hint_mat u t]; refine (norm_apply_le_l2_opNorm _ 0 0).trans (hnorm_mat.trans ?_)
        have h0 : 0 ≤ Cw * ‖H t‖ * Cu := by positivity
        linarith
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
        exact (hH.integrableOn_norm.mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right hx.2))).const_mul (4 * Cw * Cu)
      · refine ae_of_all _ fun t ht ↦ ?_
        rw [uIoc_of_le hx.1] at ht; have htb : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
        have hd00 := (differentiable_transferMatrix hH htb 0 0).continuous.continuousAt
          (x := starRingEnd ℂ w)
        have hd10 := (differentiable_transferMatrix hH htb 1 0).continuous.continuousAt
          (x := starRingEnd ℂ w)
        exact (continuousAt_const.mul ((continuousAt_const.mul hd00).add
          (continuousAt_const.mul hd10))).add (continuousAt_const.mul
            ((continuousAt_const.mul hd00).add (continuousAt_const.mul hd10)))
    have : (𝓝[≠] (starRingEnd ℂ w)).NeBot := PerfectSpace.not_isolated _
    exact tendsto_nhds_unique_of_eventuallyEq
      (hLHS_cont.continuousWithinAt (s := {starRingEnd ℂ w}ᶜ))
      (hRHS_cont.continuousWithinAt (s := {starRingEnd ℂ w}ᶜ))
      (eventually_nhdsWithin_of_forall fun u hu ↦ h_ne u hu)
  · exact h_ne z hz

end DeBrangesE

/-! ### 3. Canonical Weighted Space `WeightedL2H` and Weyl–Titchmarsh Transform -/

section WeylTransform

/-- The canonical measure $\pi^{-1} \mathbf{1}_{[a, x]} \, dt$ on $\mathbb{R}$. -/
def canonicalMeasure (a x : ℝ) : Measure ℝ :=
  ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Set.Icc a x)

/-- Defining formula for `canonicalMeasure a x`. -/
theorem canonicalMeasure_def (a x : ℝ) :
    canonicalMeasure a x = ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Set.Icc a x) := by rfl

/-- Finiteness of `canonicalMeasure a x` on `ℝ`. -/
instance instIsFiniteMeasureCanonicalMeasure (a x : ℝ) :
    IsFiniteMeasure (canonicalMeasure a x) :=
  ⟨by rw [canonicalMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top⟩

private lemma ae_canonicalMeasure_iff {a x : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂canonicalMeasure a x, p t) ↔ ∀ᵐ t ∂volume.restrict (Icc a x), p t := by
  simp only [ae_iff, canonicalMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.ofReal_eq_zero, not_le.mpr (inv_pos.mpr Real.pi_pos), false_or]

private lemma aestronglyMeasurable_of_measurable_comp_hamiltonian
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ} (hH : IsCanonicalHamiltonianOn H a b)
    (hx : x ∈ Icc a b) {Φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ : Measurable Φ) : AEStronglyMeasurable (fun t ↦ Φ (H t)) (canonicalMeasure a x) := by
  have hH_mu : AEStronglyMeasurable H (canonicalMeasure a x) := canonicalMeasure_def a x ▸
    (hH.aestronglyMeasurable.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hx.2)
      le_rfl)).smul_measure _
  have hH_em : AEMeasurable H (canonicalMeasure a x) :=
    (Matrix.ofMeasurableEquiv (Fin 2) (Fin 2) ℝ).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        ((continuous_apply_apply i j).comp_aestronglyMeasurable hH_mu).aemeasurable)
  exact aestronglyMeasurable_matrix_of_entries fun i j ↦ ((Measurable.eval_matrix measurable_id
    (i := i) (j := j)).comp_aemeasurable (hΦ.comp_aemeasurable hH_em)).aestronglyMeasurable

private lemma ae_posSemidef_canonicalMeasure {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    ∀ᵐ t ∂canonicalMeasure a x, (H t).PosSemidef :=
  ae_canonicalMeasure_iff.mpr <| (ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦
    hH.posSemidef ⟨ht.1, ht.2.trans hx.2⟩

/-- The canonical weighted Hilbert space $L^2_H([a, x])$ realized via
`Matrix.weightedL2RangeSubmodule` on `canonicalMeasure a x`. -/
public abbrev WeightedL2H (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) :
    Submodule ℂ (Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) :=
  Matrix.weightedL2RangeSubmodule (fun t ↦ liftRealMatrix (H t)) (canonicalMeasure a x)

/-- Closedness of `WeightedL2H H a x` in `L²(canonicalMeasure a x; ℂ²)`. -/
theorem isClosed_weightedL2H (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a x : ℝ) :
    IsClosed (WeightedL2H H a x :
      Set (Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x))) :=
  Matrix.isClosed_weightedL2RangeSubmodule _ _

/-- Membership in `WeightedL2H H a x` via a.e. invariance under `(H t).hermitianRangeProj`. -/
theorem mem_weightedL2H_iff {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) :
    u ∈ WeightedL2H H a x ↔ ∀ᵐ t ∂canonicalMeasure a x,
      WithLp.toLp 2 (liftRealMatrix (H t).hermitianRangeProj *ᵥ (u t).ofLp) = u t := by
  rw [WeightedL2H, Matrix.mem_weightedL2RangeSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · filter_upwards [h, ae_posSemidef_canonicalMeasure hH hx] with t ht hpsd
    have hlin : (liftRealMatrix (H t)).hermitianRangeProj.toEuclideanLin (u t) =
        WithLp.toLp 2 (liftRealMatrix (H t).hermitianRangeProj *ᵥ (u t).ofLp) := by
      rw [hermitianRangeProj_liftRealMatrix hpsd.isHermitian]; rfl
    exact hlin ▸ ht

/-- Interval integral formula for the inner product on `WeightedL2H H a x` when `a ≤ x`. -/
theorem inner_weightedL2H_eq_integral {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a x : ℝ}
    (hax : a ≤ x) (u v : WeightedL2H H a x) :
    ⟪u, v⟫_ℂ = (Real.pi : ℂ)⁻¹ * ∫ t in a..x,
      ⟪(u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t,
        (v : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t⟫_ℂ := by
  change ⟪(u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)),
    (v : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x))⟫_ℂ = _
  rw [L2.inner_def]
  change ∫ t, _ ∂(ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Set.Icc a x)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hax, Complex.real_smul, Complex.ofReal_inv]

private lemma memLp_basisVecFun {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w : ℂ) :
    MemLp (fun t ↦ WithLp.toLp 2 (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
      (transferMatrix H a t (starRingEnd ℂ w) *ᵥ ![1, 0]))) 2 (canonicalMeasure a x) := by
  let v : ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 (transferMatrix H a t (starRingEnd ℂ w) *ᵥ ![1, 0])
  have hv_cont : ContinuousOn v (Icc a b) :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.continuousOn.comp (continuousOn_pi.mpr fun i ↦
      by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero]
         exact (continuous_apply_apply i 0).comp_continuousOn
          (continuousOn_transferMatrix hH (starRingEnd ℂ w))) (mapsTo_univ _ _)
  have haes : AEStronglyMeasurable (fun t ↦ WithLp.toLp 2 (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
      (v t).ofLp)) (canonicalMeasure a x) := continuous_mulVec_toLp.comp_aestronglyMeasurable
    ((liftRealMatrixCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_measurable_comp_hamiltonian hH hx
        Matrix.measurable_cfc_sqrt)).prodMk
      (canonicalMeasure_def a x ▸ ((hv_cont.mono (Icc_subset_Icc_right hx.2)).aestronglyMeasurable
        measurableSet_Icc).smul_measure _))
  refine (memLp_two_iff_integrable_sq_norm haes).mpr ?_
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  have hH_int : Integrable (fun t ↦ (max C 0) ^ 2 * ‖H t‖) (canonicalMeasure a x) :=
    canonicalMeasure_def a x ▸ ((hH.integrableOn_norm.mono_set
      (Icc_subset_Icc_right hx.2)).const_mul ((max C 0) ^ 2)).smul_measure ENNReal.ofReal_ne_top
  refine hH_int.mono' (haes.norm.pow 2) ?_
  filter_upwards [ae_posSemidef_canonicalMeasure hH hx,
    ae_canonicalMeasure_iff.mpr (ae_restrict_mem measurableSet_Icc)] with t hpsd ht
  have hS_norm : ‖CFC.sqrt (H t)‖ ^ 2 = ‖H t‖ := by
    have hS_h : (CFC.sqrt (H t)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hmul := (Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt (H t))).symm
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, show (CFC.sqrt (H t))ᵀ = CFC.sqrt (H t) from
      hS_h.eq, CFC.sqrt_mul_sqrt_self (H t) hpsd.nonneg, ← sq] at hmul
  have hv_le : ‖v t‖ ≤ max C 0 := (hC t ⟨ht.1, ht.2.trans hx.2⟩).trans (le_max_left C 0)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖WithLp.toLp 2 (liftRealMatrix (CFC.sqrt (H t)) *ᵥ (v t).ofLp)‖ ^ 2
      ≤ (‖CFC.sqrt (H t)‖ * ‖v t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_mulVec_le (CFC.sqrt (H t)) (v t)) 2
    _ ≤ (max C 0) ^ 2 * ‖H t‖ := by
        rw [mul_pow, hS_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) (norm_nonneg _)

/-- The reproducing kernel basis element in `WeightedL2H H a x` corresponding to `w : ℂ`:
$t \mapsto H(t)^{1/2} M(a, t; \overline{w}) e_0$. -/
def WeightedL2H.basisVec {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w : ℂ) : WeightedL2H H a x :=
  ⟨(memLp_basisVecFun hH hx w).toLp _, (mem_weightedL2H_iff hH hx _).mpr <| by
    filter_upwards [(memLp_basisVecFun hH hx w).coeFn_toLp,
      ae_posSemidef_canonicalMeasure hH hx] with t ht hpsd
    have hS_h : (CFC.sqrt (H t)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    rw [ht]; ext i
    change (liftRealMatrix (H t).hermitianRangeProj *ᵥ
      (liftRealMatrix (CFC.sqrt (H t)) *ᵥ _)) i = _
    rw [Matrix.mulVec_mulVec, ← liftRealMatrix_mul, ← Matrix.hermitianRangeProj_cfc_sqrt hpsd,
      Matrix.hermitianRangeProj_mul_eq hS_h]⟩

/-- Almost everywhere representative formula for `WeightedL2H.basisVec hH hx w`. -/
theorem WeightedL2H.coeFn_basisVec {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w : ℂ) :
    ((WeightedL2H.basisVec hH hx w : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) :
        ℝ → EuclideanSpace ℂ (Fin 2)) =ᵐ[canonicalMeasure a x] fun t ↦ WithLp.toLp 2
      (liftRealMatrix (CFC.sqrt (H t)) *ᵥ (transferMatrix H a t (starRingEnd ℂ w) *ᵥ ![1, 0])) :=
  (memLp_basisVecFun hH hx w).coeFn_toLp

/-- Reproducing kernel inner product identity
`⟪WeightedL2H.basisVec hH hx w, WeightedL2H.basisVec hH hx z⟫_ℂ = deBrangesKernel z w`. -/
theorem WeightedL2H.inner_basisVec {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w z : ℂ) :
    ⟪WeightedL2H.basisVec hH hx w, WeightedL2H.basisVec hH hx z⟫_ℂ =
      DeBranges.deBrangesKernel (deBrangesE H a x) z w := by
  rw [inner_weightedL2H_eq_integral hx.1, deBrangesKernel_deBrangesE hH hx z w]
  congr 1; rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  have hae (u : ℂ) : ((WeightedL2H.basisVec hH hx u :
        Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) :
        ℝ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume.restrict (Ioc a x)] fun t ↦ WithLp.toLp 2
      (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
        (transferMatrix H a t (starRingEnd ℂ u) *ᵥ ![1, 0])) := by
    rw [Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc]
    exact ae_canonicalMeasure_iff.mp (WeightedL2H.coeFn_basisVec hH hx u)
  refine integral_congr_ae ?_
  filter_upwards [hae w, hae z, ae_restrict_mem measurableSet_Ioc] with t htw htz htm
  have hpsd := hH.posSemidef ⟨htm.1.le, htm.2.trans hx.2⟩
  have hsym : H t 1 0 = H t 0 1 := congrFun₂ hpsd.isHermitian.eq 0 1
  rw [htw, htz, inner_liftRealMatrix_cfc_sqrt hpsd, EuclideanSpace.inner_eq_star_dotProduct,
    transferMatrix_conj H a t w, transferMatrix_conj H a t z]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, liftRealMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, Pi.star_apply,
    Complex.star_def, Complex.conj_conj, hsym]; ring

/-- The scalar Weyl–Titchmarsh integral transform $u \mapsto (z \mapsto \langle b_z, u \rangle)$. -/
def weylTransformFun {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (u : WeightedL2H H a x) (z : ℂ) : ℂ :=
  ⟪WeightedL2H.basisVec hH hx z, u⟫_ℂ

/-- Action of `weylTransformFun` on `WeightedL2H.basisVec hH hx w` equals
`DeBranges.deBrangesKernel (deBrangesE H a x) w`. -/
theorem weylTransformFun_basisVec {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w : ℂ) :
    weylTransformFun hH hx (WeightedL2H.basisVec hH hx w) =
      DeBranges.deBrangesKernel (deBrangesE H a x) w :=
  funext fun z ↦ WeightedL2H.inner_basisVec hH hx z w

private lemma span_kernelFun_topologicalClosure {E : ℂ → ℂ}
    (hE : DeBranges.IsHermiteBiehler E) (hE0 : ∀ t : ℝ, E (t : ℂ) ≠ 0) :
    (Submodule.span ℂ (Set.range (DeBranges.DeBrangesSpace.kernelFun
      (hE := hE) (hE0 := hE0)))).topologicalClosure = ⊤ := by
  have hsub : {RKHS.kerFun (DeBranges.DeBrangesSpace hE hE0) w v | (w : ℂ) (v : ℂ)} ⊆
      (Submodule.span ℂ (Set.range (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)))
        : Set (DeBranges.DeBrangesSpace hE hE0)) := by
    rintro _ ⟨w, v, rfl⟩
    rw [show RKHS.kerFun (DeBranges.DeBrangesSpace hE hE0) w v =
        v • DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0) w by
      rw [← DeBranges.DeBrangesSpace.kerFun_eq w, ← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨w, rfl⟩)
  exact eq_top_iff.mpr (RKHS.kerFun_dense (𝕜 := ℂ) (H := DeBranges.DeBrangesSpace hE hE0) ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr hsub))

private def spanBasis {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) : Submodule ℂ (WeightedL2H H a x) :=
  Submodule.span ℂ (Set.range (WeightedL2H.basisVec hH hx))

private def spanBasisClosure {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) : Submodule ℂ (WeightedL2H H a x) :=
  (spanBasis hH hx).topologicalClosure

private instance instCompleteSpaceSpanBasisClosure {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    CompleteSpace (spanBasisClosure hH hx) :=
  completeSpace_coe_iff_isComplete.mpr (Submodule.isClosed_topologicalClosure _).isComplete

private lemma linearCombination_basis_norm_eq {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) (c : ℂ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)) c‖ =
      ‖Finsupp.linearCombination ℂ (WeightedL2H.basisVec hH hx) c‖ := by
  have hinner : ⟪Finsupp.linearCombination ℂ (WeightedL2H.basisVec hH hx) c,
        Finsupp.linearCombination ℂ (WeightedL2H.basisVec hH hx) c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ (DeBranges.DeBrangesSpace.kernelFun
        (hE := hE) (hE0 := hE0)) c, Finsupp.linearCombination ℂ
        (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)) c⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left,
      inner_sum, inner_smul_right, WeightedL2H.inner_basisVec hH hx,
      DeBranges.DeBrangesSpace.inner_kernelFun, DeBranges.DeBrangesSpace.kernelFun_apply]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

private lemma linearCombination_kernel_wd {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) {c₁ c₂ : ℂ →₀ ℂ}
    (hc : Finsupp.linearCombination ℂ (WeightedL2H.basisVec hH hx) c₁ =
      Finsupp.linearCombination ℂ (WeightedL2H.basisVec hH hx) c₂) :
    Finsupp.linearCombination ℂ (DeBranges.DeBrangesSpace.kernelFun
      (hE := hE) (hE0 := hE0)) c₁ = Finsupp.linearCombination ℂ
      (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)) c₂ := by
  let Lk := Finsupp.linearCombination ℂ
    (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0))
  exact sub_eq_zero.mp (map_sub Lk c₁ c₂ ▸ norm_eq_zero.mp
    (by rw [linearCombination_basis_norm_eq hH hx hE hE0, map_sub, hc, sub_self, norm_zero]))

private noncomputable def spanBasisCoeffs {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (u : spanBasis hH hx) :
    ℂ →₀ ℂ := by
  classical
  exact Classical.choose ((Finsupp.range_linearCombination ℂ
    (v := WeightedL2H.basisVec hH hx)).ge (u.2 : (u : WeightedL2H H a x) ∈ _))

private lemma linearCombination_spanBasisCoeffs {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (u : spanBasis hH hx) :
    Finsupp.linearCombination ℂ (WeightedL2H.basisVec hH hx) (spanBasisCoeffs hH hx u) = u := by
  classical
  exact Classical.choose_spec ((Finsupp.range_linearCombination ℂ
    (v := WeightedL2H.basisVec hH hx)).ge (u.2 : (u : WeightedL2H H a x) ∈ _))

private def spanBasisToDeBrangesLM {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) :
    spanBasis hH hx →ₗ[ℂ] DeBranges.DeBrangesSpace hE hE0 where
  toFun u := Finsupp.linearCombination ℂ
    (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)) (spanBasisCoeffs hH hx u)
  map_add' u v := by
    rw [← map_add]; refine linearCombination_kernel_wd hH hx hE hE0 ?_
    rw [linearCombination_spanBasisCoeffs, map_add, linearCombination_spanBasisCoeffs,
      linearCombination_spanBasisCoeffs, Submodule.coe_add]
  map_smul' r u := by
    rw [RingHom.id_apply, ← map_smul]; refine linearCombination_kernel_wd hH hx hE hE0 ?_
    rw [linearCombination_spanBasisCoeffs, map_smul, linearCombination_spanBasisCoeffs,
      Submodule.coe_smul]

private lemma spanBasisToDeBranges_norm {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) (u : spanBasis hH hx) :
    ‖spanBasisToDeBrangesLM hH hx hE hE0 u‖ = ‖u‖ := by
  change ‖Finsupp.linearCombination ℂ (DeBranges.DeBrangesSpace.kernelFun
    (hE := hE) (hE0 := hE0)) (spanBasisCoeffs hH hx u)‖ = ‖u‖
  rw [linearCombination_basis_norm_eq hH hx hE hE0, linearCombination_spanBasisCoeffs]; rfl

private def spanBasisToDeBrangesCLM {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) :
    spanBasis hH hx →L[ℂ] DeBranges.DeBrangesSpace hE hE0 :=
  (spanBasisToDeBrangesLM hH hx hE hE0).mkContinuous 1 fun u ↦ by
    rw [one_mul, spanBasisToDeBranges_norm]

private lemma spanBasisToDeBranges_apply {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) (u : spanBasis hH hx) (z : ℂ) :
    (spanBasisToDeBrangesCLM hH hx hE hE0 u) z =
      ⟪WeightedL2H.basisVec hH hx z, (u : WeightedL2H H a x)⟫_ℂ := by
  let c := spanBasisCoeffs hH hx u; have hc := linearCombination_spanBasisCoeffs hH hx u
  change (Finsupp.linearCombination ℂ
    (DeBranges.DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)) c) z = _
  rw [← DeBranges.DeBrangesSpace.inner_kernelFun z _, ← hc, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [inner_smul_right, inner_smul_right, DeBranges.DeBrangesSpace.inner_kernelFun z _,
    DeBranges.DeBrangesSpace.kernelFun_apply, WeightedL2H.inner_basisVec hH hx z w]

private def spanInclCLM {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    spanBasis hH hx →L[ℂ] spanBasisClosure hH hx :=
  { toLinearMap := Submodule.inclusion (Submodule.le_topologicalClosure _)
    cont := continuous_subtype_val.subtype_mk _ }

private lemma spanInclCLM_dense_and_inducing {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    DenseRange (spanInclCLM hH hx) ∧ IsUniformInducing (spanInclCLM hH hx) := by
  have hisom : Isometry (spanInclCLM hH hx) := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine ⟨?_, hisom.isUniformInducing⟩
  rw [denseRange_iff_closure_range]; ext ⟨u, hu⟩; simp only [Set.mem_univ, iff_true]
  have hu_cl : u ∈ closure (spanBasis hH hx : Set (WeightedL2H H a x)) :=
    Submodule.topologicalClosure_coe (spanBasis hH hx) ▸ hu
  rw [mem_closure_iff_nhds] at hu_cl ⊢; intro t ht; rw [nhds_subtype_eq_comap, mem_comap] at ht
  obtain ⟨U, hU_nhds, hU_sub⟩ := ht; obtain ⟨v, hvU, hvS⟩ := hu_cl U hU_nhds
  exact ⟨⟨v, Submodule.le_topologicalClosure _ hvS⟩, hU_sub hvU, ⟨⟨v, hvS⟩, rfl⟩⟩

private def closureBasisToDeBrangesCLM {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) :
    spanBasisClosure hH hx →L[ℂ] DeBranges.DeBrangesSpace hE hE0 :=
  (spanBasisToDeBrangesCLM hH hx hE hE0).extend (spanInclCLM hH hx)

private lemma closureBasisToDeBrangesCLM_norm {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) (u : spanBasisClosure hH hx) :
    ‖closureBasisToDeBrangesCLM hH hx hE hE0 u‖ = ‖u‖ := by
  obtain ⟨hd, hi⟩ := spanInclCLM_dense_and_inducing hH hx
  refine hd.induction_on u (isClosed_eq (continuous_norm.comp
    (closureBasisToDeBrangesCLM hH hx hE hE0).continuous) continuous_norm) fun v ↦ ?_
  rw [closureBasisToDeBrangesCLM, ContinuousLinearMap.extend_eq _ hd hi]
  exact spanBasisToDeBranges_norm hH hx hE hE0 v

private lemma closureBasisToDeBrangesCLM_apply_eval {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a b x : ℝ} (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) (u : spanBasisClosure hH hx) (z : ℂ) :
    (closureBasisToDeBrangesCLM hH hx hE hE0 u) z =
      ⟪WeightedL2H.basisVec hH hx z, (u : WeightedL2H H a x)⟫_ℂ := by
  obtain ⟨hd, hi⟩ := spanInclCLM_dense_and_inducing hH hx
  refine hd.induction_on u (isClosed_eq ((DeBranges.DeBrangesSpace.evalCLM hE hE0 z).continuous.comp
    (closureBasisToDeBrangesCLM hH hx hE hE0).continuous)
    (continuous_const.inner continuous_subtype_val)) fun v ↦ ?_
  rw [closureBasisToDeBrangesCLM, ContinuousLinearMap.extend_eq _ hd hi]
  exact spanBasisToDeBranges_apply hH hx hE hE0 v z

private def closureBasisToDeBrangesEquiv {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hE : DeBranges.IsHermiteBiehler (deBrangesE H a x))
    (hE0 : ∀ t : ℝ, deBrangesE H a x (t : ℂ) ≠ 0) :
    spanBasisClosure hH hx ≃ₗᵢ[ℂ] DeBranges.DeBrangesSpace hE hE0 := by
  let Φ : spanBasisClosure hH hx →ₗᵢ[ℂ] DeBranges.DeBrangesSpace hE hE0 :=
    { toLinearMap := (closureBasisToDeBrangesCLM hH hx hE hE0).toLinearMap
      norm_map' := closureBasisToDeBrangesCLM_norm hH hx hE hE0 }
  refine LinearIsometryEquiv.ofSurjective Φ fun y ↦ ?_
  have hclosed : IsClosed (LinearMap.range Φ.toLinearMap : Set (DeBranges.DeBrangesSpace hE hE0)) :=
    Φ.isometry.isUniformInducing.isComplete_range.isClosed
  have hle : Submodule.span ℂ (Set.range (DeBranges.DeBrangesSpace.kernelFun
      (hE := hE) (hE0 := hE0))) ≤ LinearMap.range Φ.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨w, rfl⟩
    refine ⟨⟨WeightedL2H.basisVec hH hx w,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, rfl⟩)⟩, ?_⟩
    apply DeBranges.DeBrangesSpace.ext_toFun; funext z
    rw [← DeBranges.DeBrangesSpace.coe_apply, ← DeBranges.DeBrangesSpace.coe_apply,
      DeBranges.DeBrangesSpace.kernelFun_apply]
    exact (closureBasisToDeBrangesCLM_apply_eval hH hx hE hE0 _ z).trans
      (WeightedL2H.inner_basisVec hH hx z w)
  have htop : LinearMap.range Φ.toLinearMap = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq, eq_top_iff,
      ← span_kernelFun_topologicalClosure hE hE0]; exact Submodule.topologicalClosure_mono hle
  exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)

/-- The Weyl–Titchmarsh partial isometry from `WeightedL2H H a x` onto
`PaperLib.DeBranges.DeBrangesSpace` when `0 < ∫ t in a..x, H t 0 0`. -/
def weylTransform {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0) :
    WeightedL2H H a x →L[ℂ]
      DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
        (deBrangesE_ne_zero_ofReal hH hx) :=
  (closureBasisToDeBrangesCLM hH hx ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
    (deBrangesE_ne_zero_ofReal hH hx)).comp (spanBasisClosure hH hx).orthogonalProjectionOnto

/-- Pointwise evaluation `(weylTransform hH hx hpos u) z = ⟪WeightedL2H.basisVec hH hx z, u⟫_ℂ`. -/
theorem weylTransform_apply {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hpos : 0 < ∫ t in a..x, H t 0 0) (u : WeightedL2H H a x) (z : ℂ) :
    (weylTransform hH hx hpos u) z = ⟪WeightedL2H.basisVec hH hx z, u⟫_ℂ := by
  rw [weylTransform, ContinuousLinearMap.comp_apply, closureBasisToDeBrangesCLM_apply_eval]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨WeightedL2H.basisVec hH hx z,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, rfl⟩)⟩ :
      spanBasisClosure hH hx) u

/-- Membership of `weylTransformFun hH hx u` in the de Branges space of `deBrangesE H a x`. -/
theorem weylTransformFun_mem_deBrangesSpace {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hpos : 0 < ∫ t in a..x, H t 0 0) (u : WeightedL2H H a x) :
    DeBranges.IsInDeBrangesSpace (deBrangesE H a x) (weylTransformFun hH hx u) := by
  have heq : weylTransformFun hH hx u = (weylTransform hH hx hpos u).toFun := funext fun z ↦ by
    rw [← DeBranges.DeBrangesSpace.coe_apply, weylTransform_apply hH hx hpos u z]; rfl
  exact heq ▸ (weylTransform hH hx hpos u).mem

/-- `weylTransform` sends `WeightedL2H.basisVec hH hx w` to `DeBrangesSpace.kernelFun w`. -/
@[simp]
theorem weylTransform_basisVec {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hpos : 0 < ∫ t in a..x, H t 0 0) (w : ℂ) :
    weylTransform hH hx hpos (WeightedL2H.basisVec hH hx w) =
      DeBranges.DeBrangesSpace.kernelFun w := by
  apply DeBranges.DeBrangesSpace.ext_toFun; funext z
  rw [← DeBranges.DeBrangesSpace.coe_apply, weylTransform_apply hH hx hpos,
    WeightedL2H.inner_basisVec hH hx z w, DeBranges.DeBrangesSpace.kernelFun_toFun]

/-- Contraction bound `‖weylTransform hH hx hpos u‖ ≤ ‖u‖` on `WeightedL2H H a x`. -/
theorem weylTransform_norm_le {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    (hpos : 0 < ∫ t in a..x, H t 0 0) (u : WeightedL2H H a x) :
    ‖weylTransform hH hx hpos u‖ ≤ ‖u‖ := by
  rw [weylTransform, ContinuousLinearMap.comp_apply, closureBasisToDeBrangesCLM_norm]
  exact (spanBasisClosure hH hx).norm_orthogonalProjectionOnto_apply_le u

/-- Kernel characterization `ker (weylTransform hH hx hpos) = (span (range basisVec))ᗮ`. -/
theorem ker_weylTransform {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0) :
    LinearMap.ker (weylTransform hH hx hpos : WeightedL2H H a x →ₗ[ℂ]
      DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
        (deBrangesE_ne_zero_ofReal hH hx)) =
      (Submodule.span ℂ (Set.range (WeightedL2H.basisVec hH hx)))ᗮ := by
  ext u; rw [LinearMap.mem_ker]
  change weylTransform hH hx hpos u = 0 ↔ u ∈ (spanBasis hH hx)ᗮ
  have hnorm0 : weylTransform hH hx hpos u = 0 ↔
      (spanBasisClosure hH hx).orthogonalProjectionOnto u = 0 := by
    rw [← norm_eq_zero, weylTransform, ContinuousLinearMap.comp_apply,
      closureBasisToDeBrangesCLM_norm, norm_eq_zero]
  rw [hnorm0, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  change u ∈ (spanBasis hH hx).topologicalClosureᗮ ↔ u ∈ (spanBasis hH hx)ᗮ
  rw [← Submodule.orthogonal_orthogonal_eq_closure (K := spanBasis hH hx),
    Submodule.triorthogonal_eq_orthogonal]

/-- Unitary equivalence between `(ker weylTransform)ᗮ` and `PaperLib.DeBranges.DeBrangesSpace`. -/
def weylTransformEquiv {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0) :
    (LinearMap.ker (weylTransform hH hx hpos : WeightedL2H H a x →ₗ[ℂ]
      DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
        (deBrangesE_ne_zero_ofReal hH hx)))ᗮ ≃ₗᵢ[ℂ]
      DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
        (deBrangesE_ne_zero_ofReal hH hx) :=
  have heq : (LinearMap.ker (weylTransform hH hx hpos).toLinearMap)ᗮ = spanBasisClosure hH hx := by
    rw [ker_weylTransform hH hx hpos, Submodule.orthogonal_orthogonal_eq_closure]; rfl
  (LinearIsometryEquiv.ofEq _ _ heq).trans
    (closureBasisToDeBrangesEquiv hH hx ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
      (deBrangesE_ne_zero_ofReal hH hx))

/-- On `(ker weylTransform)ᗮ`, `weylTransformEquiv` agrees with `weylTransform`. -/
theorem weylTransformEquiv_apply {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0)
    (u : (LinearMap.ker (weylTransform hH hx hpos : WeightedL2H H a x →ₗ[ℂ]
      DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
        (deBrangesE_ne_zero_ofReal hH hx)))ᗮ) :
    weylTransformEquiv hH hx hpos u = weylTransform hH hx hpos u := by
  have heq : (LinearMap.ker (weylTransform hH hx hpos).toLinearMap)ᗮ = spanBasisClosure hH hx := by
    rw [ker_weylTransform hH hx hpos, Submodule.orthogonal_orthogonal_eq_closure]; rfl
  let uM : spanBasisClosure hH hx := LinearIsometryEquiv.ofEq _ _ heq u
  change closureBasisToDeBrangesEquiv hH hx _ _ uM = closureBasisToDeBrangesCLM hH hx _ _
    ((spanBasisClosure hH hx).orthogonalProjectionOnto (u : WeightedL2H H a x))
  have hproj : (spanBasisClosure hH hx).orthogonalProjectionOnto (u : WeightedL2H H a x) = uM :=
    (spanBasisClosure hH hx).orthogonalProjectionOnto_mem_subspace_eq_self uM
  rw [hproj]; rfl

end WeylTransform

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Closed-form entire function `deBrangesE` for the constant Hamiltonian `H ≡ I₂` on `[0, L]`. -/
theorem deBrangesE_const_one (L : ℝ) (z : ℂ) :
    deBrangesE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L z =
      Complex.exp (-Complex.I * (L : ℂ) * z) := by
  rw [deBrangesE_def, transferMatrix_const_one]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -Complex.I * (L : ℂ) * z = (-((L : ℂ) * z)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

/-- Non-vacuity criterion: `deBrangesE` for `H ≡ I₂` on `[0, L]` is Hermite–Biehler iff
`0 < L`. -/
theorem isHermiteBiehler_deBrangesE_const_one_iff (L : ℝ) (hL : 0 ≤ L) :
    DeBranges.IsHermiteBiehler (deBrangesE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L) ↔
      0 < L := by
  rw [isHermiteBiehler_deBrangesE_iff (isCanonicalHamiltonianOn_one hL) (right_mem_Icc.mpr hL)]
  simp

/-- For `H ≡ I₂` on `[0, L]`, `WeightedL2H` coincides with the full ambient `L²` space. -/
theorem weightedL2H_const_one_eq_top (L : ℝ) :
    WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L = ⊤ := by
  rw [eq_top_iff]; intro u _
  rw [WeightedL2H, Matrix.mem_weightedL2RangeSubmodule_iff]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).hermitianRangeProj = 1 := by
    simpa using Matrix.hermitianRangeProj_mul_eq (Matrix.isHermitian_one (n := Fin 2) (α := ℂ))
  refine Eventually.of_forall fun t ↦ ?_
  simp [liftRealMatrix_one, h1]

/-- Instantiation of `weylTransformEquiv` on the constant identity Hamiltonian `H ≡ I₂`
over `[0, L]` for `0 < L`. -/
def weylTransformEquivConstOne {L : ℝ} (hL : 0 < L) :
    (LinearMap.ker (weylTransform (isCanonicalHamiltonianOn_one hL.le)
      (right_mem_Icc.mpr hL.le) (by simpa using hL) :
      WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L →ₗ[ℂ]
        DeBranges.DeBrangesSpace
          ((isHermiteBiehler_deBrangesE_const_one_iff L hL.le).mpr hL)
          (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one hL.le)
            (right_mem_Icc.mpr hL.le))))ᗮ ≃ₗᵢ[ℂ]
      DeBranges.DeBrangesSpace
        ((isHermiteBiehler_deBrangesE_const_one_iff L hL.le).mpr hL)
        (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one hL.le)
          (right_mem_Icc.mpr hL.le)) :=
  weylTransformEquiv (isCanonicalHamiltonianOn_one hL.le) (right_mem_Icc.mpr hL.le)
    (by simpa using hL)

/-- Nontriviality of `WeightedL2H` for the constant identity Hamiltonian `H ≡ I₂` on `[0, L]`. -/
theorem nontrivial_weightedL2H_const_one {L : ℝ} (hL : 0 < L) :
    Nontrivial (WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L) := by
  have hH := isCanonicalHamiltonianOn_one hL.le; have hx := right_mem_Icc.mpr hL.le
  have hk := DeBranges.deBrangesKernel_self_pos
    ((isHermiteBiehler_deBrangesE_const_one_iff L hL.le).mpr hL)
    (deBrangesE_ne_zero_ofReal hH hx) 0
  refine ⟨⟨WeightedL2H.basisVec hH hx 0, 0, fun h0 ↦ ?_⟩⟩
  have hn := congrArg (fun u : WeightedL2H _ 0 L ↦ (⟪u, u⟫_ℂ).re) h0
  rw [WeightedL2H.inner_basisVec hH hx 0 0, inner_zero_right, Complex.zero_re] at hn; linarith

/-- Sharpness witness: constant rank-one projection `angleProj (π / 2)` fails
`DeBranges.IsHermiteBiehler`. -/
theorem not_isHermiteBiehler_deBrangesE_angleProj_pi_div_two {L : ℝ} (hL : 0 ≤ L) :
    ¬ DeBranges.IsHermiteBiehler (deBrangesE (fun _ ↦ angleProj (Real.pi / 2)) 0 L) := by
  rw [isHermiteBiehler_deBrangesE_iff
    (isCanonicalHamiltonianOn_of_isRankOneProj hL (isRankOneProj_angleProj _))
    (right_mem_Icc.mpr hL)]
  simp [angleProj_zero_zero, Real.cos_pi_div_two]

end Witnesses

end PaperLib.CanonicalSystem
