/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.Concavity
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.NonlinearPotentialPDE.InteriorEvansKrylov
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Interior Evans–Krylov and Concavity-Free Schauder Regularity for Lagrangian Phase

Under standard Lean axioms, this module establishes the bilinear-form realization of
`lagrangianPhase (bilinToMatrix B)` and Yuan's transformed operator
`-exp(-μ * lagrangianPhase (bilinToMatrix B))`, explicit uniform ellipticity on bounded balls and
supercritical cones, interior $C^{2,\gamma}$ Evans–Krylov estimates for supercritical solutions,
and concavity-free interior $C^{3,\alpha}_{\mathrm{loc}}$ and $C^4$ Schauder bootstrap theorems in
every positive dimension `n ≥ 1`:

1. **Bilinear-to-matrix bridge** (`bilinToMatrix`, `bilinToMatrix_fderiv_fderiv_eq_hessianMatrix`):
   coordinate matrix of a bilinear form on `ℝ^n`, agreeing with `coordHessianMatrix u x`
   on `C²` `u`.
2. **Concavity-free Schauder bootstrap** (`contDiffOn_three_and_partial_holder_of_lagrangianPhase`,
   `contDiffOn_four_of_lagrangianPhase`,
   `contDiffOn_three_and_all_partial_holder_of_lagrangianPhase`): for any `m : ℕ` (`n = m + 1`),
   open `Ω ⊆ ℝ^{m+1}`, and arbitrary phase `ψ` (without supercriticality or concavity),
   `C^{2,\gamma}_{loc}` solutions upgrade to `C³(Ω)` with `α`-Hölder third derivatives on balls
   for every `α ∈ (0, 1)` when `ψ ∈ C²(Ω)`, and to `C⁴(Ω)` when `ψ ∈ C³(Ω)`.
3. **Yuan's transformed operator and Evans–Krylov** (`yuanTransformedOperator`,
   `exists_supercritical_lagrangianPhase_evansKrylov_holder`): on bounded supercritical open
   cones (`n = m + 2 ≥ 2`), `yuanTransformedOperator μ` is smooth, concave, and uniformly
   elliptic, yielding scale-invariant interior $C^{2,\gamma}$ estimates via
   `exists_supercritical_lagrangianPhase_evansKrylov_holder`.

## Main definitions

- `PaperLib.PDE.bilinToMatrix`: coordinate matrix of a continuous bilinear form on `ℝ^n`.
- `PaperLib.PDE.yuanTransformedOperator`: Yuan's exponentially transformed operator
  `-exp(-μ * lagrangianPhase (bilinToMatrix B))`.

## Main results

- `PaperLib.PDE.bilinToMatrix_apply`,
  `PaperLib.PDE.bilinToMatrix_fderiv_fderiv_eq_hessianMatrix`,
  `PaperLib.PDE.norm_bilinToMatrix_le`, `PaperLib.PDE.norm_hessianMatrix_le_fderiv_fderiv`,
  `PaperLib.PDE.norm_fderiv_fderiv_le_card_sq_mul_hessianMatrix`: bilinear-to-matrix bridge and
  Hessian norm bounds.
- `PaperLib.PDE.yuanTransformedOperator_def`, `PaperLib.PDE.contDiff_yuanTransformedOperator`:
  unfolding and global $C^\infty$ smoothness of Yuan's transformed operator.
- `PaperLib.PDE.exists_supercritical_lagrangianPhase_evansKrylov_holder`: scale-invariant interior
  $C^{2,\gamma}$ Evans–Krylov estimate for supercritical solutions.
- `PaperLib.PDE.contDiffOn_three_and_partial_holder_of_lagrangianPhase`,
  `PaperLib.PDE.contDiffOn_four_of_lagrangianPhase`,
  `PaperLib.PDE.contDiffOn_three_and_all_partial_holder_of_lagrangianPhase`: concavity-free
  higher-order Schauder bootstrap theorems.

## References

- L. C. Evans, *Classical solutions of fully nonlinear, convex, second-order elliptic equations*,
  Comm. Pure Appl. Math. **35** (1982), 333–363, `doi:10.1002/cpa.3160350303`.
- N. V. Krylov, *Nonlinear Elliptic and Parabolic Equations of the Second Order*, D. Reidel
  Publishing Company, 1987, `doi:10.1007/978-94-010-9557-0`.
- Y. Yuan, *Global solutions to special Lagrangian equations*, Proc. Amer. Math. Soc. **134**
  (2006), 1355–1358, `doi:10.1090/s0002-9939-05-08081-0`.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. **43**, Amer.
  Math. Soc., 1995, `doi:10.1090/coll/043`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE
open Filter InnerProductSpace Matrix Metric Set TopologicalSpace
open TauCeti.PDE (basisBilin basisBilin_apply bilin_eq_sum_basisBilin coefficientSymmetricPart
  coefficientSymmetricPart_apply contDiffOn_four_of_nonlinear_elliptic
  contDiffOn_three_and_partial_holder_of_nonlinear_elliptic exists_interior_evansKrylov_holder
  gradMat gradMat_apply norm_basisBilin_le)
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

section BilinearBridgeAndRegularity

/-- Continuous linear map sending a continuous bilinear form on `EuclideanSpace ℝ (Fin n)` to its
coordinate matrix in the standard orthonormal basis. -/
@[expose] def bilinToMatrix {n : ℕ} :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ where
  toFun B := Matrix.of fun i j ↦
    B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  map_add' B₁ B₂ := by ext i j; simp
  map_smul' c B := by ext i j; simp
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))).continuous)

@[simp]
theorem bilinToMatrix_apply {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i j : Fin n) :
    bilinToMatrix B i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- On any `C²` function `u`, `bilinToMatrix (fderiv ℝ (fderiv ℝ u) x)` equals
`coordHessianMatrix u x`. -/
theorem bilinToMatrix_fderiv_fderiv_eq_hessianMatrix {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    bilinToMatrix (fderiv ℝ (fderiv ℝ u) x) = coordHessianMatrix u x := by
  ext i j
  rw [bilinToMatrix_apply, coordHessianMatrix_apply, partialDeriv_apply, partialDeriv_def]
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hc : HasFDerivAt (fun y ↦ fderiv ℝ u y ej)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hd.hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- The matrix norm of `bilinToMatrix B` is bounded above by the operator norm `‖B‖`. -/
theorem norm_bilinToMatrix_le {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖bilinToMatrix B‖ ≤ ‖B‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg B)]
  intro i j
  rw [bilinToMatrix_apply]
  calc ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
      ≤ ‖B (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin n))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖B‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖) *
          ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖B‖ := by simp [PiLp.norm_single]

/-- At any `C²` point `x` of `u`, the matrix norm of `coordHessianMatrix u x` is bounded above by
`‖fderiv ℝ (fderiv ℝ u) x‖`. -/
theorem norm_hessianMatrix_le_fderiv_fderiv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    ‖coordHessianMatrix u x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [← bilinToMatrix_fderiv_fderiv_eq_hessianMatrix hu]
  exact norm_bilinToMatrix_le _

/-- At any `C²` point `x` of `u` on `ℝ^{n+1}`, `‖fderiv ℝ (fderiv ℝ u) x‖` is bounded above by
`((n + 1 : ℝ) ^ 2) * ‖coordHessianMatrix u x‖`. -/
theorem norm_fderiv_fderiv_le_card_sq_mul_hessianMatrix {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ContDiffAt ℝ 2 u x) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ((n + 1 : ℝ) ^ 2) * ‖coordHessianMatrix u x‖ := by
  let B := fderiv ℝ (fderiv ℝ u) x
  have hB_eq := bilinToMatrix_fderiv_fderiv_eq_hessianMatrix hu
  let f : Fin (n + 1) → Fin (n + 1) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :=
    fun i j ↦
      B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) • basisBilin i j
  have hf_le : ∀ i j, ‖f i j‖ ≤ ‖coordHessianMatrix u x‖ := fun i j ↦ by
    have hent : ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
        ‖coordHessianMatrix u x‖ := by
      rw [← bilinToMatrix_apply, hB_eq]; exact Matrix.norm_apply_le_norm _
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      ((mul_le_mul hent (norm_basisBilin_le i j) (norm_nonneg (basisBilin i j))
        (norm_nonneg _)).trans_eq (mul_one _))
  calc ‖B‖ = ‖∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j‖ :=
        congrArg norm (bilin_eq_sum_basisBilin B)
    _ ≤ ∑ i : Fin (n + 1), ‖∑ j : Fin (n + 1), f i j‖ :=
        norm_sum_le (Finset.univ : Finset (Fin (n + 1))) (fun i ↦ ∑ j, f i j)
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖f i j‖ :=
        Finset.sum_le_sum fun i _ ↦
          norm_sum_le (Finset.univ : Finset (Fin (n + 1))) (fun j ↦ f i j)
    _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), ‖coordHessianMatrix u x‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf_le i j
    _ = ((n + 1 : ℝ) ^ 2) * ‖coordHessianMatrix u x‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma isBoundedLinearMap_bilinToMatrix {n : ℕ} :
    @IsBoundedLinearMap ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Matrix (Fin n) (Fin n) ℝ) _
      NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule
      NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule
      (fun A ↦ bilinToMatrix A) :=
  { map_add := bilinToMatrix.map_add
    map_smul := bilinToMatrix.map_smul
    bound := ⟨1, one_pos, fun B ↦ by simpa using norm_bilinToMatrix_le B⟩ }

private lemma contDiff_lagrangianPhase_bilinToMatrix {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ lagrangianPhase (bilinToMatrix B)) :=
  contDiff_lagrangianPhase.comp isBoundedLinearMap_bilinToMatrix.contDiff

/-- **Yuan's exponentially transformed operator** on continuous bilinear forms on `ℝ^n`:
`yuanTransformedOperator μ B = -Real.exp (-μ * lagrangianPhase (bilinToMatrix B))`. -/
@[expose] def yuanTransformedOperator {n : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : ℝ :=
  -Real.exp (-μ * lagrangianPhase (bilinToMatrix B))

/-- Definitional unfolding of `yuanTransformedOperator`. -/
theorem yuanTransformedOperator_def {n : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    yuanTransformedOperator μ B = -Real.exp (-μ * lagrangianPhase (bilinToMatrix B)) := rfl

/-- For every `μ : ℝ`, `yuanTransformedOperator μ` is `C^∞` on continuous bilinear forms on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_yuanTransformedOperator {n : ℕ} (μ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (yuanTransformedOperator (n := n) μ) :=
  show ContDiff ℝ (⊤ : ℕ∞)
      (fun B ↦ -Real.exp (-μ * lagrangianPhase (bilinToMatrix B))) from
    (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_lagrangianPhase_bilinToMatrix)).neg

private lemma fderiv_lagrangianPhase_eq_spectral {n : ℕ}
    (M H : Matrix (Fin n) (Fin n) ℝ) :
    let hM := isHermitian_coefficientSymmetricPart M
    let U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
    fderiv ℝ lagrangianPhase M H =
      ∑ k : Fin n,
        ((Uᵀ * coefficientSymmetricPart H * U) k k) / (1 + hM.eigenvalues k ^ 2) := by
  intro hM U
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := coefficientSymmetricPart
        map_add' := fun A B ↦ by
          ext i j; simp only [coefficientSymmetricPart_apply, Matrix.add_apply]; ring
        map_smul' := fun c A ↦ by
          ext i j; simp only [coefficientSymmetricPart_apply, Matrix.smul_apply,
            RingHom.id_apply, smul_eq_mul]; ring }
  have hcompL : (fun A ↦ lagrangianPhase (L A)) = lagrangianPhase :=
    funext lagrangianPhase_coefficientSymmetricPart
  have hdL : HasFDerivAt (fun A ↦ lagrangianPhase (L A))
      ((fderiv ℝ lagrangianPhase (L M)).comp L) M :=
    HasFDerivAt.comp M (differentiable_lagrangianPhase (L M)).hasFDerivAt L.hasFDerivAt
  have hfdL : (fderiv ℝ lagrangianPhase (L M)).comp L = fderiv ℝ lagrangianPhase M := by
    rw [← hdL.fderiv, hcompL]
  have hsym : fderiv ℝ lagrangianPhase M H =
      fderiv ℝ lagrangianPhase (coefficientSymmetricPart M) (coefficientSymmetricPart H) := by
    simpa [L] using (DFunLike.congr_fun hfdL H).symm
  rw [hsym, fderiv_lagrangianPhase_isHermitian hM]

private lemma bilinToMatrix_basisBilin_apply {m : ℕ} (i j p q : Fin (m + 1)) :
    bilinToMatrix (basisBilin i j) p q = if p = i ∧ q = j then 1 else 0 := by
  rw [bilinToMatrix_apply, basisBilin_apply]
  have hp : (EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))).ofLp i =
      if i = p then 1 else 0 := by
    rw [PiLp.ofLp_single, Pi.single_apply]
  have hq : (EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))).ofLp j =
      if j = q then 1 else 0 := by
    rw [PiLp.ofLp_single, Pi.single_apply]
  rw [hp, hq]
  by_cases hpi : p = i <;> by_cases hqj : q = j
  · subst hpi hqj; simp
  · have hjq : j ≠ q := Ne.symm hqj; simp [hpi, hqj, hjq]
  · have hip : i ≠ p := Ne.symm hpi; simp [hpi, hqj, hip]
  · have hip : i ≠ p := Ne.symm hpi; have hjq : j ≠ q := Ne.symm hqj
    simp [hpi, hqj, hip, hjq]

private lemma quadraticForm_gradMat_lagrangianPhase_bilinToMatrix {m : ℕ}
    (B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :
    (∀ i j : Fin (m + 1),
      gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B i j =
        ∑ k : Fin (m + 1),
          ((isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvectorUnitary :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i k *
          ((isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvectorUnitary :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j k /
          (1 + (isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues k ^ 2)) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B).toQuadraticForm' ξ =
        ∑ k : Fin (m + 1),
          (∑ i : Fin (m + 1), ξ i *
            ((isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvectorUnitary :
              Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i k) ^ 2 /
          (1 + (isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues k ^ 2)) := by
  set M := bilinToMatrix B
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := ↑hM.eigenvectorUnitary
  have hentry : ∀ i j : Fin (m + 1),
      gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B i j =
        ∑ k : Fin (m + 1), U i k * U j k / (1 + hM.eigenvalues k ^ 2) := fun i j ↦ by
    have hcomp := (differentiable_lagrangianPhase M).hasFDerivAt.comp B
      (isBoundedLinearMap_bilinToMatrix.hasFDerivAt (x := B))
    rw [gradMat_apply, show (fun A ↦ lagrangianPhase (bilinToMatrix A)) =
        lagrangianPhase ∘ (fun A ↦ bilinToMatrix A) from rfl, hcomp.fderiv]
    change fderiv ℝ lagrangianPhase M (bilinToMatrix (basisBilin i j)) = _
    rw [fderiv_lagrangianPhase_eq_spectral]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hsym_basis : coefficientSymmetricPart (bilinToMatrix (basisBilin i j)) =
        (1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)) := by
      ext p q
      rw [coefficientSymmetricPart_apply, bilinToMatrix_basisBilin_apply,
        bilinToMatrix_basisBilin_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : (if p = i ∧ q = j then (1 : ℝ) else 0) = if i = p ∧ j = q then 1 else 0 :=
        if_congr (and_congr eq_comm eq_comm) rfl rfl
      have h2 : (if q = i ∧ p = j then (1 : ℝ) else 0) = if j = p ∧ i = q then 1 else 0 :=
        if_congr (and_comm.trans (and_congr eq_comm eq_comm)) rfl rfl
      rw [h1, h2]
      ring
    rw [hsym_basis, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    have hsingle : ∀ a b : Fin (m + 1),
        (Uᵀ * Matrix.single a b (1 : ℝ) * U) k k = U a k * U b k := fun a b ↦ by
      rw [Matrix.mul_apply]
      have hleft : ∀ q : Fin (m + 1),
          (Uᵀ * Matrix.single a b (1 : ℝ)) k q = if q = b then U a k else 0 := fun q ↦ by
        rw [Matrix.mul_apply]
        have hterm : ∀ p : Fin (m + 1),
            Uᵀ k p * Matrix.single a b (1 : ℝ) p q =
              if p = a then (if q = b then U a k else 0) else 0 := fun p ↦ by
          rw [Matrix.transpose_apply, Matrix.single_apply]
          by_cases hpa : p = a <;> by_cases hqb : q = b
          · subst hpa hqb; simp
          · have hbq : b ≠ q := Ne.symm hqb; simp [hpa, hqb, hbq]
          · have hap : a ≠ p := Ne.symm hpa; simp [hpa, hqb, hap]
          · have hap : a ≠ p := Ne.symm hpa; simp [hpa, hap]
        simp_rw [hterm]
        simp
      simp_rw [hleft, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsingle i j, hsingle j i]
    ring
  refine ⟨hentry, fun ξ ↦ ?_⟩
  have hquad_def : (gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B).toQuadraticForm' ξ =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ξ i * gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B i j * ξ j := by
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_def]
  have hswap_sum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ξ i * gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B i j * ξ j =
      ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ξ i * (U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j := by
    simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
            ξ i * (U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j
        = ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), ∑ j : Fin (m + 1),
            ξ i * (U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            ξ i * (U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j := Finset.sum_comm
  rw [hswap_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  symm
  rw [sq, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_eigenvalues_bilinToMatrix_le {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
    |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤
      (n : ℝ) * ‖B‖ := by
  set A := bilinToMatrix B
  have hent : ∀ p q : Fin n, ‖coefficientSymmetricPart A p q‖ ≤ ‖A‖ := fun p q ↦ by
    rw [coefficientSymmetricPart_apply, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hpq : |A p q| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A
    have hqp : |A q p| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A
    linarith [abs_add_le (A p q) (A q p)]
  have h0 := (isHermitian_coefficientSymmetricPart A).abs_eigenvalues₀_le_of_entry_le hent
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)
  have h1 : |(isHermitian_coefficientSymmetricPart A).eigenvalues i| ≤ (n : ℝ) * ‖A‖ := by
    simpa [Matrix.IsHermitian.eigenvalues, Fintype.card_fin] using h0
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_bilinToMatrix_le B) (Nat.cast_nonneg n))

private lemma uniformElliptic_lagrangianPhase_bilinToMatrix {m : ℕ} (R : ℝ) :
    let F_op := fun A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ lagrangianPhase (bilinToMatrix A)
    let lam : ℝ := 1 / (1 + R ^ 2)
    let Lam : ℝ := (m + 1 : ℝ)
    0 < lam ∧ lam ≤ Lam ∧
    ∀ B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ,
      (∀ i : Fin (m + 1),
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R) →
      (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        lam * ‖ξ‖ ^ 2 ≤ (gradMat F_op B).toQuadraticForm' ξ) ∧
      (∀ η ξ : EuclideanSpace ℝ (Fin (m + 1)),
        |η ⬝ᵥ (gradMat F_op B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) := by
  intro F_op lam Lam
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_le_Lam : lam ≤ Lam := by
    have h1 : 1 / (1 + R ^ 2) ≤ 1 := div_le_self zero_le_one (by nlinarith [sq_nonneg R])
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_cast; omega
    exact h1.trans hm1
  refine ⟨hlam_pos, hlam_le_Lam, fun B hB_eig ↦ ?_⟩
  obtain ⟨hentry_F, hquad_F⟩ := quadraticForm_gradMat_lagrangianPhase_bilinToMatrix (m := m) B
  set hM := isHermitian_coefficientSymmetricPart (bilinToMatrix B)
  set U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := ↑hM.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have horth_norm : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      ∑ k : Fin (m + 1), (∑ i : Fin (m + 1), ξ i * U i k) ^ 2 = ‖ξ‖ ^ 2 := fun ξ ↦ by
    have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin (m + 1), (ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (ξ i) ▸ sq_abs (ξ i)
    rw [hnorm_sq]
    have hUT_sq : ∑ k : Fin (m + 1), (∑ i : Fin (m + 1), ξ i * U i k) ^ 2 =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ξ i * ξ j * ∑ k : Fin (m + 1), U i k * U j k := by
      simp_rw [sq, Finset.sum_mul]
      conv_lhs =>
        arg 2; ext k; arg 2; ext i
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hUT_sq]
    have hrow : ∀ i j : Fin (m + 1),
        ∑ k : Fin (m + 1), U i k * U j k = if i = j then 1 else 0 := fun i j ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU i) j
    simp_rw [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [hquad_F ξ, ← horth_norm ξ]
    dsimp only [lam]
    rw [one_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have heig_sq : hM.eigenvalues k ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_eig k) 2
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  · have hbilin : η ⬝ᵥ (gradMat F_op B *ᵥ ξ) =
        ∑ k : Fin (m + 1),
          (∑ i : Fin (m + 1), η i * U i k) * (∑ j : Fin (m + 1), ξ j * U j k) /
            (1 + hM.eigenvalues k ^ 2) := by
      simp only [dotProduct, mulVec]
      have hentry_F' : ∀ i j : Fin (m + 1), gradMat F_op B i j =
          ∑ k : Fin (m + 1), U i k * U j k / (1 + hM.eigenvalues k ^ 2) := hentry_F
      simp_rw [hentry_F']
      have h1 : ∀ i : Fin (m + 1),
          η i * ∑ j : Fin (m + 1),
            (∑ k : Fin (m + 1), U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j =
          ∑ k : Fin (m + 1),
            (η i * U i k) * (∑ j : Fin (m + 1), ξ j * U j k) /
              (1 + hM.eigenvalues k ^ 2) := fun i ↦ by
        rw [Finset.mul_sum]
        have hswap : ∑ j : Fin (m + 1),
            η i * ((∑ k : Fin (m + 1), U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j) =
            ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
              (η i * U i k) * (ξ j * U j k) / (1 + hM.eigenvalues k ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have : η i * ((∑ k : Fin (m + 1),
              U i k * U j k / (1 + hM.eigenvalues k ^ 2)) * ξ j) =
              (η i * ξ j) * ∑ k : Fin (m + 1),
                U i k * U j k / (1 + hM.eigenvalues k ^ 2) := by ring
          rw [this, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_div, ← Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hbilin]
    have hcoord_η : ∀ k : Fin (m + 1),
        |∑ i : Fin (m + 1), η i * U i k| ≤ ‖η‖ := fun k ↦ by
      have hsq_le : |∑ i : Fin (m + 1), η i * U i k| ^ 2 ≤ ‖η‖ ^ 2 := by
        rw [sq_abs, ← horth_norm η]
        exact Finset.single_le_sum (f := fun l ↦ (∑ i : Fin (m + 1), η i * U i l) ^ 2)
          (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg η)).2
    have hcoord_ξ : ∀ k : Fin (m + 1),
        |∑ j : Fin (m + 1), ξ j * U j k| ≤ ‖ξ‖ := fun k ↦ by
      have hsq_le : |∑ j : Fin (m + 1), ξ j * U j k| ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [sq_abs, ← horth_norm ξ]
        exact Finset.single_le_sum (f := fun l ↦ (∑ j : Fin (m + 1), ξ j * U j l) ^ 2)
          (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg ξ)).2
    calc |∑ k : Fin (m + 1),
            (∑ i : Fin (m + 1), η i * U i k) * (∑ j : Fin (m + 1), ξ j * U j k) /
              (1 + hM.eigenvalues k ^ 2)|
        ≤ ∑ k : Fin (m + 1),
            |(∑ i : Fin (m + 1), η i * U i k) * (∑ j : Fin (m + 1), ξ j * U j k) /
              (1 + hM.eigenvalues k ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (m + 1), (‖η‖ * ‖ξ‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + hM.eigenvalues k ^ 2)]
          calc |∑ i : Fin (m + 1), η i * U i k| * |∑ j : Fin (m + 1), ξ j * U j k| /
                  (1 + hM.eigenvalues k ^ 2)
              ≤ |∑ i : Fin (m + 1), η i * U i k| * |∑ j : Fin (m + 1), ξ j * U j k| :=
                div_le_self (by positivity) (by nlinarith)
            _ ≤ ‖η‖ * ‖ξ‖ :=
                mul_le_mul (hcoord_η k) (hcoord_ξ k) (abs_nonneg _) (norm_nonneg η)
      _ = Lam * ‖η‖ * ‖ξ‖ := by
          simp only [Lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring

private lemma uniformElliptic_yuanTransformedOperator {m : ℕ} {R μ : ℝ} (hμ : 0 < μ) :
    let lam : ℝ := μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) / (1 + R ^ 2)
    let Lam : ℝ := (m + 2 : ℝ) * μ * Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2)))
    0 < lam ∧ lam ≤ Lam ∧
    ∀ B : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ,
      (∀ i : Fin (m + 2),
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R) →
      (∀ ξ : EuclideanSpace ℝ (Fin (m + 2)),
        lam * ‖ξ‖ ^ 2 ≤ (gradMat (yuanTransformedOperator μ) B).toQuadraticForm' ξ) ∧
      (∀ η ξ : EuclideanSpace ℝ (Fin (m + 2)),
        |η ⬝ᵥ (gradMat (yuanTransformedOperator μ) B *ᵥ ξ)| ≤
          Lam * ‖η‖ * ‖ξ‖) := by
  intro lam Lam
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_le_Lam : lam ≤ Lam := by
    dsimp only [lam, Lam]
    have hpos_arg : 0 < (m + 2 : ℝ) * (Real.pi / 2) := by positivity [Real.pi_pos]
    have hexp_le : Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) ≤
        Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2))) := Real.exp_le_exp.mpr (by nlinarith)
    have hdiv_le : μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) / (1 + R ^ 2) ≤
        μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) :=
      div_le_self (by positivity) (by nlinarith)
    have hm1 : (1 : ℝ) ≤ (m + 2 : ℝ) := by norm_cast; omega
    calc μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) / (1 + R ^ 2)
        ≤ 1 * (μ * Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2)))) := by
          linarith [hdiv_le, mul_le_mul_of_nonneg_left hexp_le hμ.le]
      _ ≤ (m + 2 : ℝ) * (μ * Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2)))) :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = (m + 2 : ℝ) * μ * Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2))) := by ring
  obtain ⟨_, _, hell_F⟩ := uniformElliptic_lagrangianPhase_bilinToMatrix (m := m + 1) R
  refine ⟨hlam_pos, hlam_le_Lam, fun B hB_eig ↦ ?_⟩
  let F_op := fun A : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ ↦ lagrangianPhase (bilinToMatrix A)
  have hF_fd : HasFDerivAt F_op (fderiv ℝ F_op B) B :=
    (contDiff_lagrangianPhase_bilinToMatrix.differentiable (by simp) B).hasFDerivAt
  have hG_fderiv : fderiv ℝ (yuanTransformedOperator μ) B =
      (μ * Real.exp (-μ * F_op B)) • fderiv ℝ F_op B := by
    have h3 := (HasFDerivAt.exp (HasFDerivAt.const_mul (a := F_op) hF_fd (-μ))).neg
    rw [show yuanTransformedOperator (n := m + 2) μ = -fun A ↦ Real.exp (-μ * F_op A) from rfl,
      h3.fderiv]
    ext H; simp only [neg_apply, smul_apply, smul_eq_mul]; ring
  have hgrad_scale : gradMat (yuanTransformedOperator μ) B =
      (μ * Real.exp (-μ * F_op B)) • gradMat F_op B := by
    ext i j; simp [gradMat_apply, hG_fderiv]
  have hF_abs : |F_op B| ≤ (m + 2 : ℝ) * (Real.pi / 2) := by
    have hup := lagrangianPhase_lt_mul_pi_div_two (by omega) (bilinToMatrix B)
    have hlo := neg_mul_pi_div_two_lt_lagrangianPhase (by omega) (bilinToMatrix B)
    rw [Nat.cast_add, Nat.cast_ofNat] at hup hlo; exact abs_le.mpr ⟨hlo.le, hup.le⟩
  set fac : ℝ := μ * Real.exp (-μ * F_op B)
  have hfac_pos : 0 < fac := by positivity
  have hfac_low : μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) ≤ fac :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hF_abs).2])) hμ.le
  have hfac_high : fac ≤ μ * Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hF_abs).1])) hμ.le
  obtain ⟨hlow_F, hhigh_F⟩ := hell_F B hB_eig
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [hgrad_scale, Matrix.toQuadraticForm'_smul, smul_apply, smul_eq_mul]
    exact (show lam * ‖ξ‖ ^ 2 = (μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2)))) *
      ((1 / (1 + R ^ 2)) * ‖ξ‖ ^ 2) by dsimp only [lam]; ring).symm ▸
      mul_le_mul hfac_low (hlow_F ξ) (by positivity) hfac_pos.le
  · rw [hgrad_scale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
      abs_of_pos hfac_pos]
    have hhi : |η ⬝ᵥ (gradMat F_op B *ᵥ ξ)| ≤ (m + 2 : ℝ) * ‖η‖ * ‖ξ‖ :=
      (hhigh_F η ξ).trans_eq (by push_cast; ring)
    exact (mul_le_mul hfac_high hhi (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp only [Lam]; ring)

private def yuanSupercriticalCone (m : ℕ) (R δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ) :=
  {B | (∀ i : Fin (m + 2),
      |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| < R) ∧
    (m : ℝ) * (Real.pi / 2) + δ < lagrangianPhase (bilinToMatrix B)}

private lemma mem_yuanSupercriticalCone_of_hessian_bound {m : ℕ} {M₂ δ : ℝ}
    {u ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} {x : EuclideanSpace ℝ (Fin (m + 2))}
    (hu : ContDiffAt ℝ 2 u x) (hbd : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂)
    (hψ_sup : (m : ℝ) * (Real.pi / 2) + δ < ψ x)
    (hpde : lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    fderiv ℝ (fderiv ℝ u) x ∈ yuanSupercriticalCone m ((m + 2 : ℝ) * M₂ + 1) δ := by
  have hbil : bilinToMatrix (fderiv ℝ (fderiv ℝ u) x) = coordHessianMatrix u x :=
    bilinToMatrix_fderiv_fderiv_eq_hessianMatrix hu
  refine ⟨fun i ↦ ?_, by rw [hbil, hpde]; exact hψ_sup⟩
  have h1 := abs_eigenvalues_bilinToMatrix_le (fderiv ℝ (fderiv ℝ u) x) i
  have h3 := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ m + 2)
  rw [Nat.cast_add, Nat.cast_ofNat] at h1; linarith

private lemma isOpen_and_concaveOn_yuanTransformedOperator {m : ℕ} {R δ μ : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hμ : yuanConcavityExponent R δ ≤ μ) :
    IsOpen (yuanSupercriticalCone m R δ) ∧ Convex ℝ (yuanSupercriticalCone m R δ) ∧
      ConcaveOn ℝ (yuanSupercriticalCone m R δ) (yuanTransformedOperator μ) := by
  let U_cone := yuanSupercriticalCone m R δ
  have hopen : IsOpen U_cone := by
    dsimp only [U_cone, yuanSupercriticalCone]
    rw [Set.ofPred_and]
    refine IsOpen.inter ?_
      (isOpen_lt continuous_const (continuous_lagrangianPhase.comp bilinToMatrix.continuous))
    have hsym_cont : Continuous fun B : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ ↦
        (⟨coefficientSymmetricPart (bilinToMatrix B),
          isHermitian_coefficientSymmetricPart _⟩ :
          {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ // M.IsHermitian}) :=
      Continuous.subtype_mk (continuous_pi fun p ↦ continuous_pi fun q ↦ by
        simp only [coefficientSymmetricPart_apply]
        exact (((continuous_apply q).comp ((continuous_apply p).comp bilinToMatrix.continuous)).add
          ((continuous_apply p).comp
            ((continuous_apply q).comp bilinToMatrix.continuous))).div_const 2) _
    rw [show {B : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ |
        ∀ i : Fin (m + 2),
          |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| < R} =
        ⋂ i : Fin (m + 2), {B |
          |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| < R} by
      ext B; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
    exact continuous_abs.comp ((continuous_apply i).comp
      (Matrix.continuous_eigenvalues.comp hsym_cont))
  have hconv_and_conc :
      Convex ℝ U_cone ∧ ConcaveOn ℝ U_cone (yuanTransformedOperator μ) := by
    have hmat_conc :=
      concaveOn_neg_exp_lagrangianPhase (n := m + 2) (by omega) hR.le hδ0 hδ_le hμ
    have hm_sub : ((m + 2 : ℕ) : ℝ) - 2 = (m : ℝ) := by push_cast; ring
    have hconv : Convex ℝ U_cone := by
      intro B₀ hB₀ B₁ hB₁ a b ha hb hab
      have hne_fin : (Finset.univ : Finset (Fin (m + 2))).Nonempty := Finset.univ_nonempty
      set R₀ : ℝ := Finset.univ.sup' hne_fin fun i ↦
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B₀)).eigenvalues i|
      set R₁ : ℝ := Finset.univ.sup' hne_fin fun i ↦
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B₁)).eigenvalues i|
      set R' : ℝ := max 0 (max R₀ R₁)
      have hR'_nn : 0 ≤ R' := le_max_left _ _
      have hR'_lt : R' < R :=
        max_lt hR (max_lt ((Finset.sup'_lt_iff hne_fin).mpr fun i _ ↦ hB₀.1 i)
          ((Finset.sup'_lt_iff hne_fin).mpr fun i _ ↦ hB₁.1 i))
      have hcone_R' := (concaveOn_neg_exp_lagrangianPhase (n := m + 2) (by omega)
        hR'_nn hδ0 hδ_le (le_refl (yuanConcavityExponent R' δ))).1
      have hM₀_R' : bilinToMatrix B₀ ∈
          {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ |
            (∀ i, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R') ∧
            (((m + 2 : ℕ) : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M} :=
        ⟨fun i ↦ (Finset.le_sup' (f := fun j ↦
            |(isHermitian_coefficientSymmetricPart (bilinToMatrix B₀)).eigenvalues j|)
            (Finset.mem_univ i)).trans ((le_max_left R₀ R₁).trans (le_max_right 0 _)),
          by rw [hm_sub]; exact hB₀.2.le⟩
      have hM₁_R' : bilinToMatrix B₁ ∈
          {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ |
            (∀ i, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R') ∧
            (((m + 2 : ℕ) : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M} :=
        ⟨fun i ↦ (Finset.le_sup' (f := fun j ↦
            |(isHermitian_coefficientSymmetricPart (bilinToMatrix B₁)).eigenvalues j|)
            (Finset.mem_univ i)).trans ((le_max_right R₀ R₁).trans (le_max_right 0 _)),
          by rw [hm_sub]; exact hB₁.2.le⟩
      have heig_comb := (hcone_R' hM₀_R' hM₁_R' ha hb hab).1
      set c' : ℝ :=
        min (lagrangianPhase (bilinToMatrix B₀)) (lagrangianPhase (bilinToMatrix B₁))
      have hc'_gt : (m : ℝ) * (Real.pi / 2) + δ < c' := lt_min hB₀.2 hB₁.2
      have hconv_c' := convex_superlevel_lagrangianPhase (n := m + 2) (by omega) (c := c')
        (by rw [hm_sub]; linarith)
      have hM₀_c' : bilinToMatrix B₀ ∈ {M | c' ≤ lagrangianPhase M} :=
        min_le_left (lagrangianPhase (bilinToMatrix B₀)) (lagrangianPhase (bilinToMatrix B₁))
      have hM₁_c' : bilinToMatrix B₁ ∈ {M | c' ≤ lagrangianPhase M} :=
        min_le_right (lagrangianPhase (bilinToMatrix B₀)) (lagrangianPhase (bilinToMatrix B₁))
      have hph_comb :
          c' ≤ lagrangianPhase (a • bilinToMatrix B₀ + b • bilinToMatrix B₁) :=
        hconv_c' hM₀_c' hM₁_c' ha hb hab
      refine ⟨fun i ↦ ?_, ?_⟩
      · simpa only [map_add, map_smul] using (heig_comb i).trans_lt hR'_lt
      · simpa only [map_add, map_smul] using hc'_gt.trans_le hph_comb
    refine ⟨hconv, ⟨hconv, fun B₀ hB₀ B₁ hB₁ a b ha hb hab ↦ ?_⟩⟩
    have hM₀_mem : bilinToMatrix B₀ ∈
        {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ |
          (∀ i, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
          (((m + 2 : ℕ) : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M} :=
      ⟨fun i ↦ (hB₀.1 i).le, by rw [hm_sub]; exact hB₀.2.le⟩
    have hM₁_mem : bilinToMatrix B₁ ∈
        {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ |
          (∀ i, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
          (((m + 2 : ℕ) : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M} :=
      ⟨fun i ↦ (hB₁.1 i).le, by rw [hm_sub]; exact hB₁.2.le⟩
    have hineq := hmat_conc.2 hM₀_mem hM₁_mem ha hb hab
    simpa only [yuanTransformedOperator_def, map_add, map_smul] using hineq
  exact ⟨hopen, hconv_and_conc.1, hconv_and_conc.2⟩

/-- **Scale-invariant interior Evans–Krylov $C^{2,\gamma}$ estimate for supercritical
Lagrangian mean curvature solutions** (`n = m + 2 ≥ 2`): for every Hessian bound `M₂ ≥ 0` and
supercritical phase margin `0 < δ ≤ π / 2`, there exist universal constants `γ ∈ (0, 1)` and
`C > 0` depending only on `(m, M₂, δ)` such that for every ball `ball x₀ r` (`r > 0`), `C⁴`
function `u`, and `C²` phase `ψ` satisfying `‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂` on
`closedBall x₀ r`, `(m : ℝ) * (π / 2) + δ < ψ x`, and
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on `ball x₀ r`, one has the interior $C^{2,\gamma}$
bound on `closedBall x₀ (r / 2)`:
`‖D²u(x) - D²u(y)‖ ≤`
`  C * (M₂ + r * Mψ₁ + (r * Mψ₁) ^ 2 + r ^ 2 * Mψ₂) * (‖x - y‖ / r) ^ γ`. -/
theorem exists_supercritical_lagrangianPhase_evansKrylov_holder (m : ℕ) {M₂ δ : ℝ}
    (hM₂ : 0 ≤ M₂) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (m + 2))⦄ ⦃r Mψ₁ Mψ₂ : ℝ⦄
        ⦃u ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ⦄,
        0 < r → 0 ≤ Mψ₁ → 0 ≤ Mψ₂ →
        ContDiffOn ℝ 4 u (ball x₀ r) →
        ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ r) →
        (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂) →
        ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, (m : ℝ) * (Real.pi / 2) + δ < ψ x) →
        (∀ x ∈ ball x₀ r, ‖fderiv ℝ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ Mψ₂) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            C_EK * (M₂ + r * Mψ₁ + (r * Mψ₁) ^ 2 + r ^ 2 * Mψ₂) *
              (‖x - y‖ / r) ^ γ := by
  set R_eig : ℝ := (m + 2 : ℝ) * M₂ + 1
  have hR_pos : 0 < R_eig := by positivity
  set μ : ℝ := yuanConcavityExponent R_eig δ
  have hμ_pos : 0 < μ := yuanConcavityExponent_pos hR_pos hδ0 hδ_le
  set lam : ℝ := μ * Real.exp (-μ * ((m + 2 : ℝ) * (Real.pi / 2))) / (1 + R_eig ^ 2)
  set Lam : ℝ := (m + 2 : ℝ) * μ * Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2)))
  obtain ⟨hlam_pos, hlam_le_Lam, hell⟩ :=
    uniformElliptic_yuanTransformedOperator (m := m) (R := R_eig) hμ_pos
  obtain ⟨hU_open, hU_conv, hU_conc⟩ :=
    isOpen_and_concaveOn_yuanTransformedOperator (m := m) hR_pos hδ0 hδ_le (le_refl μ)
  obtain ⟨γ, cEK, hγ0, hγ1, hcEK, hEK⟩ :=
    exists_interior_evansKrylov_holder (n := m + 1) hlam_pos hlam_le_Lam
  set E_max : ℝ := Real.exp (μ * ((m + 2 : ℝ) * (Real.pi / 2)))
  set C_out : ℝ := cEK * max 1 (max (μ * E_max) (max (μ ^ 2 * E_max) (μ * E_max)))
  refine ⟨γ, C_out, hγ0, hγ1, mul_pos hcEK (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro x₀ r Mψ₁ Mψ₂ u ψ hr hMψ₁ hMψ₂
    hu4 hD2u_cont hD2u_bd hψ2 hψ_sup hDψ₁ hDψ₂ hpde
  let g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun x ↦ -Real.exp (-μ * ψ x)
  have hg_c2 : ContDiffOn ℝ 2 g (ball x₀ r) :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hψ2)).neg
  have hu_img : ∀ x ∈ ball x₀ r,
      fderiv ℝ (fderiv ℝ u) x ∈ yuanSupercriticalCone m R_eig δ := fun x hx ↦
    mem_yuanSupercriticalCone_of_hessian_bound
      ((hu4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx))
      (hD2u_bd x (ball_subset_closedBall hx)) (hψ_sup x hx) (hpde x hx)
  -- Bounds on `‖fderiv ℝ g x‖` and `‖fderiv ℝ (fderiv ℝ g) x‖` on `ball x₀ r`:
  have hψ_abs : ∀ x ∈ ball x₀ r, |ψ x| ≤ (m + 2 : ℝ) * (Real.pi / 2) := fun x hx ↦ by
    rw [← hpde x hx]
    have hup := lagrangianPhase_lt_mul_pi_div_two (by omega) (coordHessianMatrix u x)
    have hlo := neg_mul_pi_div_two_lt_lagrangianPhase (by omega) (coordHessianMatrix u x)
    rw [Nat.cast_add, Nat.cast_ofNat] at hup hlo
    exact abs_le.mpr ⟨hlo.le, hup.le⟩
  have hexp_ψ_le : ∀ x ∈ ball x₀ r, Real.exp (-μ * ψ x) ≤ E_max := fun x hx ↦ by
    dsimp only [E_max]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hψ_abs x hx)).1])
  have hg_d1_eq : ∀ x ∈ ball x₀ r,
      fderiv ℝ g x = (μ * Real.exp (-μ * ψ x)) • fderiv ℝ ψ x := fun x hx ↦ by
    have hψ_at : DifferentiableAt ℝ ψ x :=
      (hψ2.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
    have h1 : HasFDerivAt (fun y ↦ -μ * ψ y) ((-μ) • fderiv ℝ ψ x) x :=
      hψ_at.hasFDerivAt.const_mul (-μ)
    have h2 : HasFDerivAt g (-(Real.exp (-μ * ψ x) • ((-μ) • fderiv ℝ ψ x))) x :=
      (HasFDerivAt.exp h1).neg
    rw [h2.fderiv]
    ext v; simp only [neg_apply, smul_apply, smul_eq_mul]; ring
  have hg_d1_bd : ∀ x ∈ ball x₀ r,
      ‖fderiv ℝ g x‖ ≤ (μ * E_max) * Mψ₁ := fun x hx ↦ by
    rw [hg_d1_eq x hx, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_ψ_le x hx) hμ_pos.le)
      (hDψ₁ x hx) (norm_nonneg _) (by positivity)
  have hg_d2_bd : ∀ x ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
        (μ * E_max) * Mψ₂ + (μ ^ 2 * E_max) * Mψ₁ ^ 2 := fun x hx ↦ by
    have hev : fderiv ℝ g =ᶠ[𝓝 x]
        fun y ↦ (μ * Real.exp (-μ * ψ y)) • fderiv ℝ ψ y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hg_d1_eq y hy
    rw [hev.fderiv_eq]
    have hψ_c2_at : ContDiffAt ℝ 2 ψ x := hψ2.contDiffAt (isOpen_ball.mem_nhds hx)
    have hψ_d1_at : DifferentiableAt ℝ ψ x := hψ_c2_at.differentiableAt (by norm_num)
    have hDψ_d1_at : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      (hψ_c2_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsc : HasFDerivAt (fun y ↦ μ * Real.exp (-μ * ψ y))
        ((-μ ^ 2 * Real.exp (-μ * ψ x)) • fderiv ℝ ψ x) x := by
      have h1 : HasFDerivAt (fun y ↦ -μ * ψ y) ((-μ) • fderiv ℝ ψ x) x :=
        hψ_d1_at.hasFDerivAt.const_mul (-μ)
      have h2 := (HasFDerivAt.exp h1).const_mul μ
      convert h2 using 1
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hsmul_fd := hsc.fun_smul hDψ_d1_at.hasFDerivAt
    rw [hsmul_fd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    calc ‖(μ * Real.exp (-μ * ψ x)) • fderiv ℝ (fderiv ℝ ψ) x v +
            ((-μ ^ 2 * Real.exp (-μ * ψ x)) * fderiv ℝ ψ x v) • fderiv ℝ ψ x‖
        ≤ ‖(μ * Real.exp (-μ * ψ x)) • fderiv ℝ (fderiv ℝ ψ) x v‖ +
            ‖((-μ ^ 2 * Real.exp (-μ * ψ x)) * fderiv ℝ ψ x v) • fderiv ℝ ψ x‖ :=
          norm_add_le _ _
      _ ≤ (μ * E_max) * (Mψ₂ * ‖v‖) + (μ ^ 2 * E_max) * (Mψ₁ * ‖v‖) * Mψ₁ := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have hv1 : ‖fderiv ℝ (fderiv ℝ ψ) x v‖ ≤ Mψ₂ * ‖v‖ :=
              (ContinuousLinearMap.le_opNorm _ v).trans
                (mul_le_mul_of_nonneg_right (hDψ₂ x hx) (norm_nonneg v))
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_ψ_le x hx) hμ_pos.le)
              hv1 (norm_nonneg _) (by positivity)
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
              show |-μ ^ 2| = μ ^ 2 by rw [abs_neg, abs_of_pos (sq_pos_of_pos hμ_pos)],
              abs_of_pos (Real.exp_pos _)]
            have hv2 : |fderiv ℝ ψ x v| ≤ Mψ₁ * ‖v‖ := by
              rw [← Real.norm_eq_abs]
              exact (ContinuousLinearMap.le_opNorm _ v).trans
                (mul_le_mul_of_nonneg_right (hDψ₁ x hx) (norm_nonneg v))
            have h1 : μ ^ 2 * Real.exp (-μ * ψ x) * |fderiv ℝ ψ x v| ≤
                (μ ^ 2 * E_max) * (Mψ₁ * ‖v‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hexp_ψ_le x hx) (by positivity))
                hv2 (abs_nonneg _) (by positivity)
            exact mul_le_mul h1 (hDψ₁ x hx) (norm_nonneg _) (by positivity)
      _ = ((μ * E_max) * Mψ₂ + (μ ^ 2 * E_max) * Mψ₁ ^ 2) * ‖v‖ := by ring
  have hpde_G : ∀ x ∈ ball x₀ r,
      yuanTransformedOperator μ (fderiv ℝ (fderiv ℝ u) x) = g x := fun x hx ↦ by
      have hu2_at : ContDiffAt ℝ 2 u x :=
        (hu4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
      rw [yuanTransformedOperator_def, bilinToMatrix_fderiv_fderiv_eq_hessianMatrix hu2_at,
        hpde x hx]
  have hres := hEK hU_open hU_conv
    ((contDiff_yuanTransformedOperator μ).differentiable (by simp)).differentiableOn hU_conc
    (fun B hB ↦ hell B fun i ↦ (hB.1 i).le)
    hr hM₂ (by positivity : 0 ≤ (μ * E_max) * Mψ₁)
    (by positivity : 0 ≤ (μ * E_max) * Mψ₂ + (μ ^ 2 * E_max) * Mψ₁ ^ 2)
    hu4 hD2u_cont hD2u_bd hu_img hg_c2 hg_d1_bd hg_d2_bd hpde_G
  intro x hx y hy
  refine (hres x hx y hy).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  set K_fac : ℝ := max 1 (max (μ * E_max) (max (μ ^ 2 * E_max) (μ * E_max)))
  have hK1 : 1 ≤ K_fac := le_max_left _ _
  have hK2 : μ * E_max ≤ K_fac := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : μ ^ 2 * E_max ≤ K_fac :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  calc cEK * (M₂ + r * (μ * E_max * Mψ₁) +
          r ^ 2 * (μ * E_max * Mψ₂ + μ ^ 2 * E_max * Mψ₁ ^ 2))
      = cEK * (1 * M₂ + (μ * E_max) * (r * Mψ₁) +
          (μ ^ 2 * E_max) * (r * Mψ₁) ^ 2 + (μ * E_max) * (r ^ 2 * Mψ₂)) := by ring
    _ ≤ cEK * (K_fac * M₂ + K_fac * (r * Mψ₁) +
          K_fac * (r * Mψ₁) ^ 2 + K_fac * (r ^ 2 * Mψ₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcEK.le
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_right hK1 hM₂
        · exact mul_le_mul_of_nonneg_right hK2 (by positivity)
        · exact mul_le_mul_of_nonneg_right hK3 (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right hK2 (by positivity)
    _ = C_out * (M₂ + r * Mψ₁ + (r * Mψ₁) ^ 2 + r ^ 2 * Mψ₂) := by
        dsimp only [C_out, K_fac]; ring

private lemma local_lagrangianPhase_ball_setup {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hu_hol : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ Ω) :
    ∃ (ρ R_B lam Lam : ℝ),
      0 < ρ ∧ 0 < R_B ∧ 0 < lam ∧ lam ≤ Lam ∧ ball x₀ ρ ⊆ Ω ∧
      (∀ x ∈ ball x₀ ρ, fderiv ℝ (fderiv ℝ u) x ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) R_B) ∧
      (∀ y ∈ ball x₀ ρ, ∃ s > 0, closedBall y s ⊆ ball x₀ ρ ∧
        ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall y s)) ∧
      (∀ B ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) R_B,
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤
            (gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B).toQuadraticForm' ξ) ∧
        (∀ η ξ : EuclideanSpace ℝ (Fin (m + 1)),
          |η ⬝ᵥ (gradMat (fun A ↦ lagrangianPhase (bilinToMatrix A)) B *ᵥ ξ)| ≤
            Lam * ‖η‖ * ‖ξ‖)) := by
  obtain ⟨r₁, hr₁, hr₁Ω, V₀, hV₀⟩ := hu_hol x₀ hx₀
  set ρ : ℝ := r₁ / 2
  have hρ : 0 < ρ := half_pos hr₁
  have hcl_sub : closedBall x₀ ρ ⊆ closedBall x₀ r₁ :=
    closedBall_subset_closedBall (by dsimp only [ρ]; linarith)
  have hball_Ω : ball x₀ ρ ⊆ Ω := (ball_subset_closedBall.trans hcl_sub).trans hr₁Ω
  have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ ρ) :=
    ((hu.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hΩ
      le_rfl).mono (hcl_sub.trans hr₁Ω)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ u)) hD2_cont
  set M₂ : ℝ := max 0 M₀
  set R_B : ℝ := M₂ + 1
  have hR_B : 0 < R_B := by positivity
  set R_eig : ℝ := (m + 1 : ℝ) * R_B
  obtain ⟨hlam, hlam_Lam, hell⟩ :=
    uniformElliptic_lagrangianPhase_bilinToMatrix (m := m) R_eig
  refine ⟨ρ, R_B, 1 / (1 + R_eig ^ 2), (m + 1 : ℝ), hρ, hR_B, hlam, hlam_Lam, hball_Ω,
    fun x hx ↦ ?_, fun y hy ↦ ?_, fun B hB ↦ ?_⟩
  · have hle : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ :=
      (hM₀ x (ball_subset_closedBall hx)).trans (le_max_right 0 M₀)
    rw [Metric.mem_ball]
    exact (dist_zero_right (fderiv ℝ (fderiv ℝ u) x)).trans_lt (hle.trans_lt (lt_add_one M₂))
  · set s : ℝ := (ρ - dist y x₀) / 2
    have hs : 0 < s := half_pos (sub_pos.mpr (mem_ball.mp hy))
    have hsub : closedBall y s ⊆ ball x₀ ρ := fun z hz ↦ by
      rw [mem_ball]
      calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
        _ ≤ s + dist y x₀ := add_le_add_left (mem_closedBall.mp hz) _
        _ < ρ := by dsimp only [s]; linarith [mem_ball.mp hy]
    exact ⟨s, hs, hsub, V₀, hV₀.mono (hsub.trans (ball_subset_closedBall.trans hcl_sub))⟩
  · rw [Metric.mem_ball] at hB
    refine hell B fun i ↦ (abs_eigenvalues_bilinToMatrix_le B i).trans ?_
    exact (mul_le_mul_of_nonneg_left ((dist_zero_right B).symm.trans_lt hB).le
      (Nat.cast_nonneg _)).trans_eq (by dsimp only [R_eig]; push_cast; rfl)

/-- **Concavity-free (under standard Lean axioms) interior $C^{3,\alpha}_{\mathrm{loc}}$ regularity
for the Lagrangian
phase equation** (`n = m + 1 ≥ 1`): if `u ∈ C²(Ω)` has locally `α`-Hölder second derivatives
(`0 < α < 1`), `ψ ∈ C²(Ω)`, and `lagrangianPhase (coordHessianMatrix u x) = ψ x` on the open set
`Ω` (without any supercriticality or concavity assumption on `ψ`), then `u ∈ C³(Ω)` and every
coordinate partial derivative `∂_i u` has locally `α`-Hölder second derivatives on `Ω`. -/
theorem contDiffOn_three_and_partial_holder_of_lagrangianPhase {m : ℕ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hu_hol : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hpde : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    ContDiffOn ℝ 3 u Ω ∧ ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ i : Fin (m + 1), ∃ H : ℝ≥0,
        HolderOnWith H α (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x
          (EuclideanSpace.single i 1))) (closedBall x₀ r) := by
  have hloc : ∀ x₀ ∈ Ω, ∃ ρ > 0, ContDiffOn ℝ 3 u (ball x₀ ρ) ∧
      ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
        ∀ i : Fin (m + 1), ∃ H : ℝ≥0,
          HolderOnWith H α (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x
            (EuclideanSpace.single i 1))) (closedBall x₀ r) := fun x₀ hx₀ ↦ by
    obtain ⟨ρ, _, lam, Lam, hρ, _, hlam, hlam_Lam, hball_Ω, hu_img, hu_hol_ball, hell⟩ :=
      local_lagrangianPhase_ball_setup hΩ hu hu_hol hx₀
    have hpde_G : ∀ x ∈ ball x₀ ρ,
        lagrangianPhase (bilinToMatrix (fderiv ℝ (fderiv ℝ u) x)) = ψ x := fun x hx ↦ by
      rw [bilinToMatrix_fderiv_fderiv_eq_hessianMatrix (hu.contDiffAt (hΩ.mem_nhds (hball_Ω hx)))]
      exact hpde x (hball_Ω hx)
    obtain ⟨hu3_ball, hhol_ball⟩ := contDiffOn_three_and_partial_holder_of_nonlinear_elliptic
      (n := m) hα hα1 isOpen_ball isOpen_ball
      ((contDiff_lagrangianPhase_bilinToMatrix.of_le (by simp)).contDiffOn)
      hlam hlam_Lam hell (hψ.mono hball_Ω) (hu.mono hball_Ω) hu_img hu_hol_ball hpde_G
    obtain ⟨r_out, hr_out, hr_sub, hH_out⟩ := hhol_ball x₀ (mem_ball_self hρ)
    exact ⟨ρ, hρ, hu3_ball, r_out, hr_out, hr_sub.trans hball_Ω, hH_out⟩
  exact ⟨hΩ.contDiffOn_iff.mpr fun x₀ hx₀ ↦
      let ⟨ρ, hρ, hu3_ρ, _⟩ := hloc x₀ hx₀
      hu3_ρ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ)),
    fun x₀ hx₀ ↦
      let ⟨_, _, _, r, hr, hrΩ, hH⟩ := hloc x₀ hx₀
      ⟨r, hr, hrΩ, hH⟩⟩

/-- **Concavity-free (under standard Lean axioms) interior $C^4$ regularity for the Lagrangian phase
equation**
(`n = m + 1 ≥ 1`): if `u ∈ C²(Ω)` has locally `α`-Hölder second derivatives (`0 < α < 1`),
`ψ ∈ C³(Ω)`, and `lagrangianPhase (coordHessianMatrix u x) = ψ x` on the open set `Ω` (without any
supercriticality or concavity assumption on `ψ`), then `u ∈ C⁴(Ω)`. -/
theorem contDiffOn_four_of_lagrangianPhase {m : ℕ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hu_hol : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hpde : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    ContDiffOn ℝ 4 u Ω := by
  refine hΩ.contDiffOn_iff.mpr fun x₀ hx₀ ↦ ?_
  obtain ⟨ρ, _, lam, Lam, hρ, _, hlam, hlam_Lam, hball_Ω, hu_img, hu_hol_ball, hell⟩ :=
    local_lagrangianPhase_ball_setup hΩ hu hu_hol hx₀
  have hpde_G : ∀ x ∈ ball x₀ ρ,
      lagrangianPhase (bilinToMatrix (fderiv ℝ (fderiv ℝ u) x)) = ψ x := fun x hx ↦ by
    rw [bilinToMatrix_fderiv_fderiv_eq_hessianMatrix (hu.contDiffAt (hΩ.mem_nhds (hball_Ω hx)))]
    exact hpde x (hball_Ω hx)
  exact (contDiffOn_four_of_nonlinear_elliptic (n := m) hα hα1 isOpen_ball isOpen_ball
    ((contDiff_lagrangianPhase_bilinToMatrix.of_le (by simp)).contDiffOn)
    hlam hlam_Lam hell (hψ.mono hball_Ω) (hu.mono hball_Ω) hu_img hu_hol_ball
    hpde_G).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))

private lemma exists_holderOnWith_iteratedFDeriv_two_closedBall_of_contDiffOn_three {m : ℕ}
    {α : ℝ≥0} (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu3 : ContDiffOn ℝ 3 u Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcl_ball : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball (half_lt_self hR)
  have hD3_cont : ContinuousOn (iteratedFDeriv ℝ 3 u) (closedBall x₀ r) :=
    (ContinuousOn.continuousOn_iteratedFDeriv (hu3.mono hRΩ) isOpen_ball (by norm_num)).mono
      hcl_ball
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hD3_cont
  set L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right L₀ 0
  set K : ℝ≥0 := (L * (2 * r) ^ (1 - (α : ℝ))).toNNReal
  refine ⟨r, hr, hcl_ball.trans hRΩ, K, fun x hx y hy ↦ ?_⟩
  have hlip : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ L * ‖x - y‖ :=
    (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hu3.contDiffAt (hΩ.mem_nhds (hRΩ (hcl_ball hz)))).iteratedFDeriv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
        exact (hL₀ z hz).trans (le_max_left L₀ 0))
      hy hx
  have hxy : ‖x - y‖ ≤ 2 * r := by
    have hx' : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
    linarith [show ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ by
      simpa [dist_eq_norm, norm_sub_rev] using dist_triangle x x₀ y]
  have hrpow : ‖x - y‖ ≤ (2 * r) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : ‖x - y‖ ^ (1 - (α : ℝ)) ≤ (2 * r) ^ (1 - (α : ℝ)) :=
        Real.rpow_le_rpow hpos.le hxy (sub_nonneg.2 (NNReal.coe_le_one.2 hα1.le))
      calc ‖x - y‖ = ‖x - y‖ ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * r) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
  have hle : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
      (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hlip.trans (by nlinarith [mul_le_mul_of_nonneg_left hrpow hL])
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Concavity-free (under standard Lean axioms) interior
$C^{2,\gamma}_{\mathrm{loc}} \to C^{3,\alpha}_{\mathrm{loc}}$ upgrade for all `α ∈ (0, 1)`**:
if `u ∈ C²(Ω)` has locally `γ`-Hölder second derivatives (`0 < γ < 1`), `ψ ∈ C²(Ω)`, and
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on `Ω`, then `u ∈ C³(Ω)` and every partial
`∂_i u` has locally `α`-Hölder second derivatives on `Ω` for all `0 < α < 1`. -/
theorem contDiffOn_three_and_all_partial_holder_of_lagrangianPhase {m : ℕ}
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hu_hol : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V γ (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hpde : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    ContDiffOn ℝ 3 u Ω ∧ ∀ {α : ℝ≥0}, 0 < α → α < 1 →
      ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
        ∀ i : Fin (m + 1), ∃ H : ℝ≥0,
          HolderOnWith H α (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x
            (EuclideanSpace.single i 1))) (closedBall x₀ r) := by
  have hu3 : ContDiffOn ℝ 3 u Ω :=
    (contDiffOn_three_and_partial_holder_of_lagrangianPhase hγ hγ1 hΩ hu hψ hu_hol hpde).1
  refine ⟨hu3, fun {α} hα hα1 ↦ ?_⟩
  have hu_hol_α : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧ ∃ V : ℝ≥0,
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := fun x₀ hx₀ ↦
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_contDiffOn_three hα1 hΩ hu3 hx₀
  exact (contDiffOn_three_and_partial_holder_of_lagrangianPhase hα hα1 hΩ
    (hu3.of_le (by norm_num)) hψ hu_hol_α hpde).2

private lemma hessianMatrix_neg_half_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    coordHessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpd : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      partialDeriv j (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) y =
        -y j := fun j y ↦ by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) =
        fun z ↦ -(1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by
      ext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
        ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
      simpa [nsmul_eq_mul] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2)
        ((2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
      simpa [nsmul_eq_mul] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.pow 2
    have hsum : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)) _ y :=
      (h0.add h1).const_mul (-(1 / 2 : ℝ))
    rw [heq, partialDeriv_apply, hsum.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul]; fin_cases j <;> simp
  ext i j
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y j)
      (-(EuclideanSpace.proj (𝕜 := ℝ) j)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.neg
  rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i (Eventually.of_forall (hpd j)),
    partialDeriv_apply, hcoord.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- Non-vacuity witness for both the concavity-free Schauder bootstrap on subcritical
`u(x) = -‖x‖² / 2` in `ℝ²` (`ψ ≡ -π / 2 < 0`) and the supercritical Evans–Krylov
estimate. -/
private theorem lagrangianPhase_regularity_witness :
    ∃ γ C_EK : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ContDiffOn ℝ 4
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (ball 0 1) ∧
      ContDiffOn ℝ 4
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) (ball 0 1) ∧
      (∀ {α : ℝ≥0}, 0 < α → α < 1 →
        ∃ r > 0, closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ ball 0 1 ∧
          ∀ i : Fin 2, ∃ H : ℝ≥0, HolderOnWith H α
            (iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦
              fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x
                (EuclideanSpace.single i (1 : ℝ)))) (closedBall 0 r)) := by
  obtain ⟨γ, C_EK, hγ0, hγ1, hCEK, _⟩ :=
    exists_supercritical_lagrangianPhase_evansKrylov_holder 0
      (M₂ := 2) (δ := Real.pi / 4) (by norm_num) (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos])
  let u_sub : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
  have hu_c3 : ContDiffOn ℝ 3 u_sub (ball 0 1) :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top).contDiffOn
  have hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lagrangianPhase (coordHessianMatrix u_sub x) = -(Real.pi / 2) := fun x _ ↦ by
    rw [hessianMatrix_neg_half_norm_sq x, lagrangianPhase_smul_one, Real.arctan_neg,
      Real.arctan_one]
    norm_num; ring
  have hu_hol : ∀ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ r > 0,
      closedBall x₀ r ⊆ ball 0 1 ∧ ∃ V : ℝ≥0,
      HolderOnWith V (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u_sub) (closedBall x₀ r) :=
    fun x₀ hx₀ ↦ exists_holderOnWith_iteratedFDeriv_two_closedBall_of_contDiffOn_three
      (by norm_num : (1 / 2 : ℝ≥0) < 1) isOpen_ball hu_c3 hx₀
  have hu_sub_c4 : ContDiffOn ℝ 4 u_sub (ball 0 1) :=
    contDiffOn_four_of_lagrangianPhase (m := 1) (α := 1 / 2) (by norm_num) (by norm_num)
      isOpen_ball (hu_c3.of_le (by norm_num)) contDiffOn_const hu_hol hpde
  obtain ⟨_, hu_all⟩ := contDiffOn_three_and_all_partial_holder_of_lagrangianPhase (m := 1)
    (γ := 1 / 2) (by norm_num) (by norm_num) isOpen_ball (hu_c3.of_le (by norm_num))
    contDiffOn_const hu_hol hpde
  exact ⟨γ, C_EK, hγ0, hγ1, hCEK, (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn,
    hu_sub_c4, fun hα hα1 ↦ hu_all hα hα1 0 (mem_ball_self zero_lt_one)⟩

end BilinearBridgeAndRegularity

end PaperLib.PDE

