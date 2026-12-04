module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.DunklGaussianPairing
public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.DysonSpectral
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import PaperLib.Probability.RandomMatrix.DysonWeylIntegration
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Dyson Trace Inner Product, Invariant Polynomial Lifts, and Radial Laplacian Pairing

Develops the conjugation-invariant normalized trace inner product on the real space
`DysonHermMatrix β d` of $\beta$-self-dual Hermitian matrices across all three Dyson classes
$\beta \in \{1, 2, 4\}$, its orthonormal coordinate equivalence `dysonOrthoEquiv`, the diagonal
restriction homomorphism `dysonDiagRestrict`, the canonical symmetric-to-conjugation-invariant
polynomial lift `dysonInvariantLift`, and the identification of the matrix Euclidean Laplacian and
Gaussian pairing on invariant lifts with the radial Dunkl Laplacian and Dunkl--Gaussian pairing on
symmetric polynomials. All proofs use standard Lean axioms only.

## Main definitions

- `PaperLib.ProbabilityTheory.dysonTraceInner`: normalized real trace inner product
  $\gamma_2(\tilde{\beta})^{-1} \mathrm{Re}\,\mathrm{Tr}(AB)$ on `DysonHermMatrix βtilde d`.
- `PaperLib.ProbabilityTheory.dysonDiagHerm`: block-diagonal real Hermitian matrix embedding
  $\mathbb{R}^d \to \mathcal{H}_{\tilde{\beta}}(d)$.
- `PaperLib.ProbabilityTheory.dysonOrthoEquiv`: real linear isometry from `DysonHermMatrix β d`
  to Euclidean space $\mathbb{R}^D$ with $D = d + \frac{\beta}{2} d(d - 1)$.
- `PaperLib.ProbabilityTheory.dysonDiagRestrict`: algebra homomorphism restricting matrix
  polynomials to the diagonal locus.
- `PaperLib.ProbabilityTheory.dysonInvariantLift`: unique conjugation-invariant matrix polynomial
  lift of a symmetric polynomial in $d$ variables.

## Main results

- `PaperLib.ProbabilityTheory.dysonTraceInner_eq_sum_coordEquiv`,
  `PaperLib.ProbabilityTheory.dysonTraceInner_diag`,
  `PaperLib.ProbabilityTheory.dysonTraceInner_conj`: coordinate expansion, diagonal specialization,
  and unitary conjugation invariance of the trace inner product.
- `PaperLib.ProbabilityTheory.dysonDiagRestrict_dysonInvariantLift`,
  `PaperLib.ProbabilityTheory.dysonInvariantLift_dysonDiagRestrict`: inverse bijection between
  symmetric polynomials and conjugation-invariant matrix polynomials.
- `PaperLib.ProbabilityTheory.dysonDiagRestrict_dunklLaplacian_zero`: radial restriction of the
  matrix Euclidean Laplacian equals the Dunkl Laplacian $\Delta_{\beta/2}$ on symmetric polynomials.
- `PaperLib.ProbabilityTheory.dunklGaussInner_zero_dysonInvariantLift`: equality of the matrix
  Euclidean Gaussian pairing on invariant lifts and the Dunkl--Gaussian pairing on symmetric
  polynomials.

## References

- F. J. Dyson, *Statistical theory of the energy levels of complex systems I–III*, J. Math. Phys. 3
  (1962), 140–175.
- C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227.
- P. J. Forrester, *Log-Gases and Random Matrices*, London Math. Soc. Monogr. Ser. 34, Princeton
  University Press, 2010.
- M. Rösler, *Generalized Hermite polynomials and the heat equation for Dunkl operators*,
  Commun. Math. Phys. 192 (1998), 519–542.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open MvPolynomial (C X pderiv monomial eval aeval homogeneousComponent dunklOp)
open PaperLib.MvPolynomial (dunklLaplacian dunklHeat dunklGaussWeight dunklGaussConst
  dunklGaussInner)
open scoped BigOperators ENNReal Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

private abbrev DMat (β : DysonIndex) (d : ℕ) :=
  Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ

/-! ### Section 1: Normalized Trace Inner Product and Orthonormal Coordinates -/

/-- Normalized real trace inner product
$\langle A, B \rangle_{\tilde{\beta}} = \gamma_2(\tilde{\beta})^{-1} \mathrm{Re}\,\mathrm{Tr}(AB)$
on `DysonHermMatrix βtilde d`. -/
def dysonTraceInner (βtilde : DysonIndex) {d : ℕ} (A B : DysonHermMatrix βtilde d) : ℝ :=
  (βtilde.gamma2 : ℝ)⁻¹ * (Matrix.trace ((A : DMat βtilde d) * (B : DMat βtilde d))).re

/-- Definitional expansion of `dysonTraceInner`. -/
theorem dysonTraceInner_def (βtilde : DysonIndex) {d : ℕ} (A B : DysonHermMatrix βtilde d) :
    dysonTraceInner βtilde A B =
      (βtilde.gamma2 : ℝ)⁻¹ *
        (Matrix.trace ((A : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
          (B : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))).re := by rfl

/-- Coordinate expansion of `dysonTraceInner` in the canonical Hermitian coordinate basis. -/
theorem dysonTraceInner_eq_sum_coordEquiv (βtilde : DysonIndex) {d : ℕ}
    (A B : DysonHermMatrix βtilde d) :
    dysonTraceInner βtilde A B =
      ∑ i : Fin (βtilde.realDimHerm d),
        (dysonHermTraceWeight βtilde d i / (βtilde.gamma2 : ℝ)) *
          DysonHermMatrix.coordEquiv βtilde d A i *
          DysonHermMatrix.coordEquiv βtilde d B i := by
  rw [dysonTraceInner_def, DysonHermMatrix.trace_mul_eq_sum_coordEquiv, Complex.re_sum]
  simp only [Complex.ofReal_re, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Specialization of `dysonTraceInner` to block-diagonal real Hermitian matrices. -/
theorem dysonTraceInner_diag (βtilde : DysonIndex) {d : ℕ} (r s : Fin d → ℝ)
    (A B : DysonHermMatrix βtilde d)
    (hA : (A : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) =
      dysonDiagBlock βtilde (fun i ↦ (r i : ℂ)))
    (hB : (B : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) =
      dysonDiagBlock βtilde (fun i ↦ (s i : ℂ))) :
    dysonTraceInner βtilde A B = ∑ n : Fin d, r n * s n := by
  rw [dysonTraceInner_def, hA, hB,
    show dysonDiagBlock βtilde (fun i ↦ (r i : ℂ)) * dysonDiagBlock βtilde (fun i ↦ (s i : ℂ)) =
        dysonDiagBlock βtilde (fun i ↦ ((r i * s i : ℝ) : ℂ)) by
      rw [dysonDiagBlock_def, dysonDiagBlock_def, dysonDiagBlock_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; push_cast; rfl,
    trace_dysonDiagBlock,
    show (βtilde.gamma2 : ℂ) * ∑ n : Fin d, ((r n * s n : ℝ) : ℂ) =
      (((βtilde.gamma2 : ℝ) * ∑ n : Fin d, r n * s n : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr βtilde.gamma2_pos.ne')]

/-- Invariance of `dysonTraceInner` under conjugation by `DysonUnitaryGroup βtilde d`. -/
theorem dysonTraceInner_conj (βtilde : DysonIndex) {d : ℕ} (U : DysonUnitaryGroup βtilde d)
    (A B : DysonHermMatrix βtilde d) :
    dysonTraceInner βtilde (dysonConjLinearEquiv βtilde d U A)
      (dysonConjLinearEquiv βtilde d U B) = dysonTraceInner βtilde A B := by
  rw [dysonTraceInner_def, dysonTraceInner_def, dysonConjLinearEquiv_coe, dysonConjLinearEquiv_coe]
  congr 2; let Um : DMat βtilde d := U; let Am : DMat βtilde d := A; let Bm : DMat βtilde d := B
  have h1 : Um * Am * star Um * (Um * Bm * star Um) = Um * (Am * Bm) * star Um := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Um) Um, DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
  change Matrix.trace (Um * Am * star Um * (Um * Bm * star Um)) = Matrix.trace (Am * Bm)
  rw [h1, Matrix.trace_mul_cycle, DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]

/-- The trace of a product of two $\beta$-self-dual Hermitian matrices is real, so the complex
coercion of `dysonTraceInner` equals the normalized complex matrix trace. -/
theorem ofReal_dysonTraceInner (βtilde : DysonIndex) {d : ℕ}
    (A B : DysonHermMatrix βtilde d) :
    ((dysonTraceInner βtilde A B : ℝ) : ℂ) =
      (βtilde.gamma2 : ℂ)⁻¹ *
        Matrix.trace ((A : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
          (B : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)) := by
  rw [dysonTraceInner_eq_sum_coordEquiv, DysonHermMatrix.trace_mul_eq_sum_coordEquiv]
  push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dysonDiagBlock_mem_dysonHerm (β : DysonIndex) {d : ℕ} (r : Fin d → ℝ) :
    dysonDiagBlock β (fun i ↦ (r i : ℂ)) ∈ dysonHermSubmodule β d := by
  rw [mem_dysonHermSubmodule_iff]; refine ⟨?_, ?_⟩
  · ext a b; simp only [Matrix.conjTranspose_apply, dysonDiagBlock_def, Matrix.diagonal_apply]
    by_cases hab : b = a <;> [ (subst hab; simp); simp [hab, Ne.symm hab] ]
  · rcases β.eq_cases with rfl | rfl | rfl
    · rw [isDysonSelfDual_orthogonal_iff, dysonDiagBlock_def, Matrix.diagonal_transpose]
    · exact isDysonSelfDual_unitary _
    · rw [isDysonSelfDual_symplectic_iff, show (dysonDiagBlock DysonIndex.symplectic
          (fun i ↦ (r i : ℂ)))ᵀ = dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ)) by
          rw [dysonDiagBlock_def, Matrix.diagonal_transpose],
        ← dysonDiagBlock_symplectic_comm, Matrix.mul_assoc, dysonSymplecticForm_transpose]
      simp only [DysonIndex.symplectic_val, ↓reduceIte, Matrix.mul_neg,
        dysonSymplecticForm_sq, neg_neg, Matrix.mul_one]

/-- Block-diagonal real matrix $\mathrm{diag}_{\tilde{\beta}}(r)$ as an element of
`DysonHermMatrix βtilde d`. -/
def dysonDiagHerm (βtilde : DysonIndex) {d : ℕ} (r : Fin d → ℝ) : DysonHermMatrix βtilde d :=
  ⟨dysonDiagBlock βtilde (fun i ↦ (r i : ℂ)), dysonDiagBlock_mem_dysonHerm βtilde r⟩

/-- Underlying ambient complex matrix of `dysonDiagHerm`. -/
@[simp] theorem dysonDiagHerm_coe (βtilde : DysonIndex) {d : ℕ} (r : Fin d → ℝ) :
    ((dysonDiagHerm βtilde r : DysonHermMatrix βtilde d) :
      Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) =
      dysonDiagBlock βtilde (fun i ↦ (r i : ℂ)) := by rfl

private lemma dysonDiagHerm_add (β : DysonIndex) {d : ℕ} (r₁ r₂ : Fin d → ℝ) :
    dysonDiagHerm β (r₁ + r₂) = dysonDiagHerm β r₁ + dysonDiagHerm β r₂ := by
  ext a b; simp only [dysonDiagHerm_coe, Submodule.coe_add, Matrix.add_apply, dysonDiagBlock_def,
    Matrix.diagonal_apply, Pi.add_apply, Complex.ofReal_add]; split_ifs <;> simp

private lemma dysonDiagHerm_smul (β : DysonIndex) {d : ℕ} (c : ℝ) (r : Fin d → ℝ) :
    dysonDiagHerm β (c • r) = c • dysonDiagHerm β r := by
  ext a b; simp only [dysonDiagHerm_coe, SetLike.val_smul, Matrix.smul_apply, dysonDiagBlock_def,
    Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  split_ifs <;> simp

private lemma dysonDiagHerm_sum (β : DysonIndex) {d : ℕ} (r : Fin d → ℝ) :
    dysonDiagHerm β r = ∑ n : Fin d, r n • dysonDiagHerm β (Pi.single n 1) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] DysonHermMatrix β d :=
    ⟨⟨dysonDiagHerm β, dysonDiagHerm_add β⟩, dysonDiagHerm_smul β⟩
  change L r = _; conv_lhs => rw [show r = ∑ n : Fin d, r n • Pi.single n (1 : ℝ) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ L.map_smul _ _

private lemma dysonDiagBlock_pow (β : DysonIndex) {d : ℕ} (r : Fin d → ℝ) (n : ℕ) :
    (dysonDiagBlock β (fun i ↦ (r i : ℂ))) ^ n =
      dysonDiagBlock β (fun i ↦ ((r i ^ n : ℝ) : ℂ)) := by
  induction n with
  | zero => simp [dysonDiagBlock_one]
  | succ n ih => rw [pow_succ, ih, dysonDiagBlock_def, dysonDiagBlock_def, dysonDiagBlock_def,
      Matrix.diagonal_mul_diagonal]; congr 1; funext i; push_cast; rw [pow_succ]

private def orthoWeight (β : DysonIndex) (d : ℕ) (i : Fin (β.realDimHerm d)) : ℝ :=
  Real.sqrt (dysonHermTraceWeight β d i / (β.gamma2 : ℝ))

private lemma orthoWeight_pos (β : DysonIndex) (d : ℕ) (i : Fin (β.realDimHerm d)) :
    0 < orthoWeight β d i :=
  Real.sqrt_pos.mpr (div_pos (dysonHermTraceWeight_pos β d i) (Nat.cast_pos.mpr β.gamma2_pos))

private def orthoScaleLin (β : DysonIndex) (d : ℕ) :
    (Fin (β.realDimHerm d) → ℝ) ≃ₗ[ℝ] (Fin (β.realDimHerm d) → ℝ) where
  toFun x i := orthoWeight β d i * x i; invFun y i := (orthoWeight β d i)⁻¹ * y i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]
  left_inv _ := by ext i; simp [(orthoWeight_pos β d i).ne']
  right_inv _ := by ext i; simp [(orthoWeight_pos β d i).ne']

/-- Orthonormal real linear coordinate isomorphism from `DysonHermMatrix β d` to
`Fin (β.realDimHerm d) → ℝ` converting `dysonTraceInner` to the standard Euclidean dot product. -/
def dysonOrthoEquiv (β : DysonIndex) (d : ℕ) :
    DysonHermMatrix β d ≃ₗ[ℝ] (Fin (β.realDimHerm d) → ℝ) :=
  (DysonHermMatrix.coordEquiv β d).trans (orthoScaleLin β d)

private abbrev IsConjInv (β : DysonIndex) (d : ℕ) (P : MvPolynomial (Fin (β.realDimHerm d)) ℝ) :
    Prop := ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d U H)) P = eval (dysonOrthoEquiv β d H) P

/-- `dysonOrthoEquiv` is an isometry from `dysonTraceInner` to the standard Euclidean inner
product. -/
theorem dysonTraceInner_eq_dot_dysonOrthoEquiv (β : DysonIndex) {d : ℕ}
    (A B : DysonHermMatrix β d) :
    dysonTraceInner β A B =
      ∑ i : Fin (β.realDimHerm d), dysonOrthoEquiv β d A i * dysonOrthoEquiv β d B i := by
  rw [dysonTraceInner_eq_sum_coordEquiv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : orthoWeight β d i ^ 2 = dysonHermTraceWeight β d i / (β.gamma2 : ℝ) :=
    Real.sq_sqrt (div_nonneg (dysonHermTraceWeight_pos β d i).le (Nat.cast_nonneg _))
  change _ = (orthoWeight β d i * DysonHermMatrix.coordEquiv β d A i) *
    (orthoWeight β d i * DysonHermMatrix.coordEquiv β d B i); rw [← hsq]; ring

private def orthoJacobian (β : DysonIndex) (d : ℕ) : ℝ := ∏ i, orthoWeight β d i

private lemma orthoJacobian_pos (β : DysonIndex) (d : ℕ) : 0 < orthoJacobian β d :=
  Finset.prod_pos fun i _ ↦ orthoWeight_pos β d i

/-- Continuity of the orthonormal coordinate isomorphism `dysonOrthoEquiv`. -/
theorem continuous_dysonOrthoEquiv (β : DysonIndex) (d : ℕ) : Continuous (dysonOrthoEquiv β d) :=
  (orthoScaleLin β d).toLinearMap.continuous_of_finiteDimensional.comp
    (DysonHermMatrix.coordEquiv β d).toLinearMap.continuous_of_finiteDimensional

private lemma measurableEmbedding_dysonOrthoEquiv (β : DysonIndex) (d : ℕ) :
    MeasurableEmbedding (dysonOrthoEquiv β d) :=
  (Homeomorph.mk (dysonOrthoEquiv β d).toEquiv (continuous_dysonOrthoEquiv β d)
    (dysonOrthoEquiv β d).symm.toLinearMap.continuous_of_finiteDimensional).measurableEmbedding

private lemma map_dysonOrthoEquiv_dysonHermVolume (β : DysonIndex) (d : ℕ) :
    Measure.map (dysonOrthoEquiv β d) (dysonHermVolume β d) =
      ENNReal.ofReal (orthoJacobian β d)⁻¹ • volume := by
  have hms : Measurable (DysonHermMatrix.coordEquiv β d).symm :=
    (DysonHermMatrix.coordEquiv β d).symm.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [dysonHermVolume_def]
  change Measure.map (dysonOrthoEquiv β d)
    (Measure.map (DysonHermMatrix.coordEquiv β d).symm volume) = _
  rw [Measure.map_map (continuous_dysonOrthoEquiv β d).measurable hms,
    show (dysonOrthoEquiv β d : DysonHermMatrix β d → (Fin (β.realDimHerm d) → ℝ)) ∘
      (DysonHermMatrix.coordEquiv β d).symm = orthoScaleLin β d from
      funext fun _ ↦ by simp [dysonOrthoEquiv]]
  have hdet : LinearMap.det (orthoScaleLin β d).toLinearMap = orthoJacobian β d := by
    rw [show (orthoScaleLin β d).toLinearMap = Matrix.toLin' (Matrix.diagonal (orthoWeight β d)) by
          ext x i; simp [orthoScaleLin, Matrix.mulVec_diagonal],
      LinearMap.det_toLin', Matrix.det_diagonal, orthoJacobian]
  change Measure.map (orthoScaleLin β d).toLinearMap volume = _
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (hdet ▸ (orthoJacobian_pos β d).ne'),
    hdet, abs_of_pos (inv_pos.mpr (orthoJacobian_pos β d))]

private lemma integral_dysonOrthoEquiv_eq (β : DysonIndex) (d : ℕ)
    (f : (Fin (β.realDimHerm d) → ℝ) → ℝ) :
    ∫ H : DysonHermMatrix β d, f (dysonOrthoEquiv β d H) ∂(dysonHermVolume β d) =
      (orthoJacobian β d)⁻¹ * ∫ x : Fin (β.realDimHerm d) → ℝ, f x := by
  rw [← (measurableEmbedding_dysonOrthoEquiv β d).integral_map,
    map_dysonOrthoEquiv_dysonHermVolume, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (orthoJacobian_pos β d).le), smul_eq_mul]

private lemma integrable_dysonOrthoEquiv_iff (β : DysonIndex) (d : ℕ)
    (f : (Fin (β.realDimHerm d) → ℝ) → ℝ) :
    Integrable (fun H ↦ f (dysonOrthoEquiv β d H)) (dysonHermVolume β d) ↔ Integrable f volume := by
  change Integrable (f ∘ dysonOrthoEquiv β d) (dysonHermVolume β d) ↔ Integrable f volume
  rw [← (measurableEmbedding_dysonOrthoEquiv β d).integrable_map_iff,
    map_dysonOrthoEquiv_dysonHermVolume]
  exact integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (orthoJacobian_pos β d))).ne' ENNReal.ofReal_ne_top

/-! ### Section 2: Diagonal Restriction and Symmetry -/

private lemma continuous_sum_finset {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (g : ι → α → M)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons x s _ ih => simp only [Finset.sum_cons]; exact
      (hg x (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma continuous_prod_finset {α ι M : Type*} [TopologicalSpace α] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) (g : ι → α → M)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∏ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons x s _ ih => simp only [Finset.prod_cons]; exact
      (hg x (Finset.mem_cons_self _ _)).mul (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma continuous_eval_poly {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Continuous fun x : Fin m → ℝ ↦ eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add _ _ ih₁ ih₂ => simp_rw [map_add]; exact ih₁.add ih₂
  | mul_X _ j ih₁ => simp_rw [map_mul, MvPolynomial.eval_X]; exact ih₁.mul (continuous_apply j)

private lemma eval_aeval_eq {σ τ : Type*} (x : τ → ℝ) (f : σ → MvPolynomial τ ℝ)
    (p : MvPolynomial σ ℝ) : eval x (aeval f p) = eval (fun i ↦ eval x (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]

private lemma eval_smul_real {σ : Type*} (x : σ → ℝ) (c : ℝ) (p : MvPolynomial σ ℝ) :
    eval x (c • p) = c * eval x p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private def dysonBlockPerm (β : DysonIndex) {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (β.gamma2 * d)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin β.gamma2)) σ).trans finProdFinEquiv)

private def dysonPermMatrix (β : DysonIndex) {d : ℕ} (σ : Equiv.Perm (Fin d)) : DMat β d :=
  Matrix.of fun a b ↦ if dysonBlockPerm β σ a = b then (1 : ℂ) else 0

private lemma dysonPermMatrix_mul (β : DysonIndex) {d : ℕ} (σ : Equiv.Perm (Fin d))
    (M : DMat β d) (a c : Fin (β.gamma2 * d)) :
    (dysonPermMatrix β σ * M) a c = M (dysonBlockPerm β σ a) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_univ (dysonBlockPerm β σ a))
    (fun k _ hk ↦ by simp [dysonPermMatrix, Ne.symm hk])]; simp [dysonPermMatrix]

private lemma dysonPermMatrix_mem_unitaryGroup (β : DysonIndex) {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    dysonPermMatrix β σ ∈ DysonUnitaryGroup β d := by
  rw [DysonUnitaryGroup.mem_carrier_iff, dysonUnitaryCarrier_def]; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]; ext a b
    rw [dysonPermMatrix_mul, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, dysonPermMatrix, Matrix.of_apply]
    by_cases hab : a = b <;> [ (subst hab; simp); simp [hab, Ne.symm hab] ]
  · rcases β.eq_cases with rfl | rfl | rfl
    · simp only [DysonIndex.orthogonal_val, ↓reduceIte]
      ext a b; simp only [Matrix.map_apply, dysonPermMatrix, Matrix.of_apply]; split_ifs <;> simp
    · simp only [DysonIndex.unitary_val, OfNat.ofNat_ne_one, ↓reduceIte]; trivial
    · simp only [DysonIndex.symplectic_val, OfNat.ofNat_ne_one, ↓reduceIte]
      ext a b; rw [Matrix.mul_apply]; simp_rw [dysonPermMatrix_mul, Matrix.transpose_apply]
      rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (dysonBlockPerm DysonIndex.symplectic σ b))
        (fun c _ hc ↦ by simp [dysonPermMatrix, Ne.symm hc])]
      simp only [dysonPermMatrix, Matrix.of_apply, ↓reduceIte, mul_one,
        dysonSymplecticForm_symplectic]
      obtain ⟨sa, rfl⟩ := (dysonSplitEquiv d).surjective a
      obtain ⟨sb, rfl⟩ := (dysonSplitEquiv d).surjective b
      have hsplit : ∀ s : Fin d ⊕ Fin d,
          dysonBlockPerm DysonIndex.symplectic σ (dysonSplitEquiv d s) =
            dysonSplitEquiv d (Sum.map σ σ s) := fun s ↦ by
        have hmk : ∀ (q : Fin DysonIndex.symplectic.gamma2) (n : Fin d),
            dysonBlockPerm DysonIndex.symplectic σ (finProdFinEquiv (q, n)) =
              finProdFinEquiv (q, σ n) := fun q n ↦ by simp [dysonBlockPerm]
        cases s with
        | inl n =>
          have h : ∀ k, dysonSplitEquiv d (Sum.inl k) =
              finProdFinEquiv ((⟨0, by decide⟩ : Fin DysonIndex.symplectic.gamma2), k) :=
            fun k ↦ Fin.ext (by simp [dysonSplitEquiv_inl_val, finProdFinEquiv])
          rw [h n, Sum.map_inl, h (σ n), hmk]
        | inr n =>
          have h : ∀ k, dysonSplitEquiv d (Sum.inr k) =
              finProdFinEquiv ((⟨1, by decide⟩ : Fin DysonIndex.symplectic.gamma2), k) :=
            fun k ↦ Fin.ext (by simp [dysonSplitEquiv_inr_val, finProdFinEquiv]; omega)
          rw [h n, Sum.map_inr, h (σ n), hmk]
      rw [hsplit sa, hsplit sb]
      simp only [dysonSymplecticJ_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      cases sa <;> cases sb <;>
        simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, σ.injective.eq_iff]

private lemma dysonConj_perm_dysonDiagHerm (β : DysonIndex) {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (r : Fin d → ℝ) :
    dysonConjLinearEquiv β d ⟨dysonPermMatrix β σ, dysonPermMatrix_mem_unitaryGroup β σ⟩
        (dysonDiagHerm β r) = dysonDiagHerm β (r ∘ σ) := by
  ext a b; rw [dysonConjLinearEquiv_coe, dysonDiagHerm_coe, dysonDiagHerm_coe]
  change (dysonPermMatrix β σ * dysonDiagBlock β (fun i ↦ (r i : ℂ)) *
      star (dysonPermMatrix β σ)) a b = dysonDiagBlock β (fun i ↦ ((r ∘ σ) i : ℂ)) a b
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd ↦ Nat.not_lt_zero a.1 (by simpa [hd] using a.isLt)
  rw [Matrix.mul_apply]; simp_rw [dysonPermMatrix_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, dysonPermMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (dysonBlockPerm β σ b))
    (fun c _ hc ↦ by simp [Ne.symm hc])]
  simp only [↓reduceIte, star_one, mul_one, dysonDiagBlock_def, Matrix.diagonal_apply,
    (dysonBlockPerm β σ).injective.eq_iff]
  split_ifs with hab
  · subst hab; obtain ⟨⟨q, n⟩, rfl⟩ := finProdFinEquiv.surjective a
    have hidx : ∀ (p : Fin β.gamma2) (k : Fin d),
        (⟨(finProdFinEquiv (p, k)).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = k := fun p k ↦
      Fin.ext (by simp [finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt])
    simp only [show dysonBlockPerm β σ (finProdFinEquiv (q, n)) = finProdFinEquiv (q, σ n) by
      simp [dysonBlockPerm], hidx, Function.comp_apply]
  · rfl

private def diagBasisVec (β : DysonIndex) (d : ℕ) (n : Fin d) : Fin (β.realDimHerm d) → ℝ :=
  dysonOrthoEquiv β d (dysonDiagHerm β (Pi.single n 1))

private lemma diagBasisVec_orthonormal (β : DysonIndex) (d : ℕ) (n m : Fin d) :
    ∑ i : Fin (β.realDimHerm d), diagBasisVec β d n i * diagBasisVec β d m i =
      if n = m then 1 else 0 := by
  rw [diagBasisVec, diagBasisVec, ← dysonTraceInner_eq_dot_dysonOrthoEquiv,
    dysonTraceInner_diag β (Pi.single n 1) (Pi.single m 1) _ _ rfl rfl,
    Finset.sum_eq_single_of_mem n (Finset.mem_univ n) (fun k _ hkn ↦ by
      simp [Pi.single_eq_of_ne hkn])]
  by_cases hnm : n = m <;> simp [hnm]

private lemma dysonOrthoEquiv_dysonDiagHerm (β : DysonIndex) (d : ℕ) (r : Fin d → ℝ)
    (i : Fin (β.realDimHerm d)) :
    dysonOrthoEquiv β d (dysonDiagHerm β r) i = ∑ n : Fin d, r n * diagBasisVec β d n i := by
  conv_lhs => rw [dysonDiagHerm_sum β r, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, diagBasisVec]

/-- Algebra homomorphism restricting matrix polynomials in orthonormal coordinates on
`DysonHermMatrix β d` to diagonal matrices `dysonDiagHerm β r`. -/
def dysonDiagRestrict (β : DysonIndex) (d : ℕ) :
    MvPolynomial (Fin (β.realDimHerm d)) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  aeval fun i : Fin (β.realDimHerm d) ↦ ∑ n : Fin d, C (diagBasisVec β d n i) * X n

/-- Evaluation of `dysonDiagRestrict β d R` at `r` equals evaluation of `R` at the orthonormal
coordinates of `dysonDiagHerm β r`. -/
theorem eval_dysonDiagRestrict (β : DysonIndex) (d : ℕ)
    (R : MvPolynomial (Fin (β.realDimHerm d)) ℝ) (r : Fin d → ℝ) :
    eval r (dysonDiagRestrict β d R) = eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) R := by
  rw [dysonDiagRestrict, eval_aeval_eq]; congr 2; funext i
  rw [map_sum, dysonOrthoEquiv_dysonDiagHerm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Diagonal restriction of a conjugation-invariant matrix polynomial is symmetric. -/
theorem isSymmetric_dysonDiagRestrict (β : DysonIndex) (d : ℕ)
    {R : MvPolynomial (Fin (β.realDimHerm d)) ℝ}
    (hR : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d U H)) R =
        eval (dysonOrthoEquiv β d H) R) :
    (dysonDiagRestrict β d R).IsSymmetric := fun σ ↦ MvPolynomial.funext fun r ↦ by
  rw [MvPolynomial.eval_rename, eval_dysonDiagRestrict, eval_dysonDiagRestrict,
    ← dysonConj_perm_dysonDiagHerm β σ r, hR]

private lemma eq_of_conjInvariant_dysonDiagRestrict_eq (β : DysonIndex) (d : ℕ)
    {R₁ R₂ : MvPolynomial (Fin (β.realDimHerm d)) ℝ} (hR₁ : IsConjInv β d R₁)
    (hR₂ : IsConjInv β d R₂) (hdiag : dysonDiagRestrict β d R₁ = dysonDiagRestrict β d R₂) :
    R₁ = R₂ := by
  refine MvPolynomial.funext fun x ↦ ?_
  let H : DysonHermMatrix β d := (dysonOrthoEquiv β d).symm x
  have hx : x = dysonOrthoEquiv β d H := ((dysonOrthoEquiv β d).apply_symm_apply x).symm
  obtain ⟨U, r, hHr⟩ := exists_dysonUnitaryGroup_conj_dysonDiagBlock β d H
  have hH_eq : H = dysonConjLinearEquiv β d U (dysonDiagHerm β r) := by
    ext a b; rw [dysonConjLinearEquiv_coe, dysonDiagHerm_coe, hHr]
  rw [hx, hH_eq, hR₁, hR₂, ← eval_dysonDiagRestrict, ← eval_dysonDiagRestrict, hdiag]

private lemma homogeneousComponent_of_isHomogeneous {n k m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous k) : homogeneousComponent m P = if k = m then P else 0 := by
  ext α; rw [MvPolynomial.coeff_homogeneousComponent]
  have hdeg : P.coeff α ≠ 0 → Finsupp.degree α = k := fun hne ↦ by
    change α.sum (fun _ c ↦ c) = k; simpa [Finsupp.weight_apply] using hP hne
  split_ifs with h1 h2 h2
  · rfl
  · by_contra hne; exact h2 ((hdeg hne).symm.trans h1)
  · subst h2; by_contra hne; exact h1 (hdeg (Ne.symm hne))
  · simp

private lemma homogeneousComponent_eq_zero_of_lt {n m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hm : P.totalDegree < m) : homogeneousComponent m P = 0 := by
  ext α; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hα
  · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (by change P.totalDegree < Finsupp.degree α; omega)
  · rfl

private lemma aeval_linear_isHomogeneous {n m r : ℕ} (M : Fin n → Fin m → ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q.IsHomogeneous r) :
    (aeval (R := ℝ) (S₁ := MvPolynomial (Fin m) ℝ) (fun i ↦ ∑ j, C (M i j) * X j) Q).IsHomogeneous
      r := by
  have hL : ∀ i : Fin n, (∑ j : Fin m, C (M i j) * X j).IsHomogeneous 1 := fun i ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin m) (M i j)).mul
        (MvPolynomial.isHomogeneous_X ℝ j)
  rw [Q.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hdeg : α.sum (fun _ e ↦ e) = r := by
    simpa [Finsupp.weight_apply] using hQ (MvPolynomial.mem_support_iff.mp hα)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (α.prod fun i e ↦ (∑ j : Fin m, C (M i j) * X j) ^ e).IsHomogeneous r := by
    rw [Finsupp.prod, ← hdeg, Finsupp.sum]
    exact MvPolynomial.IsHomogeneous.prod α.support _ _ fun i _ ↦ by
      simpa only [one_mul] using (hL i).pow (α i)
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin m) (Q.coeff α)).mul hprod

private lemma aeval_linear_homogeneousComponent {n m k : ℕ} (M : Fin n → Fin m → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    aeval (R := ℝ) (S₁ := MvPolynomial (Fin m) ℝ) (fun i ↦ ∑ j, C (M i j) * X j)
        (homogeneousComponent k P) =
      homogeneousComponent k
        (aeval (R := ℝ) (S₁ := MvPolynomial (Fin m) ℝ) (fun i ↦ ∑ j, C (M i j) * X j) P) := by
  let φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ := aeval fun i ↦ ∑ j, C (M i j) * X j
  have hsum : φ P = ∑ r ∈ Finset.range (P.totalDegree + 1), φ (homogeneousComponent r P) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  rw [hsum, map_sum, Finset.sum_congr rfl fun r _ ↦ homogeneousComponent_of_isHomogeneous
    (aeval_linear_isHomogeneous M (MvPolynomial.homogeneousComponent_isHomogeneous r P))]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem k hk (fun r _ hrk ↦ by simp [hrk])]; simp
  · rw [homogeneousComponent_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hk; omega),
      map_zero]
    exact (Finset.sum_eq_zero fun r hr ↦ by
      simp only [Finset.mem_range] at hr hk; simp [show r ≠ k by omega]).symm

/-- `dysonDiagRestrict` preserves homogeneity of polynomials. -/
theorem dysonDiagRestrict_isHomogeneous (β : DysonIndex) (d m : ℕ)
    {P : MvPolynomial (Fin (β.realDimHerm d)) ℝ} (hP : P.IsHomogeneous m) :
    (dysonDiagRestrict β d P).IsHomogeneous m :=
  aeval_linear_isHomogeneous (fun i n ↦ diagBasisVec β d n i) hP

/-- `dysonDiagRestrict` commutes with taking degree-$m$ homogeneous components. -/
theorem dysonDiagRestrict_homogeneousComponent (β : DysonIndex) (d m : ℕ)
    (P : MvPolynomial (Fin (β.realDimHerm d)) ℝ) :
    dysonDiagRestrict β d (homogeneousComponent m P) =
      homogeneousComponent m (dysonDiagRestrict β d P) :=
  aeval_linear_homogeneousComponent (fun i n ↦ diagBasisVec β d n i) P

/-! ### Section 3: Symmetric-to-Invariant Lift via Power Sums and Newton's Identities -/

private def polyRe {D : ℕ} (P : MvPolynomial (Fin D) ℂ) : MvPolynomial (Fin D) ℝ :=
  ∑ α ∈ P.support, monomial α (P.coeff α).re

private def symMat (β : DysonIndex) (d : ℕ) :
    Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) (MvPolynomial (Fin (β.realDimHerm d)) ℂ) :=
  Matrix.of fun a b ↦ ∑ i : Fin (β.realDimHerm d),
    C ((((dysonOrthoEquiv β d).symm (Pi.single i 1) : DysonHermMatrix β d) : DMat β d) a b) * X i

private def matPsumPoly (β : DysonIndex) (d k : ℕ) : MvPolynomial (Fin (β.realDimHerm d)) ℝ :=
  (β.gamma2 : ℝ)⁻¹ • polyRe (Matrix.trace (symMat β d ^ k))

private lemma eval_matPsumPoly (β : DysonIndex) (d k : ℕ) (H : DysonHermMatrix β d) :
    eval (dysonOrthoEquiv β d H) (matPsumPoly β d k) =
      (β.gamma2 : ℝ)⁻¹ * (Matrix.trace ((H : DMat β d) ^ k)).re := by
  have hre : ∀ (P : MvPolynomial (Fin (β.realDimHerm d)) ℂ) (x : Fin (β.realDimHerm d) → ℝ),
      eval x (polyRe P) = (eval (fun i ↦ (x i : ℂ)) P).re := fun P x ↦ by
    rw [polyRe, map_sum, MvPolynomial.eval_eq', Complex.re_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        show (∏ i, (x i : ℂ) ^ α i) = ((∏ i, x i ^ α i : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [matPsumPoly, eval_smul_real, hre]; congr 2
  let φ : MvPolynomial (Fin (β.realDimHerm d)) ℂ →+* ℂ :=
    eval (fun i ↦ (dysonOrthoEquiv β d H i : ℂ))
  have hmap : (symMat β d).map φ = (H : DMat β d) := by
    ext a b; simp only [Matrix.map_apply, symMat, Matrix.of_apply, map_sum, map_mul, φ,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hH : H = ∑ i, dysonOrthoEquiv β d H i • (dysonOrthoEquiv β d).symm (Pi.single i 1) := by
      conv_lhs => rw [← (dysonOrthoEquiv β d).symm_apply_apply H,
        show dysonOrthoEquiv β d H = ∑ i, dysonOrthoEquiv β d H i • Pi.single i (1 : ℝ) by
          ext; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
    conv_rhs => rw [hH]
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change φ (Matrix.trace (symMat β d ^ k)) = _
  rw [show φ (Matrix.trace (symMat β d ^ k)) = Matrix.trace ((symMat β d ^ k).map φ) by
        simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply],
    ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hmap]

private def matEsymmPoly (β : DysonIndex) (d : ℕ) : ℕ → MvPolynomial (Fin (β.realDimHerm d)) ℝ
  | 0 => 1
  | k + 1 => ((-1 : ℝ) ^ (k + 2) / ((k + 1 : ℕ) : ℝ)) •
      ∑ a ∈ ((Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 < k + 1)).attach,
        ((-1 : ℝ) ^ a.1.1) • (matEsymmPoly β d a.1.1 * matPsumPoly β d a.1.2)
termination_by k => k
decreasing_by exact (Finset.mem_filter.mp a.2).2

private lemma matEsymmPoly_succ (β : DysonIndex) (d k : ℕ) :
    matEsymmPoly β d (k + 1) = ((-1 : ℝ) ^ (k + 2) / ((k + 1 : ℕ) : ℝ)) •
      ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 < k + 1),
        ((-1 : ℝ) ^ p.1) • (matEsymmPoly β d p.1 * matPsumPoly β d p.2) := by
  rw [matEsymmPoly]; congr 1
  exact Finset.sum_attach ((Finset.antidiagonal (k + 1)).filter (fun p : ℕ × ℕ ↦ p.1 < k + 1))
    (fun p : ℕ × ℕ ↦ ((-1 : ℝ) ^ p.1) • (matEsymmPoly β d p.1 * matPsumPoly β d p.2))

private lemma eval_matEsymmPoly_conj (β : DysonIndex) (d k : ℕ) :
    IsConjInv β d (matEsymmPoly β d k) := by
  have hpsum : ∀ k, IsConjInv β d (matPsumPoly β d k) := fun k U H ↦ by
    rw [eval_matPsumPoly, eval_matPsumPoly, dysonConjLinearEquiv_coe]; congr 2
    let Um : DMat β d := U; let Hm : DMat β d := H
    have hpow : ∀ n : ℕ, (Um * Hm * star Um) ^ n = Um * Hm ^ n * star Um := fun n ↦ by
      induction n with
      | zero => simp only [pow_zero, Matrix.mul_one]; exact (DysonUnitaryGroup.mul_star_self U).symm
      | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
                     rw [← Matrix.mul_assoc (star Um) Um, DysonUnitaryGroup.star_mul_self U,
                       Matrix.one_mul]
    change Matrix.trace ((Um * Hm * star Um) ^ k) = Matrix.trace (Hm ^ k)
    rw [hpow k, Matrix.trace_mul_cycle, DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
  induction k using Nat.strongRecOn with
  | ind k ih => intro U H; cases k with
    | zero => rw [matEsymmPoly]; simp
    | succ k => rw [matEsymmPoly_succ]; simp only [eval_smul_real, map_sum, map_mul]; congr 1
                exact Finset.sum_congr rfl fun p hp ↦ by
                  rw [ih p.1 (Finset.mem_filter.mp hp).2 U H, hpsum]

private lemma eval_matEsymmPoly_diag (β : DysonIndex) (d : ℕ) : ∀ (k : ℕ) (r : Fin d → ℝ),
    eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (matEsymmPoly β d k) =
      eval r (MvPolynomial.esymm (Fin d) ℝ k) := by
  have hpsum : ∀ (k : ℕ) (r : Fin d → ℝ),
      eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (matPsumPoly β d k) =
        eval r (MvPolynomial.psum (Fin d) ℝ k) := fun k r ↦ by
    rw [eval_matPsumPoly, dysonDiagHerm_coe, dysonDiagBlock_pow, trace_dysonDiagBlock,
      show (β.gamma2 : ℂ) * ∑ n : Fin d, ((r n ^ k : ℝ) : ℂ) =
        (((β.gamma2 : ℝ) * ∑ n : Fin d, r n ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr β.gamma2_pos.ne')]
    simp [MvPolynomial.psum]
  intro k; induction k using Nat.strongRecOn with
  | ind k ih => intro r; cases k with
    | zero => rw [matEsymmPoly]; simp [MvPolynomial.esymm_zero]
    | succ k =>
      rw [matEsymmPoly_succ]; simp only [eval_smul_real, map_sum, map_mul]
      have hnewt := congrArg (eval r) (MvPolynomial.mul_esymm_eq_sum (σ := Fin d) (R := ℝ) (k + 1))
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnewt
      rw [Finset.sum_congr rfl fun p hp ↦ by
            rw [ih p.1 (Finset.mem_filter.mp hp).2 r, hpsum, ← mul_assoc], div_mul_eq_mul_div,
        show (-1 : ℝ) ^ (k + 2) * _ =
          ((k + 1 : ℕ) : ℝ) * eval r (MvPolynomial.esymm (Fin d) ℝ (k + 1)) by
            simpa [add_assoc] using hnewt.symm,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

/-- Canonical conjugation-invariant matrix polynomial lifting a symmetric polynomial `f` via
Newton's identities and the fundamental theorem of symmetric polynomials. -/
def dysonInvariantLift (β : DysonIndex) (d : ℕ) (f : MvPolynomial (Fin d) ℝ)
    (hf : f.IsSymmetric) : MvPolynomial (Fin (β.realDimHerm d)) ℝ :=
  aeval (fun i : Fin d ↦ matEsymmPoly β d (i.1 + 1))
    ((MvPolynomial.esymmAlgEquiv (Fin d) ℝ (Fintype.card_fin d)).symm ⟨f, hf⟩)

/-- `dysonInvariantLift` is invariant under conjugation by `DysonUnitaryGroup β d`. -/
theorem eval_dysonInvariantLift_conj (β : DysonIndex) (d : ℕ) (f : MvPolynomial (Fin d) ℝ)
    (hf : f.IsSymmetric) (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d) :
    eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d U H)) (dysonInvariantLift β d f hf) =
      eval (dysonOrthoEquiv β d H) (dysonInvariantLift β d f hf) := by
  rw [dysonInvariantLift, eval_aeval_eq, eval_aeval_eq]; congr 2; funext i
  exact eval_matEsymmPoly_conj β d (i.1 + 1) U H

/-- Evaluation of `dysonInvariantLift β d f hf` on diagonal matrices recovers `eval r f`. -/
theorem eval_dysonInvariantLift_diag (β : DysonIndex) (d : ℕ) (f : MvPolynomial (Fin d) ℝ)
    (hf : f.IsSymmetric) (r : Fin d → ℝ) :
    eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (dysonInvariantLift β d f hf) = eval r f := by
  rw [dysonInvariantLift, eval_aeval_eq]
  let e := MvPolynomial.esymmAlgEquiv (Fin d) ℝ (Fintype.card_fin d)
  let q : MvPolynomial (Fin d) ℝ := e.symm ⟨f, hf⟩
  rw [show (fun i : Fin d ↦
        eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (matEsymmPoly β d (i.1 + 1))) =
      fun i : Fin d ↦ eval r (MvPolynomial.esymm (Fin d) ℝ (i.1 + 1)) from
    funext fun i ↦ eval_matEsymmPoly_diag β d (i.1 + 1) r]
  change eval (fun i ↦ eval r (MvPolynomial.esymm (Fin d) ℝ (i.1 + 1))) q = eval r f
  rw [show f = (e q : MvPolynomial (Fin d) ℝ) by simp [q]]
  induction q using MvPolynomial.induction_on with
  | C c =>
    have hC : (e (C c) : MvPolynomial (Fin d) ℝ) = C c := by
      simpa [MvPolynomial.algebraMap_eq] using congrArg Subtype.val (e.commutes c)
    simp [hC]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p i ih =>
    have hXi : (e (X i) : MvPolynomial (Fin d) ℝ) = MvPolynomial.esymm (Fin d) ℝ (i.1 + 1) := by
      simpa [e] using congrArg (fun z ↦ (e z : MvPolynomial (Fin d) ℝ))
        (MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin d) (R := ℝ) (Fintype.card_fin d) i).symm
    simp [map_mul, ih, hXi]

/-- Restricting `dysonInvariantLift β d f hf` to the diagonal locus recovers `f`. -/
@[simp] theorem dysonDiagRestrict_dysonInvariantLift (β : DysonIndex) (d : ℕ)
    (f : MvPolynomial (Fin d) ℝ) (hf : f.IsSymmetric) :
    dysonDiagRestrict β d (dysonInvariantLift β d f hf) = f :=
  MvPolynomial.funext fun r ↦ by rw [eval_dysonDiagRestrict, eval_dysonInvariantLift_diag]

/-- Every conjugation-invariant matrix polynomial equals the lift of its diagonal restriction. -/
theorem dysonInvariantLift_dysonDiagRestrict (β : DysonIndex) (d : ℕ)
    {R : MvPolynomial (Fin (β.realDimHerm d)) ℝ}
    (hR : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d U H)) R =
        eval (dysonOrthoEquiv β d H) R) :
    dysonInvariantLift β d (dysonDiagRestrict β d R) (isSymmetric_dysonDiagRestrict β d hR) = R :=
  eq_of_conjInvariant_dysonDiagRestrict_eq β d (eval_dysonInvariantLift_conj β d _ _) hR
    (dysonDiagRestrict_dysonInvariantLift β d _ _)

/-! ### Section 4: Radial Laplacian and Gaussian Pairing Identification -/

private lemma dunklOp_zero_eq_pderiv {D : ℕ} (i : Fin D) (f : MvPolynomial (Fin D) ℝ) :
    dunklOp D (0 : ℝ) i f = pderiv i f := by rw [MvPolynomial.dunklOp_def]; simp

private lemma hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa only [zero_add, one_mul, id_eq] using
    (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)

private lemma hasDerivAt_eval_poly {D : ℕ} (P : MvPolynomial (Fin D) ℝ)
    (γ : ℝ → Fin D → ℝ) (v : Fin D → ℝ) (t₀ : ℝ)
    (hγ : ∀ i : Fin D, HasDerivAt (fun t ↦ γ t i) (v i) t₀) :
    HasDerivAt (fun t ↦ eval (γ t) P) (∑ i : Fin D, v i * eval (γ t₀) (pderiv i P)) t₀ := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const t₀ c
  | add _ _ ihp ihq =>
    convert ihp.add ihq using 1
    · funext t; exact map_add _ _ _
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p j ihp =>
    convert ihp.mul (hγ j) using 1
    · funext t; simp
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij ↦ by
          simp [Pi.single_eq_of_ne hij.symm])]; simp [mul_comm]

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (t₀ : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | cons x s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf x (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma hasDerivAt_complex_mul {f g : ℝ → ℂ} {f' g' : ℂ}
    (hf : HasDerivAt (fun t ↦ (f t).re) f'.re 0 ∧ HasDerivAt (fun t ↦ (f t).im) f'.im 0)
    (hg : HasDerivAt (fun t ↦ (g t).re) g'.re 0 ∧ HasDerivAt (fun t ↦ (g t).im) g'.im 0) :
    HasDerivAt (fun t ↦ (f t * g t).re) (f' * g 0 + f 0 * g').re 0 ∧
    HasDerivAt (fun t ↦ (f t * g t).im) (f' * g 0 + f 0 * g').im 0 :=
  ⟨by convert (hf.1.mul hg.1).sub (hf.2.mul hg.2) using 1
      · funext t; exact Complex.mul_re (f t) (g t)
      · simp only [Complex.add_re, Complex.mul_re]; ring,
   by convert (hf.1.mul hg.2).add (hf.2.mul hg.1) using 1
      · funext t; exact Complex.mul_im (f t) (g t)
      · simp only [Complex.add_im, Complex.mul_im]; ring⟩

private lemma hasDerivAt_mat_pow {N : ℕ} (H B : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (a b : Fin N) :
    HasDerivAt (fun t : ℝ ↦ (((H + (t : ℂ) • B) ^ k) a b).re)
      (((∑ j ∈ Finset.range k, H ^ j * B * H ^ (k - 1 - j)) a b).re) 0 ∧
    HasDerivAt (fun t : ℝ ↦ (((H + (t : ℂ) • B) ^ k) a b).im)
      (((∑ j ∈ Finset.range k, H ^ j * B * H ^ (k - 1 - j)) a b).im) 0 := by
  induction k generalizing a b with
  | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply,
      Complex.zero_re, Complex.zero_im]; exact ⟨hasDerivAt_const 0 _, hasDerivAt_const 0 _⟩
  | succ k ih =>
    have hmul : ∀ c : Fin N,
        HasDerivAt (fun t : ℝ ↦ (((H + (t : ℂ) • B) ^ k) a c * (H + (t : ℂ) • B) c b).re)
          (((∑ j ∈ Finset.range k, H ^ j * B * H ^ (k - 1 - j)) a c * H c b +
            (H ^ k) a c * B c b).re) 0 ∧
        HasDerivAt (fun t : ℝ ↦ (((H + (t : ℂ) • B) ^ k) a c * (H + (t : ℂ) • B) c b).im)
          (((∑ j ∈ Finset.range k, H ^ j * B * H ^ (k - 1 - j)) a c * H c b +
            (H ^ k) a c * B c b).im) 0 := fun c ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ ((H + (t : ℂ) • B) c b).re) (B c b).re 0 ∧
          HasDerivAt (fun t : ℝ ↦ ((H + (t : ℂ) • B) c b).im) (B c b).im 0 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero]; exact ⟨hasDerivAt_affine _ _, hasDerivAt_affine _ _⟩
      simpa [zero_smul, add_zero] using hasDerivAt_complex_mul (ih a c) hlin
    have hmat : (∑ j ∈ Finset.range k, H ^ j * B * H ^ (k - 1 - j)) * H + H ^ k * B =
        ∑ j ∈ Finset.range (k + 1), H ^ j * B * H ^ (k - j) := by
      rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, Matrix.mul_one]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega,
          ← Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · convert hasDerivAt_sum_finset Finset.univ _ _ 0 fun c _ ↦ (hmul c).1 using 1
      · funext t; rw [pow_succ, Matrix.mul_apply, Complex.re_sum]
      · simp only [Nat.add_sub_cancel]; rw [← hmat, Matrix.add_apply, Matrix.mul_apply,
          Matrix.mul_apply, ← Finset.sum_add_distrib, Complex.re_sum]
    · convert hasDerivAt_sum_finset Finset.univ _ _ 0 fun c _ ↦ (hmul c).2 using 1
      · funext t; rw [pow_succ, Matrix.mul_apply, Complex.im_sum]
      · simp only [Nat.add_sub_cancel]; rw [← hmat, Matrix.add_apply, Matrix.mul_apply,
          Matrix.mul_apply, ← Finset.sum_add_distrib, Complex.im_sum]

private lemma offdiag_grad_matPsumPoly (β : DysonIndex) {d : ℕ} (k : ℕ) (r : Fin d → ℝ)
    (B : DysonHermMatrix β d) (hB : ∀ v : Fin d → ℝ, dysonTraceInner β B (dysonDiagHerm β v) = 0) :
    ∑ i : Fin (β.realDimHerm d),
      dysonOrthoEquiv β d B i *
        eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (pderiv i (matPsumPoly β d k)) = 0 := by
  have hL := hasDerivAt_eval_poly (matPsumPoly β d k)
    (fun t : ℝ ↦ dysonOrthoEquiv β d (dysonDiagHerm β r + t • B)) (dysonOrthoEquiv β d B) 0
    (fun i ↦ by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hasDerivAt_affine _ _)
  have htr : HasDerivAt (fun t : ℝ ↦ (Matrix.trace
      (((dysonDiagHerm β r : DMat β d) + (t : ℂ) • (B : DMat β d)) ^ k)).re)
      ((Matrix.trace (∑ j ∈ Finset.range k, (dysonDiagHerm β r : DMat β d) ^ j * (B : DMat β d) *
        (dysonDiagHerm β r : DMat β d) ^ (k - 1 - j))).re) 0 := by
    convert hasDerivAt_sum_finset Finset.univ _ _ 0 fun a _ ↦
      (hasDerivAt_mat_pow (dysonDiagHerm β r : DMat β d) (B : DMat β d) k a a).1 using 1
    · funext t; simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    · simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [show (fun t : ℝ ↦ eval (dysonOrthoEquiv β d (dysonDiagHerm β r + t • B)) (matPsumPoly β d k))
      = fun t : ℝ ↦ (β.gamma2 : ℝ)⁻¹ * (Matrix.trace
        (((dysonDiagHerm β r : DMat β d) + (t : ℂ) • (B : DMat β d)) ^ k)).re from
    funext fun t ↦ by rw [eval_matPsumPoly]; rfl] at hL
  have heq := hL.unique (htr.const_mul (β.gamma2 : ℝ)⁻¹); simp only [zero_smul, add_zero] at heq
  rw [heq, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj
    rw [Matrix.trace_mul_cycle, ← pow_add, show k - 1 - j + j = k - 1 by omega,
      Matrix.trace_mul_comm, dysonDiagHerm_coe, dysonDiagBlock_pow]
    exact hB (fun n ↦ r n ^ (k - 1))

private lemma dirDeriv_mul {D : ℕ} (x v : Fin D → ℝ) (P Q : MvPolynomial (Fin D) ℝ)
    (hP : ∑ i, v i * eval x (pderiv i P) = 0) (hQ : ∑ i, v i * eval x (pderiv i Q) = 0) :
    ∑ i, v i * eval x (pderiv i (P * Q)) = 0 := by
  simp only [MvPolynomial.pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib]
  rw [show ∑ i, v i * (eval x (pderiv i P) * eval x Q) = (∑ i, v i * eval x (pderiv i P)) *
        eval x Q by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ i, v i * (eval x P * eval x (pderiv i Q)) = eval x P *
        (∑ i, v i * eval x (pderiv i Q)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hP, hQ, zero_mul, mul_zero, add_zero]

private lemma offdiag_grad_dysonInvariantLift (β : DysonIndex) {d : ℕ}
    (f : MvPolynomial (Fin d) ℝ) (hf : f.IsSymmetric) (r : Fin d → ℝ)
    (B : DysonHermMatrix β d) (hB : ∀ v : Fin d → ℝ, dysonTraceInner β B (dysonDiagHerm β v) = 0) :
    ∑ i : Fin (β.realDimHerm d), dysonOrthoEquiv β d B i *
      eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (pderiv i (dysonInvariantLift β d f hf)) =
        0 := by
  have hes : ∀ k : ℕ, ∑ i : Fin (β.realDimHerm d), dysonOrthoEquiv β d B i *
      eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (pderiv i (matEsymmPoly β d k)) = 0 :=
    fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih => cases k with
      | zero => rw [matEsymmPoly]; simp
      | succ k =>
        rw [matEsymmPoly_succ]
        simp only [Derivation.map_smul, map_sum, eval_smul_real, mul_left_comm, ← Finset.mul_sum]
        have h0 : ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 < k + 1),
            (-1 : ℝ) ^ p.1 * ∑ i : Fin (β.realDimHerm d), dysonOrthoEquiv β d B i *
              eval (dysonOrthoEquiv β d (dysonDiagHerm β r))
                (pderiv i (matEsymmPoly β d p.1 * matPsumPoly β d p.2)) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            rw [dirDeriv_mul _ _ _ _ (ih p.1 (Finset.mem_filter.mp hp).2)
              (offdiag_grad_matPsumPoly β p.2 r B hB), mul_zero]
        rw [show ∑ i : Fin (β.realDimHerm d), dysonOrthoEquiv β d B i *
              ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 < k + 1),
                (-1 : ℝ) ^ p.1 * eval (dysonOrthoEquiv β d (dysonDiagHerm β r))
                  (pderiv i (matEsymmPoly β d p.1 * matPsumPoly β d p.2)) = 0 by
            rw [← h0]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, mul_zero]
  rw [dysonInvariantLift]
  induction ((MvPolynomial.esymmAlgEquiv (Fin d) ℝ (Fintype.card_fin d)).symm ⟨f, hf⟩)
      using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ ih1 ih2 => simp only [map_add, mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
  | mul_X p j ih =>
    rw [map_mul, MvPolynomial.aeval_X]; exact dirDeriv_mul _ _ _ _ ih (hes (j.1 + 1))

private lemma grad_diag_dysonInvariantLift (β : DysonIndex) {d : ℕ}
    (f : MvPolynomial (Fin d) ℝ) (hf : f.IsSymmetric) (r : Fin d → ℝ)
    (i : Fin (β.realDimHerm d)) :
    eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (pderiv i (dysonInvariantLift β d f hf)) =
      ∑ n : Fin d, eval r (pderiv n f) * diagBasisVec β d n i := by
  let P := dysonInvariantLift β d f hf
  let G : Fin (β.realDimHerm d) → ℝ :=
    fun j ↦ eval (dysonOrthoEquiv β d (dysonDiagHerm β r)) (pderiv j P)
  have hproj : ∀ n : Fin d, ∑ j : Fin (β.realDimHerm d), diagBasisVec β d n j * G j =
      eval r (pderiv n f) := fun n ↦ by
    have hL := hasDerivAt_eval_poly P
      (fun t : ℝ ↦ dysonOrthoEquiv β d (dysonDiagHerm β (r + t • Pi.single n 1)))
      (diagBasisVec β d n) 0 (fun j ↦ by
        simp only [dysonDiagHerm_add, dysonDiagHerm_smul, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, diagBasisVec]; exact hasDerivAt_affine _ _)
    have hR := hasDerivAt_eval_poly f (fun t : ℝ ↦ r + t • Pi.single n 1) (Pi.single n 1) 0
      (fun m ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact hasDerivAt_affine _ _)
    rw [show (fun t : ℝ ↦ eval (dysonOrthoEquiv β d (dysonDiagHerm β (r + t • Pi.single n 1))) P) =
        fun t : ℝ ↦ eval (r + t • Pi.single n 1) f from
      funext fun t ↦ eval_dysonInvariantLift_diag β d f hf _] at hL
    have heq := hL.unique hR; simp only [zero_smul, add_zero] at heq
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n) (fun m _ hmn ↦ by
      simp [Pi.single_eq_of_ne hmn])] at heq; simpa [G] using heq
  let b : Fin (β.realDimHerm d) → ℝ := fun j ↦
    G j - ∑ n : Fin d, (∑ k, diagBasisVec β d n k * G k) * diagBasisVec β d n j
  have hbm : ∀ m : Fin d, ∑ j : Fin (β.realDimHerm d), b j * diagBasisVec β d m j = 0 := fun m ↦ by
    simp only [b, sub_mul, Finset.sum_sub_distrib]
    have hsum : ∑ j, (∑ n, (∑ k, diagBasisVec β d n k * G k) * diagBasisVec β d n j) *
        diagBasisVec β d m j = ∑ k, diagBasisVec β d m k * G k := by
      conv_lhs => arg 2; ext j; rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
      · simp_rw [mul_assoc, ← Finset.mul_sum, diagBasisVec_orthonormal]; simp
      · intro n _ hnm; simp_rw [mul_assoc, ← Finset.mul_sum, diagBasisVec_orthonormal]; simp [hnm]
    rw [hsum, sub_eq_zero]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hbG : ∑ j : Fin (β.realDimHerm d), b j * G j = 0 := by
    simpa [G, P, (dysonOrthoEquiv β d).apply_symm_apply] using
      offdiag_grad_dysonInvariantLift β f hf r ((dysonOrthoEquiv β d).symm b) (fun v ↦ by
        rw [dysonTraceInner_eq_dot_dysonOrthoEquiv, (dysonOrthoEquiv β d).apply_symm_apply]
        simp_rw [dysonOrthoEquiv_dysonDiagHerm, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun m _ ↦ by
          rw [show ∑ j, b j * (v m * diagBasisVec β d m j) =
            v m * ∑ j, b j * diagBasisVec β d m j by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hbm m, mul_zero])
  have hbb : ∑ j : Fin (β.realDimHerm d), b j ^ 2 = 0 := by
    rw [show ∑ j, b j ^ 2 = ∑ j, (b j * G j -
          ∑ n : Fin d, (∑ k, diagBasisVec β d n k * G k) * (b j * diagBasisVec β d n j)) from
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [sq, b, mul_sub, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, hbG, zero_sub, neg_eq_zero, Finset.sum_comm]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [← Finset.mul_sum, hbm n, mul_zero]
  have hGi := sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sq_nonneg (b j)).mp hbb i (Finset.mem_univ i)))
  simp_rw [hproj] at hGi; exact hGi

private lemma sum_diagBasisVec_dot (β : DysonIndex) {d : ℕ} (u v : Fin d → ℝ) :
    ∑ i : Fin (β.realDimHerm d),
        (∑ n : Fin d, u n * diagBasisVec β d n i) * (∑ m : Fin d, v m * diagBasisVec β d m i) =
      ∑ n : Fin d, u n * v n := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
  · simp_rw [show ∀ i, u n * diagBasisVec β d n i * (v n * diagBasisVec β d n i) =
        u n * v n * (diagBasisVec β d n i * diagBasisVec β d n i) from fun _ ↦ by ring,
      ← Finset.mul_sum, diagBasisVec_orthonormal]; simp
  · intro m _ hmn
    simp_rw [show ∀ i, u n * diagBasisVec β d n i * (v m * diagBasisVec β d m i) =
        u n * v m * (diagBasisVec β d n i * diagBasisVec β d m i) from fun _ ↦ by ring,
      ← Finset.mul_sum, diagBasisVec_orthonormal]; simp [Ne.symm hmn]

private lemma pderiv_aeval_linear {D : ℕ} (O : Matrix (Fin D) (Fin D) ℝ) (k : Fin D)
    (P : MvPolynomial (Fin D) ℝ) :
    pderiv k (aeval (R := ℝ) (S₁ := MvPolynomial (Fin D) ℝ) (fun i ↦ ∑ j, C (O i j) * X j) P) =
      ∑ i : Fin D, C (O i k) *
        aeval (R := ℝ) (S₁ := MvPolynomial (Fin D) ℝ) (fun i' ↦ ∑ j, C (O i' j) * X j)
          (pderiv i P) := by
  let φ : MvPolynomial (Fin D) ℝ →ₐ[ℝ] MvPolynomial (Fin D) ℝ := aeval fun i ↦ ∑ j, C (O i j) * X j
  change pderiv k (φ P) = ∑ i : Fin D, C (O i k) * φ (pderiv i P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [φ]
  | add _ _ ihp ihq => simp only [map_add, mul_add, Finset.sum_add_distrib, ihp, ihq]
  | mul_X p m ihp =>
    have hX : pderiv k (φ (X m)) = C (O m k) := by
      simp only [φ, MvPolynomial.aeval_X, map_sum]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun j _ hjk ↦ by
        simp [MvPolynomial.pderiv_X, hjk])]; simp [MvPolynomial.pderiv_X]
    simp only [map_mul, map_add, MvPolynomial.pderiv_mul, ihp, hX, MvPolynomial.pderiv_X,
      Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m) (fun i _ him ↦ by
        simp [Pi.single_eq_of_ne him.symm])]; simp [mul_comm]

private def conjOrthoMat (β : DysonIndex) {d : ℕ} (U : DysonUnitaryGroup β d) :
    Matrix (Fin (β.realDimHerm d)) (Fin (β.realDimHerm d)) ℝ :=
  LinearMap.toMatrix'
    ((dysonOrthoEquiv β d).symm.trans
      ((dysonConjLinearEquiv β d U).trans (dysonOrthoEquiv β d))).toLinearMap

private lemma eval_aeval_conjOrthoMat (β : DysonIndex) {d : ℕ} (U : DysonUnitaryGroup β d)
    (R : MvPolynomial (Fin (β.realDimHerm d)) ℝ) (x : Fin (β.realDimHerm d) → ℝ) :
    eval x (aeval (R := ℝ) (S₁ := MvPolynomial (Fin (β.realDimHerm d)) ℝ)
        (fun i ↦ ∑ j, C (conjOrthoMat β U i j) * X j) R) =
      eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d U ((dysonOrthoEquiv β d).symm x))) R := by
  rw [eval_aeval_eq]; congr 2; funext i
  rw [show dysonOrthoEquiv β d (dysonConjLinearEquiv β d U ((dysonOrthoEquiv β d).symm x)) i =
      (conjOrthoMat β U).mulVec x i by
    change _ = Matrix.toLin' (conjOrthoMat β U) x i; simp [conjOrthoMat],
    Matrix.mulVec, dotProduct, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Homogeneous components of a conjugation-invariant matrix polynomial remain
conjugation-invariant. -/
theorem eval_homogeneousComponent_dysonInvariantLift_conj (β : DysonIndex) (d m : ℕ)
    (f : MvPolynomial (Fin d) ℝ) (hf : f.IsSymmetric)
    (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d) :
    eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d U H))
        (homogeneousComponent m (dysonInvariantLift β d f hf)) =
      eval (dysonOrthoEquiv β d H) (homogeneousComponent m (dysonInvariantLift β d f hf)) := by
  let P := dysonInvariantLift β d f hf
  have hφP : aeval (R := ℝ) (S₁ := MvPolynomial (Fin (β.realDimHerm d)) ℝ)
      (fun i ↦ ∑ j, C (conjOrthoMat β U i j) * X j) P = P := MvPolynomial.funext fun x ↦ by
    rw [eval_aeval_conjOrthoMat, eval_dysonInvariantLift_conj,
      (dysonOrthoEquiv β d).apply_symm_apply]
  have he := eval_aeval_conjOrthoMat β U (homogeneousComponent m P) (dysonOrthoEquiv β d H)
  rw [(dysonOrthoEquiv β d).symm_apply_apply] at he
  rw [← he, aeval_linear_homogeneousComponent (conjOrthoMat β U) P, hφP]

private lemma conjOrthoMat_orth (β : DysonIndex) {d : ℕ} (U : DysonUnitaryGroup β d) :
    conjOrthoMat β U * (conjOrthoMat β U)ᵀ = 1 := by
  let D := β.realDimHerm d; let O := conjOrthoMat β U
  let T : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) :=
    (dysonOrthoEquiv β d).symm.trans ((dysonConjLinearEquiv β d U).trans (dysonOrthoEquiv β d))
  have hcol : ∀ k m : Fin D, O k m = T (Pi.single m 1) k := fun k m ↦ by
    rw [show T (Pi.single m 1) k = O.mulVec (Pi.single m 1) k by
        change _ = Matrix.toLin' O (Pi.single m 1) k; simp [O, conjOrthoMat, T],
      Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
      (fun r _ hrm ↦ by simp [Pi.single_eq_of_ne hrm])]; simp
  have hOT_orth : Oᵀ * O = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [Matrix.transpose_apply, hcol]
    change ∑ k : Fin D,
      dysonOrthoEquiv β d (dysonConjLinearEquiv β d U ((dysonOrthoEquiv β d).symm (Pi.single i 1)))
        k *
      dysonOrthoEquiv β d (dysonConjLinearEquiv β d U ((dysonOrthoEquiv β d).symm (Pi.single j 1)))
        k = _
    rw [← dysonTraceInner_eq_dot_dysonOrthoEquiv, dysonTraceInner_conj,
      dysonTraceInner_eq_dot_dysonOrthoEquiv, (dysonOrthoEquiv β d).apply_symm_apply,
      (dysonOrthoEquiv β d).apply_symm_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])]
    by_cases hij : i = j <;> simp [hij]
  have hdet : IsUnit O.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h := congrArg Matrix.det hOT_orth; simp [Matrix.det_mul, h0] at h
  rw [← Matrix.inv_eq_left_inv hOT_orth, Matrix.mul_nonsing_inv O hdet]

private lemma ortho_conj_ops_invariant (β : DysonIndex) {d : ℕ}
    (P Q : MvPolynomial (Fin (β.realDimHerm d)) ℝ) (hP : IsConjInv β d P) (hQ : IsConjInv β d Q) :
    IsConjInv β d (dunklLaplacian (β.realDimHerm d) 0 Q) ∧
    IsConjInv β d (∑ i : Fin (β.realDimHerm d), pderiv i P * pderiv i Q) ∧
    IsConjInv β d (∑ i : Fin (β.realDimHerm d), X i * pderiv i Q) := by
  let φ : DysonUnitaryGroup β d →
      MvPolynomial (Fin (β.realDimHerm d)) ℝ →ₐ[ℝ] MvPolynomial (Fin (β.realDimHerm d)) ℝ :=
    fun U ↦ aeval fun i ↦ ∑ j, C (conjOrthoMat β U i j) * X j
  have hmain : ∀ U : DysonUnitaryGroup β d,
      φ U (dunklLaplacian (β.realDimHerm d) 0 Q) = dunklLaplacian (β.realDimHerm d) 0 Q ∧
      φ U (∑ i, pderiv i P * pderiv i Q) = ∑ i, pderiv i P * pderiv i Q ∧
      φ U (∑ i, X i * pderiv i Q) = ∑ i, X i * pderiv i Q := fun U ↦ by
    have hO : ∀ i j : Fin (β.realDimHerm d),
        ∑ k, conjOrthoMat β U i k * conjOrthoMat β U j k = if i = j then 1 else 0 := fun i j ↦ by
      simpa [Matrix.mul_apply,
        Matrix.one_apply] using congrFun (congrFun (conjOrthoMat_orth β U) i) j
    have hpd : ∀ k R, pderiv k (φ U R) = ∑ i, C (conjOrthoMat β U i k) * φ U (pderiv i R) :=
      fun k R ↦ pderiv_aeval_linear (conjOrthoMat β U) k R
    have hφP : φ U P = P := MvPolynomial.funext fun x ↦ by
      rw [eval_aeval_conjOrthoMat, hP, (dysonOrthoEquiv β d).apply_symm_apply]
    have hφQ : φ U Q = Q := MvPolynomial.funext fun x ↦ by
      rw [eval_aeval_conjOrthoMat, hQ, (dysonOrthoEquiv β d).apply_symm_apply]
    refine ⟨?_, ?_, ?_⟩
    · conv_rhs => rw [← hφQ]
      simp only [MvPolynomial.dunklLaplacian_apply, dunklOp_zero_eq_pderiv, map_sum, hpd,
        MvPolynomial.pderiv_C_mul, Finset.mul_sum]; simp_rw [← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [← Finset.sum_mul, ← map_sum, hO i i]; simp
      · intro j _ hji; rw [← Finset.sum_mul, ← map_sum, hO i j]; simp [Ne.symm hji]
    · conv_rhs => rw [← hφP, ← hφQ]
      simp_rw [hpd, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [map_sum]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      have hcomb : ∀ j, ∑ k, C (conjOrthoMat β U i k) * φ U (pderiv i P) *
            (C (conjOrthoMat β U j k) * φ U (pderiv j Q)) =
          C (∑ k, conjOrthoMat β U i k * conjOrthoMat β U j k) *
            (φ U (pderiv i P) * φ U (pderiv j Q)) := fun j ↦ by
        rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [hcomb i, hO i i]; simp
      · intro j _ hji; rw [hcomb j, hO i j]; simp [Ne.symm hji]
    · conv_rhs => rw [← hφQ]
      simp_rw [hpd, Finset.mul_sum]; rw [Finset.sum_comm, map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      rw [map_mul, show φ U (X i) = ∑ k, C (conjOrthoMat β U i k) * X k from
        MvPolynomial.aeval_X _ i, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinv : ∀ R, (∀ U, φ U R = R) → IsConjInv β d R := fun R hR U H ↦ by
    have he := eval_aeval_conjOrthoMat β U R (dysonOrthoEquiv β d H)
    rw [(dysonOrthoEquiv β d).symm_apply_apply] at he; rw [← he, hR U]
  exact ⟨hinv _ fun U ↦ (hmain U).1, hinv _ fun U ↦ (hmain U).2.1, hinv _ fun U ↦ (hmain U).2.2⟩

private lemma integral_eval_dunklGaussWeight_zero_eq_weyl (β : DysonIndex) (d : ℕ)
    (R : MvPolynomial (Fin (β.realDimHerm d)) ℝ) (hR : IsConjInv β d R) :
    ∫ x : Fin (β.realDimHerm d) → ℝ, eval x R * dunklGaussWeight (β.realDimHerm d) 0 x =
      (orthoJacobian β d * dysonFlagUnitRatio β d) *
        ∫ r : Fin d → ℝ, eval r (dysonDiagRestrict β d R) * dunklGaussWeight d (β : ℕ) r := by
  let D := β.realDimHerm d
  have hw0 : ∀ x : Fin D → ℝ,
      dunklGaussWeight D 0 x = Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin D, x i ^ 2) :=
    fun x ↦ by simp [MvPolynomial.dunklGaussWeight_def]
  have hweyl := integral_dysonHerm_of_conjInvariant β d
    (fun H ↦ ((eval (dysonOrthoEquiv β d H) R *
      dunklGaussWeight D 0 (dysonOrthoEquiv β d H) : ℝ) : ℂ))
    (fun r ↦ ((eval r (dysonDiagRestrict β d R) *
      Real.exp (-(1 / 2 : ℝ) * ∑ n : Fin d, r n ^ 2) : ℝ) : ℂ))
    (((integrable_dysonOrthoEquiv_iff β d _).mpr
      (MvPolynomial.integrable_eval_mul_dunklGaussWeight D 0 R)).ofReal)
    (fun U H ↦ by
      congr 1; rw [hR U H, hw0, hw0,
        show ∑ i : Fin D, dysonOrthoEquiv β d (dysonConjLinearEquiv β d U H) i ^ 2 =
          ∑ i : Fin D, dysonOrthoEquiv β d H i ^ 2 by
          simp_rw [sq]; rw [← dysonTraceInner_eq_dot_dysonOrthoEquiv, dysonTraceInner_conj,
            dysonTraceInner_eq_dot_dysonOrthoEquiv]])
    (fun r H hHr ↦ by
      have hH : H = dysonDiagHerm β r := by ext a b; rw [hHr, dysonDiagHerm_coe]
      subst hH; congr 1; rw [eval_dysonDiagRestrict, hw0,
        show ∑ i : Fin D, dysonOrthoEquiv β d (dysonDiagHerm β r) i ^ 2 = ∑ n : Fin d, r n ^ 2 by
          simp_rw [sq]; rw [← dysonTraceInner_eq_dot_dysonOrthoEquiv,
            dysonTraceInner_diag β r r _ _ rfl rfl]])
  have hreal : ∫ H : DysonHermMatrix β d, eval (dysonOrthoEquiv β d H) R *
        dunklGaussWeight D 0 (dysonOrthoEquiv β d H) ∂(dysonHermVolume β d) =
      dysonFlagUnitRatio β d *
        ∫ r : Fin d → ℝ, eval r (dysonDiagRestrict β d R) * dunklGaussWeight d (β : ℕ) r := by
    have hR' : (∫ r : Fin d → ℝ,
        ((eval r (dysonDiagRestrict β d R) * Real.exp (-(1 / 2 : ℝ) * ∑ n : Fin d, r n ^ 2) : ℝ) :
          ℂ) *
          ((∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |r n - r m| ^ ((β : ℕ) : ℝ) : ℝ) : ℂ)) =
        ((∫ r : Fin d → ℝ,
          eval r (dysonDiagRestrict β d R) * dunklGaussWeight d (β : ℕ) r : ℝ) : ℂ) := by
      rw [show ((∫ r : Fin d → ℝ, eval r (dysonDiagRestrict β d R) *
            dunklGaussWeight d (β : ℕ) r : ℝ) : ℂ) =
          ∫ r : Fin d → ℝ,
            ((eval r (dysonDiagRestrict β d R) * dunklGaussWeight d (β : ℕ) r : ℝ) : ℂ)
        from (integral_ofReal (𝕜 := ℂ)).symm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_); dsimp only
      rw [← Complex.ofReal_mul, MvPolynomial.dunklGaussWeight_def]; congr 1
      simp_rw [Real.rpow_natCast]; ring
    have hL : (∫ H : DysonHermMatrix β d, ((eval (dysonOrthoEquiv β d H) R *
        dunklGaussWeight D 0 (dysonOrthoEquiv β d H) : ℝ) : ℂ) ∂(dysonHermVolume β d)) =
        ((∫ H : DysonHermMatrix β d, eval (dysonOrthoEquiv β d H) R *
          dunklGaussWeight D 0 (dysonOrthoEquiv β d H) ∂(dysonHermVolume β d) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hL, hR', ← Complex.ofReal_mul] at hweyl; exact Complex.ofReal_injective hweyl
  rw [integral_dysonOrthoEquiv_eq β d (fun x ↦ eval x R * dunklGaussWeight D 0 x)] at hreal
  rw [← mul_inv_cancel_left₀ (orthoJacobian_pos β d).ne' (∫ x : Fin D → ℝ, _), hreal, mul_assoc]

private lemma dense_injective_fin (d : ℕ) : Dense {r : Fin d → ℝ | Function.Injective r} := by
  rw [Metric.dense_iff]; intro r ε hε
  let bad : Finset ℝ := (Finset.univ.product Finset.univ).image fun p : Fin d × Fin d ↦
    (r p.2 - r p.1) / ((p.1.1 : ℝ) - (p.2.1 : ℝ))
  let M : ℝ := max 1 (d : ℝ); have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨t, ht_mem, ht_nb⟩ := ((Set.Ioo_infinite (div_pos hε (by positivity : 0 < 2 * M))).sdiff
    bad.finite_toSet).nonempty
  refine ⟨fun n : Fin d ↦ r n + t * (n.1 : ℝ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro n
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht_mem.1,
      abs_of_nonneg (Nat.cast_nonneg n.1)]
    have h1 := mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.mpr n.isLt.le) (le_max_right 1 _))
      ht_mem.1.le
    have h2 : t * M < ε / 2 := (lt_div_iff₀ hM).mp (by rw [div_div]; exact ht_mem.2)
    linarith
  · intro i j hij; by_contra hne
    have hdiff : ((i.1 : ℝ) - (j.1 : ℝ)) ≠ 0 := fun h0 ↦
      hne (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))
    exact ht_nb (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (eq_div_iff hdiff |>.mpr (by linarith)).symm⟩))

/-- The diagonal restriction of the Euclidean matrix Laplacian applied to `dysonInvariantLift`
equals the Dunkl Laplacian $\Delta_{\beta/2}$ on symmetric polynomials. -/
theorem dysonDiagRestrict_dunklLaplacian_zero (β : DysonIndex) (d : ℕ)
    {g : MvPolynomial (Fin d) ℝ} (hg : g.IsSymmetric) :
    dysonDiagRestrict β d (dunklLaplacian (β.realDimHerm d) 0 (dysonInvariantLift β d g hg)) =
      dunklLaplacian d ((β : ℝ) / 2) g := by
  let D := β.realDimHerm d; let Qg := dysonInvariantLift β d g hg
  have hQg := eval_dysonInvariantLift_conj β d g hg
  have hlap_inv := (ortho_conj_ops_invariant β Qg Qg hQg hQg).1
  let diff := dysonDiagRestrict β d (dunklLaplacian D 0 Qg) - dunklLaplacian d ((β : ℝ) / 2) g
  have hdiff_sym : diff.IsSymmetric :=
    (isSymmetric_dysonDiagRestrict β d hlap_inv).sub
      (MvPolynomial.dunklLaplacian_isSymmetric _ _ hg)
  let Pf := dysonInvariantLift β d diff hdiff_sym
  have hPf := eval_dysonInvariantLift_conj β d diff hdiff_sym
  have hint_prod : ∀ f₁ f₂ : MvPolynomial (Fin D) ℝ,
      Integrable (fun x : Fin D → ℝ ↦ eval x f₁ * eval x f₂ * dunklGaussWeight D 0 x) :=
    fun f₁ f₂ ↦ by
      simpa only [map_mul] using MvPolynomial.integrable_eval_mul_dunklGaussWeight D 0 (f₁ * f₂)
  have hibp : ∫ x : Fin D → ℝ,
      (∑ i : Fin D, eval x (pderiv i Pf) * eval x (pderiv i Qg)) * dunklGaussWeight D 0 x =
      ∫ x : Fin D → ℝ, eval x Pf *
        eval x ((∑ i : Fin D, X i * pderiv i Qg) - dunklLaplacian D 0 Qg) *
        dunklGaussWeight D 0 x := by
    rw [show ∫ x, (∑ i : Fin D, eval x (pderiv i Pf) * eval x (pderiv i Qg)) *
            dunklGaussWeight D 0 x =
          ∑ i : Fin D, ∫ x, eval x (pderiv i Pf) * eval x (pderiv i Qg) *
            dunklGaussWeight D 0 x by
        rw [← integral_finsetSum _ fun i _ ↦ hint_prod _ _]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Finset.sum_mul]),
      show ∫ x, eval x Pf * eval x ((∑ i : Fin D, X i * pderiv i Qg) - dunklLaplacian D 0 Qg) *
            dunklGaussWeight D 0 x =
          ∑ i : Fin D, ∫ x, eval x Pf * eval x (X i * pderiv i Qg - pderiv i (pderiv i Qg)) *
            dunklGaussWeight D 0 x by
        rw [← integral_finsetSum _ fun i _ ↦ hint_prod _ _]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; simp only [MvPolynomial.dunklLaplacian_apply, dunklOp_zero_eq_pderiv,
            map_sub, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul])]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [dunklOp_zero_eq_pderiv] using
        MvPolynomial.integral_dunklOp_mul_dunklGaussWeight D 0 i Pf (pderiv i Qg)
  have hL_weyl := integral_eval_dunklGaussWeight_zero_eq_weyl β d
    (∑ i : Fin D, pderiv i Pf * pderiv i Qg) (ortho_conj_ops_invariant β Pf Qg hPf hQg).2.1
  have hR_weyl := integral_eval_dunklGaussWeight_zero_eq_weyl β d
    (Pf * ((∑ i : Fin D, X i * pderiv i Qg) - dunklLaplacian D 0 Qg)) (fun U H ↦ by
      simp only [map_mul, map_sub]
      rw [hPf U H, hlap_inv U H, (ortho_conj_ops_invariant β Pf Qg hPf hQg).2.2 U H])
  rw [show dysonDiagRestrict β d (∑ i : Fin D, pderiv i Pf * pderiv i Qg) =
        ∑ n : Fin d, pderiv n diff * pderiv n g from MvPolynomial.funext fun r ↦ by
      rw [eval_dysonDiagRestrict, map_sum, map_sum]; simp only [map_mul]; dsimp only [Pf, Qg]
      simp_rw [grad_diag_dysonInvariantLift β diff hdiff_sym r,
        grad_diag_dysonInvariantLift β g hg r]
      exact sum_diagBasisVec_dot β _ _] at hL_weyl
  rw [map_mul, map_sub, dysonDiagRestrict_dysonInvariantLift,
    show dysonDiagRestrict β d (∑ i : Fin D, X i * pderiv i Qg) = ∑ n : Fin d, X n * pderiv n g from
      MvPolynomial.funext fun r ↦ by
        rw [eval_dysonDiagRestrict, map_sum, map_sum]; simp only [map_mul, MvPolynomial.eval_X]
        dsimp only [Qg]; simp_rw [dysonOrthoEquiv_dysonDiagHerm,
          grad_diag_dysonInvariantLift β g hg r]
        exact sum_diagBasisVec_dot β _ _] at hR_weyl
  simp only [map_sum, map_mul] at hL_weyl; simp only [map_mul] at hR_weyl
  rw [hL_weyl, hR_weyl] at hibp
  have heq_int := mul_left_cancel₀ (mul_pos (orthoJacobian_pos β d)
    (dysonFlagUnitRatio_pos β d)).ne' hibp
  rw [MvPolynomial.integral_pderiv_mul_pderiv_dunklGaussWeight d (β : ℕ) hdiff_sym hg] at heq_int
  have hsq0 : ∫ r : Fin d → ℝ, (eval r diff) ^ 2 * dunklGaussWeight d (β : ℕ) r = 0 := by
    have hsub := sub_eq_zero.mpr heq_int
    have hint : ∀ q : MvPolynomial (Fin d) ℝ, Integrable (fun r : Fin d → ℝ ↦
        eval r diff * eval r q * dunklGaussWeight d (β : ℕ) r) := fun q ↦ by
      simpa only [map_mul] using MvPolynomial.integrable_eval_mul_dunklGaussWeight d (β : ℕ)
        (diff * q)
    rw [← integral_sub (hint _) (hint _)] at hsub
    refine (integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)).symm.trans hsub
    simp only [diff, map_sub]; ring
  have hcont_w : Continuous fun r : Fin d → ℝ ↦ dunklGaussWeight d (β : ℕ) r := by
    simp_rw [MvPolynomial.dunklGaussWeight_def]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_sum_finset Finset.univ _ fun i _ ↦ (continuous_apply i).pow 2))).mul
      (continuous_prod_finset Finset.univ _ fun i _ ↦ continuous_prod_finset (Finset.Ioi i) _
        fun j _ ↦ (continuous_abs.comp ((continuous_apply i).sub (continuous_apply j))).pow (β : ℕ))
  have hall0 := congrFun (Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (fun r ↦ mul_nonneg (sq_nonneg _)
      (MvPolynomial.dunklGaussWeight_nonneg d (β : ℕ) r))
      (by simpa only [sq, map_mul] using
        MvPolynomial.integrable_eval_mul_dunklGaussWeight d (β : ℕ) (diff * diff))).mp hsq0)
    (((continuous_eval_poly diff).pow 2).mul hcont_w) continuous_const)
  exact sub_eq_zero.mp (MvPolynomial.funext fun r ↦ by
    rw [map_zero]
    refine (isClosed_eq (continuous_eval_poly diff) continuous_const).closure_subset_iff.mpr
      (fun s hs ↦ ?_) (dense_injective_fin d r)
    have hw_pos : 0 < dunklGaussWeight d (β : ℕ) s := by
      rw [MvPolynomial.dunklGaussWeight_def]
      exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        pow_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hs h))) _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall0 s)).resolve_right hw_pos.ne'))

/-- The Euclidean Gaussian inner product on conjugation-invariant matrix lifts agrees with the
Dunkl--Gaussian inner product at parameter $\beta$ on symmetric polynomials. -/
theorem dunklGaussInner_zero_dysonInvariantLift (β : DysonIndex) (d : ℕ)
    {f g : MvPolynomial (Fin d) ℝ} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    dunklGaussInner (β.realDimHerm d) 0
        (dysonInvariantLift β d f hf) (dysonInvariantLift β d g hg) =
      dunklGaussInner d (β : ℕ) f g := by
  let D := β.realDimHerm d
  have hsym_pow : ∀ (k : ℕ) (h : MvPolynomial (Fin d) ℝ), h.IsSymmetric →
      (((dunklLaplacian d ((β : ℝ) / 2)) ^ k) h).IsSymmetric := fun k ↦ by
    induction k with
    | zero => intro h hh; simpa using hh
    | succ k ih => intro h hh; rw [pow_succ, mul_apply_eq_comp]
                   exact ih _ (MvPolynomial.dunklLaplacian_isSymmetric _ _ hh)
  have hlap_pow : ∀ (k : ℕ) (h : MvPolynomial (Fin d) ℝ) (hh : h.IsSymmetric),
      ((dunklLaplacian D 0) ^ k) (dysonInvariantLift β d h hh) =
        dysonInvariantLift β d (((dunklLaplacian d ((β : ℝ) / 2)) ^ k) h) (hsym_pow k h hh) :=
    fun k ↦ by
    induction k with
    | zero => intro h hh; simp
    | succ k ih =>
      intro h hh; rw [pow_succ, mul_apply_eq_comp,
        show dunklLaplacian D 0 (dysonInvariantLift β d h hh) = dysonInvariantLift β d
          (dunklLaplacian d ((β : ℝ) / 2) h) (MvPolynomial.dunklLaplacian_isSymmetric _ _ hh) by
          rw [← dysonInvariantLift_dysonDiagRestrict β d (ortho_conj_ops_invariant β _ _
            (eval_dysonInvariantLift_conj β d h hh) (eval_dysonInvariantLift_conj β d h hh)).1]
          congr 1; exact dysonDiagRestrict_dunklLaplacian_zero β d hh, ih]; simp [pow_succ]
  have hheat : ∀ (h : MvPolynomial (Fin d) ℝ) (hh : h.IsSymmetric),
      dunklHeat D 0 (-(1 / 2 : ℝ)) (dysonInvariantLift β d h hh) =
        dysonInvariantLift β d (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) h)
          (MvPolynomial.dunklHeat_isSymmetric _ _ _ hh) := fun h hh ↦ by
    let N := (dysonInvariantLift β d h hh).totalDegree / 2 + h.totalDegree / 2 + 1
    rw [MvPolynomial.dunklHeat_eq_sum_of_gt D 0 _ _ (N := N) (by omega)]
    refine eq_of_conjInvariant_dysonDiagRestrict_eq β d
      (fun U H ↦ by
        simp only [map_sum, eval_smul_real]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hlap_pow k h hh, eval_dysonInvariantLift_conj])
      (eval_dysonInvariantLift_conj β d _ _) (MvPolynomial.funext fun r ↦ by
        rw [eval_dysonDiagRestrict, eval_dysonDiagRestrict, eval_dysonInvariantLift_diag,
          MvPolynomial.dunklHeat_eq_sum_of_gt d _ _ _ (N := N) (by omega), map_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [eval_smul_real, eval_smul_real, hlap_pow k h hh, eval_dysonInvariantLift_diag])
  have hconst : dunklGaussConst D 0 =
      (orthoJacobian β d * dysonFlagUnitRatio β d) * dunklGaussConst d (β : ℕ) := by
    rw [MvPolynomial.dunklGaussConst_def, MvPolynomial.dunklGaussConst_def]
    simpa only [map_one, one_mul] using
      integral_eval_dunklGaussWeight_zero_eq_weyl β d 1 (fun _ _ ↦ by simp)
  rw [MvPolynomial.dunklGaussInner_def, MvPolynomial.dunklGaussInner_def,
    show ((0 : ℕ) : ℝ) / 2 = 0 by norm_num, hheat f hf, hheat g hg, hconst]
  have hnum := integral_eval_dunklGaussWeight_zero_eq_weyl β d
    (dysonInvariantLift β d (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) f)
      (MvPolynomial.dunklHeat_isSymmetric _ _ _ hf) *
      dysonInvariantLift β d (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) g)
        (MvPolynomial.dunklHeat_isSymmetric _ _ _ hg))
    (fun U H ↦ by simp only [map_mul, eval_dysonInvariantLift_conj])
  simp only [map_mul, dysonDiagRestrict_dysonInvariantLift] at hnum
  rw [hnum, mul_inv, mul_comm (orthoJacobian β d * dysonFlagUnitRatio β d)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ (mul_pos (orthoJacobian_pos β d) (dysonFlagUnitRatio_pos β d)).ne']

end PaperLib.ProbabilityTheory
