module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Positive-Definite Hermitian Cone, Block Schur Decomposition, and Matrix Gamma Function

This module develops the measure-theoretic geometry of the cone $\mathrm{Herm}_n^+(\mathbb{C})$
of positive definite $n \times n$ complex Hermitian matrices equipped with the coordinate Lebesgue
measure `TauCeti.hermitianLebesgue n`.

## Main declarations

* `SiegelEisenstein.hermPosDefSet`, `SiegelEisenstein.isOpen_hermPosDefSet`,
  `SiegelEisenstein.measurableSet_hermPosDefSet`, `SiegelEisenstein.hasNegEigenvalue`:
  the open convex positive-definite cone and negative-eigenvalue locus in
  `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)`.
* `SiegelEisenstein.hermBlockEquiv`, `SiegelEisenstein.measurePreserving_hermBlockEquiv`,
  `SiegelEisenstein.hermBlock_posDef_iff`, `SiegelEisenstein.hermBlock_det`:
  the measure-preserving block Schur decomposition
  $\mathrm{Herm}_{n+1}(\mathbb{C}) \simeq \mathrm{Herm}_n(\mathbb{C}) \times \mathbb{C}^n \times
  \mathbb{R}$.
* `SiegelEisenstein.hermitianGamma`, `SiegelEisenstein.hermitianGamma_succ`,
  `SiegelEisenstein.hermitianGamma_nat_eq`:
  the Hermitian matrix Gamma function
  $\Gamma_n(s) = \pi^{n(n-1)/2} \prod_{j=0}^{n-1} \Gamma(s - j)$.
* `SiegelEisenstein.hermDiagCongr`, `SiegelEisenstein.det_hermDiagCongr`,
  `SiegelEisenstein.map_hermDiagCongr_hermitianLebesgue`,
  `SiegelEisenstein.setIntegral_hermitianLebesgue_hermDiagCongr`:
  congruence transformation of `TauCeti.hermitianLebesgue n` by real diagonal matrices.

## Source correspondence

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269–302; G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal RealInnerProductSpace

namespace SiegelEisenstein

/-! ### 1. Positive-definite Hermitian cone and eigenvalue characterizations -/

section HermitianCone

/-- Every element of `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)` is Hermitian. -/
theorem isHermitian_coe {n : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    (A : Matrix (Fin n) (Fin n) ℂ).IsHermitian :=
  selfAdjoint.mem_iff.mp A.2

/-- The open cone $\mathrm{Herm}_n^+(\mathbb{C})$ of positive definite $n \times n$ complex
Hermitian matrices inside `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)`. -/
def hermPosDefSet (n : ℕ) :
    Set (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :=
  {Y | (Y : Matrix (Fin n) (Fin n) ℂ).PosDef}

/-- Defining predicate for membership in `SiegelEisenstein.hermPosDefSet`. -/
@[simp, grind =]
theorem mem_hermPosDefSet_iff {n : ℕ}
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} :
    Y ∈ hermPosDefSet n ↔ (Y : Matrix (Fin n) (Fin n) ℂ).PosDef :=
  Iff.rfl

/-- Every Hermitian matrix has a real trace when multiplied by another Hermitian matrix. -/
theorem herm_trace_mul_im {n : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)).trace.im = 0 := by
  have hconj :
      conj ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)).trace =
        ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (isHermitian_coe A).eq, (isHermitian_coe B).eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Trace of a product of Hermitian matrices equals their real Frobenius inner product. -/
theorem herm_trace_mul_eq_inner {n : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)).trace =
      (⟪B, A⟫ : ℂ) :=
  Complex.ext (selfAdjoint.inner_eq_re_trace_mul B A).symm (by
    rw [Complex.ofReal_im]
    exact herm_trace_mul_im A B)

/-- Every Hermitian matrix has zero imaginary determinant part. -/
theorem herm_det_im {n : ℕ}
    (Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    (Y : Matrix (Fin n) (Fin n) ℂ).det.im = 0 := by
  have hconj : conj (Y : Matrix (Fin n) (Fin n) ℂ).det =
      (Y : Matrix (Fin n) (Fin n) ℂ).det := by
    rw [← Complex.star_def, ← Matrix.det_conjTranspose, (isHermitian_coe Y).eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Every positive definite Hermitian matrix has strictly positive real determinant. -/
theorem herm_posDef_det_re_pos {n : ℕ}
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) :
    0 < (Y : Matrix (Fin n) (Fin n) ℂ).det.re := by
  have hPos : (Y : Matrix (Fin n) (Fin n) ℂ).PosDef := hY
  exact (Complex.lt_def.mp hPos.det_pos).1

/-- The cone `hermPosDefSet n` is open in `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)`. -/
theorem isOpen_hermPosDefSet (n : ℕ) : IsOpen (hermPosDefSet n) := by
  have hsub : IsOpen {A : Matrix (Fin n) (Fin n) ℂ |
      ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re} :=
    TauCeti.isOpen_setOfPred_re_dotProduct_pos
  have hcont : Continuous
      (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (Y : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j
  have heq : hermPosDefSet n =
      (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (Y : Matrix (Fin n) (Fin n) ℂ)) ⁻¹'
      {A : Matrix (Fin n) (Fin n) ℂ | ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re} := by
    ext Y
    simp only [mem_hermPosDefSet_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hH := isHermitian_coe Y
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · intro ⟨_, h⟩ x hx
      exact (Complex.lt_def.mp (h hx)).1
    · intro h
      refine ⟨hH, fun x hx ↦ Complex.lt_def.mpr ⟨h x hx, ?_⟩⟩
      exact (hH.im_star_dotProduct_mulVec_self x).symm
  rw [heq]
  exact hsub.preimage hcont

/-- The cone `hermPosDefSet n` is measurable. -/
theorem measurableSet_hermPosDefSet (n : ℕ) : MeasurableSet (hermPosDefSet n) :=
  (isOpen_hermPosDefSet n).measurableSet

/-- Predicate that a Hermitian matrix has at least one negative Rayleigh quotient (equivalently
at least one strictly negative eigenvalue). -/
def hasNegEigenvalue (n : ℕ)
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∃ v : Fin n → ℂ, (star v ⬝ᵥ (β : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).re < 0

/-- Defining equivalence for `SiegelEisenstein.hasNegEigenvalue`. -/
theorem hasNegEigenvalue_def (n : ℕ)
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    hasNegEigenvalue n β ↔
      ∃ v : Fin n → ℂ, (star v ⬝ᵥ (β : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).re < 0 :=
  Iff.rfl

/-- A Hermitian matrix fails to be positive semidefinite if and only if it has a negative
eigenvalue. -/
theorem not_posSemidef_iff_hasNegEigenvalue {n : ℕ}
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ¬ (β : Matrix (Fin n) (Fin n) ℂ).PosSemidef ↔ hasNegEigenvalue n β := by
  have hH := isHermitian_coe β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [hH, true_and, not_forall, hasNegEigenvalue_def]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have him : (star v ⬝ᵥ (β : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).im = 0 :=
      hH.im_star_dotProduct_mulVec_self v
    rw [Complex.le_def, not_and_or] at hv
    rcases hv with hre | him'
    · exact lt_of_not_ge hre
    · exact absurd him.symm him'
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [Complex.le_def]
    intro ⟨hre, _⟩
    simp only [Complex.zero_re] at hre
    linarith

/-- Equivalence between `hasNegEigenvalue` and existence of a strictly negative eigenvalue in the
spectral decomposition. -/
theorem hasNegEigenvalue_iff_exists_eigenvalue_neg {n : ℕ}
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    hasNegEigenvalue n β ↔ ∃ i : Fin n, (isHermitian_coe β).eigenvalues i < 0 := by
  have hH := isHermitian_coe β
  rw [← not_posSemidef_iff_hasNegEigenvalue β, hH.posSemidef_iff_eigenvalues_nonneg]
  simp [Pi.le_def]

/-- The locus of Hermitian matrices with a negative eigenvalue is open. -/
theorem isOpen_hasNegEigenvalue (n : ℕ) :
    IsOpen {β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) | hasNegEigenvalue n β} := by
  have heq :
      {β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) | hasNegEigenvalue n β} =
        ⋃ v : Fin n → ℂ,
          {β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) |
            (star v ⬝ᵥ (β : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).re < 0} := by
    ext β; simp [hasNegEigenvalue_def]
  rw [heq]
  refine isOpen_iUnion fun v ↦ ?_
  have hcont : Continuous
      (fun β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (star v ⬝ᵥ (β : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).re) := by
    let Vmat : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec v (star v)
    have hVherm : Vmat ∈ selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
      selfAdjoint.mem_iff.mpr (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    let V : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := ⟨Vmat, hVherm⟩
    have heq' : (fun β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (star v ⬝ᵥ (β : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).re) = fun β ↦ ⟪β, V⟫ := by
      ext β
      rw [selfAdjoint.inner_eq_re_trace_mul]
      congr 1
      simp only [V, Vmat, _root_.dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq']
    exact continuous_id.inner continuous_const
  exact isOpen_Iio.preimage hcont

end HermitianCone

/-! ### 2. Block Schur decomposition -/

section BlockSchur

private def blockMatrixOf {n : ℕ}
    (Y₀ : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (y : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases y (fun j₀ ↦ star (w j₀)) j)
      (fun i₀ ↦ Fin.lastCases (w i₀) (fun j₀ ↦ Y₀ i₀ j₀) j)
      i

private lemma blockMatrixOf_castSucc_castSucc {n : ℕ}
    (Y₀ : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (y : ℂ) (i j : Fin n) :
    blockMatrixOf Y₀ w y i.castSucc j.castSucc = Y₀ i j := by
  simp [blockMatrixOf]

private lemma blockMatrixOf_castSucc_last {n : ℕ}
    (Y₀ : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (y : ℂ) (i : Fin n) :
    blockMatrixOf Y₀ w y i.castSucc (Fin.last n) = w i := by
  simp [blockMatrixOf]

private lemma blockMatrixOf_last_castSucc {n : ℕ}
    (Y₀ : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (y : ℂ) (j : Fin n) :
    blockMatrixOf Y₀ w y (Fin.last n) j.castSucc = star (w j) := by
  simp [blockMatrixOf]

private lemma blockMatrixOf_last_last {n : ℕ}
    (Y₀ : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (y : ℂ) :
    blockMatrixOf Y₀ w y (Fin.last n) (Fin.last n) = y := by
  simp [blockMatrixOf]

private lemma blockMatrixOf_isHermitian {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (w : Fin n → ℂ) (y : ℝ) :
    (blockMatrixOf (Y₀ : Matrix (Fin n) (Fin n) ℂ) w (y : ℂ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp [blockMatrixOf]
  · simp [blockMatrixOf]
  · simp [blockMatrixOf]
  · simp only [blockMatrixOf_castSucc_castSucc]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i₀ j₀) (isHermitian_coe Y₀).eq

private lemma blockMatrixOf_fromBlocks {n : ℕ}
    (Y₀ : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (y : ℂ) :
    (blockMatrixOf Y₀ w y).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks Y₀
        (Matrix.of fun i (_ : Fin 1) ↦ w i)
        (Matrix.of fun (_ : Fin 1) j ↦ star (w j))
        (Matrix.of fun (_ _ : Fin 1) ↦ y) := by
  ext a b
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
  rcases a with i₀ | i₁ <;> rcases b with j₀ | j₁
  · change blockMatrixOf Y₀ w y (finSumFinEquiv (Sum.inl i₀)) (finSumFinEquiv (Sum.inl j₀)) =
      Y₀ i₀ j₀
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
    exact blockMatrixOf_castSucc_castSucc Y₀ w y i₀ j₀
  · change blockMatrixOf Y₀ w y (finSumFinEquiv (Sum.inl i₀)) (finSumFinEquiv (Sum.inr j₁)) =
      w i₀
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.eq_zero j₁, hlast]
    exact blockMatrixOf_castSucc_last Y₀ w y i₀
  · change blockMatrixOf Y₀ w y (finSumFinEquiv (Sum.inr i₁)) (finSumFinEquiv (Sum.inl j₀)) =
      star (w j₀)
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.eq_zero i₁, hlast]
    exact blockMatrixOf_last_castSucc Y₀ w y j₀
  · change blockMatrixOf Y₀ w y (finSumFinEquiv (Sum.inr i₁)) (finSumFinEquiv (Sum.inr j₁)) = y
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.eq_zero i₁, Fin.eq_zero j₁,
      hlast]
    exact blockMatrixOf_last_last Y₀ w y

/-- Continuous linear equivalence decomposing an `(n + 1) × (n + 1)` Hermitian matrix into its
leading `n × n` block, off-diagonal vector `w : Fin n → ℂ`, and bottom-right real entry `y`. -/
def hermBlockEquiv (n : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) × (Fin n → ℂ) × ℝ where
  toFun Y :=
    (⟨Matrix.of fun i j ↦ (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc,
        selfAdjoint.mem_iff.mpr (by
          ext i j
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M i.castSucc j.castSucc)
              (isHermitian_coe Y).eq)⟩,
      fun i ↦ (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n),
      ((Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) (Fin.last n)).re)
  invFun p :=
    ⟨blockMatrixOf (p.1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 (p.2.2 : ℂ),
      selfAdjoint.mem_iff.mpr (blockMatrixOf_isHermitian p.1 p.2.1 p.2.2)⟩
  map_add' Y₁ Y₂ := by
    ext <;> simp
  map_smul' c Y := by
    ext <;> simp
  left_inv Y := by
    apply Subtype.ext
    ext i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [blockMatrixOf_last_last]
      exact Complex.ext rfl (selfAdjoint.im_coe_apply_self Y (Fin.last n)).symm
    · simp only [blockMatrixOf_last_castSucc]
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦
          M (Fin.last n) j₀.castSucc) (isHermitian_coe Y).eq
    · simp [blockMatrixOf_castSucc_last]
    · simp [blockMatrixOf_castSucc_castSucc]
  right_inv p := by
    rcases p with ⟨Y₀, w, y⟩
    ext
    · simp [blockMatrixOf_castSucc_castSucc]
    · simp [blockMatrixOf_castSucc_last]
    · simp [blockMatrixOf_last_last]
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
      exact selfAdjoint.continuous_coe_apply_complex i.castSucc j.castSucc
    · exact continuous_pi fun i ↦ selfAdjoint.continuous_coe_apply_complex i.castSucc (Fin.last n)
    · exact Complex.continuous_re.comp
        (selfAdjoint.continuous_coe_apply_complex (Fin.last n) (Fin.last n))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [blockMatrixOf_last_last]
      exact Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
    · simp only [blockMatrixOf_last_castSucc]
      exact continuous_star.comp ((continuous_apply j₀).comp (continuous_fst.comp continuous_snd))
    · simp only [blockMatrixOf_castSucc_last]
      exact (continuous_apply i₀).comp (continuous_fst.comp continuous_snd)
    · simp only [blockMatrixOf_castSucc_castSucc]
      exact (selfAdjoint.continuous_coe_apply_complex i₀ j₀).comp continuous_fst

@[simp, grind =]
theorem hermBlockEquiv_apply_fst (n : ℕ)
    (Y : selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (i j : Fin n) :
    ((hermBlockEquiv n Y).1 : Matrix (Fin n) (Fin n) ℂ) i j =
      (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc := by
  rw [hermBlockEquiv]; rfl

@[simp, grind =]
theorem hermBlockEquiv_apply_snd_fst (n : ℕ)
    (Y : selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (i : Fin n) :
    (hermBlockEquiv n Y).2.1 i =
      (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n) := by
  rw [hermBlockEquiv]; rfl

@[simp, grind =]
theorem hermBlockEquiv_apply_snd_snd (n : ℕ)
    (Y : selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    (hermBlockEquiv n Y).2.2 =
      ((Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) (Fin.last n)).re := by
  rw [hermBlockEquiv]; rfl

@[simp, grind =]
theorem hermBlockEquiv_symm_castSucc_castSucc {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (w : Fin n → ℂ) (y : ℝ) (i j : Fin n) :
    ((hermBlockEquiv n).symm (Y₀, w, y) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc =
      (Y₀ : Matrix (Fin n) (Fin n) ℂ) i j := by
  rw [hermBlockEquiv]; exact blockMatrixOf_castSucc_castSucc _ _ _ i j

@[simp, grind =]
theorem hermBlockEquiv_symm_castSucc_last {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (w : Fin n → ℂ) (y : ℝ) (i : Fin n) :
    ((hermBlockEquiv n).symm (Y₀, w, y) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n) = w i := by
  rw [hermBlockEquiv]; exact blockMatrixOf_castSucc_last _ _ _ i

@[simp, grind =]
theorem hermBlockEquiv_symm_last_castSucc {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (w : Fin n → ℂ) (y : ℝ) (j : Fin n) :
    ((hermBlockEquiv n).symm (Y₀, w, y) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) j.castSucc = star (w j) := by
  rw [hermBlockEquiv]; exact blockMatrixOf_last_castSucc _ _ _ j

@[simp, grind =]
theorem hermBlockEquiv_symm_last_last {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (w : Fin n → ℂ) (y : ℝ) :
    ((hermBlockEquiv n).symm (Y₀, w, y) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) (Fin.last n) = (y : ℂ) := by
  rw [hermBlockEquiv]; exact blockMatrixOf_last_last _ _ _

@[simp, grind =]
theorem hermBlockEquiv_symm_trace {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (w : Fin n → ℂ) (y : ℝ) :
    ((hermBlockEquiv n).symm (Y₀, w, y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).trace =
      (Y₀ : Matrix (Fin n) (Fin n) ℂ).trace + (y : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_castSucc,
    hermBlockEquiv_symm_last_last, hermBlockEquiv_symm_castSucc_castSucc]

/-- Schur complement determinant formula for a block Hermitian matrix with invertible leading
block. -/
theorem hermBlock_det {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hY₀ : (Y₀ : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (w : Fin n → ℂ) (y : ℝ) :
    ((hermBlockEquiv n).symm (Y₀, w, y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det =
      (Y₀ : Matrix (Fin n) (Fin n) ℂ).det *
        ((y : ℂ) - star w ⬝ᵥ (Y₀ : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ w) := by
  have hunit : IsUnit (Y₀ : Matrix (Fin n) (Fin n) ℂ) := hY₀.isUnit
  let : Invertible (Y₀ : Matrix (Fin n) (Fin n) ℂ) := hunit.invertible
  have hre : ((hermBlockEquiv n).symm (Y₀, w, y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det =
      (Matrix.fromBlocks (Y₀ : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.of fun i (_ : Fin 1) ↦ w i)
        (Matrix.of fun (_ : Fin 1) j ↦ star (w j))
        (Matrix.of fun (_ _ : Fin 1) ↦ (y : ℂ))).det := by
    have hcoe : ((hermBlockEquiv n).symm (Y₀, w, y) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        blockMatrixOf (Y₀ : Matrix (Fin n) (Fin n) ℂ) w (y : ℂ) := by
      rw [hermBlockEquiv]; rfl
    rw [hcoe, ← blockMatrixOf_fromBlocks (Y₀ : Matrix (Fin n) (Fin n) ℂ) w (y : ℂ)]
    exact (Matrix.det_reindex_self finSumFinEquiv.symm _).symm
  rw [hre, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, invOf_eq_nonsing_inv,
    _root_.dotProduct, Matrix.mulVec]
  congr 1
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  rfl

/-- Schur complement characterization of positive definiteness for block Hermitian matrices. -/
theorem hermBlock_posDef_iff {n : ℕ}
    (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (w : Fin n → ℂ) (y : ℝ) :
    ((hermBlockEquiv n).symm (Y₀, w, y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).PosDef ↔
      (Y₀ : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
        (star w ⬝ᵥ (Y₀ : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ w).re < y := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    ((hermBlockEquiv n).symm (Y₀, w, y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hM_herm : M.IsHermitian := isHermitian_coe ((hermBlockEquiv n).symm (Y₀, w, y))
  constructor
  · intro hM
    have hY₀ : (Y₀ : Matrix (Fin n) (Fin n) ℂ).PosDef := by
      have hsub := hM.submatrix (Fin.castSucc_injective n)
      have heq : M.submatrix Fin.castSucc Fin.castSucc = (Y₀ : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [M]
      rwa [heq] at hsub
    refine ⟨hY₀, ?_⟩
    have hdet : 0 < M.det := hM.det_pos
    rw [show M.det = (Y₀ : Matrix (Fin n) (Fin n) ℂ).det *
        ((y : ℂ) - star w ⬝ᵥ (Y₀ : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ w) from
      hermBlock_det Y₀ hY₀ w y] at hdet
    have hdetY₀ : 0 < (Y₀ : Matrix (Fin n) (Fin n) ℂ).det.re :=
      herm_posDef_det_re_pos (Y := Y₀) hY₀
    have himY₀ : (Y₀ : Matrix (Fin n) (Fin n) ℂ).det.im = 0 := herm_det_im Y₀
    have himw : (star w ⬝ᵥ (Y₀ : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ w).im = 0 :=
      hY₀.inv.isHermitian.im_star_dotProduct_mulVec_self w
    rw [Complex.lt_def] at hdet
    have hre : 0 < ((Y₀ : Matrix (Fin n) (Fin n) ℂ).det.re) *
        (y - (star w ⬝ᵥ (Y₀ : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ w).re) := by
      simpa [Complex.mul_re, himY₀, himw] using hdet.1
    have hdiff : 0 < y - (star w ⬝ᵥ (Y₀ : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ w).re :=
      pos_of_mul_pos_right hre hdetY₀.le
    linarith
  · rintro ⟨hY₀, hy⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun z hz ↦ ?_⟩
    let u : Fin n → ℂ := fun i ↦ z i.castSucc
    let c : ℂ := z (Fin.last n)
    let Ymat : Matrix (Fin n) (Fin n) ℂ := (Y₀ : Matrix (Fin n) (Fin n) ℂ)
    let s : Fin n → ℂ := u + c • (Ymat⁻¹ *ᵥ w)
    have hunit : IsUnit Ymat.det := (Matrix.isUnit_iff_isUnit_det Ymat).mp hY₀.isUnit
    have hYY : Ymat * Ymat⁻¹ = 1 := Matrix.mul_nonsing_inv Ymat hunit
    have hYY' : Ymat⁻¹ * Ymat = 1 := Matrix.nonsing_inv_mul Ymat hunit
    have hYinv_herm : Ymat⁻¹.IsHermitian := hY₀.inv.isHermitian
    have hquad : star z ⬝ᵥ M *ᵥ z =
        star s ⬝ᵥ Ymat *ᵥ s +
          ((Complex.normSq c : ℂ) *
            ((y : ℂ) - star w ⬝ᵥ Ymat⁻¹ *ᵥ w)) := by
      have hz_eq : z = Fin.snoc u c := by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [c]
        · simp [u]
      have hlhs : star z ⬝ᵥ M *ᵥ z =
          star u ⬝ᵥ Ymat *ᵥ u + c * (star u ⬝ᵥ w) + star c * (star w ⬝ᵥ u) +
            star c * c * (y : ℂ) := by
        rw [hz_eq]
        simp only [_root_.dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Pi.star_apply, M, hermBlockEquiv_symm_castSucc_castSucc,
          hermBlockEquiv_symm_castSucc_last, hermBlockEquiv_symm_last_castSucc,
          hermBlockEquiv_symm_last_last]
        simp only [mul_add, Finset.mul_sum, Ymat]
        rw [Finset.sum_add_distrib]
        simp only [mul_assoc]
        have hswap : ∑ x : Fin n, star (u x) * (w x * c) = ∑ x : Fin n, c * (star (u x) * w x) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hswap]
        ring
      have hterm1 : star s ⬝ᵥ Ymat *ᵥ s =
          star u ⬝ᵥ Ymat *ᵥ u + c * (star u ⬝ᵥ w) + star c * (star w ⬝ᵥ u) +
            star c * c * (star w ⬝ᵥ Ymat⁻¹ *ᵥ w) := by
        have hYmul : Ymat *ᵥ (Ymat⁻¹ *ᵥ w) = w := by
          rw [Matrix.mulVec_mulVec, hYY, Matrix.one_mulVec]
        have hstar : star (Ymat⁻¹ *ᵥ w) ⬝ᵥ Ymat *ᵥ u = star w ⬝ᵥ u := by
          calc star (Ymat⁻¹ *ᵥ w) ⬝ᵥ Ymat *ᵥ u
              = (star w ᵥ* (Ymat⁻¹)ᴴ) ⬝ᵥ (Ymat *ᵥ u) := by
                simp [Matrix.vecMul_conjTranspose]
            _ = (star w ᵥ* Ymat⁻¹) ⬝ᵥ (Ymat *ᵥ u) := by rw [hYinv_herm.eq]
            _ = star w ⬝ᵥ (Ymat⁻¹ *ᵥ (Ymat *ᵥ u)) :=
                (Matrix.dotProduct_mulVec (star w) Ymat⁻¹ (Ymat *ᵥ u)).symm
            _ = star w ⬝ᵥ u := by rw [Matrix.mulVec_mulVec, hYY', Matrix.one_mulVec]
        have hstar2 : star (Ymat⁻¹ *ᵥ w) ⬝ᵥ w = star w ⬝ᵥ Ymat⁻¹ *ᵥ w := by
          calc star (Ymat⁻¹ *ᵥ w) ⬝ᵥ w
              = (star w ᵥ* (Ymat⁻¹)ᴴ) ⬝ᵥ w := by
                simp [Matrix.vecMul_conjTranspose]
            _ = star w ⬝ᵥ (Ymat⁻¹ *ᵥ w) := by
                rw [hYinv_herm.eq]
                exact (Matrix.dotProduct_mulVec (star w) Ymat⁻¹ w).symm
        simp only [s, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          _root_.dotProduct_add, _root_.add_dotProduct, _root_.dotProduct_smul,
          _root_.smul_dotProduct, smul_eq_mul, hYmul, hstar2, hstar]
        ring
      have hnormSq : (Complex.normSq c : ℂ) = star c * c := by
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      rw [hlhs, hterm1, hnormSq]
      ring
    rw [hquad]
    have him1 : (star s ⬝ᵥ Ymat *ᵥ s).im = 0 := hY₀.isHermitian.im_star_dotProduct_mulVec_self s
    have himw : (star w ⬝ᵥ Ymat⁻¹ *ᵥ w).im = 0 := hYinv_herm.im_star_dotProduct_mulVec_self w
    have hre1 : 0 ≤ (star s ⬝ᵥ Ymat *ᵥ s).re := hY₀.posSemidef.re_dotProduct_nonneg s
    have hre2 : 0 ≤ Complex.normSq c * (y - (star w ⬝ᵥ Ymat⁻¹ *ᵥ w).re) :=
      mul_nonneg (Complex.normSq_nonneg c) (sub_pos.mpr hy).le
    have hpos : 0 < (star s ⬝ᵥ Ymat *ᵥ s).re +
        Complex.normSq c * (y - (star w ⬝ᵥ Ymat⁻¹ *ᵥ w).re) := by
      by_cases hc : c = 0
      · have hu : u ≠ 0 := by
          intro hu0
          apply hz
          ext k
          refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · exact hc
          · exact congrFun hu0 i
        have hs : s ≠ 0 := by simpa [s, hc] using hu
        have hspos : 0 < (star s ⬝ᵥ Ymat *ᵥ s).re := hY₀.re_dotProduct_pos hs
        simpa [hc] using hspos
      · have hcpos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
        have hpos2 : 0 < Complex.normSq c * (y - (star w ⬝ᵥ Ymat⁻¹ *ᵥ w).re) :=
          mul_pos hcpos (sub_pos.mpr hy)
        linarith
    rw [Complex.lt_def]
    refine ⟨?_, ?_⟩
    · simpa [Complex.add_re, Complex.mul_re, himw] using hpos
    · simp only [Complex.zero_im, Complex.add_im, him1, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im, himw, sub_zero, mul_zero, zero_mul,
        add_zero]

private lemma volume_preserving_sumPi (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (fun f : α ⊕ β → ℝ ↦ (f ∘ Sum.inl, f ∘ Sum.inr))
      (volume : Measure (α ⊕ β → ℝ))
      ((volume : Measure (α → ℝ)).prod (volume : Measure (β → ℝ))) := by
  let p : α ⊕ β → Prop := fun x ↦ x.isLeft = true
  let : DecidablePred p := fun x ↦ inferInstanceAs (Decidable (x.isLeft = true))
  let eL : {x : α ⊕ β // p x} ≃ α :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | .inl a, _ => a
      invFun := fun a ↦ ⟨.inl a, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp [p] at hx ⊢
      right_inv := fun _ ↦ rfl }
  let eR : {x : α ⊕ β // ¬ p x} ≃ β :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | .inr b, _ => b
      invFun := fun b ↦ ⟨.inr b, by simp [p]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp [p] at hx ⊢
      right_inv := fun _ ↦ rfl }
  have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : α ⊕ β ↦ ℝ) p
  have h2L := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : α ↦ ℝ) eL
  have h2R := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : β ↦ ℝ) eR
  have hprod := (h2L.prod h2R).comp h1
  have heq : (fun f : α ⊕ β → ℝ ↦ (f ∘ Sum.inl, f ∘ Sum.inr)) =
      ⇑((MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) eL).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : β ↦ ℝ) eR)) ∘
        ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ⊕ β ↦ ℝ) p) := by
    funext f
    refine Prod.ext (funext fun a ↦ ?_) (funext fun b ↦ ?_)
    · change f (Sum.inl a) =
        (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) eL (fun x ↦ f x.1)) a
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rfl
    · change f (Sum.inr b) =
        (MeasurableEquiv.piCongrLeft (fun _ : β ↦ ℝ) eR (fun x ↦ f x.1)) b
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rfl
  rw [heq]
  exact hprod

private lemma measurePreserving_complexToRealPi (n : ℕ) :
    MeasurePreserving (TauCeti.complexToRealPi (Fin n))
      (volume : Measure (Fin n → ℂ)) (volume : Measure (Fin n ⊕ Fin n → ℝ)) := by
  have h1 := TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin n)
  have h2 := PiLp.volume_preserving_ofLp (Fin n ⊕ Fin n)
  have hcomp : ⇑(TauCeti.complexToRealPi (Fin n)) =
      (@WithLp.ofLp 2 (Fin n ⊕ Fin n → ℝ)) ∘ ⇑(TauCeti.complexToRealEuclidean (Fin n)) := by
    ext z k
    exact (congrFun (TauCeti.ofLp_complexToRealEuclidean (Fin n) z) k).symm
  rw [hcomp]
  exact h2.comp h1

private def blockIndexEquiv (n : ℕ) :
    (Fin n × Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ Unit) ≃ Fin (n + 1) × Fin (n + 1) where
  toFun x := match x with
    | .inl (i, j) => (i.castSucc, j.castSucc)
    | .inr (.inl (.inl i)) => (i.castSucc, Fin.last n)
    | .inr (.inl (.inr j)) => (Fin.last n, j.castSucc)
    | .inr (.inr ()) => (Fin.last n, Fin.last n)
  invFun ab :=
    if h1 : ab.1.1 < n then
      if h2 : ab.2.1 < n then .inl (⟨ab.1.1, h1⟩, ⟨ab.2.1, h2⟩)
      else .inr (.inl (.inl ⟨ab.1.1, h1⟩))
    else
      if h2 : ab.2.1 < n then .inr (.inl (.inr ⟨ab.2.1, h2⟩))
      else .inr (.inr ())
  left_inv x := by
    rcases x with ⟨i, j⟩ | ⟨i | j⟩ | ⟨⟩ <;> simp
  right_inv ab := by
    rcases ab with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases ha' : a < n <;> by_cases hb' : b < n
    · simp [ha', hb']
    · have hb_eq : b = n := by omega
      subst hb_eq
      simp [ha', Fin.last]
    · have ha_eq : a = n := by omega
      subst ha_eq
      simp [hb', Fin.last]
    · have ha_eq : a = n := by omega
      have hb_eq : b = n := by omega
      subst ha_eq; subst hb_eq
      simp [Fin.last]

/-- The block Schur equivalence `hermBlockEquiv n` is measure-preserving from
`TauCeti.hermitianLebesgue (n + 1)` to `(TauCeti.hermitianLebesgue n).prod (volume.prod volume)`. -/
theorem measurePreserving_hermBlockEquiv (n : ℕ) :
    MeasurePreserving (hermBlockEquiv n) (TauCeti.hermitianLebesgue (n + 1))
      ((TauCeti.hermitianLebesgue n).prod (volume.prod volume)) := by
  have hc1 := TauCeti.measurePreserving_hermitianCoordinates (n + 1)
  let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℝ)
    (blockIndexEquiv n)
  have hpi : MeasurePreserving ePi.symm volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℝ) (blockIndexEquiv n)).symm ePi
  have hsp1 := volume_preserving_sumPi (Fin n × Fin n) ((Fin n ⊕ Fin n) ⊕ Unit)
  have hsp2 := volume_preserving_sumPi (Fin n ⊕ Fin n) Unit
  have hsp := ((MeasurePreserving.id (volume : Measure (Fin n × Fin n → ℝ))).prod hsp2).comp hsp1
  have hc0 := TauCeti.measurePreserving_hermitianCoordinates_symm n
  let eC : (Fin n → ℂ) ≃ᵐ (Fin n ⊕ Fin n → ℝ) :=
    (TauCeti.complexToRealPi (Fin n)).toHomeomorph.toMeasurableEquiv
  have hcC : MeasurePreserving eC.symm volume volume :=
    (measurePreserving_complexToRealPi n).symm eC
  have hcR : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique Unit ℝ
  have hfin := (hc0.prod (hcC.prod hcR)).comp (hsp.comp (hpi.comp hc1))
  have heq : ⇑(hermBlockEquiv n) =
      (Prod.map ⇑(TauCeti.hermitianCoordinates n).symm
        (Prod.map ⇑eC.symm ⇑(MeasurableEquiv.funUnique Unit ℝ))) ∘
      ((Prod.map id fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)) ∘
        fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)) ∘
      ⇑ePi.symm ∘ ⇑(TauCeti.hermitianCoordinates (n + 1)) := by
    funext Y
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply (TauCeti.hermitianCoordinates n).injective
      ext ⟨i, j⟩
      simp only [Function.comp_apply, Prod.map_apply, ContinuousLinearEquiv.apply_symm_apply]
      change TauCeti.hermitianCoordinates n (hermBlockEquiv n Y).1 (i, j) =
        TauCeti.hermitianCoordinates (n + 1) Y (blockIndexEquiv n (.inl (i, j)))
      simp only [blockIndexEquiv, Equiv.coe_fn_mk]
      rcases le_or_gt i j with hij | hij
      · rw [TauCeti.hermitianCoordinates_apply_of_le n _ hij]
        have hcast : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hij
        rw [TauCeti.hermitianCoordinates_apply_of_le (n + 1) Y hcast]
        simp [hermBlockEquiv_apply_fst]
      · rw [TauCeti.hermitianCoordinates_apply_of_gt n _ hij]
        have hcast : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
        rw [TauCeti.hermitianCoordinates_apply_of_gt (n + 1) Y hcast]
        simp [hermBlockEquiv_apply_fst]
    · funext x
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      change (hermBlockEquiv n Y).2.1 x =
        ((TauCeti.complexToRealPi (Fin n)).symm
          (fun k ↦ TauCeti.hermitianCoordinates (n + 1) Y (blockIndexEquiv n (.inr (.inl k))))) x
      rw [TauCeti.complexToRealPi_symm_apply, hermBlockEquiv_apply_snd_fst]
      simp only [blockIndexEquiv, Equiv.coe_fn_mk]
      have hle : x.castSucc ≤ Fin.last n := Fin.le_last x.castSucc
      have hlt : x.castSucc < Fin.last n := Fin.castSucc_lt_last x
      rw [TauCeti.hermitianCoordinates_apply_of_le (n + 1) Y hle,
        TauCeti.hermitianCoordinates_apply_of_gt (n + 1) Y hlt]
      exact (Complex.re_add_im _).symm
    · simp only [Function.comp_apply, Prod.map_apply, id_eq]
      change (hermBlockEquiv n Y).2.2 =
        TauCeti.hermitianCoordinates (n + 1) Y (blockIndexEquiv n (.inr (.inr ())))
      simp only [blockIndexEquiv, Equiv.coe_fn_mk]
      rw [TauCeti.hermitianCoordinates_apply_of_le (n + 1) Y le_rfl,
        hermBlockEquiv_apply_snd_snd]
  rw [heq]
  exact hfin

end BlockSchur

/-! ### 3. Hermitian matrix Gamma function $\Gamma_n(s)$ -/

section HermitianGamma

/-- The Hermitian matrix Gamma function
$\Gamma_n(s) = \pi^{n(n-1)/2} \prod_{j=0}^{n-1} \Gamma(s - j)$. -/
def hermitianGamma (n : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.range n, Complex.Gamma (s - j)

/-- Defining formula for `SiegelEisenstein.hermitianGamma`. -/
theorem hermitianGamma_def (n : ℕ) (s : ℂ) :
    hermitianGamma n s =
      (Real.pi : ℂ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.range n, Complex.Gamma (s - j) := by
  rw [hermitianGamma]

@[simp, grind =]
theorem hermitianGamma_zero (s : ℂ) : hermitianGamma 0 s = 1 := by
  simp [hermitianGamma_def]

@[simp, grind =]
theorem hermitianGamma_one (s : ℂ) : hermitianGamma 1 s = Complex.Gamma s := by
  simp [hermitianGamma_def]

/-- Inductive recurrence $\Gamma_{n+1}(s) = \pi^n \Gamma(s - n) \Gamma_n(s)$. -/
theorem hermitianGamma_succ (n : ℕ) (s : ℂ) :
    hermitianGamma (n + 1) s = (Real.pi : ℂ) ^ n * Complex.Gamma (s - n) * hermitianGamma n s := by
  have heq : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
    simp only [Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      have hdiv : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by rw [hr]; ring⟩
      obtain ⟨k, hk⟩ := hdiv
      have h1 : (m + 1) * (m + 1 - 1) = 2 * k := by simpa [Nat.add_sub_cancel] using hk
      have h2 : (m + 1 + 1) * (m + 1) = 2 * (m + 1 + k) := by
        calc (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
          _ = 2 * (m + 1) + 2 * k := by rw [hk]
          _ = 2 * (m + 1 + k) := by ring
      rw [h1, h2]
      omega
  rw [hermitianGamma_def, hermitianGamma_def, heq, pow_add, Finset.prod_range_succ]
  ring

/-- Nonvanishing of $\Gamma_n(s)$ on the half-plane $\mathrm{Re}(s) > n - 1$. -/
theorem hermitianGamma_ne_zero (n : ℕ) {s : ℂ} (hs : (n : ℝ) - 1 < s.re) :
    hermitianGamma n s ≠ 0 := by
  rw [hermitianGamma_def]
  refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hj1 : j + 1 ≤ n := Finset.mem_range.mp hj
  have hjle : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj1
    linarith
  have hre : 0 < (s - (j : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  exact Complex.Gamma_ne_zero_of_re_pos hre

/-- Exact algebraic formula for $\Gamma_n(k)$ at integer weights $k \ge n$. -/
theorem hermitianGamma_nat_eq (n k : ℕ) (hk : n ≤ k) :
    hermitianGamma n k =
      (Real.pi : ℂ) ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.range n, ((k - 1 - j).factorial : ℂ) := by
  rw [hermitianGamma_def]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  have hk1 : j + 1 ≤ k := by omega
  have hsub : (k : ℂ) - (j : ℂ) = ((k - 1 - j : ℕ) : ℂ) + 1 := by
    have hnat : k = (k - 1 - j + 1) + j := by omega
    conv_lhs => rw [hnat]
    push_cast
    ring
  rw [hsub, Complex.Gamma_nat_eq_factorial]

/-- Explicit $n = 2$ specialization $\Gamma_2(s) = \pi \Gamma(s) \Gamma(s - 1)$. -/
theorem hermitianGamma_two (s : ℂ) :
    hermitianGamma 2 s = Real.pi * Complex.Gamma s * Complex.Gamma (s - 1) := by
  rw [hermitianGamma_succ, hermitianGamma_one]
  ring

end HermitianGamma

/-! ### 4. Diagonal congruence on $\mathrm{Herm}_n(\mathbb{C})$ -/

section DiagonalCongruence

private lemma isHermitian_diagMulHermMulDiag {n : ℕ} (d : Fin n → ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (A : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  have hD : (Matrix.diagonal (fun i ↦ (d i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hD, (isHermitian_coe A).eq, Matrix.mul_assoc]

/-- Congruence action of a real diagonal matrix `diagonal d` on `n × n` Hermitian matrices. -/
def hermDiagCongr {n : ℕ} (d : Fin n → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  toFun A :=
    ⟨Matrix.diagonal (fun i ↦ (d i : ℂ)) * (A : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)),
      selfAdjoint.mem_iff.mpr (isHermitian_diagMulHermMulDiag d A)⟩
  map_add' A B := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by
    apply Subtype.ext
    simp

@[simp, grind =]
theorem hermDiagCongr_apply {n : ℕ} (d : Fin n → ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    ((hermDiagCongr d A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) i j =
      (d i : ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) i j * (d j : ℂ) := by
  rw [hermDiagCongr]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem hermDiagCongr_posDef_iff {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    hermDiagCongr d A ∈ hermPosDefSet n ↔ A ∈ hermPosDefSet n := by
  have hH1 := isHermitian_coe (hermDiagCongr d A)
  have hH2 := isHermitian_coe A
  simp only [mem_hermPosDefSet_iff]
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  simp only [hH1, hH2, true_and]
  have hquad : ∀ x : Fin n → ℂ,
      star x ⬝ᵥ ((hermDiagCongr d A :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) *ᵥ x =
      star (fun i ↦ (d i : ℂ) * x i) ⬝ᵥ
        (A : Matrix (Fin n) (Fin n) ℂ) *ᵥ (fun i ↦ (d i : ℂ) * x i) := by
    intro x
    simp only [_root_.dotProduct, Matrix.mulVec, Pi.star_apply, hermDiagCongr_apply,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  constructor
  · intro h x hx
    let y : Fin n → ℂ := fun i ↦ (d i : ℂ)⁻¹ * x i
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      ext i
      have h0 : (d i : ℂ)⁻¹ * x i = 0 := congrFun hy0 i
      have hdi : (d i : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (hd i))
      simpa using (mul_eq_zero.mp h0).resolve_left hdi
    have hxy : (fun i ↦ (d i : ℂ) * y i) = x := by
      ext i
      have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i)
      simp [y, hdi]
    simpa [hquad y, hxy] using h hy
  · intro h x hx
    have hy : (fun i ↦ (d i : ℂ) * x i) ≠ 0 := by
      intro hy0
      apply hx
      ext i
      have h0 : (d i : ℂ) * x i = 0 := congrFun hy0 i
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (hd i))
    simpa [hquad x] using h hy

private lemma hermDiagCongr_basis {n : ℕ} (d : Fin n → ℝ) (ij : Fin n × Fin n) :
    hermDiagCongr d (TauCeti.hermitianBasis n ij) =
      (d ij.1 * d ij.2) • TauCeti.hermitianBasis n ij := by
  apply Subtype.ext
  ext a b
  rw [hermDiagCongr_apply, SetLike.val_smul, Matrix.smul_apply, Complex.real_smul]
  rcases ij with ⟨i, j⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [TauCeti.coe_hermitianBasis_of_lt n hlt]
    simp only [Matrix.add_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b <;> by_cases h2 : j = a ∧ i = b
    · exact absurd (h1.1.trans h2.1.symm) hlt.ne
    · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
    · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
    · simp [h1, h2]
  · rw [TauCeti.coe_hermitianBasis_diag n]
    simp only [Matrix.single_apply]
    by_cases h : i = a ∧ i = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  · rw [TauCeti.coe_hermitianBasis_of_gt n hgt]
    simp only [Matrix.sub_apply, Matrix.single_apply]
    by_cases h1 : j = a ∧ i = b <;> by_cases h2 : i = a ∧ j = b
    · exact absurd (h1.1.trans h2.1.symm) hgt.ne
    · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
    · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
    · simp [h1, h2]

/-- Real determinant of `hermDiagCongr d` on $\mathrm{Herm}_n(\mathbb{C})$ equals
$(\prod_i d_i)^{2n}$. -/
theorem det_hermDiagCongr {n : ℕ} (d : Fin n → ℝ) :
    LinearMap.det (hermDiagCongr d) = (∏ i : Fin n, d i) ^ (2 * n) := by
  let b := TauCeti.hermitianBasis n
  rw [← LinearMap.det_toMatrix b (hermDiagCongr d)]
  have hmat : LinearMap.toMatrix b b (hermDiagCongr d) =
      Matrix.diagonal (fun ij : Fin n × Fin n ↦ d ij.1 * d ij.2) := by
    ext kl ij
    rw [LinearMap.toMatrix_apply, hermDiagCongr_basis, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : kl = ij
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hmat, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [two_mul, pow_add, Finset.prod_pow]

/-- Pushforward of `TauCeti.hermitianLebesgue n` under `hermDiagCongr d`. -/
theorem map_hermDiagCongr_hermitianLebesgue {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    Measure.map (hermDiagCongr d) (TauCeti.hermitianLebesgue n) =
      ENNReal.ofReal |(∏ i : Fin n, d i) ^ (2 * n)|⁻¹ • TauCeti.hermitianLebesgue n := by
  have hdet : LinearMap.det (hermDiagCongr d) ≠ 0 := by
    rw [det_hermDiagCongr]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
  simpa [det_hermDiagCongr] using
    MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := TauCeti.hermitianLebesgue n) hdet

private def hermDiagCongrCLE {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  let e : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := hermDiagCongr d
      invFun := hermDiagCongr (fun i ↦ (d i)⁻¹)
      map_add' := (hermDiagCongr d).map_add'
      map_smul' := (hermDiagCongr d).map_smul'
      left_inv := fun A ↦ by
        apply Subtype.ext; ext i j
        simp [hermDiagCongr_apply, mul_assoc, Complex.ofReal_ne_zero.mpr (hd _)]
      right_inv := fun A ↦ by
        apply Subtype.ext; ext i j
        simp [hermDiagCongr_apply, mul_assoc, Complex.ofReal_ne_zero.mpr (hd _)] }
  e.toContinuousLinearEquiv

/-- Change-of-variables formula for integrating over `hermPosDefSet n` under `hermDiagCongr d`. -/
theorem setIntegral_hermitianLebesgue_hermDiagCongr {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (f : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → E)
    (hf : AEStronglyMeasurable f (TauCeti.hermitianLebesgue n)) :
    (∫ A in hermPosDefSet n, f (hermDiagCongr d A) ∂TauCeti.hermitianLebesgue n) =
      ((∏ i : Fin n, d i) ^ (-(2 * (n : ℤ)))) •
        ∫ Y in hermPosDefSet n, f Y ∂TauCeti.hermitianLebesgue n := by
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  let e := hermDiagCongrCLE hd0
  have he_map : Measure.map e (TauCeti.hermitianLebesgue n) =
      ENNReal.ofReal |(∏ i : Fin n, d i) ^ (2 * n)|⁻¹ • TauCeti.hermitianLebesgue n :=
    map_hermDiagCongr_hermitianLebesgue hd0
  have hprod_pos : 0 < ∏ i : Fin n, d i := Finset.prod_pos fun i _ ↦ hd i
  have hpow_pos : 0 < (∏ i : Fin n, d i) ^ (2 * n) := pow_pos hprod_pos _
  have hmap_restr :
      Measure.map e ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) =
        ENNReal.ofReal |(∏ i : Fin n, d i) ^ (2 * n)|⁻¹ •
          (TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n) := by
    have hpre : e ⁻¹' hermPosDefSet n = hermPosDefSet n := by
      ext A; exact hermDiagCongr_posDef_iff hd0 A
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map e.continuous.measurable (measurableSet_hermPosDefSet n),
      he_map, Measure.restrict_smul]
  have hf_map : AEStronglyMeasurable f
      (Measure.map e ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n))) := by
    rw [hmap_restr]
    exact (hf.mono_measure Measure.restrict_le_self).smul_measure _
  have hint :
      ∫ A in hermPosDefSet n, f (e A) ∂TauCeti.hermitianLebesgue n =
        ∫ Y, f Y ∂(Measure.map e ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n))) :=
    (MeasureTheory.integral_map e.continuous.measurable.aemeasurable hf_map).symm
  have hcoe_e : (fun A ↦ f (e A)) = fun A ↦ f (hermDiagCongr d A) := rfl
  rw [← hcoe_e, hint, hmap_restr, MeasureTheory.integral_smul_measure]
  congr 1
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), abs_of_pos hpow_pos,
    ← zpow_natCast, ← _root_.zpow_neg]
  simp

/-- Full-space change-of-variables formula on `TauCeti.hermitianLebesgue n` under
`hermDiagCongr d`. -/
theorem integral_hermitianLebesgue_hermDiagCongr {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (f : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → E)
    (hf : AEStronglyMeasurable f (TauCeti.hermitianLebesgue n)) :
    (∫ A, f (hermDiagCongr d A) ∂TauCeti.hermitianLebesgue n) =
      ((∏ i : Fin n, d i) ^ (-(2 * (n : ℤ)))) •
        ∫ Y, f Y ∂TauCeti.hermitianLebesgue n := by
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  let e := hermDiagCongrCLE hd0
  have he_map : Measure.map e (TauCeti.hermitianLebesgue n) =
      ENNReal.ofReal |(∏ i : Fin n, d i) ^ (2 * n)|⁻¹ • TauCeti.hermitianLebesgue n :=
    map_hermDiagCongr_hermitianLebesgue hd0
  have hprod_pos : 0 < ∏ i : Fin n, d i := Finset.prod_pos fun i _ ↦ hd i
  have hpow_pos : 0 < (∏ i : Fin n, d i) ^ (2 * n) := pow_pos hprod_pos _
  have hf_map : AEStronglyMeasurable f (Measure.map e (TauCeti.hermitianLebesgue n)) := by
    rw [he_map]; exact hf.smul_measure _
  have hint :
      ∫ A, f (e A) ∂TauCeti.hermitianLebesgue n =
        ∫ Y, f Y ∂(Measure.map e (TauCeti.hermitianLebesgue n)) :=
    (MeasureTheory.integral_map e.continuous.measurable.aemeasurable hf_map).symm
  have hcoe_e : (fun A ↦ f (e A)) = fun A ↦ f (hermDiagCongr d A) := rfl
  rw [← hcoe_e, hint, he_map, MeasureTheory.integral_smul_measure]
  congr 1
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), abs_of_pos hpow_pos,
    ← zpow_natCast, ← _root_.zpow_neg]
  simp

end DiagonalCongruence

end SiegelEisenstein
