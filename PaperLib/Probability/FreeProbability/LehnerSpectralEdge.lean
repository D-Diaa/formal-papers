module

public import PaperLib.Probability.FreeProbability.FockHilbert
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix-Valued Semicircular Pencil Operators and Lehner's Spectral Edge Formula

Matrix-valued semicircular pencil operators `x = a₀ ⊗ 1 + ∑ j, aⱼ ⊗ (Lⱼ + Lⱼ*)` on
`MatrixFockHilbert m n`, self-adjointness, Rayleigh-quotient right and left spectral edges,
equivalence with the real operator spectrum extrema, Lehner's transform
`Z ↦ Z + a₀ + ∑ j, aⱼ Z⁻¹ aⱼ`, and Lehner's exact variational formulas for the
right and left spectral edges, together with the `n = 0` and `n = m = 1` special cases.

## Main declarations

* `ProbabilityTheory.fockMatrixSemicircularOp`:
  self-adjoint matrix-valued semicircular pencil operator `a₀ ⊗ 1 + ∑ j, aⱼ ⊗ (Lⱼ + Lⱼ*)`.
* `ProbabilityTheory.fockMatrixRightEdge`, `ProbabilityTheory.fockMatrixLeftEdge`:
  Rayleigh-quotient right and left spectral edges and negation duality.
* `ProbabilityTheory.isGreatest_spectrum_fockMatrixRightEdge`,
  `ProbabilityTheory.fockMatrixRightEdge_eq_sSup_spectrum`,
  `ProbabilityTheory.isLeast_spectrum_fockMatrixLeftEdge`,
  `ProbabilityTheory.fockMatrixLeftEdge_eq_sInf_spectrum`:
  identification of the spectral edges with the extrema of
  `spectrum ℝ (fockMatrixSemicircularOp a₀ a)`.
* `ProbabilityTheory.lehnerTransform`, `ProbabilityTheory.fockMatrixRightEdge_eq_sInf`,
  `ProbabilityTheory.fockMatrixLeftEdge_eq_sSup`:
  Lehner's transform and exact infimum/supremum formulas for the right and left spectral edges.
* `ProbabilityTheory.fockMatrixRightEdge_fin_zero`, `ProbabilityTheory.fockMatrixLeftEdge_fin_zero`,
  `ProbabilityTheory.fockMatrixRightEdge_semicircular_one`,
  `ProbabilityTheory.fockMatrixLeftEdge_semicircular_one`:
  special cases for `n = 0` and `n = m = 1` (`±2`).
-/

public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder
  Pointwise

namespace ProbabilityTheory

private lemma clm_sum_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (A : ι → F →L[ℂ] G) (B : E →L[ℂ] F) :
    (∑ i ∈ s, A i).comp B = ∑ i ∈ s, (A i).comp B := by ext x; simp

private lemma clm_comp_sum {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (A : F →L[ℂ] G) (B : ι → E →L[ℂ] F) :
    A.comp (∑ i ∈ s, B i) = ∑ i ∈ s, A.comp (B i) := by ext x; simp

/-! ### Matrix-valued semicircular pencil operator and spectral edges -/

/-- Matrix-valued semicircular pencil operator
`x = a₀ ⊗ 1 + ∑ j, aⱼ ⊗ (Lⱼ + Lⱼ*)` on `MatrixFockHilbert m n`. -/
noncomputable def fockMatrixSemicircularOp {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
  fockMatrixMul n a₀ +
    ∑ j : Fin n, (fockMatrixMul n (a j)).comp
      (fockMatrixLeftCreation m n j + (fockMatrixLeftCreation m n j).adjoint)

/-- Definitional unfolding of `fockMatrixSemicircularOp`. -/
theorem fockMatrixSemicircularOp_def {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixSemicircularOp a₀ a =
      fockMatrixMul n a₀ +
        ∑ j : Fin n, (fockMatrixMul n (a j)).comp
          (fockMatrixLeftCreation m n j + (fockMatrixLeftCreation m n j).adjoint) := by rfl

/-- Negating `a₀` and `a` negates `fockMatrixSemicircularOp`. -/
@[simp]
theorem fockMatrixSemicircularOp_neg {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixSemicircularOp (-a₀) (-a) = -fockMatrixSemicircularOp a₀ a := by
  simp only [fockMatrixSemicircularOp_def, Pi.neg_apply, fockMatrixMul_neg,
    ContinuousLinearMap.neg_comp, Finset.sum_neg_distrib]; abel

/-- `fockMatrixSemicircularOp a₀ a` is self-adjoint when `a₀` and all `a j` are Hermitian. -/
theorem isSelfAdjoint_fockMatrixSemicircularOp {m n : ℕ}
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    IsSelfAdjoint (fockMatrixSemicircularOp a₀ a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hadj : (fockMatrixSemicircularOp a₀ a).adjoint = fockMatrixSemicircularOp a₀ a := by
    rw [fockMatrixSemicircularOp_def, map_add, fockMatrixMul_adjoint, ha₀.eq, map_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_adjoint,
      fockMatrixMul_adjoint, (ha j).eq, fockMatrixLeftCreation_adjoint,
      ContinuousLinearMap.add_comp, ← fockMatrixMul_comm_leftCreation,
      ← fockMatrixMul_comm_leftAnnihilation, ← ContinuousLinearMap.comp_add, add_comm]
  change ⟪fockMatrixSemicircularOp a₀ a f, g⟫_ℂ = ⟪f, fockMatrixSemicircularOp a₀ a g⟫_ℂ
  rw [← hadj, ContinuousLinearMap.adjoint_inner_right, hadj]

/-- Right spectral edge of `fockMatrixSemicircularOp a₀ a` as the supremum of Rayleigh quotients
`re ⟪ψ, x ψ⟫` over unit vectors `‖ψ‖ = 1`. -/
noncomputable def fockMatrixRightEdge {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 ∧
    r = Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ}

/-- Definitional unfolding of `fockMatrixRightEdge`. -/
theorem fockMatrixRightEdge_def {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixRightEdge a₀ a =
      sSup {r : ℝ | ∃ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 ∧
        r = Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ} := by rfl

/-- Left spectral edge of `fockMatrixSemicircularOp a₀ a` as the infimum of Rayleigh quotients
`re ⟪ψ, x ψ⟫` over unit vectors `‖ψ‖ = 1`. -/
noncomputable def fockMatrixLeftEdge {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 ∧
    r = Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ}

/-- Definitional unfolding of `fockMatrixLeftEdge`. -/
theorem fockMatrixLeftEdge_def {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixLeftEdge a₀ a =
      sInf {r : ℝ | ∃ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 ∧
        r = Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ} := by rfl

/-- Negation duality between left and right spectral edges:
`fockMatrixLeftEdge a₀ a = - fockMatrixRightEdge (-a₀) (-a)`. -/
theorem fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixLeftEdge a₀ a = -fockMatrixRightEdge (-a₀) (-a) := by
  rw [fockMatrixLeftEdge_def, fockMatrixRightEdge_def]
  have hneg_sSup : ∀ s : Set ℝ, -sSup s = sInf (-s) := fun s ↦ by
    have h := Real.sSup_neg (-s)
    rw [neg_neg] at h
    linarith
  rw [hneg_sSup]
  congr 1; ext r
  simp only [Set.mem_neg, Set.mem_ofPred_eq, fockMatrixSemicircularOp_neg,
    neg_apply, inner_neg_right, Complex.neg_re]
  exact ⟨fun ⟨ψ, hψ, hr⟩ ↦ ⟨ψ, hψ, by linarith⟩, fun ⟨ψ, hψ, hr⟩ ↦ ⟨ψ, hψ, by linarith⟩⟩

private lemma bddAbove_rayleighSet {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    BddAbove {r : ℝ | ∃ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 ∧
      r = Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ} := by
  refine ⟨‖fockMatrixSemicircularOp a₀ a‖, ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  calc Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ
      ≤ ‖⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ψ‖ * ‖fockMatrixSemicircularOp a₀ a ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖fockMatrixSemicircularOp a₀ a‖ * ‖ψ‖) := by
        gcongr; exact (fockMatrixSemicircularOp a₀ a).le_opNorm ψ
    _ = ‖fockMatrixSemicircularOp a₀ a‖ := by rw [hψ, mul_one, one_mul]

/-- Upper Rayleigh bound: `re ⟪ψ, x ψ⟫ ≤ fockMatrixRightEdge a₀ a * ‖ψ‖²` for all `ψ`. -/
theorem re_inner_fockMatrixSemicircularOp_le {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (ψ : MatrixFockHilbert m n) :
    Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ ≤
      fockMatrixRightEdge a₀ a * ‖ψ‖ ^ 2 := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  · have hnorm : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    let φ : MatrixFockHilbert m n := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    have hφ : ‖φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hle : Complex.re ⟪φ, fockMatrixSemicircularOp a₀ a φ⟫_ℂ ≤ fockMatrixRightEdge a₀ a :=
      le_csSup (bddAbove_rayleighSet a₀ a) ⟨φ, hφ, rfl⟩
    have hinner : Complex.re ⟪φ, fockMatrixSemicircularOp a₀ a φ⟫_ℂ =
        ‖ψ‖⁻¹ ^ 2 * Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ := by
      simp only [φ, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hmul : ((‖ψ‖⁻¹ : ℝ) : ℂ) * (((‖ψ‖⁻¹ : ℝ) : ℂ) *
          ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ) =
          (((‖ψ‖⁻¹ ^ 2 : ℝ) : ℂ)) * ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ := by push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
    rw [hinner, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hnorm)] at hle; linarith

/-- Lower Rayleigh bound: `fockMatrixLeftEdge a₀ a * ‖ψ‖² ≤ re ⟪ψ, x ψ⟫` for all `ψ`. -/
theorem le_re_inner_fockMatrixSemicircularOp {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (ψ : MatrixFockHilbert m n) :
    fockMatrixLeftEdge a₀ a * ‖ψ‖ ^ 2 ≤
      Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ := by
  have h := re_inner_fockMatrixSemicircularOp_le (-a₀) (-a) ψ
  rw [fockMatrixSemicircularOp_neg, neg_apply, inner_neg_right, Complex.neg_re] at h
  rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg]
  linarith

private lemma exists_coercive_resolvent {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian)
    {μ : ℝ} (hμ : fockMatrixRightEdge a₀ a < μ) :
    let T : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
      (μ : ℂ) • ContinuousLinearMap.id ℂ _ - fockMatrixSemicircularOp a₀ a
    ∃ Tinv : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n,
      T.comp Tinv = ContinuousLinearMap.id ℂ _ ∧
      Tinv.comp T = ContinuousLinearMap.id ℂ _ ∧
      Tinv.adjoint = Tinv ∧
      ∃ δ > 0, ∀ ψ : MatrixFockHilbert m n, δ * ‖ψ‖ ^ 2 ≤ Complex.re ⟪ψ, Tinv ψ⟫_ℂ := by
  intro T
  have hc : 0 < μ - fockMatrixRightEdge a₀ a := sub_pos.mpr hμ
  have hT_coer : ∀ ψ : MatrixFockHilbert m n,
      (μ - fockMatrixRightEdge a₀ a) * ‖ψ‖ ^ 2 ≤ Complex.re ⟪T ψ, ψ⟫_ℂ := by
    intro ψ
    have hre : Complex.re ⟪T ψ, ψ⟫_ℂ =
        μ * ‖ψ‖ ^ 2 - Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ := by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_smul_left, Complex.conj_ofReal, Complex.sub_re]
      have h1 : Complex.re ((μ : ℂ) * ⟪ψ, ψ⟫_ℂ) = μ * ‖ψ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : Complex.re ⟪fockMatrixSemicircularOp a₀ a ψ, ψ⟫_ℂ =
          Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [h1, h2]
    rw [hre]; linarith [re_inner_fockMatrixSemicircularOp_le a₀ a ψ]
  obtain ⟨uT, huT⟩ := ContinuousLinearMap.isUnit_of_coercive T hc hT_coer
  let Tinv : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n := (uT⁻¹ : _)
  have hTTinv : T.comp Tinv = ContinuousLinearMap.id ℂ _ := huT ▸ uT.mul_inv
  have hTinvT : Tinv.comp T = ContinuousLinearMap.id ℂ _ := huT ▸ uT.inv_mul
  have hT_adj : T.adjoint = T := by
    refine (ContinuousLinearMap.eq_adjoint_iff T T).mpr (fun f g ↦ ?_) |>.symm
    have hsymX := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_fockMatrixSemicircularOp ha₀ ha)
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hfg : ⟪fockMatrixSemicircularOp a₀ a f, g⟫_ℂ =
        ⟪f, fockMatrixSemicircularOp a₀ a g⟫_ℂ := hsymX f g
    rw [hfg]
  have hTinv_adj : Tinv.adjoint = Tinv := by
    have h1 : Tinv.adjoint.comp T = ContinuousLinearMap.id ℂ _ := by
      have h := congrArg ContinuousLinearMap.adjoint hTTinv
      rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id, hT_adj] at h
    calc Tinv.adjoint = Tinv.adjoint.comp (T.comp Tinv) := by
            rw [hTTinv, ContinuousLinearMap.comp_id]
      _ = (Tinv.adjoint.comp T).comp Tinv := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = Tinv := by rw [h1, ContinuousLinearMap.id_comp]
  have hT_norm_pos : 0 < ‖T‖ := by
    by_contra! hle
    have hT0 : T = 0 := norm_le_zero_iff.mp hle
    obtain ⟨ψ₀, hψ₀⟩ := exists_unit_matrixFockHilbert m n
    have h0 := hT_coer ψ₀
    rw [hT0, zero_apply, inner_zero_left, Complex.zero_re, hψ₀, one_pow, mul_one] at h0
    linarith
  refine ⟨Tinv, hTTinv, hTinvT, hTinv_adj, (μ - fockMatrixRightEdge a₀ a) / ‖T‖ ^ 2,
    div_pos hc (sq_pos_of_pos hT_norm_pos), fun ψ ↦ ?_⟩
  let φ := Tinv ψ
  have hTφ : T φ = ψ := DFunLike.congr_fun hTTinv ψ
  have hnorm : ‖ψ‖ ≤ ‖T‖ * ‖φ‖ := by rw [← hTφ]; exact T.le_opNorm φ
  have hsq : ‖ψ‖ ^ 2 / ‖T‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hT_norm_pos)]
    nlinarith [norm_nonneg ψ, norm_nonneg T, norm_nonneg φ]
  have hinner : Complex.re ⟪ψ, Tinv ψ⟫_ℂ = Complex.re ⟪T φ, φ⟫_ℂ := by
    change Complex.re ⟪ψ, φ⟫_ℂ = Complex.re ⟪T φ, φ⟫_ℂ; rw [hTφ]
  rw [hinner]
  calc ((μ - fockMatrixRightEdge a₀ a) / ‖T‖ ^ 2) * ‖ψ‖ ^ 2
      = (μ - fockMatrixRightEdge a₀ a) * (‖ψ‖ ^ 2 / ‖T‖ ^ 2) := by ring
    _ ≤ (μ - fockMatrixRightEdge a₀ a) * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
    _ ≤ Complex.re ⟪T φ, φ⟫_ℂ := hT_coer φ

/-- `fockMatrixRightEdge a₀ a` is the greatest element of
`spectrum ℝ (fockMatrixSemicircularOp a₀ a)`. -/
theorem isGreatest_spectrum_fockMatrixRightEdge {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    IsGreatest (spectrum ℝ (fockMatrixSemicircularOp a₀ a)) (fockMatrixRightEdge a₀ a) := by
  let X := fockMatrixSemicircularOp a₀ a
  let μ₀ := fockMatrixRightEdge a₀ a
  have hsymX := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_fockMatrixSemicircularOp ha₀ ha)
  have hupper : ∀ r ∈ spectrum ℝ X, r ≤ μ₀ := by
    intro r hr
    by_contra! hgt
    obtain ⟨Tinv, hTTinv, hTinvT, _, _, _, _⟩ := exists_coercive_resolvent ha₀ ha hgt
    have halg : algebraMap ℝ (MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n) r - X =
        (r : ℂ) • ContinuousLinearMap.id ℂ _ - X := by
      ext ψ : 1
      simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.id_apply]
      have hsmul : r • ψ = (r : ℂ) • ψ := by
        conv_lhs => rw [← one_smul ℂ ψ, ← smul_assoc]
        simp [Complex.real_smul]
      rw [hsmul]
    have hunit : IsUnit
        (algebraMap ℝ (MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n) r - X) := by
      rw [halg]
      exact ⟨⟨(r : ℂ) • ContinuousLinearMap.id ℂ _ - X, Tinv, hTTinv, hTinvT⟩, rfl⟩
    exact hr hunit
  have hmem : μ₀ ∈ spectrum ℝ X := by
    intro hunit
    rcases hunit with ⟨uT, huT⟩
    let T₀ : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
      (μ₀ : ℂ) • ContinuousLinearMap.id ℂ _ - X
    have hT₀_eq : T₀ = uT.val := by
      ext ψ : 1
      rw [DFunLike.congr_fun huT ψ]
      simp only [T₀, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.id_apply]
      have hsmul : μ₀ • ψ = (μ₀ : ℂ) • ψ := by
        conv_lhs => rw [← one_smul ℂ ψ, ← smul_assoc]
        simp [Complex.real_smul]
      rw [hsmul]
    let T₀inv : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n := uT.inv
    have hT₀_nonneg : ∀ φ : MatrixFockHilbert m n, 0 ≤ Complex.re ⟪T₀ φ, φ⟫_ℂ := by
      intro φ
      have hre : Complex.re ⟪T₀ φ, φ⟫_ℂ = μ₀ * ‖φ‖ ^ 2 - Complex.re ⟪φ, X φ⟫_ℂ := by
        simp only [T₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
          inner_smul_left, Complex.conj_ofReal, Complex.sub_re]
        have h1 : Complex.re ((μ₀ : ℂ) * ⟪φ, φ⟫_ℂ) = μ₀ * ‖φ‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
            Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
        have h2 : Complex.re ⟪X φ, φ⟫_ℂ = Complex.re ⟪φ, X φ⟫_ℂ := by
          rw [← inner_conj_symm, Complex.conj_re]
        rw [h1, h2]
      rw [hre]; linarith [re_inner_fockMatrixSemicircularOp_le a₀ a φ]
    have hT₀_symm : ∀ f g : MatrixFockHilbert m n,
        Complex.re ⟪T₀ f, g⟫_ℂ = Complex.re ⟪f, T₀ g⟫_ℂ := by
      intro f g
      have h1 : ⟪T₀ f, g⟫_ℂ = ⟪f, T₀ g⟫_ℂ := by
        simp only [T₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
          inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have hfg : ⟪X f, g⟫_ℂ = ⟪f, X g⟫_ℂ := hsymX f g
        rw [hfg]
      exact congrArg Complex.re h1
    have hsq_le : ∀ ψ : MatrixFockHilbert m n,
        ‖T₀ ψ‖ ^ 2 ≤ (‖T₀‖ + 1) * Complex.re ⟪T₀ ψ, ψ⟫_ℂ := by
      intro ψ
      let t : ℝ := (‖T₀‖ + 1)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by linarith [norm_nonneg T₀])
      have hpos := hT₀_nonneg (ψ - (t : ℂ) • T₀ ψ)
      have hexp : Complex.re ⟪T₀ (ψ - (t : ℂ) • T₀ ψ), ψ - (t : ℂ) • T₀ ψ⟫_ℂ =
          Complex.re ⟪T₀ ψ, ψ⟫_ℂ - 2 * t * ‖T₀ ψ‖ ^ 2 +
            t ^ 2 * Complex.re ⟪T₀ (T₀ ψ), T₀ ψ⟫_ℂ := by
        rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          Complex.conj_ofReal]
        simp only [Complex.sub_re]
        have ha : Complex.re ((t : ℂ) * ⟪T₀ (T₀ ψ), ψ⟫_ℂ) = t * ‖T₀ ψ‖ ^ 2 := by
          rw [Complex.re_ofReal_mul, hT₀_symm, inner_self_eq_norm_sq_to_K,
            RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        have hb : Complex.re ((t : ℂ) * ⟪T₀ ψ, T₀ ψ⟫_ℂ) = t * ‖T₀ ψ‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
            Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
        have hc : Complex.re ((t : ℂ) * ((t : ℂ) * ⟪T₀ (T₀ ψ), T₀ ψ⟫_ℂ)) =
            t ^ 2 * Complex.re ⟪T₀ (T₀ ψ), T₀ ψ⟫_ℂ := by
          rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        rw [ha, hb, hc]
        ring
      have hub : Complex.re ⟪T₀ (T₀ ψ), T₀ ψ⟫_ℂ ≤ ‖T₀‖ * ‖T₀ ψ‖ ^ 2 := by
        calc Complex.re ⟪T₀ (T₀ ψ), T₀ ψ⟫_ℂ
            ≤ ‖⟪T₀ (T₀ ψ), T₀ ψ⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖T₀ (T₀ ψ)‖ * ‖T₀ ψ‖ := norm_inner_le_norm _ _
          _ ≤ (‖T₀‖ * ‖T₀ ψ‖) * ‖T₀ ψ‖ := by gcongr; exact T₀.le_opNorm _
          _ = ‖T₀‖ * ‖T₀ ψ‖ ^ 2 := by ring
      rw [hexp] at hpos
      have hquad :
          0 ≤ Complex.re ⟪T₀ ψ, ψ⟫_ℂ - 2 * t * ‖T₀ ψ‖ ^ 2 + t ^ 2 * (‖T₀‖ * ‖T₀ ψ‖ ^ 2) := by
        nlinarith [sq_nonneg t]
      have hcoef : t * (2 - t * ‖T₀‖) = (‖T₀‖ + 1)⁻¹ * (2 - ‖T₀‖ / (‖T₀‖ + 1)) := by
        simp [t, div_eq_inv_mul, mul_comm]
      have hge1 : 1 ≤ 2 - ‖T₀‖ / (‖T₀‖ + 1) := by
        have hpos1 : 0 < ‖T₀‖ + 1 := by linarith [norm_nonneg T₀]
        have hdiv : ‖T₀‖ / (‖T₀‖ + 1) ≤ 1 := by
          rw [div_le_one hpos1]; linarith
        linarith
      have hbound : (‖T₀‖ + 1)⁻¹ * ‖T₀ ψ‖ ^ 2 ≤ Complex.re ⟪T₀ ψ, ψ⟫_ℂ := by
        have h1 : (‖T₀‖ + 1)⁻¹ * ‖T₀ ψ‖ ^ 2 ≤ t * (2 - t * ‖T₀‖) * ‖T₀ ψ‖ ^ 2 := by
          rw [hcoef]
          have hpos1 : 0 ≤ (‖T₀‖ + 1)⁻¹ := inv_nonneg.mpr (by linarith [norm_nonneg T₀])
          have h2 : (‖T₀‖ + 1)⁻¹ * 1 ≤ (‖T₀‖ + 1)⁻¹ * (2 - ‖T₀‖ / (‖T₀‖ + 1)) :=
            mul_le_mul_of_nonneg_left hge1 hpos1
          rw [mul_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        linarith [show t * (2 - t * ‖T₀‖) * ‖T₀ ψ‖ ^ 2 =
          2 * t * ‖T₀ ψ‖ ^ 2 - t ^ 2 * (‖T₀‖ * ‖T₀ ψ‖ ^ 2) by ring]
      rwa [inv_mul_le_iff₀ (by linarith [norm_nonneg T₀])] at hbound
    let C : ℝ := ‖T₀inv‖ ^ 2 * (‖T₀‖ + 1) + 1
    have hC_pos : 0 < C := by positivity
    have hgap : ∀ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 → Complex.re ⟪ψ, X ψ⟫_ℂ ≤ μ₀ - C⁻¹ := by
      intro ψ hψ
      have hinv_app : T₀inv (T₀ ψ) = ψ := by
        rw [hT₀_eq]; exact DFunLike.congr_fun uT.inv_mul ψ
      have h1 : (1 : ℝ) ≤ ‖T₀inv‖ * ‖T₀ ψ‖ := by
        calc (1 : ℝ) = ‖ψ‖ := hψ.symm
          _ = ‖T₀inv (T₀ ψ)‖ := congrArg norm hinv_app.symm
          _ ≤ ‖T₀inv‖ * ‖T₀ ψ‖ := T₀inv.le_opNorm _
      have h2 : 1 ≤ ‖T₀inv‖ ^ 2 * ‖T₀ ψ‖ ^ 2 := by
        nlinarith [norm_nonneg T₀inv, norm_nonneg (T₀ ψ)]
      have h3 : 1 ≤ C * Complex.re ⟪T₀ ψ, ψ⟫_ℂ := by
        have hpos_re := hT₀_nonneg ψ
        nlinarith [hsq_le ψ, sq_nonneg ‖T₀inv‖]
      have h4 : C⁻¹ ≤ Complex.re ⟪T₀ ψ, ψ⟫_ℂ := by
        rw [inv_le_iff_one_le_mul₀ hC_pos]
        linarith
      have hre : Complex.re ⟪T₀ ψ, ψ⟫_ℂ = μ₀ - Complex.re ⟪ψ, X ψ⟫_ℂ := by
        simp only [T₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
          inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, Complex.sub_re, hψ]
        have h1' : Complex.re ((μ₀ : ℂ) * (RCLike.ofReal (1 : ℝ) : ℂ) ^ 2) = μ₀ := by simp
        have h2' : Complex.re ⟪X ψ, ψ⟫_ℂ = Complex.re ⟪ψ, X ψ⟫_ℂ := by
          rw [← inner_conj_symm, Complex.conj_re]
        rw [h1', h2']
      linarith
    obtain ⟨ψ₀, hψ₀⟩ := exists_unit_matrixFockHilbert m n
    have hsup_le : μ₀ ≤ μ₀ - C⁻¹ := by
      refine csSup_le ⟨_, ψ₀, hψ₀, rfl⟩ ?_
      rintro r ⟨ψ, hψ, rfl⟩; exact hgap ψ hψ
    have hinv_pos : 0 < C⁻¹ := inv_pos.mpr hC_pos
    linarith
  exact ⟨hmem, hupper⟩

/-- Equivalence of `fockMatrixRightEdge` with the supremum of the operator spectrum. -/
theorem fockMatrixRightEdge_eq_sSup_spectrum {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    fockMatrixRightEdge a₀ a = sSup (spectrum ℝ (fockMatrixSemicircularOp a₀ a)) :=
  (isGreatest_spectrum_fockMatrixRightEdge ha₀ ha).csSup_eq.symm

/-- Equivalence of `fockMatrixLeftEdge` with the infimum of the operator spectrum. -/
theorem fockMatrixLeftEdge_eq_sInf_spectrum {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    fockMatrixLeftEdge a₀ a = sInf (spectrum ℝ (fockMatrixSemicircularOp a₀ a)) := by
  rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg]
  change -fockMatrixRightEdge (-a₀) (fun j ↦ -a j) = _
  rw [fockMatrixRightEdge_eq_sSup_spectrum ha₀.neg (fun j ↦ (ha j).neg)]
  have hop : fockMatrixSemicircularOp (-a₀) (fun j ↦ -a j) =
      -fockMatrixSemicircularOp a₀ a := fockMatrixSemicircularOp_neg a₀ a
  rw [hop, ← Real.sInf_neg]
  congr 1; ext r; simp [spectrum.neg_eq]

/-- `fockMatrixLeftEdge a₀ a` is the least element of
`spectrum ℝ (fockMatrixSemicircularOp a₀ a)`. -/
theorem isLeast_spectrum_fockMatrixLeftEdge {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    IsLeast (spectrum ℝ (fockMatrixSemicircularOp a₀ a)) (fockMatrixLeftEdge a₀ a) := by
  have hg := isGreatest_spectrum_fockMatrixRightEdge ha₀.neg (fun j ↦ (ha j).neg)
  change IsGreatest (spectrum ℝ (fockMatrixSemicircularOp (-a₀) (-a)))
    (fockMatrixRightEdge (-a₀) (-a)) at hg
  rw [fockMatrixSemicircularOp_neg] at hg
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg]
    have h1 := hg.1
    rwa [← spectrum.neg_eq, Set.mem_neg] at h1
  · have hmem : -r ∈ spectrum ℝ (-fockMatrixSemicircularOp a₀ a) := by
      rwa [← spectrum.neg_eq, Set.mem_neg, neg_neg]
    have h1 := hg.2 hmem
    rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg]; linarith

/-! ### Lehner's transform and spectral edge theorems -/

/-- Lehner's transform `Z ↦ Z + a₀ + ∑ j, aⱼ Z⁻¹ aⱼ`. -/
noncomputable def lehnerTransform {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Z + a₀ + ∑ j : Fin n, a j * Z⁻¹ * a j

/-- Definitional unfolding of `lehnerTransform`. -/
theorem lehnerTransform_def {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    lehnerTransform a₀ a Z = Z + a₀ + ∑ j : Fin n, a j * Z⁻¹ * a j := by rfl

/-- `lehnerTransform a₀ a Z` is Hermitian whenever `a₀`, `a j`, and `Z` are Hermitian. -/
theorem isHermitian_lehnerTransform {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.IsHermitian)
    (ha₀ : a₀.IsHermitian := by assumption)
    (ha : ∀ j, (a j).IsHermitian := by assumption) :
    (lehnerTransform a₀ a Z).IsHermitian := by
  rw [Matrix.IsHermitian, lehnerTransform_def, conjTranspose_add, conjTranspose_add,
    hZ.eq, ha₀.eq, conjTranspose_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_mul, conjTranspose_mul, (ha j).eq, conjTranspose_nonsing_inv, hZ.eq,
    Matrix.mul_assoc]

/-- Negation symmetry of Lehner's transform:
`lehnerTransform (-a₀) (-a) Z = - lehnerTransform a₀ a (-Z)`. -/
@[simp]
theorem lehnerTransform_neg {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    lehnerTransform (-a₀) (-a) Z = -lehnerTransform a₀ a (-Z) := by
  have hinv : (-Z)⁻¹ = -Z⁻¹ := by
    by_cases hdet : IsUnit Z.det
    · refine Matrix.inv_eq_right_inv ?_
      rw [neg_mul, mul_neg, neg_neg, Matrix.mul_nonsing_inv Z hdet]
    · have hdet' : ¬ IsUnit (-Z).det := by
        rw [Matrix.det_neg]; exact fun h ↦ hdet ((IsUnit.mul_iff.mp h).2)
      simp [Matrix.inv_def, Ring.inverse_non_unit _ hdet, Ring.inverse_non_unit _ hdet']
  simp only [lehnerTransform_def, Pi.neg_apply, neg_mul, mul_neg, hinv, neg_neg,
    Finset.sum_neg_distrib]; abel

private lemma maxEigenvalue_congr {m : ℕ} [NeZero m] {A B : Matrix (Fin m) (Fin m) ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

private lemma minEigenvalue_congr {m : ℕ} [NeZero m] {A B : Matrix (Fin m) (Fin m) ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.minEigenvalue = hB.minEigenvalue := by subst h; rfl

private lemma isHermitian_real_smul_one (m : ℕ) (μ : ℝ) :
    ((μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by simp [Matrix.IsHermitian]

private lemma maxEigenvalue_real_smul_one {m : ℕ} [NeZero m] (μ : ℝ) :
    (isHermitian_real_smul_one m μ).maxEigenvalue = μ := by
  let hM := isHermitian_real_smul_one m μ; change hM.maxEigenvalue = μ
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : EuclideanSpace ℂ (Fin m) := hM.eigenvectorBasis i
  have hu : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hlin1 : ((μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).toEuclideanLin u = (μ : ℂ) • u := by
    apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
  have hlin2 : ((μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).toEuclideanLin u =
      (hM.eigenvalues i : ℂ) • u := by
    apply WithLp.ofLp_injective 2; simpa [u] using hM.mulVec_eigenvectorBasis i
  have hinner := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ Complex.re ⟪u, v⟫_ℂ)
    (hlin1.symm.trans hlin2)
  simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow,
    mul_one, Complex.ofReal_re, hi] at hinner
  exact hinner.symm

private lemma lehner_operator_identity {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.PosDef) :
    let S : Matrix (Fin m) (Fin m) ℂ := CFC.sqrt Z
    let R : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
      fockMatrixMul n S -
        ∑ j : Fin n, (fockMatrixMul n (S⁻¹ * a j)).comp (fockMatrixLeftCreation m n j)
    fockMatrixSemicircularOp a₀ a + R.adjoint.comp R =
      fockMatrixMul n (lehnerTransform a₀ a Z) := by
  intro S R
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Z)).isHermitian
  have hS_sq : S * S = Z := CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hZ.isStrictlyPositive.isUnit_cfcSqrt Z)
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_inv_herm : (S⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_nonsing_inv, hS_herm.eq]
  have hZ_inv : S⁻¹ * S⁻¹ = Z⁻¹ := by rw [← hS_sq, Matrix.mul_inv_rev]
  have hR_adj : R.adjoint = fockMatrixMul n S -
      ∑ i : Fin n, (fockMatrixLeftCreation m n i).adjoint.comp
        (fockMatrixMul n (a i * S⁻¹)) := by
    dsimp only [R]; rw [map_sub, fockMatrixMul_adjoint, hS_herm.eq, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_comp, fockMatrixMul_adjoint, conjTranspose_mul,
      (ha i).eq, hS_inv_herm.eq]
  have h1 : (fockMatrixMul n S).comp (fockMatrixMul n S) = fockMatrixMul n Z := by
    rw [← fockMatrixMul_mul, hS_sq]
  have h2 : (fockMatrixMul n S).comp
      (∑ j : Fin n, (fockMatrixMul n (S⁻¹ * a j)).comp (fockMatrixLeftCreation m n j)) =
      ∑ j : Fin n, (fockMatrixMul n (a j)).comp (fockMatrixLeftCreation m n j) := by
    rw [clm_comp_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ContinuousLinearMap.comp_assoc, ← fockMatrixMul_mul, ← Matrix.mul_assoc,
      hS_mul_inv, Matrix.one_mul]
  have h3 : (∑ i : Fin n, (fockMatrixLeftCreation m n i).adjoint.comp
        (fockMatrixMul n (a i * S⁻¹))).comp (fockMatrixMul n S) =
      ∑ i : Fin n, (fockMatrixMul n (a i)).comp (fockMatrixLeftCreation m n i).adjoint := by
    rw [clm_sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.comp_assoc, ← fockMatrixMul_mul, Matrix.mul_assoc, hS_inv_mul,
      Matrix.mul_one, fockMatrixLeftCreation_adjoint, ← fockMatrixMul_comm_leftAnnihilation]
  have h4 : (∑ i : Fin n, (fockMatrixLeftCreation m n i).adjoint.comp
        (fockMatrixMul n (a i * S⁻¹))).comp
      (∑ j : Fin n, (fockMatrixMul n (S⁻¹ * a j)).comp (fockMatrixLeftCreation m n j)) =
      fockMatrixMul n (∑ j : Fin n, a j * Z⁻¹ * a j) := by
    rw [clm_sum_comp, fockMatrixMul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clm_comp_sum]
    have hterm : ∀ j : Fin n,
        ((fockMatrixLeftCreation m n i).adjoint.comp (fockMatrixMul n (a i * S⁻¹))).comp
          ((fockMatrixMul n (S⁻¹ * a j)).comp (fockMatrixLeftCreation m n j)) =
        if i = j then fockMatrixMul n (a j * Z⁻¹ * a j) else 0 := by
      intro j
      have hmid : (fockMatrixMul n (a i * S⁻¹)).comp (fockMatrixMul n (S⁻¹ * a j)) =
          fockMatrixMul n (a i * Z⁻¹ * a j) := by
        rw [← fockMatrixMul_mul, show (a i * S⁻¹) * (S⁻¹ * a j) = a i * Z⁻¹ * a j by
          rw [← hZ_inv]; simp only [Matrix.mul_assoc]]
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
        (fockMatrixMul n (a i * S⁻¹)), hmid, fockMatrixLeftCreation_adjoint,
        ← ContinuousLinearMap.comp_assoc (fockMatrixLeftAnnihilation m n i),
        ← fockMatrixMul_comm_leftAnnihilation, ContinuousLinearMap.comp_assoc]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          fockMatrixLeftAnnihilation_comp_creation_self, ContinuousLinearMap.comp_id]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          fockMatrixLeftAnnihilation_comp_creation_ne m n hij, ContinuousLinearMap.comp_zero]
    simp [hterm]
  have hR_prod : R.adjoint.comp R = fockMatrixMul n Z -
      (∑ j : Fin n, (fockMatrixMul n (a j)).comp (fockMatrixLeftCreation m n j)) -
      (∑ i : Fin n, (fockMatrixMul n (a i)).comp (fockMatrixLeftCreation m n i).adjoint) +
      fockMatrixMul n (∑ j : Fin n, a j * Z⁻¹ * a j) := by
    rw [hR_adj]; dsimp only [R]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub,
      h1, h2, h3, h4]; abel
  have hsemi : fockMatrixSemicircularOp a₀ a = fockMatrixMul n a₀ +
      (∑ j : Fin n, (fockMatrixMul n (a j)).comp (fockMatrixLeftCreation m n j)) +
      (∑ j : Fin n, (fockMatrixMul n (a j)).comp (fockMatrixLeftCreation m n j).adjoint) := by
    simp only [fockMatrixSemicircularOp_def, ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
    abel
  rw [hsemi, hR_prod, lehnerTransform_def, fockMatrixMul_add, fockMatrixMul_add]; abel

/-- Upper bound for Lehner's right-edge formula: for every `Z.PosDef`,
`fockMatrixRightEdge a₀ a ≤ (isHermitian_lehnerTransform a₀ a hZ.isHermitian).maxEigenvalue`. -/
theorem fockMatrixRightEdge_le_maxEigenvalue_lehnerTransform {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.PosDef) :
    fockMatrixRightEdge a₀ a ≤
      (isHermitian_lehnerTransform a₀ a hZ.isHermitian).maxEigenvalue := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_unit_matrixFockHilbert m n
  refine csSup_le ⟨_, ψ₀, hψ₀, rfl⟩ ?_
  rintro r ⟨ψ, hψ, rfl⟩
  let S : Matrix (Fin m) (Fin m) ℂ := CFC.sqrt Z
  let R : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
    fockMatrixMul n S -
      ∑ j : Fin n, (fockMatrixMul n (S⁻¹ * a j)).comp (fockMatrixLeftCreation m n j)
  have hid := lehner_operator_identity a₀ ha hZ
  have hR_nonneg : 0 ≤ Complex.re ⟪ψ, (R.adjoint.comp R) ψ⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast; exact sq_nonneg _
  have hle_mul : Complex.re ⟪ψ, fockMatrixSemicircularOp a₀ a ψ⟫_ℂ ≤
      Complex.re ⟪ψ, fockMatrixMul n (lehnerTransform a₀ a Z) ψ⟫_ℂ := by
    have hsum := congrArg (fun T : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n ↦
      Complex.re ⟪ψ, T ψ⟫_ℂ) hid
    simp only [add_apply, inner_add_right, Complex.add_re] at hsum; linarith
  have heig := re_inner_fockMatrixMul_le_maxEigenvalue n
    (isHermitian_lehnerTransform a₀ a hZ.isHermitian) ψ
  rw [hψ, one_pow, mul_one] at heig
  exact hle_mul.trans heig

private lemma lehner_commutator_rightCreation {m n : ℕ}
    (a₀ : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (μ : ℝ) (j : Fin n) :
    let T : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
      (μ : ℂ) • ContinuousLinearMap.id ℂ _ - fockMatrixSemicircularOp a₀ a
    let V₀ := fockMatrixVacuumEmb m n
    T.comp (fockMatrixRightCreation m n j) - (fockMatrixRightCreation m n j).comp T =
      -((fockMatrixMul n (a j)).comp (V₀.comp V₀.adjoint)) := by
  intro T V₀
  let Rj := fockMatrixRightCreation m n j
  have hT_eq : T = fockMatrixMul n ((μ : ℂ) • 1 - a₀) -
      ∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint) := by
    simp only [T, fockMatrixSemicircularOp_def, fockMatrixMul_sub, fockMatrixMul_smul_one]; abel
  have h0 : (fockMatrixMul n ((μ : ℂ) • 1 - a₀)).comp Rj =
      Rj.comp (fockMatrixMul n ((μ : ℂ) • 1 - a₀)) :=
    fockMatrixMul_comm_rightCreation n _ j
  have hsum : (∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint)).comp Rj -
      Rj.comp (∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint)) =
      (fockMatrixMul n (a j)).comp (V₀.comp V₀.adjoint) := by
    rw [clm_sum_comp, clm_comp_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        ((fockMatrixMul n (a i)).comp
          (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint)).comp Rj -
        Rj.comp ((fockMatrixMul n (a i)).comp
          (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint)) =
        if i = j then (fockMatrixMul n (a j)).comp (V₀.comp V₀.adjoint) else 0 := by
      intro i; dsimp only [Rj]
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.comp_assoc, fockMatrixLeftCreation_comp_rightCreation,
        fockMatrixLeftCreation_adjoint]
      conv_lhs =>
        arg 1; arg 2
        rw [ContinuousLinearMap.comp_assoc, fockMatrixLeftAnnihilation_comp_rightCreation]
      rw [← ContinuousLinearMap.comp_assoc (fockMatrixMul n (a i))
          (fockMatrixRightCreation m n j) (fockMatrixLeftCreation m n i),
        fockMatrixMul_comm_rightCreation n (a i) j,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_add,
        ← ContinuousLinearMap.comp_assoc (fockMatrixMul n (a i))
          (fockMatrixRightCreation m n j) (fockMatrixLeftAnnihilation m n i),
        fockMatrixMul_comm_rightCreation n (a i) j,
        ContinuousLinearMap.comp_assoc]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, V₀]; abel
      · simp only [hij, ↓reduceIte, ContinuousLinearMap.comp_zero, add_zero]; abel
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hT_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h0]
  have hsub : (Rj.comp (fockMatrixMul n ((μ : ℂ) • 1 - a₀)) -
      (∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint)).comp Rj) -
      (Rj.comp (fockMatrixMul n ((μ : ℂ) • 1 - a₀)) -
      Rj.comp (∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint))) =
      -((∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint)).comp Rj -
      Rj.comp (∑ i : Fin n, (fockMatrixMul n (a i)).comp
        (fockMatrixLeftCreation m n i + (fockMatrixLeftCreation m n i).adjoint))) := by abel
  rw [hsub, hsum]

private lemma toEuclideanCLM_symm_comp {m : ℕ}
    (A B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (A.comp B) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A B

private lemma toEuclideanCLM_symm_id (m : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm

private lemma exists_posDef_lehnerTransform_eq_smul_one {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian)
    {μ : ℝ} (hμ : fockMatrixRightEdge a₀ a < μ) :
    ∃ Z : Matrix (Fin m) (Fin m) ℂ, Z.PosDef ∧
      lehnerTransform a₀ a Z = (μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  let T : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
    (μ : ℂ) • ContinuousLinearMap.id ℂ _ - fockMatrixSemicircularOp a₀ a
  obtain ⟨Tinv, hTTinv, hTinvT, hTinv_adj, δ, hδ, hTinv_coer⟩ :=
    exists_coercive_resolvent ha₀ ha hμ
  let V₀ := fockMatrixVacuumEmb m n
  let Wop : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    V₀.adjoint.comp (Tinv.comp V₀)
  let w : Matrix (Fin m) (Fin m) ℂ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm Wop
  have hw_herm : w.IsHermitian := by
    have hWop_adj : Wop.adjoint = Wop := by
      simp only [Wop, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        hTinv_adj, ContinuousLinearMap.comp_assoc]
    have hstar : Matrix.toEuclideanCLM (𝕜 := ℂ) wᴴ = Wop.adjoint := by
      rw [← Matrix.star_eq_conjTranspose, map_star,
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply]
      rfl
    have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) wᴴ = Matrix.toEuclideanCLM (𝕜 := ℂ) w := by
      rw [hstar, hWop_adj, (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective heq
  have hw_posDef : w.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hw_herm fun x hx ↦ ?_
    let u : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x
    have hu_pos : 0 < ‖u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h))
    have hinner : star x ⬝ᵥ w *ᵥ x = ⟪V₀ u, Tinv (V₀ u)⟫_ℂ := by
      have happ : Matrix.toEuclideanCLM (𝕜 := ℂ) w u = Wop u :=
        DFunLike.congr_fun ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply Wop) u
      have h1 : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) w u⟫_ℂ = star x ⬝ᵥ w *ᵥ x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      rw [← h1, happ]; simp [Wop, ContinuousLinearMap.adjoint_inner_right]
    have him : (⟪V₀ u, Tinv (V₀ u)⟫_ℂ).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      change star ⟪V₀ u, Tinv (V₀ u)⟫_ℂ = ⟪V₀ u, Tinv (V₀ u)⟫_ℂ
      rw [RCLike.star_def, inner_conj_symm, ← hTinv_adj,
        ContinuousLinearMap.adjoint_inner_left, hTinv_adj]
    rw [hinner, Complex.pos_iff]
    have hcoer := hTinv_coer (V₀ u)
    rw [fockMatrixVacuumEmb_norm] at hcoer
    exact ⟨lt_of_lt_of_le (mul_pos hδ hu_pos) hcoer, him.symm⟩
  have hW_R : ∀ j : Fin n,
      V₀.adjoint.comp (Tinv.comp ((fockMatrixRightCreation m n j).comp V₀)) =
        Wop.comp ((Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)).comp Wop) := by
    intro j; let Rj := fockMatrixRightCreation m n j
    have hconj := congrArg (fun M : MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n ↦
      V₀.adjoint.comp ((Tinv.comp (M.comp Tinv)).comp V₀))
      (lehner_commutator_rightCreation a₀ a μ j)
    have hLHS : V₀.adjoint.comp ((Tinv.comp ((T.comp Rj - Rj.comp T).comp Tinv)).comp V₀) =
        -V₀.adjoint.comp (Tinv.comp (Rj.comp V₀)) := by
      have hA : Tinv.comp ((T.comp Rj).comp Tinv) = Rj.comp Tinv := by
        rw [← ContinuousLinearMap.comp_assoc Tinv, ← ContinuousLinearMap.comp_assoc Tinv T Rj,
          hTinvT, ContinuousLinearMap.id_comp]
      have hB : Tinv.comp ((Rj.comp T).comp Tinv) = Tinv.comp Rj := by
        rw [ContinuousLinearMap.comp_assoc Rj T Tinv, hTTinv, ContinuousLinearMap.comp_id]
      have h0 : V₀.adjoint.comp (Rj.comp (Tinv.comp V₀)) = 0 := by
        rw [← ContinuousLinearMap.comp_assoc V₀.adjoint Rj,
          fockMatrixVacuumEmb_adjoint_comp_rightCreation, ContinuousLinearMap.zero_comp]
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hA, hB,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_assoc Rj Tinv V₀, h0, zero_sub,
        ContinuousLinearMap.comp_assoc Tinv Rj V₀]
    have hRHS : V₀.adjoint.comp
        ((Tinv.comp ((-((fockMatrixMul n (a j)).comp (V₀.comp V₀.adjoint))).comp Tinv)).comp V₀) =
        -(Wop.comp ((Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)).comp Wop)) := by
      simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_assoc]
      congr 1
      rw [← ContinuousLinearMap.comp_assoc (fockMatrixMul n (a j)) V₀,
        fockMatrixMul_comp_vacuumEmb, ContinuousLinearMap.comp_assoc]; rfl
    rw [hLHS, hRHS] at hconj; exact neg_inj.mp hconj
  have hTV₀ : T.comp V₀ =
      V₀.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) ((μ : ℂ) • 1 - a₀)) -
        ∑ j : Fin n, (fockMatrixRightCreation m n j).comp
          (V₀.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) (a j))) := by
    have hT_eq : T = fockMatrixMul n ((μ : ℂ) • 1 - a₀) -
        ∑ j : Fin n, (fockMatrixMul n (a j)).comp
          (fockMatrixLeftCreation m n j + (fockMatrixLeftCreation m n j).adjoint) := by
      simp only [T, fockMatrixSemicircularOp_def, fockMatrixMul_sub, fockMatrixMul_smul_one]; abel
    rw [hT_eq, ContinuousLinearMap.sub_comp, fockMatrixMul_comp_vacuumEmb, clm_sum_comp]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.add_comp,
      fockMatrixLeftCreation_adjoint, fockMatrixLeftAnnihilation_comp_vacuumEmb, add_zero,
      fockMatrixLeftCreation_comp_vacuumEmb, ← ContinuousLinearMap.comp_assoc,
      fockMatrixMul_comm_rightCreation, ContinuousLinearMap.comp_assoc,
      fockMatrixMul_comp_vacuumEmb]
  have hid_Wop : ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) =
      Wop.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) ((μ : ℂ) • 1 - a₀)) -
        ∑ j : Fin n, (Wop.comp ((Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)).comp Wop)).comp
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)) := by
    calc ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))
        = V₀.adjoint.comp V₀ := (fockMatrixVacuumEmb_adjoint_comp_self m n).symm
      _ = V₀.adjoint.comp ((Tinv.comp T).comp V₀) := by rw [hTinvT, ContinuousLinearMap.id_comp]
      _ = V₀.adjoint.comp (Tinv.comp (T.comp V₀)) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Wop.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) ((μ : ℂ) • 1 - a₀)) -
            ∑ j : Fin n,
              (V₀.adjoint.comp (Tinv.comp ((fockMatrixRightCreation m n j).comp V₀))).comp
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)) := by
          rw [hTV₀, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub,
            clm_comp_sum, clm_comp_sum]
          refine congrArg₂ (· - ·) (by simp [Wop, ContinuousLinearMap.comp_assoc]) ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [ContinuousLinearMap.comp_assoc]
      _ = Wop.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) ((μ : ℂ) • 1 - a₀)) -
            ∑ j : Fin n, (Wop.comp ((Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)).comp Wop)).comp
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hW_R j]
  have hw_eq : (1 : Matrix (Fin m) (Fin m) ℂ) =
      w * ((μ : ℂ) • 1 - a₀) - ∑ j : Fin n, w * a j * w * a j := by
    have hsymm := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm hid_Wop
    rw [toEuclideanCLM_symm_id, map_sub, toEuclideanCLM_symm_comp,
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply, map_sum] at hsymm
    have hsum_w : ∑ j : Fin n, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        ((Wop.comp ((Matrix.toEuclideanCLM (𝕜 := ℂ) (a j)).comp Wop)).comp
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (a j))) =
        ∑ j : Fin n, w * a j * w * a j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [toEuclideanCLM_symm_comp, toEuclideanCLM_symm_comp, toEuclideanCLM_symm_comp,
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply]
      change w * (a j * w) * a j = w * a j * w * a j; simp only [Matrix.mul_assoc]
    rw [hsum_w] at hsymm; exact hsymm
  refine ⟨w⁻¹, hw_posDef.inv, ?_⟩
  have hdet : IsUnit w.det := (Matrix.isUnit_iff_isUnit_det w).mp hw_posDef.isUnit
  have hw_inv_w : w⁻¹ * w = 1 := Matrix.nonsing_inv_mul w hdet
  have hw_inv_inv : (w⁻¹)⁻¹ = w := Matrix.nonsing_inv_nonsing_inv w hdet
  have hmul_left := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ w⁻¹ * M) hw_eq
  rw [Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc, hw_inv_w, Matrix.one_mul,
    Finset.mul_sum] at hmul_left
  have hsum_simp : ∑ j : Fin n, w⁻¹ * (w * a j * w * a j) =
      ∑ j : Fin n, a j * w * a j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc w⁻¹ * (w * a j * w * a j) = (w⁻¹ * w) * (a j * w * a j) := by simp only [Matrix.mul_assoc]
      _ = a j * w * a j := by rw [hw_inv_w, Matrix.one_mul]
  rw [hsum_simp] at hmul_left
  rw [lehnerTransform_def, hw_inv_inv, hmul_left]; abel

/-- **Lehner's right-edge formula**: for Hermitian `a₀` and `a₁, ..., aₙ` on
`ℂᵐ` (`m ≥ 1`), the right edge of `fockMatrixSemicircularOp a₀ a` equals
`inf_{Z > 0} λ_max(Z + a₀ + ∑ j, aⱼ Z⁻¹ aⱼ)`. -/
theorem fockMatrixRightEdge_eq_sInf {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    fockMatrixRightEdge a₀ a =
      sInf {r : ℝ | ∃ Z : Matrix (Fin m) (Fin m) ℂ, ∃ hZ : Z.PosDef,
        r = (isHermitian_lehnerTransform a₀ a hZ.isHermitian).maxEigenvalue} := by
  let S : Set ℝ := {r : ℝ | ∃ Z : Matrix (Fin m) (Fin m) ℂ, ∃ hZ : Z.PosDef,
    r = (isHermitian_lehnerTransform a₀ a hZ.isHermitian).maxEigenvalue}
  have hmem : ∀ μ : ℝ, fockMatrixRightEdge a₀ a < μ → μ ∈ S := by
    intro μ hμ; obtain ⟨Z, hZ, hleh⟩ := exists_posDef_lehnerTransform_eq_smul_one ha₀ ha hμ
    refine ⟨Z, hZ, ?_⟩
    rw [maxEigenvalue_congr hleh (isHermitian_lehnerTransform a₀ a hZ.isHermitian)
      (isHermitian_real_smul_one m μ), maxEigenvalue_real_smul_one]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨fockMatrixRightEdge a₀ a + 1, hmem _ (by linarith)⟩ ?_
    rintro r ⟨Z, hZ, rfl⟩; exact fockMatrixRightEdge_le_maxEigenvalue_lehnerTransform ha₀ ha hZ
  · by_contra! hlt
    change fockMatrixRightEdge a₀ a < sInf S at hlt
    have h1 : fockMatrixRightEdge a₀ a < (fockMatrixRightEdge a₀ a + sInf S) / 2 := by linarith
    have h2 : (fockMatrixRightEdge a₀ a + sInf S) / 2 < sInf S := by linarith
    have hbdd : BddBelow S := ⟨fockMatrixRightEdge a₀ a, by
      rintro r ⟨Z, hZ, rfl⟩; exact fockMatrixRightEdge_le_maxEigenvalue_lehnerTransform ha₀ ha hZ⟩
    exact absurd (csInf_le hbdd (hmem _ h1)) (not_le.mpr h2)

/-- Lower bound for Lehner's left-edge formula: for every `Z.PosDef`,
`(isHermitian_lehnerTransform a₀ a hZ.isHermitian.neg).minEigenvalue ≤ fockMatrixLeftEdge a₀ a`. -/
theorem minEigenvalue_lehnerTransform_le_fockMatrixLeftEdge {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.PosDef) :
    (isHermitian_lehnerTransform a₀ a hZ.isHermitian.neg).minEigenvalue ≤
      fockMatrixLeftEdge a₀ a := by
  have ha_neg : ∀ j, ((-a) j).IsHermitian := fun j ↦ (ha j).neg
  have hup := fockMatrixRightEdge_le_maxEigenvalue_lehnerTransform ha₀.neg ha_neg hZ
  rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg]
  have hM := isHermitian_lehnerTransform a₀ a hZ.isHermitian.neg
  rw [maxEigenvalue_congr (lehnerTransform_neg a₀ a Z)
    (isHermitian_lehnerTransform (-a₀) (-a) hZ.isHermitian ha₀.neg ha_neg)
    hM.neg, hM.maxEigenvalue_neg] at hup
  linarith

/-- **Lehner's left-edge formula**: for Hermitian `a₀` and `a₁, ..., aₙ` on
`ℂᵐ` (`m ≥ 1`), the left edge of `fockMatrixSemicircularOp a₀ a` equals
`sup_{Z > 0} λ_min(-Z + a₀ - ∑ j, aⱼ Z⁻¹ aⱼ)`. -/
theorem fockMatrixLeftEdge_eq_sSup {m n : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).IsHermitian) :
    fockMatrixLeftEdge a₀ a =
      sSup {r : ℝ | ∃ Z : Matrix (Fin m) (Fin m) ℂ, ∃ hZ : Z.PosDef,
        r = (isHermitian_lehnerTransform a₀ a hZ.isHermitian.neg).minEigenvalue} := by
  have ha_neg : ∀ j, ((-a) j).IsHermitian := fun j ↦ (ha j).neg
  have hneg_sInf : ∀ s : Set ℝ, -sInf s = sSup (-s) := fun s ↦ by
    have h := Real.sInf_neg (-s); rw [neg_neg] at h; linarith
  rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg,
    fockMatrixRightEdge_eq_sInf ha₀.neg ha_neg, hneg_sInf]
  congr 1; ext r
  simp only [Set.mem_neg, Set.mem_ofPred_eq]
  have hneg_eq : ∀ {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.PosDef),
      (isHermitian_lehnerTransform (-a₀) (-a) hZ.isHermitian ha₀.neg ha_neg).maxEigenvalue =
        -(isHermitian_lehnerTransform a₀ a hZ.isHermitian.neg).minEigenvalue := by
    intro Z hZ; have hM := isHermitian_lehnerTransform a₀ a hZ.isHermitian.neg
    rw [maxEigenvalue_congr (lehnerTransform_neg a₀ a Z)
      (isHermitian_lehnerTransform (-a₀) (-a) hZ.isHermitian ha₀.neg ha_neg)
      hM.neg, hM.maxEigenvalue_neg]
  exact ⟨fun ⟨Z, hZ, hr⟩ ↦ ⟨Z, hZ, by rw [hneg_eq hZ] at hr; linarith⟩,
    fun ⟨Z, hZ, hr⟩ ↦ ⟨Z, hZ, hr ▸ (hneg_eq hZ).symm⟩⟩

/-! ### Special cases (`n = 0` and `n = 1, m = 1`) -/

/-- For `n = 0` (pure matrix term `a₀ ⊗ 1`), the right edge reduces to `ha₀.maxEigenvalue`. -/
theorem fockMatrixRightEdge_fin_zero {m : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    (a : Fin 0 → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixRightEdge a₀ a = ha₀.maxEigenvalue := by
  have hop : fockMatrixSemicircularOp a₀ a = fockMatrixMul 0 a₀ := by
    simp [fockMatrixSemicircularOp_def]
  obtain ⟨ψ₀, hψ₀⟩ := exists_unit_matrixFockHilbert m 0
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ψ₀, hψ₀, rfl⟩ ?_
    rintro r ⟨ψ, hψ, rfl⟩
    rw [hop]; simpa [hψ] using re_inner_fockMatrixMul_le_maxEigenvalue 0 ha₀ ψ
  · obtain ⟨i, hi⟩ := ha₀.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u₀ : EuclideanSpace ℂ (Fin m) := ha₀.eigenvectorBasis i
    have hu₀ : ‖u₀‖ = 1 := ha₀.eigenvectorBasis.norm_eq_one i
    have hψ : ‖fockMatrixVacuumEmb m 0 u₀‖ = 1 := by rw [fockMatrixVacuumEmb_norm, hu₀]
    refine le_csSup (bddAbove_rayleighSet a₀ a) ⟨fockMatrixVacuumEmb m 0 u₀, hψ, ?_⟩
    rw [hop, ← ContinuousLinearMap.comp_apply, fockMatrixMul_comp_vacuumEmb,
      ContinuousLinearMap.comp_apply]
    have hu₀_eig : Matrix.toEuclideanCLM (𝕜 := ℂ) a₀ u₀ = (ha₀.eigenvalues i : ℂ) • u₀ := by
      apply WithLp.ofLp_injective 2; simpa [u₀] using ha₀.mulVec_eigenvectorBasis i
    rw [hu₀_eig, map_smul, inner_smul_right]
    change ha₀.maxEigenvalue = Complex.re ((ha₀.eigenvalues i : ℂ) *
      ⟪fockMatrixVacuumEmb m 0 u₀, fockMatrixVacuumEmb m 0 u₀⟫_ℂ)
    rw [inner_self_eq_norm_sq_to_K, hψ, hi]
    norm_cast; simp

/-- For `n = 0` (pure matrix term `a₀ ⊗ 1`), the left edge reduces to `ha₀.minEigenvalue`. -/
theorem fockMatrixLeftEdge_fin_zero {m : ℕ} [NeZero m]
    {a₀ : Matrix (Fin m) (Fin m) ℂ} (ha₀ : a₀.IsHermitian)
    (a : Fin 0 → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixLeftEdge a₀ a = ha₀.minEigenvalue := by
  rw [fockMatrixLeftEdge_eq_neg_fockMatrixRightEdge_neg,
    fockMatrixRightEdge_fin_zero ha₀.neg (-a), ha₀.maxEigenvalue_neg, neg_neg]

private lemma fin_one_posDef_decompose {Z : Matrix (Fin 1) (Fin 1) ℂ} (hZ : Z.PosDef) :
    ∃ z : ℝ, 0 < z ∧ Z = (z : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨Complex.re (Z 0 0), ?_, ?_⟩
  · have hpos := hZ.re_dotProduct_pos (x := fun _ ↦ (1 : ℂ)) (by simp [funext_iff])
    simpa [dotProduct, mulVec] using hpos
  · ext i j; fin_cases i; fin_cases j
    have hconj : star (Z 0 0) = Z 0 0 := congrFun (congrFun hZ.isHermitian.eq 0) 0
    simp [Complex.conj_eq_iff_re.mp hconj]

private lemma minEigenvalue_real_smul_one {m : ℕ} [NeZero m] (μ : ℝ) :
    (isHermitian_real_smul_one m μ).minEigenvalue = μ := by
  have h1 := (isHermitian_real_smul_one m μ).maxEigenvalue_neg
  have heq : -((μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
      ((-μ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by ext i j; simp
  rw [maxEigenvalue_congr heq (isHermitian_real_smul_one m μ).neg
    (isHermitian_real_smul_one m (-μ)), maxEigenvalue_real_smul_one] at h1
  linarith

private lemma fin_one_lehner_eval {ε z : ℝ} (hε : ε = 1 ∨ ε = -1) (hz : z ≠ 0) :
    lehnerTransform (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ 1)
      (((ε * z : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      ((ε * (z + z⁻¹) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε_inv : ε⁻¹ = ε := by rcases hε with rfl | rfl <;> norm_num
  have hmul : (ε * z) * (ε * z⁻¹) = 1 := by
    calc (ε * z) * (ε * z⁻¹) = (ε⁻¹ * ε) * (z * z⁻¹) := by rw [hε_inv]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hε_ne, mul_inv_cancel₀ hz, mul_one]
  have hinv : (((ε * z : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
      ((ε * z⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := rfl
    change ((ε * z : ℝ) : ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
      (((ε * z⁻¹ : ℝ) : ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1
    rw [h1, mul_one, mul_one]; exact_mod_cast hmul
  ext i j; fin_cases i; fin_cases j
  simp only [lehnerTransform_def, hinv, Matrix.add_apply, Fin.sum_univ_one,
    Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, one_mul, mul_one, add_zero]
  push_cast; ring

/-- Non-vacuity witness for `n = 1, m = 1`: the standard semicircular operator `ℓ + ℓ*` has
right edge `+2` (attained in Lehner's formula at `Z = 1`). -/
theorem fockMatrixRightEdge_semicircular_one :
    fockMatrixRightEdge (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ 1) = 2 := by
  have ha₀ : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := isHermitian_zero
  have ha : ∀ j : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℂ)).IsHermitian := fun _ ↦ isHermitian_one
  rw [fockMatrixRightEdge_eq_sInf ha₀ ha]
  have hge : ∀ Z : Matrix (Fin 1) (Fin 1) ℂ, ∀ hZ : Z.PosDef,
      2 ≤ (isHermitian_lehnerTransform 0 (fun _ : Fin 1 ↦ 1) hZ.isHermitian).maxEigenvalue := by
    intro Z hZ; obtain ⟨z, hz, rfl⟩ := fin_one_posDef_decompose hZ
    have hev := fin_one_lehner_eval (Or.inl rfl) hz.ne'; simp only [one_mul] at hev
    rw [maxEigenvalue_congr hev (isHermitian_lehnerTransform 0 (fun _ : Fin 1 ↦ 1) hZ.isHermitian)
      (isHermitian_real_smul_one 1 (z + z⁻¹)), maxEigenvalue_real_smul_one]
    have hsq : 0 ≤ (z - 1) ^ 2 := sq_nonneg (z - 1)
    have hmul : z * z⁻¹ = 1 := mul_inv_cancel₀ hz.ne'; nlinarith
  have hmem2 : (2 : ℝ) ∈ {r : ℝ | ∃ Z : Matrix (Fin 1) (Fin 1) ℂ, ∃ hZ : Z.PosDef,
      r = (isHermitian_lehnerTransform (0 : Matrix (Fin 1) (Fin 1) ℂ)
        (fun _ : Fin 1 ↦ 1) hZ.isHermitian).maxEigenvalue} := by
    refine ⟨1, Matrix.PosDef.one, ?_⟩
    have hev := fin_one_lehner_eval (Or.inl rfl) one_ne_zero
    simp only [one_mul, inv_one, Complex.ofReal_one, one_smul] at hev
    rw [maxEigenvalue_congr hev
      (isHermitian_lehnerTransform 0 (fun _ : Fin 1 ↦ 1) Matrix.PosDef.one.isHermitian)
      (isHermitian_real_smul_one 1 (1 + 1)), maxEigenvalue_real_smul_one]; norm_num
  exact le_antisymm (csInf_le ⟨2, fun _ ⟨Z, hZ, hr⟩ ↦ hr ▸ hge Z hZ⟩ hmem2)
    (le_csInf ⟨2, hmem2⟩ fun _ ⟨Z, hZ, hr⟩ ↦ hr ▸ hge Z hZ)

/-- Non-vacuity witness for `n = 1, m = 1`: the standard semicircular operator `ℓ + ℓ*` has
left edge `-2` (attained in Lehner's formula at `-Z = -1`). -/
theorem fockMatrixLeftEdge_semicircular_one :
    fockMatrixLeftEdge (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ 1) = -2 := by
  have ha₀ : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := isHermitian_zero
  have ha : ∀ j : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℂ)).IsHermitian := fun _ ↦ isHermitian_one
  rw [fockMatrixLeftEdge_eq_sSup ha₀ ha]
  have hle : ∀ Z : Matrix (Fin 1) (Fin 1) ℂ, ∀ hZ : Z.PosDef,
      (isHermitian_lehnerTransform 0 (fun _ : Fin 1 ↦ 1)
        hZ.isHermitian.neg).minEigenvalue ≤ -2 := by
    intro Z hZ; obtain ⟨z, hz, rfl⟩ := fin_one_posDef_decompose hZ
    have hnegZ : -((z : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (((-1 : ℝ) * z : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; simp
    have hev := hnegZ ▸ fin_one_lehner_eval (Or.inr rfl) hz.ne'
    rw [minEigenvalue_congr hev
      (isHermitian_lehnerTransform 0 (fun _ : Fin 1 ↦ 1) hZ.isHermitian.neg)
      (isHermitian_real_smul_one 1 (-1 * (z + z⁻¹))), minEigenvalue_real_smul_one]
    have hsq : 0 ≤ (z - 1) ^ 2 := sq_nonneg (z - 1)
    have hmul : z * z⁻¹ = 1 := mul_inv_cancel₀ hz.ne'; nlinarith
  have hmem2 : (-2 : ℝ) ∈ {r : ℝ | ∃ Z : Matrix (Fin 1) (Fin 1) ℂ, ∃ hZ : Z.PosDef,
      r = (isHermitian_lehnerTransform (0 : Matrix (Fin 1) (Fin 1) ℂ)
        (fun _ : Fin 1 ↦ 1) hZ.isHermitian.neg).minEigenvalue} := by
    refine ⟨1, Matrix.PosDef.one, ?_⟩
    have hneg1 : -(1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (((-1 : ℝ) * 1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; simp
    have hev := hneg1 ▸ fin_one_lehner_eval (Or.inr rfl) one_ne_zero
    rw [minEigenvalue_congr hev
      (isHermitian_lehnerTransform 0 (fun _ : Fin 1 ↦ 1) Matrix.PosDef.one.isHermitian.neg)
      (isHermitian_real_smul_one 1 (-1 * (1 + 1⁻¹))), minEigenvalue_real_smul_one]; norm_num
  exact le_antisymm (csSup_le ⟨-2, hmem2⟩ fun _ ⟨Z, hZ, hr⟩ ↦ hr ▸ hle Z hZ)
    (le_csSup ⟨-2, fun _ ⟨Z, hZ, hr⟩ ↦ hr ▸ hle Z hZ⟩ hmem2)

end ProbabilityTheory
