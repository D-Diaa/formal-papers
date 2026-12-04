module

public import PaperLib.Analysis.Spectral.CanonicalSystem.Herglotz
public import PaperLib.Analysis.Spectral.CanonicalSystem.TransferMatrix
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.Spectral.CanonicalSystem.MoebiusSphere
import PaperLib.Analysis.Spectral.CanonicalSystem.PolynomialTransfer
import PaperLib.Analysis.Spectral.CanonicalSystem.Rational
import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection

/-!
# de Branges Transfer-Matrix Comparability and Sharpness

This module declares de Branges' transfer-matrix comparability theorem for general normalized
transfer matrices $T_1, T_2$ of two-dimensional canonical systems (L. de Branges, 1968, Theorems 35
and 40; C. Remling, 2018, Theorems 5.2 and 6.1), derives its Möbius-action corollary, and
establishes the unconditional linear-singular base case and sharpness counterexamples under
standard Lean axioms:

1. **General de Branges comparability and Möbius-action corollary**:
   `PaperLib.CanonicalSystem.deBranges_transferMatrix_comparability` and its
   `@[megatheorem_corollary]` consequence
   `PaperLib.CanonicalSystem.transferMatrix_comparability_of_moebiusAct`.
2. **Unconditional linear-singular base case**:
   `PaperLib.CanonicalSystem.transferMatrix_comparability_linearSingularFactor`, proved under
   standard Lean axioms from polynomial transfer-matrix comparability.
3. **Sharpness counterexamples**:
   `PaperLib.CanonicalSystem.not_transferMatrix_comparability_without_intertwining` (dropping the
   intertwining Herglotz hypothesis) and
   `PaperLib.CanonicalSystem.not_transferMatrix_comparability_without_isTransferMatrixFun` (dropping
   `IsTransferMatrixFun` on the second factor while retaining `IsEntireRealSL2`, normalization
   at $0$, and Herglotz intertwining).

## Main declarations

* `PaperLib.CanonicalSystem.deBranges_transferMatrix_comparability`
* `PaperLib.CanonicalSystem.transferMatrix_comparability_of_moebiusAct`
* `PaperLib.CanonicalSystem.transferMatrix_comparability_linearSingularFactor`
* `PaperLib.CanonicalSystem.not_transferMatrix_comparability_without_intertwining`
* `PaperLib.CanonicalSystem.not_transferMatrix_comparability_without_isTransferMatrixFun`
-/

public section

open Matrix _root_.CanonicalSystem
open scoped ComplexOrder OnePoint

namespace PaperLib.CanonicalSystem

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

private lemma singularFactor_orthProjVec_e1 (p : Polynomial ℝ) (z : ℂ) :
    singularFactor p (orthProjVec ![1, 0]) z =
      Matrix.of ![![1, 0], ![Polynomial.aeval z p, 1]] := by
  rw [singularFactor_def]
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma singularFactor_orthProjVec_e2 (p : Polynomial ℝ) (z : ℂ) :
    singularFactor p (orthProjVec ![0, 1]) z =
      Matrix.of ![![1, -Polynomial.aeval z p], ![0, 1]] := by
  rw [singularFactor_def]
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma linearSingularFactor_e1_eq (L : ℝ) (z : ℂ) :
    linearSingularFactor L (orthProjVec ![1, 0]) z =
      Matrix.of ![![1, 0], ![(L : ℂ) * z, 1]] := by
  rw [linearSingularFactor_eq_singularFactor, singularFactor_orthProjVec_e1]
  simp

private lemma linearSingularFactor_e2_eq (L : ℝ) (z : ℂ) :
    linearSingularFactor L (orthProjVec ![0, 1]) z =
      Matrix.of ![![1, -((L : ℂ) * z)], ![0, 1]] := by
  rw [linearSingularFactor_eq_singularFactor, singularFactor_orthProjVec_e2]
  simp

/-- **de Branges Transfer-Matrix Comparability Theorem**: if $T_1, T_2 \in \mathcal{TM}$ are
normalized transfer matrices and $F, G \in \overline{\mathcal{F}}$ are generalized Herglotz
functions satisfying $T_2(\tau)^{-1} \cdot F(\tau) = T_1(\tau)^{-1} \cdot G(\tau)$ for all
$\tau \in \mathbb{H}$, then either $T_1 T_2^{-1} \in \mathcal{TM}$ or
$T_2 T_1^{-1} \in \mathcal{TM}$.

References: L. de Branges (1968), *Hilbert Spaces of Entire Functions*, Prentice-Hall, Theorems 35
and 40; C. Remling (2018), *Spectral Theory of Canonical Systems*, De Gruyter Studies in
Mathematics 70, Theorems 5.2 and 6.1. -/
megatheorem deBranges_transferMatrix_comparability {T₁ T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hT₁ : IsTransferMatrixFun T₁) (hT₂ : IsTransferMatrixFun T₂)
    {F G : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) (hG : IsHerglotz G)
    (hinter : ∀ τ : UpperHalfPlane,
      moebiusAct (T₂ τ)⁻¹ (F τ) = moebiusAct (T₁ τ)⁻¹ (G τ)) :
    IsTransferMatrixFun (fun z ↦ T₁ z * (T₂ z)⁻¹) ∨
      IsTransferMatrixFun (fun z ↦ T₂ z * (T₁ z)⁻¹)

/-- **Möbius-Action Form of de Branges Transfer-Matrix Comparability**: if
$T_1, T_2 \in \mathcal{TM}$ and $F, G \in \overline{\mathcal{F}}$ satisfy
$\bigl(T_1(\tau) T_2(\tau)^{-1}\bigr) \cdot F(\tau) = G(\tau)$ for all $\tau \in \mathbb{H}$,
then either $T_1 T_2^{-1} \in \mathcal{TM}$ or $T_2 T_1^{-1} \in \mathcal{TM}$. -/
@[megatheorem_corollary]
theorem transferMatrix_comparability_of_moebiusAct {T₁ T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hT₁ : IsTransferMatrixFun T₁) (hT₂ : IsTransferMatrixFun T₂)
    {F G : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) (hG : IsHerglotz G)
    (hact : ∀ τ : UpperHalfPlane, moebiusAct (T₁ τ * (T₂ τ)⁻¹) (F τ) = G τ) :
    IsTransferMatrixFun (fun z ↦ T₁ z * (T₂ z)⁻¹) ∨
      IsTransferMatrixFun (fun z ↦ T₂ z * (T₁ z)⁻¹) := by
  refine deBranges_transferMatrix_comparability hT₁ hT₂ hF hG fun τ ↦ ?_
  have hd₁ : (T₁ τ).det ≠ 0 := by
    simp [((isEntireRealSL2_iff _).mp ((isTransferMatrixFun_iff _).mp hT₁).1).2.1 τ]
  have hd₂ : (T₂ τ)⁻¹.det ≠ 0 := by
    simp [((isEntireRealSL2_iff _).mp ((isTransferMatrixFun_iff _).mp hT₂).1).2.1 τ]
  rw [← hact τ, moebiusAct_mul hd₁ hd₂, moebiusAct_inv_moebiusAct hd₁]

/-- **Linear Singular-Factor Base Case of Transfer-Matrix Comparability**: if
$L_1, L_2 \ge 0$, $P_1, P_2$ are rank-one real orthogonal projections, and
$F, G \in \overline{\mathcal{F}}$ satisfy
$T_{L_2, P_2}(\tau)^{-1} \cdot F(\tau) = T_{L_1, P_1}(\tau)^{-1} \cdot G(\tau)$ for all
$\tau \in \mathbb{H}$, then either $T_{L_1, P_1} T_{L_2, P_2}^{-1} \in \mathcal{TM}$ or
$T_{L_2, P_2} T_{L_1, P_1}^{-1} \in \mathcal{TM}$. -/
theorem transferMatrix_comparability_linearSingularFactor {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} (hP₁ : IsRankOneProj P₁) (hP₂ : IsRankOneProj P₂)
    {F G : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) (hG : IsHerglotz G)
    (hinter : ∀ τ : UpperHalfPlane,
      moebiusAct (linearSingularFactor L₂ P₂ τ)⁻¹ (F τ) =
        moebiusAct (linearSingularFactor L₁ P₁ τ)⁻¹ (G τ)) :
    IsTransferMatrixFun
        (fun z ↦ linearSingularFactor L₁ P₁ z * (linearSingularFactor L₂ P₂ z)⁻¹) ∨
      IsTransferMatrixFun
        (fun z ↦ linearSingularFactor L₂ P₂ z * (linearSingularFactor L₁ P₁ z)⁻¹) := by
  refine polynomial_transferMatrix_comparability
    ((isTransferMatrixFun_linearSingularFactor_iff hP₁).mpr hL₁)
    (hasRealPolyEntries_linearSingularFactor L₁ P₁)
    ((isTransferMatrixFun_linearSingularFactor_iff hP₂).mpr hL₂)
    (hasRealPolyEntries_linearSingularFactor L₂ P₂) hF hG fun τ ↦ ?_
  have hd₁ : (linearSingularFactor L₁ P₁ τ).det ≠ 0 := by
    simp [det_linearSingularFactor L₁ hP₁ τ]
  have hd₂ : (linearSingularFactor L₂ P₂ τ)⁻¹.det ≠ 0 := by
    simp [det_linearSingularFactor L₂ hP₂ τ]
  rw [moebiusAct_mul hd₁ hd₂, hinter τ, moebiusAct_moebiusAct_inv hd₁]

/-- **Sharpness without Intertwining**: there exist transfer matrices $T_1, T_2 \in \mathcal{TM}$
for which neither $T_1 T_2^{-1}$ nor $T_2 T_1^{-1}$ belongs to $\mathcal{TM}$. -/
theorem not_transferMatrix_comparability_without_intertwining :
    ∃ T₁ T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      IsTransferMatrixFun T₁ ∧ IsTransferMatrixFun T₂ ∧
        ¬ IsTransferMatrixFun (fun z ↦ T₁ z * (T₂ z)⁻¹) ∧
        ¬ IsTransferMatrixFun (fun z ↦ T₂ z * (T₁ z)⁻¹) := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := orthProjVec ![1, 0]
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := orthProjVec ![0, 1]
  have hP₁ : IsRankOneProj P₁ := isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 0))
  have hP₂ : IsRankOneProj P₂ := isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 1))
  let T₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := linearSingularFactor 1 P₁
  let T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := linearSingularFactor 1 P₂
  have hT₁ : IsTransferMatrixFun T₁ :=
    (isTransferMatrixFun_linearSingularFactor_iff hP₁).mpr zero_le_one
  have hT₂ : IsTransferMatrixFun T₂ :=
    (isTransferMatrixFun_linearSingularFactor_iff hP₂).mpr zero_le_one
  refine ⟨T₁, T₂, hT₁, hT₂, ?_, ?_⟩
  · intro h12
    let B : Matrix (Fin 2) (Fin 2) ℂ := T₁ Complex.I * (T₂ Complex.I)⁻¹
    have hB_det : B.det = 1 := by
      simp [B, T₁, T₂, Matrix.det_mul,
        det_linearSingularFactor 1 hP₁, det_linearSingularFactor 1 hP₂]
    have hpsd : (jFormMatrix B).PosSemidef :=
      ((isTransferMatrixFun_iff _).mp h12).2.2 Complex.I
        (by simp [UpperHalfPlane.upperHalfPlaneSet])
    have hmem : moebiusAct B⁻¹ (Complex.I : OnePoint ℂ) ∈ closedUpperHalfSphere :=
      (posSemidef_jFormMatrix_iff_closedUpperHalfSphere hB_det).mp hpsd (Complex.I : OnePoint ℂ)
        (by simp)
    have hBinv : B⁻¹ = T₂ Complex.I * (T₁ Complex.I)⁻¹ := by
      have hu₂ : IsUnit (T₂ Complex.I).det := by simp [T₂, det_linearSingularFactor 1 hP₂]
      rw [show B = T₁ Complex.I * (T₂ Complex.I)⁻¹ from rfl, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hu₂]
    have hmat : B⁻¹ = Matrix.of ![![0, -Complex.I], ![-Complex.I, 1]] := by
      rw [hBinv, show T₁ Complex.I = linearSingularFactor 1 P₁ Complex.I from rfl,
        show T₂ Complex.I = linearSingularFactor 1 P₂ Complex.I from rfl,
        linearSingularFactor_inv 1 hP₁, linearSingularFactor_e2_eq, linearSingularFactor_e1_eq]
      apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hval : moebiusAct B⁻¹ (Complex.I : OnePoint ℂ) =
        (((-Complex.I / 2 : ℂ) : ℂ) : OnePoint ℂ) := by
      rw [hmat, moebiusAct_coe]
      have hden : (-Complex.I : ℂ) * Complex.I + 1 = 2 := by
        rw [neg_mul, Complex.I_mul_I, neg_neg]; norm_num
      have hnum : (0 : ℂ) * Complex.I + -Complex.I = -Complex.I := by simp
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hden, hnum]
      rw [projSphere_of_snd_ne_zero (by simp)]
      simp
    rw [hval, coe_mem_closedUpperHalfSphere_iff] at hmem
    norm_num at hmem
  · intro h21
    let C : Matrix (Fin 2) (Fin 2) ℂ := T₂ Complex.I * (T₁ Complex.I)⁻¹
    have hC_det : C.det = 1 := by
      simp [C, T₁, T₂, Matrix.det_mul,
        det_linearSingularFactor 1 hP₁, det_linearSingularFactor 1 hP₂]
    have hpsd : (jFormMatrix C).PosSemidef :=
      ((isTransferMatrixFun_iff _).mp h21).2.2 Complex.I
        (by simp [UpperHalfPlane.upperHalfPlaneSet])
    have hmem : moebiusAct C⁻¹ (Complex.I : OnePoint ℂ) ∈ closedUpperHalfSphere :=
      (posSemidef_jFormMatrix_iff_closedUpperHalfSphere hC_det).mp hpsd (Complex.I : OnePoint ℂ)
        (by simp)
    have hCinv : C⁻¹ = T₁ Complex.I * (T₂ Complex.I)⁻¹ := by
      have hu₁ : IsUnit (T₁ Complex.I).det := by simp [T₁, det_linearSingularFactor 1 hP₁]
      rw [show C = T₂ Complex.I * (T₁ Complex.I)⁻¹ from rfl, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hu₁]
    have hmat : C⁻¹ = Matrix.of ![![1, Complex.I], ![Complex.I, 0]] := by
      rw [hCinv, show T₁ Complex.I = linearSingularFactor 1 P₁ Complex.I from rfl,
        show T₂ Complex.I = linearSingularFactor 1 P₂ Complex.I from rfl,
        linearSingularFactor_inv 1 hP₂, linearSingularFactor_e1_eq, linearSingularFactor_e2_eq]
      apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hval : moebiusAct C⁻¹ (Complex.I : OnePoint ℂ) =
        (((-2 * Complex.I : ℂ) : ℂ) : OnePoint ℂ) := by
      rw [hmat, moebiusAct_coe]
      have hden : Complex.I * Complex.I + 0 = -1 := by simp
      have hnum : (1 : ℂ) * Complex.I + Complex.I = 2 * Complex.I := by ring
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hden, hnum]
      rw [projSphere_of_snd_ne_zero (by simp)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_neg, div_one, OnePoint.coe_eq_coe]
      ring
    rw [hval, coe_mem_closedUpperHalfSphere_iff] at hmem
    norm_num at hmem

/-- **Sharpness without the Transfer-Matrix Property**: the comparability conclusion fails when
$T_2$ is only assumed to be an entire real $\mathrm{SL}(2)$ matrix function with $T_2(0) = I_2$
and Herglotz intertwining holds, rather than $T_2 \in \mathcal{TM}$. -/
theorem not_transferMatrix_comparability_without_isTransferMatrixFun :
    ∃ (T₁ T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (F G : UpperHalfPlane → OnePoint ℂ),
      IsTransferMatrixFun T₁ ∧ IsEntireRealSL2 T₂ ∧ T₂ 0 = 1 ∧
        IsHerglotz F ∧ IsHerglotz G ∧
        (∀ τ : UpperHalfPlane, moebiusAct (T₂ τ)⁻¹ (F τ) = moebiusAct (T₁ τ)⁻¹ (G τ)) ∧
        ¬ IsTransferMatrixFun (fun z ↦ T₁ z * (T₂ z)⁻¹) ∧
        ¬ IsTransferMatrixFun (fun z ↦ T₂ z * (T₁ z)⁻¹) := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := orthProjVec ![1, 0]
  have hP₁ : IsRankOneProj P₁ := isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 0))
  let T₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := linearSingularFactor 1 P₁
  let T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := singularFactor (Polynomial.X ^ 2) P₁
  let F : UpperHalfPlane → OnePoint ℂ := fun _ ↦ ((0 : ℂ) : OnePoint ℂ)
  let G : UpperHalfPlane → OnePoint ℂ := fun _ ↦ ((0 : ℂ) : OnePoint ℂ)
  have hT₁ : IsTransferMatrixFun T₁ :=
    (isTransferMatrixFun_linearSingularFactor_iff hP₁).mpr zero_le_one
  have hT₂ : IsEntireRealSL2 T₂ := isEntireRealSL2_singularFactor (Polynomial.X ^ 2) hP₁
  have hT₂0 : T₂ 0 = 1 := singularFactor_zero_eval (Polynomial.X ^ 2) P₁ (by simp)
  have hF : IsHerglotz F := isHerglotz_const (by simp)
  have hG : IsHerglotz G := isHerglotz_const (by simp)
  have hinter : ∀ τ : UpperHalfPlane,
      moebiusAct (T₂ τ)⁻¹ (F τ) = moebiusAct (T₁ τ)⁻¹ (G τ) := by
    intro τ
    have h₁ : moebiusAct (T₁ τ)⁻¹ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [show T₁ τ = linearSingularFactor 1 P₁ τ from rfl, linearSingularFactor_inv 1 hP₁,
        linearSingularFactor_e1_eq, moebiusAct_coe]
      simp [projSphere_def]
    have h₂ : moebiusAct (T₂ τ)⁻¹ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [show T₂ τ = singularFactor (Polynomial.X ^ 2) P₁ τ from rfl,
        singularFactor_inv (Polynomial.X ^ 2) hP₁, singularFactor_orthProjVec_e1, moebiusAct_coe]
      simp [projSphere_def]
    exact h₂.trans h₁.symm
  have hT₂_det : ∀ z : ℂ, (T₂ z).det = 1 := ((isEntireRealSL2_iff _).mp hT₂).2.1
  have hT₁_det : ∀ z : ℂ, (T₁ z).det = 1 := fun z ↦ det_linearSingularFactor 1 hP₁ z
  refine ⟨T₁, T₂, F, G, hT₁, hT₂, hT₂0, hF, hG, hinter, ?_, ?_⟩
  · intro h12
    let z : ℂ := 1 + Complex.I
    let B : Matrix (Fin 2) (Fin 2) ℂ := T₁ z * (T₂ z)⁻¹
    have hB_det : B.det = 1 := by simp [B, Matrix.det_mul, hT₁_det z, hT₂_det z]
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simp [z, UpperHalfPlane.upperHalfPlaneSet]
    have hpsd : (jFormMatrix B).PosSemidef := ((isTransferMatrixFun_iff _).mp h12).2.2 z hz
    have hmem : moebiusAct B⁻¹ ∞ ∈ closedUpperHalfSphere :=
      (posSemidef_jFormMatrix_iff_closedUpperHalfSphere hB_det).mp hpsd ∞
        infty_mem_closedUpperHalfSphere
    have hBinv : B⁻¹ = T₂ z * (T₁ z)⁻¹ := by
      have hu₂ : IsUnit (T₂ z).det := by simp [hT₂_det z]
      rw [show B = T₁ z * (T₂ z)⁻¹ from rfl, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hu₂]
    have hprod : T₂ z * (T₁ z)⁻¹ =
        singularFactor (Polynomial.X ^ 2 - Polynomial.C 1 * Polynomial.X) P₁ z := by
      rw [show T₁ z = linearSingularFactor 1 P₁ z from rfl,
        show T₂ z = singularFactor (Polynomial.X ^ 2) P₁ z from rfl,
        linearSingularFactor_eq_singularFactor, singularFactor_inv _ hP₁,
        singularFactor_mul_same _ _ hP₁, sub_eq_add_neg]
    have hval : moebiusAct B⁻¹ ∞ = ((-(1 + Complex.I) / 2 : ℂ) : OnePoint ℂ) := by
      rw [hBinv, hprod, singularFactor_orthProjVec_e1, moebiusAct_infty]
      have hden : Polynomial.aeval z
          ((Polynomial.X ^ 2 - Polynomial.C 1 * Polynomial.X : Polynomial ℝ)) =
          -1 + Complex.I := by
        simp only [map_sub, map_pow, map_one, one_mul, Polynomial.aeval_X, z]
        ring_nf; simp [Complex.I_sq]; ring
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hden]
      have hne : (-1 + Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      rw [projSphere_of_snd_ne_zero (by simpa using hne), OnePoint.coe_eq_coe]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [div_eq_iff hne]
      ring_nf; simp [Complex.I_sq]; ring
    rw [hval, coe_mem_closedUpperHalfSphere_iff] at hmem
    norm_num at hmem
  · intro h21
    let z : ℂ := -1 + Complex.I
    let C : Matrix (Fin 2) (Fin 2) ℂ := T₂ z * (T₁ z)⁻¹
    have hC_det : C.det = 1 := by simp [C, Matrix.det_mul, hT₁_det z, hT₂_det z]
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simp [z, UpperHalfPlane.upperHalfPlaneSet]
    have hpsd : (jFormMatrix C).PosSemidef := ((isTransferMatrixFun_iff _).mp h21).2.2 z hz
    have hmem : moebiusAct C⁻¹ ∞ ∈ closedUpperHalfSphere :=
      (posSemidef_jFormMatrix_iff_closedUpperHalfSphere hC_det).mp hpsd ∞
        infty_mem_closedUpperHalfSphere
    have hCinv : C⁻¹ = T₁ z * (T₂ z)⁻¹ := by
      have hu₁ : IsUnit (T₁ z).det := by simp [hT₁_det z]
      rw [show C = T₂ z * (T₁ z)⁻¹ from rfl, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hu₁]
    have hprod : T₁ z * (T₂ z)⁻¹ =
        singularFactor (Polynomial.C 1 * Polynomial.X - Polynomial.X ^ 2) P₁ z := by
      rw [show T₁ z = linearSingularFactor 1 P₁ z from rfl,
        show T₂ z = singularFactor (Polynomial.X ^ 2) P₁ z from rfl,
        linearSingularFactor_eq_singularFactor, singularFactor_inv _ hP₁,
        singularFactor_mul_same _ _ hP₁, sub_eq_add_neg]
    have hval : moebiusAct C⁻¹ ∞ = ((-(1 + 3 * Complex.I) / 10 : ℂ) : OnePoint ℂ) := by
      rw [hCinv, hprod, singularFactor_orthProjVec_e1, moebiusAct_infty]
      have hden : Polynomial.aeval z
          ((Polynomial.C 1 * Polynomial.X - Polynomial.X ^ 2 : Polynomial ℝ)) =
          -1 + 3 * Complex.I := by
        simp only [map_sub, map_pow, map_one, one_mul, Polynomial.aeval_X, z]
        ring_nf; simp [Complex.I_sq]; ring
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hden]
      have hne : (-1 + 3 * Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      rw [projSphere_of_snd_ne_zero (by simpa using hne), OnePoint.coe_eq_coe]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [div_eq_iff hne]
      ring_nf; simp [Complex.I_sq]; ring
    rw [hval, coe_mem_closedUpperHalfSphere_iff] at hmem
    norm_num at hmem

end PaperLib.CanonicalSystem
