module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.EndoscopicEmbeddings
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.TwistedNormMap
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Hyperbolic Decomposition and Congruences of Hermitian Forms for $U_{E/F}(n)$

This module establishes the hyperbolic normal forms, Witt hyperbolic extraction, and congruence
isomorphisms connecting the pinned quasi-split Hermitian form `scaledHermitianMatrix` to
orthogonal sums of $2 \times 2$ hyperbolic planes $\mathbb{H}^k$ and diagonal rank-$1$ forms
$\langle d \rangle$ over any separable quadratic field extension $E / F$ (in all characteristics,
including characteristic $2$), under standard Lean axioms.

## Main declarations

* **Trace surjectivity and skew units**: `UnitaryEndoscopy.exists_trace_eq_one`,
  `UnitaryEndoscopy.exists_skew_unit`.
* **Canonical hyperbolic and block-diagonal Hermitian forms**:
  `UnitaryEndoscopy.diag1Hermitian`, `UnitaryEndoscopy.hyperbolicHermMatrix`,
  `UnitaryEndoscopy.blockDiagHermitian`, `UnitaryEndoscopy.splitHyperbolicHermitian`,
  `UnitaryEndoscopy.oddQuasiSplitHermitian`,
  `UnitaryEndoscopy.exists_unitary_of_areHermitianCongruent`,
  `UnitaryEndoscopy.blockDiag_mem_unitaryGroup`,
  `UnitaryEndoscopy.areHermitianCongruent_scaledHermitian_even`,
  `UnitaryEndoscopy.areHermitianCongruent_scaledHermitian_odd`,
  `UnitaryEndoscopy.areHermitianCongruent_scale_split`,
  `UnitaryEndoscopy.areHermitianCongruent_one_neg_one_hyperbolic`.
* **Abstract $\sigma$-Hermitian spaces and Witt hyperbolic extraction**:
  `UnitaryEndoscopy.HermitianPairing`, `UnitaryEndoscopy.hermitianPairing_even_basis`,
  `UnitaryEndoscopy.hermitianPairing_odd_basis`, `UnitaryEndoscopy.herm_matrix_realization`.
-/

public section

open Matrix
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 1. Trace Surjectivity and Hyperbolic Matrix Congruences -/

section HyperbolicCongruence

/-- Over any separable quadratic extension $E / F$ with $\sigma \ne 1$, there exists $a_0 \in E$
satisfying $a_0 + \sigma(a_0) = 1$ (valid in all characteristics, including characteristic $2$). -/
theorem exists_trace_eq_one (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ∃ a₀ : E, a₀ + σ a₀ = 1 := by
  let θ : E := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
  have hθ : θ ∉ Set.range (algebraMap F E) :=
    (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec
  by_cases h0 : θ + σ θ = 0
  · have h2 : (2 : E) ≠ 0 := fun hchar ↦ by
      have hneg : -θ = θ :=
        (eq_neg_of_add_eq_zero_left (by rw [← two_mul, hchar, zero_mul])).symm
      have hsub : σ θ - θ = 0 := by
        calc σ θ - θ = σ θ + -θ := sub_eq_add_neg _ _
          _ = σ θ + θ := by rw [hneg]
          _ = 0 := by rw [add_comm, h0]
      exact Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ hsub
    refine ⟨(2 : E)⁻¹, ?_⟩
    rw [map_inv₀, map_ofNat]
    field_simp [h2]
    ring
  · refine ⟨θ * (θ + σ θ)⁻¹, ?_⟩
    have hσσ : σ (σ θ) = θ :=
      DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) θ
    have hfix : σ (θ + σ θ) = θ + σ θ := by rw [map_add, hσσ, add_comm]
    rw [map_mul, map_inv₀, hfix, ← add_mul, mul_inv_cancel₀ h0]

/-- Existence of a nonzero unit $\tau \in E^\times$ with $\sigma(\tau) = -\tau$ in every
characteristic. -/
theorem exists_skew_unit (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ∃ τ : Eˣ, σ (τ : E) = -(τ : E) := by
  by_cases h2 : (2 : E) = 0
  · refine ⟨1, ?_⟩
    have hneg : (-1 : E) = 1 :=
      (eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2, zero_mul])).symm
    simp [hneg]
  · let θ : E := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
    have hθ : θ ∉ Set.range (algebraMap F E) :=
      (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec
    have hne : θ - σ θ ≠ 0 := fun h0 ↦
      Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
        (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
    have hσσ : σ (σ θ) = θ :=
      DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) θ
    refine ⟨Units.mk0 (θ - σ θ) hne, ?_⟩
    rw [Units.val_mk0, map_sub, hσσ]
    ring

/-- Rank-$1$ nondegenerate $\sigma$-Hermitian matrix $\langle a \rangle$ for $a \ne 0$ with
$\sigma(a) = a$. -/
@[expose] def diag1Hermitian {E : Type*} [Field E] (σ : E →+* E) (a : E)
    (ha : σ a = a) (ha0 : a ≠ 0) : NondegHermitianMatrix σ 1 where
  mat := Matrix.of fun _ _ ↦ a
  hermitian := by ext i j; simp [ha]
  det_ne_zero := by simp [ha0]

theorem diag1Hermitian_mat {E : Type*} [Field E] (σ : E →+* E) (a : E)
    (ha : σ a = a) (ha0 : a ≠ 0) :
    (diag1Hermitian σ a ha ha0).mat = Matrix.of fun _ _ ↦ a := rfl

@[simp, grind =]
theorem diag1Hermitian_apply {E : Type*} [Field E] (σ : E →+* E) (a : E)
    (ha : σ a = a) (ha0 : a ≠ 0) (i j : Fin 1) :
    (diag1Hermitian σ a ha ha0).mat i j = a := rfl

/-- Standard $2 \times 2$ hyperbolic $\sigma$-Hermitian matrix
$\mathbb{H} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] def hyperbolicHermMatrix (E : Type*) [Field E] (σ : E →+* E) :
    NondegHermitianMatrix σ 2 where
  mat := !![0, (1 : E); 1, 0]
  hermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  det_ne_zero := by simp [Matrix.det_fin_two]

theorem hyperbolicHermMatrix_mat (E : Type*) [Field E] (σ : E →+* E) :
    (hyperbolicHermMatrix E σ).mat = !![0, (1 : E); 1, 0] := rfl

@[simp, grind =]
theorem hyperbolicHermMatrix_apply (E : Type*) [Field E] (σ : E →+* E) (i j : Fin 2) :
    (hyperbolicHermMatrix E σ).mat i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [hyperbolicHermMatrix]

/-- Orthogonal block-diagonal sum $H_1 \oplus H_2$ of nondegenerate $\sigma$-Hermitian matrices. -/
@[expose] def blockDiagHermitian {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (H₁ : NondegHermitianMatrix σ n₁) (H₂ : NondegHermitianMatrix σ n₂) :
    NondegHermitianMatrix σ (n₁ + n₂) where
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks H₁.mat 0 0 H₂.mat)
  hermitian := by
    ext i j
    change σ ((Matrix.fromBlocks H₁.mat 0 0 H₂.mat)
        (finSumFinEquiv.symm j) (finSumFinEquiv.symm i)) =
      (Matrix.fromBlocks H₁.mat 0 0 H₂.mat)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp only [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
      exact congrFun (congrFun H₁.hermitian _) _
    · simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    · simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    · simp only [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
      exact congrFun (congrFun H₂.hermitian _) _
  det_ne_zero := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero H₁.det_ne_zero H₂.det_ne_zero

theorem blockDiagHermitian_mat {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (H₁ : NondegHermitianMatrix σ n₁) (H₂ : NondegHermitianMatrix σ n₂) :
    (blockDiagHermitian H₁ H₂).mat =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H₁.mat 0 0 H₂.mat) :=
  rfl

@[simp, grind =]
theorem blockDiagHermitian_apply {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (H₁ : NondegHermitianMatrix σ n₁) (H₂ : NondegHermitianMatrix σ n₂) (x y : Fin (n₁ + n₂)) :
    (blockDiagHermitian H₁ H₂).mat x y =
      if h : (x : ℕ) < n₁ ∧ (y : ℕ) < n₁ then H₁.mat ⟨x.1, h.1⟩ ⟨y.1, h.2⟩
      else if h' : n₁ ≤ (x : ℕ) ∧ n₁ ≤ (y : ℕ) then
        H₂.mat ⟨x.1 - n₁, by omega⟩ ⟨y.1 - n₁, by omega⟩
      else 0 := by
  induction x using Fin.addCases <;> induction y using Fin.addCases
  · rw [dite_eq_left ⟨by simp, by simp⟩]
    simp [blockDiagHermitian, finSumFinEquiv_symm_apply_castAdd]
  · rw [dite_eq_right (by simp), dite_eq_right (by simp)]
    simp [blockDiagHermitian, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  · rw [dite_eq_right (by simp), dite_eq_right (by simp)]
    simp [blockDiagHermitian, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  · rw [dite_eq_right (by simp), dite_eq_left ⟨by simp, by simp⟩]
    simp [blockDiagHermitian, finSumFinEquiv_symm_apply_natAdd]

/-- Reindexing a nondegenerate $\sigma$-Hermitian matrix along an index equivalence `Fin m ≃ Fin n`.
-/
@[expose] def reindexHermitian {E : Type*} [Field E] {σ : E →+* E} {m n : ℕ}
    (e : Fin m ≃ Fin n) (H : NondegHermitianMatrix σ m) : NondegHermitianMatrix σ n where
  mat := Matrix.reindex e e H.mat
  hermitian := by
    ext i j
    change σ (H.mat (e.symm j) (e.symm i)) = H.mat (e.symm i) (e.symm j)
    exact congrFun (congrFun H.hermitian (e.symm i)) (e.symm j)
  det_ne_zero := by
    rw [Matrix.det_reindex_self]
    exact H.det_ne_zero

theorem reindexHermitian_mat {E : Type*} [Field E] {σ : E →+* E} {m n : ℕ}
    (e : Fin m ≃ Fin n) (H : NondegHermitianMatrix σ m) :
    (reindexHermitian e H).mat = Matrix.reindex e e H.mat := rfl

@[simp, grind =]
theorem reindexHermitian_apply {E : Type*} [Field E] {σ : E →+* E} {m n : ℕ}
    (e : Fin m ≃ Fin n) (H : NondegHermitianMatrix σ m) (i j : Fin n) :
    (reindexHermitian e H).mat i j = H.mat (e.symm i) (e.symm j) := rfl

/-- Split $k$-fold hyperbolic $\sigma$-Hermitian matrix $\mathbb{H}^k$ of size $2k \times 2k$. -/
@[expose] def splitHyperbolicHermitian (E : Type*) [Field E] (σ : E →+* E) :
    ∀ k : ℕ, NondegHermitianMatrix σ (2 * k)
  | 0 => ⟨0, by ext i; exact i.elim0, by simp⟩
  | k + 1 =>
    reindexHermitian (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))
      (blockDiagHermitian (hyperbolicHermMatrix E σ) (splitHyperbolicHermitian E σ k))

@[simp, grind =]
theorem splitHyperbolicHermitian_apply {E : Type*} [Field E] (σ : E →+* E) :
    ∀ (k : ℕ) (i j : Fin (2 * k)),
      (splitHyperbolicHermitian E σ k).mat i j =
        if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ (i : ℕ) % 2 ≠ (j : ℕ) % 2 then 1 else 0
  | 0, i, _ => i.elim0
  | k + 1, i, j => by
    let i0 : Fin (2 + 2 * k) := (finCongr (by omega : 2 + 2 * k = 2 * (k + 1))).symm i
    let j0 : Fin (2 + 2 * k) := (finCongr (by omega : 2 + 2 * k = 2 * (k + 1))).symm j
    have hi0 : (i0 : ℕ) = (i : ℕ) := rfl
    have hj0 : (j0 : ℕ) = (j : ℕ) := rfl
    change (blockDiagHermitian (hyperbolicHermMatrix E σ)
        (splitHyperbolicHermitian E σ k)).mat i0 j0 = _
    rw [blockDiagHermitian_apply]
    by_cases h1 : (i0 : ℕ) < 2 ∧ (j0 : ℕ) < 2
    · rw [dite_eq_left h1]
      have ha : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
      have hb : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [hyperbolicHermMatrix, hi0, hj0, ha, hb]
    · rw [dite_eq_right h1]
      by_cases h2 : 2 ≤ (i0 : ℕ) ∧ 2 ≤ (j0 : ℕ)
      · rw [dite_eq_left h2]
        have ih := splitHyperbolicHermitian_apply (E := E) σ k
          ⟨i0.1 - 2, by omega⟩ ⟨j0.1 - 2, by omega⟩
        have hdiv : ((i0 : ℕ) - 2) / 2 = ((j0 : ℕ) - 2) / 2 ↔ (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
        have hmod : ((i0 : ℕ) - 2) % 2 ≠ ((j0 : ℕ) - 2) % 2 ↔ (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by omega
        simpa [hdiv, hmod] using ih
      · rw [dite_eq_right h2]
        have hdiv : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
        rw [ite_eq_right (fun h ↦ hdiv h.1)]

/-- Odd-rank quasi-split $\sigma$-Hermitian matrix $\mathbb{H}^k \oplus \langle a \rangle$ of size
$(2k + 1) \times (2k + 1)$. -/
@[expose] def oddQuasiSplitHermitian (E : Type*) [Field E] (σ : E →+* E) (k : ℕ) (a : E)
    (ha : σ a = a) (ha0 : a ≠ 0) : NondegHermitianMatrix σ (2 * k + 1) :=
  blockDiagHermitian (splitHyperbolicHermitian E σ k) (diag1Hermitian σ a ha ha0)

theorem oddQuasiSplitHermitian_mat (E : Type*) [Field E] (σ : E →+* E) (k : ℕ) (a : E)
    (ha : σ a = a) (ha0 : a ≠ 0) :
    (oddQuasiSplitHermitian E σ k a ha ha0).mat =
      (blockDiagHermitian (splitHyperbolicHermitian E σ k) (diag1Hermitian σ a ha ha0)).mat :=
  rfl

@[simp, grind =]
theorem oddQuasiSplitHermitian_apply {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) (d : E)
    (hd : σ d = d) (hd0 : d ≠ 0) (x y : Fin (2 * m + 1)) :
    (oddQuasiSplitHermitian E σ m d hd hd0).mat x y =
      if (x : ℕ) < 2 * m ∧ (y : ℕ) < 2 * m then
        (if (x : ℕ) / 2 = (y : ℕ) / 2 ∧ (x : ℕ) % 2 ≠ (y : ℕ) % 2 then 1 else 0)
      else if (x : ℕ) = 2 * m ∧ (y : ℕ) = 2 * m then d else 0 := by
  rw [oddQuasiSplitHermitian, blockDiagHermitian_apply]
  by_cases h1 : (x : ℕ) < 2 * m ∧ (y : ℕ) < 2 * m
  · rw [dite_eq_left h1, ite_eq_left h1]
    exact splitHyperbolicHermitian_apply σ m ⟨x.1, h1.1⟩ ⟨y.1, h1.2⟩
  · rw [dite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (x : ℕ) = 2 * m ∧ (y : ℕ) = 2 * m
    · have h2' : 2 * m ≤ (x : ℕ) ∧ 2 * m ≤ (y : ℕ) := ⟨le_of_eq h2.1.symm, le_of_eq h2.2.symm⟩
      rw [dite_eq_left h2', ite_eq_left h2]
      simp [diag1Hermitian]
    · have h2' : ¬ (2 * m ≤ (x : ℕ) ∧ 2 * m ≤ (y : ℕ)) := fun h ↦ h2 ⟨by omega, by omega⟩
      rw [dite_eq_right h2', ite_eq_right h2]

/-- Congruence invariance of unitary groups: if $H_1 \sim H_2$, every element of $U(H_2)$
conjugates to an element of $U(H_1)$ with identical characteristic polynomial. -/
theorem exists_unitary_of_areHermitianCongruent {E : Type*} [Field E] {σ : E →+* E}
    {n : ℕ} {H₁ H₂ : NondegHermitianMatrix σ n} (hcong : AreHermitianCongruent σ H₁ H₂)
    {γ : GL (Fin n) E} (hγ : γ ∈ BruhatTits.unitaryGroup σ H₂.mat) :
    ∃ γ' ∈ BruhatTits.unitaryGroup σ H₁.mat,
      (γ' : Matrix (Fin n) (Fin n) E).charpoly = (γ : Matrix (Fin n) (Fin n) E).charpoly := by
  rcases (areHermitianCongruent_iff _ _ _).mp hcong with ⟨P, hP⟩
  refine ⟨P * γ * P⁻¹, ?_, ?_⟩
  · rw [BruhatTits.mem_unitaryGroup_iff] at hγ ⊢
    have hPinv : (P.1.map σ)ᵀ * H₁.mat * P.1 = H₂.mat := hP
    have h1P : P.1 * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hL : (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * (P.1.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, h1P,
        Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one]
    have hH2 : (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * H₂.mat *
        ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = H₁.mat := by
      rw [← hPinv]
      calc (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
            ((P.1.map σ)ᵀ * H₁.mat * P.1) * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
          = ((((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * (P.1.map σ)ᵀ) *
              H₁.mat * (P.1 * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) := by
              simp only [Matrix.mul_assoc]
        _ = H₁.mat := by rw [hL, h1P, Matrix.one_mul, Matrix.mul_one]
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul,
      Matrix.transpose_mul]
    calc ((((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
          ((γ.1.map σ)ᵀ * (P.1.map σ)ᵀ)) * H₁.mat *
          (P.1 * γ.1 * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))
        = (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
            ((γ.1.map σ)ᵀ * H₂.mat * γ.1) *
            ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
            rw [← hPinv]; simp only [Matrix.mul_assoc]
      _ = H₁.mat := by rw [hγ, hH2]
  · rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

private lemma reindex_mul {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ (fun x ↦ A (e.symm i) x * B x (e.symm j)) (fun _ ↦ rfl)

private lemma reindex_fromBlocks_mul {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (A₁ B₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ B₂ : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A₁ * B₁) 0 0 (A₂ * B₂)) := by
  rw [reindex_mul, Matrix.fromBlocks_multiply]
  simp

/-- Block-diagonal product $U(H_1) \times U(H_2) \hookrightarrow U(H_1 \oplus H_2)$ multiplies
characteristic polynomials. -/
theorem blockDiag_mem_unitaryGroup {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    {H₁ : NondegHermitianMatrix σ n₁} {H₂ : NondegHermitianMatrix σ n₂}
    {γ₁ : GL (Fin n₁) E} {γ₂ : GL (Fin n₂) E}
    (h₁ : γ₁ ∈ BruhatTits.unitaryGroup σ H₁.mat)
    (h₂ : γ₂ ∈ BruhatTits.unitaryGroup σ H₂.mat) :
    blockDiagGL E n₁ n₂ (γ₁, γ₂) ∈
        BruhatTits.unitaryGroup σ (blockDiagHermitian H₁ H₂).mat ∧
      ((blockDiagGL E n₁ n₂ (γ₁, γ₂) : GL (Fin (n₁ + n₂)) E) :
          Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E).charpoly =
        (γ₁ : Matrix (Fin n₁) (Fin n₁) E).charpoly *
          (γ₂ : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  rw [BruhatTits.mem_unitaryGroup_iff] at h₁ h₂
  constructor
  · rw [BruhatTits.mem_unitaryGroup_iff, coe_blockDiagGL]
    have hmap : ((Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks γ₁.1 0 0 γ₂.1)).map σ)ᵀ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (γ₁.1.map σ)ᵀ 0 0 (γ₂.1.map σ)ᵀ) := by
      ext i j
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    change _ * (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks H₁.mat 0 0 H₂.mat)) * _ = _
    rw [hmap, reindex_fromBlocks_mul, reindex_fromBlocks_mul, h₁, h₂]
    rfl
  · rw [coe_blockDiagGL, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Helper constructing congruence via a permutation and diagonal scaling. -/
private lemma areHermitianCongruent_of_perm_diag {F E : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {n : ℕ} (π : Fin n ≃ Fin n) (scale : Fin n → Eˣ)
    (H₁ H₂ : NondegHermitianMatrix σ.toRingHom n)
    (hmat : ∀ r s : Fin n,
      (scale s : E) * σ (scale r : E) * H₁.mat (π r) (π s) = H₂.mat r s) :
    AreHermitianCongruent σ.toRingHom H₁ H₂ := by
  let P : GL (Fin n) E := TauCeti.permutationGL (k := E) π * TauCeti.diagGL scale
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨P, ?_⟩
  ext r s
  have hP_col : ∀ a c : Fin n,
      (P : Matrix (Fin n) (Fin n) E) a c = if a = π c then (scale c : E) else 0 := fun a c ↦ by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c
      (fun m _ hm ↦ by simp [hm]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have h1π := TauCeti.coe_mul_permutationGL_apply (k := E) 1 π a c
    rw [one_mul, Units.val_one, Matrix.one_apply] at h1π
    rw [TauCeti.diagGL_coe, Matrix.diagonal_apply_eq, h1π]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (π s)
    (fun j _ hj ↦ by simp [hP_col j s, hj]) (fun hs ↦ absurd (Finset.mem_univ _) hs)]
  simp only [hP_col (π s) s, ↓reduceIte]
  rw [Matrix.mul_apply, Finset.sum_eq_single (π r)
    (fun x _ hx ↦ by simp [Matrix.transpose_apply, Matrix.map_apply, hP_col x r, hx])
    (fun hr ↦ absurd (Finset.mem_univ _) hr)]
  simp only [Matrix.transpose_apply, Matrix.map_apply, hP_col (π r) r, ↓reduceIte]
  have hsc : σ.toRingHom (scale r : E) = σ (scale r : E) := rfl
  rw [hsc, ← hmat r s]; ring

private lemma neg_one_pow_eq_of_add_even {R : Type*} [Ring R] {a b m : ℕ} (h : a + b = 2 * m) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have h1 : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, h, pow_mul, neg_one_sq, one_pow]
  have h2 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  exact ((IsUnit.neg isUnit_one).pow b).mul_right_cancel (h1.trans h2.symm)

/-- Every even-rank `scaledHermitianMatrix` is congruent to `splitHyperbolicHermitian`. -/
theorem areHermitianCongruent_scaledHermitian_even (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}
    (k : ℕ) {τ : Eˣ} (hτ : σ (τ : E) = -(τ : E)) :
    let H : NondegHermitianMatrix σ.toRingHom (2 * k) :=
      { mat := scaledHermitianMatrix E (2 * k) (τ : E)
        hermitian := isHermitian_scaledHermitianMatrix E (2 * k) hτ
        det_ne_zero := by
          rw [scaledHermitianMatrix_def, Matrix.det_smul, Fintype.card_fin]
          refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero τ))) ?_
          rw [← coe_pinnedAntidiagGL]
          exact ((Matrix.isUnit_iff_isUnit_det _).mp (pinnedAntidiagGL E (2 * k)).isUnit).ne_zero }
    AreHermitianCongruent σ.toRingHom H (splitHyperbolicHermitian E σ.toRingHom k) := by
  intro H
  let πFun : Fin (2 * k) → Fin (2 * k) := fun r ↦
    if r.1 % 2 = 0 then ⟨r.1 / 2, by omega⟩ else ⟨2 * k - 1 - r.1 / 2, by omega⟩
  have hπ_inj : Function.Injective πFun := fun r s hrs ↦ by
    apply Fin.ext; dsimp only [πFun] at hrs
    split_ifs at hrs with hr hs <;> have hrv := congrArg Fin.val hrs <;> dsimp only at hrv <;> omega
  let π : Fin (2 * k) ≃ Fin (2 * k) :=
    Equiv.ofBijective πFun ((Finite.injective_iff_bijective).mp hπ_inj)
  have ha_ne : ∀ i : ℕ, (τ : E) ^ (2 * k - 1) * (-1 : E) ^ i ≠ 0 := fun i ↦
    mul_ne_zero (pow_ne_zero _ (Units.ne_zero τ)) (pow_ne_zero _ (by norm_num))
  let scale : Fin (2 * k) → Eˣ := fun r ↦
    if r.1 % 2 = 0 then (Units.mk0 (σ ((τ : E) ^ (2 * k - 1) * (-1 : E) ^ (r.1 / 2)))
      ((map_ne_zero σ.toRingHom).mpr (ha_ne _)))⁻¹ else 1
  refine areHermitianCongruent_of_perm_diag π scale H _ (fun r s ↦ ?_)
  have hσσ : ∀ x : E, σ (σ x) = x := fun x ↦
    DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) x
  have hπ_eq : ∀ x : Fin (2 * k), π x = πFun x := fun x ↦ rfl
  rw [hπ_eq r, hπ_eq s, splitHyperbolicHermitian_apply]
  change (scale s : E) * σ (scale r : E) *
      scaledHermitianMatrix E (2 * k) (τ : E) (πFun r) (πFun s) = _
  rw [scaledHermitianMatrix_apply]
  have hrev_iff :
      πFun s = Fin.rev (πFun r) ↔ (r : ℕ) / 2 = (s : ℕ) / 2 ∧ (r : ℕ) % 2 ≠ (s : ℕ) % 2 := by
    dsimp only [πFun]; constructor
    · intro h; have hv := congrArg Fin.val h; simp only [Fin.val_rev] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    · rintro ⟨hdiv, hmod⟩; apply Fin.ext; simp only [Fin.val_rev]
      split_ifs <;> dsimp only <;> omega
  by_cases hcond : (r : ℕ) / 2 = (s : ℕ) / 2 ∧ (r : ℕ) % 2 ≠ (s : ℕ) % 2
  · rw [ite_eq_left (hrev_iff.mpr hcond), ite_eq_left hcond]
    rcases hcond with ⟨hdiv, hmod⟩
    by_cases hr0 : (r : ℕ) % 2 = 0
    · have hs0 : (s : ℕ) % 2 ≠ 0 := by omega
      have hsc_r : (scale r : E) = (σ ((τ : E) ^ (2 * k - 1) * (-1 : E) ^ (r.1 / 2)))⁻¹ := by
        simp [scale, hr0]
      have hsc_s : (scale s : E) = 1 := by simp [scale, hs0]
      have hπr : (πFun r : ℕ) = r.1 / 2 := by simp [πFun, hr0]
      rw [hsc_r, hsc_s, one_mul, hπr, map_inv₀, hσσ, inv_mul_cancel₀ (ha_ne _)]
    · have hs0 : (s : ℕ) % 2 = 0 := by omega
      have hsc_r : (scale r : E) = 1 := by simp [scale, hr0]
      have hsc_s : (scale s : E) = (σ ((τ : E) ^ (2 * k - 1) * (-1 : E) ^ (s.1 / 2)))⁻¹ := by
        simp [scale, hs0]
      have hπr : (πFun r : ℕ) = 2 * k - 1 - r.1 / 2 := by simp [πFun, hr0]
      have hsig_val : σ ((τ : E) ^ (2 * k - 1) * (-1 : E) ^ (s.1 / 2)) =
          (τ : E) ^ (2 * k - 1) * (-1 : E) ^ (πFun r : ℕ) := by
        rw [map_mul, map_pow, hτ, map_pow, map_neg, map_one, neg_pow,
          mul_comm ((-1 : E) ^ (2 * k - 1)), mul_assoc, ← pow_add]
        rw [neg_one_pow_eq_of_add_even (by rw [hπr, hdiv]; omega :
          (2 * k - 1) + s.1 / 2 + (πFun r : ℕ) = 2 * (2 * k - 1))]
      rw [hsc_r, hsc_s, map_one, mul_one, hsig_val, inv_mul_cancel₀ (ha_ne _)]
  · rw [ite_eq_right (mt hrev_iff.mp hcond), ite_eq_right hcond, mul_zero]

/-- Every odd-rank `scaledHermitianMatrix` is congruent to `oddQuasiSplitHermitian`. -/
theorem areHermitianCongruent_scaledHermitian_odd (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}
    (k : ℕ) {τ : Eˣ} (hτ : σ (τ : E) = -(τ : E)) :
    let d : E := (τ : E) ^ (2 * k) * (-1 : E) ^ k
    have hd : σ.toRingHom d = d := by
      dsimp only [d]
      change σ ((τ : E) ^ (2 * k) * (-1 : E) ^ k) = (τ : E) ^ (2 * k) * (-1 : E) ^ k
      rw [map_mul, map_pow, hτ, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul, map_pow,
        map_neg, map_one]
    have hd0 : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (Units.ne_zero τ)) (pow_ne_zero _ (by norm_num))
    let H : NondegHermitianMatrix σ.toRingHom (2 * k + 1) :=
      { mat := scaledHermitianMatrix E (2 * k + 1) (τ : E)
        hermitian := isHermitian_scaledHermitianMatrix E (2 * k + 1) hτ
        det_ne_zero := by
          rw [scaledHermitianMatrix_def, Matrix.det_smul, Fintype.card_fin]
          refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero τ))) ?_
          rw [← coe_pinnedAntidiagGL]
          exact ((Matrix.isUnit_iff_isUnit_det _).mp
            (pinnedAntidiagGL E (2 * k + 1)).isUnit).ne_zero }
    AreHermitianCongruent σ.toRingHom H (oddQuasiSplitHermitian E σ.toRingHom k d hd hd0) := by
  intro d hd hd0 H
  let πFun : Fin (2 * k + 1) → Fin (2 * k + 1) := fun r ↦
    if r.1 = 2 * k then ⟨k, by omega⟩
    else if r.1 % 2 = 0 then ⟨r.1 / 2, by omega⟩ else ⟨2 * k - r.1 / 2, by omega⟩
  have hπ_inj : Function.Injective πFun := fun r s hrs ↦ by
    apply Fin.ext; dsimp only [πFun] at hrs
    split_ifs at hrs with hr1 hr2 hs1 hs2 <;>
      have hrv := congrArg Fin.val hrs <;> dsimp only at hrv <;> omega
  let π : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
    Equiv.ofBijective πFun ((Finite.injective_iff_bijective).mp hπ_inj)
  have ha_ne : ∀ i : ℕ, (τ : E) ^ (2 * k) * (-1 : E) ^ i ≠ 0 := fun i ↦
    mul_ne_zero (pow_ne_zero _ (Units.ne_zero τ)) (pow_ne_zero _ (by norm_num))
  let scale : Fin (2 * k + 1) → Eˣ := fun r ↦
    if r.1 = 2 * k then 1
    else if r.1 % 2 = 0 then
      (Units.mk0 (σ ((τ : E) ^ (2 * k) * (-1 : E) ^ (r.1 / 2)))
        ((map_ne_zero σ.toRingHom).mpr (ha_ne _)))⁻¹
    else 1
  refine areHermitianCongruent_of_perm_diag π scale H _ (fun r s ↦ ?_)
  have hσσ : ∀ x : E, σ (σ x) = x := fun x ↦
    DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) x
  have hπ_eq : ∀ x : Fin (2 * k + 1), π x = πFun x := fun x ↦ rfl
  rw [hπ_eq r, hπ_eq s]
  change (scale s : E) * σ (scale r : E) *
      scaledHermitianMatrix E (2 * k + 1) (τ : E) (πFun r) (πFun s) = _
  rw [scaledHermitianMatrix_apply, oddQuasiSplitHermitian_apply]
  have hrev_iff : πFun s = Fin.rev (πFun r) ↔
      ((r : ℕ) < 2 * k ∧ (s : ℕ) < 2 * k ∧ (r : ℕ) / 2 = (s : ℕ) / 2 ∧
        (r : ℕ) % 2 ≠ (s : ℕ) % 2) ∨ ((r : ℕ) = 2 * k ∧ (s : ℕ) = 2 * k) := by
    dsimp only [πFun]; constructor
    · intro h; have hv := congrArg Fin.val h; simp only [Fin.val_rev] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    · intro h; apply Fin.ext; simp only [Fin.val_rev]; split_ifs <;> dsimp only <;> omega
  by_cases h1 : (r : ℕ) < 2 * k ∧ (s : ℕ) < 2 * k
  · rw [ite_eq_left h1]
    have hrne : (r : ℕ) ≠ 2 * k := by omega
    have hsne : (s : ℕ) ≠ 2 * k := by omega
    by_cases hcond : (r : ℕ) / 2 = (s : ℕ) / 2 ∧ (r : ℕ) % 2 ≠ (s : ℕ) % 2
    · have hrev : πFun s = Fin.rev (πFun r) := hrev_iff.mpr (Or.inl ⟨h1.1, h1.2, hcond⟩)
      rw [ite_eq_left hrev, ite_eq_left hcond]
      by_cases hr0 : (r : ℕ) % 2 = 0
      · have hs0 : (s : ℕ) % 2 ≠ 0 := by omega
        have hsc_r : (scale r : E) = (σ ((τ : E) ^ (2 * k) * (-1 : E) ^ (r.1 / 2)))⁻¹ := by
          simp [scale, hrne, hr0]
        have hsc_s : (scale s : E) = 1 := by simp [scale, hsne, hs0]
        have hπr : (πFun r : ℕ) = r.1 / 2 := by simp [πFun, hrne, hr0]
        rw [hsc_r, hsc_s, one_mul, hπr, map_inv₀, hσσ, Nat.add_sub_cancel,
          inv_mul_cancel₀ (ha_ne _)]
      · have hs0 : (s : ℕ) % 2 = 0 := by omega
        have hsc_r : (scale r : E) = 1 := by simp [scale, hrne, hr0]
        have hsc_s : (scale s : E) = (σ ((τ : E) ^ (2 * k) * (-1 : E) ^ (s.1 / 2)))⁻¹ := by
          simp [scale, hsne, hs0]
        have hπr : (πFun r : ℕ) = 2 * k - r.1 / 2 := by simp [πFun, hrne, hr0]
        have hsig_val : σ ((τ : E) ^ (2 * k) * (-1 : E) ^ (s.1 / 2)) =
            (τ : E) ^ (2 * k) * (-1 : E) ^ (πFun r : ℕ) := by
          rw [map_mul, map_pow, hτ, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul,
            map_pow, map_neg, map_one]
          rw [neg_one_pow_eq_of_add_even (by rw [hπr, hcond.1]; omega :
            s.1 / 2 + (πFun r : ℕ) = 2 * k)]
        rw [hsc_r, hsc_s, map_one, mul_one, hsig_val, Nat.add_sub_cancel,
          inv_mul_cancel₀ (ha_ne _)]
    · have hrev : πFun s ≠ Fin.rev (πFun r) := fun h ↦ by
        rcases hrev_iff.mp h with ⟨_, _, hr_eq⟩ | ⟨hre, _⟩
        · exact hcond hr_eq
        · exact hrne hre
      rw [ite_eq_right hrev, ite_eq_right hcond, mul_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : (r : ℕ) = 2 * k ∧ (s : ℕ) = 2 * k
    · have hrev : πFun s = Fin.rev (πFun r) := hrev_iff.mpr (Or.inr h2)
      rw [ite_eq_left hrev, ite_eq_left h2]
      have hsc_r : (scale r : E) = 1 := by simp [scale, h2.1]
      have hsc_s : (scale s : E) = 1 := by simp [scale, h2.2]
      have hπr : (πFun r : ℕ) = k := by simp [πFun, h2.1]
      rw [hsc_r, hsc_s, map_one, mul_one, one_mul, hπr, Nat.add_sub_cancel]
    · have hrev : πFun s ≠ Fin.rev (πFun r) := fun h ↦ by
        rcases hrev_iff.mp h with ⟨hrl, hsl, _, _⟩ | heq
        · exact h1 ⟨hrl, hsl⟩
        · exact h2 heq
      rw [ite_eq_right hrev, ite_eq_right h2, mul_zero]

/-- Scaling `splitHyperbolicHermitian` by an $F^\times$-scalar $s$ gives a congruent form. -/
theorem areHermitianCongruent_scale_split {E : Type*} [Field E] {σ : E →+* E}
    {k : ℕ} {s : Eˣ} (hs : σ (s : E) = (s : E)) :
    let H : NondegHermitianMatrix σ (2 * k) :=
      { mat := (s : E) • (splitHyperbolicHermitian E σ k).mat
        hermitian := by
          ext i j
          simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            map_mul, hs]
          congr 1; exact congrFun (congrFun (splitHyperbolicHermitian E σ k).hermitian i) j
        det_ne_zero := by
          rw [Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero _ s.ne_zero)
            (splitHyperbolicHermitian E σ k).det_ne_zero }
    AreHermitianCongruent σ H (splitHyperbolicHermitian E σ k) := by
  intro H
  let d : Fin (2 * k) → Eˣ := fun i ↦ if i.1 % 2 = 0 then s⁻¹ else 1
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨TauCeti.diagGL d, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j
    (fun m _ hm ↦ by simp [hm]) (fun hj ↦ absurd (Finset.mem_univ _) hj)]
  rw [Matrix.mul_apply, Finset.sum_eq_single i
    (fun m _ hm ↦ by simp [Matrix.transpose_apply, hm]) (fun hi ↦ absurd (Finset.mem_univ _) hi)]
  simp only [Matrix.transpose_apply, Matrix.map_apply, TauCeti.diagGL_coe,
    Matrix.diagonal_apply_eq]
  change σ (d i : E) * ((s : E) * (splitHyperbolicHermitian E σ k).mat i j) *
      (d j : E) = (splitHyperbolicHermitian E σ k).mat i j
  rw [splitHyperbolicHermitian_apply]
  split_ifs with h
  · rcases h with ⟨_, _⟩
    by_cases hi0 : (i : ℕ) % 2 = 0
    · have hj0 : (j : ℕ) % 2 ≠ 0 := by omega
      have hdi : (d i : E) = (s : E)⁻¹ := by simp [d, hi0]
      have hdj : (d j : E) = 1 := by simp [d, hj0]
      rw [hdi, hdj, map_inv₀, hs, mul_one, mul_one, inv_mul_cancel₀ s.ne_zero]
    · have hj0 : (j : ℕ) % 2 = 0 := by omega
      have hdi : (d i : E) = 1 := by simp [d, hi0]
      have hdj : (d j : E) = (s : E)⁻¹ := by simp [d, hj0]
      rw [hdi, hdj, map_one, one_mul, mul_one, mul_inv_cancel₀ s.ne_zero]
  · simp

/-- Congruence invariance for `blockDiagHermitian`. -/
theorem areHermitianCongruent_blockDiag {E : Type*} [Field E] {σ : E →+* E}
    {n₁ n₂ : ℕ} {H₁ H₁' : NondegHermitianMatrix σ n₁}
    {H₂ H₂' : NondegHermitianMatrix σ n₂}
    (h₁ : AreHermitianCongruent σ H₁ H₁') (h₂ : AreHermitianCongruent σ H₂ H₂') :
    AreHermitianCongruent σ (blockDiagHermitian H₁ H₂) (blockDiagHermitian H₁' H₂') := by
  rcases (areHermitianCongruent_iff _ _ _).mp h₁ with ⟨P₁, hP₁⟩
  rcases (areHermitianCongruent_iff _ _ _).mp h₂ with ⟨P₂, hP₂⟩
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨blockDiagGL E n₁ n₂ (P₁, P₂), ?_⟩
  change (((blockDiagGL E n₁ n₂ (P₁, P₂)).1).map σ)ᵀ * (blockDiagHermitian H₁ H₂).mat *
      (blockDiagGL E n₁ n₂ (P₁, P₂)).1 = (blockDiagHermitian H₁' H₂').mat
  have hmap : (((blockDiagGL E n₁ n₂ (P₁, P₂)).1).map σ)ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (P₁.1.map σ)ᵀ 0 0 (P₂.1.map σ)ᵀ) := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [coe_blockDiagGL, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  rw [hmap, coe_blockDiagGL]
  change _ * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks H₁.mat 0 0 H₂.mat) * _ = _
  rw [reindex_fromBlocks_mul, reindex_fromBlocks_mul, hP₁, hP₂]
  rfl

/-- Isometry $\langle 1 \rangle \oplus \langle -1 \rangle \sim \mathbb{H}$ valid in all
characteristics (using `(1, 1)` as isotropic vector). -/
theorem areHermitianCongruent_one_neg_one_hyperbolic (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    AreHermitianCongruent σ.toRingHom
      (blockDiagHermitian (diag1Hermitian σ.toRingHom 1 (map_one _) one_ne_zero)
        (diag1Hermitian σ.toRingHom (-1) (by simp) (neg_ne_zero.mpr one_ne_zero)))
      (hyperbolicHermMatrix E σ.toRingHom) := by
  obtain ⟨c, hc⟩ := exists_trace_eq_one F E hσ
  let Pm : Matrix (Fin 2) (Fin 2) E := !![1, 1 - c; 1, -c]
  have hdet : Pm.det = -1 := by rw [Matrix.det_fin_two]; simp [Pm]; ring
  have hunit : IsUnit Pm :=
    Matrix.isUnit_iff_isUnit_det Pm |>.mpr (by rw [hdet]; exact isUnit_one.neg)
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨hunit.unit, ?_⟩
  ext i j
  let Hdiag := blockDiagHermitian (diag1Hermitian σ.toRingHom 1 (map_one _) one_ne_zero)
    (diag1Hermitian σ.toRingHom (-1) (by simp) (neg_ne_zero.mpr one_ne_zero))
  have h00 : Hdiag.mat 0 0 = 1 := by
    rw [blockDiagHermitian_apply, dite_eq_left (by decide)]; rw [diag1Hermitian_apply]
  have h01 : Hdiag.mat 0 1 = 0 := by
    rw [blockDiagHermitian_apply, dite_eq_right (by decide), dite_eq_right (by decide)]
  have h10 : Hdiag.mat 1 0 = 0 := by
    rw [blockDiagHermitian_apply, dite_eq_right (by decide), dite_eq_right (by decide)]
  have h11 : Hdiag.mat 1 1 = -1 := by
    rw [blockDiagHermitian_apply, dite_eq_right (by decide), dite_eq_left (by decide)]
    rw [diag1Hermitian_apply]
  change (((Pm.map σ.toRingHom)ᵀ * Hdiag.mat * Pm) i j) =
    (hyperbolicHermMatrix E σ.toRingHom).mat i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Pm, hyperbolicHermMatrix, h00, h01, h10, h11];
    linear_combination -hc

/-- Orthogonal sum of two split hyperbolic forms $\mathbb{H}^{k_1} \oplus \mathbb{H}^{k_2}$ is
congruent to $\mathbb{H}^{k_1 + k_2}$. -/
theorem areHermitianCongruent_split_add {E : Type*} [Field E] {σ : E →+* E} (k₁ k₂ : ℕ) :
    AreHermitianCongruent σ
      (reindexHermitian (finCongr (by omega : 2 * k₁ + 2 * k₂ = 2 * (k₁ + k₂)))
        (blockDiagHermitian (splitHyperbolicHermitian E σ k₁) (splitHyperbolicHermitian E σ k₂)))
      (splitHyperbolicHermitian E σ (k₁ + k₂)) := by
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨1, ?_⟩
  ext i j
  simp only [Units.val_one, Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one, splitHyperbolicHermitian_apply]
  let i0 : Fin (2 * k₁ + 2 * k₂) := (finCongr (by omega : 2 * k₁ + 2 * k₂ = 2 * (k₁ + k₂))).symm i
  let j0 : Fin (2 * k₁ + 2 * k₂) := (finCongr (by omega : 2 * k₁ + 2 * k₂ = 2 * (k₁ + k₂))).symm j
  have hi0 : (i0 : ℕ) = (i : ℕ) := rfl; have hj0 : (j0 : ℕ) = (j : ℕ) := rfl
  change (blockDiagHermitian (splitHyperbolicHermitian E σ k₁)
      (splitHyperbolicHermitian E σ k₂)).mat i0 j0 = _
  rw [blockDiagHermitian_apply]
  by_cases h1 : (i0 : ℕ) < 2 * k₁ ∧ (j0 : ℕ) < 2 * k₁
  · rw [dite_eq_left h1, splitHyperbolicHermitian_apply]; simp [hi0, hj0]
  · rw [dite_eq_right h1]
    by_cases h2 : 2 * k₁ ≤ (i0 : ℕ) ∧ 2 * k₁ ≤ (j0 : ℕ)
    · rw [dite_eq_left h2, splitHyperbolicHermitian_apply]
      have hdiv : ((i0 : ℕ) - 2 * k₁) / 2 = ((j0 : ℕ) - 2 * k₁) / 2 ↔
          (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
      have hmod : ((i0 : ℕ) - 2 * k₁) % 2 ≠ ((j0 : ℕ) - 2 * k₁) % 2 ↔
          (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by omega
      simp [hdiv, hmod]
    · rw [dite_eq_right h2, ite_eq_right (fun h ↦ by omega)]

/-- Congruence of even-plus-odd orthogonal sum $(\mathbb{H}^{k_1}) \oplus (\mathbb{H}^{k_2} \oplus
\langle 1 \rangle)$ to $\mathbb{H}^{k_1 + k_2} \oplus \langle 1 \rangle$. -/
theorem areHermitianCongruent_even_add_odd {E : Type*} [Field E] {σ : E →+* E} (k₁ k₂ : ℕ) :
    AreHermitianCongruent σ
      (reindexHermitian (finCongr (by omega : 2 * k₁ + (2 * k₂ + 1) = 2 * (k₁ + k₂) + 1))
        (blockDiagHermitian (splitHyperbolicHermitian E σ k₁)
          (oddQuasiSplitHermitian E σ k₂ 1 (map_one _) one_ne_zero)))
      (oddQuasiSplitHermitian E σ (k₁ + k₂) 1 (map_one _) one_ne_zero) := by
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨1, ?_⟩
  ext i j
  simp only [Units.val_one, Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one]
  let i0 := (finCongr (by omega : 2 * k₁ + (2 * k₂ + 1) = 2 * (k₁ + k₂) + 1)).symm i
  let j0 := (finCongr (by omega : 2 * k₁ + (2 * k₂ + 1) = 2 * (k₁ + k₂) + 1)).symm j
  change (blockDiagHermitian (splitHyperbolicHermitian E σ k₁)
      (oddQuasiSplitHermitian E σ k₂ 1 (map_one _) one_ne_zero)).mat i0 j0 = _
  rw [blockDiagHermitian_apply, oddQuasiSplitHermitian_apply]
  have hi0 : (i0 : ℕ) = (i : ℕ) := rfl; have hj0 : (j0 : ℕ) = (j : ℕ) := rfl
  by_cases h1 : (i0 : ℕ) < 2 * k₁ ∧ (j0 : ℕ) < 2 * k₁
  · rw [dite_eq_left h1, splitHyperbolicHermitian_apply]
    rw [ite_eq_left (⟨by omega, by omega⟩ : (i : ℕ) < 2 * (k₁ + k₂) ∧ (j : ℕ) < 2 * (k₁ + k₂))]
    simp [hi0, hj0]
  · rw [dite_eq_right h1]
    by_cases h2 : 2 * k₁ ≤ (i0 : ℕ) ∧ 2 * k₁ ≤ (j0 : ℕ)
    · rw [dite_eq_left h2, oddQuasiSplitHermitian_apply]
      have hdiv : ((i0 : ℕ) - 2 * k₁) / 2 = ((j0 : ℕ) - 2 * k₁) / 2 ↔
          (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
      have hmod : ((i0 : ℕ) - 2 * k₁) % 2 ≠ ((j0 : ℕ) - 2 * k₁) % 2 ↔
          (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by omega
      have hlt1 : (i0 : ℕ) - 2 * k₁ < 2 * k₂ ↔ (i : ℕ) < 2 * (k₁ + k₂) := by omega
      have hlt2 : (j0 : ℕ) - 2 * k₁ < 2 * k₂ ↔ (j : ℕ) < 2 * (k₁ + k₂) := by omega
      have heq1 : (i0 : ℕ) - 2 * k₁ = 2 * k₂ ↔ (i : ℕ) = 2 * (k₁ + k₂) := by omega
      have heq2 : (j0 : ℕ) - 2 * k₁ = 2 * k₂ ↔ (j : ℕ) = 2 * (k₁ + k₂) := by omega
      simp [hlt1, hlt2, hdiv, hmod, heq1, heq2]
    · rw [dite_eq_right h2]
      have hdiv : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
      have hne : ¬ ((i : ℕ) = 2 * (k₁ + k₂) ∧ (j : ℕ) = 2 * (k₁ + k₂)) := by omega
      by_cases h3 : (i : ℕ) < 2 * (k₁ + k₂) ∧ (j : ℕ) < 2 * (k₁ + k₂)
      · rw [ite_eq_left h3, ite_eq_right (fun h ↦ hdiv h.1)]
      · rw [ite_eq_right h3, ite_eq_right hne]

private lemma areHermitianCongruent_reindex {E : Type*} [Field E] {σ : E →+* E} {m n : ℕ}
    (e : Fin m ≃ Fin n) {H₁ H₂ : NondegHermitianMatrix σ m}
    (h : AreHermitianCongruent σ H₁ H₂) :
    AreHermitianCongruent σ (reindexHermitian e H₁) (reindexHermitian e H₂) := by
  rcases (areHermitianCongruent_iff _ _ _).mp h with ⟨P, hP⟩
  refine (areHermitianCongruent_iff _ _ _).mpr ⟨Matrix.GeneralLinearGroup.reindex E e P, ?_⟩
  have hmap : ((Matrix.GeneralLinearGroup.reindex E e P : GL (Fin n) E).1.map σ)ᵀ =
      Matrix.reindex e e (P.1.map σ)ᵀ := by ext i j; rfl
  change ((Matrix.GeneralLinearGroup.reindex E e P : GL (Fin n) E).1.map σ)ᵀ *
      Matrix.reindex e e H₁.mat * Matrix.reindex e e P.1 = Matrix.reindex e e H₂.mat
  rw [hmap, reindex_mul, reindex_mul, hP]

/-- Congruence of $(\mathbb{H}^{k_1} \oplus \langle 1 \rangle) \oplus
(\mathbb{H}^{k_2} \oplus \langle -1 \rangle)$ to $\mathbb{H}^{k_1 + k_2 + 1}$. -/
theorem areHermitianCongruent_odd_pair (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (k₁ k₂ : ℕ) :
    AreHermitianCongruent σ.toRingHom
      (reindexHermitian (finCongr (by omega : (2 * k₁ + 1) + (2 * k₂ + 1) = 2 * (k₁ + k₂ + 1)))
        (blockDiagHermitian
          (oddQuasiSplitHermitian E σ.toRingHom k₁ 1 (map_one _) one_ne_zero)
          (oddQuasiSplitHermitian E σ.toRingHom k₂ (-1) (by simp) (neg_ne_zero.mpr one_ne_zero))))
      (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂ + 1)) := by
  let H1 := oddQuasiSplitHermitian E σ.toRingHom k₁ 1 (map_one _) one_ne_zero
  let H2 := oddQuasiSplitHermitian E σ.toRingHom k₂ (-1) (by simp) (neg_ne_zero.mpr one_ne_zero)
  let Hsrc := reindexHermitian (finCongr (by omega : (2 * k₁ + 1) + (2 * k₂ + 1) =
    2 * (k₁ + k₂ + 1))) (blockDiagHermitian H1 H2)
  let H12 := blockDiagHermitian (diag1Hermitian σ.toRingHom 1 (map_one _) one_ne_zero)
    (diag1Hermitian σ.toRingHom (-1) (by simp) (neg_ne_zero.mpr one_ne_zero))
  let Hmid := reindexHermitian (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1)))
    (blockDiagHermitian (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂)) H12)
  let Htgt := reindexHermitian (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1)))
    (blockDiagHermitian (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂))
      (hyperbolicHermMatrix E σ.toRingHom))
  let πFun : Fin (2 * (k₁ + k₂ + 1)) → Fin (2 * (k₁ + k₂ + 1)) := fun r ↦
    if r.1 < 2 * k₁ then ⟨r.1, by omega⟩
    else if hr2 : r.1 < 2 * k₁ + 2 * k₂ then ⟨r.1 + 1, by omega⟩
    else if r.1 = 2 * k₁ + 2 * k₂ then ⟨2 * k₁, by omega⟩ else ⟨2 * k₁ + 2 * k₂ + 1, by omega⟩
  have hπ_inj : Function.Injective πFun := fun r s hrs ↦ by
    apply Fin.ext; dsimp only [πFun] at hrs
    split_ifs at hrs with hr1 hr2 hr3 hs1 hs2 hs3 <;>
      have hrv := congrArg Fin.val hrs <;> dsimp only at hrv <;> omega
  let π : Fin (2 * (k₁ + k₂ + 1)) ≃ Fin (2 * (k₁ + k₂ + 1)) :=
    Equiv.ofBijective πFun ((Finite.injective_iff_bijective).mp hπ_inj)
  have h1 : AreHermitianCongruent σ.toRingHom Hsrc Hmid := by
    refine areHermitianCongruent_of_perm_diag π (fun _ ↦ 1) Hsrc Hmid (fun r s ↦ ?_)
    simp only [Units.val_one, map_one, one_mul]
    have hπ_eq : ∀ x : Fin (2 * (k₁ + k₂ + 1)), π x = πFun x := fun _ ↦ rfl
    rw [hπ_eq r, hπ_eq s]
    let r1 : Fin ((2 * k₁ + 1) + (2 * k₂ + 1)) :=
      (finCongr (by omega : (2 * k₁ + 1) + (2 * k₂ + 1) = 2 * (k₁ + k₂ + 1))).symm (πFun r)
    let s1 : Fin ((2 * k₁ + 1) + (2 * k₂ + 1)) :=
      (finCongr (by omega : (2 * k₁ + 1) + (2 * k₂ + 1) = 2 * (k₁ + k₂ + 1))).symm (πFun s)
    let r2 : Fin (2 * (k₁ + k₂) + 2) :=
      (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1))).symm r
    let s2 : Fin (2 * (k₁ + k₂) + 2) :=
      (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1))).symm s
    have hsrc_eval : (blockDiagHermitian H1 H2).mat r1 s1 =
        if (r1 : ℕ) < 2 * k₁ ∧ (s1 : ℕ) < 2 * k₁ then
          (if (r1 : ℕ) / 2 = (s1 : ℕ) / 2 ∧ (r1 : ℕ) % 2 ≠ (s1 : ℕ) % 2 then 1 else 0)
        else if (r1 : ℕ) = 2 * k₁ ∧ (s1 : ℕ) = 2 * k₁ then 1
        else if (2 * k₁ + 1 ≤ (r1 : ℕ) ∧ (r1 : ℕ) < 2 * k₁ + 2 * k₂ + 1) ∧
            (2 * k₁ + 1 ≤ (s1 : ℕ) ∧ (s1 : ℕ) < 2 * k₁ + 2 * k₂ + 1) then
          (if ((r1 : ℕ) - (2 * k₁ + 1)) / 2 = ((s1 : ℕ) - (2 * k₁ + 1)) / 2 ∧
              ((r1 : ℕ) - (2 * k₁ + 1)) % 2 ≠ ((s1 : ℕ) - (2 * k₁ + 1)) % 2 then 1 else 0)
        else if (r1 : ℕ) = 2 * k₁ + 2 * k₂ + 1 ∧ (s1 : ℕ) = 2 * k₁ + 2 * k₂ + 1 then -1 else 0 := by
      rw [blockDiagHermitian_apply]
      by_cases ha : (r1 : ℕ) < 2 * k₁ + 1 ∧ (s1 : ℕ) < 2 * k₁ + 1
      · rw [dite_eq_left ha, oddQuasiSplitHermitian_apply]
        by_cases ha1 : (r1 : ℕ) < 2 * k₁ ∧ (s1 : ℕ) < 2 * k₁
        · conv_lhs => rw [ite_eq_left ha1]
          conv_rhs => rw [ite_eq_left ha1]
        · conv_lhs => rw [ite_eq_right ha1]
          conv_rhs => rw [ite_eq_right ha1]
          by_cases ha2 : (r1 : ℕ) = 2 * k₁ ∧ (s1 : ℕ) = 2 * k₁
          · conv_lhs => rw [ite_eq_left ha2]
            conv_rhs => rw [ite_eq_left ha2]
          · conv_lhs => rw [ite_eq_right ha2]
            conv_rhs => rw [ite_eq_right ha2, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [dite_eq_right ha]
        conv_rhs => rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hb : 2 * k₁ + 1 ≤ (r1 : ℕ) ∧ 2 * k₁ + 1 ≤ (s1 : ℕ)
        · rw [dite_eq_left hb, oddQuasiSplitHermitian_apply]
          by_cases hb1 : ((r1 : ℕ) - (2 * k₁ + 1)) < 2 * k₂ ∧
              ((s1 : ℕ) - (2 * k₁ + 1)) < 2 * k₂
          · conv_lhs => rw [ite_eq_left hb1]
            conv_rhs => rw [ite_eq_left (⟨⟨hb.1, by omega⟩, ⟨hb.2, by omega⟩⟩ :
              (2 * k₁ + 1 ≤ (r1 : ℕ) ∧ (r1 : ℕ) < 2 * k₁ + 2 * k₂ + 1) ∧
                (2 * k₁ + 1 ≤ (s1 : ℕ) ∧ (s1 : ℕ) < 2 * k₁ + 2 * k₂ + 1))]
          · conv_lhs => rw [ite_eq_right hb1]
            conv_rhs => rw [ite_eq_right (by omega)]
            by_cases hb2 : ((r1 : ℕ) - (2 * k₁ + 1)) = 2 * k₂ ∧
                ((s1 : ℕ) - (2 * k₁ + 1)) = 2 * k₂
            · conv_lhs => rw [ite_eq_left hb2]
              conv_rhs => rw [ite_eq_left (by omega)]
            · conv_lhs => rw [ite_eq_right hb2]
              conv_rhs => rw [ite_eq_right (by omega)]
        · rw [dite_eq_right hb]
          conv_rhs => rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hmid_eval : (blockDiagHermitian (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂)) H12).mat
        r2 s2 =
        if (r2 : ℕ) < 2 * (k₁ + k₂) ∧ (s2 : ℕ) < 2 * (k₁ + k₂) then
          (if (r2 : ℕ) / 2 = (s2 : ℕ) / 2 ∧ (r2 : ℕ) % 2 ≠ (s2 : ℕ) % 2 then 1 else 0)
        else if (r2 : ℕ) = 2 * (k₁ + k₂) ∧ (s2 : ℕ) = 2 * (k₁ + k₂) then 1
        else if (r2 : ℕ) = 2 * (k₁ + k₂) + 1 ∧ (s2 : ℕ) = 2 * (k₁ + k₂) + 1 then -1 else 0 := by
      rw [blockDiagHermitian_apply]
      by_cases ha : (r2 : ℕ) < 2 * (k₁ + k₂) ∧ (s2 : ℕ) < 2 * (k₁ + k₂)
      · rw [dite_eq_left ha, splitHyperbolicHermitian_apply]
        conv_rhs => rw [ite_eq_left ha]
      · rw [dite_eq_right ha]
        conv_rhs => rw [ite_eq_right ha]
        by_cases hb : 2 * (k₁ + k₂) ≤ (r2 : ℕ) ∧ 2 * (k₁ + k₂) ≤ (s2 : ℕ)
        · rw [dite_eq_left hb]
          change (blockDiagHermitian (diag1Hermitian σ.toRingHom 1 _ _)
            (diag1Hermitian σ.toRingHom (-1) _ _)).mat _ _ = _
          rw [blockDiagHermitian_apply]
          by_cases hc : (r2 : ℕ) - 2 * (k₁ + k₂) < 1 ∧ (s2 : ℕ) - 2 * (k₁ + k₂) < 1
          · rw [dite_eq_left hc]; conv_rhs => rw [ite_eq_left (by omega)]
            rw [diag1Hermitian_apply]
          · rw [dite_eq_right hc]; conv_rhs => rw [ite_eq_right (by omega)]
            by_cases hd : 1 ≤ (r2 : ℕ) - 2 * (k₁ + k₂) ∧ 1 ≤ (s2 : ℕ) - 2 * (k₁ + k₂)
            · rw [dite_eq_left hd]; conv_rhs => rw [ite_eq_left (by omega)]
              rw [diag1Hermitian_apply]
            · rw [dite_eq_right hd]; conv_rhs => rw [ite_eq_right (by omega)]
        · rw [dite_eq_right hb]; conv_rhs => rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    change (blockDiagHermitian H1 H2).mat r1 s1 =
      (blockDiagHermitian (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂)) H12).mat r2 s2
    rw [hsrc_eval, hmid_eval]
    have hr1 : (r1 : ℕ) = (πFun r : ℕ) := rfl; have hs1 : (s1 : ℕ) = (πFun s : ℕ) := rfl
    have hr2 : (r2 : ℕ) = (r : ℕ) := rfl; have hs2 : (s2 : ℕ) = (s : ℕ) := rfl
    rw [hr1, hs1, hr2, hs2]
    have hπ_lt1 : ∀ x : Fin (2 * (k₁ + k₂ + 1)), (πFun x : ℕ) < 2 * k₁ ↔ x.1 < 2 * k₁ :=
      fun x ↦ by dsimp only [πFun]; split_ifs <;> dsimp only <;> omega
    have hπ_eq1 : ∀ x : Fin (2 * (k₁ + k₂ + 1)),
        (πFun x : ℕ) = 2 * k₁ ↔ x.1 = 2 * k₁ + 2 * k₂ :=
      fun x ↦ by dsimp only [πFun]; split_ifs <;> dsimp only <;> omega
    have hπ_mid : ∀ x : Fin (2 * (k₁ + k₂ + 1)),
        (2 * k₁ + 1 ≤ (πFun x : ℕ) ∧ (πFun x : ℕ) < 2 * k₁ + 2 * k₂ + 1) ↔
          (2 * k₁ ≤ x.1 ∧ x.1 < 2 * k₁ + 2 * k₂) :=
      fun x ↦ by dsimp only [πFun]; split_ifs <;> dsimp only <;> omega
    have hπ_eq2 : ∀ x : Fin (2 * (k₁ + k₂ + 1)),
        (πFun x : ℕ) = 2 * k₁ + 2 * k₂ + 1 ↔ x.1 = 2 * k₁ + 2 * k₂ + 1 :=
      fun x ↦ by dsimp only [πFun]; split_ifs <;> dsimp only <;> omega
    by_cases hA : r.1 < 2 * k₁ ∧ s.1 < 2 * k₁
    · rw [ite_eq_left ⟨(hπ_lt1 r).mpr hA.1, (hπ_lt1 s).mpr hA.2⟩,
        ite_eq_left (⟨by omega, by omega⟩ : (r : ℕ) < 2 * (k₁ + k₂) ∧ (s : ℕ) < 2 * (k₁ + k₂))]
      have hpr : (πFun r : ℕ) = r.1 := by simp [πFun, hA.1]
      have hps : (πFun s : ℕ) = s.1 := by simp [πFun, hA.2]
      rw [hpr, hps]
    · rw [ite_eq_right (fun h ↦ hA ⟨(hπ_lt1 r).mp h.1, (hπ_lt1 s).mp h.2⟩)]
      by_cases hC : r.1 = 2 * k₁ + 2 * k₂ ∧ s.1 = 2 * k₁ + 2 * k₂
      · rw [ite_eq_left ⟨(hπ_eq1 r).mpr hC.1, (hπ_eq1 s).mpr hC.2⟩,
          ite_eq_right (by omega), ite_eq_left (⟨by omega, by omega⟩ :
            (r : ℕ) = 2 * (k₁ + k₂) ∧ (s : ℕ) = 2 * (k₁ + k₂))]
      · rw [ite_eq_right (fun h ↦ hC ⟨(hπ_eq1 r).mp h.1, (hπ_eq1 s).mp h.2⟩)]
        by_cases hB : (2 * k₁ ≤ r.1 ∧ r.1 < 2 * k₁ + 2 * k₂) ∧
            (2 * k₁ ≤ s.1 ∧ s.1 < 2 * k₁ + 2 * k₂)
        · rw [ite_eq_left ⟨(hπ_mid r).mpr hB.1, (hπ_mid s).mpr hB.2⟩,
            ite_eq_left (⟨by omega, by omega⟩ : (r : ℕ) < 2 * (k₁ + k₂) ∧ (s : ℕ) < 2 * (k₁ + k₂))]
          have hpr : (πFun r : ℕ) = r.1 + 1 := by
            dsimp only [πFun]; rw [ite_eq_right (by omega), dite_eq_left hB.1.2]
          have hps : (πFun s : ℕ) = s.1 + 1 := by
            dsimp only [πFun]; rw [ite_eq_right (by omega), dite_eq_left hB.2.2]
          have hdiv : ((πFun r : ℕ) - (2 * k₁ + 1)) / 2 = ((πFun s : ℕ) - (2 * k₁ + 1)) / 2 ↔
              (r : ℕ) / 2 = (s : ℕ) / 2 := by omega
          have hmod : ((πFun r : ℕ) - (2 * k₁ + 1)) % 2 ≠ ((πFun s : ℕ) - (2 * k₁ + 1)) % 2 ↔
              (r : ℕ) % 2 ≠ (s : ℕ) % 2 := by omega
          simp only [hdiv, hmod]
        · rw [ite_eq_right (fun h ↦ hB ⟨(hπ_mid r).mp h.1, (hπ_mid s).mp h.2⟩)]
          by_cases hD : r.1 = 2 * k₁ + 2 * k₂ + 1 ∧ s.1 = 2 * k₁ + 2 * k₂ + 1
          · rw [ite_eq_left ⟨(hπ_eq2 r).mpr hD.1, (hπ_eq2 s).mpr hD.2⟩,
              ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (⟨by omega, by omega⟩ :
                (r : ℕ) = 2 * (k₁ + k₂) + 1 ∧ (s : ℕ) = 2 * (k₁ + k₂) + 1)]
          · rw [ite_eq_right (fun h ↦ hD ⟨(hπ_eq2 r).mp h.1, (hπ_eq2 s).mp h.2⟩)]
            by_cases hlt : (r : ℕ) < 2 * (k₁ + k₂) ∧ (s : ℕ) < 2 * (k₁ + k₂)
            · have hdiv : (r : ℕ) / 2 ≠ (s : ℕ) / 2 := by omega
              rw [ite_eq_left hlt, ite_eq_right (fun h ↦ hdiv h.1)]
            · rw [ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h2 : AreHermitianCongruent σ.toRingHom Hmid Htgt :=
    areHermitianCongruent_reindex (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1)))
      (areHermitianCongruent_blockDiag ((equivalence_areHermitianCongruent σ.toRingHom _).refl _)
        (areHermitianCongruent_one_neg_one_hyperbolic F E hσ))
  have h3 : AreHermitianCongruent σ.toRingHom Htgt
      (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂ + 1)) := by
    refine (areHermitianCongruent_iff _ _ _).mpr ⟨1, ?_⟩
    ext i j
    simp only [Units.val_one, Matrix.map_one σ.toRingHom (map_zero _) (map_one _),
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, splitHyperbolicHermitian_apply]
    let i0 : Fin (2 * (k₁ + k₂) + 2) :=
      (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1))).symm i
    let j0 : Fin (2 * (k₁ + k₂) + 2) :=
      (finCongr (by omega : 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1))).symm j
    change (blockDiagHermitian (splitHyperbolicHermitian E σ.toRingHom (k₁ + k₂))
        (hyperbolicHermMatrix E σ.toRingHom)).mat i0 j0 = _
    rw [blockDiagHermitian_apply]
    have hi0 : (i0 : ℕ) = (i : ℕ) := rfl; have hj0 : (j0 : ℕ) = (j : ℕ) := rfl
    by_cases h1 : (i0 : ℕ) < 2 * (k₁ + k₂) ∧ (j0 : ℕ) < 2 * (k₁ + k₂)
    · rw [dite_eq_left h1, splitHyperbolicHermitian_apply]; simp [hi0, hj0]
    · rw [dite_eq_right h1]
      by_cases h2 : 2 * (k₁ + k₂) ≤ (i0 : ℕ) ∧ 2 * (k₁ + k₂) ≤ (j0 : ℕ)
      · rw [dite_eq_left h2]
        have ha : (i : ℕ) = 2 * (k₁ + k₂) ∨ (i : ℕ) = 2 * (k₁ + k₂) + 1 := by omega
        have hb : (j : ℕ) = 2 * (k₁ + k₂) ∨ (j : ℕ) = 2 * (k₁ + k₂) + 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          simp [hyperbolicHermMatrix, hi0, hj0, ha, hb] <;> omega
      · rw [dite_eq_right h2, ite_eq_right (by omega)]
  exact (equivalence_areHermitianCongruent σ.toRingHom _).trans h1
    ((equivalence_areHermitianCongruent σ.toRingHom _).trans h2 h3)

end HyperbolicCongruence

/-! ### 2. Abstract $\sigma$-Hermitian Spaces and Witt Hyperbolic Extraction -/

section WittExtraction

/-- Abstract nondegenerate $\sigma$-Hermitian pairing on an $E$-vector space $V$. -/
@[ext]
structure HermitianPairing {E : Type*} [Field E] (σ : E →+* E) (V : Type*)
    [AddCommGroup V] [Module E V] where
  /-- Underlying $\sigma$-sesquilinear pairing map. -/
  fn : V → V → E
  add_right : ∀ x y z, fn x (y + z) = fn x y + fn x z
  smul_right : ∀ (c : E) x y, fn x (c • y) = c * fn x y
  symm : ∀ x y, fn y x = σ (fn x y)
  nondeg : ∀ x, x ≠ 0 → ∃ y, fn x y ≠ 0

/-- Left additivity of a `HermitianPairing` when $\sigma^2 = \mathrm{id}$. -/
theorem HermitianPairing.add_left {E V : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) [AddCommGroup V] [Module E V]
    (B : HermitianPairing σ V) (x y z : V) :
    B.fn (x + y) z = B.fn x z + B.fn y z := by
  rw [B.symm, B.add_right, map_add, B.symm x z, B.symm y z, hσ _, hσ _]

/-- Left $\sigma$-semilinearity of a `HermitianPairing` when $\sigma^2 = \mathrm{id}$. -/
theorem HermitianPairing.smul_left {E V : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) [AddCommGroup V] [Module E V]
    (B : HermitianPairing σ V) (c : E) (x y : V) :
    B.fn (c • x) y = σ c * B.fn x y := by
  calc B.fn (c • x) y = σ (B.fn y (c • x)) := B.symm _ _
    _ = σ (c * B.fn y x) := by rw [B.smul_right]
    _ = σ c * σ (B.fn y x) := map_mul _ _ _
    _ = σ c * B.fn x y := by rw [B.symm, hσ]

/-- Pairing with $0$ on the right vanishes. -/
@[simp, grind =]
theorem HermitianPairing.zero_right {E V : Type*} [Field E] {σ : E →+* E}
    [AddCommGroup V] [Module E V] (B : HermitianPairing σ V) (x : V) :
    B.fn x 0 = 0 := by
  simpa using B.smul_right 0 x 0

/-- Pairing with $0$ on the left vanishes. -/
@[simp, grind =]
theorem HermitianPairing.zero_left {E V : Type*} [Field E] {σ : E →+* E}
    [AddCommGroup V] [Module E V] (B : HermitianPairing σ V) (y : V) :
    B.fn 0 y = 0 := by
  rw [B.symm, B.zero_right, map_zero]

private def HermitianPairing.rightLinear {E V : Type*} [Field E] {σ : E →+* E}
    [AddCommGroup V] [Module E V] (B : HermitianPairing σ V) (x : V) : V →ₗ[E] E where
  toFun := B.fn x
  map_add' := B.add_right x
  map_smul' c y := B.smul_right c x y

private lemma exists_hyperbolic_complement {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (B : HermitianPairing σ.toRingHom V) {W : Submodule E V}
    (hW_iso : ∀ x ∈ W, ∀ y ∈ W, B.fn x y = 0) {k : ℕ}
    (hW_dim : Module.finrank E W = k + 1) :
    ∃ (w v : V) (V' : Submodule E V),
      B.fn w w = 0 ∧ B.fn v v = 0 ∧ B.fn w v = 1 ∧ B.fn v w = 1 ∧
      (∀ x ∈ V', B.fn w x = 0 ∧ B.fn v x = 0) ∧
      IsCompl (Submodule.span E {w, v}) V' ∧
      (∃ B' : HermitianPairing σ.toRingHom V', ∀ x y : V', B'.fn x y = B.fn x.1 y.1) ∧
      Module.finrank E V' + 2 = Module.finrank E V ∧
      Module.finrank E ↥(W ⊓ V') = k := by
  have hσσ : Function.Involutive σ.toRingHom := fun e ↦
    DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
  have hW_ne : W ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hW_dim
    omega
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  obtain ⟨y₀, hy₀⟩ := B.nondeg w hw0
  let v₀ : V := (B.fn w y₀)⁻¹ • y₀
  have hwv₀ : B.fn w v₀ = 1 := by
    dsimp only [v₀]
    rw [B.smul_right, inv_mul_cancel₀ hy₀]
  obtain ⟨a₀, ha₀⟩ := exists_trace_eq_one F E hσ
  have hv₀_symm : σ (B.fn v₀ v₀) = B.fn v₀ v₀ := (B.symm v₀ v₀).symm
  let c : E := B.fn v₀ v₀ * a₀
  have hc : c + σ c = B.fn v₀ v₀ := by
    dsimp only [c]
    rw [map_mul, hv₀_symm, ← mul_add, ha₀, mul_one]
  let v : V := v₀ - c • w
  have hww : B.fn w w = 0 := hW_iso w hwW w hwW
  have hv₀w : B.fn v₀ w = 1 := by rw [B.symm, hwv₀, map_one]
  have hwv : B.fn w v = 1 := by
    have hv_eq : v = v₀ + (-c) • w := by simp [v, sub_eq_add_neg, neg_smul]
    rw [hv_eq, B.add_right, hwv₀, B.smul_right, hww, mul_zero, add_zero]
  have hvw : B.fn v w = 1 := by rw [B.symm, hwv, map_one]
  have hvv : B.fn v v = 0 := by
    have hv_eq : v = v₀ + (-c) • w := by simp [v, sub_eq_add_neg, neg_smul]
    rw [hv_eq, B.add_right, B.add_left hσσ, B.add_left hσσ]
    simp only [B.smul_right, B.smul_left hσσ, hww, hv₀w, hwv₀, map_neg, mul_zero, mul_one,
      add_zero]
    have hc' : c + σ.toRingHom c = B.fn v₀ v₀ := hc
    linear_combination -hc'
  let f : V →ₗ[E] E × E := (B.rightLinear w).prod (B.rightLinear v)
  let V' : Submodule E V := LinearMap.ker f
  have hV'_mem : ∀ x, x ∈ V' ↔ B.fn w x = 0 ∧ B.fn v x = 0 := fun x ↦ by
    simp [V', f, LinearMap.mem_ker, HermitianPairing.rightLinear]
  have hH_mem : ∀ x : V, x - (B.fn v x • w + B.fn w x • v) ∈ V' := fun x ↦ by
    rw [hV'_mem]
    constructor
    · rw [sub_eq_add_neg, B.add_right, ← neg_one_smul E, B.smul_right, B.add_right,
        B.smul_right, B.smul_right, hww, hwv]
      ring
    · rw [sub_eq_add_neg, B.add_right, ← neg_one_smul E, B.smul_right, B.add_right,
        B.smul_right, B.smul_right, hvw, hvv]
      ring
  have hcompl : IsCompl (Submodule.span E {w, v}) V' := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, Submodule.mem_span_pair] at hx
      rcases hx with ⟨⟨a, b, rfl⟩, hxV'⟩
      rw [hV'_mem] at hxV'
      have ha0' : a = 0 := by
        have h := hxV'.2
        rw [B.add_right, B.smul_right, B.smul_right, hvw, hvv, mul_one, mul_zero, add_zero] at h
        exact h
      have hb0' : b = 0 := by
        have h := hxV'.1
        rw [B.add_right, B.smul_right, B.smul_right, hww, hwv, mul_zero, zero_add, mul_one] at h
        exact h
      simp [ha0', hb0']
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨B.fn v x • w + B.fn w x • v, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩,
        x - (B.fn v x • w + B.fn w x • v), hH_mem x, by simp⟩
  let B' : HermitianPairing σ.toRingHom V' :=
    { fn := fun x y ↦ B.fn x.1 y.1
      add_right := fun x y z ↦ B.add_right x.1 y.1 z.1
      smul_right := fun c x y ↦ B.smul_right c x.1 y.1
      symm := fun x y ↦ B.symm x.1 y.1
      nondeg := fun ⟨x, hx⟩ hx0 ↦ by
        have hx_ne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
        obtain ⟨y, hy⟩ := B.nondeg x hx_ne
        let y' : V' := ⟨y - (B.fn v y • w + B.fn w y • v), hH_mem y⟩
        refine ⟨y', ?_⟩
        rw [hV'_mem] at hx
        have hxw : B.fn x w = 0 := by rw [B.symm, hx.1, map_zero]
        have hxv : B.fn x v = 0 := by rw [B.symm, hx.2, map_zero]
        change B.fn x (y - (B.fn v y • w + B.fn w y • v)) ≠ 0
        rw [sub_eq_add_neg, B.add_right, ← neg_one_smul E, B.smul_right, B.add_right,
          B.smul_right, B.smul_right, hxw, hxv]
        simpa using hy }
  have hH_dim : Module.finrank E (Submodule.span E {w, v}) = 2 := by
    have hli : LinearIndependent E ![w, v] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsum : c 0 • w + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
      fin_cases i
      · have h := congrArg (B.fn v) hsum
        rw [B.add_right, B.smul_right, B.smul_right, hvw, hvv, B.zero_right] at h
        simpa using h
      · have h := congrArg (B.fn w) hsum
        rw [B.add_right, B.smul_right, B.smul_right, hww, hwv, B.zero_right] at h
        simpa using h
    have hsp : Submodule.span E {w, v} = Submodule.span E (Set.range ![w, v]) := by
      congr 1; ext z; simp [or_comm]
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hV'_dim : Module.finrank E V' + 2 = Module.finrank E V := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hH_dim, add_comm] at h
    exact h
  have hWV'_dim : Module.finrank E ↥(W ⊓ V') = k := by
    let gW : W →ₗ[E] E := (B.rightLinear v).comp W.subtype
    have hker : LinearMap.ker gW = (W ⊓ V').comap W.subtype := by
      ext ⟨x, hxW⟩
      simp only [LinearMap.mem_ker, Submodule.coe_subtype,
        Submodule.mem_comap, Submodule.mem_inf, hV'_mem]
      exact ⟨fun hv ↦ ⟨hxW, hW_iso w hwW x hxW, hv⟩, fun ⟨_, _, hv⟩ ↦ hv⟩
    have hrange : LinearMap.range gW = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨r • ⟨w, hwW⟩, ?_⟩
      simp [gW, HermitianPairing.rightLinear, B.smul_right, hvw]
    have hrank := LinearMap.finrank_range_add_finrank_ker gW
    rw [hrange, finrank_top, Module.finrank_self, hW_dim] at hrank
    have hdim_ker : Module.finrank E (LinearMap.ker gW) = Module.finrank E ↥(W ⊓ V') := by
      rw [hker, Submodule.finrank_comap_subtype, inf_comm, ← inf_assoc, inf_idem]
    omega
  refine ⟨w, v, V', hww, hvv, hwv, hvw, fun x hx ↦ (hV'_mem x).mp hx, hcompl,
    ⟨B', fun _ _ ↦ rfl⟩, hV'_dim, hWV'_dim⟩

private lemma basis_of_compl_hyperbolic {E V : Type*} [Field E] {σ : E →+* E}
    [AddCommGroup V] [Module E V] (B : HermitianPairing σ V)
    {w v : V} (hww : B.fn w w = 0) (hvv : B.fn v v = 0) (hwv : B.fn w v = 1) (hvw : B.fn v w = 1)
    {V' : Submodule E V} (_hperp : ∀ x ∈ V', B.fn w x = 0 ∧ B.fn v x = 0)
    (hcompl : IsCompl (Submodule.span E {w, v}) V') {m : ℕ}
    (b' : Module.Basis (Fin m) E V') :
    let vec : Fin (2 + m) → V := fun r ↦
      if hr : r.1 < 2 then (if r.1 = 0 then w else v) else (b' ⟨r.1 - 2, by omega⟩).1
    ∃ b : Module.Basis (Fin (2 + m)) E V, ∀ r : Fin (2 + m), b r = vec r := by
  intro vec
  have hli : LinearIndependent E vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsplit : c (Fin.castAdd m 0) • w + c (Fin.castAdd m 1) • v +
        ∑ j : Fin m, c (Fin.natAdd 2 j) • (b' j).1 = 0 := by
      have hc' : ∑ r : Fin (2 + m), c r • vec r = 0 := hc
      rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := m)),
        Fintype.sum_sum_type, Fin.sum_univ_two] at hc'
      have h0 : vec (Fin.castAdd m 0) = w := by
        dsimp only [vec]; rw [dite_eq_left (by simp), ite_eq_left (by simp)]
      have h1 : vec (Fin.castAdd m 1) = v := by
        dsimp only [vec]; rw [dite_eq_left (by simp), ite_eq_right (by simp)]
      have hj : ∀ j : Fin m, vec (Fin.natAdd 2 j) = (b' j).1 := fun j ↦ by
        dsimp only [vec]
        rw [dite_eq_right (by rw [Fin.val_natAdd]; omega)]
        congr 2; ext; simp [Fin.val_natAdd]
      simpa [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, h0, h1, hj, add_assoc]
        using hc'
    have hV'_mem : ∑ j : Fin m, c (Fin.natAdd 2 j) • (b' j).1 ∈ V' :=
      Submodule.sum_mem V' fun j _ ↦ Submodule.smul_mem V' _ (b' j).2
    have h01 : c (Fin.castAdd m 0) • w + c (Fin.castAdd m 1) • v ∈ Submodule.span E {w, v} :=
      Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
    have heq_zero : c (Fin.castAdd m 0) • w + c (Fin.castAdd m 1) • v = 0 ∧
        ∑ j : Fin m, c (Fin.natAdd 2 j) • (b' j).1 = 0 := by
      have hdisj : Submodule.span E {w, v} ⊓ V' = ⊥ := hcompl.disjoint.eq_bot
      have hmem1 : c (Fin.castAdd m 0) • w + c (Fin.castAdd m 1) • v ∈
          Submodule.span E {w, v} ⊓ V' := by
        refine Submodule.mem_inf.mpr ⟨h01, ?_⟩
        rw [eq_neg_of_add_eq_zero_left hsplit]
        exact V'.neg_mem hV'_mem
      rw [hdisj, Submodule.mem_bot] at hmem1
      refine ⟨hmem1, by rw [hmem1, zero_add] at hsplit; exact hsplit⟩
    by_cases hi2 : (i : ℕ) < 2
    · have hi01 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
      rcases hi01 with hi0 | hi1
      · have h := congrArg (B.fn v) heq_zero.1
        rw [B.add_right, B.smul_right, B.smul_right, hvw, hvv, B.zero_right] at h
        have hie : i = Fin.castAdd m 0 := Fin.ext hi0
        subst hie; simpa using h
      · have h := congrArg (B.fn w) heq_zero.1
        rw [B.add_right, B.smul_right, B.smul_right, hww, hwv, B.zero_right] at h
        have hie : i = Fin.castAdd m 1 := Fin.ext hi1
        subst hie; simpa using h
    · let j : Fin m := ⟨i.1 - 2, by omega⟩
      have hsum_sub : (∑ a : Fin m, c (Fin.natAdd 2 a) • b' a : V') = 0 := by
        apply Subtype.ext
        simpa using heq_zero.2
      have hcj := (Fintype.linearIndependent_iff.mp b'.linearIndependent) _ hsum_sub j
      have hie : Fin.natAdd 2 j = i := Fin.ext (by simp [j]; omega)
      rwa [hie] at hcj
  have hsp : ⊤ ≤ Submodule.span E (Set.range vec) := by
    intro x _
    have hmem : x ∈ Submodule.span E {w, v} ⊔ V' := by
      rw [hcompl.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
    have hw_mem : w ∈ Submodule.span E (Set.range vec) :=
      Submodule.subset_span ⟨Fin.castAdd m 0, by
        dsimp only [vec]; rw [dite_eq_left (by simp), ite_eq_left (by simp)]⟩
    have hv_mem : v ∈ Submodule.span E (Set.range vec) :=
      Submodule.subset_span ⟨Fin.castAdd m 1, by
        dsimp only [vec]; rw [dite_eq_left (by simp), ite_eq_right (by simp)]⟩
    have hy_coe : y = ∑ j : Fin m, b'.repr ⟨y, hy⟩ j • (b' j).1 := by
      calc y = V'.subtype ⟨y, hy⟩ := rfl
        _ = V'.subtype (∑ j : Fin m, b'.repr ⟨y, hy⟩ j • b' j) :=
            congrArg V'.subtype (b'.sum_repr ⟨y, hy⟩).symm
        _ = ∑ j : Fin m, b'.repr ⟨y, hy⟩ j • (b' j).1 := by
            simp only [map_sum, LinearMap.map_smul, Submodule.coe_subtype]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hw_mem)
      (Submodule.smul_mem _ _ hv_mem)) ?_
    rw [hy_coe]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨⟨2 + j.1, by omega⟩, ?_⟩
    dsimp only [vec]
    rw [dite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
  refine ⟨Module.Basis.mk hli hsp, fun r ↦ ?_⟩
  rw [Module.Basis.coe_mk]

/-- Every $2k$-dimensional $\sigma$-Hermitian space with a $k$-dimensional totally isotropic
subspace admits a basis in which the form has matrix `splitHyperbolicHermitian`. -/
theorem hermitianPairing_even_basis (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
      (B : HermitianPairing σ.toRingHom V) {W : Submodule E V},
      (∀ x ∈ W, ∀ y ∈ W, B.fn x y = 0) →
      Module.finrank E V = 2 * k → Module.finrank E W = k →
      ∃ b : Module.Basis (Fin (2 * k)) E V,
        ∀ i j : Fin (2 * k), B.fn (b i) (b j) = (splitHyperbolicHermitian E σ.toRingHom k).mat i j
  | 0, V, _, _, _, _, _, _, hV, _ => by
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    let : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.isLt⟩
    refine ⟨Module.Basis.empty V, fun i ↦ i.elim0⟩
  | k + 1, V, _, _, _, B, W, hW_iso, hV, hW => by
    obtain ⟨w, v, V', hww, hvv, hwv, hvw, hV'_perp, hcompl, ⟨B', hB'⟩, hV'_dim, hWV'_dim⟩ :=
      exists_hyperbolic_complement hσ B hW_iso hW
    have hV'_2k : Module.finrank E V' = 2 * k := by omega
    let W' : Submodule E V' := (W ⊓ V').comap V'.subtype
    have hW'_iso : ∀ x ∈ W', ∀ y ∈ W', B'.fn x y = 0 := fun x hx y hy ↦ by
      rw [hB']
      exact hW_iso x.1 (Submodule.mem_inf.mp hx).1 y.1 (Submodule.mem_inf.mp hy).1
    have hW'_dim : Module.finrank E W' = k := by
      dsimp only [W']
      rw [Submodule.finrank_comap_subtype, inf_assoc, inf_idem, hWV'_dim]
    obtain ⟨b', hb'⟩ := hermitianPairing_even_basis F E hσ k B' hW'_iso hV'_2k hW'_dim
    obtain ⟨b0, hb0⟩ := basis_of_compl_hyperbolic B hww hvv hwv hvw hV'_perp hcompl b'
    let b := b0.reindex (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))
    refine ⟨b, fun i j ↦ ?_⟩
    have hb_eq : ∀ r : Fin (2 * (k + 1)), b r =
        if hr : r.1 < 2 then (if r.1 = 0 then w else v) else (b' ⟨r.1 - 2, by omega⟩).1 :=
      fun r ↦ by
        dsimp only [b]
        rw [Module.Basis.reindex_apply]
        exact hb0 _
    rw [hb_eq i, hb_eq j, splitHyperbolicHermitian_apply]
    by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2
    · rw [dite_eq_left hi, dite_eq_left hj]
      have hi01 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
      have hj01 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
      rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
      · simp [hi0, hj0, hww]
      · simp [hi0, hj1, hwv]
      · simp [hi1, hj0, hvw]
      · simp [hi1, hj1, hvv]
    · have hdiv : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
      have h0 : (b' ⟨j.1 - 2, by omega⟩).1 ∈ V' := (b' _).2
      rw [dite_eq_left hi, dite_eq_right hj]
      by_cases hi0 : (i : ℕ) = 0
      · rw [ite_eq_left hi0, ite_eq_right (fun h ↦ hdiv h.1)]; exact (hV'_perp _ h0).1
      · rw [ite_eq_right hi0, ite_eq_right (fun h ↦ hdiv h.1)]; exact (hV'_perp _ h0).2
    · have hdiv : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
      have h0 : (b' ⟨i.1 - 2, by omega⟩).1 ∈ V' := (b' _).2
      have hbw : B.fn (b' ⟨i.1 - 2, by omega⟩).1 w = 0 := by
        rw [B.symm, (hV'_perp _ h0).1, map_zero]
      have hbv : B.fn (b' ⟨i.1 - 2, by omega⟩).1 v = 0 := by
        rw [B.symm, (hV'_perp _ h0).2, map_zero]
      rw [dite_eq_right hi, dite_eq_left hj]
      by_cases hj0 : (j : ℕ) = 0
      · rw [ite_eq_left hj0, ite_eq_right (fun h ↦ hdiv h.1)]; exact hbw
      · rw [ite_eq_right hj0, ite_eq_right (fun h ↦ hdiv h.1)]; exact hbv
    · rw [dite_eq_right hi, dite_eq_right hj]
      have ih : B.fn (b' ⟨i.1 - 2, by omega⟩).1 (b' ⟨j.1 - 2, by omega⟩).1 =
          (splitHyperbolicHermitian E σ.toRingHom k).mat
            ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ := by
        rw [← hB']
        exact hb' ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
      rw [ih, splitHyperbolicHermitian_apply]
      have hdiv : (i.1 - 2) / 2 = (j.1 - 2) / 2 ↔ (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
      have hmod : (i.1 - 2) % 2 ≠ (j.1 - 2) % 2 ↔ (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by omega
      simp only [hdiv, hmod]

/-- Every $(2k+1)$-dimensional $\sigma$-Hermitian space with a $k$-dimensional totally isotropic
subspace admits a basis in which the form has matrix `oddQuasiSplitHermitian`. -/
theorem hermitianPairing_odd_basis (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
      (B : HermitianPairing σ.toRingHom V) {W : Submodule E V},
      (∀ x ∈ W, ∀ y ∈ W, B.fn x y = 0) →
      Module.finrank E V = 2 * k + 1 → Module.finrank E W = k →
      ∃ (d : E) (hd : σ.toRingHom d = d) (hd0 : d ≠ 0) (b : Module.Basis (Fin (2 * k + 1)) E V),
        ∀ i j : Fin (2 * k + 1),
          B.fn (b i) (b j) = (oddQuasiSplitHermitian E σ.toRingHom k d hd hd0).mat i j
  | 0, V, _, _, _, B, _, _, hV, _ => by
    let b := Module.finBasisOfFinrankEq E V hV
    have hd : σ.toRingHom (B.fn (b 0) (b 0)) = B.fn (b 0) (b 0) := (B.symm (b 0) (b 0)).symm
    have hd0 : B.fn (b 0) (b 0) ≠ 0 := fun h0 ↦ by
      obtain ⟨y, hy⟩ := B.nondeg (b 0) (b.ne_zero 0)
      have hy_eq : y = (b.repr y 0) • b 0 := by
        simpa [Fin.sum_univ_one] using (b.sum_repr y).symm
      rw [hy_eq, B.smul_right, h0, mul_zero] at hy
      exact hy rfl
    refine ⟨B.fn (b 0) (b 0), hd, hd0, b, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    rw [oddQuasiSplitHermitian_apply]
    simp
  | k + 1, V, _, _, _, B, W, hW_iso, hV, hW => by
    obtain ⟨w, v, V', hww, hvv, hwv, hvw, hV'_perp, hcompl, ⟨B', hB'⟩, hV'_dim, hWV'_dim⟩ :=
      exists_hyperbolic_complement hσ B hW_iso hW
    have hV'_dim' : Module.finrank E V' = 2 * k + 1 := by omega
    let W' : Submodule E V' := (W ⊓ V').comap V'.subtype
    have hW'_iso : ∀ x ∈ W', ∀ y ∈ W', B'.fn x y = 0 := fun x hx y hy ↦ by
      rw [hB']
      exact hW_iso x.1 (Submodule.mem_inf.mp hx).1 y.1 (Submodule.mem_inf.mp hy).1
    have hW'_dim : Module.finrank E W' = k := by
      dsimp only [W']
      rw [Submodule.finrank_comap_subtype, inf_assoc, inf_idem, hWV'_dim]
    obtain ⟨d, hd, hd0, b', hb'⟩ :=
      hermitianPairing_odd_basis F E hσ k B' hW'_iso hV'_dim' hW'_dim
    obtain ⟨b0, hb0⟩ := basis_of_compl_hyperbolic B hww hvv hwv hvw hV'_perp hcompl b'
    let ePerm : Fin (2 + (2 * k + 1)) ≃ Fin (2 * (k + 1) + 1) :=
      finCongr (by omega : 2 + (2 * k + 1) = 2 * (k + 1) + 1)
    let b := b0.reindex ePerm
    refine ⟨d, hd, hd0, b, fun i j ↦ ?_⟩
    have hb_eq : ∀ r : Fin (2 * (k + 1) + 1), b r =
        if hr : r.1 < 2 then (if r.1 = 0 then w else v) else (b' ⟨r.1 - 2, by omega⟩).1 :=
      fun r ↦ by
        dsimp only [b]
        rw [Module.Basis.reindex_apply]
        exact hb0 (ePerm.symm r)
    rw [hb_eq i, hb_eq j]
    by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2
    · rw [dite_eq_left hi, dite_eq_left hj]
      have hlt : (i : ℕ) < 2 * (k + 1) ∧ (j : ℕ) < 2 * (k + 1) := ⟨by omega, by omega⟩
      have hi01 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
      have hj01 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
      rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
      · rw [ite_eq_left hi0, ite_eq_left hj0, oddQuasiSplitHermitian_apply, ite_eq_left hlt]
        simp [hi0, hj0, hww]
      · rw [ite_eq_left hi0, ite_eq_right (by omega : (j : ℕ) ≠ 0),
          oddQuasiSplitHermitian_apply, ite_eq_left hlt]
        simp [hi0, hj1, hwv]
      · rw [ite_eq_right (by omega : (i : ℕ) ≠ 0), ite_eq_left hj0,
          oddQuasiSplitHermitian_apply, ite_eq_left hlt]
        simp [hi1, hj0, hvw]
      · rw [ite_eq_right (by omega : (i : ℕ) ≠ 0), ite_eq_right (by omega : (j : ℕ) ≠ 0),
          oddQuasiSplitHermitian_apply, ite_eq_left hlt]
        simp [hi1, hj1, hvv]
    · have hdiv : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
      have hne : (i : ℕ) ≠ 2 * (k + 1) := by omega
      have h0 : (b' ⟨j.1 - 2, by omega⟩).1 ∈ V' := (b' _).2
      rw [dite_eq_left hi, dite_eq_right hj, oddQuasiSplitHermitian_apply]
      have hrhs : (if (i : ℕ) < 2 * (k + 1) ∧ (j : ℕ) < 2 * (k + 1) then
          (if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ (i : ℕ) % 2 ≠ (j : ℕ) % 2 then (1 : E) else 0)
          else if (i : ℕ) = 2 * (k + 1) ∧ (j : ℕ) = 2 * (k + 1) then d else 0) = 0 := by
        by_cases h1 : (i : ℕ) < 2 * (k + 1) ∧ (j : ℕ) < 2 * (k + 1)
        · rw [ite_eq_left h1, ite_eq_right (fun h ↦ hdiv h.1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ hne h.1)]
      rw [hrhs]
      by_cases hi0 : (i : ℕ) = 0
      · rw [ite_eq_left hi0]; exact (hV'_perp _ h0).1
      · rw [ite_eq_right hi0]; exact (hV'_perp _ h0).2
    · have hdiv : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
      have hne : (j : ℕ) ≠ 2 * (k + 1) := by omega
      have h0 : (b' ⟨i.1 - 2, by omega⟩).1 ∈ V' := (b' _).2
      have hbw : B.fn (b' ⟨i.1 - 2, by omega⟩).1 w = 0 := by
        rw [B.symm, (hV'_perp _ h0).1, map_zero]
      have hbv : B.fn (b' ⟨i.1 - 2, by omega⟩).1 v = 0 := by
        rw [B.symm, (hV'_perp _ h0).2, map_zero]
      rw [dite_eq_right hi, dite_eq_left hj, oddQuasiSplitHermitian_apply]
      have hrhs : (if (i : ℕ) < 2 * (k + 1) ∧ (j : ℕ) < 2 * (k + 1) then
          (if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ (i : ℕ) % 2 ≠ (j : ℕ) % 2 then (1 : E) else 0)
          else if (i : ℕ) = 2 * (k + 1) ∧ (j : ℕ) = 2 * (k + 1) then d else 0) = 0 := by
        by_cases h1 : (i : ℕ) < 2 * (k + 1) ∧ (j : ℕ) < 2 * (k + 1)
        · rw [ite_eq_left h1, ite_eq_right (fun h ↦ hdiv h.1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ hne h.2)]
      rw [hrhs]
      by_cases hj0 : (j : ℕ) = 0
      · rw [ite_eq_left hj0]; exact hbw
      · rw [ite_eq_right hj0]; exact hbv
    · rw [dite_eq_right hi, dite_eq_right hj, oddQuasiSplitHermitian_apply]
      have ih : B.fn (b' ⟨i.1 - 2, by omega⟩).1 (b' ⟨j.1 - 2, by omega⟩).1 =
          (oddQuasiSplitHermitian E σ.toRingHom k d hd hd0).mat
            ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ := by
        rw [← hB']
        exact hb' ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
      rw [ih, oddQuasiSplitHermitian_apply]
      have hi_lt : (i.1 - 2) < 2 * k ↔ (i : ℕ) < 2 * (k + 1) := by omega
      have hj_lt : (j.1 - 2) < 2 * k ↔ (j : ℕ) < 2 * (k + 1) := by omega
      have hdiv : (i.1 - 2) / 2 = (j.1 - 2) / 2 ↔ (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
      have hmod : (i.1 - 2) % 2 ≠ (j.1 - 2) % 2 ↔ (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by omega
      have hi_eq : (i.1 - 2) = 2 * k ↔ (i : ℕ) = 2 * (k + 1) := by omega
      have hj_eq : (j.1 - 2) = 2 * k ↔ (j : ℕ) = 2 * (k + 1) := by omega
      simp only [hi_lt, hj_lt, hdiv, hmod, hi_eq, hj_eq]

/-- Realize a $B$-preserving linear endomorphism in `BruhatTits.unitaryGroup σ H.mat`. -/
theorem herm_matrix_realization {E V : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) [AddCommGroup V] [Module E V] {n : ℕ}
    (b : Module.Basis (Fin n) E V) (B : HermitianPairing σ V) (H : NondegHermitianMatrix σ n)
    (hHB : ∀ i j, B.fn (b i) (b j) = H.mat i j)
    (T : V →ₗ[E] V) (hT : ∀ x y, B.fn (T x) (T y) = B.fn x y)
    (hT_det :
      let : Module.Free E V := Module.Free.of_basis b
      let : Module.Finite E V := Module.Finite.of_basis b
      T.charpoly.coeff 0 ≠ 0) :
    let : Module.Free E V := Module.Free.of_basis b
    let : Module.Finite E V := Module.Finite.of_basis b
    ∃ γ ∈ BruhatTits.unitaryGroup σ H.mat,
      (γ : Matrix (Fin n) (Fin n) E).charpoly = T.charpoly := by
  let : Module.Free E V := Module.Free.of_basis b
  let : Module.Finite E V := Module.Finite.of_basis b
  let M : Matrix (Fin n) (Fin n) E := LinearMap.toMatrix b b T
  have hch : M.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
  have hM_det : M.det ≠ 0 := by
    intro h0
    have hcoeff : M.charpoly.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
      have hsub : Matrix.scalar (Fin n) (0 : E) - M = (-1 : E) • M := by ext i j; simp
      rw [hsub, Matrix.det_smul, Fintype.card_fin, h0, mul_zero]
    rw [hch] at hcoeff
    exact hT_det hcoeff
  have hunit : IsUnit M := Matrix.isUnit_iff_isUnit_det M |>.mpr (Ne.isUnit hM_det)
  let γ : GL (Fin n) E := hunit.unit
  have hγ_val : (γ : Matrix (Fin n) (Fin n) E) = M := rfl
  refine ⟨γ, ?_, by rw [hγ_val, hch]⟩
  rw [BruhatTits.mem_unitaryGroup_iff, hγ_val]
  ext i j
  have hT_col : ∀ s : Fin n, T (b s) = ∑ k : Fin n, M k s • b k := fun s ↦ by
    have h := (b.sum_repr (T (b s))).symm
    simpa only [M, LinearMap.toMatrix_apply] using h
  have hB_sum_left : ∀ (f : Fin n → E) (y : V),
      B.fn (∑ k : Fin n, f k • b k) y = ∑ k : Fin n, σ (f k) * B.fn (b k) y := fun f y ↦ by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp [B.zero_left]
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, HermitianPairing.add_left hσ, HermitianPairing.smul_left hσ,
        ih, Finset.sum_insert hks]
  have hB_sum_right : ∀ (x : V) (g : Fin n → E),
      B.fn x (∑ l : Fin n, g l • b l) = ∑ l : Fin n, g l * B.fn x (b l) := fun x g ↦ by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp [B.zero_right]
    | @insert l s hls ih =>
      rw [Finset.sum_insert hls, B.add_right, B.smul_right, ih, Finset.sum_insert hls]
  have hTij : B.fn (T (b i)) (T (b j)) = B.fn (b i) (b j) := hT (b i) (b j)
  rw [hT_col i, hT_col j, hB_sum_left] at hTij
  simp_rw [hB_sum_right, hHB] at hTij
  rw [Matrix.mul_apply, ← hTij]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end WittExtraction

end UnitaryEndoscopy
