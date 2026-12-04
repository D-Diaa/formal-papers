module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Two-Qubit Spin-Flip Conjugation and Wootters Concurrence

This module formalizes Wootters' two-qubit entanglement concurrence on bipartite qubit density
matrices `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` over `ℂ` (`Wootters, 1998`), using the
two-qubit spin-flip operator $\Sigma_{yy} = \sigma_y \otimes \sigma_y$, spin-flipped matrix
$\tilde{\rho} = \Sigma_{yy}\,\overline{\rho}\,\Sigma_{yy}$, and positive-semidefinite Wootters
matrix $R(\rho) = \sqrt{\rho}\,\tilde{\rho}\,\sqrt{\rho}$ whose eigenvalues coincide with those of
$\rho \tilde{\rho}$.

## Main declarations

- `Matrix.twoQubitSpinFlip`, `Matrix.twoQubitSpinFlipConj`, `Matrix.woottersMatrix`:
  the two-qubit spin-flip unitary $\sigma_y \otimes \sigma_y$, spin-flip conjugation
  $\tilde{\rho} = (\sigma_y \otimes \sigma_y)\,\overline{\rho}\,(\sigma_y \otimes \sigma_y)$,
  and Hermitian positive-semidefinite Wootters matrix
  $R(\rho) = \sqrt{\rho}\,\tilde{\rho}\,\sqrt{\rho}$.
- `Matrix.twoQubitConcurrence`, `Matrix.twoQubitConcurrence_of_posSemidef`,
  `Matrix.twoQubitConcurrence_nonneg`, `Matrix.twoQubitConcurrence_le_one`,
  `Matrix.twoQubitConcurrence_conj_unitaryGroup`, `Matrix.twoQubitConcurrence_localUnitary`:
  Wootters concurrence $\max(0, \sqrt{\lambda_0} - \sqrt{\lambda_1} - \sqrt{\lambda_2} -
  \sqrt{\lambda_3})$ where $\lambda_0 \ge \lambda_1 \ge \lambda_2 \ge \lambda_3 \ge 0$ are the
  sorted eigenvalues of $R(\rho)$, nonnegativity, upper bound $1$ on density matrices, global
  unitary equivalence when preserving spin-flip conjugation, and local $U(2) \otimes U(2)$
  unitary invariance.
- `Matrix.twoQubitConcurrence_pureVecDensity`, `Matrix.twoQubitConcurrence_pureVecDensity_prod`,
  `Matrix.twoQubitConcurrence_bellState`: exact pure-state formula
  $\mathcal{C}(|\psi\rangle\langle\psi|) = 2|\psi_{00}\psi_{11} - \psi_{01}\psi_{10}|$ for unit
  vectors $\psi \in \mathbb{C}^{2 \times 2}$, vanishing on product states, and saturation
  $\mathcal{C}(\rho_{\mathrm{Bell}}) = 1$ on the two-qubit Bell state.
- `Matrix.twoQubitConcurrence_singleExcitationX`: closed-form concurrence
  $\mathcal{C}(\rho) = 2|z|$ for every single-excitation X-state
  $\mathrm{diag}(0, \begin{psmallmatrix} 1-q & z \\ \bar z & q \end{psmallmatrix}, 0)$ with
  $|z|^2 \le q(1-q)$, together with separability and maximality witnesses.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder
open Polynomial

namespace Matrix

/-! ### Section 1: Two-Qubit Spin-Flip Operator, Wootters Matrix, and Concurrence Definition -/

section SpinFlipDefs

/-- The two-qubit spin-flip operator $\Sigma_{yy} = \sigma_y \otimes \sigma_y$ on
`Fin 2 × Fin 2` over `ℂ`. -/
def twoQubitSpinFlip : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  QuantumInformation.pauliYMat ⊗ₖ QuantumInformation.pauliYMat

/-- Definitional expansion of `Matrix.twoQubitSpinFlip`. -/
theorem twoQubitSpinFlip_def :
    twoQubitSpinFlip = QuantumInformation.pauliYMat ⊗ₖ QuantumInformation.pauliYMat := by
  unfold twoQubitSpinFlip; rfl

/-- Entrywise evaluation of `Matrix.twoQubitSpinFlip`. -/
@[simp, grind =]
theorem twoQubitSpinFlip_apply (i j : Fin 2 × Fin 2) :
    twoQubitSpinFlip i j =
      QuantumInformation.pauliYMat i.1 j.1 * QuantumInformation.pauliYMat i.2 j.2 := by
  rw [twoQubitSpinFlip_def, kronecker_apply]

/-- The two-qubit spin-flip operator is Hermitian. -/
theorem twoQubitSpinFlip_isHermitian : twoQubitSpinFlip.IsHermitian := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  rw [twoQubitSpinFlip_def, conjTranspose_apply, kronecker_apply, kronecker_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [QuantumInformation.pauliYMat_apply_zero_zero,
      QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_zero,
      QuantumInformation.pauliYMat_apply_one_one]

/-- Squaring `twoQubitSpinFlip` gives the identity matrix $I_4$. -/
@[simp]
theorem twoQubitSpinFlip_mul_self : twoQubitSpinFlip * twoQubitSpinFlip = 1 := by
  rw [twoQubitSpinFlip_def, ← mul_kronecker_mul, QuantumInformation.pauliYMat_mul_self,
    one_kronecker_one]

/-- `twoQubitSpinFlip` lies in the unitary group
$\mathrm{U}(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)$. -/
theorem twoQubitSpinFlip_mem_unitaryGroup :
    twoQubitSpinFlip ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, twoQubitSpinFlip_isHermitian.eq,
    twoQubitSpinFlip_mul_self]

/-- The spin-flip conjugate $\tilde{\rho} = \Sigma_{yy}\,\overline{\rho}\,\Sigma_{yy}$ of a
two-qubit matrix $\rho$. -/
def twoQubitSpinFlipConj (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitSpinFlip * ρ.map (starRingEnd ℂ) * twoQubitSpinFlip

/-- Definitional expansion of `Matrix.twoQubitSpinFlipConj`. -/
theorem twoQubitSpinFlipConj_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitSpinFlipConj ρ = twoQubitSpinFlip * ρ.map (starRingEnd ℂ) * twoQubitSpinFlip := by
  unfold twoQubitSpinFlipConj; rfl

/-- Entrywise evaluation of `Matrix.twoQubitSpinFlipConj` in terms of swapped bit flips. -/
@[simp, grind =]
theorem twoQubitSpinFlipConj_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (i j : Fin 2 × Fin 2) :
    twoQubitSpinFlipConj ρ i j =
      (∑ k : Fin 2 × Fin 2, ∑ l : Fin 2 × Fin 2,
        twoQubitSpinFlip i k * starRingEnd ℂ (ρ k l) * twoQubitSpinFlip l j) := by
  simp only [twoQubitSpinFlipConj_def, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]

/-- Spin-flip conjugation preserves Hermiticity. -/
theorem twoQubitSpinFlipConj_isHermitian {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsHermitian) : (twoQubitSpinFlipConj ρ).IsHermitian := by
  have hmap : (ρ.map (starRingEnd ℂ)).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, map_apply, map_apply, Complex.star_def, Complex.conj_conj]
    have hij := congrFun (congrFun hρ.eq j) i
    simpa [conjTranspose_apply, Complex.star_def] using hij.symm
  rw [twoQubitSpinFlipConj_def, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    twoQubitSpinFlip_isHermitian.eq, hmap.eq, Matrix.mul_assoc]

/-- Spin-flip conjugation preserves positive semidefiniteness. -/
theorem twoQubitSpinFlipConj_posSemidef {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : (twoQubitSpinFlipConj ρ).PosSemidef := by
  have hmap : (ρ.map (starRingEnd ℂ)).PosSemidef := by
    have hT : ρᵀ.PosSemidef := hρ.transpose
    have hmeq : ρ.map (starRingEnd ℂ) = ρᵀ := by
      ext i j
      have hij := congrFun (congrFun hρ.isHermitian.eq j) i
      simpa [conjTranspose_apply, transpose_apply, Complex.star_def] using hij
    rwa [hmeq]
  have hmul := hmap.mul_mul_conjTranspose_same twoQubitSpinFlip
  simpa [twoQubitSpinFlipConj_def, twoQubitSpinFlip_isHermitian.eq] using hmul

/-- Spin-flip conjugation maps density matrices to density matrices. -/
theorem twoQubitSpinFlipConj_isDensityMatrix {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) : (twoQubitSpinFlipConj ρ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨twoQubitSpinFlipConj_posSemidef hρ.posSemidef, ?_⟩
  rw [twoQubitSpinFlipConj_def, trace_mul_comm, ← Matrix.mul_assoc, twoQubitSpinFlip_mul_self,
    Matrix.one_mul]
  have htr : (ρ.map (starRingEnd ℂ)).trace = starRingEnd ℂ ρ.trace := by
    simp [Matrix.trace, diag_apply, map_sum]
  rw [htr, hρ.trace, map_one]

/-- The Hermitian positive-semidefinite Wootters matrix
$R(\rho) = \sqrt{\rho}\,\tilde{\rho}\,\sqrt{\rho}$ whose eigenvalues agree with $\rho\tilde{\rho}$.
-/
def woottersMatrix (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CFC.sqrt ρ * twoQubitSpinFlipConj ρ * CFC.sqrt ρ

/-- Definitional expansion of `Matrix.woottersMatrix`. -/
theorem woottersMatrix_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    woottersMatrix ρ = CFC.sqrt ρ * twoQubitSpinFlipConj ρ * CFC.sqrt ρ := by
  unfold woottersMatrix; rfl

/-- When $\rho \ge 0$, the Wootters matrix $R(\rho)$ is positive semidefinite. -/
theorem woottersMatrix_posSemidef {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : (woottersMatrix ρ).PosSemidef := by
  have hsqrt : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hmul := (twoQubitSpinFlipConj_posSemidef hρ).mul_mul_conjTranspose_same (CFC.sqrt ρ)
  simpa [woottersMatrix_def, hsqrt.eq] using hmul

/-- When $\rho \ge 0$, the Wootters matrix $R(\rho)$ is Hermitian. -/
theorem woottersMatrix_isHermitian {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : (woottersMatrix ρ).IsHermitian :=
  (woottersMatrix_posSemidef hρ).isHermitian

/-- **Wootters two-qubit concurrence**
$\mathcal{C}(\rho) = \max\bigl(0, \sqrt{\lambda_0} - \sqrt{\lambda_1} - \sqrt{\lambda_2} -
\sqrt{\lambda_3}\bigr)$, where $\lambda_0 \ge \lambda_1 \ge \lambda_2 \ge \lambda_3 \ge 0$ are
the decreasingly sorted eigenvalues of $R(\rho) = \sqrt{\rho}\,\tilde{\rho}\,\sqrt{\rho}$ when
$\rho \ge 0$ (and `0` outside the positive-semidefinite cone). -/
def twoQubitConcurrence (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ := by
  classical
  exact if h : ρ.PosSemidef then
    let lam := (woottersMatrix_isHermitian h).eigenvalues₀
    let cardEq : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    max 0
      (Real.sqrt (lam (Fin.cast cardEq.symm 0)) - Real.sqrt (lam (Fin.cast cardEq.symm 1)) -
        Real.sqrt (lam (Fin.cast cardEq.symm 2)) - Real.sqrt (lam (Fin.cast cardEq.symm 3)))
  else 0

/-- Definitional expansion of `Matrix.twoQubitConcurrence`. -/
theorem twoQubitConcurrence_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitConcurrence ρ =
      by
        classical
        exact if h : ρ.PosSemidef then
          let lam := (woottersMatrix_isHermitian h).eigenvalues₀
          let cardEq : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
          max 0
            (Real.sqrt (lam (Fin.cast cardEq.symm 0)) - Real.sqrt (lam (Fin.cast cardEq.symm 1)) -
              Real.sqrt (lam (Fin.cast cardEq.symm 2)) - Real.sqrt (lam (Fin.cast cardEq.symm 3)))
        else 0 := by
  unfold twoQubitConcurrence; rfl

/-- Evaluation of `twoQubitConcurrence ρ` on a positive semidefinite matrix $\rho$. -/
theorem twoQubitConcurrence_of_posSemidef {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) :
    let lam := (woottersMatrix_isHermitian hρ).eigenvalues₀
    let cardEq : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    twoQubitConcurrence ρ =
      max 0
        (Real.sqrt (lam (Fin.cast cardEq.symm 0)) - Real.sqrt (lam (Fin.cast cardEq.symm 1)) -
          Real.sqrt (lam (Fin.cast cardEq.symm 2)) - Real.sqrt (lam (Fin.cast cardEq.symm 3))) := by
  classical
  rw [twoQubitConcurrence_def, dite_eq_left hρ]

/-- Outside the positive-semidefinite cone, `twoQubitConcurrence` defaults to `0`. -/
@[simp, grind =]
theorem twoQubitConcurrence_eq_of_not_posSemidef {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ¬ ρ.PosSemidef) : twoQubitConcurrence ρ = 0 := by
  classical
  rw [twoQubitConcurrence_def, dite_eq_right hρ]

/-- Wootters concurrence is always nonnegative. -/
theorem twoQubitConcurrence_nonneg (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    0 ≤ twoQubitConcurrence ρ := by
  by_cases hρ : ρ.PosSemidef
  · rw [twoQubitConcurrence_of_posSemidef hρ]
    exact le_max_left 0 _
  · simp [hρ]

/-- The zero matrix has concurrence `0`. -/
@[simp]
theorem twoQubitConcurrence_zero :
    twoQubitConcurrence (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 0 := by
  have h0 : (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).PosSemidef := PosSemidef.zero
  rw [twoQubitConcurrence_of_posSemidef h0]
  have hW0 : woottersMatrix (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 0 := by
    simp [woottersMatrix_def]
  have heig : ∀ i, (woottersMatrix_isHermitian h0).eigenvalues₀ i = 0 := by
    intro i
    have hzero_eig := (woottersMatrix_isHermitian h0).eigenvalues_eq_zero_iff.mpr hW0
    have happly := (woottersMatrix_isHermitian h0).eigenvalues_apply_equivOfCardEq i
    rw [← happly]
    exact congrFun hzero_eig _
  simp [heig]

end SpinFlipDefs

/-! ### Section 2: Characteristic Polynomial Equivalence, Upper Bound, and Local Unitary Invariance
-/

section BasicProperties

private lemma cfc_sqrt_mul_cfc_sqrt_eq {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
  CFC.sqrt_mul_sqrt_self ρ hρ.nonneg

/-- For $\rho \ge 0$, the characteristic polynomial of $R(\rho)$ agrees with that of
$\rho \tilde{\rho}$. -/
theorem woottersMatrix_charpoly_eq {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) :
    (woottersMatrix ρ).charpoly = (ρ * twoQubitSpinFlipConj ρ).charpoly := by
  rw [woottersMatrix_def, charpoly_mul_comm, ← Matrix.mul_assoc,
    cfc_sqrt_mul_cfc_sqrt_eq hρ, charpoly_mul_comm]

private lemma list_ofFn_eigenvalues₀_eq_sort {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    List.ofFn hA.eigenvalues₀ = (A.charpoly.roots.map Complex.re).sort (· ≥ ·) :=
  hA.sort_roots_charpoly_eq_eigenvalues₀.symm

private lemma eigenvalues₀_eq_of_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hch : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  apply List.ofFn_inj.mp
  rw [list_ofFn_eigenvalues₀_eq_sort hA, list_ofFn_eigenvalues₀_eq_sort hB, hch]

private lemma eigenvalues₀_from_real_roots {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hA : A.IsHermitian) {μ₀ μ₁ μ₂ μ₃ : ℝ} (hanti : μ₁ ≤ μ₀ ∧ μ₂ ≤ μ₁ ∧ μ₃ ≤ μ₂)
    (hch : A.charpoly =
      (X - C (μ₀ : ℂ)) * (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ)) * (X - C (μ₃ : ℂ))) :
    (let cardEq : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    hA.eigenvalues₀ (Fin.cast cardEq.symm 0) = μ₀ ∧
    hA.eigenvalues₀ (Fin.cast cardEq.symm 1) = μ₁ ∧
    hA.eigenvalues₀ (Fin.cast cardEq.symm 2) = μ₂ ∧
    hA.eigenvalues₀ (Fin.cast cardEq.symm 3) = μ₃) := by
  have hroots : A.charpoly.roots = {(μ₀ : ℂ), (μ₁ : ℂ), (μ₂ : ℂ), (μ₃ : ℂ)} := by
    rw [hch]
    have hp1 : (X - C (μ₀ : ℂ)) * (X - C (μ₁ : ℂ)) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    have hp2 : (X - C (μ₀ : ℂ)) * (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ)) ≠ 0 :=
      mul_ne_zero hp1 (X_sub_C_ne_zero _)
    have hp3 :
        ((X - C (μ₀ : ℂ)) * (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ))) * (X - C (μ₃ : ℂ)) ≠ 0 :=
      mul_ne_zero hp2 (X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul hp3, Polynomial.roots_mul hp2, Polynomial.roots_mul hp1,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    rfl
  have hre_roots : A.charpoly.roots.map Complex.re = ↑[μ₀, μ₁, μ₂, μ₃] := by
    rw [hroots]
    simp [Multiset.insert_eq_cons]
    rfl
  have hpair : ([μ₀, μ₁, μ₂, μ₃] : List ℝ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hanti.1
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hanti.2.1.trans hanti.1
        · rcases List.mem_singleton.mp hx with rfl
          exact hanti.2.2.trans (hanti.2.1.trans hanti.1)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hanti.2.1
      · rcases List.mem_singleton.mp hx with rfl
        exact hanti.2.2.trans hanti.2.1
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact hanti.2.2
  have hsort : (A.charpoly.roots.map Complex.re).sort (· ≥ ·) = [μ₀, μ₁, μ₂, μ₃] := by
    rw [hre_roots, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by simpa [List.pairwise_iff_forall_sublist] using hpair)
  have hl : List.ofFn hA.eigenvalues₀ = [μ₀, μ₁, μ₂, μ₃] := by
    rw [list_ofFn_eigenvalues₀_eq_sort hA, hsort]
  have happly : ∀ k : Fin 4,
      hA.eigenvalues₀ (Fin.cast (by decide : 4 = Fintype.card (Fin 2 × Fin 2)) k) =
        [μ₀, μ₁, μ₂, μ₃][k] := by
    intro k
    have hget := congrArg (fun l : List ℝ ↦ l[(k : ℕ)]?) hl
    rw [List.getElem?_ofFn] at hget
    fin_cases k <;> simpa [Fin.cast] using Option.some.inj hget
  exact ⟨happly 0, happly 1, happly 2, happly 3⟩

private lemma re_trace_conjTranspose_mul_le_of_purity_le_one
    {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpA : A.purity ≤ 1) (hpB : B.purity ≤ 1) :
    Complex.re (A * B).trace ≤ 1 := by
  have hsum_A : ∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2 = A.purity := by
    have hA_trace : (A * A).trace = ∑ i : ι, ∑ j : ι, star (A j i) * A j i := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hAi : A i j = star (A j i) := by
        simpa [conjTranspose_apply] using (congrFun (congrFun hA.eq i) j).symm
      rw [hAi]
    have hterm : ∀ i j : ι, Complex.re (star (A j i) * A j i) = ‖A j i‖ ^ 2 := fun i j ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    calc ∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2
        = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := Fintype.sum_prod_type _
      _ = ∑ i : ι, ∑ j : ι, ‖A j i‖ ^ 2 := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, Complex.re (star (A j i) * A j i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hterm i j).symm
      _ = Complex.re (∑ i : ι, ∑ j : ι, star (A j i) * A j i) := by
          simp only [Complex.re_sum]
      _ = A.purity := by rw [← hA_trace, purity_apply, RCLike.re_to_complex]
  have hsum_B : ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2 = B.purity := by
    have hB_trace : (B * B).trace = ∑ i : ι, ∑ j : ι, star (B j i) * B j i := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hBi : B i j = star (B j i) := by
        simpa [conjTranspose_apply] using (congrFun (congrFun hB.eq i) j).symm
      rw [hBi]
    have hterm : ∀ i j : ι, Complex.re (star (B j i) * B j i) = ‖B j i‖ ^ 2 := fun i j ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    calc ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2
        = ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 := Fintype.sum_prod_type _
      _ = ∑ i : ι, ∑ j : ι, ‖B j i‖ ^ 2 := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, Complex.re (star (B j i) * B j i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hterm i j).symm
      _ = Complex.re (∑ i : ι, ∑ j : ι, star (B j i) * B j i) := by
          simp only [Complex.re_sum]
      _ = B.purity := by rw [← hB_trace, purity_apply, RCLike.re_to_complex]
  have hre_bound : Complex.re (A * B).trace ≤ ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    have htr : (A * B).trace = ∑ i : ι, ∑ j : ι, star (A j i) * B j i := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hAi : star (A j i) = A i j := by
        simpa [conjTranspose_apply] using congrFun (congrFun hA.eq i) j
      rw [hAi]
    rw [htr]
    have hre1 : Complex.re (∑ i : ι, ∑ j : ι, star (A j i) * B j i) =
        ∑ i : ι, ∑ j : ι, Complex.re (star (A j i) * B j i) := by
      simp only [Complex.re_sum]
    rw [hre1, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    calc Complex.re (star (A j i) * B j i)
        ≤ ‖star (A j i) * B j i‖ := (Complex.abs_re_le_norm _).trans' (le_abs_self _)
      _ = ‖A j i‖ * ‖B j i‖ := by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : ι × ι ↦ ‖A p.1 p.2‖) (fun p : ι × ι ↦ ‖B p.1 p.2‖)
  rw [hsum_A, hsum_B] at hcs
  have hpB0 : 0 ≤ B.purity := hsum_B ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_le : (∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤ 1 := by
    calc (∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2
        ≤ A.purity * B.purity := hcs
      _ ≤ 1 * 1 := mul_le_mul hpA hpB hpB0 zero_le_one
      _ = 1 := one_mul 1
  have hnorm_le : ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ ≤ 1 := by
    nlinarith [Finset.sum_nonneg (s := Finset.univ)
      fun (p : ι × ι) _ ↦ mul_nonneg (norm_nonneg (A p.1 p.2)) (norm_nonneg (B p.1 p.2))]
  exact hre_bound.trans hnorm_le

private lemma cfc_sqrt_conj_of_conjTranspose_mul_self
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hUhU : Uᴴ * U = 1)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    CFC.sqrt (U * ρ * Uᴴ) = U * CFC.sqrt ρ * Uᴴ := by
  have hsqrt_pos : (CFC.sqrt ρ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hconj_pos : (U * CFC.sqrt ρ * Uᴴ).PosSemidef :=
    (posSemidef_conj_iff_of_conjTranspose_mul_self hUhU).mpr hsqrt_pos
  have hsq : (U * CFC.sqrt ρ * Uᴴ) * (U * CFC.sqrt ρ * Uᴴ) = U * ρ * Uᴴ := by
    calc (U * CFC.sqrt ρ * Uᴴ) * (U * CFC.sqrt ρ * Uᴴ)
        = U * CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt ρ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt ρ * CFC.sqrt ρ) * Uᴴ := by
          simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * ρ * Uᴴ := by rw [cfc_sqrt_mul_cfc_sqrt_eq hρ]
  exact (CFC.sqrt_unique hsq hconj_pos.nonneg)

/-- For every two-qubit density matrix $\rho$, $\mathcal{C}(\rho) \le 1$. -/
theorem twoQubitConcurrence_le_one {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) : twoQubitConcurrence ρ ≤ 1 := by
  rw [twoQubitConcurrence_of_posSemidef hρ.posSemidef]
  refine max_le (by norm_num) ?_
  set W := woottersMatrix ρ
  have hW : W.PosSemidef := woottersMatrix_posSemidef hρ.posSemidef
  have hWh := hW.isHermitian
  let cardEq : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  let e : Fin (Fintype.card (Fin 2 × Fin 2)) ≃ Fin 2 × Fin 2 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have htr_re : Complex.re W.trace =
      ∑ i : Fin 4, hWh.eigenvalues₀ (Fin.cast cardEq.symm i) := by
    have htr := hWh.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr
    rw [Complex.re_sum] at hre
    have heq :
        (∑ i : Fin 2 × Fin 2, Complex.re (hWh.eigenvalues i : ℂ)) =
          ∑ k : Fin 4, hWh.eigenvalues₀ (Fin.cast cardEq.symm k) := by
      have h1 : (∑ i : Fin 2 × Fin 2, Complex.re (hWh.eigenvalues i : ℂ)) =
          ∑ k : Fin (Fintype.card (Fin 2 × Fin 2)), hWh.eigenvalues₀ k := by
        refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
        dsimp only [e]
        rw [hWh.eigenvalues_apply_equivOfCardEq, Complex.ofReal_re]
      rw [h1]
      exact Fintype.sum_equiv (Fin.castOrderIso cardEq).symm.toEquiv _ _ fun _ ↦ rfl
    exact hre.trans heq
  have htr_le : Complex.re W.trace ≤ 1 := by
    have hW_mul : W.trace = (ρ * twoQubitSpinFlipConj ρ).trace := by
      dsimp only [W, woottersMatrix]
      rw [trace_mul_comm, ← Matrix.mul_assoc, cfc_sqrt_mul_cfc_sqrt_eq hρ.posSemidef,
        trace_mul_comm]
    have hρt := twoQubitSpinFlipConj_isDensityMatrix hρ
    rw [hW_mul]
    exact re_trace_conjTranspose_mul_le_of_purity_le_one
      hρ.isHermitian hρt.isHermitian hρ.purity_le_one hρt.purity_le_one
  have hnonneg : ∀ k : Fin 4, 0 ≤ hWh.eigenvalues₀ (Fin.cast cardEq.symm k) :=
    fun k ↦ hW.eigenvalues₀_nonneg _
  have hlam0_le : hWh.eigenvalues₀ (Fin.cast cardEq.symm 0) ≤ 1 := by
    have hle : hWh.eigenvalues₀ (Fin.cast cardEq.symm 0) ≤
        ∑ k : Fin 4, hWh.eigenvalues₀ (Fin.cast cardEq.symm k) :=
      Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ 0)
    exact hle.trans (htr_re ▸ htr_le)
  have hsqrt0 : Real.sqrt (hWh.eigenvalues₀ (Fin.cast cardEq.symm 0)) ≤ 1 := by
    calc Real.sqrt (hWh.eigenvalues₀ (Fin.cast cardEq.symm 0))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlam0_le
      _ = 1 := Real.sqrt_one
  have h1 : 0 ≤ Real.sqrt (hWh.eigenvalues₀ (Fin.cast cardEq.symm 1)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (hWh.eigenvalues₀ (Fin.cast cardEq.symm 2)) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt (hWh.eigenvalues₀ (Fin.cast cardEq.symm 3)) := Real.sqrt_nonneg _
  linarith

private lemma twoQubitSpinFlip_comm_transpose_conj {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU_sym : U * twoQubitSpinFlip = twoQubitSpinFlip * U.map (starRingEnd ℂ)) :
    ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      twoQubitSpinFlipConj (U * ρ * Uᴴ) = U * twoQubitSpinFlipConj ρ * Uᴴ := by
  intro ρ
  have hmap_mul : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
    intro A B; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hUh : (Uᴴ).map (starRingEnd ℂ) = Uᵀ := by
    ext i j; simp [conjTranspose_apply, transpose_apply]
  have hU_sym2 : twoQubitSpinFlip * U.map (starRingEnd ℂ) = U * twoQubitSpinFlip := hU_sym.symm
  have hUh_sym :
      (Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip = twoQubitSpinFlip * Uᴴ := by
    have hconj := congrArg Matrix.conjTranspose hU_sym
    simp only [conjTranspose_mul, twoQubitSpinFlip_isHermitian.eq] at hconj
    have hmap_eq : (U.map (starRingEnd ℂ))ᴴ = Uᵀ := by
      ext i j; simp [conjTranspose_apply, transpose_apply]
    rw [hUh, ← hmap_eq]
    exact hconj.symm
  calc twoQubitSpinFlipConj (U * ρ * Uᴴ)
      = twoQubitSpinFlip * (U * ρ * Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip := by
          rw [twoQubitSpinFlipConj_def]
    _ = twoQubitSpinFlip * U.map (starRingEnd ℂ) * ρ.map (starRingEnd ℂ) *
          ((Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip) := by
        simp only [hmap_mul, Matrix.mul_assoc]
    _ = (U * twoQubitSpinFlip) * ρ.map (starRingEnd ℂ) * (twoQubitSpinFlip * Uᴴ) := by
        rw [hU_sym2, hUh_sym]
    _ = U * (twoQubitSpinFlip * ρ.map (starRingEnd ℂ) * twoQubitSpinFlip) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * twoQubitSpinFlipConj ρ * Uᴴ := by rw [twoQubitSpinFlipConj_def]

/-- Unitary conjugation preserving spin-flip covariance preserves Wootters concurrence. -/
theorem twoQubitConcurrence_conj_unitaryGroup {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hspin : U * twoQubitSpinFlip = twoQubitSpinFlip * U.map (starRingEnd ℂ))
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitConcurrence (U * ρ * Uᴴ) = twoQubitConcurrence ρ := by
  have hUhU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  by_cases hρ : ρ.PosSemidef
  · have hUρ : (U * ρ * Uᴴ).PosSemidef :=
      (posSemidef_conj_iff_of_conjTranspose_mul_self hUhU).mpr hρ
    have hW_conj : woottersMatrix (U * ρ * Uᴴ) = U * woottersMatrix ρ * Uᴴ := by
      rw [woottersMatrix_def, woottersMatrix_def, cfc_sqrt_conj_of_conjTranspose_mul_self hUhU hρ,
        twoQubitSpinFlip_comm_transpose_conj hspin ρ]
      calc (U * CFC.sqrt ρ * Uᴴ) * (U * twoQubitSpinFlipConj ρ * Uᴴ) *
            (U * CFC.sqrt ρ * Uᴴ)
          = U * CFC.sqrt ρ * (Uᴴ * U) * twoQubitSpinFlipConj ρ * (Uᴴ * U) *
              CFC.sqrt ρ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.sqrt ρ * twoQubitSpinFlipConj ρ * CFC.sqrt ρ) * Uᴴ := by
              simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
    have hch : (woottersMatrix (U * ρ * Uᴴ)).charpoly = (woottersMatrix ρ).charpoly := by
      rw [hW_conj, charpoly_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
    have heig := eigenvalues₀_eq_of_charpoly_eq
      (woottersMatrix_isHermitian hUρ) (woottersMatrix_isHermitian hρ) hch
    rw [twoQubitConcurrence_of_posSemidef hUρ, twoQubitConcurrence_of_posSemidef hρ, heig]
  · have hUρ : ¬ (U * ρ * Uᴴ).PosSemidef := by
      rwa [posSemidef_conj_iff_of_conjTranspose_mul_self hUhU]
    rw [twoQubitConcurrence_eq_of_not_posSemidef hUρ, twoQubitConcurrence_eq_of_not_posSemidef hρ]

private lemma det_two_mul_pauliYMat_comm {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    U * QuantumInformation.pauliYMat =
      (U.det) • (QuantumInformation.pauliYMat * U.map (starRingEnd ℂ)) := by
  have hUhU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hUUh : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hadj : U.adjugate = U.det • Uᴴ := by
    have hmul : U * U.adjugate = U * (U.det • Uᴴ) := by
      rw [Matrix.mul_adjugate, Matrix.mul_smul, hUUh]
    have hinv : Uᴴ * (U * U.adjugate) = Uᴴ * (U * (U.det • Uᴴ)) := congrArg (Uᴴ * ·) hmul
    simpa only [← Matrix.mul_assoc, hUhU, Matrix.one_mul] using hinv
  have hdet_u : U.det * starRingEnd ℂ U.det = 1 := by
    have hm := congrArg Matrix.det hUUh
    rw [det_mul, det_conjTranspose, det_one] at hm
    exact hm
  have h01 : U 0 1 = -(U.det * starRingEnd ℂ (U 1 0)) := by
    have h := congrFun (congrFun hadj 0) 1
    have hL : U.adjugate 0 1 = -(U 0 1) := by simp [adjugate_fin_two]
    have hR : (U.det • Uᴴ) 0 1 = U.det * starRingEnd ℂ (U 1 0) := by
      simp [conjTranspose_apply]
    rw [hL, hR] at h
    exact neg_inj.mp (by simpa using h)
  have h10 : U 1 0 = -(U.det * starRingEnd ℂ (U 0 1)) := by
    have h := congrFun (congrFun hadj 1) 0
    have hL : U.adjugate 1 0 = -(U 1 0) := by simp [adjugate_fin_two]
    have hR : (U.det • Uᴴ) 1 0 = U.det * starRingEnd ℂ (U 0 1) := by
      simp [conjTranspose_apply]
    rw [hL, hR] at h
    exact neg_inj.mp (by simpa using h)
  have h00 : U 0 0 = U.det * starRingEnd ℂ (U 1 1) := by
    have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hadj 0) 0)
    have hL : U.adjugate 0 0 = U 1 1 := by simp [adjugate_fin_two]
    have hR : (U.det • Uᴴ) 0 0 = U.det * starRingEnd ℂ (U 0 0) := by
      simp [conjTranspose_apply]
    rw [hL, hR, map_mul, Complex.conj_conj] at h
    calc U 0 0
        = (U.det * starRingEnd ℂ U.det) * U 0 0 := by rw [hdet_u, one_mul]
      _ = U.det * (starRingEnd ℂ U.det * U 0 0) := by ring
      _ = U.det * starRingEnd ℂ (U 1 1) := by rw [← h]
  have h11 : U 1 1 = U.det * starRingEnd ℂ (U 0 0) := by
    have h := congrFun (congrFun hadj 0) 0
    have hL : U.adjugate 0 0 = U 1 1 := by simp [adjugate_fin_two]
    have hR : (U.det • Uᴴ) 0 0 = U.det * starRingEnd ℂ (U 0 0) := by
      simp [conjTranspose_apply]
    rw [hL, hR] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Fin.zero_eta, Fin.mk_one]
  · simp only [QuantumInformation.pauliYMat_apply_zero_zero,
      QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_zero_one]
    rw [h01]; ring
  · simp only [QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_one, QuantumInformation.pauliYMat_apply_zero_zero]
    rw [h00]; ring
  · simp only [QuantumInformation.pauliYMat_apply_zero_zero,
      QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one]
    rw [h11]; ring
  · simp only [QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_one, QuantumInformation.pauliYMat_apply_one_zero]
    rw [h10]; ring

/-- **Local unitary invariance of Wootters concurrence**: for any single-qubit unitaries
$U_1, U_2 \in U(2)$ and two-qubit matrix $\rho$,
$\mathcal{C}\bigl((U_1 \otimes U_2)\,\rho\,(U_1 \otimes U_2)^\dagger\bigr) = \mathcal{C}(\rho)$. -/
theorem twoQubitConcurrence_localUnitary {U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitConcurrence ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ) = twoQubitConcurrence ρ := by
  have hUmem : U₁ ⊗ₖ U₂ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    change U₁ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) at hU₁
    change U₂ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) at hU₂
    exact kronecker_mem_unitary hU₁ hU₂
  have hUhU : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hUmem
  have hspin_det :
      (U₁ ⊗ₖ U₂) * twoQubitSpinFlip =
        (U₁.det * U₂.det) • (twoQubitSpinFlip * (U₁ ⊗ₖ U₂).map (starRingEnd ℂ)) := by
    have hmap_kron :
        (U₁ ⊗ₖ U₂).map (starRingEnd ℂ) =
          U₁.map (starRingEnd ℂ) ⊗ₖ U₂.map (starRingEnd ℂ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [Matrix.map_apply]
    rw [twoQubitSpinFlip_def, hmap_kron, ← mul_kronecker_mul, det_two_mul_pauliYMat_comm hU₁,
      det_two_mul_pauliYMat_comm hU₂, smul_kronecker, kronecker_smul, smul_smul,
      ← mul_kronecker_mul]
  have hmap_mul : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
    intro A B; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hdet_norm : ‖U₁.det * U₂.det‖ = 1 := by
    have h1 : U₁.det * starRingEnd ℂ U₁.det = 1 := by
      have hm := congrArg Matrix.det (mem_unitaryGroup_iff.mp hU₁)
      rw [star_eq_conjTranspose, det_mul, det_conjTranspose, det_one] at hm
      exact hm
    have h2 : U₂.det * starRingEnd ℂ U₂.det = 1 := by
      have hm := congrArg Matrix.det (mem_unitaryGroup_iff.mp hU₂)
      rw [star_eq_conjTranspose, det_mul, det_conjTranspose, det_one] at hm
      exact hm
    have hmul : (U₁.det * U₂.det) * starRingEnd ℂ (U₁.det * U₂.det) = 1 := by
      rw [map_mul]
      calc (U₁.det * U₂.det) * (starRingEnd ℂ U₁.det * starRingEnd ℂ U₂.det)
          = (U₁.det * starRingEnd ℂ U₁.det) * (U₂.det * starRingEnd ℂ U₂.det) := by ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1
    have hnorm_sq : ‖U₁.det * U₂.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (U₁.det * U₂.det)]
  have hconj_spin :
      twoQubitSpinFlipConj ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ) =
        (U₁ ⊗ₖ U₂) * twoQubitSpinFlipConj ρ * (U₁ ⊗ₖ U₂)ᴴ := by
    set U := U₁ ⊗ₖ U₂
    set α : ℂ := U₁.det * U₂.det
    have hα : α * starRingEnd ℂ α = 1 := by
      rw [Complex.mul_conj', hdet_norm, ← Complex.ofReal_pow, one_pow, Complex.ofReal_one]
    have hαne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
    have hspin1 : twoQubitSpinFlip * U.map (starRingEnd ℂ) = α⁻¹ • (U * twoQubitSpinFlip) := by
      have := congrArg (fun M ↦ α⁻¹ • M) hspin_det
      simpa [smul_smul, inv_mul_cancel₀ hαne] using this.symm
    have hspin2 : (Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip =
        α • (twoQubitSpinFlip * Uᴴ) := by
      have hst : starRingEnd ℂ α = α⁻¹ := eq_inv_of_mul_eq_one_right hα
      have hconj := congrArg Matrix.conjTranspose hspin_det
      simp only [conjTranspose_mul, conjTranspose_smul, twoQubitSpinFlip_isHermitian.eq] at hconj
      have hmap_eq : (U.map (starRingEnd ℂ))ᴴ = (Uᴴ).map (starRingEnd ℂ) := by
        ext i j; simp [conjTranspose_apply]
      have hαst : star α = α⁻¹ := by simpa [Complex.star_def] using hst
      have hconj' : twoQubitSpinFlip * Uᴴ =
          α⁻¹ • ((Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip) := by
        simpa only [U, α, hαst, hmap_eq] using hconj
      have hmul := congrArg (fun M ↦ α • M) hconj'
      simpa [smul_smul, mul_inv_cancel₀ hαne] using hmul.symm
    calc twoQubitSpinFlipConj (U * ρ * Uᴴ)
        = twoQubitSpinFlip * (U * ρ * Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip := by
            rw [twoQubitSpinFlipConj_def]
      _ = (twoQubitSpinFlip * U.map (starRingEnd ℂ)) * ρ.map (starRingEnd ℂ) *
            ((Uᴴ).map (starRingEnd ℂ) * twoQubitSpinFlip) := by
          simp only [hmap_mul, Matrix.mul_assoc]
      _ = (α⁻¹ • (U * twoQubitSpinFlip)) * ρ.map (starRingEnd ℂ) *
            (α • (twoQubitSpinFlip * Uᴴ)) := by
          rw [hspin1, hspin2]
      _ = (α⁻¹ * α) • (U * (twoQubitSpinFlip * ρ.map (starRingEnd ℂ) * twoQubitSpinFlip) *
            Uᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm α⁻¹ α]
      _ = U * twoQubitSpinFlipConj ρ * Uᴴ := by
          rw [inv_mul_cancel₀ hαne, one_smul, twoQubitSpinFlipConj_def]
  by_cases hρ : ρ.PosSemidef
  · have hUρ : ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ).PosSemidef :=
      (posSemidef_conj_iff_of_conjTranspose_mul_self hUhU).mpr hρ
    have hW_conj :
        woottersMatrix ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ) =
          (U₁ ⊗ₖ U₂) * woottersMatrix ρ * (U₁ ⊗ₖ U₂)ᴴ := by
      rw [woottersMatrix_def, woottersMatrix_def,
        cfc_sqrt_conj_of_conjTranspose_mul_self hUhU hρ, hconj_spin]
      calc ((U₁ ⊗ₖ U₂) * CFC.sqrt ρ * (U₁ ⊗ₖ U₂)ᴴ) *
              ((U₁ ⊗ₖ U₂) * twoQubitSpinFlipConj ρ * (U₁ ⊗ₖ U₂)ᴴ) *
              ((U₁ ⊗ₖ U₂) * CFC.sqrt ρ * (U₁ ⊗ₖ U₂)ᴴ)
          = (U₁ ⊗ₖ U₂) * CFC.sqrt ρ * ((U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂)) * twoQubitSpinFlipConj ρ *
              ((U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂)) * CFC.sqrt ρ * (U₁ ⊗ₖ U₂)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = (U₁ ⊗ₖ U₂) * (CFC.sqrt ρ * twoQubitSpinFlipConj ρ * CFC.sqrt ρ) *
              (U₁ ⊗ₖ U₂)ᴴ := by
              simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
    have hch :
        (woottersMatrix ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ)).charpoly =
          (woottersMatrix ρ).charpoly := by
      rw [hW_conj, charpoly_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
    have heig := eigenvalues₀_eq_of_charpoly_eq
      (woottersMatrix_isHermitian hUρ) (woottersMatrix_isHermitian hρ) hch
    rw [twoQubitConcurrence_of_posSemidef hUρ, twoQubitConcurrence_of_posSemidef hρ, heig]
  · have hUρ : ¬ ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ).PosSemidef := by
      rwa [posSemidef_conj_iff_of_conjTranspose_mul_self hUhU]
    rw [twoQubitConcurrence_eq_of_not_posSemidef hUρ, twoQubitConcurrence_eq_of_not_posSemidef hρ]

end BasicProperties

/-! ### Section 3: Pure-State Concurrence, Bell State, and Single-Excitation X-States -/

section PureAndXStates

/-- For a unit two-qubit vector $\psi : \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \to \mathbb{C}$,
the Wootters matrix $R(|\psi\rangle\langle\psi|)$ equals
$4|\psi_{00}\psi_{11} - \psi_{01}\psi_{10}|^2 |\psi\rangle\langle\psi|$. -/
theorem woottersMatrix_pureVecDensity_eq {ψ : Fin 2 × Fin 2 → ℂ}
    (hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) :
    woottersMatrix (pureVecDensity ψ) =
      ((4 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖ ^ 2 : ℝ) : ℂ) • pureVecDensity ψ := by
  have hsqrt : CFC.sqrt (pureVecDensity ψ) = pureVecDensity ψ := by
    refine CFC.sqrt_unique ?_ (pureVecDensity_posSemidef ψ).nonneg
    exact pureVecDensity_mul_self_of_norm_eq_one hψ
  rw [woottersMatrix_def, hsqrt]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hprod :
      (pureVecDensity ψ * twoQubitSpinFlipConj (pureVecDensity ψ) * pureVecDensity ψ)
          (i₁, i₂) (j₁, j₂) =
        ((star ψ ⬝ᵥ (twoQubitSpinFlip *ᵥ star ψ)) *
          (star (twoQubitSpinFlip *ᵥ star ψ) ⬝ᵥ ψ)) * pureVecDensity ψ (i₁, i₂) (j₁, j₂) := by
    simp only [Matrix.mul_apply, twoQubitSpinFlipConj_def, pureVecDensity_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitSpinFlip_apply,
        QuantumInformation.pauliYMat_apply_zero_zero,
        QuantumInformation.pauliYMat_apply_zero_one,
        QuantumInformation.pauliYMat_apply_one_zero,
        QuantumInformation.pauliYMat_apply_one_one, mulVec, dotProduct] <;> ring
  have hscalar :
      (star ψ ⬝ᵥ (twoQubitSpinFlip *ᵥ star ψ)) * (star (twoQubitSpinFlip *ᵥ star ψ) ⬝ᵥ ψ) =
        ((4 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
    have hs1 :
        star ψ ⬝ᵥ (twoQubitSpinFlip *ᵥ star ψ) =
          -2 * starRingEnd ℂ (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) := by
      simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        twoQubitSpinFlip_apply, QuantumInformation.pauliYMat_apply_zero_zero,
        QuantumInformation.pauliYMat_apply_zero_one,
        QuantumInformation.pauliYMat_apply_one_zero,
        QuantumInformation.pauliYMat_apply_one_one]
      ring
    have hs2 :
        star (twoQubitSpinFlip *ᵥ star ψ) ⬝ᵥ ψ =
          -2 * (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) := by
      simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        twoQubitSpinFlip_apply, QuantumInformation.pauliYMat_apply_zero_zero,
        QuantumInformation.pauliYMat_apply_zero_one,
        QuantumInformation.pauliYMat_apply_one_zero,
        QuantumInformation.pauliYMat_apply_one_one]
      ring
    rw [hs1, hs2]
    set z := ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)
    have hzz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    calc (-2 * starRingEnd ℂ z) * (-2 * z) = 4 * (z * starRingEnd ℂ z) := by ring
      _ = 4 * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
      _ = ((4 * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hprod, hscalar]
  rfl

/-- **Pure-state two-qubit concurrence formula**: for any unit vector
$\psi : \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \to \mathbb{C}$,
$\mathcal{C}(|\psi\rangle\langle\psi|) = 2\lvert \psi_{00}\psi_{11} - \psi_{01}\psi_{10} \rvert$. -/
theorem twoQubitConcurrence_pureVecDensity {ψ : Fin 2 × Fin 2 → ℂ}
    (hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) :
    twoQubitConcurrence (pureVecDensity ψ) =
      2 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖ := by
  have hρ := isDensityMatrix_pureVecDensity hψ
  set d := ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖
  set c : ℝ := 4 * d ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hW_eq : woottersMatrix (pureVecDensity ψ) = (c : ℂ) • pureVecDensity ψ := by
    simpa [c, d] using woottersMatrix_pureVecDensity_eq hψ
  have hch_W : (woottersMatrix (pureVecDensity ψ)).charpoly =
      (X - C (c : ℂ)) * (X - C (0 : ℂ)) * (X - C (0 : ℂ)) * (X - C (0 : ℂ)) := by
    rw [hW_eq]
    have hW_herm : ((c : ℂ) • pureVecDensity ψ).IsHermitian := by
      rw [← hW_eq]
      exact woottersMatrix_isHermitian hρ.posSemidef
    have htr_W : ((c : ℂ) • pureVecDensity ψ).trace = (c : ℂ) := by
      rw [trace_smul, hρ.trace, smul_eq_mul, mul_one]
    have hrank_le : ((c : ℂ) • pureVecDensity ψ).rank ≤ 1 := by
      have hsub : ((c : ℂ) • pureVecDensity ψ) = vecMulVec ((c : ℂ) • ψ) (star ψ) := by
        ext a b
        simp [vecMulVec_apply, pureVecDensity_apply, mul_assoc]
      rw [hsub]
      exact rank_vecMulVec_le _ _
    have hW_pos : ((c : ℂ) • pureVecDensity ψ).PosSemidef := by
      rw [← hW_eq]
      exact woottersMatrix_posSemidef hρ.posSemidef
    have hcard_eigs : ∀ i : Fin 4, 1 ≤ (i : ℕ) →
        hW_herm.eigenvalues₀ (Fin.cast (by decide) i) = 0 := fun i hi ↦
      hW_pos.eigenvalues₀_eq_zero_of_rank_le hrank_le (Fin.cast (by decide) i) hi
    have hsum : ∑ i : Fin 4, hW_herm.eigenvalues₀ (Fin.cast (by decide) i) = c := by
      have htr1 := congrArg Complex.re hW_herm.trace_eq_sum_eigenvalues
      rw [htr_W, Complex.ofReal_re, Complex.re_sum] at htr1
      have hre : (∑ i : Fin 2 × Fin 2, Complex.re (hW_herm.eigenvalues i : ℂ)) =
          ∑ k : Fin 4, hW_herm.eigenvalues₀ (Fin.cast (by decide) k) := by
        let e : Fin (Fintype.card (Fin 2 × Fin 2)) ≃ Fin 2 × Fin 2 :=
          Fintype.equivOfCardEq (Fintype.card_fin _)
        have h1 : (∑ i : Fin 2 × Fin 2, Complex.re (hW_herm.eigenvalues i : ℂ)) =
            ∑ k : Fin (Fintype.card (Fin 2 × Fin 2)), hW_herm.eigenvalues₀ k := by
          refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
          dsimp only [e]
          rw [hW_herm.eigenvalues_apply_equivOfCardEq, Complex.ofReal_re]
        rw [h1]
        exact Fintype.sum_equiv (Fin.castOrderIso (by decide)).symm.toEquiv _ _ fun _ ↦ rfl
      exact hre.symm.trans htr1.symm
    have h0_eq :
        hW_herm.eigenvalues₀ (Fin.cast (by decide : 4 = Fintype.card (Fin 2 × Fin 2)) 0) = c := by
      have hsum4 :
          hW_herm.eigenvalues₀ (Fin.cast (by decide : 4 = Fintype.card (Fin 2 × Fin 2)) 0) +
          hW_herm.eigenvalues₀ (Fin.cast (by decide : 4 = Fintype.card (Fin 2 × Fin 2)) 1) +
          hW_herm.eigenvalues₀ (Fin.cast (by decide : 4 = Fintype.card (Fin 2 × Fin 2)) 2) +
          hW_herm.eigenvalues₀ (Fin.cast (by decide : 4 = Fintype.card (Fin 2 × Fin 2)) 3) = c := by
        simpa [Fin.sum_univ_four, add_assoc] using hsum
      rw [hcard_eigs 1 (by decide), hcard_eigs 2 (by decide), hcard_eigs 3 (by decide)] at hsum4
      linarith
    rw [hW_herm.charpoly_eq]
    have hprod :
        (∏ i : Fin 2 × Fin 2, (X - C (hW_herm.eigenvalues i : ℂ))) =
          ∏ k : Fin 4, (X - C (hW_herm.eigenvalues₀ (Fin.cast (by decide) k) : ℂ)) := by
      let e : Fin (Fintype.card (Fin 2 × Fin 2)) ≃ Fin 2 × Fin 2 :=
        Fintype.equivOfCardEq (Fintype.card_fin _)
      have h1 : (∏ i : Fin 2 × Fin 2, (X - C (hW_herm.eigenvalues i : ℂ))) =
          ∏ k : Fin (Fintype.card (Fin 2 × Fin 2)), (X - C (hW_herm.eigenvalues₀ k : ℂ)) := by
        refine (Fintype.prod_equiv e _ _ fun k ↦ ?_).symm
        dsimp only [e]
        rw [hW_herm.eigenvalues_apply_equivOfCardEq]
      rw [h1]
      exact Fintype.prod_equiv (Fin.castOrderIso (by decide)).symm.toEquiv _ _ fun _ ↦ rfl
    trans ∏ k : Fin 4, (X - C (hW_herm.eigenvalues₀ (Fin.cast (by decide) k) : ℂ))
    · exact hprod
    · rw [Fin.prod_univ_four, h0_eq, hcard_eigs 1 (by decide), hcard_eigs 2 (by decide),
        hcard_eigs 3 (by decide)]
      simp only [Complex.ofReal_zero]
  have hW_eigs := eigenvalues₀_from_real_roots (woottersMatrix_isHermitian hρ.posSemidef)
    (μ₀ := c) (μ₁ := 0) (μ₂ := 0) (μ₃ := 0) ⟨hc_nonneg, le_rfl, le_rfl⟩ hch_W
  rw [twoQubitConcurrence_of_posSemidef hρ.posSemidef, hW_eigs.1, hW_eigs.2.1, hW_eigs.2.2.1,
    hW_eigs.2.2.2, Real.sqrt_zero, sub_zero, sub_zero, sub_zero]
  have hsqrt_c : Real.sqrt c = 2 * d := by
    rw [show c = (2 * d) ^ 2 by dsimp [c]; ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt_c, max_eq_right (by positivity)]

/-- Every two-qubit product pure state $u \otimes w$ has concurrence $0$. -/
theorem twoQubitConcurrence_pureVecDensity_prod {u w : Fin 2 → ℂ}
    (hu : ∑ i : Fin 2, ‖u i‖ ^ 2 = 1) (hw : ∑ j : Fin 2, ‖w j‖ ^ 2 = 1) :
    twoQubitConcurrence (pureVecDensity (fun p : Fin 2 × Fin 2 ↦ u p.1 * w p.2)) = 0 := by
  have hprod : ∑ p : Fin 2 × Fin 2, ‖u p.1 * w p.2‖ ^ 2 = 1 := by
    simp only [norm_mul, mul_pow, Fintype.sum_prod_type]
    have hfac : (∑ x : Fin 2, ∑ y : Fin 2, ‖u x‖ ^ 2 * ‖w y‖ ^ 2) =
        (∑ x : Fin 2, ‖u x‖ ^ 2) * ∑ y : Fin 2, ‖w y‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfac, hu, hw, mul_one]
  rw [twoQubitConcurrence_pureVecDensity hprod]
  have hz : (u 0 * w 0) * (u 1 * w 1) - (u 0 * w 1) * (u 1 * w 0) = 0 := by ring
  simp [hz]

/-- The maximally entangled Bell state `Matrix.bellState` has Wootters concurrence $1$. -/
theorem twoQubitConcurrence_bellState :
    twoQubitConcurrence (pureVecDensity bellState) = 1 := by
  rw [twoQubitConcurrence_pureVecDensity sum_norm_sq_bellState]
  have hdet : bellState (0, 0) * bellState (1, 1) - bellState (0, 1) * bellState (1, 0) =
      (2⁻¹ : ℂ) := by
    simp only [bellState_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hdet]
  norm_num

private def twoQubitFinFourEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := match p with | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
  invFun i := match i with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma singleExcitationX_isDensityMatrix {q : ℝ} {z : ℂ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : ‖z‖ ^ 2 ≤ q * (1 - q)) :
    (Matrix.of fun i j : Fin 2 × Fin 2 ↦
      match i, j with
      | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ)
      | (0, 1), (1, 0) => starRingEnd ℂ z
      | (1, 0), (0, 1) => z
      | (1, 0), (1, 0) => (q : ℂ)
      | _, _ => 0).IsDensityMatrix := by
  set ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ)
      | (0, 1), (1, 0) => starRingEnd ℂ z
      | (1, 0), (0, 1) => z
      | (1, 0), (1, 0) => (q : ℂ)
      | _, _ => 0
  have hH : ρ.IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [ρ, conjTranspose_apply]
  have hpos : ρ.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    have hexpand : star x ⬝ᵥ (ρ *ᵥ x) =
        ((1 - q : ℝ) : ℂ) * (star (x (0, 1)) * x (0, 1)) +
          star (x (0, 1)) * starRingEnd ℂ z * x (1, 0) +
          star (x (1, 0)) * z * x (0, 1) +
          (q : ℂ) * (star (x (1, 0)) * x (1, 0)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, ρ, of_apply]
      simp only [Fin.isValue, Pi.star_apply, mul_zero, zero_mul, add_zero, zero_add]
      ring
    set u : ℂ := x (0, 1)
    set v : ℂ := x (1, 0)
    have hre : 0 ≤ Complex.re (star x ⬝ᵥ (ρ *ᵥ x)) := by
      rw [hexpand]
      have h1 : Complex.re (((1 - q : ℝ) : ℂ) * (star u * u)) = (1 - q) * ‖u‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have h2 : Complex.re ((q : ℂ) * (star v * v)) = q * ‖v‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have h3 : Complex.re (star u * starRingEnd ℂ z * v) + Complex.re (star v * z * u) =
          2 * Complex.re (star u * starRingEnd ℂ z * v) := by
        have hconj : star v * z * u = starRingEnd ℂ (star u * starRingEnd ℂ z * v) := by
          simp only [Complex.star_def, map_mul, Complex.conj_conj]
          ring
        rw [hconj, Complex.conj_re, two_mul]
      have hre_bound : |Complex.re (star u * starRingEnd ℂ z * v)| ≤ ‖u‖ * ‖z‖ * ‖v‖ := by
        calc |Complex.re (star u * starRingEnd ℂ z * v)|
            ≤ ‖star u * starRingEnd ℂ z * v‖ := Complex.abs_re_le_norm _
          _ = ‖u‖ * ‖z‖ * ‖v‖ := by
              rw [norm_mul, norm_mul, norm_star, Complex.norm_conj]
      have hq_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      have hcs : 2 * (‖u‖ * ‖z‖ * ‖v‖) ≤ (1 - q) * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt (1 - q) * ‖u‖ - Real.sqrt q * ‖v‖) ^ 2 := sq_nonneg _
        have hcross : ‖z‖ ≤ Real.sqrt (q * (1 - q)) := by
          calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
            _ ≤ Real.sqrt (q * (1 - q)) := Real.sqrt_le_sqrt hz
        have hsqrt_prod : Real.sqrt (q * (1 - q)) = Real.sqrt q * Real.sqrt (1 - q) :=
          Real.sqrt_mul hq0 (1 - q)
        have hmul1 : 2 * (‖u‖ * ‖z‖ * ‖v‖) ≤
            2 * (Real.sqrt (1 - q) * ‖u‖ * (Real.sqrt q * ‖v‖)) := by
          calc 2 * (‖u‖ * ‖z‖ * ‖v‖)
              = 2 * (‖u‖ * ‖v‖ * ‖z‖) := by ring
            _ ≤ 2 * (‖u‖ * ‖v‖ * (Real.sqrt q * Real.sqrt (1 - q))) := by
                gcongr; rwa [← hsqrt_prod]
            _ = 2 * (Real.sqrt (1 - q) * ‖u‖ * (Real.sqrt q * ‖v‖)) := by ring
        have hmul2 : 2 * (Real.sqrt (1 - q) * ‖u‖ * (Real.sqrt q * ‖v‖)) ≤
            (Real.sqrt (1 - q) * ‖u‖) ^ 2 + (Real.sqrt q * ‖v‖) ^ 2 := by nlinarith
        have hsq1 : (Real.sqrt (1 - q) * ‖u‖) ^ 2 = (1 - q) * ‖u‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hq_nonneg]
        have hsq2 : (Real.sqrt q * ‖v‖) ^ 2 = q * ‖v‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hq0]
        linarith
      rw [Complex.add_re, Complex.add_re, Complex.add_re, h1, h2]
      have h3' : -(‖u‖ * ‖z‖ * ‖v‖) ≤ Complex.re (star u * starRingEnd ℂ z * v) :=
        (abs_le.mp hre_bound).1
      linarith
    have him : Complex.im (star x ⬝ᵥ (ρ *ᵥ x)) = 0 := by
      have hconj := congrArg star (hH.star_dotProduct_mulVec_comm x x)
      have hself : starRingEnd ℂ (star x ⬝ᵥ (ρ *ᵥ x)) = star x ⬝ᵥ (ρ *ᵥ x) := by
        simpa [Complex.star_def] using hconj.symm
      exact Complex.conj_eq_iff_im.mp hself
    rw [Complex.le_def]
    exact ⟨hre, him.symm⟩
  refine isDensityMatrix_iff.mpr ⟨hpos, ?_⟩
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ρ, of_apply]
  push_cast
  ring

/-- Characteristic polynomial of the Wootters matrix for a single-excitation X-state. -/
theorem woottersMatrix_singleExcitationX_charpoly {q : ℝ} {z : ℂ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : ‖z‖ ^ 2 ≤ q * (1 - q)) :
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j ↦
        match i, j with
        | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ)
        | (0, 1), (1, 0) => starRingEnd ℂ z
        | (1, 0), (0, 1) => z
        | (1, 0), (1, 0) => (q : ℂ)
        | _, _ => 0
    (woottersMatrix ρ).charpoly =
      (X - C (((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ)) *
        (X - C (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ)) *
        (X - C (0 : ℂ)) * (X - C (0 : ℂ)) := by
  intro ρ
  have hρ := singleExcitationX_isDensityMatrix hq0 hq1 hz
  have hchar := woottersMatrix_charpoly_eq hρ.posSemidef
  change (woottersMatrix ρ).charpoly = (ρ * twoQubitSpinFlipConj ρ).charpoly at hchar
  rw [hchar]
  set M := ρ * twoQubitSpinFlipConj ρ
  have hM_eq : M =
      Matrix.of fun i j : Fin 2 × Fin 2 ↦
        match i, j with
        | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z
        | (0, 1), (1, 0) => 2 * ((1 - q : ℝ) : ℂ) * starRingEnd ℂ z
        | (1, 0), (0, 1) => 2 * (q : ℂ) * z
        | (1, 0), (1, 0) => ((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z
        | _, _ => 0 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [M, ρ, twoQubitSpinFlipConj_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, twoQubitSpinFlip_apply,
        QuantumInformation.pauliYMat_apply_zero_zero,
        QuantumInformation.pauliYMat_apply_zero_one,
        QuantumInformation.pauliYMat_apply_one_zero,
        QuantumInformation.pauliYMat_apply_one_one] <;> ring
  have hM_re : (M.reindex twoQubitFinFourEquiv twoQubitFinFourEquiv).charpoly = M.charpoly :=
    Matrix.charpoly_reindex twoQubitFinFourEquiv M
  rw [← hM_re]
  set R := M.reindex twoQubitFinFourEquiv twoQubitFinFourEquiv
  have hR_mat : R =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 1, 1 => ((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z
        | 1, 2 => 2 * ((1 - q : ℝ) : ℂ) * starRingEnd ℂ z
        | 2, 1 => 2 * (q : ℂ) * z
        | 2, 2 => ((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z
        | _, _ => 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, twoQubitFinFourEquiv, hM_eq]
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  have hL : (scalar (Fin 4) t - R).det =
      t ^ 2 * (t ^ 2 - 2 * (((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z) * t +
        (((1 - q : ℝ) : ℂ) * (q : ℂ) - z * starRingEnd ℂ z) ^ 2) := by
    have heq : (scalar (Fin 4) t - R) =
        Matrix.of fun i j : Fin 4 ↦
          match i, j with
          | 0, 0 => t
          | 1, 1 => t - (((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z)
          | 1, 2 => -(2 * ((1 - q : ℝ) : ℂ) * starRingEnd ℂ z)
          | 2, 1 => -(2 * (q : ℂ) * z)
          | 2, 2 => t - (((1 - q : ℝ) : ℂ) * (q : ℂ) + z * starRingEnd ℂ z)
          | 3, 3 => t
          | _, _ => 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hR_mat, Matrix.scalar_apply]
    rw [heq, Matrix.det_fin_four]
    simp only [Matrix.of_apply]
    ring
  have hz_mul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hR_eval :
      ((X - C (((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ)) *
        (X - C (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ)) *
        (X - C (0 : ℂ)) * (X - C (0 : ℂ))).eval t =
      (t - ((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ)) *
        (t - ((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ)) * t * t := by
    simp [eval_mul, eval_sub, eval_X, eval_C]
  have hsum : (Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 + (Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 =
      2 * (q * (1 - q) + ‖z‖ ^ 2) := by
    nlinarith [Real.sq_sqrt (mul_nonneg hq0 (sub_nonneg.mpr hq1))]
  have hprod : (Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 * (Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 =
      (q * (1 - q) - ‖z‖ ^ 2) ^ 2 := by
    calc (Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 * (Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2
        = ((Real.sqrt (q * (1 - q)) + ‖z‖) * (Real.sqrt (q * (1 - q)) - ‖z‖)) ^ 2 := by ring
      _ = (Real.sqrt (q * (1 - q)) ^ 2 - ‖z‖ ^ 2) ^ 2 := by ring
      _ = (q * (1 - q) - ‖z‖ ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hq0 (sub_nonneg.mpr hq1))]
  have hCsum : (((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ) +
      (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ) =
      2 * ((1 - (q : ℂ)) * (q : ℂ) + (‖z‖ : ℂ) ^ 2) := by
    exact_mod_cast hsum.trans (by ring)
  have hCprod : (((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ) *
      (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ) =
      ((1 - (q : ℂ)) * (q : ℂ) - (‖z‖ : ℂ) ^ 2) ^ 2 := by
    exact_mod_cast hprod.trans (by ring)
  have hvieta :
      (t - (((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ)) *
        (t - (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ)) * t * t =
      t ^ 2 * (t ^ 2 - ((((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ) +
          (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ)) * t +
        (((Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 : ℝ) : ℂ) *
          (((Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 : ℝ) : ℂ)) := by ring
  rw [hL, hR_eval, hz_mul, hvieta, hCsum, hCprod]
  push_cast
  ring

/-- **Single-excitation two-qubit X-state concurrence formula**: for any density matrix supported
on $\{|01\rangle, |10\rangle\}$ with populations $1 - q, q$ and coherence $z$ satisfying
$|z|^2 \le q(1 - q)$, $\mathcal{C}(\rho) = 2|z|$. -/
theorem twoQubitConcurrence_singleExcitationX {q : ℝ} {z : ℂ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : ‖z‖ ^ 2 ≤ q * (1 - q)) :
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j ↦
        match i, j with
        | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ)
        | (0, 1), (1, 0) => starRingEnd ℂ z
        | (1, 0), (0, 1) => z
        | (1, 0), (1, 0) => (q : ℂ)
        | _, _ => 0
    ρ.IsDensityMatrix ∧ twoQubitConcurrence ρ = 2 * ‖z‖ := by
  intro ρ
  have hρ := singleExcitationX_isDensityMatrix hq0 hq1 hz
  refine ⟨hρ, ?_⟩
  have hch := woottersMatrix_singleExcitationX_charpoly hq0 hq1 hz
  have hanti :
      (Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 ≤ (Real.sqrt (q * (1 - q)) + ‖z‖) ^ 2 ∧
        (0 : ℝ) ≤ (Real.sqrt (q * (1 - q)) - ‖z‖) ^ 2 ∧ (0 : ℝ) ≤ 0 := by
    refine ⟨?_, sq_nonneg _, le_rfl⟩
    have h1 : 0 ≤ Real.sqrt (q * (1 - q)) := Real.sqrt_nonneg _
    have h2 : 0 ≤ ‖z‖ := norm_nonneg z
    have hdiff : Real.sqrt (q * (1 - q)) - ‖z‖ ≤ Real.sqrt (q * (1 - q)) + ‖z‖ := by linarith
    have hle : |Real.sqrt (q * (1 - q)) - ‖z‖| ≤ Real.sqrt (q * (1 - q)) + ‖z‖ := by
      have hz_le : ‖z‖ ≤ Real.sqrt (q * (1 - q)) := by
        calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq h2).symm
          _ ≤ Real.sqrt (q * (1 - q)) := Real.sqrt_le_sqrt hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz_le)]
      exact hdiff
    nlinarith [abs_nonneg (Real.sqrt (q * (1 - q)) - ‖z‖)]
  have hW_eigs := eigenvalues₀_from_real_roots (woottersMatrix_isHermitian hρ.posSemidef)
    hanti hch
  have hconc := twoQubitConcurrence_of_posSemidef hρ.posSemidef
  change ρ.twoQubitConcurrence = _ at hconc
  rw [hconc, hW_eigs.1, hW_eigs.2.1, hW_eigs.2.2.1, hW_eigs.2.2.2, Real.sqrt_zero,
    sub_zero, sub_zero]
  have hz_le : ‖z‖ ≤ Real.sqrt (q * (1 - q)) := by
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
      _ ≤ Real.sqrt (q * (1 - q)) := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (sub_nonneg.mpr hz_le),
    show Real.sqrt (q * (1 - q)) + ‖z‖ - (Real.sqrt (q * (1 - q)) - ‖z‖) = 2 * ‖z‖ by ring,
    max_eq_right (by positivity)]

/-- A single-excitation two-qubit X-state has zero concurrence if and only if $z = 0$. -/
theorem twoQubitConcurrence_singleExcitationX_eq_zero_iff {q : ℝ} {z : ℂ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : ‖z‖ ^ 2 ≤ q * (1 - q)) :
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j ↦
        match i, j with
        | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ)
        | (0, 1), (1, 0) => starRingEnd ℂ z
        | (1, 0), (0, 1) => z
        | (1, 0), (1, 0) => (q : ℂ)
        | _, _ => 0
    twoQubitConcurrence ρ = 0 ↔ z = 0 := by
  intro ρ
  have h := (twoQubitConcurrence_singleExcitationX hq0 hq1 hz).2
  change twoQubitConcurrence ρ = 2 * ‖z‖ at h
  rw [h]
  simp

/-- For every valid single-excitation X-state ($|z|^2 \le q(1 - q)$), $2|z| \le 1$, with
equality when $q = 1/2$ and $|z| = 1/2$. -/
theorem twoQubitConcurrence_singleExcitationX_le_one {q : ℝ} {z : ℂ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : ‖z‖ ^ 2 ≤ q * (1 - q)) :
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j ↦
        match i, j with
        | (0, 1), (0, 1) => ((1 - q : ℝ) : ℂ)
        | (0, 1), (1, 0) => starRingEnd ℂ z
        | (1, 0), (0, 1) => z
        | (1, 0), (1, 0) => (q : ℂ)
        | _, _ => 0
    twoQubitConcurrence ρ ≤ 1 := by
  exact twoQubitConcurrence_le_one (twoQubitConcurrence_singleExcitationX hq0 hq1 hz).1

/-- Product computational basis witness $|01\rangle\langle 01|$ having concurrence $0$. -/
theorem twoQubitConcurrence_prod_witness :
    let ψ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
    (pureVecDensity ψ).IsDensityMatrix ∧ twoQubitConcurrence (pureVecDensity ψ) = 0 := by
  intro ψ
  have hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1 := by
    simp [ψ, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨isDensityMatrix_pureVecDensity hψ, ?_⟩
  rw [twoQubitConcurrence_pureVecDensity hψ]
  simp [ψ]

/-- Concrete single-excitation X-state witness with $q = 1/2$ and $z = 1/4$ achieving
$\mathcal{C}(\rho) = 1/2 \in (0, 1)$. -/
theorem twoQubitConcurrence_singleExcitationX_witness :
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j ↦
        match i, j with
        | (0, 1), (0, 1) => ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)
        | (0, 1), (1, 0) => starRingEnd ℂ (1 / 4 : ℂ)
        | (1, 0), (0, 1) => (1 / 4 : ℂ)
        | (1, 0), (1, 0) => ((1 / 2 : ℝ) : ℂ)
        | _, _ => 0
    ρ.IsDensityMatrix ∧ twoQubitConcurrence ρ = 1 / 2 := by
  have hz : ‖(1 / 4 : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) * (1 - 1 / 2) := by norm_num
  have h := twoQubitConcurrence_singleExcitationX (q := 1 / 2) (z := 1 / 4)
    (by norm_num) (by norm_num) hz
  refine ⟨h.1, ?_⟩
  simpa using h.2.trans (by norm_num)

end PureAndXStates

end Matrix

end

end
