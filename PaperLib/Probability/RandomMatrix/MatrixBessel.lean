module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Instances.Matrix

/-!
# Ordinary Matrix Bessel Functions for Dyson Symmetry Classes

Foundational theory of ordinary matrix Bessel functions $\varphi_d^{(\tilde{\beta})}(r, s)$ over
the compact Dyson unitary groups `ProbabilityTheory.DysonUnitaryGroup` across the three symmetry
classes $\beta \in \{1, 2, 4\}$, in Lean with standard Lean axioms:

* `ProbabilityTheory.dysonDiagBlock`: block-diagonal embedding
  $\mathrm{diag}(r_0, \dots, r_{d-1}) \otimes I_{\gamma_2(\beta)}$ into
  $M_{\gamma_2(\beta) d}(\mathbb{C})$, with zero, identity, additivity, scaling, trace,
  symplectic commutation, and circular-ensemble conjugation closure lemmas.
* `ProbabilityTheory.matrixBessel`: normalized Haar integral over `DysonUnitaryGroup`, with
  zero/identity evaluations (`matrixBessel_zero_left`, `matrixBessel_zero_right`,
  `matrixBessel_one_left`, `matrixBessel_one_right`), symmetry (`matrixBessel_comm`), unitary
  shift invariance (`matrixBessel_unitary_shift`), dimension-one evaluation
  (`matrixBessel_dim_one`), and global complex differentiability (`differentiable_matrixBessel`,
  `differentiable_matrixBessel_left`, `differentiable_matrixBessel_right`).
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

private def dysonSympSplitEquiv (N : ℕ) :
    Fin N ⊕ Fin N ≃ Fin (DysonIndex.symplectic.gamma2 * N) :=
  (dysonSplitEquiv N).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))

private lemma reindex_dysonSympSplitEquiv_J (N : ℕ) :
    Matrix.reindex (dysonSympSplitEquiv N) (dysonSympSplitEquiv N) (Matrix.J (Fin N) ℂ) =
      dysonSymplecticForm DysonIndex.symplectic N := by
  rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dysonSympSplitEquiv,
    Equiv.symm_trans_apply]
  congr 2

/-- Block-diagonal embedding $\mathrm{diag}(r_0, \dots, r_{d-1}) \otimes I_{\gamma_2(\beta)}$
of $r : \mathrm{Fin}\, d \to \mathbb{C}$ into $M_{\gamma_2(\beta) d}(\mathbb{C})$. -/
def dysonDiagBlock (β : DysonIndex) {d : ℕ} (r : Fin d → ℂ) :
    Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ :=
  Matrix.diagonal fun i : Fin (β.gamma2 * d) ↦
    r ⟨i.1 % d, Nat.mod_lt i.1 (Nat.pos_of_ne_zero fun hd ↦
      Nat.not_lt_zero i.1 (by simpa [hd] using i.isLt))⟩

theorem dysonDiagBlock_def (β : DysonIndex) {d : ℕ} (r : Fin d → ℂ) :
    dysonDiagBlock β r = Matrix.diagonal fun i : Fin (β.gamma2 * d) ↦
      r ⟨i.1 % d, Nat.mod_lt i.1 (Nat.pos_of_ne_zero fun hd ↦
        Nat.not_lt_zero i.1 (by simpa [hd] using i.isLt))⟩ := by
  rfl

@[simp] theorem dysonDiagBlock_zero (β : DysonIndex) (d : ℕ) :
    dysonDiagBlock β (0 : Fin d → ℂ) = 0 := by
  ext i j; rw [dysonDiagBlock_def]; by_cases h : i = j <;> simp [h]

@[simp] theorem dysonDiagBlock_one (β : DysonIndex) (d : ℕ) :
    dysonDiagBlock β (fun _ : Fin d ↦ (1 : ℂ)) = 1 := by
  rw [dysonDiagBlock_def]; exact Matrix.diagonal_one

@[simp] theorem dysonDiagBlock_add (β : DysonIndex) {d : ℕ} (r₁ r₂ : Fin d → ℂ) :
    dysonDiagBlock β (r₁ + r₂) = dysonDiagBlock β r₁ + dysonDiagBlock β r₂ := by
  ext i j; rw [dysonDiagBlock_def, dysonDiagBlock_def, dysonDiagBlock_def]
  by_cases h : i = j <;> simp [h]

@[simp] theorem dysonDiagBlock_smul (β : DysonIndex) {d : ℕ} (c : ℂ) (r : Fin d → ℂ) :
    dysonDiagBlock β (c • r) = c • dysonDiagBlock β r := by
  ext i j; rw [dysonDiagBlock_def, dysonDiagBlock_def]
  by_cases h : i = j <;> simp [h]

theorem trace_dysonDiagBlock (β : DysonIndex) {d : ℕ} (r : Fin d → ℂ) :
    Matrix.trace (dysonDiagBlock β r) = (β.gamma2 : ℂ) * ∑ n : Fin d, r n := by
  rw [dysonDiagBlock_def, Matrix.trace_diagonal]
  cases d with
  | zero => simp
  | succ m =>
    set d := m + 1
    rcases β.eq_cases with rfl | rfl | rfl
    · simp only [DysonIndex.gamma2_orthogonal, Nat.cast_one, one_mul]
      let e : Fin (DysonIndex.orthogonal.gamma2 * d) ≃ Fin d :=
        finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      have hlt : i.1 < m + 1 := (e i).isLt
      congr 1; ext; exact Nat.mod_eq_of_lt hlt
    · simp only [DysonIndex.gamma2_unitary, Nat.cast_one, one_mul]
      let e : Fin (DysonIndex.unitary.gamma2 * d) ≃ Fin d :=
        finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      have hlt : i.1 < m + 1 := (e i).isLt
      congr 1; ext; exact Nat.mod_eq_of_lt hlt
    · simp only [DysonIndex.gamma2_symplectic, Nat.cast_ofNat]
      rw [← Equiv.sum_comp (dysonSympSplitEquiv d), Fintype.sum_sum_type, two_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hval : (dysonSympSplitEquiv d (Sum.inl i)).1 = i.1 := by
          simp [dysonSympSplitEquiv]
        have hlt : i.1 < m + 1 := i.isLt
        congr 1; ext
        change (dysonSympSplitEquiv d (Sum.inl i)).1 % (m + 1) = i.1
        rw [hval, Nat.mod_eq_of_lt hlt]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hval : (dysonSympSplitEquiv d (Sum.inr i)).1 = d + i.1 := by
          simp [dysonSympSplitEquiv]
        have hlt : i.1 < m + 1 := i.isLt
        congr 1; ext
        change (dysonSympSplitEquiv d (Sum.inr i)).1 % (m + 1) = i.1
        rw [hval]; dsimp only [d]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

theorem dysonDiagBlock_symplectic_comm {d : ℕ} (r : Fin d → ℂ) :
    dysonDiagBlock DysonIndex.symplectic r * dysonSymplecticForm DysonIndex.symplectic d =
      dysonSymplecticForm DysonIndex.symplectic d * dysonDiagBlock DysonIndex.symplectic r := by
  ext i j; simp only [dysonDiagBlock_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hJ : dysonSymplecticForm DysonIndex.symplectic d i j = 0
  · simp [hJ]
  · obtain ⟨x | x, hx⟩ := (dysonSympSplitEquiv d).surjective i <;>
      obtain ⟨y | y, hy⟩ := (dysonSympSplitEquiv d).surjective j
    · exfalso; apply hJ
      rw [← hx, ← hy, ← reindex_dysonSympSplitEquiv_J d, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [Matrix.J]
    · have hxy : x = y := by
        by_contra hne; apply hJ
        rw [← hx, ← hy, ← reindex_dysonSympSplitEquiv_J d, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp [Matrix.J, hne]
      subst hxy
      have hix : i.1 = x.1 := by rw [← hx]; simp [dysonSympSplitEquiv]
      have hjx : j.1 = d + x.1 := by rw [← hy]; simp [dysonSympSplitEquiv]
      rw [mul_comm (dysonSymplecticForm DysonIndex.symplectic d i j)]
      congr 2; ext; simp [hix, hjx, Nat.add_mod_left]
    · have hxy : x = y := by
        by_contra hne; apply hJ
        rw [← hx, ← hy, ← reindex_dysonSympSplitEquiv_J d, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp [Matrix.J, hne]
      subst hxy
      have hix : i.1 = d + x.1 := by rw [← hx]; simp [dysonSympSplitEquiv]
      have hjx : j.1 = x.1 := by rw [← hy]; simp [dysonSympSplitEquiv]
      rw [mul_comm (dysonSymplecticForm DysonIndex.symplectic d i j)]
      congr 2; ext; simp [hix, hjx, Nat.add_mod_left]
    · exfalso; apply hJ
      rw [← hx, ← hy, ← reindex_dysonSympSplitEquiv_J d, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [Matrix.J]

theorem conj_dysonDiagBlock_mem_circularEnsemble (β : DysonIndex) (N : ℕ)
    (U : DysonUnitaryGroup β N) (φ : Fin N → ℝ) :
    (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        dysonDiagBlock β (fun j ↦ Complex.exp (Complex.I * φ j)) *
        star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) ∈
      CircularEnsemble β N := by
  let D := dysonDiagBlock β (fun j ↦ Complex.exp (Complex.I * φ j))
  have hD_unitary : D ∈ Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ := by
    dsimp only [D]
    rw [dysonDiagBlock_def, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext i <;> simp [← Complex.exp_conj, ← Complex.exp_add]
  rw [CircularEnsemble_def]
  refine ⟨mul_mem (mul_mem (DysonUnitaryGroup.mem_unitaryGroup U) hD_unitary)
    (Unitary.star_mem (DysonUnitaryGroup.mem_unitaryGroup U)), ?_⟩
  rcases β.eq_cases with rfl | rfl | rfl
  · let Um : Matrix (Fin (DysonIndex.orthogonal.gamma2 * N))
        (Fin (DysonIndex.orthogonal.gamma2 * N)) ℂ := U
    have hUmem : Um ∈ dysonUnitaryCarrier DysonIndex.orthogonal N :=
      DysonUnitaryGroup.mem_carrier_iff.mp U.2
    rw [dysonUnitaryCarrier_def] at hUmem
    simp only [DysonIndex.orthogonal_val, ↓reduceIte] at hUmem
    have hUreal : Um.map star = Um := hUmem.2
    have hstarUt : (star Um)ᵀ = Um := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_transpose, hUreal]
    have hUstarT : Umᵀ = star Um := by
      rw [← Matrix.transpose_inj, Matrix.transpose_transpose]; exact hstarUt.symm
    have hDt : Dᵀ = D := by
      dsimp only [D]; rw [dysonDiagBlock_def, Matrix.diagonal_transpose]
    change IsDysonSelfDual DysonIndex.orthogonal N (Um * D * star Um)
    rw [isDysonSelfDual_orthogonal_iff, Matrix.transpose_mul, Matrix.transpose_mul, hstarUt,
      hDt, hUstarT]
    simp only [Matrix.mul_assoc]
  · exact isDysonSelfDual_unitary _
  · let Um : Matrix (Fin (DysonIndex.symplectic.gamma2 * N))
        (Fin (DysonIndex.symplectic.gamma2 * N)) ℂ := U
    have hUmem : Um ∈ dysonUnitaryCarrier DysonIndex.symplectic N :=
      DysonUnitaryGroup.mem_carrier_iff.mp U.2
    rw [dysonUnitaryCarrier_def] at hUmem
    simp only [DysonIndex.symplectic_val, ↓reduceIte] at hUmem
    let J := dysonSymplecticForm DysonIndex.symplectic N
    have hUsymp : Um * J * Umᵀ = J := hUmem.2
    have hJT : Jᵀ = -J := by
      dsimp only [J]
      rw [dysonSymplecticForm_transpose, DysonIndex.symplectic_val]
      simp only [↓reduceIte]
    have hJsq : J * J = -1 := by
      dsimp only [J]
      rw [dysonSymplecticForm_sq, DysonIndex.symplectic_val]
      simp only [↓reduceIte]
    have hJtJ : Jᵀ * J = 1 := by rw [hJT, neg_mul, hJsq, neg_neg]
    have hUtstar : Umᵀ * (star Um)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, DysonUnitaryGroup.star_mul_self U, Matrix.transpose_one]
    have hstarUt : (star Um)ᵀ = J * Um * Jᵀ := by
      calc
        (star Um)ᵀ
            = (Jᵀ * J) * (star Um)ᵀ := by rw [hJtJ, Matrix.one_mul]
        _ = Jᵀ * (Um * J * Umᵀ) * (star Um)ᵀ := by rw [hUsymp]
        _ = Jᵀ * Um * J * (Umᵀ * (star Um)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Jᵀ * Um * J := by rw [hUtstar, Matrix.mul_one]
        _ = J * Um * Jᵀ := by rw [hJT]; simp only [Matrix.neg_mul, Matrix.mul_neg]
    have hUT : Umᵀ = Jᵀ * star Um * J := by
      calc
        Umᵀ
            = Jᵀ * (J * Umᵀ) := by rw [← Matrix.mul_assoc, hJtJ, Matrix.one_mul]
        _ = Jᵀ * ((star Um * Um) * J * Umᵀ) := by
              rw [DysonUnitaryGroup.star_mul_self U, Matrix.one_mul]
        _ = Jᵀ * star Um * (Um * J * Umᵀ) := by simp only [Matrix.mul_assoc]
        _ = Jᵀ * star Um * J := by rw [hUsymp]
    have hDt : Dᵀ = D := by
      rw [show D = dysonDiagBlock _ _ by rfl, dysonDiagBlock_def, Matrix.diagonal_transpose]
    have hJD : Jᵀ * D * Jᵀ = -D := by
      have hcomm := dysonDiagBlock_symplectic_comm (fun j ↦ Complex.exp (Complex.I * φ j))
      change D * J = J * D at hcomm
      rw [hJT, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
        hcomm, ← Matrix.mul_assoc, hJsq, Matrix.neg_mul, Matrix.one_mul]
    change IsDysonSelfDual DysonIndex.symplectic N (Um * D * star Um)
    rw [isDysonSelfDual_symplectic_iff, Matrix.transpose_mul, Matrix.transpose_mul,
      hstarUt, hDt, hUT]
    calc
      J * Um * Jᵀ * (D * (Jᵀ * star Um * J))
          = J * Um * (Jᵀ * D * Jᵀ) * star Um * J := by simp only [Matrix.mul_assoc]
      _ = J * Um * (-D) * star Um * J := by rw [hJD]
      _ = J * (Um * D * star Um) * Jᵀ := by
          rw [hJT]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Ordinary matrix Bessel function $\varphi_d^{(\tilde{\beta})}(r, s)$ defined as the normalized
Haar integral over `DysonUnitaryGroup βtilde d`. -/
def matrixBessel (βtilde : DysonIndex) (d : ℕ) (r s : Fin d → ℂ) : ℂ :=
  ∫ U : DysonUnitaryGroup βtilde d,
    Complex.exp (Complex.I * Matrix.trace
      (dysonDiagBlock βtilde r *
        (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
        dysonDiagBlock βtilde s *
        star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)))
    ∂(dysonUnitaryHaarMeasure βtilde d)

theorem matrixBessel_def (βtilde : DysonIndex) (d : ℕ) (r s : Fin d → ℂ) :
    matrixBessel βtilde d r s =
      ∫ U : DysonUnitaryGroup βtilde d,
        Complex.exp (Complex.I * Matrix.trace
          (dysonDiagBlock βtilde r *
            (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
            dysonDiagBlock βtilde s *
            star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)))
        ∂(dysonUnitaryHaarMeasure βtilde d) := by rfl

@[simp] theorem matrixBessel_zero_left (βtilde : DysonIndex) (d : ℕ) (s : Fin d → ℂ) :
    matrixBessel βtilde d 0 s = 1 := by simp [matrixBessel_def]

@[simp] theorem matrixBessel_zero_right (βtilde : DysonIndex) (d : ℕ) (r : Fin d → ℂ) :
    matrixBessel βtilde d r 0 = 1 := by simp [matrixBessel_def]

/-- Evaluation of `matrixBessel βtilde d r s` at $s = (1, \dots, 1)$. -/
theorem matrixBessel_one_right (βtilde : DysonIndex) (d : ℕ) (r : Fin d → ℂ) :
    matrixBessel βtilde d r (fun _ ↦ 1) =
      Complex.exp (Complex.I * (βtilde.gamma2 : ℂ) * ∑ n : Fin d, r n) := by
  rw [matrixBessel_def]
  have hcon : ∀ U : DysonUnitaryGroup βtilde d,
      Complex.exp (Complex.I * Matrix.trace
        (dysonDiagBlock βtilde r *
          (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
          dysonDiagBlock βtilde (fun _ ↦ 1) *
          star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))) =
      Complex.exp (Complex.I * (βtilde.gamma2 : ℂ) * ∑ n : Fin d, r n) := by
    intro U
    rw [dysonDiagBlock_one, Matrix.mul_one, Matrix.mul_assoc, DysonUnitaryGroup.mul_star_self U,
      Matrix.mul_one, trace_dysonDiagBlock, mul_assoc]
  simp_rw [hcon]; simp

/-- Symmetry $\varphi_d^{(\tilde{\beta})}(r, s) = \varphi_d^{(\tilde{\beta})}(s, r)$ of the
ordinary matrix Bessel function. -/
theorem matrixBessel_comm (βtilde : DysonIndex) (d : ℕ) (r s : Fin d → ℂ) :
    matrixBessel βtilde d r s = matrixBessel βtilde d s r := by
  rw [matrixBessel_def, matrixBessel_def]
  have htr : ∀ U : DysonUnitaryGroup βtilde d,
      Matrix.trace (dysonDiagBlock βtilde r *
        (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
        dysonDiagBlock βtilde s *
        star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)) =
      Matrix.trace (dysonDiagBlock βtilde s *
        ((U⁻¹ : DysonUnitaryGroup βtilde d) :
          Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
        dysonDiagBlock βtilde r *
        star ((U⁻¹ : DysonUnitaryGroup βtilde d) :
          Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)) := by
    intro U
    let U' : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ := U
    let R := dysonDiagBlock βtilde r
    let S := dysonDiagBlock βtilde s
    rw [DysonUnitaryGroup.coe_inv, star_star]
    change Matrix.trace (R * U' * S * star U') = Matrix.trace (S * star U' * R * U')
    rw [Matrix.mul_assoc (R * U') S (star U'), Matrix.trace_mul_comm (R * U') (S * star U')]
    simp only [Matrix.mul_assoc]
  simp_rw [htr]
  exact integral_inv_eq_self
    (fun U : DysonUnitaryGroup βtilde d ↦ Complex.exp (Complex.I * Matrix.trace
      (dysonDiagBlock βtilde s *
        (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
        dysonDiagBlock βtilde r *
        star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))))
    (dysonUnitaryHaarMeasure βtilde d)

/-- Evaluation of `matrixBessel βtilde d r s` at $r = (1, \dots, 1)$. -/
theorem matrixBessel_one_left (βtilde : DysonIndex) (d : ℕ) (s : Fin d → ℂ) :
    matrixBessel βtilde d (fun _ ↦ 1) s =
      Complex.exp (Complex.I * (βtilde.gamma2 : ℂ) * ∑ n : Fin d, s n) := by
  rw [matrixBessel_comm, matrixBessel_one_right]

/-- Unitary conjugation invariance of the matrix Bessel integral under left and right shifts. -/
theorem matrixBessel_unitary_shift (βtilde : DysonIndex) (d : ℕ)
    (V W : DysonUnitaryGroup βtilde d) (r s : Fin d → ℂ) :
    ∫ U : DysonUnitaryGroup βtilde d,
      Complex.exp (Complex.I * Matrix.trace
        (((V : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
            dysonDiagBlock βtilde r *
            star (V : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)) *
          (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
          ((W : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
            dysonDiagBlock βtilde s *
            star (W : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)) *
          star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)))
      ∂(dysonUnitaryHaarMeasure βtilde d) = matrixBessel βtilde d r s := by
  have htr : ∀ U : DysonUnitaryGroup βtilde d,
      Matrix.trace
        (((V : Matrix _ _ ℂ) * dysonDiagBlock βtilde r * star (V : Matrix _ _ ℂ)) *
          (U : Matrix _ _ ℂ) *
          ((W : Matrix _ _ ℂ) * dysonDiagBlock βtilde s * star (W : Matrix _ _ ℂ)) *
          star (U : Matrix _ _ ℂ)) =
      Matrix.trace
        (dysonDiagBlock βtilde r * ((V⁻¹ * U * W : DysonUnitaryGroup βtilde d) : Matrix _ _ ℂ) *
          dysonDiagBlock βtilde s *
          star ((V⁻¹ * U * W : DysonUnitaryGroup βtilde d) : Matrix _ _ ℂ)) := by
    intro U
    let U' : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ := U
    let V' : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ := V
    let W' : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ := W
    let R := dysonDiagBlock βtilde r
    let S := dysonDiagBlock βtilde s
    rw [DysonUnitaryGroup.coe_mul, DysonUnitaryGroup.coe_mul, DysonUnitaryGroup.coe_inv,
      star_mul, star_mul, star_star]
    change Matrix.trace ((V' * R * star V') * U' * (W' * S * star W') * star U') =
      Matrix.trace (R * (star V' * U' * W') * S * (star W' * (star U' * V')))
    have h1 : (V' * R * star V') * U' * (W' * S * star W') * star U' =
        V' * (R * (star V' * U' * W') * S * (star W' * star U')) := by
      simp only [Matrix.mul_assoc]
    have h2 : (R * (star V' * U' * W') * S * (star W' * star U')) * V' =
        R * (star V' * U' * W') * S * (star W' * (star U' * V')) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  simp_rw [htr]
  let f : DysonUnitaryGroup βtilde d → ℂ := fun X ↦
    Complex.exp (Complex.I * Matrix.trace
      (dysonDiagBlock βtilde r * (X : Matrix _ _ ℂ) *
        dysonDiagBlock βtilde s * star (X : Matrix _ _ ℂ)))
  have hfun : (fun U ↦ f (V⁻¹ * U * W)) = fun U ↦ f (V⁻¹ * (U * W)) := by
    ext U; rw [mul_assoc]
  change (∫ U, f (V⁻¹ * U * W) ∂(dysonUnitaryHaarMeasure βtilde d)) = matrixBessel βtilde d r s
  rw [hfun, integral_mul_right_eq_self (fun X ↦ f (V⁻¹ * X)) W, integral_mul_left_eq_self f V⁻¹]
  rfl

/-- Exact closed form for `matrixBessel` in dimension $d = 1$. -/
theorem matrixBessel_dim_one (βtilde : DysonIndex) (r s : Fin 1 → ℂ) :
    matrixBessel βtilde 1 r s =
      Complex.exp (Complex.I * (βtilde.gamma2 : ℂ) * r 0 * s 0) := by
  rw [matrixBessel_def]
  have hr : dysonDiagBlock βtilde r = r 0 • (1 : Matrix (Fin (βtilde.gamma2 * 1)) _ ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [dysonDiagBlock_def, Fin.eq_zero]
    · simp [dysonDiagBlock_def, hij]
  have hs : dysonDiagBlock βtilde s = s 0 • (1 : Matrix (Fin (βtilde.gamma2 * 1)) _ ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [dysonDiagBlock_def, Fin.eq_zero]
    · simp [dysonDiagBlock_def, hij]
  have hcon : ∀ U : DysonUnitaryGroup βtilde 1,
      Complex.exp (Complex.I * Matrix.trace
        (dysonDiagBlock βtilde r * (U : Matrix _ _ ℂ) *
          dysonDiagBlock βtilde s * star (U : Matrix _ _ ℂ))) =
      Complex.exp (Complex.I * (βtilde.gamma2 : ℂ) * r 0 * s 0) := by
    intro U
    rw [hr, hs, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.smul_mul, DysonUnitaryGroup.mul_star_self U, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, mul_one, smul_eq_mul, smul_eq_mul]
    ring_nf
  simp_rw [hcon]; simp

private def besselTrace (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r s : Fin d → ℂ) : ℂ :=
  Complex.I * Matrix.trace
    (dysonDiagBlock βtilde r *
      (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
      dysonDiagBlock βtilde s *
      star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))

private lemma besselTrace_eq_sum (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r s : Fin d → ℂ) :
    besselTrace βtilde U r s =
      ∑ i : Fin (βtilde.gamma2 * d), ∑ j : Fin (βtilde.gamma2 * d),
        let hd : 0 < d :=
          Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
        Complex.I * (U : Matrix _ _ ℂ) i j * star (U : Matrix _ _ ℂ) j i *
          r ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ * s ⟨j.1 % d, Nat.mod_lt j.1 hd⟩ := by
  rw [besselTrace, dysonDiagBlock_def, dysonDiagBlock_def, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Matrix.diag]
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul]
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul]
  ring

private lemma besselTrace_add_left (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r₁ r₂ s : Fin d → ℂ) :
    besselTrace βtilde U (r₁ + r₂) s = besselTrace βtilde U r₁ s + besselTrace βtilde U r₂ s := by
  simp only [besselTrace_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma besselTrace_add_right (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r s₁ s₂ : Fin d → ℂ) :
    besselTrace βtilde U r (s₁ + s₂) = besselTrace βtilde U r s₁ + besselTrace βtilde U r s₂ := by
  simp only [besselTrace_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_besselTrace_le (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r s : Fin d → ℂ) :
    ‖besselTrace βtilde U r s‖ ≤ ((βtilde.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖r‖ * ‖s‖ := by
  rw [besselTrace_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin (βtilde.gamma2 * d))),
      ‖∑ j : Fin (βtilde.gamma2 * d),
        let hd : 0 < d :=
          Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
        Complex.I * (U : Matrix _ _ ℂ) i j * star (U : Matrix _ _ ℂ) j i *
          r ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ * s ⟨j.1 % d, Nat.mod_lt j.1 hd⟩‖ ≤
      ((βtilde.gamma2 * d : ℕ) : ℝ) * (‖r‖ * ‖s‖) := by
    intro i _
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (‖r‖ * ‖s‖) fun j _ ↦ ?_).trans
      (by simp [nsmul_eq_mul])
    dsimp only; simp only [norm_mul, Complex.norm_I, one_mul]
    have hU1 : ‖(U : Matrix _ _ ℂ) i j‖ ≤ 1 :=
      entry_norm_bound_of_unitary (DysonUnitaryGroup.mem_unitaryGroup U) i j
    have hU2 : ‖star (U : Matrix _ _ ℂ) j i‖ ≤ 1 := by
      simpa using entry_norm_bound_of_unitary (DysonUnitaryGroup.mem_unitaryGroup U) i j
    have hd : 0 < d :=
      Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
    have hr : ‖r ⟨i.1 % d, Nat.mod_lt i.1 hd⟩‖ ≤ ‖r‖ := norm_le_pi_norm r _
    have hs : ‖s ⟨j.1 % d, Nat.mod_lt j.1 hd⟩‖ ≤ ‖s‖ := norm_le_pi_norm s _
    calc
      ‖(U : Matrix _ _ ℂ) i j‖ * ‖star (U : Matrix _ _ ℂ) j i‖ *
          ‖r ⟨i.1 % d, Nat.mod_lt i.1 hd⟩‖ * ‖s ⟨j.1 % d, Nat.mod_lt j.1 hd⟩‖
          ≤ 1 * 1 * ‖r‖ * ‖s‖ := by gcongr
      _ = ‖r‖ * ‖s‖ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [show ((βtilde.gamma2 * d : ℕ) : ℝ) * (((βtilde.gamma2 * d : ℕ) : ℝ) * (‖r‖ * ‖s‖)) =
    ((βtilde.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖r‖ * ‖s‖ by ring]

private def besselPairCLM (βtilde : DysonIndex) (d : ℕ)
    (U : DysonUnitaryGroup βtilde d) (p : (Fin d → ℂ) × (Fin d → ℂ)) :
    ((Fin d → ℂ) × (Fin d → ℂ)) →L[ℂ] ℂ :=
  ∑ i : Fin (βtilde.gamma2 * d), ∑ j : Fin (βtilde.gamma2 * d),
    let hd : 0 < d :=
      Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
    let idxI : Fin d := ⟨i.1 % d, Nat.mod_lt i.1 hd⟩
    let idxJ : Fin d := ⟨j.1 % d, Nat.mod_lt j.1 hd⟩
    (Complex.I * (U : Matrix _ _ ℂ) i j * star (U : Matrix _ _ ℂ) j i) •
      (p.1 idxI • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idxJ).comp
          (ContinuousLinearMap.snd ℂ _ _) +
        p.2 idxJ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) idxI).comp
          (ContinuousLinearMap.fst ℂ _ _))

private lemma besselPairCLM_apply (βtilde : DysonIndex) (d : ℕ)
    (U : DysonUnitaryGroup βtilde d) (p q : (Fin d → ℂ) × (Fin d → ℂ)) :
    besselPairCLM βtilde d U p q =
      besselTrace βtilde U p.1 q.2 + besselTrace βtilde U q.1 p.2 := by
  simp only [besselPairCLM, sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul, besselTrace_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_besselPairCLM (βtilde : DysonIndex) (d : ℕ)
    (p : (Fin d → ℂ) × (Fin d → ℂ)) :
    Continuous (fun U : DysonUnitaryGroup βtilde d ↦ besselPairCLM βtilde d U p) := by
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  dsimp only
  exact ((continuous_const.mul (continuous_subtype_val.matrix_elem i j)).mul
    (continuous_subtype_val.star.matrix_elem j i)).smul continuous_const

private lemma continuous_besselTrace (βtilde : DysonIndex) (d : ℕ)
    (p : (Fin d → ℂ) × (Fin d → ℂ)) :
    Continuous (fun U : DysonUnitaryGroup βtilde d ↦ besselTrace βtilde U p.1 p.2) := by
  simp_rw [besselTrace_eq_sum]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (((continuous_const.mul (continuous_subtype_val.matrix_elem i j)).mul
    (continuous_subtype_val.star.matrix_elem j i)).mul
    continuous_const).mul continuous_const

/-- Global complex differentiability of `(r, s) ↦ matrixBessel βtilde d r s` on
`(Fin d → ℂ) × (Fin d → ℂ)`. -/
theorem differentiable_matrixBessel (βtilde : DysonIndex) (d : ℕ) :
    Differentiable ℂ
      (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ matrixBessel βtilde d p.1 p.2) := by
  intro p₀
  let E := (Fin d → ℂ) × (Fin d → ℂ)
  let C₀ : ℝ := ((βtilde.gamma2 * d : ℕ) : ℝ) ^ 2
  let F : E → DysonUnitaryGroup βtilde d → ℂ :=
    fun p U ↦ Complex.exp (besselTrace βtilde U p.1 p.2)
  let F' : E → DysonUnitaryGroup βtilde d → E →L[ℂ] ℂ :=
    fun p U ↦ F p U • besselPairCLM βtilde d U p
  have hF_cont : ∀ p : E, Continuous (F p) :=
    fun p ↦ Complex.continuous_exp.comp (continuous_besselTrace βtilde d p)
  have hF'_cont : ∀ p : E, Continuous (F' p) :=
    fun p ↦ (hF_cont p).smul (continuous_besselPairCLM βtilde d p)
  have hdiff : ∀ (U : DysonUnitaryGroup βtilde d) (p : E),
      HasFDerivAt (fun q ↦ F q U) (F' p U) p := by
    intro U p; refine HasFDerivAt.cexp ?_
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨c / (C₀ + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hsub : besselTrace βtilde U (p + h).1 (p + h).2 - besselTrace βtilde U p.1 p.2 -
        besselPairCLM βtilde d U p h = besselTrace βtilde U h.1 h.2 := by
      rw [Prod.fst_add, Prod.snd_add, besselTrace_add_left, besselTrace_add_right,
        besselTrace_add_right, besselPairCLM_apply]; ring
    rw [hsub]
    have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    have hC0 : 0 ≤ C₀ := sq_nonneg _
    calc
      ‖besselTrace βtilde U h.1 h.2‖ ≤ C₀ * ‖h.1‖ * ‖h.2‖ := norm_besselTrace_le βtilde U h.1 h.2
      _ ≤ C₀ * ‖h‖ * ‖h‖ := by gcongr
      _ ≤ (C₀ + 1) * (c / (C₀ + 1)) * ‖h‖ := by
          have hle : C₀ ≤ C₀ + 1 := le_add_of_nonneg_right zero_le_one
          have hprod : C₀ * ‖h‖ ≤ (C₀ + 1) * (c / (C₀ + 1)) :=
            mul_le_mul hle hh.le (norm_nonneg h) (by positivity)
          exact mul_le_mul_of_nonneg_right hprod (norm_nonneg h)
      _ = c * ‖h‖ := by
          have hne : C₀ + 1 ≠ 0 := by positivity
          field_simp [hne]
  let R : ℝ := ‖p₀‖ + 1
  let B : ℝ := Real.exp (C₀ * R ^ 2) * (C₀ * (2 * R))
  have hbound : ∀ (U : DysonUnitaryGroup βtilde d), ∀ p ∈ Metric.ball p₀ 1, ‖F' p U‖ ≤ B := by
    intro U p hp
    have hpR : ‖p‖ ≤ R := by
      calc ‖p‖ = ‖(p - p₀) + p₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ = dist p p₀ + ‖p₀‖ := by rw [dist_eq_norm]
        _ ≤ 1 + ‖p₀‖ := by linarith [Metric.mem_ball.mp hp]
        _ = R := by ring
    have hp1 : ‖p.1‖ ≤ R := (norm_fst_le p).trans hpR
    have hp2 : ‖p.2‖ ≤ R := (norm_snd_le p).trans hpR
    have hR0 : 0 ≤ R := by positivity
    have hC0 : 0 ≤ C₀ := sq_nonneg _
    have hF_norm : ‖F p U‖ ≤ Real.exp (C₀ * R ^ 2) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      calc ‖besselTrace βtilde U p.1 p.2‖ ≤ C₀ * ‖p.1‖ * ‖p.2‖ :=
            norm_besselTrace_le βtilde U p.1 p.2
        _ ≤ C₀ * R * R := by gcongr
        _ = C₀ * R ^ 2 := by ring
    have hCLM_norm : ‖besselPairCLM βtilde d U p‖ ≤ C₀ * (2 * R) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
      rw [besselPairCLM_apply]
      have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
      have hq2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
      calc
        ‖besselTrace βtilde U p.1 q.2 + besselTrace βtilde U q.1 p.2‖
            ≤ ‖besselTrace βtilde U p.1 q.2‖ + ‖besselTrace βtilde U q.1 p.2‖ := norm_add_le _ _
        _ ≤ C₀ * ‖p.1‖ * ‖q.2‖ + C₀ * ‖q.1‖ * ‖p.2‖ :=
            add_le_add (norm_besselTrace_le βtilde U p.1 q.2)
              (norm_besselTrace_le βtilde U q.1 p.2)
        _ ≤ C₀ * R * ‖q‖ + C₀ * ‖q‖ * R := by gcongr
        _ = C₀ * (2 * R) * ‖q‖ := by ring
    calc ‖F' p U‖ = ‖F p U‖ * ‖besselPairCLM βtilde d U p‖ := norm_smul _ _
      _ ≤ Real.exp (C₀ * R ^ 2) * (C₀ * (2 * R)) := by gcongr
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall fun p ↦ (hF_cont p).aestronglyMeasurable)
    ((hF_cont p₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont p₀).aestronglyMeasurable
    (ae_of_all _ hbound)
    (integrable_const B)
    (ae_of_all _ fun U p _ ↦ hdiff U p)).differentiableAt

/-- Complex differentiability of `r ↦ matrixBessel βtilde d r s` for fixed `s`. -/
theorem differentiable_matrixBessel_left (βtilde : DysonIndex) (d : ℕ) (s : Fin d → ℂ) :
    Differentiable ℂ (fun r : Fin d → ℂ ↦ matrixBessel βtilde d r s) := by
  have h : (fun r : Fin d → ℂ ↦ matrixBessel βtilde d r s) =
      (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ matrixBessel βtilde d p.1 p.2) ∘ fun r ↦ (r, s) := rfl
  rw [h]
  exact (differentiable_matrixBessel βtilde d).comp
    (differentiable_id.prodMk (differentiable_const s))

/-- Complex differentiability of `s ↦ matrixBessel βtilde d r s` for fixed `r`. -/
theorem differentiable_matrixBessel_right (βtilde : DysonIndex) (d : ℕ) (r : Fin d → ℂ) :
    Differentiable ℂ (fun s : Fin d → ℂ ↦ matrixBessel βtilde d r s) := by
  have h : (fun s : Fin d → ℂ ↦ matrixBessel βtilde d r s) =
      (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ matrixBessel βtilde d p.1 p.2) ∘ fun s ↦ (r, s) := rfl
  rw [h]
  exact (differentiable_matrixBessel βtilde d).comp
    ((differentiable_const r).prodMk differentiable_id)

end ProbabilityTheory

end
