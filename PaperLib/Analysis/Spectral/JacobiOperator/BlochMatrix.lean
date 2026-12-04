module

public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Floquet Bloch Matrices and Trace Polynomials

Floquet Bloch matrices $H_b^{(q)}(\theta)$ for $q$-periodic discrete Schrödinger operators, exact
determinant identification $\det(z I_q - H_b^{(q)}(\theta)) = \mathrm{tr}(M^{(q)}(z; 1, b)) -
2\cos\theta$, and the real monic trace polynomials $\Delta_q(\cdot; b) \in \mathbb{R}[X]$
splitting completely over $\mathbb{R}$ at every level $c \in [-2, 2]$.

## Main declarations

- `JacobiOperator.blochMatrix`, `JacobiOperator.blochMatrix_def`,
  `JacobiOperator.isHermitian_blochMatrix`,
  `JacobiOperator.det_sub_blochMatrix_eq_trace_transferProd`.
- `JacobiOperator.schrodingerTransferStepPoly`, `JacobiOperator.schrodingerTransferProdPoly`,
  `JacobiOperator.tracePoly`, `JacobiOperator.monic_tracePoly`,
  `JacobiOperator.natDegree_tracePoly`, `JacobiOperator.eval_map_tracePoly_eq_trace`,
  `JacobiOperator.coe_eval_tracePoly_eq_trace`, `JacobiOperator.eval_tracePoly`,
  `JacobiOperator.splits_tracePoly_sub_C`.
-/

public section

noncomputable section

namespace JacobiOperator

/-! ### Floquet Bloch Matrices and Trace Determinant Identity -/

/-- The $q \times q$ Floquet Bloch matrix $H_b^{(q)}(\theta)$ associated with a real on-site
potential $b : \mathbb{Z} \to \mathbb{R}$ and quasimomentum $\theta \in \mathbb{R}$. -/
def blochMatrix (b : ℤ → ℝ) (q : ℕ) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  match q with
  | 0 => 0
  | 1 => Matrix.of fun _ _ ↦ (b 0 : ℂ) + 2 * Complex.cos θ
  | 2 => Matrix.of ![![(b 0 : ℂ), 1 + Complex.exp (Complex.I * θ)],
      ![1 + Complex.exp (-Complex.I * θ), (b 1 : ℂ)]]
  | n + 3 => Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) then (b (i : ℕ) : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 3 then Complex.exp (Complex.I * θ)
      else if (i : ℕ) + 1 = n + 3 ∧ (j : ℕ) = 0 then Complex.exp (-Complex.I * θ)
      else 0

/-- Definitional equality for `blochMatrix`. -/
lemma blochMatrix_def (b : ℤ → ℝ) (q : ℕ) (θ : ℝ) : blochMatrix b q θ =
    match q with
    | 0 => 0
    | 1 => Matrix.of fun _ _ ↦ (b 0 : ℂ) + 2 * Complex.cos θ
    | 2 => Matrix.of ![![(b 0 : ℂ), 1 + Complex.exp (Complex.I * θ)],
        ![1 + Complex.exp (-Complex.I * θ), (b 1 : ℂ)]]
    | n + 3 => Matrix.of fun i j ↦
        if (i : ℕ) = (j : ℕ) then (b (i : ℕ) : ℂ)
        else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1
        else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 3 then Complex.exp (Complex.I * θ)
        else if (i : ℕ) + 1 = n + 3 ∧ (j : ℕ) = 0 then Complex.exp (-Complex.I * θ)
        else 0 := by rfl

/-- Evaluation of `blochMatrix b 0 θ` is `0`. -/
@[simp, grind =] lemma blochMatrix_zero (b : ℤ → ℝ) (θ : ℝ) : blochMatrix b 0 θ = 0 := by rfl

/-- Entrywise evaluation of `blochMatrix b 1 θ`. -/
@[simp, grind =] lemma blochMatrix_one_apply (b : ℤ → ℝ) (θ : ℝ) (i j : Fin 1) :
    blochMatrix b 1 θ i j = (b 0 : ℂ) + 2 * Complex.cos θ := by rfl

/-- Top-left entry `(0, 0)` of `blochMatrix b 2 θ`. -/
@[simp, grind =] lemma blochMatrix_two_apply_zero_zero (b : ℤ → ℝ) (θ : ℝ) :
    blochMatrix b 2 θ 0 0 = (b 0 : ℂ) := by rfl

/-- Top-right entry `(0, 1)` of `blochMatrix b 2 θ`. -/
@[simp, grind =] lemma blochMatrix_two_apply_zero_one (b : ℤ → ℝ) (θ : ℝ) :
    blochMatrix b 2 θ 0 1 = 1 + Complex.exp (Complex.I * θ) := by rfl

/-- Bottom-left entry `(1, 0)` of `blochMatrix b 2 θ`. -/
@[simp, grind =] lemma blochMatrix_two_apply_one_zero (b : ℤ → ℝ) (θ : ℝ) :
    blochMatrix b 2 θ 1 0 = 1 + Complex.exp (-Complex.I * θ) := by rfl

/-- Bottom-right entry `(1, 1)` of `blochMatrix b 2 θ`. -/
@[simp, grind =] lemma blochMatrix_two_apply_one_one (b : ℤ → ℝ) (θ : ℝ) :
    blochMatrix b 2 θ 1 1 = (b 1 : ℂ) := by rfl

/-- Entrywise evaluation of `blochMatrix b (n + 3) θ`. -/
@[simp, grind =] lemma blochMatrix_apply_add_three (b : ℤ → ℝ) (n : ℕ) (θ : ℝ)
    (i j : Fin (n + 3)) :
    blochMatrix b (n + 3) θ i j =
      if (i : ℕ) = (j : ℕ) then (b (i : ℕ) : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 3 then Complex.exp (Complex.I * θ)
      else if (i : ℕ) + 1 = n + 3 ∧ (j : ℕ) = 0 then Complex.exp (-Complex.I * θ)
      else 0 := by rfl

/-- Entrywise evaluation of `blochMatrix b q θ` for `3 ≤ q`. -/
lemma blochMatrix_apply_of_three_le (b : ℤ → ℝ) {q : ℕ} (hq : 3 ≤ q) (θ : ℝ)
    (i j : Fin q) :
    blochMatrix b q θ i j =
      if (i : ℕ) = (j : ℕ) then (b (i : ℕ) : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then Complex.exp (Complex.I * θ)
      else if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then Complex.exp (-Complex.I * θ)
      else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq; rfl

private lemma star_exp_I_mul_real (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]

private lemma star_exp_neg_I_mul_real (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]

private lemma bloch_add_three_eq_dirichlet_add (b : ℤ → ℝ) (n : ℕ) (θ : ℝ)
    (i j : Fin (n + 3)) :
    blochMatrix b (n + 3) θ i j = dirichletMatrix 1 b 0 (n + 3) i j +
      (if i = 0 ∧ j = Fin.last (n + 2) then Complex.exp (Complex.I * θ) else 0) +
      (if i = Fin.last (n + 2) ∧ j = 0 then Complex.exp (-Complex.I * θ) else 0) := by
  have hi0 : i = 0 ↔ (i : ℕ) = 0 := Fin.ext_iff
  have hj0 : j = 0 ↔ (j : ℕ) = 0 := Fin.ext_iff
  have hiL : i = Fin.last (n + 2) ↔ (i : ℕ) = n + 2 := by rw [Fin.ext_iff, Fin.val_last]
  have hjL : j = Fin.last (n + 2) ↔ (j : ℕ) = n + 2 := by rw [Fin.ext_iff, Fin.val_last]
  rw [blochMatrix_apply_add_three, dirichletMatrix_apply]
  simp only [hi0, hj0, hiL, hjL, Pi.one_apply, Complex.ofReal_one, Nat.cast_zero, zero_add]
  split_ifs <;> first | omega | ring

/-- For every period $q \ge 1$ and $\theta \in \mathbb{R}$, `blochMatrix b q θ` is Hermitian. -/
theorem isHermitian_blochMatrix (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) :
    (blochMatrix b q θ).IsHermitian := by
  match q, hq with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    rw [blochMatrix_one_apply, blochMatrix_one_apply, Complex.star_def, map_add,
      Complex.conj_ofReal, map_mul, map_ofNat, ← Complex.ofReal_cos, Complex.conj_ofReal]
  | 2, _ =>
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have h1 : star (Complex.exp (Complex.I * θ)) = Complex.exp (-Complex.I * θ) :=
      star_exp_I_mul_real θ
    have h2 : star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * θ) := by
      rw [← neg_mul]; exact star_exp_neg_I_mul_real θ
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  | n + 3, _ =>
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    rw [bloch_add_three_eq_dirichlet_add, bloch_add_three_eq_dirichlet_add]
    have hdir : star (dirichletMatrix 1 b 0 (n + 3) j i) = dirichletMatrix 1 b 0 (n + 3) i j := by
      simp only [dirichletMatrix_apply, Pi.one_apply, Complex.ofReal_one, Nat.cast_zero, zero_add]
      by_cases h1 : (i : ℕ) = (j : ℕ)
      · have hij : j = i := Fin.ext h1.symm; subst hij; simp [Complex.conj_ofReal]
      · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
        · simp [h1, Ne.symm h1, h2, show ¬((j : ℕ) + 1 = (i : ℕ)) by omega]
        · by_cases h3 : (j : ℕ) + 1 = (i : ℕ) <;> simp [h1, Ne.symm h1, h2, h3]
    rw [star_add, star_add, hdir]
    have hne0L : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by simp [Fin.ext_iff]
    by_cases h0L : j = 0 ∧ i = Fin.last (n + 2)
    · simp [h0L, hne0L, hne0L.symm, star_exp_I_mul_real]
    · by_cases hL0 : j = Fin.last (n + 2) ∧ i = 0
      · have h2 : star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * θ) := by
          rw [← neg_mul]; exact star_exp_neg_I_mul_real θ
        simp [hL0, hne0L, hne0L.symm, h2]
      · have hn1 : ¬(i = Fin.last (n + 2) ∧ j = 0) := fun h ↦ h0L ⟨h.2, h.1⟩
        have hn2 : ¬(i = 0 ∧ j = Fin.last (n + 2)) := fun h ↦ hL0 ⟨h.2, h.1⟩
        simp [h0L, hL0, hn1, hn2]

private lemma dirSub_eq (b : ℤ → ℝ) (m N : ℕ) (z : ℂ) {i j : Fin N}
    (hij : (i : ℕ) = (j : ℕ)) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix 1 b m N) i j =
      z - (b ((m : ℤ) + (i : ℕ)) : ℂ) := by
  simp [Matrix.one_apply, Fin.ext_iff, dirichletMatrix_apply, hij]

private lemma dirSub_adj (b : ℤ → ℝ) (m N : ℕ) (z : ℂ) {i j : Fin N}
    (h1 : (i : ℕ) ≠ (j : ℕ)) (h2 : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix 1 b m N) i j = -1 := by
  rcases h2 with h2 | h2
  · simp [Fin.ext_iff, dirichletMatrix_apply, h1, h2]
  · simp [Fin.ext_iff, dirichletMatrix_apply, h1, show ¬((i : ℕ) + 1 = (j : ℕ)) by omega, h2]

private lemma dirSub_zero (b : ℤ → ℝ) (m N : ℕ) (z : ℂ) {i j : Fin N}
    (h1 : (i : ℕ) ≠ (j : ℕ)) (h2 : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix 1 b m N) i j = 0 := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul,
    dirichletMatrix_apply, h1, ↓reduceIte, mul_zero, zero_sub]
  split_ifs <;> try omega
  simp

private lemma det_sub_blochMatrix_add_three (b : ℤ → ℝ) (n : ℕ) (θ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - blochMatrix b (n + 3) θ).det =
      (transferProd 1 b z (n + 3)).trace - 2 * Complex.cos θ := by
  let M : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ := z • 1 - blochMatrix b (n + 3) θ
  let D : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ := z • 1 - dirichletMatrix 1 b 0 (n + 3)
  let c01 : ℂ := -Complex.exp (Complex.I * θ)
  let c10 : ℂ := -Complex.exp (-Complex.I * θ)
  let D₁ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ :=
    D.updateRow 0 (D 0 + Pi.single (Fin.last (n + 2)) c01)
  have hM_eq : M = D₁.updateRow (Fin.last (n + 2)) (D₁ (Fin.last (n + 2)) + Pi.single 0 c10) := by
    ext i j
    simp only [M, D₁, D, Matrix.sub_apply, Matrix.updateRow_apply, Pi.add_apply, Pi.single_apply,
      bloch_add_three_eq_dirichlet_add]
    have h0L : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by simp [Fin.ext_iff]
    by_cases hiL : i = Fin.last (n + 2)
    · subst hiL; by_cases hj0 : j = 0 <;> simp [h0L.symm, hj0, c10]
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hjL : j = Fin.last (n + 2) <;> simp [h0L, hjL, c01]
      · simp [hiL, hi0]
  have hD₁_det : D₁.det = D.det + c01 := by
    let P₀ := D.updateRow 0 (Pi.single (Fin.last (n + 2)) c01)
    have hP₀_sub : ∀ i : Fin (n + 2), ∀ j : Fin (n + 2),
        (P₀.submatrix Fin.succ (Fin.last (n + 2)).succAbove) i j =
          D i.succ ((Fin.last (n + 2)).succAbove j) := fun i j ↦ by
      simp [P₀]
    have hP₀_det : P₀.det = c01 := by
      have hU : (P₀.submatrix Fin.succ (Fin.last (n + 2)).succAbove).IsUpperTriangular :=
        fun i j hij ↦ by
        have hij' : (j : ℕ) < (i : ℕ) := hij
        rw [hP₀_sub, Fin.succAbove_last]
        exact dirSub_zero b 0 (n + 3) z (by simp; omega) (by simp; omega)
      have hU_diag : ∀ i : Fin (n + 2),
          (P₀.submatrix Fin.succ (Fin.last (n + 2)).succAbove) i i = -1 := fun i ↦ by
        rw [hP₀_sub, Fin.succAbove_last]
        exact dirSub_adj b 0 (n + 3) z (by simp) (by simp)
      rw [Matrix.det_succ_row_zero P₀, Finset.sum_eq_single (Fin.last (n + 2))]
      · have hP₀_last : P₀ 0 (Fin.last (n + 2)) = c01 := by
          simp only [P₀, Matrix.updateRow_self, Pi.single_eq_same]
        rw [hP₀_last, Matrix.det_of_isUpperTriangular hU]
        simp only [hU_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.val_last]
        rw [mul_right_comm ((-1 : ℂ) ^ (n + 2)) c01 ((-1 : ℂ) ^ (n + 2)), ← pow_add,
          Even.neg_one_pow ⟨n + 2, by ring⟩, one_mul]
      · intro j _ hj; simp [P₀, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [show D₁ = D.updateRow 0 (D 0 + Pi.single (Fin.last (n + 2)) c01) from rfl,
      Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    exact congrArg (D.det + ·) hP₀_det
  have hM_det : M.det = D₁.det - Complex.exp (-Complex.I * θ) -
      (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - dirichletMatrix 1 b 1 (n + 1)).det := by
    let R := D₁.updateRow (Fin.last (n + 2)) (Pi.single 0 c10)
    have hR_det : R.det = -Complex.exp (-Complex.I * θ) -
        (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - dirichletMatrix 1 b 1 (n + 1)).det := by
      let S := R.submatrix (Fin.last (n + 2)).succAbove Fin.succ
      let S₀ := D.submatrix (Fin.last (n + 2)).succAbove Fin.succ
      have hS_eq : S = S₀.updateRow 0 (S₀ 0 + Pi.single (Fin.last (n + 1)) c01) := by
        ext i j
        simp only [S, S₀, R, D₁, Matrix.submatrix_apply, Fin.succAbove_last]
        have hi_ne : i.castSucc ≠ Fin.last (n + 2) := (Fin.castSucc_lt_last i).ne
        simp only [Matrix.updateRow_apply, hi_ne, ↓reduceIte, Pi.add_apply, Pi.single_apply]
        by_cases hi0 : i = 0
        · subst hi0; simp only [Fin.castSucc_zero, ↓reduceIte]
          by_cases hjL : j = Fin.last (n + 1)
          · subst hjL
            have hlast : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by ext; simp
            simp [hlast]
          · have hjL' : j.succ ≠ Fin.last (n + 2) := fun h ↦ hjL (Fin.ext (by
              have := congrArg Fin.val h; rw [Fin.val_succ, Fin.val_last] at this
              rw [Fin.val_last]; omega))
            simp [hjL, hjL']
        · have hi0' : i.castSucc ≠ 0 := fun h ↦ hi0 (Fin.ext (by
              have := congrArg Fin.val h; simp at this; omega))
          simp [hi0, hi0']
      have hS₀_det : S₀.det = (-1 : ℂ) ^ (n + 2) := by
        have hL : S₀.IsLowerTriangular := fun i j hij ↦ by
          have hij' : (i : ℕ) < (j : ℕ) := hij
          simp only [S₀, Matrix.submatrix_apply, Fin.succAbove_last]
          exact dirSub_zero b 0 (n + 3) z (by simp; omega) (by simp; omega)
        have hL_diag : ∀ i : Fin (n + 2), S₀ i i = -1 := fun i ↦ by
          simp only [S₀, Matrix.submatrix_apply, Fin.succAbove_last]
          exact dirSub_adj b 0 (n + 3) z (by simp) (by simp)
        rw [Matrix.det_of_isLowerTriangular S₀ hL]; simp [hL_diag]
      have hS_pert : (S₀.updateRow 0 (Pi.single (Fin.last (n + 1)) c01)).det =
          (-1 : ℂ) ^ (n + 1) * c01 *
            (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
              dirichletMatrix 1 b 1 (n + 1)).det := by
        let T := S₀.updateRow 0 (Pi.single (Fin.last (n + 1)) c01)
        have hsub : T.submatrix Fin.succ (Fin.last (n + 1)).succAbove =
            z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - dirichletMatrix 1 b 1 (n + 1) := by
          ext i j
          simp only [T, S₀, D, Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i),
            Fin.succAbove_last]
          by_cases h1 : (i : ℕ) = (j : ℕ)
          · have hij_eq : (i.succ.castSucc : ℕ) = (j.castSucc.succ : ℕ) := by simp [h1]
            have hbi : (b (((0 : ℕ) : ℤ) + (i.succ.castSucc : ℕ)) : ℂ) =
                (b (((1 : ℕ) : ℤ) + (i : ℕ)) : ℂ) := by
              congr 1; simp [Fin.val_castSucc, Fin.val_succ, add_comm]
            rw [dirSub_eq b 0 (n + 3) z hij_eq, hbi, dirSub_eq b 1 (n + 1) z h1]
          · by_cases h2 : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
            · rw [dirSub_adj b 0 (n + 3) z (by simpa using h1) (by simpa using h2),
                dirSub_adj b 1 (n + 1) z h1 h2]
            · rw [dirSub_zero b 0 (n + 3) z (by simpa using h1) (by simpa using h2),
                dirSub_zero b 1 (n + 1) z h1 h2]
        rw [Matrix.det_succ_row_zero T, Finset.sum_eq_single (Fin.last (n + 1))]
        · have hT0 : T 0 (Fin.last (n + 1)) = c01 := by
            simp only [T, Matrix.updateRow_self, Pi.single_eq_same]
          rw [hT0, hsub, Fin.val_last]
        · intro j _ hj; simp [T, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hS_det : S.det = (-1 : ℂ) ^ (n + 2) + (-1 : ℂ) ^ (n + 1) * c01 *
          (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - dirichletMatrix 1 b 1 (n + 1)).det := by
        rw [hS_eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hS₀_det, hS_pert]
      rw [Matrix.det_succ_row R (Fin.last (n + 2)), Finset.sum_eq_single 0]
      · have hR0 : R (Fin.last (n + 2)) 0 = c10 := by
          simp only [R, Matrix.updateRow_self, Pi.single_eq_same]
        change (-1 : ℂ) ^ (((Fin.last (n + 2) : Fin (n + 3)) : ℕ) + ((0 : Fin (n + 3)) : ℕ)) *
            R (Fin.last (n + 2)) 0 * S.det = _
        rw [hR0, hS_det, Fin.val_last, Fin.val_zero, add_zero]
        have hpow_even : (-1 : ℂ) ^ (n + 2) * (-1 : ℂ) ^ (n + 2) = 1 := by
          rw [← pow_add, Even.neg_one_pow ⟨n + 2, by ring⟩]
        have hpow_odd : (-1 : ℂ) ^ (n + 2) * (-1 : ℂ) ^ (n + 1) = -1 := by
          rw [← pow_add, show n + 2 + (n + 1) = 2 * (n + 1) + 1 by ring,
            Odd.neg_one_pow ⟨n + 1, rfl⟩]
        have hprod_c : c10 * c01 = 1 := by
          dsimp [c10, c01]; rw [neg_mul_neg, ← Complex.exp_add]; simp
        rw [mul_add, ← mul_assoc ((-1 : ℂ) ^ (n + 2) * c10),
          mul_right_comm ((-1 : ℂ) ^ (n + 2)) c10 ((-1 : ℂ) ^ (n + 2)), hpow_even, one_mul,
          ← mul_assoc ((-1 : ℂ) ^ (n + 2) * c10),
          mul_right_comm ((-1 : ℂ) ^ (n + 2)) c10 ((-1 : ℂ) ^ (n + 1)), hpow_odd, mul_assoc (-1),
          hprod_c]
        dsimp [c10]; ring
      · intro j _ hj; simp [R, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hM_eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    change D₁.det + R.det = _; rw [hR_det]; ring
  have htrace : (transferProd 1 b z (n + 3)).trace =
      D.det - (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
        dirichletMatrix 1 b 1 (n + 1)).det := by
    have ha : ∀ k : ℤ, (1 : ℤ → ℝ) k ≠ 0 := fun _ ↦ one_ne_zero
    change (transferProd 1 b z ((n + 2) + 1)).trace = _
    rw [transferProd_succ_eq_dirichlet (a := 1) b ha z (n + 2)]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply, Complex.ofReal_one,
      Finset.prod_const_one, div_one, one_mul]
    rw [dirichletPolyP_def, dirichletPolyQ_succ]; rfl
  have hcos : 2 * Complex.cos θ = Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) := by
    rw [Complex.two_cos θ, mul_comm (θ : ℂ) Complex.I, mul_comm (-↑θ) Complex.I, mul_neg, neg_mul]
  rw [show (z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - blochMatrix b (n + 3) θ).det =
      M.det from rfl, hM_det, hD₁_det, htrace, hcos]
  dsimp [c01]; ring

/-- For every period $q \ge 1$, $\det(z I_q - H_b^{(q)}(\theta)) = \mathrm{tr}(M^{(q)}(z; 1, b)) -
2 \cos \theta$. -/
theorem det_sub_blochMatrix_eq_trace_transferProd (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q) (θ : ℝ)
    (z : ℂ) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ) - blochMatrix b q θ).det =
      (transferProd 1 b z q).trace - 2 * Complex.cos θ := by
  match q, hq with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    simp [Matrix.det_unique, transferProd_succ, transferProd_zero, transferStep_apply_zero_zero,
      transferStep_apply_one_one, Matrix.trace, Matrix.diag_apply]; ring
  | 2, _ =>
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
      mul_zero, zero_sub, one_ne_zero, zero_ne_one, ↓reduceIte,
      blochMatrix_two_apply_zero_zero, blochMatrix_two_apply_zero_one,
      blochMatrix_two_apply_one_zero, blochMatrix_two_apply_one_one]
    have htr : (transferProd 1 b z 2).trace = (z - (b 0 : ℂ)) * (z - (b 1 : ℂ)) - 2 := by
      simp [transferProd_succ, transferProd_zero, Matrix.trace, Fin.sum_univ_two,
        Matrix.mul_apply]; ring
    have hexp : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]; simp
    have hcos : 2 * Complex.cos θ = Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) := by
      rw [Complex.two_cos θ, mul_comm (θ : ℂ) Complex.I, mul_comm (-↑θ) Complex.I, mul_neg, neg_mul]
    rw [htr, hcos]; linear_combination -hexp
  | n + 3, _ => exact det_sub_blochMatrix_add_three b n θ z

/-! ### Real Trace Polynomials and Real Splitting -/

/-- The one-step Schrödinger polynomial transfer matrix
$\begin{pmatrix} X - b_n & -1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{R}[X]$. -/
def schrodingerTransferStepPoly (b : ℤ → ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  Matrix.of ![![Polynomial.X - Polynomial.C (b n), -1], ![1, 0]]

/-- Definitional equality for `schrodingerTransferStepPoly`. -/
lemma schrodingerTransferStepPoly_def (b : ℤ → ℝ) (n : ℤ) :
    schrodingerTransferStepPoly b n =
      Matrix.of ![![Polynomial.X - Polynomial.C (b n), -1], ![1, 0]] := by rfl

/-- Top-left entry `(0, 0)` of `schrodingerTransferStepPoly b n`. -/
@[simp, grind =] lemma schrodingerTransferStepPoly_apply_zero_zero (b : ℤ → ℝ) (n : ℤ) :
    schrodingerTransferStepPoly b n 0 0 = Polynomial.X - Polynomial.C (b n) := by rfl

/-- Top-right entry `(0, 1)` of `schrodingerTransferStepPoly b n`. -/
@[simp, grind =] lemma schrodingerTransferStepPoly_apply_zero_one (b : ℤ → ℝ) (n : ℤ) :
    schrodingerTransferStepPoly b n 0 1 = -1 := by rfl

/-- Bottom-left entry `(1, 0)` of `schrodingerTransferStepPoly b n`. -/
@[simp, grind =] lemma schrodingerTransferStepPoly_apply_one_zero (b : ℤ → ℝ) (n : ℤ) :
    schrodingerTransferStepPoly b n 1 0 = 1 := by rfl

/-- Bottom-right entry `(1, 1)` of `schrodingerTransferStepPoly b n`. -/
@[simp, grind =] lemma schrodingerTransferStepPoly_apply_one_one (b : ℤ → ℝ) (n : ℤ) :
    schrodingerTransferStepPoly b n 1 1 = 0 := by rfl

/-- The $N$-step Schrödinger polynomial transfer matrix product $M^{(N)}(\cdot; 1, b)$ over
$\mathbb{R}[X]$. -/
def schrodingerTransferProdPoly (b : ℤ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℝ)
  | 0 => 1
  | N + 1 => schrodingerTransferStepPoly b N * schrodingerTransferProdPoly b N

/-- Recursive characterization of `schrodingerTransferProdPoly`. -/
lemma schrodingerTransferProdPoly_def (b : ℤ → ℝ) (N : ℕ) :
    schrodingerTransferProdPoly b N =
      Nat.rec 1 (fun k acc ↦ schrodingerTransferStepPoly b k * acc) N := by
  induction N with | zero => rfl | succ k ih => simp [schrodingerTransferProdPoly, ih]

/-- Base case `schrodingerTransferProdPoly b 0 = 1`. -/
@[simp, grind =] lemma schrodingerTransferProdPoly_zero (b : ℤ → ℝ) :
    schrodingerTransferProdPoly b 0 = 1 := by rfl

/-- One-step recursion for `schrodingerTransferProdPoly`. -/
@[simp, grind =] lemma schrodingerTransferProdPoly_succ (b : ℤ → ℝ) (N : ℕ) :
    schrodingerTransferProdPoly b (N + 1) =
      schrodingerTransferStepPoly b N * schrodingerTransferProdPoly b N := by rfl

/-- The real trace polynomial $\Delta_q(E; b) = \mathrm{tr}(M^{(q)}(E; 1, b)) \in \mathbb{R}[X]$. -/
def tracePoly (b : ℤ → ℝ) (q : ℕ) : Polynomial ℝ := (schrodingerTransferProdPoly b q).trace

/-- Definitional equality for `tracePoly`. -/
lemma tracePoly_def (b : ℤ → ℝ) (q : ℕ) :
    tracePoly b q = (schrodingerTransferProdPoly b q).trace := by rfl

/-- Base value `tracePoly b 0 = 2`. -/
@[simp, grind =] lemma tracePoly_zero (b : ℤ → ℝ) : tracePoly b 0 = 2 := by
  simp [tracePoly_def, Matrix.trace]

/-- Degree-one trace polynomial `tracePoly b 1 = X - C (b 0)`. -/
@[simp, grind =] lemma tracePoly_one (b : ℤ → ℝ) :
    tracePoly b 1 = Polynomial.X - Polynomial.C (b 0) := by simp [tracePoly_def, Matrix.trace]

private lemma map_eval_schrodingerTransferProdPoly (b : ℤ → ℝ) (q : ℕ) (z : ℂ) :
    (schrodingerTransferProdPoly b q).map (Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z) =
      transferProd 1 b z q := by
  induction q with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [schrodingerTransferProdPoly_succ, transferProd_succ, Matrix.map_mul, ih]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma trace_matrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type*} [Fintype n] (M : Matrix n n R) : (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]

/-- Evaluating the complexified trace polynomial `(tracePoly b q).map (algebraMap ℝ ℂ)` at
$z \in \mathbb{C}$ recovers `(transferProd 1 b z q).trace`. -/
theorem eval_map_tracePoly_eq_trace (b : ℤ → ℝ) (q : ℕ) (z : ℂ) :
    ((tracePoly b q).map (algebraMap ℝ ℂ)).eval z = (transferProd 1 b z q).trace := by
  rw [tracePoly_def, ← Polynomial.eval₂_eq_eval_map]
  change (Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z) (schrodingerTransferProdPoly b q).trace = _
  rw [← trace_matrix_map, map_eval_schrodingerTransferProdPoly]

/-- At real energies $E \in \mathbb{R}$, `((tracePoly b q).eval E : ℂ)` equals
`(transferProd 1 b (E : ℂ) q).trace`. -/
theorem coe_eval_tracePoly_eq_trace (b : ℤ → ℝ) (q : ℕ) (E : ℝ) :
    (((tracePoly b q).eval E : ℝ) : ℂ) = (transferProd 1 b (E : ℂ) q).trace := by
  rw [← eval_map_tracePoly_eq_trace, Polynomial.eval_map]
  change algebraMap ℝ ℂ ((tracePoly b q).eval E) =
    (tracePoly b q).eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ E)
  exact (Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) E).symm

/-- At real energies $E \in \mathbb{R}$, `(tracePoly b q).eval E` equals
`((transferProd 1 b (E : ℂ) q).trace).re`. -/
theorem eval_tracePoly (b : ℤ → ℝ) (q : ℕ) (E : ℝ) :
    (tracePoly b q).eval E = ((transferProd 1 b (E : ℂ) q).trace).re := by
  rw [← coe_eval_tracePoly_eq_trace, Complex.ofReal_re]

private lemma schrodingerTransferProdPoly_degree_spec (b : ℤ → ℝ) (q : ℕ) :
    (schrodingerTransferProdPoly b q 0 0).Monic ∧
      (schrodingerTransferProdPoly b q 0 0).degree = (q : WithBot ℕ) ∧
      (schrodingerTransferProdPoly b q 1 0).degree < (q : WithBot ℕ) ∧
      (schrodingerTransferProdPoly b q 0 1).degree < (q : WithBot ℕ) ∧
      (schrodingerTransferProdPoly b q 1 1).degree ≤ (q : WithBot ℕ) := by
  induction q with
  | zero => simp [schrodingerTransferProdPoly_zero, Polynomial.monic_one]
  | succ k ih =>
    rcases ih with ⟨hm00, hd00, hd10, hd01, hd11⟩
    have hlin : (Polynomial.X - Polynomial.C (b k)).Monic := Polynomial.monic_X_sub_C _
    have hdeg_lin : (Polynomial.X - Polynomial.C (b k)).degree = (1 : WithBot ℕ) :=
      Polynomial.degree_X_sub_C _
    have hprod_deg :
        ((Polynomial.X - Polynomial.C (b k)) * schrodingerTransferProdPoly b k 0 0).degree =
          ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, hdeg_lin, hd00]; push_cast; ring
    have hlt_10 : (schrodingerTransferProdPoly b k 1 0).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le hd10 (by exact_mod_cast Nat.le_succ k)
    have h00_eq : schrodingerTransferProdPoly b (k + 1) 0 0 =
        (Polynomial.X - Polynomial.C (b k)) * schrodingerTransferProdPoly b k 0 0 -
          schrodingerTransferProdPoly b k 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    have h01_eq : schrodingerTransferProdPoly b (k + 1) 0 1 =
        (Polynomial.X - Polynomial.C (b k)) * schrodingerTransferProdPoly b k 0 1 -
          schrodingerTransferProdPoly b k 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    have h01_term1 :
        ((Polynomial.X - Polynomial.C (b k)) * schrodingerTransferProdPoly b k 0 1).degree <
          ((k + 1 : ℕ) : WithBot ℕ) := by
      have hle := Polynomial.degree_mul_le (Polynomial.X - Polynomial.C (b k))
        (schrodingerTransferProdPoly b k 0 1)
      rw [hdeg_lin] at hle
      refine lt_of_le_of_lt hle ?_
      cases hdeg : (schrodingerTransferProdPoly b k 0 1).degree with
      | bot => simp
      | coe d =>
        have hd' : (schrodingerTransferProdPoly b k 0 1).degree < (k : WithBot ℕ) := hd01
        rw [hdeg] at hd'
        have hdk : d < k := WithBot.coe_lt_coe.mp hd'
        change ((1 + d : ℕ) : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ)
        exact WithBot.coe_lt_coe.mpr (show 1 + d < k + 1 by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h00_eq]; exact (hlin.mul hm00).sub_of_left (by rwa [hprod_deg])
    · rw [h00_eq, Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [hprod_deg])]; exact hprod_deg
    · simp only [schrodingerTransferProdPoly_succ, Matrix.mul_apply, Fin.sum_univ_two,
        schrodingerTransferStepPoly_apply_one_zero, schrodingerTransferStepPoly_apply_one_one,
        one_mul, zero_mul, add_zero, hd00]
      exact_mod_cast Nat.lt_succ_self k
    · rw [h01_eq]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt h01_term1 (lt_of_le_of_lt hd11 (by exact_mod_cast Nat.lt_succ_self k)))
    · simp only [schrodingerTransferProdPoly_succ, Matrix.mul_apply, Fin.sum_univ_two,
        schrodingerTransferStepPoly_apply_one_zero, schrodingerTransferStepPoly_apply_one_one,
        one_mul, zero_mul, add_zero]
      exact le_trans hd01.le (by exact_mod_cast Nat.le_succ k)

private lemma tracePoly_succ_deg_lt (b : ℤ → ℝ) (k : ℕ) :
    (schrodingerTransferProdPoly b (k + 1) 0 0).Monic ∧
      (schrodingerTransferProdPoly b (k + 1) 0 0).degree = ((k + 1 : ℕ) : WithBot ℕ) ∧
      (schrodingerTransferProdPoly b (k + 1) 1 1).degree <
        (schrodingerTransferProdPoly b (k + 1) 0 0).degree := by
  have hk := schrodingerTransferProdPoly_degree_spec b k
  rcases schrodingerTransferProdPoly_degree_spec b (k + 1) with ⟨hm00, hd00, _, _, _⟩
  refine ⟨hm00, hd00, ?_⟩
  have h11 : schrodingerTransferProdPoly b (k + 1) 1 1 =
      schrodingerTransferProdPoly b k 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h11, hd00]; exact lt_trans hk.2.2.2.1 (by exact_mod_cast Nat.lt_succ_self k)

/-- For $q \ge 1$, the real trace polynomial `tracePoly b q` is monic. -/
theorem monic_tracePoly (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q) : (tracePoly b q).Monic := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨hm00, _, hd11⟩ := tracePoly_succ_deg_lt b k
  rw [tracePoly_def, Matrix.trace, Fin.sum_univ_two]; exact hm00.add_of_left hd11

/-- For $q \ge 1$, `tracePoly b q` has degree $q$. -/
theorem natDegree_tracePoly (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q) : (tracePoly b q).natDegree = q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨_, hd00, hd11⟩ := tracePoly_succ_deg_lt b k
  have htr : tracePoly b (k + 1) = schrodingerTransferProdPoly b (k + 1) 0 0 +
      schrodingerTransferProdPoly b (k + 1) 1 1 := by
    simp [tracePoly_def, Matrix.trace, Fin.sum_univ_two]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (by rw [htr, Polynomial.degree_add_eq_left_of_degree_lt hd11, hd00])

/-- For every $q \ge 1$ and every $c \in [-2, 2]$, `tracePoly b q - Polynomial.C c` splits over
$\mathbb{R}$. -/
theorem splits_tracePoly_sub_C (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q) {c : ℝ}
    (hc : c ∈ Set.Icc (-2) 2) : (tracePoly b q - Polynomial.C c).Splits := by
  let θ : ℝ := Real.arccos (c / 2)
  let A : Matrix (Fin q) (Fin q) ℂ := blochMatrix b q θ
  have hA : A.IsHermitian := isHermitian_blochMatrix b hq θ
  have hcos : 2 * Real.cos θ = c := by
    rw [Real.cos_arccos (by linarith [hc.1]) (by linarith [hc.2])]; ring
  have hmap_eq : (tracePoly b q - Polynomial.C c).map (algebraMap ℝ ℂ) = A.charpoly := by
    refine Polynomial.funext fun z ↦ ?_
    rw [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_C, Polynomial.eval_C,
      Complex.coe_algebraMap, eval_map_tracePoly_eq_trace, Matrix.eval_charpoly]
    change (transferProd 1 b z q).trace - (c : ℂ) = (Matrix.scalar (Fin q) z - A).det
    have hscal : Matrix.scalar (Fin q) z = z • (1 : Matrix (Fin q) (Fin q) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hscal, det_sub_blochMatrix_eq_trace_transferProd b hq θ z, ← hcos]; push_cast; ring
  let Rprod : Polynomial ℝ := ∏ i : Fin q, (Polynomial.X - Polynomial.C (hA.eigenvalues i))
  have hpoly : tracePoly b q - Polynomial.C c = Rprod :=
    Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by rw [hmap_eq, hA.charpoly_eq]
          simp [Rprod, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
  rw [hpoly]; exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C _


end JacobiOperator
