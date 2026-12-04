module

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loewner Order and Perturbation Bounds for Central-Cut Ellipsoids

This module proves finite-dimensional real Loewner-order monotonicity and quadratic-form
perturbation inequalities for Khachiyan's central-cut ellipsoid update under standard Lean axioms.
For real symmetric positive definite matrices $0 < A \le B$ (meaning $B - A$ is positive
semidefinite), simultaneous diagonalization via $A^{-1/2} B A^{-1/2}$ yields $\det A \le \det B$
and $x^\top B^{-1} x \le x^\top A^{-1} x$. Applied to `Matrix.centralCutShape`, these give
two-sided spectral bounds, inverse-norm perturbation inequalities via Young's inequality,
determinant contraction $\det E^* \le e^{-1/(n+1)} \det E$, and coordinate and matrix-entry
magnitude bounds for ellipsoids containing a point of bounded norm.

## Main results

* `PaperLib.Computability.Complexity.PromiseCSP.posDef_det_le`: Loewner determinant monotonicity
  $0 < A \le B \implies \det A \le \det B$.
* `PaperLib.Computability.Complexity.PromiseCSP.posDef_inv_quad_mono`: Loewner inverse
  monotonicity $0 < A \le B \implies x^\top B^{-1} x \le x^\top A^{-1} x$.
* `PaperLib.Computability.Complexity.PromiseCSP.inv_quad_le_of_quad_ge`: spectral lower-bound
  inversion $\mu \|v\|^2 \le v^\top A v \implies x^\top A^{-1} x \le \mu^{-1} \|x\|^2$.
* `PaperLib.Computability.Complexity.PromiseCSP.centralCutShape_inv_quad_le`,
  `PaperLib.Computability.Complexity.PromiseCSP.centralCutShape_quad_bounds`: spectral bounds for
  `Matrix.centralCutShape`.
* `PaperLib.Computability.Complexity.PromiseCSP.det_centralCutShape_le`: determinant contraction
  $\det(\mathrm{centralCutShape}\,E\,a) \le e^{-1/(n+1)} \det E$.
* `PaperLib.Computability.Complexity.PromiseCSP.entry_perturbation_quad`,
  `PaperLib.Computability.Complexity.PromiseCSP.psd_quad_add_young`,
  `PaperLib.Computability.Complexity.PromiseCSP.mat_center_entry_bounds`: perturbation and
  coordinate/matrix-entry magnitude bounds.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, Section 7.7.
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Algorithms and Combinatorics **2**, Springer, 1988, ISBN 978-3-540-13624-8.
-/

public section

namespace PaperLib.Computability.Complexity.PromiseCSP

open Matrix MeasureTheory

open scoped MatrixOrder

/-- Congruence by `S⁻¹` maps a symmetric matrix `B ≥ A` (with `S = √A`) to a Hermitian matrix
`M` with all eigenvalues `≥ 1`. -/
private theorem sqrt_inv_conj_eigenvalues_ge_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    let S := CFC.sqrt A
    S.IsHermitian ∧ IsUnit S.det ∧ S * S = A ∧ S.det = √A.det ∧
      ∃ hM : (S⁻¹ * B * S⁻¹).IsHermitian, ∀ i : Fin n, 1 ≤ hM.eigenvalues i := by
  intro S
  have hSherm : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSdet : S.det = √A.det := by simpa using hA.posSemidef.det_sqrt
  have hSunit : IsUnit S.det :=
    isUnit_iff_ne_zero.mpr (hSdet ▸ (Real.sqrt_pos.mpr hA.det_pos).ne')
  have hST : Sᵀ = S := hSherm.isSymm.eq
  have hSinvT : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  have hBT : Bᵀ = B := hB.isHermitian.isSymm.eq
  have hMherm : (S⁻¹ * B * S⁻¹).IsHermitian := by
    change (S⁻¹ * B * S⁻¹)ᵀ = S⁻¹ * B * S⁻¹
    rw [transpose_mul, transpose_mul, hSinvT, hBT, Matrix.mul_assoc]
  refine ⟨hSherm, hSunit, hSS, hSdet, hMherm, fun i => ?_⟩
  let e : Fin n → ℝ := ⇑(hMherm.eigenvectorBasis i)
  have hMe : (S⁻¹ * B * S⁻¹) *ᵥ e = hMherm.eigenvalues i • e :=
    hMherm.mulVec_eigenvectorBasis i
  have he_norm : e ⬝ᵥ e = 1 := by
    have hon := hMherm.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at hon
    have hsq := congrArg (· ^ 2) hon
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, e] using hsq
  have hAeq : S⁻¹ * A * S⁻¹ = 1 := by
    rw [← hSS, ← Matrix.mul_assoc, nonsing_inv_mul _ hSunit, Matrix.one_mul,
      mul_nonsing_inv _ hSunit]
  have hdiff : e ⬝ᵥ ((S⁻¹ * B * S⁻¹) *ᵥ e) - e ⬝ᵥ e =
      (S⁻¹ *ᵥ e) ⬝ᵥ ((B - A) *ᵥ (S⁻¹ *ᵥ e)) := by
    calc e ⬝ᵥ ((S⁻¹ * B * S⁻¹) *ᵥ e) - e ⬝ᵥ e
        = e ⬝ᵥ (((S⁻¹ * B * S⁻¹) - (S⁻¹ * A * S⁻¹)) *ᵥ e) := by
          rw [hAeq, sub_mulVec, one_mulVec, dotProduct_sub]
      _ = e ⬝ᵥ ((S⁻¹ * (B - A) * S⁻¹) *ᵥ e) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = (S⁻¹ *ᵥ e) ⬝ᵥ ((B - A) *ᵥ (S⁻¹ *ᵥ e)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            ← mulVec_transpose, hSinvT, dotProduct_comm]
  have hnn : 0 ≤ (S⁻¹ *ᵥ e) ⬝ᵥ ((B - A) *ᵥ (S⁻¹ *ᵥ e)) := by
    simpa using hAB.dotProduct_mulVec_nonneg (S⁻¹ *ᵥ e)
  rw [hMe, dotProduct_smul, smul_eq_mul, he_norm, mul_one] at hdiff
  linarith

/-- Loewner determinant monotonicity: if $0 < A \le B$, then $\det A \le \det B$. -/
theorem posDef_det_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) : A.det ≤ B.det := by
  obtain ⟨_, hSunit, _, hSdet, hMherm, heig⟩ := sqrt_inv_conj_eigenvalues_ge_one hA hB hAB
  set S := CFC.sqrt A
  have hMdet_ge : (1 : ℝ) ≤ (S⁻¹ * B * S⁻¹).det := by
    rw [hMherm.det_eq_prod_eigenvalues]
    exact Finset.prod_induction _ (fun r : ℝ => 1 ≤ r) (fun _ _ ha hb => by nlinarith) le_rfl
      fun i _ => heig i
  have hAdet_pos : 0 < A.det := hA.det_pos
  have hSinv_det : S⁻¹.det = (√A.det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', hSdet]
  have hMdet_eq : (S⁻¹ * B * S⁻¹).det = B.det / A.det := by
    rw [det_mul, det_mul, hSinv_det]
    have hsq : √A.det ^ 2 = A.det := Real.sq_sqrt hAdet_pos.le
    have hne : √A.det ≠ 0 := (Real.sqrt_pos.mpr hAdet_pos).ne'
    field_simp [hne, hAdet_pos.ne']; rw [hsq, mul_comm]
  rw [hMdet_eq, one_le_div hAdet_pos] at hMdet_ge
  exact hMdet_ge

/-- Loewner inverse monotonicity: if $0 < A \le B$, then $x^\top B^{-1} x \le x^\top A^{-1} x$. -/
theorem posDef_inv_quad_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) (x : Fin n → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  obtain ⟨hSherm, hSunit, hSS, _, hMherm, heig⟩ := sqrt_inv_conj_eigenvalues_ge_one hA hB hAB
  set S := CFC.sqrt A
  set M := S⁻¹ * B * S⁻¹
  let U : Matrix (Fin n) (Fin n) ℝ := (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hMherm.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hMherm.eigenvectorUnitary
  let lam := hMherm.eigenvalues
  have hspec : M = U * diagonal lam * Uᵀ := by
    have hs := hMherm.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hs
    rw [hs, Matrix.mul_assoc]
  have hMinv : M⁻¹ = U * diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
    refine inv_eq_right_inv ?_
    calc M * (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ)
        = U * (diagonal lam * ((Uᵀ * U) * diagonal (fun i => (lam i)⁻¹))) * Uᵀ := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => lam i * (lam i)⁻¹) * Uᵀ := by
          rw [hUTU, Matrix.one_mul, diagonal_mul_diagonal]
      _ = 1 := by
          have hd : (fun i => lam i * (lam i)⁻¹) = fun _ => (1 : ℝ) :=
            funext fun i => mul_inv_cancel₀ (lt_of_lt_of_le one_pos (heig i)).ne'
          rw [hd, diagonal_one, Matrix.mul_one, hUUT]
  have hMinv_le : ∀ y : Fin n → ℝ, y ⬝ᵥ (M⁻¹ *ᵥ y) ≤ y ⬝ᵥ y := by
    intro y
    let w := Uᵀ *ᵥ y
    have h1 : y ⬝ᵥ (M⁻¹ *ᵥ y) = ∑ i : Fin n, (lam i)⁻¹ * w i ^ 2 := by
      rw [hMinv, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, dotProduct_comm]
      simp only [w, mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : y ⬝ᵥ y = ∑ i : Fin n, w i ^ 2 := by
      have hw : w ⬝ᵥ w = y ⬝ᵥ y := by
        simp only [w]
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hUUT,
          one_mulVec]
      rw [← hw]; simp only [dotProduct, sq]
    rw [h1, h2]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (lam i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (heig i)
    nlinarith [sq_nonneg (w i)]
  have hSinvT : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSherm.isSymm.eq]
  have hB_eq : B = S * M * S := by
    dsimp only [M]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hSunit, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hSunit, Matrix.mul_one]
  have hBinv : B⁻¹ = S⁻¹ * M⁻¹ * S⁻¹ := by
    have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
      rw [hMherm.det_eq_prod_eigenvalues]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (lt_of_lt_of_le one_pos (heig i)).ne')
    refine inv_eq_right_inv ?_
    rw [hB_eq]
    calc S * M * S * (S⁻¹ * M⁻¹ * S⁻¹)
        = S * (M * ((S * S⁻¹) * M⁻¹)) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv _ hSunit, Matrix.one_mul, mul_nonsing_inv _ hMunit,
            Matrix.mul_one, mul_nonsing_inv _ hSunit]
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  have lhs_eq : x ⬝ᵥ (B⁻¹ *ᵥ x) = (S⁻¹ *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (S⁻¹ *ᵥ x)) := by
    rw [hBinv, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hSinvT, dotProduct_comm]
  have rhs_eq : x ⬝ᵥ (A⁻¹ *ᵥ x) = (S⁻¹ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ x) := by
    rw [hAinv, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hSinvT]
  rw [lhs_eq, rhs_eq]
  exact hMinv_le (S⁻¹ *ᵥ x)

private theorem smul_one_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 :=
  inv_eq_right_inv (by rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ hc, one_smul])

/-- A positive lower bound $\mu \|v\|^2 \le v^\top A v$ implies
$x^\top A^{-1} x \le \mu^{-1} \|x\|^2$. -/
theorem inv_quad_le_of_quad_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ v, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (x : Fin n → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ μ⁻¹ * (x ⬝ᵥ x) := by
  have hsub : (A - μ • 1).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by change (A - μ • 1)ᵀ = _
        rw [transpose_sub, hA.isHermitian.isSymm.eq, transpose_smul, transpose_one],
     fun v => by
       simpa [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
         using sub_nonneg.mpr (hlo v)⟩
  have h := posDef_inv_quad_mono (PosDef.one.smul hμ) hA hsub x
  rwa [smul_one_inv hμ.ne', smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h

private theorem norm_sq_le_of_inv_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {M : ℝ} (hM : 0 < M) (hhi : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ M * (v ⬝ᵥ v)) (x : Fin n → ℝ) :
    x ⬝ᵥ x ≤ M * (x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
  have hsub : (M • 1 - A).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by change (M • 1 - A)ᵀ = _
        rw [transpose_sub, hA.isHermitian.isSymm.eq, transpose_smul, transpose_one],
     fun v => by
       simpa [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
         using sub_nonneg.mpr (hhi v)⟩
  have h := posDef_inv_quad_mono hA (PosDef.one.smul hM) hsub x
  rw [smul_one_inv hM.ne', smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact (inv_mul_le_iff₀ hM).mp h

/-- The inverse of a central-cut shape matrix satisfies
$v^\top (E^*)^{-1} v \le 4\, v^\top E^{-1} v$. -/
theorem centralCutShape_inv_quad_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (v : Fin n → ℝ) :
    v ⬝ᵥ ((centralCutShape E a)⁻¹ *ᵥ v) ≤ 4 * (v ⬝ᵥ (E⁻¹ *ᵥ v)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hpos : 0 < n := Fintype.card_fin n ▸
      Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ => ha (Subsingleton.elim _ _))
    exact_mod_cast hpos
  have hq : 0 < a ⬝ᵥ (E *ᵥ a) := by simpa using hE.dotProduct_mulVec_pos ha
  have hEinv_Ea : E⁻¹ *ᵥ (E *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det E).mp hE.isUnit), one_mulVec]
  have hcs : (a ⬝ᵥ v) ^ 2 ≤ (a ⬝ᵥ (E *ᵥ a)) * (v ⬝ᵥ (E⁻¹ *ᵥ v)) := by
    have h := hE.inv.star_dotProduct_mulVec_mul_le v (E *ᵥ a)
    simp only [star_trivial, hEinv_Ea] at h
    rw [dotProduct_comm v a, dotProduct_comm (E *ᵥ a) a] at h; nlinarith
  rw [inv_centralCutShape hE ha, Fintype.card_fin, add_mulVec, smul_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc _ (a ⬝ᵥ v) (v ⬝ᵥ a),
    dotProduct_comm v a, ← sq]
  have hqnn : 0 ≤ v ⬝ᵥ (E⁻¹ *ᵥ v) := by simpa using hE.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hterm : 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a))) * (a ⬝ᵥ v) ^ 2 ≤
      (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) * (v ⬝ᵥ (E⁻¹ *ᵥ v)) := by
    have hc : 0 ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a))) := by positivity
    calc 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a))) * (a ⬝ᵥ v) ^ 2
        ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a))) *
            ((a ⬝ᵥ (E *ᵥ a)) * (v ⬝ᵥ (E⁻¹ *ᵥ v))) := mul_le_mul_of_nonneg_left hcs hc
      _ = (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) * (v ⬝ᵥ (E⁻¹ *ᵥ v)) := by
          field_simp [hq.ne', (show (n : ℝ) ≠ 0 by linarith)]
  have hcoef : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 4 := by
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [← add_div, div_le_iff₀ hn2]; nlinarith
  calc (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * (v ⬝ᵥ (E⁻¹ *ᵥ v)) +
        2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a))) * (a ⬝ᵥ v) ^ 2
      ≤ ((((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) + (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2)) *
          (v ⬝ᵥ (E⁻¹ *ᵥ v)) := by linarith
    _ ≤ 4 * (v ⬝ᵥ (E⁻¹ *ᵥ v)) := mul_le_mul_of_nonneg_right hcoef hqnn

/-- Spectral sandwich $\frac{1}{4} v^\top E v \le v^\top E^* v \le \frac{4}{3} v^\top E v$ for a
central-cut shape matrix. -/
theorem centralCutShape_quad_bounds {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (v : Fin n → ℝ) :
    (4 : ℝ)⁻¹ * (v ⬝ᵥ (E *ᵥ v)) ≤ v ⬝ᵥ (centralCutShape E a *ᵥ v) ∧
      v ⬝ᵥ (centralCutShape E a *ᵥ v) ≤ (4 / 3 : ℝ) * (v ⬝ᵥ (E *ᵥ v)) := by
  have hn : 1 ≤ n := Fintype.card_fin n ▸
    Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ => ha (Subsingleton.elim _ _))
  have hEs := hE.centralCutShape ha
  constructor
  · have hsub : ((4 : ℝ) • E⁻¹ - (centralCutShape E a)⁻¹).PosSemidef :=
      posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by change ((4 : ℝ) • E⁻¹ - (centralCutShape E a)⁻¹)ᵀ = _
            rw [transpose_sub, transpose_smul, hE.inv.isHermitian.isSymm.eq,
              hEs.inv.isHermitian.isSymm.eq],
         fun w => by
           simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
             using sub_nonneg.mpr (centralCutShape_inv_quad_le hE ha w)⟩
    have h := posDef_inv_quad_mono hEs.inv (hE.inv.smul (by norm_num)) hsub v
    have hEii : E⁻¹⁻¹ = E := nonsing_inv_nonsing_inv E ((isUnit_iff_isUnit_det E).mp hE.isUnit)
    have hEsii : (centralCutShape E a)⁻¹⁻¹ = centralCutShape E a :=
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hEs.isUnit)
    have := invertibleOfNonzero (by norm_num : (4 : ℝ) ≠ 0)
    rwa [Matrix.inv_smul E⁻¹ (4 : ℝ) ((isUnit_iff_isUnit_det _).mp hE.inv.isUnit), invOf_eq_inv,
      hEii, hEsii, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  · have hEnn : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by simpa using hE.posSemidef.dotProduct_mulVec_nonneg v
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rw [centralCutShape_of_card_eq_one hE ha (by simp), smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      linarith
    · rw [centralCutShape_of_two_le_card E a (by simpa using hn2), Fintype.card_fin,
        smul_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
        dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm v (centralCutDir E a), ← sq]
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hfac_pos : 0 ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) :=
        div_nonneg (sq_nonneg _) (by nlinarith)
      have hfac_le : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
        rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < (n : ℝ) ^ 2 - 1)]; nlinarith
      have hdrop : 0 ≤ 2 / ((n : ℝ) + 1) * (centralCutDir E a ⬝ᵥ v) ^ 2 := by positivity
      calc (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) *
            (v ⬝ᵥ (E *ᵥ v) - 2 / ((n : ℝ) + 1) * (centralCutDir E a ⬝ᵥ v) ^ 2)
          ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * (v ⬝ᵥ (E *ᵥ v)) :=
            mul_le_mul_of_nonneg_left (by linarith) hfac_pos
        _ ≤ 4 / 3 * (v ⬝ᵥ (E *ᵥ v)) := mul_le_mul_of_nonneg_right hfac_le hEnn

/-- Quadratic-form bound $|v^\top \Delta v| \le n \varepsilon \|v\|^2$ for an entrywise
$\varepsilon$-bounded matrix. -/
theorem entry_perturbation_quad {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hΔ : ∀ i j, |Δ i j| ≤ ε) (v : Fin n → ℝ) :
    |v ⬝ᵥ (Δ *ᵥ v)| ≤ (n : ℝ) * ε * (v ⬝ᵥ v) := by
  cases n with
  | zero => simp
  | succ m =>
    have hε : 0 ≤ ε := (abs_nonneg (Δ 0 0)).trans (hΔ 0 0)
    have h1 : |v ⬝ᵥ (Δ *ᵥ v)| ≤ ε * (∑ i : Fin (m + 1), |v i|) ^ 2 := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * (Δ i j * v j)|
          ≤ ∑ i : Fin (m + 1), |∑ j : Fin (m + 1), v i * (Δ i j * v j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |v i * (Δ i j * v j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ε * (|v i| * |v j|) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            calc |v i| * (|Δ i j| * |v j|) = |Δ i j| * (|v i| * |v j|) := by ring
              _ ≤ ε * (|v i| * |v j|) :=
                  mul_le_mul_of_nonneg_right (hΔ i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = ε * (∑ i : Fin (m + 1), |v i|) ^ 2 := by
            simp only [← Finset.mul_sum, sq, Finset.sum_mul]
    have hcs : (∑ i : Fin (m + 1), |v i|) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (v ⬝ᵥ v) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
        (fun i => |v i|) (fun _ => (1 : ℝ))
      simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      simpa [dotProduct, ← sq, mul_comm] using h
    calc |v ⬝ᵥ (Δ *ᵥ v)| ≤ ε * (∑ i : Fin (m + 1), |v i|) ^ 2 := h1
      _ ≤ ε * (((m + 1 : ℕ) : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hε
      _ = ((m + 1 : ℕ) : ℝ) * ε * (v ⬝ᵥ v) := by ring

/-- Young's inequality $(u + d)^\top M (u + d) \le (1 + \eta) u^\top M u + (1 + \eta^{-1})
d^\top M d$ for positive semidefinite $M$ and $\eta > 0$. -/
theorem psd_quad_add_young {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (u d : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    (u + d) ⬝ᵥ (M *ᵥ (u + d)) ≤
      (1 + η) * (u ⬝ᵥ (M *ᵥ u)) + (1 + η⁻¹) * (d ⬝ᵥ (M *ᵥ d)) := by
  have hsym : d ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ d) := hM.isHermitian.isSymm.dotProduct_mulVec_comm
  have hnn : 0 ≤ (u - η⁻¹ • d) ⬝ᵥ (M *ᵥ (u - η⁻¹ • d)) := by
    simpa using hM.dotProduct_mulVec_nonneg (u - η⁻¹ • d)
  have hdiff : (1 + η) * (u ⬝ᵥ (M *ᵥ u)) + (1 + η⁻¹) * (d ⬝ᵥ (M *ᵥ d)) -
      (u + d) ⬝ᵥ (M *ᵥ (u + d)) = η * ((u - η⁻¹ • d) ⬝ᵥ (M *ᵥ (u - η⁻¹ • d))) := by
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    field_simp [hη.ne']; ring
  linarith [mul_nonneg hη.le hnn]

/-- Determinant contraction $\det E^* \le e^{-1/(n+1)} \det E$ of a central-cut shape matrix. -/
theorem det_centralCutShape_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) :
    (centralCutShape E a).det ≤ Real.exp (-1 / ((n : ℝ) + 1)) * E.det := by
  have hvol := (volume_ellipsoid_centralCut_lt hE ha 0).le
  rw [volume_ellipsoid (hE.centralCutShape ha), volume_ellipsoid hE, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, Fintype.card_fin] at hvol
  have hcancel : ENNReal.ofReal √(centralCutShape E a).det ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((n : ℝ) + 1))) * √E.det) :=
    (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).mp hvol
  have hsqrt : √(centralCutShape E a).det ≤
      Real.exp (-1 / (2 * ((n : ℝ) + 1))) * √E.det :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have hsq := mul_le_mul hsqrt hsqrt (Real.sqrt_nonneg _) (by positivity)
  have h1 := (hE.centralCutShape ha).det_pos.le
  have h2 := hE.det_pos.le
  calc (centralCutShape E a).det = √(centralCutShape E a).det * √(centralCutShape E a).det :=
        (Real.mul_self_sqrt h1).symm
    _ ≤ (Real.exp (-1 / (2 * ((n : ℝ) + 1))) * Real.exp (-1 / (2 * ((n : ℝ) + 1)))) *
          (√E.det * √E.det) := by linarith
    _ = Real.exp (-1 / ((n : ℝ) + 1)) * E.det := by
        rw [Real.mul_self_sqrt h2, ← Real.exp_add]; congr 2
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1]; ring

/-- Coordinate and matrix-entry magnitude bounds for an ellipsoid $\mathcal{E}(E, c)$ containing a
point $x_0$ with $\|x_0\|_2 \le R$ ($R \ge 0$) and upper spectral bound
$v^\top E v \le M \|v\|_2^2$: $|c_j| \le R + \sqrt{M}$ and $|E_{i,j}| \le M$. -/
theorem mat_center_entry_bounds {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef) {c x₀ : Fin n → ℝ} {R M : ℝ} (hR : 0 ≤ R)
    (hx₀_ball : x₀ ⬝ᵥ x₀ ≤ R ^ 2) (hx₀_ell : x₀ ∈ ellipsoid E c)
    (hhi : ∀ v, v ⬝ᵥ (E *ᵥ v) ≤ M * (v ⬝ᵥ v)) :
    (∀ j : Fin n, |c j| ≤ R + √M) ∧ (∀ i j : Fin n, |E i j| ≤ M) := by
  have hunit : ∀ a b : Fin n, Pi.single a (1 : ℝ) ⬝ᵥ (E *ᵥ Pi.single b 1) = E a b :=
    fun a b => by simp [single_dotProduct, mulVec_single]
  have hM_of : ∀ k : Fin n, 0 < M := fun k => by
    have hk_ne : (Pi.single k (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h0 => by
      have h1 := congrFun h0 k
      simp at h1
    have hk_pos : 0 < Pi.single k (1 : ℝ) ⬝ᵥ (E *ᵥ Pi.single k 1) := by
      simpa using hE.dotProduct_mulVec_pos hk_ne
    have hk_le := hhi (Pi.single k 1)
    have hn1 : Pi.single k (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ) = 1 := by simp
    rw [hn1, mul_one] at hk_le
    exact hk_pos.trans_le hk_le
  constructor
  · intro j
    have hM : 0 < M := hM_of j
    rw [mem_ellipsoid] at hx₀_ell
    have hy : (x₀ - c) ⬝ᵥ (x₀ - c) ≤ M :=
      (norm_sq_le_of_inv_quad hE hM hhi (x₀ - c)).trans
        (by linarith [mul_le_mul_of_nonneg_left hx₀_ell hM.le])
    have hxj2 : x₀ j ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (f := fun k : Fin n => x₀ k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (by simpa [dotProduct, sq] using hx₀_ball)
    have hyj2 : (x₀ j - c j) ^ 2 ≤ (√M) ^ 2 := by
      rw [Real.sq_sqrt hM.le]
      exact (Finset.single_le_sum (f := fun k : Fin n => (x₀ k - c k) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (by simpa [dotProduct, sq] using hy)
    have hxj : |x₀ j| ≤ R := abs_le_of_sq_le_sq hxj2 hR
    have hyj : |x₀ j - c j| ≤ √M := abs_le_of_sq_le_sq hyj2 (Real.sqrt_nonneg M)
    have htri : |c j| ≤ |x₀ j| + |x₀ j - c j| := by
      simpa only [sub_sub_cancel] using abs_sub (x₀ j) (x₀ j - c j)
    linarith
  · intro i j
    have hdiag : ∀ k : Fin n, E k k ≤ M := fun k => by
      have hk := hhi (Pi.single k 1)
      have hn1 : Pi.single k (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ) = 1 := by simp
      rw [hunit k k, hn1, mul_one] at hk; exact hk
    by_cases hij : i = j
    · subst hij
      have hnn : 0 ≤ E i i := by
        have hk : 0 ≤ Pi.single i (1 : ℝ) ⬝ᵥ (E *ᵥ Pi.single i 1) := by
          simpa using hE.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
        rwa [hunit i i] at hk
      rw [abs_of_nonneg hnn]; exact hdiag i
    · have hsym : E j i = E i j := hE.isHermitian.isSymm.apply i j
      let vp : Fin n → ℝ := Pi.single i 1 + Pi.single j 1
      let vm : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
      have hqp : 0 ≤ E i i + 2 * E i j + E j j := by
        have h : 0 ≤ vp ⬝ᵥ (E *ᵥ vp) := by simpa using hE.posSemidef.dotProduct_mulVec_nonneg vp
        have hexp : vp ⬝ᵥ (E *ᵥ vp) = E i i + 2 * E i j + E j j := by
          simp only [vp, mulVec_add, dotProduct_add, add_dotProduct, hunit, hsym]; ring
        linarith
      have hqm : 0 ≤ E i i - 2 * E i j + E j j := by
        have h : 0 ≤ vm ⬝ᵥ (E *ᵥ vm) := by simpa using hE.posSemidef.dotProduct_mulVec_nonneg vm
        have hexp : vm ⬝ᵥ (E *ᵥ vm) = E i i - 2 * E i j + E j j := by
          simp only [vm, mulVec_sub, dotProduct_sub, sub_dotProduct, hunit, hsym]; ring
        linarith
      rw [abs_le]
      constructor <;> linarith [hdiag i, hdiag j]

end PaperLib.Computability.Complexity.PromiseCSP
