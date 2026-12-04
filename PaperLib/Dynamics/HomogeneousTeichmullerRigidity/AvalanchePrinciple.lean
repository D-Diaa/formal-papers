module

public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# 2D Singular Value Decomposition, Cayley–Hamilton Bound, and Avalanche Principle

This module establishes the finite-dimensional $\mathrm{SL}(2, \mathbb{C})$ matrix inequalities
needed for Avila's quantization of acceleration:

1. **Cayley–Hamilton trace lower bound** (`Dynamics.norm_trace_ge_of_sl2`): for every
   $M \in \mathrm{SL}(2, \mathbb{C})$, $|\mathrm{tr}(M)| \ge (\|M^2\| - 1) / \|M\|$.
2. **2D $\mathrm{SL}(2, \mathbb{C})$ SVD** (`Dynamics.exists_sl2_svd`): every
   $M \in \mathrm{SL}(2, \mathbb{C})$ factors as $U \, \mathrm{diag}(\|M\|, \|M\|^{-1}) \, V$
   with $U, V \in \mathrm{U}(2)$.
3. **Avalanche Principle** (`Dynamics.avalanche_principle`): for a finite chain
   $M_0, \dots, M_{k-1} \in \mathrm{SL}(2, \mathbb{C})$ ($k \ge 2$) with $\|M_j\| \ge \mu \ge 10^4$
   and $\|M_{j+1} M_j\| \ge \mu^{-1/2} \|M_{j+1}\| \|M_j\|$,
   $$\left|\log \|M_{k-1} \cdots M_0\| + \sum_{j=1}^{k-2} \log \|M_j\|
       - \sum_{j=0}^{k-2} \log \|M_{j+1} M_j\|\right| \le \frac{16 k}{\sqrt{\mu}}.$$
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Real

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Cayley–Hamilton Trace Lower Bound -/

section CayleyHamilton

/-- Cayley–Hamilton identity $M^2 = \mathrm{tr}(M)\, M - I_2$ for
$M \in \mathrm{SL}(2, \mathbb{C})$. -/
theorem sl2_cayley_hamilton (M : SL2ℂ) :
    (M : Mat2ℂ) * (M : Mat2ℂ) = (M : Mat2ℂ).trace • (M : Mat2ℂ) - 1 := by
  have hdet : (M : Mat2ℂ).det = 1 := M.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

/-- Trace lower bound $|\mathrm{tr}(M)| \ge (\|M^2\| - 1) / \|M\|$ for
$M \in \mathrm{SL}(2, \mathbb{C})$. -/
theorem norm_trace_ge_of_sl2 (M : SL2ℂ) :
    (‖((M * M : SL2ℂ) : Mat2ℂ)‖ - 1) / ‖(M : Mat2ℂ)‖ ≤
      ‖(M : Mat2ℂ).trace‖ := by
  have hM1 : 1 ≤ ‖(M : Mat2ℂ)‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe M
  have hMpos : 0 < ‖(M : Mat2ℂ)‖ := lt_of_lt_of_le zero_lt_one hM1
  have hone : ‖(1 : Mat2ℂ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
  have htri : ‖((M * M : SL2ℂ) : Mat2ℂ)‖ ≤
      ‖(M : Mat2ℂ).trace‖ * ‖(M : Mat2ℂ)‖ + 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, sl2_cayley_hamilton M]
    calc ‖(M : Mat2ℂ).trace • (M : Mat2ℂ) - 1‖
        ≤ ‖(M : Mat2ℂ).trace • (M : Mat2ℂ)‖ + ‖(1 : Mat2ℂ)‖ := norm_sub_le _ _
      _ = ‖(M : Mat2ℂ).trace‖ * ‖(M : Mat2ℂ)‖ + 1 := by rw [norm_smul, hone]
  exact (div_le_iff₀ hMpos).mpr (by linarith)

end CayleyHamilton

/-! ### 2. Unitary Matrix Helpers and 2D SVD on $\mathrm{SL}(2, \mathbb{C})$ -/

section SL2SVD

private lemma l2_opNorm_unitary_mul (U : Matrix.unitaryGroup (Fin 2) ℂ) (A : Mat2ℂ) :
    ‖(U : Mat2ℂ) * A‖ = ‖A‖ := by
  have hUU : (U : Mat2ℂ)ᴴ * (U : Mat2ℂ) = 1 := Unitary.star_mul_self_of_mem U.2
  have hsq : ‖(U : Mat2ℂ) * A‖ * ‖(U : Mat2ℂ) * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Mat2ℂ)ᴴ (U : Mat2ℂ) A, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg ((U : Mat2ℂ) * A), norm_nonneg A]

private lemma l2_opNorm_mul_unitary (A : Mat2ℂ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖A * (U : Mat2ℂ)‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (A * (U : Mat2ℂ)), Matrix.conjTranspose_mul,
    show (U : Mat2ℂ)ᴴ = ((star U : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) from rfl,
    l2_opNorm_unitary_mul, Matrix.l2_opNorm_conjTranspose]

private lemma norm_det_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖(U : Mat2ℂ).det‖ = 1 := by
  have hUU : (U : Mat2ℂ) * (U : Mat2ℂ)ᴴ = 1 := Unitary.mul_star_self_of_mem U.2
  have hdet := congrArg Matrix.det hUU
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hsq : ‖(U : Mat2ℂ).det‖ * ‖(U : Mat2ℂ).det‖ = 1 := by
    have := congrArg (fun z : ℂ ↦ ‖z‖) hdet
    rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at this
    exact this
  nlinarith [norm_nonneg (U : Mat2ℂ).det]

private lemma unitary_row_norm_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ‖(U : Mat2ℂ) i 0‖ ^ 2 + ‖(U : Mat2ℂ) i 1‖ ^ 2 = 1 := by
  have hUU : (U : Mat2ℂ) * (U : Mat2ℂ)ᴴ = 1 := Unitary.mul_star_self_of_mem U.2
  have hdiag := congrFun (congrFun hUU i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Fin.sum_univ_two] at hdiag
  have hre := congrArg Complex.re hdiag
  have hterm : ∀ k : Fin 2, ((U : Mat2ℂ) i k * starRingEnd ℂ ((U : Mat2ℂ) i k)).re =
      ‖(U : Mat2ℂ) i k‖ ^ 2 := fun k ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa [Complex.add_re, Complex.one_re, hterm] using hre

private lemma unitary_col_norm_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 2) :
    ‖(U : Mat2ℂ) 0 j‖ ^ 2 + ‖(U : Mat2ℂ) 1 j‖ ^ 2 = 1 := by
  have hUU : (U : Mat2ℂ)ᴴ * (U : Mat2ℂ) = 1 := Unitary.star_mul_self_of_mem U.2
  have hdiag := congrFun (congrFun hUU j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Fin.sum_univ_two] at hdiag
  have hre := congrArg Complex.re hdiag
  have hterm : ∀ k : Fin 2, (starRingEnd ℂ ((U : Mat2ℂ) k j) * (U : Mat2ℂ) k j).re =
      ‖(U : Mat2ℂ) k j‖ ^ 2 := fun k ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa [Complex.add_re, Complex.one_re, hterm] using hre

private lemma norm_unitary_entry_le_one (U : Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    ‖(U : Mat2ℂ) i j‖ ≤ 1 := by
  have hrow := unitary_row_norm_sq U i
  have hsq : ‖(U : Mat2ℂ) i j‖ ^ 2 ≤ 1 := by
    fin_cases j
    · change ‖(U : Mat2ℂ) i 0‖ ^ 2 ≤ 1
      nlinarith [sq_nonneg ‖(U : Mat2ℂ) i 1‖]
    · change ‖(U : Mat2ℂ) i 1‖ ^ 2 ≤ 1
      nlinarith [sq_nonneg ‖(U : Mat2ℂ) i 0‖]
  nlinarith [norm_nonneg ((U : Mat2ℂ) i j)]

private lemma norm_entry_le_l2_opNorm (A : Mat2ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ ‖A‖ := by
  let ej : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j (1 : ℂ)
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hcoord : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A ej) i = A i j := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [ej]
  have h1 : ‖A i j‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A ej‖ := by
    rw [← hcoord]
    exact PiLp.norm_apply_le _ i
  have h2 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).le_opNorm ej
  rw [Matrix.l2_opNorm_toEuclideanCLM, hej, mul_one] at h2
  exact h1.trans h2

private lemma l2_opNorm_le_sum_entries (A : Mat2ℂ) :
    ‖A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have hcoord : ∀ i : Fin 2,
      ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) i‖ ≤
        (∑ j : Fin 2, ‖A i j‖) * ‖x‖ := fun i ↦ by
    rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) i‖ ^ 2 ≤
      ((∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖) * ‖x‖) ^ 2 := by
    have h0 := hcoord 0
    have h1 := hcoord 1
    have hs0 : 0 ≤ ∑ j : Fin 2, ‖A 0 j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hs1 : 0 ≤ ∑ j : Fin 2, ‖A 1 j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [norm_nonneg x,
      norm_nonneg ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) 0),
      norm_nonneg ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) 1)]
  have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hsum_nn (norm_nonneg x)))

private lemma l2_opNorm_diagonal_two {d₀ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₀) :
    ‖Matrix.diagonal (fun i : Fin 2 ↦
      (if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)))‖ = d₀ := by
  let D : Mat2ℂ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (d₀ : ℂ) else (d₁ : ℂ))
  have hd₀ : 0 ≤ d₀ := hd₁.trans hle
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hd₀ fun x ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) D x) i‖ ^ 2 ≤
        (d₀ * Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have h0 :
          ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) D x) 0‖ = d₀ * ‖x 0‖ := by
        rw [Matrix.toEuclideanCLM_apply_apply]
        simp [D, Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg hd₀]
      have h1 :
          ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) D x) 1‖ = d₁ * ‖x 1‖ := by
        rw [Matrix.toEuclideanCLM_apply_apply]
        simp [D, Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg hd₁]
      have hd_sq : d₁ ^ 2 ≤ d₀ ^ 2 := pow_le_pow_left₀ hd₁ hle 2
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg hd₀ (Real.sqrt_nonneg _)))
  · have h := norm_entry_le_l2_opNorm D 0 0
    simpa [D, Real.norm_of_nonneg hd₀] using h

private lemma l2_opNorm_rankOne_zero_zero (c : ℂ) :
    ‖(Matrix.of ![![c, 0], ![0, 0]] : Mat2ℂ)‖ = ‖c‖ := by
  let E : Mat2ℂ := Matrix.of ![![c, 0], ![0, 0]]
  refine le_antisymm ?_ ?_
  · exact (l2_opNorm_le_sum_entries E).trans_eq (by
      simp [E, Fin.sum_univ_two])
  · simpa [E] using norm_entry_le_l2_opNorm E 0 0

/-- 2D singular value decomposition on $\mathrm{SL}(2, \mathbb{C})$: every
$M \in \mathrm{SL}(2, \mathbb{C})$ factors as $U \, \mathrm{diag}(\|M\|, \|M\|^{-1}) \, V$
with unitary $U, V \in \mathrm{U}(2)$. -/
theorem exists_sl2_svd (M : SL2ℂ) :
    ∃ U V : Matrix.unitaryGroup (Fin 2) ℂ,
      (M : Mat2ℂ) = (U : Mat2ℂ) *
        Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then (‖(M : Mat2ℂ)‖ : ℂ)
          else ((‖(M : Mat2ℂ)‖⁻¹ : ℝ) : ℂ)) * (V : Mat2ℂ) := by
  obtain ⟨U, V, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (M : Mat2ℂ)
  let σ : Fin 2 → ℝ := fun i ↦ (Matrix.toEuclideanLin (M : Mat2ℂ)).singularValues (i : ℕ)
  have hσ0_nn : 0 ≤ σ 0 := LinearMap.singularValues_nonneg _ 0
  have hσ1_nn : 0 ≤ σ 1 := LinearMap.singularValues_nonneg _ 1
  have hσ_anti : σ 1 ≤ σ 0 := LinearMap.singularValues_antitone _ (Nat.zero_le 1)
  have hM' : (M : Mat2ℂ) =
      (U : Mat2ℂ) * Matrix.diagonal (fun i : Fin 2 ↦ (σ i : ℂ)) * (V : Mat2ℂ) := hM
  have hdiag_eq : Matrix.diagonal (fun i : Fin 2 ↦ (σ i : ℂ)) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (σ 0 : ℂ) else (σ 1 : ℂ)) := by
    congr 1; ext i; fin_cases i <;> rfl
  have hnorm_eq : ‖(M : Mat2ℂ)‖ = σ 0 := by
    rw [hM', l2_opNorm_mul_unitary, l2_opNorm_unitary_mul, hdiag_eq,
      l2_opNorm_diagonal_two hσ1_nn hσ_anti]
  have hdet_norm : σ 0 * σ 1 = 1 := by
    have hdet := congrArg (fun A : Mat2ℂ ↦ ‖A.det‖) hM'
    rw [M.2, norm_one, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      norm_det_unitary U, norm_det_unitary V, one_mul, mul_one, Matrix.det_diagonal,
      Fin.prod_univ_two, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hσ0_nn, Real.norm_of_nonneg hσ1_nn] at hdet
    exact hdet.symm
  have hσ1_eq : σ 1 = ‖(M : Mat2ℂ)‖⁻¹ := by
    rw [hnorm_eq]
    exact eq_inv_of_mul_eq_one_right hdet_norm
  refine ⟨U, V, ?_⟩
  calc (M : Mat2ℂ)
      = (U : Mat2ℂ) * Matrix.diagonal (fun i : Fin 2 ↦ (σ i : ℂ)) * (V : Mat2ℂ) := hM'
    _ = (U : Mat2ℂ) * Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then (‖(M : Mat2ℂ)‖ : ℂ)
          else ((‖(M : Mat2ℂ)‖⁻¹ : ℝ) : ℂ)) * (V : Mat2ℂ) := by
        rw [hdiag_eq, ← hnorm_eq, hσ1_eq]

end SL2SVD

/-! ### 3. Core 2-Matrix Estimates and Avalanche Principle -/

section Avalanche

private noncomputable def sl2Diag (r : ℝ) : Mat2ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (r : ℂ) else ((r⁻¹ : ℝ) : ℂ))

private lemma sl2Diag_apply (r : ℝ) (i : Fin 2) :
    sl2Diag r i i = if i = 0 then (r : ℂ) else ((r⁻¹ : ℝ) : ℂ) := by
  simp [sl2Diag]

private lemma two_matrix_norm_approx {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    |‖sl2Diag b * (W : Mat2ℂ) * sl2Diag a‖ / (a * b) - ‖(W : Mat2ℂ) 0 0‖| ≤
      1 / a ^ 2 + 1 / b ^ 2 + 1 / (a ^ 2 * b ^ 2) := by
  let D : Mat2ℂ := sl2Diag b * (W : Mat2ℂ) * sl2Diag a
  change |‖D‖ / (a * b) - ‖(W : Mat2ℂ) 0 0‖| ≤ _
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  let E : Mat2ℂ := Matrix.of ![![(a : ℂ) * (b : ℂ) * (W : Mat2ℂ) 0 0, 0], ![0, 0]]
  have hE_norm : ‖E‖ = a * b * ‖(W : Mat2ℂ) 0 0‖ := by
    rw [l2_opNorm_rankOne_zero_zero, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le]
  have hD_entry : ∀ i j : Fin 2, D i j =
      (if i = 0 then (b : ℂ) else ((b⁻¹ : ℝ) : ℂ)) * (W : Mat2ℂ) i j *
      (if j = 0 then (a : ℂ) else ((a⁻¹ : ℝ) : ℂ)) := fun i j ↦ by
    dsimp [D, sl2Diag]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hdiff_le : ‖D - E‖ ≤ a⁻¹ * b + a * b⁻¹ + a⁻¹ * b⁻¹ := by
    refine (l2_opNorm_le_sum_entries (D - E)).trans ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (D - E) 0 0 = 0 := by
      simp only [Matrix.sub_apply, hD_entry, Fin.isValue, ↓reduceIte, E, Matrix.of_apply,
        Matrix.cons_val_zero]
      ring
    have h01 : ‖(D - E) 0 1‖ ≤ a⁻¹ * b := by
      have hsub : (D - E) 0 1 = (b : ℂ) * (W : Mat2ℂ) 0 1 * ((a⁻¹ : ℝ) : ℂ) := by
        simp [hD_entry, E]
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
      have hw := norm_unitary_entry_le_one W 0 1
      calc b * ‖(W : Mat2ℂ) 0 1‖ * a⁻¹ ≤ b * 1 * a⁻¹ := by gcongr
        _ = a⁻¹ * b := by ring
    have h10 : ‖(D - E) 1 0‖ ≤ a * b⁻¹ := by
      have hsub : (D - E) 1 0 = ((b⁻¹ : ℝ) : ℂ) * (W : Mat2ℂ) 1 0 * (a : ℂ) := by
        simp [hD_entry, E]
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
      have hw := norm_unitary_entry_le_one W 1 0
      calc b⁻¹ * ‖(W : Mat2ℂ) 1 0‖ * a ≤ b⁻¹ * 1 * a := by gcongr
        _ = a * b⁻¹ := by ring
    have h11 : ‖(D - E) 1 1‖ ≤ a⁻¹ * b⁻¹ := by
      have hsub :
          (D - E) 1 1 = ((b⁻¹ : ℝ) : ℂ) * (W : Mat2ℂ) 1 1 * ((a⁻¹ : ℝ) : ℂ) := by
        simp [hD_entry, E]
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
      have hw := norm_unitary_entry_le_one W 1 1
      calc b⁻¹ * ‖(W : Mat2ℂ) 1 1‖ * a⁻¹ ≤ b⁻¹ * 1 * a⁻¹ := by gcongr
        _ = a⁻¹ * b⁻¹ := by ring
    rw [h00, norm_zero]
    linarith
  have hrev : |‖D‖ - a * b * ‖(W : Mat2ℂ) 0 0‖| ≤
      a⁻¹ * b + a * b⁻¹ + a⁻¹ * b⁻¹ := by
    rw [← hE_norm]
    exact (abs_norm_sub_norm_le D E).trans hdiff_le
  have hdiv : |‖D‖ / (a * b) - ‖(W : Mat2ℂ) 0 0‖| =
      |‖D‖ - a * b * ‖(W : Mat2ℂ) 0 0‖| / (a * b) := by
    rw [show ‖D‖ / (a * b) - ‖(W : Mat2ℂ) 0 0‖ =
        (‖D‖ - a * b * ‖(W : Mat2ℂ) 0 0‖) / (a * b) by field_simp,
      abs_div, abs_of_pos hab_pos]
  rw [hdiv]
  have hrhs : (a⁻¹ * b + a * b⁻¹ + a⁻¹ * b⁻¹) / (a * b) =
      1 / a ^ 2 + 1 / b ^ 2 + 1 / (a ^ 2 * b ^ 2) := by
    field_simp
  rw [← hrhs]
  exact div_le_div_of_nonneg_right hrev hab_pos.le

private lemma svd_left_vector_alignment {a b p : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (W U' V' : Matrix.unitaryGroup (Fin 2) ℂ)
    (hW00 : 0 < ‖(W : Mat2ℂ) 0 0‖)
    (hD_eq : sl2Diag b * (W : Mat2ℂ) * sl2Diag a =
      (U' : Mat2ℂ) * sl2Diag p * (V' : Mat2ℂ))
    (hp_norm : p = ‖sl2Diag b * (W : Mat2ℂ) * sl2Diag a‖) :
    ‖(U' : Mat2ℂ) 1 0‖ ≤ 2 / (b ^ 2 * ‖(W : Mat2ℂ) 0 0‖ ^ 2) := by
  let D : Mat2ℂ := sl2Diag b * (W : Mat2ℂ) * sl2Diag a
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hp_ge : a * b * ‖(W : Mat2ℂ) 0 0‖ ≤ p := by
    rw [hp_norm]
    have h00 : D 0 0 = (b : ℂ) * (W : Mat2ℂ) 0 0 * (a : ℂ) := by
      dsimp [D, sl2Diag]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp
    have hle := norm_entry_le_l2_opNorm D 0 0
    rw [h00, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le] at hle
    linarith
  have hp_sq_ge : a ^ 2 * b ^ 2 * ‖(W : Mat2ℂ) 0 0‖ ^ 2 ≤ p ^ 2 := by
    have hpos : 0 ≤ a * b * ‖(W : Mat2ℂ) 0 0‖ := by positivity
    nlinarith
  have hDDh : D * Dᴴ * (U' : Mat2ℂ) = (U' : Mat2ℂ) *
      Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then ((p ^ 2 : ℝ) : ℂ) else (((p⁻¹) ^ 2 : ℝ) : ℂ)) := by
    let Sp : Mat2ℂ := sl2Diag p
    have hD_sv : D = (U' : Mat2ℂ) * Sp * (V' : Mat2ℂ) := hD_eq
    have hVV : (V' : Mat2ℂ) * (V' : Mat2ℂ)ᴴ = 1 := Unitary.mul_star_self_of_mem V'.2
    have hUU : (U' : Mat2ℂ)ᴴ * (U' : Mat2ℂ) = 1 := Unitary.star_mul_self_of_mem U'.2
    have hSh : Spᴴ = Sp := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sp, sl2Diag]
    have hSsq : Sp * Sp =
        Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then ((p ^ 2 : ℝ) : ℂ) else (((p⁻¹) ^ 2 : ℝ) : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sp, sl2Diag, Matrix.mul_apply, Fin.sum_univ_two, sq]
    calc D * Dᴴ * (U' : Mat2ℂ)
        = (U' : Mat2ℂ) * Sp * ((V' : Mat2ℂ) * (V' : Mat2ℂ)ᴴ) * Spᴴ *
            ((U' : Mat2ℂ)ᴴ * (U' : Mat2ℂ)) := by
          rw [hD_sv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (U' : Mat2ℂ) * (Sp * Sp) := by
          rw [hVV, hUU, hSh, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hSsq]
  have h10_eq : ((D * Dᴴ) * (U' : Mat2ℂ)) 1 0 =
      (U' : Mat2ℂ) 1 0 * ((p ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hDDh 1) 0
    simpa [Matrix.mul_diagonal] using h
  have hD_ent : ∀ i j : Fin 2, D i j =
      (if i = 0 then (b : ℂ) else ((b⁻¹ : ℝ) : ℂ)) * (W : Mat2ℂ) i j *
      (if j = 0 then (a : ℂ) else ((a⁻¹ : ℝ) : ℂ)) := fun i j ↦ by
    dsimp [D, sl2Diag]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hWW10 : (W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 0 0) +
      (W : Mat2ℂ) 1 1 * starRingEnd ℂ ((W : Mat2ℂ) 0 1) = 0 := by
    have hWW : (W : Mat2ℂ) * (W : Mat2ℂ)ᴴ = 1 := Unitary.mul_star_self_of_mem W.2
    have h := congrFun (congrFun hWW 1) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
      using h
  have hDDh_10 : ‖(D * Dᴴ) 1 0‖ ≤ a ^ 2 := by
    have hval : (D * Dᴴ) 1 0 =
        (W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 0 0) *
          ((a ^ 2 - (a⁻¹) ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def,
        hD_ent, Fin.isValue, one_ne_zero, ↓reduceIte, map_mul, Complex.conj_ofReal]
      have hrel : (W : Mat2ℂ) 1 1 * starRingEnd ℂ ((W : Mat2ℂ) 0 1) =
          -((W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 0 0)) :=
        eq_neg_of_add_eq_zero_right hWW10
      have hbb : ((b⁻¹ : ℝ) : ℂ) * (b : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hb_pos.ne'
      calc ((b⁻¹ : ℝ) : ℂ) * (W : Mat2ℂ) 1 0 * (a : ℂ) *
              ((b : ℂ) * starRingEnd ℂ ((W : Mat2ℂ) 0 0) * (a : ℂ)) +
            ((b⁻¹ : ℝ) : ℂ) * (W : Mat2ℂ) 1 1 * ((a⁻¹ : ℝ) : ℂ) *
              ((b : ℂ) * starRingEnd ℂ ((W : Mat2ℂ) 0 1) * ((a⁻¹ : ℝ) : ℂ))
          = (((b⁻¹ : ℝ) : ℂ) * (b : ℂ)) *
              ((W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 0 0) * ((a : ℂ) ^ 2) +
               (W : Mat2ℂ) 1 1 * starRingEnd ℂ ((W : Mat2ℂ) 0 1) *
                 (((a⁻¹ : ℝ) : ℂ) ^ 2)) := by ring
        _ = (W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 0 0) *
              ((a ^ 2 - (a⁻¹) ^ 2 : ℝ) : ℂ) := by
            rw [hbb, one_mul, hrel]; push_cast; ring
    rw [hval, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
    have hdiff_nn : 0 ≤ a ^ 2 - (a⁻¹) ^ 2 := by
      have : a⁻¹ ≤ a := (inv_le_one_of_one_le₀ ha).trans ha
      nlinarith [inv_nonneg.mpr ha_pos.le]
    rw [Real.norm_of_nonneg hdiff_nn]
    have hw1 := norm_unitary_entry_le_one W 1 0
    have hw0 := norm_unitary_entry_le_one W 0 0
    have hprod_le : ‖(W : Mat2ℂ) 1 0‖ * ‖(W : Mat2ℂ) 0 0‖ ≤ 1 := by
      nlinarith [norm_nonneg ((W : Mat2ℂ) 1 0), norm_nonneg ((W : Mat2ℂ) 0 0)]
    nlinarith [sq_nonneg a⁻¹]
  have hDDh_11 : ‖(D * Dᴴ) 1 1‖ ≤ a ^ 2 := by
    have hval : (D * Dᴴ) 1 1 =
        (((b⁻¹) ^ 2 * (‖(W : Mat2ℂ) 1 0‖ ^ 2 * a ^ 2 +
          ‖(W : Mat2ℂ) 1 1‖ ^ 2 * (a⁻¹) ^ 2) : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def,
        hD_ent, Fin.isValue, one_ne_zero, ↓reduceIte, map_mul, Complex.conj_ofReal]
      have h0 : (W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 1 0) =
          ((‖(W : Mat2ℂ) 1 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : (W : Mat2ℂ) 1 1 * starRingEnd ℂ ((W : Mat2ℂ) 1 1) =
          ((‖(W : Mat2ℂ) 1 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc ((b⁻¹ : ℝ) : ℂ) * (W : Mat2ℂ) 1 0 * (a : ℂ) *
              (((b⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ((W : Mat2ℂ) 1 0) * (a : ℂ)) +
            ((b⁻¹ : ℝ) : ℂ) * (W : Mat2ℂ) 1 1 * ((a⁻¹ : ℝ) : ℂ) *
              (((b⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ((W : Mat2ℂ) 1 1) *
                ((a⁻¹ : ℝ) : ℂ))
          = (((b⁻¹ : ℝ) : ℂ) ^ 2) *
              (((W : Mat2ℂ) 1 0 * starRingEnd ℂ ((W : Mat2ℂ) 1 0)) * ((a : ℂ) ^ 2) +
               ((W : Mat2ℂ) 1 1 * starRingEnd ℂ ((W : Mat2ℂ) 1 1)) *
                 (((a⁻¹ : ℝ) : ℂ) ^ 2)) := by ring
        _ = _ := by rw [h0, h1]; push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hrow := unitary_row_norm_sq W 1
    have hbinv : (b⁻¹) ^ 2 ≤ 1 := by
      have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
      nlinarith [inv_nonneg.mpr hb_pos.le]
    have hainv : (a⁻¹) ^ 2 ≤ a ^ 2 := by
      have : a⁻¹ ≤ a := (inv_le_one_of_one_le₀ ha).trans ha
      nlinarith [inv_nonneg.mpr ha_pos.le]
    have hinner : ‖(W : Mat2ℂ) 1 0‖ ^ 2 * a ^ 2 +
        ‖(W : Mat2ℂ) 1 1‖ ^ 2 * (a⁻¹) ^ 2 ≤ a ^ 2 := by
      nlinarith [sq_nonneg ‖(W : Mat2ℂ) 1 1‖]
    nlinarith [sq_nonneg b⁻¹]
  have hmain : p ^ 2 * ‖(U' : Mat2ℂ) 1 0‖ ≤ 2 * a ^ 2 := by
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h10_eq.symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg p), mul_comm] at hnorm
    rw [hnorm, Matrix.mul_apply, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hu0 := norm_unitary_entry_le_one U' 0 0
    have hu1 := norm_unitary_entry_le_one U' 1 0
    nlinarith [norm_nonneg ((D * Dᴴ) 1 0), norm_nonneg ((D * Dᴴ) 1 1),
      norm_nonneg ((U' : Mat2ℂ) 0 0), norm_nonneg ((U' : Mat2ℂ) 1 0)]
  have hden_pos : 0 < b ^ 2 * ‖(W : Mat2ℂ) 0 0‖ ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hmul :
      a ^ 2 * (‖(U' : Mat2ℂ) 1 0‖ * (b ^ 2 * ‖(W : Mat2ℂ) 0 0‖ ^ 2)) ≤ a ^ 2 * 2 := by
    nlinarith [norm_nonneg ((U' : Mat2ℂ) 1 0)]
  nlinarith [sq_pos_of_pos ha_pos]

private lemma unitary_entry_diff_le (V U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    |‖((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ -
      ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖| ≤
      2 * ‖((star U₂ * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 1 0‖ := by
  let U' : Matrix.unitaryGroup (Fin 2) ℂ := star U₂ * U₁
  have hprod : ((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) =
      ((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * (U' : Mat2ℂ) := by
    have : V * U₁ = (V * U₂) * (star U₂ * U₁) := by
      rw [mul_assoc, ← mul_assoc U₂ (star U₂) U₁, Unitary.mul_star_self, one_mul]
    simpa [U'] using congrArg (fun X : Matrix.unitaryGroup (Fin 2) ℂ ↦ (X : Mat2ℂ)) this
  have h00 : ((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0 =
      ((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0 * (U' : Mat2ℂ) 0 0 +
      ((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 1 * (U' : Mat2ℂ) 1 0 := by
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol := unitary_col_norm_sq U' 0
  have hu0_le : ‖(U' : Mat2ℂ) 0 0‖ ≤ 1 := norm_unitary_entry_le_one U' 0 0
  have hu1_le : ‖(U' : Mat2ℂ) 1 0‖ ≤ 1 := norm_unitary_entry_le_one U' 1 0
  have h1sub : 1 - ‖(U' : Mat2ℂ) 0 0‖ ≤ ‖(U' : Mat2ℂ) 1 0‖ := by
    have : (1 - ‖(U' : Mat2ℂ) 0 0‖) * (1 + ‖(U' : Mat2ℂ) 0 0‖) =
        ‖(U' : Mat2ℂ) 1 0‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg ((U' : Mat2ℂ) 0 0), norm_nonneg ((U' : Mat2ℂ) 1 0)]
  have hv0_le : ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ ≤ 1 :=
    norm_unitary_entry_le_one (V * U₂) 0 0
  have hv1_le : ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 1‖ ≤ 1 :=
    norm_unitary_entry_le_one (V * U₂) 0 1
  have hup : ‖((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ ≤
      ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ +
        ‖(U' : Mat2ℂ) 1 0‖ := by
    rw [h00]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg (((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0),
      norm_nonneg ((U' : Mat2ℂ) 1 0)]
  have hlo : ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ -
      2 * ‖(U' : Mat2ℂ) 1 0‖ ≤
      ‖((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ := by
    have htri : ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ *
          ‖(U' : Mat2ℂ) 0 0‖ ≤
        ‖((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0‖ +
        ‖((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 1‖ *
          ‖(U' : Mat2ℂ) 1 0‖ := by
      have hsub :
          ((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0 * (U' : Mat2ℂ) 0 0 =
          ((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0 -
          ((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 1 *
            (U' : Mat2ℂ) 1 0 := by
        linear_combination -h00
      have := (norm_sub_le (((V * U₁ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0)
        (((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 1 * (U' : Mat2ℂ) 1 0))
      rw [← hsub, norm_mul, norm_mul] at this
      exact this
    nlinarith [norm_nonneg (((V * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 0 0),
      norm_nonneg ((U' : Mat2ℂ) 1 0)]
  rw [abs_le]
  exact ⟨by linarith [norm_nonneg ((U' : Mat2ℂ) 1 0)],
    by linarith [norm_nonneg ((U' : Mat2ℂ) 1 0)]⟩

private lemma abs_log_le_two_mul_abs_sub_one {x : ℝ} (hx : |x - 1| ≤ 1 / 2) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hx_lo : 1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_pos : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp
    rw [h2] at h1
    rcases le_or_gt x 1 with hle | hgt
    · have hle2 : (1 - x) / x ≤ 2 * (1 - x) := by
        rw [div_le_iff₀ hx_pos]; nlinarith
      have habs : |x - 1| = 1 - x := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    · have hge0 : 0 ≤ Real.log x := Real.log_nonneg hgt.le
      linarith [abs_nonneg (x - 1)]
  · have h1 := Real.log_le_sub_one_of_pos hx_pos
    have h2 : x - 1 ≤ |x - 1| := le_abs_self _
    linarith [abs_nonneg (x - 1)]

private lemma inv_sq_prod_le {x y μ : ℝ} (hμ : 1 ≤ μ) (hx : μ ≤ x) (hy : μ ≤ y) :
    1 / (x ^ 2 * y ^ 2) ≤ 1 / μ ^ 2 := by
  have hμ_pos : 0 < μ := by linarith
  refine div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hμ_pos) ?_
  have hx2 : μ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hμ_pos.le hx 2
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  nlinarith

private lemma avalanche_step {μ : ℝ} {A B P : SL2ℂ}
    {UA VA UB VB UP VP : Matrix.unitaryGroup (Fin 2) ℂ}
    (hμ : (10000 : ℝ) ≤ μ)
    (hA_ge : μ ≤ ‖(A : Mat2ℂ)‖) (hB_ge : μ ≤ ‖(B : Mat2ℂ)‖)
    (hP_ge : μ ≤ ‖(P : Mat2ℂ)‖)
    (hAB_angle : (Real.sqrt μ)⁻¹ * ‖(A : Mat2ℂ)‖ * ‖(B : Mat2ℂ)‖ ≤
      ‖((A * B : SL2ℂ) : Mat2ℂ)‖)
    (hA_svd : (A : Mat2ℂ) = (UA : Mat2ℂ) * sl2Diag ‖(A : Mat2ℂ)‖ * (VA : Mat2ℂ))
    (hB_svd : (B : Mat2ℂ) = (UB : Mat2ℂ) * sl2Diag ‖(B : Mat2ℂ)‖ * (VB : Mat2ℂ))
    (hP_svd : (P : Mat2ℂ) = (UP : Mat2ℂ) * sl2Diag ‖(P : Mat2ℂ)‖ * (VP : Mat2ℂ))
    (halign : ‖((star UB * UP : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 1 0‖ ≤ 3 / μ) :
    ∃ UP1 VP1 : Matrix.unitaryGroup (Fin 2) ℂ,
      ((A * P : SL2ℂ) : Mat2ℂ) =
        (UP1 : Mat2ℂ) * sl2Diag ‖((A * P : SL2ℂ) : Mat2ℂ)‖ * (VP1 : Mat2ℂ) ∧
      μ ≤ ‖((A * P : SL2ℂ) : Mat2ℂ)‖ ∧
      ‖((star UA * UP1 : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 1 0‖ ≤ 3 / μ ∧
      |Real.log ‖((A * P : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(P : Mat2ℂ)‖ -
        (Real.log ‖((A * B : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(B : Mat2ℂ)‖)| ≤
        16 / Real.sqrt μ := by
  have hμ_pos : 0 < μ := by linarith
  have hμ_1 : 1 ≤ μ := by linarith
  have hsq_ge : (100 : ℝ) ≤ Real.sqrt μ := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hμ
  have hsq_pos : 0 < Real.sqrt μ := by linarith
  have hsq_sq : (Real.sqrt μ) ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have ha_1 : 1 ≤ ‖(A : Mat2ℂ)‖ := by linarith
  have hb_1 : 1 ≤ ‖(B : Mat2ℂ)‖ := by linarith
  have hp_1 : 1 ≤ ‖(P : Mat2ℂ)‖ := by linarith
  have ha_pos : 0 < ‖(A : Mat2ℂ)‖ := by linarith
  have hb_pos : 0 < ‖(B : Mat2ℂ)‖ := by linarith
  have hp_pos : 0 < ‖(P : Mat2ℂ)‖ := by linarith
  let αm : ℝ := ‖((A * B : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(B : Mat2ℂ)‖)
  have hα_ge : (Real.sqrt μ)⁻¹ ≤ αm := by
    rw [le_div_iff₀ (mul_pos ha_pos hb_pos)]
    linarith [mul_assoc (Real.sqrt μ)⁻¹ ‖(A : Mat2ℂ)‖ ‖(B : Mat2ℂ)‖]
  have hα_pos : 0 < αm := lt_of_lt_of_le (inv_pos.mpr hsq_pos) hα_ge
  let W0 : Matrix.unitaryGroup (Fin 2) ℂ := VA * UB
  have hpair_norm :
      ‖((A * B : SL2ℂ) : Mat2ℂ)‖ =
        ‖sl2Diag ‖(A : Mat2ℂ)‖ * (W0 : Mat2ℂ) * sl2Diag ‖(B : Mat2ℂ)‖‖ := by
    have hAB_eq : ((A * B : SL2ℂ) : Mat2ℂ) =
        (UA : Mat2ℂ) * (sl2Diag ‖(A : Mat2ℂ)‖ * (W0 : Mat2ℂ) *
          sl2Diag ‖(B : Mat2ℂ)‖) * (VB : Mat2ℂ) := by
      calc ((A * B : SL2ℂ) : Mat2ℂ)
          = (A : Mat2ℂ) * (B : Mat2ℂ) := Matrix.SpecialLinearGroup.coe_mul A B
        _ = ((UA : Mat2ℂ) * sl2Diag ‖(A : Mat2ℂ)‖ * (VA : Mat2ℂ)) *
              ((UB : Mat2ℂ) * sl2Diag ‖(B : Mat2ℂ)‖ * (VB : Mat2ℂ)) := by
              rw [← hA_svd, ← hB_svd]
        _ = (UA : Mat2ℂ) * (sl2Diag ‖(A : Mat2ℂ)‖ * (W0 : Mat2ℂ) *
              sl2Diag ‖(B : Mat2ℂ)‖) * (VB : Mat2ℂ) := by
              simp only [W0, Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hAB_eq, l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]
  have hW0_approx : |αm - ‖(W0 : Mat2ℂ) 0 0‖| ≤ 3 / μ ^ 2 := by
    have h := two_matrix_norm_approx hb_1 ha_1 W0
    rw [← hpair_norm, mul_comm ‖(B : Mat2ℂ)‖ ‖(A : Mat2ℂ)‖] at h
    have h1 : 1 / ‖(B : Mat2ℂ)‖ ^ 2 ≤ 1 / μ ^ 2 := by gcongr
    have h2 : 1 / ‖(A : Mat2ℂ)‖ ^ 2 ≤ 1 / μ ^ 2 := by gcongr
    have h3 : 1 / (‖(B : Mat2ℂ)‖ ^ 2 * ‖(A : Mat2ℂ)‖ ^ 2) ≤ 1 / μ ^ 2 :=
      inv_sq_prod_le hμ_1 hB_ge hA_ge
    calc |αm - ‖(W0 : Mat2ℂ) 0 0‖|
        ≤ 1 / ‖(B : Mat2ℂ)‖ ^ 2 + 1 / ‖(A : Mat2ℂ)‖ ^ 2 +
            1 / (‖(B : Mat2ℂ)‖ ^ 2 * ‖(A : Mat2ℂ)‖ ^ 2) := h
      _ ≤ 1 / μ ^ 2 + 1 / μ ^ 2 + 1 / μ ^ 2 := by linarith
      _ = 3 / μ ^ 2 := by ring
  let W : Matrix.unitaryGroup (Fin 2) ℂ := VA * UP
  let D : Mat2ℂ := sl2Diag ‖(A : Mat2ℂ)‖ * (W : Mat2ℂ) * sl2Diag ‖(P : Mat2ℂ)‖
  have hAP_eq : ((A * P : SL2ℂ) : Mat2ℂ) = (UA : Mat2ℂ) * D * (VP : Mat2ℂ) := by
    calc ((A * P : SL2ℂ) : Mat2ℂ)
        = (A : Mat2ℂ) * (P : Mat2ℂ) := Matrix.SpecialLinearGroup.coe_mul A P
      _ = ((UA : Mat2ℂ) * sl2Diag ‖(A : Mat2ℂ)‖ * (VA : Mat2ℂ)) *
            ((UP : Mat2ℂ) * sl2Diag ‖(P : Mat2ℂ)‖ * (VP : Mat2ℂ)) := by
            rw [← hA_svd, ← hP_svd]
      _ = (UA : Mat2ℂ) * D * (VP : Mat2ℂ) := by
            simp only [D, W, Submonoid.coe_mul, Matrix.mul_assoc]
  have hAP_norm : ‖((A * P : SL2ℂ) : Mat2ℂ)‖ = ‖D‖ := by
    rw [hAP_eq, l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]
  have hWW0 : |‖(W : Mat2ℂ) 0 0‖ - ‖(W0 : Mat2ℂ) 0 0‖| ≤ 6 / μ := by
    have h := unitary_entry_diff_le VA UP UB
    calc |‖(W : Mat2ℂ) 0 0‖ - ‖(W0 : Mat2ℂ) 0 0‖|
        ≤ 2 * ‖((star UB * UP : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 1 0‖ := h
      _ ≤ 2 * (3 / μ) := by linarith
      _ = 6 / μ := by ring
  have h3mu : 3 / μ ^ 2 ≤ 1 / μ := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hμ_pos) hμ_pos]; nlinarith only [hμ]
  have hW_α : |‖(W : Mat2ℂ) 0 0‖ - αm| ≤ 7 / μ := by
    have htri : |‖(W : Mat2ℂ) 0 0‖ - αm| ≤
        |‖(W : Mat2ℂ) 0 0‖ - ‖(W0 : Mat2ℂ) 0 0‖| +
          |αm - ‖(W0 : Mat2ℂ) 0 0‖| := by
      rw [abs_sub_comm αm]; exact abs_sub_le _ _ _
    calc |‖(W : Mat2ℂ) 0 0‖ - αm| ≤ 6 / μ + 1 / μ := by linarith
      _ = 7 / μ := by ring
  have hW_ge : (93 / 100 : ℝ) * αm ≤ ‖(W : Mat2ℂ) 0 0‖ := by
    have h7 : 7 / μ ≤ (7 / 100 : ℝ) * (Real.sqrt μ)⁻¹ := by
      rw [div_le_iff₀ hμ_pos, mul_assoc]
      have hmul : (Real.sqrt μ)⁻¹ * μ = Real.sqrt μ := by
        calc (Real.sqrt μ)⁻¹ * μ = (Real.sqrt μ)⁻¹ * (Real.sqrt μ) ^ 2 := by rw [hsq_sq]
          _ = Real.sqrt μ := by field_simp
      rw [hmul]; linarith
    linarith [(abs_le.mp hW_α).1]
  have hW_pos : 0 < ‖(W : Mat2ℂ) 0 0‖ :=
    lt_of_lt_of_le (by positivity)
      (le_trans (mul_le_mul_of_nonneg_left hα_ge (by norm_num)) hW_ge)
  have hD_approx :
      |‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖) -
        ‖(W : Mat2ℂ) 0 0‖| ≤ 3 / μ ^ 2 := by
    have h := two_matrix_norm_approx hp_1 ha_1 W
    rw [← hAP_norm, mul_comm ‖(P : Mat2ℂ)‖ ‖(A : Mat2ℂ)‖] at h
    have h1 : 1 / ‖(P : Mat2ℂ)‖ ^ 2 ≤ 1 / μ ^ 2 := by gcongr
    have h2 : 1 / ‖(A : Mat2ℂ)‖ ^ 2 ≤ 1 / μ ^ 2 := by gcongr
    have h3 : 1 / (‖(P : Mat2ℂ)‖ ^ 2 * ‖(A : Mat2ℂ)‖ ^ 2) ≤ 1 / μ ^ 2 :=
      inv_sq_prod_le hμ_1 hP_ge hA_ge
    calc |‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖) -
            ‖(W : Mat2ℂ) 0 0‖|
        ≤ 1 / ‖(P : Mat2ℂ)‖ ^ 2 + 1 / ‖(A : Mat2ℂ)‖ ^ 2 +
            1 / (‖(P : Mat2ℂ)‖ ^ 2 * ‖(A : Mat2ℂ)‖ ^ 2) := h
      _ ≤ 1 / μ ^ 2 + 1 / μ ^ 2 + 1 / μ ^ 2 := by linarith
      _ = 3 / μ ^ 2 := by ring
  have hrat_α : |‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖) - αm| ≤
      8 / μ := by
    have htri := abs_sub_le
      (‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖))
      ‖(W : Mat2ℂ) 0 0‖ αm
    calc _ ≤ 1 / μ + 7 / μ := by linarith
      _ = 8 / μ := by ring
  let ratio : ℝ := ‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖ * αm)
  have hratio_err : |ratio - 1| ≤ 8 / Real.sqrt μ := by
    have heq : ratio - 1 =
        (‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖) - αm) / αm := by
      dsimp [ratio]; field_simp
    rw [heq, abs_div, abs_of_pos hα_pos]
    calc _ ≤ (8 / μ) / (Real.sqrt μ)⁻¹ := div_le_div₀ (by positivity) hrat_α
              (inv_pos.mpr hsq_pos) hα_ge
      _ = 8 / Real.sqrt μ := by
          rw [div_inv_eq_mul]
          calc 8 / μ * Real.sqrt μ = 8 / (Real.sqrt μ) ^ 2 * Real.sqrt μ := by rw [hsq_sq]
            _ = 8 / Real.sqrt μ := by field_simp
  have hratio_half : |ratio - 1| ≤ 1 / 2 :=
    hratio_err.trans (by rw [div_le_iff₀ hsq_pos]; linarith)
  have hAP_ge : μ ≤ ‖((A * P : SL2ℂ) : Mat2ℂ)‖ := by
    have hlo : 1 / 2 ≤ ratio := by linarith [(abs_le.mp hratio_half).1]
    have hden : 0 < ‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖ * αm := by positivity
    have hmul := (le_div_iff₀ hden).mp hlo
    have hprod : μ * Real.sqrt μ ≤ ‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖ * αm := by
      have h1 : μ * μ ≤ ‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖ :=
        mul_le_mul hA_ge hP_ge hμ_pos.le ha_pos.le
      have h2 :
          (μ * μ) * (Real.sqrt μ)⁻¹ ≤ (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖) * αm :=
        mul_le_mul h1 hα_ge (inv_nonneg.mpr hsq_pos.le) (by positivity)
      have h3 : (μ * μ) * (Real.sqrt μ)⁻¹ = μ * Real.sqrt μ := by
        calc (μ * μ) * (Real.sqrt μ)⁻¹
            = μ * ((Real.sqrt μ) ^ 2 * (Real.sqrt μ)⁻¹) := by rw [hsq_sq]; ring
          _ = μ * Real.sqrt μ := by field_simp
      linarith
    have hhalf : μ ≤ (1 / 2 : ℝ) * (μ * Real.sqrt μ) := by
      nlinarith only [hsq_ge, hμ_pos]
    linarith
  obtain ⟨UP1, VP1, hAP_svd⟩ := exists_sl2_svd (A * P)
  let U' : Matrix.unitaryGroup (Fin 2) ℂ := star UA * UP1
  let V' : Matrix.unitaryGroup (Fin 2) ℂ := VP1 * star VP
  have hD_sv :
      D = (U' : Mat2ℂ) * sl2Diag ‖((A * P : SL2ℂ) : Mat2ℂ)‖ * (V' : Mat2ℂ) := by
    have hU_inv : ((star UA : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * (UA : Mat2ℂ) = 1 :=
      Unitary.star_mul_self_of_mem UA.2
    have hV_inv : (VP : Mat2ℂ) * ((star VP : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) = 1 :=
      Unitary.mul_star_self_of_mem VP.2
    have heq := congrArg (fun X : Mat2ℂ ↦
      ((star UA : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * X *
      ((star VP : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ)) (hAP_eq.symm.trans hAP_svd)
    have hlhs : ((star UA : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) *
        ((UA : Mat2ℂ) * D * (VP : Mat2ℂ)) *
        ((star VP : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) = D := by
      calc _ = (((star UA : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * (UA : Mat2ℂ)) * D *
            ((VP : Mat2ℂ) * ((star VP : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ)) := by
              simp only [Matrix.mul_assoc]
        _ = D := by rw [hU_inv, hV_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at heq
    simpa only [U', V', sl2Diag, Submonoid.coe_mul, Matrix.mul_assoc] using heq
  have halign1 : ‖(U' : Mat2ℂ) 1 0‖ ≤ 3 / μ := by
    have h1 := svd_left_vector_alignment hp_1 ha_1 W U' V' hW_pos hD_sv hAP_norm
    have hden_ge :
        (8 / 10 : ℝ) * μ ≤ ‖(A : Mat2ℂ)‖ ^ 2 * ‖(W : Mat2ℂ) 0 0‖ ^ 2 := by
      have hW_lo : (93 / 100 : ℝ) * (Real.sqrt μ)⁻¹ ≤ ‖(W : Mat2ℂ) 0 0‖ :=
        le_trans (mul_le_mul_of_nonneg_left hα_ge (by norm_num)) hW_ge
      have hWsq : (86 / 100 : ℝ) * μ⁻¹ ≤ ‖(W : Mat2ℂ) 0 0‖ ^ 2 := by
        have hsq1 : ((93 / 100 : ℝ) * (Real.sqrt μ)⁻¹) ^ 2 ≤ ‖(W : Mat2ℂ) 0 0‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hW_lo 2
        have hsq2 :
            ((93 / 100 : ℝ) * (Real.sqrt μ)⁻¹) ^ 2 = (93 / 100 : ℝ) ^ 2 * μ⁻¹ := by
          rw [mul_pow, inv_pow, hsq_sq]
        have hμinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ_pos.le
        nlinarith only [hsq1, hsq2, hμinv]
      have hAsq : μ ^ 2 ≤ ‖(A : Mat2ℂ)‖ ^ 2 := pow_le_pow_left₀ hμ_pos.le hA_ge 2
      calc (8 / 10 : ℝ) * μ ≤ (86 / 100 : ℝ) * μ := by linarith
        _ = μ ^ 2 * ((86 / 100 : ℝ) * μ⁻¹) := by field_simp
        _ ≤ ‖(A : Mat2ℂ)‖ ^ 2 * ‖(W : Mat2ℂ) 0 0‖ ^ 2 :=
            mul_le_mul hAsq hWsq (by positivity) (by positivity)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hμ_pos]
    linarith [hden_ge]
  have hstep_log :
      |Real.log ‖((A * P : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(P : Mat2ℂ)‖ -
        (Real.log ‖((A * B : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(B : Mat2ℂ)‖)| ≤
        16 / Real.sqrt μ := by
    have hAB_pos : 0 < ‖((A * B : SL2ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le (by positivity) hAB_angle
    have hAP_pos : 0 < ‖((A * P : SL2ℂ) : Mat2ℂ)‖ := by linarith
    have hlog_eq :
        Real.log ‖((A * P : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(P : Mat2ℂ)‖ -
          (Real.log ‖((A * B : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(B : Mat2ℂ)‖) =
        Real.log ratio := by
      have hprod_eq : ‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖ * αm =
          ‖(P : Mat2ℂ)‖ * ‖((A * B : SL2ℂ) : Mat2ℂ)‖ / ‖(B : Mat2ℂ)‖ := by
        dsimp [αm]; field_simp
      rw [show ratio = ‖((A * P : SL2ℂ) : Mat2ℂ)‖ / (‖(A : Mat2ℂ)‖ * ‖(P : Mat2ℂ)‖ * αm) from rfl,
        hprod_eq, Real.log_div hAP_pos.ne' (by positivity),
        Real.log_div (by positivity) hb_pos.ne',
        Real.log_mul hp_pos.ne' hAB_pos.ne']
      ring
    rw [hlog_eq]
    calc |Real.log ratio|
        ≤ 2 * |ratio - 1| := abs_log_le_two_mul_abs_sub_one hratio_half
      _ ≤ 2 * (8 / Real.sqrt μ) := by linarith
      _ = 16 / Real.sqrt μ := by ring
  exact ⟨UP1, VP1, hAP_svd, hAP_ge, halign1, hstep_log⟩

/-- Forward matrix product `M_{m-1} * ... * M_0` in $\mathrm{SL}(2, \mathbb{C})$. -/
@[expose] def sl2ChainProd (M : ℕ → SL2ℂ) : ℕ → SL2ℂ
  | 0 => 1
  | m + 1 => M m * sl2ChainProd M m

@[simp] lemma sl2ChainProd_zero (M : ℕ → SL2ℂ) : sl2ChainProd M 0 = 1 := rfl

@[simp] lemma sl2ChainProd_succ (M : ℕ → SL2ℂ) (m : ℕ) :
    sl2ChainProd M (m + 1) = M m * sl2ChainProd M m := rfl

lemma sl2ChainProd_one (M : ℕ → SL2ℂ) : sl2ChainProd M 1 = M 0 := mul_one (M 0)

/-- **Avalanche Principle** (Goldstein–Schlag 2001): for
$M_0, \dots, M_{k-1} \in \mathrm{SL}(2, \mathbb{C})$ with $k \ge 2$,
$\|M_j\| \ge \mu \ge 10^4$, and $\|M_{j+1} M_j\| \ge \mu^{-1/2} \|M_{j+1}\| \|M_j\|$,
$$\left|\log \|M_{k-1} \cdots M_0\| + \sum_{j=1}^{k-2} \log \|M_j\|
    - \sum_{j=0}^{k-2} \log \|M_{j+1} M_j\|\right| \le \frac{16 k}{\sqrt{\mu}}.$$ -/
theorem avalanche_principle {M : ℕ → SL2ℂ} {k : ℕ} {μ : ℝ}
    (hk : 2 ≤ k) (hμ : (10000 : ℝ) ≤ μ)
    (hnorm : ∀ j < k, μ ≤ ‖(M j : Mat2ℂ)‖)
    (hangle : ∀ j, j + 1 < k →
      (Real.sqrt μ)⁻¹ * ‖(M (j + 1) : Mat2ℂ)‖ * ‖(M j : Mat2ℂ)‖ ≤
        ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖) :
    |Real.log ‖(sl2ChainProd M k : Mat2ℂ)‖ +
      (∑ j ∈ Finset.Ico 1 (k - 1), Real.log ‖(M j : Mat2ℂ)‖) -
      (∑ j ∈ Finset.range (k - 1), Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖)| ≤
      16 * (k : ℝ) / Real.sqrt μ := by
  classical
  have hμ_pos : 0 < μ := by linarith
  choose U V hSVD using fun j : ℕ ↦ exists_sl2_svd (M j)
  suffices hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ Up Vp : Matrix.unitaryGroup (Fin 2) ℂ,
        (sl2ChainProd M m : Mat2ℂ) =
          (Up : Mat2ℂ) * sl2Diag ‖(sl2ChainProd M m : Mat2ℂ)‖ * (Vp : Mat2ℂ) ∧
        μ ≤ ‖(sl2ChainProd M m : Mat2ℂ)‖ ∧
        ‖((star (U (m - 1)) * Up : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) 1 0‖ ≤
          3 / μ ∧
        (2 ≤ m →
          |Real.log ‖(sl2ChainProd M m : Mat2ℂ)‖ +
            (∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(M j : Mat2ℂ)‖) -
            (∑ j ∈ Finset.range (m - 1),
              Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖)| ≤
            16 * ((m - 1 : ℕ) : ℝ) / Real.sqrt μ) by
    obtain ⟨_, _, _, _, _, hlog⟩ := hind k (by omega) le_rfl
    refine (hlog hk).trans ?_
    gcongr
    exact_mod_cast Nat.sub_le k 1
  intro m hm1 hmk
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)) with
      rfl | hm_pos
    · refine ⟨U 0, V 0, ?_, ?_, ?_, fun h2 ↦ by omega⟩
      · simpa [sl2ChainProd_one, sl2Diag] using hSVD 0
      · simpa [sl2ChainProd_one] using hnorm 0 (by omega)
      · have hstar : ((star (U 0) * U 0 : Matrix.unitaryGroup (Fin 2) ℂ) : Mat2ℂ) = 1 := by
          rw [Unitary.star_mul_self]; rfl
        rw [hstar]
        simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), norm_zero]
        positivity
    · obtain ⟨Up, Vp, hPm_svd, hPm_ge, halign, hlog_m⟩ := ih hm_pos (by omega)
      have hAB : (Real.sqrt μ)⁻¹ * ‖(M m : Mat2ℂ)‖ * ‖(M (m - 1) : Mat2ℂ)‖ ≤
          ‖((M m * M (m - 1) : SL2ℂ) : Mat2ℂ)‖ := by
        have h := hangle (m - 1) (by omega)
        rwa [Nat.sub_add_cancel hm_pos] at h
      obtain ⟨Up1, Vp1, hPm1_svd, hpm1_ge, halign1, hstep_log⟩ :=
        avalanche_step hμ (hnorm m (by omega)) (hnorm (m - 1) (by omega)) hPm_ge hAB
          (hSVD m) (hSVD (m - 1)) hPm_svd halign
      refine ⟨Up1, Vp1, hPm1_svd, hpm1_ge, ?_, fun _ ↦ ?_⟩
      · simpa [Nat.add_sub_cancel] using halign1
      · rw [Nat.add_sub_cancel]
        by_cases hm1' : m = 1
        · subst hm1'
          simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.range_one,
            Finset.sum_singleton, Nat.cast_one, mul_one, zero_add]
          rw [show sl2ChainProd M 2 = M 1 * M 0 from by
            rw [sl2ChainProd_succ, sl2ChainProd_one], sub_self, abs_zero]
          positivity
        · have hlog_m' := hlog_m (by omega)
          have hsum_range : (∑ j ∈ Finset.range m,
              Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖) =
              (∑ j ∈ Finset.range (m - 1),
                Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖) +
              Real.log ‖((M m * M (m - 1) : SL2ℂ) : Mat2ℂ)‖ := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
              Nat.sub_add_cancel hm_pos]
          have hsum_Ico : (∑ j ∈ Finset.Ico 1 m, Real.log ‖(M j : Mat2ℂ)‖) =
              (∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(M j : Mat2ℂ)‖) +
              Real.log ‖(M (m - 1) : Mat2ℂ)‖ := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          have hcast_m : ((m : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            push_cast; ring
          rw [hsum_range, hsum_Ico, sl2ChainProd_succ]
          have hdecomp :
              Real.log ‖((M m * sl2ChainProd M m : SL2ℂ) : Mat2ℂ)‖ +
                ((∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(M j : Mat2ℂ)‖) +
                  Real.log ‖(M (m - 1) : Mat2ℂ)‖) -
                ((∑ j ∈ Finset.range (m - 1),
                  Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖) +
                  Real.log ‖((M m * M (m - 1) : SL2ℂ) : Mat2ℂ)‖) =
              (Real.log ‖(sl2ChainProd M m : Mat2ℂ)‖ +
                (∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(M j : Mat2ℂ)‖) -
                (∑ j ∈ Finset.range (m - 1),
                  Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖)) +
              (Real.log ‖((M m * sl2ChainProd M m : SL2ℂ) : Mat2ℂ)‖ -
                Real.log ‖(sl2ChainProd M m : Mat2ℂ)‖ -
                (Real.log ‖((M m * M (m - 1) : SL2ℂ) : Mat2ℂ)‖ -
                  Real.log ‖(M (m - 1) : Mat2ℂ)‖)) := by ring
          rw [hdecomp]
          calc _ ≤ |Real.log ‖(sl2ChainProd M m : Mat2ℂ)‖ +
                  (∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(M j : Mat2ℂ)‖) -
                  (∑ j ∈ Finset.range (m - 1),
                    Real.log ‖((M (j + 1) * M j : SL2ℂ) : Mat2ℂ)‖)| +
                |Real.log ‖((M m * sl2ChainProd M m : SL2ℂ) : Mat2ℂ)‖ -
                  Real.log ‖(sl2ChainProd M m : Mat2ℂ)‖ -
                  (Real.log ‖((M m * M (m - 1) : SL2ℂ) : Mat2ℂ)‖ -
                    Real.log ‖(M (m - 1) : Mat2ℂ)‖)| := abs_add_le _ _
            _ ≤ 16 * ((m - 1 : ℕ) : ℝ) / Real.sqrt μ + 16 / Real.sqrt μ :=
                add_le_add hlog_m' hstep_log
            _ = 16 * ((m : ℕ) : ℝ) / Real.sqrt μ := by rw [hcast_m]; ring

end Avalanche

end Dynamics
