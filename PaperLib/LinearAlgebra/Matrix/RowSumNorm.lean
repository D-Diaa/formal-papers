module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Basic.Real.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Matrix Infinity Row-Sum Norm and Determinant-Constrained Minimization

This module defines the $\ell^\infty$ induced row-sum norm
$\|A\|_\infty = \max_i \sum_j |A_{i,j}|$ for finite real matrices `A : Matrix ι κ ℝ`, proves its
fundamental algebraic and operator-norm inequalities, bounds determinants by powers of the row-sum
norm, and establishes a sharp lower bound and global minimizer for
$\|M^{-\mathsf{T}} N^{-1}\|_\infty$ over nonsingular integer matrices $N$ of fixed determinant
magnitude $|\det N| = l > 0$.

For any nonsingular real matrix $M \in \mathrm{GL}_n(\mathbb{R})$ and any integer matrix
$N \in M_n(\mathbb{Z})$ with $|\det N| = l > 0$, applying $|\det W| \le \|W\|_\infty^n$ to
$W = M^{-\mathsf{T}} N^{-1}$ yields
\[
  \|M^{-\mathsf{T}} N^{-1}\|_\infty \ge (l \, |\det M|)^{-1/n}.
\]
Whenever $N = \alpha \, M^{\mathsf{T}}.\mathrm{adjugate}$ is integral for a nonzero real scalar
$\alpha$, $M^{-\mathsf{T}} N^{-1} = (\alpha \det M)^{-1} I_n$ has $\ell^\infty$ row-sum norm
$(|\alpha| \, |\det M|)^{-1} = (l \, |\det M|)^{-1/n}$, attaining the global lower bound.

## Main declarations

* `Matrix.linftyRowNorm`: the $\ell^\infty$ row-sum norm $\max_i \sum_j |A_{i,j}|$.
* `Matrix.linftyRowNorm_def`, `Matrix.linftyRowNorm_nonneg`, `Matrix.sum_abs_le_linftyRowNorm`,
  `Matrix.linftyRowNorm_le_iff`, `Matrix.linftyRowNorm_smul`, `Matrix.linftyRowNorm_one`,
  `Matrix.linftyRowNorm_fin_two`, `Matrix.linftyRowNorm_mulVec_le`: core properties of
  `Matrix.linftyRowNorm`.
* `Matrix.abs_det_le_linftyRowNorm_pow`, `Matrix.abs_det_le_linftyRowNorm_sq_fin_two`:
  determinant upper bounds $|\det W| \le \|W\|_\infty^{\mathrm{card}(\iota)}$ and the $2 \times 2$
  specialization.
* `Matrix.inv_transpose_mul_inv_linftyRowNorm_ge`,
  `Matrix.inv_transpose_mul_inv_linftyRowNorm_ge_fin_two`: sharp lower bounds on
  $\|M^{-\mathsf{T}} N^{-1}\|_\infty$ for $|\det N| = l > 0$.
* `Matrix.adjugate_transpose_smul_attains_linftyRowNorm_min`,
  `Matrix.adjugate_transpose_smul_attains_linftyRowNorm_min_fin_two`: optimality of scalar
  multiples of $M^{\mathsf{T}}.\mathrm{adjugate}$.
-/

public section

open scoped NNReal

namespace Matrix

section Basic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The $\ell^\infty$ row-sum norm $\|A\|_\infty = \max_i \sum_j |A_{i,j}|$ of a finite real
matrix (equal to `0` when the row index type is empty). -/
@[expose] def linftyRowNorm (A : Matrix ι κ ℝ) : ℝ :=
  (((Finset.univ : Finset ι).sup fun i ↦ ∑ j : κ, ‖A i j‖₊ : ℝ≥0) : ℝ)

/-- Unfolding equation for `Matrix.linftyRowNorm`. -/
theorem linftyRowNorm_def (A : Matrix ι κ ℝ) :
    A.linftyRowNorm = (((Finset.univ : Finset ι).sup fun i ↦ ∑ j : κ, ‖A i j‖₊ : ℝ≥0) : ℝ) :=
  rfl

/-- The $\ell^\infty$ row-sum norm is nonnegative. -/
theorem linftyRowNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ A.linftyRowNorm :=
  NNReal.coe_nonneg _

/-- Each row $\ell^1$ norm $\sum_j |A_{i,j}|$ is bounded above by `A.linftyRowNorm`. -/
theorem sum_abs_le_linftyRowNorm (A : Matrix ι κ ℝ) (i : ι) :
    ∑ j : κ, |A i j| ≤ A.linftyRowNorm := by
  have h : (∑ j : κ, ‖A i j‖₊) ≤
      (Finset.univ : Finset ι).sup fun i' ↦ ∑ j : κ, ‖A i' j‖₊ :=
    Finset.le_sup (f := fun i' : ι ↦ ∑ j : κ, ‖A i' j‖₊) (Finset.mem_univ i)
  have hcoe : (((∑ j : κ, ‖A i j‖₊ : ℝ≥0) : ℝ)) ≤ A.linftyRowNorm :=
    NNReal.coe_le_coe.mpr h
  simpa [NNReal.coe_sum, coe_nnNorm] using hcoe

/-- For a matrix with nonempty row index set, `A.linftyRowNorm ≤ c` holds if and only if every
row $\ell^1$ norm $\sum_j |A_{i,j}|$ is at most `c`. -/
theorem linftyRowNorm_le_iff [Nonempty ι] (A : Matrix ι κ ℝ) {c : ℝ} :
    A.linftyRowNorm ≤ c ↔ ∀ i : ι, ∑ j : κ, |A i j| ≤ c := by
  refine ⟨fun h i ↦ (sum_abs_le_linftyRowNorm A i).trans h, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc : 0 ≤ c :=
    (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i₀ j)).trans (h i₀)
  lift c to ℝ≥0 using hc
  rw [linftyRowNorm, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe]
  simpa [NNReal.coe_sum, coe_nnNorm] using h i

/-- Scalar multiplication scales `Matrix.linftyRowNorm` by `|c|`. -/
theorem linftyRowNorm_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    (c • A).linftyRowNorm = |c| * A.linftyRowNorm := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [linftyRowNorm]
  · apply le_antisymm
    · rw [linftyRowNorm_le_iff]
      intro i
      have hrow : ∑ j : κ, |(c • A) i j| = |c| * ∑ j : κ, |A i j| := by
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
      rw [hrow]
      exact mul_le_mul_of_nonneg_left (sum_abs_le_linftyRowNorm A i) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp [linftyRowNorm_nonneg]
      · have hle : A.linftyRowNorm ≤ |c|⁻¹ * (c • A).linftyRowNorm := by
          rw [linftyRowNorm_le_iff]
          intro i
          have hrow : ∑ j : κ, |A i j| = |c|⁻¹ * ∑ j : κ, |(c • A) i j| := by
            have h1 : ∑ j : κ, |(c • A) i j| = |c| * ∑ j : κ, |A i j| := by
              simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
            rw [h1, inv_mul_cancel_left₀ (abs_ne_zero.mpr hc)]
          rw [hrow]
          exact mul_le_mul_of_nonneg_left (sum_abs_le_linftyRowNorm (c • A) i)
            (inv_nonneg.mpr (abs_nonneg c))
        calc
          |c| * A.linftyRowNorm ≤ |c| * (|c|⁻¹ * (c • A).linftyRowNorm) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg c)
          _ = (c • A).linftyRowNorm := mul_inv_cancel_left₀ (abs_ne_zero.mpr hc) _

/-- The $\ell^\infty$ row-sum norm of a nonempty identity matrix is `1`. -/
theorem linftyRowNorm_one [DecidableEq ι] [Nonempty ι] :
    (1 : Matrix ι ι ℝ).linftyRowNorm = 1 := by
  apply le_antisymm
  · rw [linftyRowNorm_le_iff]
    intro i
    simp [Matrix.one_apply, apply_ite abs]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    calc
      (1 : ℝ) = ∑ j : ι, |(1 : Matrix ι ι ℝ) i₀ j| := by
        simp [Matrix.one_apply, apply_ite abs]
      _ ≤ (1 : Matrix ι ι ℝ).linftyRowNorm := sum_abs_le_linftyRowNorm 1 i₀

/-- Explicit formula for `Matrix.linftyRowNorm` on $2 \times 2$ real matrices. -/
theorem linftyRowNorm_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.linftyRowNorm = max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|) := by
  apply le_antisymm
  · rw [linftyRowNorm_le_iff]
    intro i
    fin_cases i
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
  · refine max_le ?_ ?_
    · simpa [Fin.sum_univ_two] using sum_abs_le_linftyRowNorm A 0
    · simpa [Fin.sum_univ_two] using sum_abs_le_linftyRowNorm A 1

/-- Submultiplicativity of `Matrix.linftyRowNorm` with respect to the $\ell^\infty$ vector
norm on `κ → ℝ`. -/
theorem linftyRowNorm_mulVec_le (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    ‖A *ᵥ x‖ ≤ A.linftyRowNorm * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (linftyRowNorm_nonneg A) (norm_nonneg x))]
  intro i
  calc
    ‖(A *ᵥ x) i‖ = |∑ j : κ, A i j * x j| := by simp [mulVec, dotProduct]
    _ ≤ ∑ j : κ, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : κ, |A i j| * |x j| := by simp [abs_mul]
    _ ≤ ∑ j : κ, |A i j| * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j : κ, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ A.linftyRowNorm * ‖x‖ :=
      mul_le_mul_of_nonneg_right (sum_abs_le_linftyRowNorm A i) (norm_nonneg x)

end Basic

section DeterminantBound

/-- Determinant upper bound $|\det W| \le \|W\|_\infty^{\mathrm{card}(\iota)}$ via the row-sum
form of Hadamard's determinant inequality. -/
theorem abs_det_le_linftyRowNorm_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) :
    |W.det| ≤ W.linftyRowNorm ^ Fintype.card ι := by
  calc
    |W.det| ≤ ∏ i : ι, ∑ j : ι, |W i j| := abs_det_le_prod_sum_abs W
    _ ≤ ∏ _i : ι, W.linftyRowNorm := by
      gcongr
      · exact fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (W i j)
      · exact sum_abs_le_linftyRowNorm W _
    _ = W.linftyRowNorm ^ Fintype.card ι := by simp

/-- Determinant upper bound $|\det W| \le \|W\|_\infty^2$ for $2 \times 2$ real matrices. -/
theorem abs_det_le_linftyRowNorm_sq_fin_two (W : Matrix (Fin 2) (Fin 2) ℝ) :
    |W.det| ≤ W.linftyRowNorm ^ 2 := by
  simpa using abs_det_le_linftyRowNorm_pow W

end DeterminantBound

section Minimization

private lemma det_intCast_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℤ} {l : ℕ} (hl : 0 < l) (hN : N.det.natAbs = l) :
    (N.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have hdet_map : (N.map (Int.castRingHom ℝ)).det = (N.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det N).symm
  rw [hdet_map]
  have hne_int : N.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hN
    omega
  exact Int.cast_ne_zero.mpr hne_int

private lemma abs_det_intCast_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℤ} {l : ℕ} (hN : N.det.natAbs = l) :
    |(N.map (Int.castRingHom ℝ)).det| = (l : ℝ) := by
  have hdet_map : (N.map (Int.castRingHom ℝ)).det = (N.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det N).symm
  rw [hdet_map, ← Int.cast_abs, Int.abs_eq_natAbs, hN, Int.cast_natCast]

private lemma inv_eq_inv_smul_transpose_of_eq_smul_adjugate_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) {α : ℝ} (hα : α ≠ 0)
    {B : Matrix ι ι ℝ} (hB : B = α • Mᵀ.adjugate) :
    B⁻¹ = (α * M.det)⁻¹ • Mᵀ := by
  have hmul : B * ((α * M.det)⁻¹ • Mᵀ) = 1 := by
    calc
      B * ((α * M.det)⁻¹ • Mᵀ)
          = (α • Mᵀ.adjugate) * ((α * M.det)⁻¹ • Mᵀ) := by rw [hB]
      _ = (α * (α * M.det)⁻¹) • (Mᵀ.adjugate * Mᵀ) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (α * (α * M.det)⁻¹) • (Mᵀ.det • (1 : Matrix ι ι ℝ)) := by rw [adjugate_mul]
      _ = ((α * (α * M.det)⁻¹) * M.det) • (1 : Matrix ι ι ℝ) := by
          rw [det_transpose, smul_smul]
      _ = 1 := by
          have hc : (α * (α * M.det)⁻¹) * M.det = 1 := by
            field_simp [hα, hM]
          rw [hc, one_smul]
  exact inv_eq_right_inv hmul

/-- Sharp lower bound on $\|M^{-\mathsf{T}} N^{-1}\|_\infty$ for a nonsingular real matrix $M$
and an integer matrix $N$ with $|\det N| = l > 0$. -/
theorem inv_transpose_mul_inv_linftyRowNorm_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {N : Matrix ι ι ℤ} {l : ℕ} (hl : 0 < l) (hN : N.det.natAbs = l) :
    ((l : ℝ) * |M.det|)⁻¹ ^ ((Fintype.card ι : ℝ)⁻¹) ≤
      (M⁻¹ᵀ * (N.map (Int.castRingHom ℝ))⁻¹).linftyRowNorm := by
  set NR : Matrix ι ι ℝ := N.map (Int.castRingHom ℝ)
  set W : Matrix ι ι ℝ := M⁻¹ᵀ * NR⁻¹
  have hNR_det : NR.det ≠ 0 := det_intCast_ne_zero hl hN
  have hNR_abs : |NR.det| = (l : ℝ) := abs_det_intCast_eq hN
  have hM_inv_det : M⁻¹.det = M.det⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← det_mul, mul_nonsing_inv _ (Ne.isUnit hM), det_one]
  have hNR_inv_det : NR⁻¹.det = NR.det⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← det_mul, mul_nonsing_inv _ (Ne.isUnit hNR_det), det_one]
  have hW_det : |W.det| = ((l : ℝ) * |M.det|)⁻¹ := by
    have h1 : W.det = M.det⁻¹ * NR.det⁻¹ := by
      rw [det_mul, det_transpose, hM_inv_det, hNR_inv_det]
    rw [h1, abs_mul, abs_inv, abs_inv, hNR_abs, mul_comm, mul_inv]
  have hpow : ((l : ℝ) * |M.det|)⁻¹ ≤ W.linftyRowNorm ^ Fintype.card ι := by
    rw [← hW_det]
    exact abs_det_le_linftyRowNorm_pow W
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg l) (abs_nonneg _)))
    hpow (inv_nonneg.mpr hn_pos.le)
  calc
    ((l : ℝ) * |M.det|)⁻¹ ^ ((Fintype.card ι : ℝ)⁻¹)
        ≤ (W.linftyRowNorm ^ Fintype.card ι) ^ ((Fintype.card ι : ℝ)⁻¹) := hrpow
    _ = W.linftyRowNorm ^ ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (linftyRowNorm_nonneg W)]
    _ = W.linftyRowNorm := by rw [mul_inv_cancel₀ hn_ne, Real.rpow_one]

/-- Specialization of `Matrix.inv_transpose_mul_inv_linftyRowNorm_ge` to $2 \times 2$
matrices. -/
theorem inv_transpose_mul_inv_linftyRowNorm_ge_fin_two
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0)
    {N : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ} (hl : 0 < l) (hN : N.det.natAbs = l) :
    1 / Real.sqrt ((l : ℝ) * |M.det|) ≤
      (M⁻¹ᵀ * (N.map (Int.castRingHom ℝ))⁻¹).linftyRowNorm := by
  have h := inv_transpose_mul_inv_linftyRowNorm_ge hM hl hN
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hcard, Real.inv_rpow (mul_nonneg (Nat.cast_nonneg l) (abs_nonneg M.det))] at h
  rw [one_div, Real.sqrt_eq_rpow]
  simpa [one_div] using h

/-- Global optimality of $N = \alpha \, M^{\mathsf{T}}.\mathrm{adjugate}$: whenever such a
matrix is integral, it has $|\det N| = l$ and attains equality in
`Matrix.inv_transpose_mul_inv_linftyRowNorm_ge`. -/
theorem adjugate_transpose_smul_attains_linftyRowNorm_min
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {α : ℝ} (hα : α ≠ 0)
    {N : Matrix ι ι ℤ} (hN_eq : N.map (Int.castRingHom ℝ) = α • Mᵀ.adjugate)
    {l : ℕ} (hl_eq : (l : ℝ) = |α| ^ Fintype.card ι * |M.det| ^ (Fintype.card ι - 1)) :
    N.det.natAbs = l ∧
      (M⁻¹ᵀ * (N.map (Int.castRingHom ℝ))⁻¹).linftyRowNorm = 1 / (|α| * |M.det|) ∧
      (M⁻¹ᵀ * (N.map (Int.castRingHom ℝ))⁻¹).linftyRowNorm =
        ((l : ℝ) * |M.det|)⁻¹ ^ ((Fintype.card ι : ℝ)⁻¹) := by
  set NR : Matrix ι ι ℝ := N.map (Int.castRingHom ℝ)
  have hdet_NR : NR.det = α ^ Fintype.card ι * M.det ^ (Fintype.card ι - 1) := by
    rw [hN_eq, det_smul, det_adjugate, det_transpose]
  have habs_NR : |NR.det| = (l : ℝ) := by
    rw [hdet_NR, abs_mul, abs_pow, abs_pow, hl_eq]
  have hdet_map : NR.det = (N.det : ℝ) := ((Int.castRingHom ℝ).map_det N).symm
  have hnatAbs : N.det.natAbs = l := by
    apply Nat.cast_injective (R := ℝ)
    rw [← habs_NR, hdet_map, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hNR_inv : NR⁻¹ = (α * M.det)⁻¹ • Mᵀ :=
    inv_eq_inv_smul_transpose_of_eq_smul_adjugate_transpose hM hα hN_eq
  have hMT_det : Mᵀ.det ≠ 0 := by rwa [det_transpose]
  have hprod : M⁻¹ᵀ * NR⁻¹ = (α * M.det)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [hNR_inv, mul_smul_comm, transpose_nonsing_inv, nonsing_inv_mul _ (Ne.isUnit hMT_det)]
  have hnorm1 : (M⁻¹ᵀ * NR⁻¹).linftyRowNorm = 1 / (|α| * |M.det|) := by
    rw [hprod, linftyRowNorm_smul, linftyRowNorm_one, mul_one, abs_inv, abs_mul, one_div]
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hcard_sub : Fintype.card ι - 1 + 1 = Fintype.card ι :=
    Nat.sub_add_cancel Fintype.card_pos
  have hlM : (l : ℝ) * |M.det| = (|α| * |M.det|) ^ Fintype.card ι := by
    calc
      (l : ℝ) * |M.det|
          = |α| ^ Fintype.card ι * (|M.det| ^ (Fintype.card ι - 1) * |M.det|) := by
              rw [hl_eq, mul_assoc]
      _ = |α| ^ Fintype.card ι * |M.det| ^ (Fintype.card ι - 1 + 1) := by
          rw [pow_succ]
      _ = |α| ^ Fintype.card ι * |M.det| ^ Fintype.card ι := by rw [hcard_sub]
      _ = (|α| * |M.det|) ^ Fintype.card ι := (mul_pow _ _ _).symm
  have hnorm2 :
      (M⁻¹ᵀ * NR⁻¹).linftyRowNorm = ((l : ℝ) * |M.det|)⁻¹ ^ ((Fintype.card ι : ℝ)⁻¹) := by
    rw [hnorm1, hlM, ← inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (inv_nonneg.mpr (mul_nonneg (abs_nonneg α) (abs_nonneg M.det))),
      mul_inv_cancel₀ hn_ne, Real.rpow_one, one_div]
  exact ⟨hnatAbs, hnorm1, hnorm2⟩

/-- Specialization of `Matrix.adjugate_transpose_smul_attains_linftyRowNorm_min` to $2 \times 2$
matrices. -/
theorem adjugate_transpose_smul_attains_linftyRowNorm_min_fin_two
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0)
    {α : ℝ} {N : Matrix (Fin 2) (Fin 2) ℤ}
    (hN_eq : N.map (Int.castRingHom ℝ) = α • Mᵀ.adjugate)
    {l : ℕ} (hl : 0 < l) (hl_eq : (l : ℝ) = α ^ 2 * |M.det|) :
    N.det.natAbs = l ∧
      (M⁻¹ᵀ * (N.map (Int.castRingHom ℝ))⁻¹).linftyRowNorm = 1 / (|α| * |M.det|) ∧
      (M⁻¹ᵀ * (N.map (Int.castRingHom ℝ))⁻¹).linftyRowNorm = 1 / Real.sqrt ((l : ℝ) * |M.det|) := by
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), zero_mul] at hl_eq
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    linarith
  have hl_eq' : (l : ℝ) = |α| ^ Fintype.card (Fin 2) * |M.det| ^ (Fintype.card (Fin 2) - 1) := by
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [hcard]
    simpa [sq_abs] using hl_eq
  obtain ⟨h1, h2, h3⟩ :=
    adjugate_transpose_smul_attains_linftyRowNorm_min hM hα hN_eq hl_eq'
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hcard, Real.inv_rpow (mul_nonneg (Nat.cast_nonneg l) (abs_nonneg M.det))] at h3
  rw [one_div] at h2
  rw [one_div, Real.sqrt_eq_rpow]
  simpa [one_div] using And.intro h1 (And.intro h2 h3)

end Minimization

end Matrix
