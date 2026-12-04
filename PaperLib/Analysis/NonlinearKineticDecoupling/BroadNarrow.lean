module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MultiscaleStep
public import PaperLib.Analysis.NonlinearKineticDecoupling.SlabDecoupling

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Bourgain–Demeter Broad–Narrow Decoupling Step

This module proves the Bourgain–Demeter broad–narrow reduction (`broadNarrow_decoupling_step`),
combining:
- A robust simplex-vs-hyperplane dichotomy (`robust_simplex_or_slab`): any nonempty finite set of
  caps in `[-1, 1]^{d-1}` either lies in a `O_d(K⁻¹)`-slab around a hyperplane or contains `d`
  caps whose `K⁻¹`-neighborhoods are uniformly `ν(d, K)`-transverse on the paraboloid;
- Narrow case: zero-weight-loss `localWeightedSlabDecoupling` + parabolic rescaling at scale `K⁻¹`;
- Broad case: `multilinear_multiscale_bound` from `MultiscaleStep` at scale `r_* = K²`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open PaperLib.Analysis.NonlinearKineticDecoupling
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Real Matrix

namespace MeasureTheory

section SimplexOrSlab

private lemma ennreal_prod_rpow {ι : Type*} (S : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ S, f i) ^ r = ∏ i ∈ S, f i ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- Lower bound on the paraboloid normal determinant in terms of the `(d - 1) × (d - 1)` edge
matrix `B r k = (g (e (castSucc k)) - g (e (last n))) r`. -/
private lemma abs_det_dirMatrix_paraboloidNormal_ge {d : ℕ} (hd : 2 ≤ d)
    (g : Fin d → EuclideanSpace ℝ (Fin (d - 1))) (hg : ∀ j, ‖g j‖ ≤ 1) :
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr (by omega)
    let B : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      fun r k ↦ (g (e (Fin.castSucc k)) - g (e (Fin.last (d - 1)))) r
    (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (d - 1) * |B.det| ≤
      |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det| := by
  intro e B
  have hd0 : 0 < d := by omega
  let n : ℕ := d - 1
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (euclidSnoc ((-2 : ℝ) • g j) 1) i
  let s : Fin d → ℝ := fun j ↦ (1 + 4 * ‖g j‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hM_eq : dirMatrix (fun j ↦ paraboloidNormal (g j)) = A * Matrix.diagonal s := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [dirMatrix_apply, paraboloidNormal_apply, A, s]
    ring
  have hs_ge : ∀ j : Fin d, (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ s j := fun j ↦ by
    dsimp only [s]
    have hle : 1 + 4 * ‖g j‖ ^ 2 ≤ 5 := by
      have hsq : ‖g j‖ ^ 2 ≤ 1 := by nlinarith [hg j, norm_nonneg (g j)]
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  have hprod_s : (5 : ℝ) ^ (-(d : ℝ) / 2) ≤ ∏ j : Fin d, s j := by
    have hlhs : (5 : ℝ) ^ (-(d : ℝ) / 2) = ∏ _j : Fin d, (5 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hlhs]
    gcongr with j _
    exact hs_ge j
  have hprod_nn : 0 ≤ ∏ j : Fin d, s j := Finset.prod_nonneg fun j _ ↦ by dsimp only [s]; positivity
  -- Reindex `A` to `Fin (n + 1)` and eliminate the bottom row by right-multiplying by `U`.
  let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A.submatrix e e
  have hA'_det : A'.det = A.det := Matrix.det_submatrix_equiv_self e A
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j ↦ if i = j then 1 else if i = Fin.last n then -1 else 0
  have hU_lt : U.IsLowerTriangular := by
    intro i j hij
    dsimp only [U]
    have hne : i ≠ j := ne_of_lt hij
    have hlast : i ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
    simp [hne, hlast]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_lt]
    have hdiag : ∀ i : Fin (n + 1), U i i = 1 := fun i ↦ by simp [U]
    simp [hdiag]
  have hA'_cast : ∀ (r : Fin n) (l : Fin (n + 1)),
      A' (Fin.castSucc r) l = -2 * g (e l) r := fun r l ↦ by
    dsimp only [A']
    rw [Matrix.submatrix_apply]
    dsimp only [A]
    have hlt : (e (Fin.castSucc r) : ℕ) < d - 1 := by
      change (Fin.castSucc r).val < d - 1
      exact r.isLt
    rw [euclidSnoc_apply]
    simp only [hlt, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
    congr 1
  have hA'_last : ∀ l : Fin (n + 1), A' (Fin.last n) l = 1 := fun l ↦ by
    dsimp only [A']
    rw [Matrix.submatrix_apply]
    dsimp only [A]
    have hnot : ¬ ((e (Fin.last n) : ℕ) < d - 1) := by
      change ¬ ((Fin.last n).val < d - 1)
      simp [n]
    rw [euclidSnoc_apply]
    simp [hnot]
  have hAU_last_cast : ∀ k : Fin n, (A' * U) (Fin.last n) (Fin.castSucc k) = 0 := fun k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum1 : ∑ l : Fin n, A' (Fin.last n) (Fin.castSucc l) *
        U (Fin.castSucc l) (Fin.castSucc k) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [hA'_last, U]
      · intro l _ hlk
        have hne1 : Fin.castSucc l ≠ Fin.castSucc k := fun h ↦ hlk (Fin.castSucc_inj.mp h)
        have hne2 : Fin.castSucc l ≠ Fin.last n := Fin.castSucc_ne_last l
        simp [U, hne1, hne2]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hlast_term : A' (Fin.last n) (Fin.last n) * U (Fin.last n) (Fin.castSucc k) = -1 := by
      have hne : Fin.last n ≠ Fin.castSucc k := (Fin.castSucc_ne_last k).symm
      simp [hA'_last, U, hne]
    linarith
  have hAU_last_last : (A' * U) (Fin.last n) (Fin.last n) = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [hA'_last, U]
    · intro l _ hl
      simp [U, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAU_cast_cast : ∀ r k : Fin n,
      (A' * U) (Fin.castSucc r) (Fin.castSucc k) = -2 * B r k := fun r k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum1 : ∑ l : Fin n, A' (Fin.castSucc r) (Fin.castSucc l) *
        U (Fin.castSucc l) (Fin.castSucc k) = -2 * g (e (Fin.castSucc k)) r := by
      rw [Finset.sum_eq_single k]
      · simp [hA'_cast, U]
      · intro l _ hlk
        have hne1 : Fin.castSucc l ≠ Fin.castSucc k := fun h ↦ hlk (Fin.castSucc_inj.mp h)
        have hne2 : Fin.castSucc l ≠ Fin.last n := Fin.castSucc_ne_last l
        simp [U, hne1, hne2]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hlast_term : A' (Fin.castSucc r) (Fin.last n) * U (Fin.last n) (Fin.castSucc k) =
        -(-2 * g (e (Fin.last n)) r) := by
      have hne : Fin.last n ≠ Fin.castSucc k := (Fin.castSucc_ne_last k).symm
      simp [hA'_cast, U, hne]
    rw [hsum1, hlast_term]
    dsimp only [B]
    simp only [PiLp.sub_apply]
    ring
  have hAU_det : |(A' * U).det| = (2 : ℝ) ^ n * |B.det| := by
    rw [Matrix.det_succ_row (A' * U) (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hsub : (A' * U).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          (-2 : ℝ) • B := by
        ext r k
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.smul_apply, smul_eq_mul]
        exact hAU_cast_cast r k
      have hsign : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, hAU_last_last, one_mul, one_mul, hsub, Matrix.det_smul, Fintype.card_fin,
        abs_mul, abs_pow, abs_neg, abs_of_pos zero_lt_two]
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp [hAU_last_cast k]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAdet_abs : |A.det| = (2 : ℝ) ^ n * |B.det| := by
    rw [← hA'_det]
    have h1 : (A' * U).det = A'.det := by rw [Matrix.det_mul, hU_det, mul_one]
    rw [← h1, hAU_det]
  rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal, abs_mul, hAdet_abs, abs_of_nonneg hprod_nn]
  calc (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * |B.det|
      = ((2 : ℝ) ^ n * |B.det|) * (5 : ℝ) ^ (-(d : ℝ) / 2) := by ring
    _ ≤ ((2 : ℝ) ^ n * |B.det|) * ∏ j : Fin d, s j :=
        mul_le_mul_of_nonneg_left hprod_s (by positivity)

/-- Remainder of `v` after projecting orthogonally onto an orthonormal family `q : Fin m → ℝ^n`. -/
private noncomputable def orthoRem {m n : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v - ∑ i : Fin m, ⟪q i, v⟫ • q i

private lemma orthoRem_inner_zero {m n : ℕ} {q : Fin m → EuclideanSpace ℝ (Fin n)}
    (hq : Orthonormal ℝ q) (v : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ⟪q j, orthoRem q v⟫ = 0 := by
  dsimp only [orthoRem]
  rw [inner_sub_right, inner_sum]
  have hsum : ∑ i : Fin m, ⟪q j, ⟪q i, v⟫ • q i⟫ = ⟪q j, v⟫ := by
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hq.1 j, one_pow, mul_one]
    · intro i _ hij
      rw [inner_smul_right, hq.2 hij.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  linarith

private lemma norm_sq_orthoRem {m n : ℕ} {q : Fin m → EuclideanSpace ℝ (Fin n)}
    (hq : Orthonormal ℝ q) (v : EuclideanSpace ℝ (Fin n)) :
    ‖orthoRem q v‖ ^ 2 = ‖v‖ ^ 2 - ∑ i : Fin m, ⟪q i, v⟫ ^ 2 := by
  have hv : v = orthoRem q v + ∑ i : Fin m, ⟪q i, v⟫ • q i := by
    dsimp only [orthoRem]; abel
  have horth : ⟪orthoRem q v, ∑ i : Fin m, ⟪q i, v⟫ • q i⟫ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (q i) (orthoRem q v),
      orthoRem_inner_zero hq v i, mul_zero]
  have hproj : ‖∑ i : Fin m, ⟪q i, v⟫ • q i‖ ^ 2 = ∑ i : Fin m, ⟪q i, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hq.1 i, one_pow, mul_one, sq]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hq.2 hji.symm, mul_zero,
        mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpyth : ‖v‖ ^ 2 = ‖orthoRem q v‖ ^ 2 + ‖∑ i : Fin m, ⟪q i, v⟫ • q i‖ ^ 2 := by
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth]; ring
  linarith

/-- Any orthonormal family of size `m < n` in `ℝ^n` admits a unit orthogonal vector. -/
private lemma exists_unit_orthogonal_of_lt {m n : ℕ} (hmn : m < n)
    {q : Fin m → EuclideanSpace ℝ (Fin n)} (hq : Orthonormal ℝ q) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ∀ i : Fin m, ⟪q i, u⟫ = 0 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have hsum : ∑ k : Fin n, ‖orthoRem q (e k)‖ ^ 2 = (n : ℝ) - (m : ℝ) := by
    have h1 : ∀ k : Fin n, ‖orthoRem q (e k)‖ ^ 2 = 1 - ∑ i : Fin m, (q i k) ^ 2 := fun k ↦ by
      have hnsq : ‖e k‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k] <;> simp [e, Pi.single_apply]
      rw [norm_sq_orthoRem hq, hnsq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪q i, e k⟫ = q i k := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e]
      rw [hinner]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_comm]
    have hq_sq : ∀ i : Fin m, ∑ k : Fin n, (q i k) ^ 2 = 1 := fun i ↦ by
      have hnorm : ‖q i‖ ^ 2 = ∑ k : Fin n, (q i k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [← hnorm, hq.1 i, one_pow]
    simp [hq_sq]
  have hpos : (0 : ℝ) < ∑ k : Fin n, ‖orthoRem q (e k)‖ ^ 2 := by
    rw [hsum]
    have hlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hex : ∃ k : Fin n, orthoRem q (e k) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ k : Fin n, ‖orthoRem q (e k)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hall k, norm_zero, zero_pow two_ne_zero]
    linarith
  obtain ⟨k, hk⟩ := hex
  set w := orthoRem q (e k)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hk
  refine ⟨‖w‖⁻¹ • w, ?_, fun i ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  · rw [inner_smul_right, orthoRem_inner_zero hq, mul_zero]

/-- Iterative Gram–Schmidt simplex-or-slab construction: either `T` lies in a `τ`-slab around an
affine hyperplane through `c₀`, or `T` contains `m` points spanning an orthonormal basis `q` with
pivots `R i > τ`, upper-triangular projections, and `|⟪q i, x - c₀⟫| ≤ R i` for all `x ∈ T`. -/
private lemma simplex_or_slab_step {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (T : Finset (EuclideanSpace ℝ (Fin n))) (c₀ : EuclideanSpace ℝ (Fin n)) (hc₀ : c₀ ∈ T) :
    ∀ m ≤ n,
      (∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ∀ x ∈ T, |⟪x, u⟫ - ⟪c₀, u⟫| ≤ τ) ∨
      (∃ (q : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → EuclideanSpace ℝ (Fin n))
          (R : Fin m → ℝ),
        Orthonormal ℝ q ∧
        (∀ i, c i ∈ T) ∧
        (∀ i, τ < R i) ∧
        (∀ i, ⟪q i, c i - c₀⟫ = R i) ∧
        (∀ i, ∀ x ∈ T, |⟪q i, x - c₀⟫| ≤ R i) ∧
        (∀ i j : Fin m, j < i → ⟪q i, c j - c₀⟫ = 0) ∧
        (∀ j : Fin m, c j - c₀ = ∑ i : Fin m, ⟪q i, c j - c₀⟫ • q i)) := by
  intro m hm
  induction m with
  | zero =>
    right
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    have hm_lt : m < n := by omega
    rcases ih (by omega) with hnarrow | ⟨q, c, R, hq, hc_mem, hR_gt, hdiag, hmax, htri, hspan⟩
    · exact Or.inl hnarrow
    · obtain ⟨c_new, hc_new_mem, hc_new_max⟩ :=
        Finset.exists_max_image T (fun x ↦ ‖orthoRem q (x - c₀)‖) ⟨c₀, hc₀⟩
      set r_new : ℝ := ‖orthoRem q (c_new - c₀)‖
      by_cases hle : r_new ≤ τ
      · left
        obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_orthogonal_of_lt hm_lt hq
        refine ⟨u, hu_norm, fun x hx ↦ ?_⟩
        have hinner_eq : ⟪x, u⟫ - ⟪c₀, u⟫ = ⟪orthoRem q (x - c₀), u⟫ := by
          dsimp only [orthoRem]
          rw [← inner_sub_left]
          conv_rhs => rw [inner_sub_left, sum_inner]
          have hz : ∑ i : Fin m, ⟪⟪q i, x - c₀⟫ • q i, u⟫ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [inner_smul_left, RCLike.conj_to_real, hu_orth i, mul_zero]
          linarith
        rw [hinner_eq]
        calc |⟪orthoRem q (x - c₀), u⟫|
            ≤ ‖orthoRem q (x - c₀)‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖orthoRem q (x - c₀)‖ := by rw [hu_norm, mul_one]
          _ ≤ r_new := hc_new_max x hx
          _ ≤ τ := hle
      · right
        have hr_gt : τ < r_new := lt_of_not_ge hle
        have hr_pos : 0 < r_new := lt_trans hτ hr_gt
        let q_new : EuclideanSpace ℝ (Fin n) := r_new⁻¹ • orthoRem q (c_new - c₀)
        have hq_new_norm : ‖q_new‖ = 1 := by
          dsimp only [q_new]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
        have hq_new_orth : ∀ i : Fin m, ⟪q i, q_new⟫ = 0 := fun i ↦ by
          dsimp only [q_new]
          rw [inner_smul_right, orthoRem_inner_zero hq, mul_zero]
        let q' : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc q q_new
        let c' : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc c c_new
        let R' : Fin (m + 1) → ℝ := Fin.snoc R r_new
        have hq'_orth : Orthonormal ℝ q' := by
          constructor
          · intro i
            refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
            · simp [q', hq_new_norm]
            · simp [q', hq.1 i0]
          · intro i j
            refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
            · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j0 _ ↦ ?_) j
              simp only [q', Fin.snoc_last, Fin.snoc_castSucc]
              rw [real_inner_comm]
              exact hq_new_orth j0
            · refine Fin.lastCases (fun _ ↦ ?_) (fun j0 h ↦ ?_) j
              · simp only [q', Fin.snoc_castSucc, Fin.snoc_last]
                exact hq_new_orth i0
              · simp only [q', Fin.snoc_castSucc]
                exact hq.2 (fun heq ↦ h (congrArg Fin.castSucc heq))
        have hq_new_inner : ∀ x : EuclideanSpace ℝ (Fin n),
            ⟪q_new, x - c₀⟫ = ⟪q_new, orthoRem q (x - c₀)⟫ := fun x ↦ by
          dsimp only [orthoRem]
          conv_rhs => rw [inner_sub_right, inner_sum]
          have hz : ∑ i : Fin m, ⟪q_new, ⟪q i, x - c₀⟫ • q i⟫ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [inner_smul_right, real_inner_comm (q i) q_new, hq_new_orth i, mul_zero]
          linarith
        refine ⟨q', c', R', hq'_orth, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
          · simp [c', hc_new_mem]
          · simp [c', hc_mem i0]
        · intro i
          refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
          · simp [R', hr_gt]
          · simp [R', hR_gt i0]
        · intro i
          refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
          · simp only [q', c', R', Fin.snoc_last]
            rw [hq_new_inner c_new]
            dsimp only [q_new]
            rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
            change r_new⁻¹ * r_new ^ 2 = r_new
            field_simp [hr_pos.ne']
          · simp [q', c', R', hdiag i0]
        · intro i x hx
          refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
          · simp only [q', R', Fin.snoc_last]
            rw [hq_new_inner x]
            calc |⟪q_new, orthoRem q (x - c₀)⟫|
                ≤ ‖q_new‖ * ‖orthoRem q (x - c₀)‖ := abs_real_inner_le_norm _ _
              _ = ‖orthoRem q (x - c₀)‖ := by rw [hq_new_norm, one_mul]
              _ ≤ r_new := hc_new_max x hx
          · simp [q', R', hmax i0 x hx]
        · intro i j hij
          refine Fin.lastCases (fun hij' ↦ ?_) (fun i0 hij' ↦ ?_) i hij
          · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun j0 _ ↦ ?_) j hij'
            simp only [q', c', Fin.snoc_last, Fin.snoc_castSucc]
            rw [hspan j0, inner_sum]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            rw [inner_smul_right, real_inner_comm (q l) q_new, hq_new_orth l, mul_zero]
          · refine Fin.lastCases (fun h ↦ absurd h (not_lt.mpr (Fin.le_last _)))
              (fun j0 h ↦ ?_) j hij'
            simp only [q', c', Fin.snoc_castSucc]
            exact htri i0 j0 (Fin.castSucc_lt_castSucc_iff.mp h)
        · intro j
          refine Fin.lastCases ?_ (fun j0 ↦ ?_) j
          · rw [Fin.sum_univ_castSucc]
            simp only [q', c', Fin.snoc_last, Fin.snoc_castSucc]
            have hlast : ⟪q_new, c_new - c₀⟫ = r_new := by
              rw [hq_new_inner c_new]
              dsimp only [q_new]
              rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
              change r_new⁻¹ * r_new ^ 2 = r_new
              field_simp [hr_pos.ne']
            rw [hlast]
            dsimp only [q_new]
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
            dsimp only [orthoRem]; abel
          · rw [Fin.sum_univ_castSucc]
            simp only [q', c', Fin.snoc_castSucc, Fin.snoc_last]
            have hzero : ⟪q_new, c j0 - c₀⟫ = 0 := by
              rw [hspan j0, inner_sum]
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              rw [inner_smul_right, real_inner_comm (q l) q_new, hq_new_orth l, mul_zero]
            rw [hzero, zero_smul, add_zero]
            exact hspan j0

/-- Elementary telescoping perturbation bound for products of reals bounded in absolute value
by `2`. -/
private lemma abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (ha : ∀ i ∈ S, |a i| ≤ 2) (hb : ∀ i ∈ S, |b i| ≤ 2)
    (hdiff : ∀ i ∈ S, |a i - b i| ≤ η) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ (S.card : ℝ) * (2 : ℝ) ^ S.card * η := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
    have ha_s : ∀ i ∈ s, |a i| ≤ 2 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, |b i| ≤ 2 := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hd_s : ∀ i ∈ s, |a i - b i| ≤ η := fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)
    have hPa : |∏ i ∈ s, a i| ≤ (2 : ℝ) ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |a i| ≤ ∏ _i ∈ s, (2 : ℝ) := by
            gcongr with i hi; exact ha_s i hi
        _ = (2 : ℝ) ^ s.card := by simp
    have hsplit : a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
        (a x - b x) * (∏ i ∈ s, a i) + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have h1 := ih ha_s hb_s hd_s
    have h2 : |a x - b x| ≤ η := hdiff x (Finset.mem_insert_self x s)
    have h3 : |b x| ≤ 2 := hb x (Finset.mem_insert_self x s)
    calc |(a x - b x) * (∏ i ∈ s, a i) + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * (∏ i ∈ s, a i)| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ η * (2 : ℝ) ^ s.card + 2 * ((s.card : ℝ) * (2 : ℝ) ^ s.card * η) := by
          gcongr
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s.card + 1) * η := by
          push_cast
          rw [pow_succ]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ s.card * η by positivity]

/-- Determinant perturbation bound around a matrix `B` with entries in `[-1, 1]`. -/
private lemma abs_det_sub_det_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hB : ∀ i j, |B i j| ≤ 1) (hdiff : ∀ i j, |A i j - B i j| ≤ η) :
    |A.det - B.det| ≤ (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n * η := by
  have hA2 : ∀ i j, |A i j| ≤ 2 := fun i j ↦ by
    have h1 : A i j = B i j + (A i j - B i j) := by ring
    rw [h1]
    calc |B i j + (A i j - B i j)| ≤ |B i j| + |A i j - B i j| := abs_add_le _ _
      _ ≤ 1 + η := add_le_add (hB i j) (hdiff i j)
      _ ≤ 2 := by linarith
  have hB2 : ∀ i j, |B i j| ≤ 2 := fun i j ↦ (hB i j).trans one_le_two
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc |∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i -
            Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i - ∏ i : Fin n, B (σ i) i)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [smul_sub]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * (2 : ℝ) ^ n * η := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        simpa [Fintype.card_fin] using abs_prod_sub_prod_le Finset.univ
          (fun i : Fin n ↦ A (σ i) i) (fun i : Fin n ↦ B (σ i) i) hη0
          (fun i _ ↦ hA2 (σ i) i) (fun i _ ↦ hB2 (σ i) i) (fun i _ ↦ hdiff (σ i) i)
    _ = (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n * η := by
        simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

/-- **Robust simplex-vs-hyperplane dichotomy on the paraboloid**: for any nonempty finite set
`T ⊆ ℝ^{d-1}` and perturbation radius `r_cell > 0`, with dimension constant
`M_n = 4 (d-1)! (d-1) 2^{d-1} + 2`, either `T` lies in an `(M_n r_cell)`-slab around an affine
hyperplane, or `T` contains `d` points `c_tup : Fin d → T` such that EVERY `r_cell`-perturbation
`g` in `closedBall 0 1` has paraboloid normal determinant at least
`5^{-d/2} 2^{d-1} (1/2) (M_n r_cell)^{d-1}`. -/
private lemma robust_simplex_or_slab {d : ℕ} (hd : 2 ≤ d) {r_cell : ℝ} (hr : 0 < r_cell)
    (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))) (hT : T.Nonempty) :
    let n : ℕ := d - 1
    let M : ℝ := 4 * (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n + 2
    let τ : ℝ := M * r_cell
    (∃ u : EuclideanSpace ℝ (Fin (d - 1)), ‖u‖ = 1 ∧ ∃ t₀ : ℝ,
      ∀ x ∈ T, |⟪x, u⟫ - t₀| ≤ τ) ∨
    (∃ c_tup : Fin d → EuclideanSpace ℝ (Fin (d - 1)),
      (∀ j, c_tup j ∈ T) ∧
      ∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)),
        (∀ j, ‖g j‖ ≤ 1 ∧ ‖g j - c_tup j‖ ≤ r_cell) →
        (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * (1 / 2 : ℝ) * τ ^ n ≤
          |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|) := by
  intro n M τ
  have hd0 : 0 < d := by omega
  have hM_ge2 : (2 : ℝ) ≤ M := by
    dsimp only [M]
    have h1 : (0 : ℝ) ≤ 4 * (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n := by positivity
    linarith
  have hM_pos : 0 < M := by linarith
  have hτ_pos : 0 < τ := mul_pos hM_pos hr
  obtain ⟨c₀, hc₀⟩ := hT
  rcases simplex_or_slab_step hτ_pos T c₀ hc₀ n le_rfl with
    ⟨u, hu, hslab⟩ | ⟨q, c, R, hq, hc_mem, hR_gt, hdiag, hmax, htri, _⟩
  · exact Or.inl ⟨u, hu, ⟪c₀, u⟫, hslab⟩
  · right
    let e : Fin (n + 1) ≃ Fin d := finCongr (by omega)
    let c_tup : Fin d → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ Fin.lastCases c₀ c (e.symm j)
    refine ⟨c_tup, fun j ↦ ?_, fun g hg ↦ ?_⟩
    · dsimp only [c_tup]
      refine Fin.lastCases ?_ (fun i ↦ ?_) (e.symm j) <;> simp [hc₀, hc_mem]
    · have hB_ge := abs_det_dirMatrix_paraboloidNormal_ge hd g (fun j ↦ (hg j).1)
      let B : Matrix (Fin n) (Fin n) ℝ :=
        fun r k ↦ (g (e (Fin.castSucc k)) - g (e (Fin.last n))) r
      let Q : Matrix (Fin n) (Fin n) ℝ := fun i r ↦ q i r
      have hQ_orth : Q * Qᵀ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hinner : ∑ r : Fin n, Q i r * Qᵀ r j = ⟪q i, q j⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Q, star_trivial, mul_comm]; rfl
        rw [hinner]
        by_cases hij : i = j
        · subst hij; simp [hq.1 i]
        · simp [hij, hq.2 hij]
      have hQ_det : |Q.det| = 1 := by
        have hsq : Q.det ^ 2 = 1 := by
          calc Q.det ^ 2 = Q.det * Qᵀ.det := by rw [Matrix.det_transpose, sq]
            _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
            _ = 1 := by rw [hQ_orth, Matrix.det_one]
        nlinarith [sq_abs Q.det, abs_nonneg Q.det]
      let U₀ : Matrix (Fin n) (Fin n) ℝ := fun i k ↦ (R i)⁻¹ * ⟪q i, c k - c₀⟫
      have hR_pos : ∀ i : Fin n, 0 < R i := fun i ↦ lt_trans hτ_pos (hR_gt i)
      have hU₀_ut : U₀.IsUpperTriangular := by
        intro i k hki
        dsimp only [U₀]
        rw [htri i k hki, mul_zero]
      have hU₀_det : U₀.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hU₀_ut]
        have h1 : ∀ i : Fin n, U₀ i i = 1 := fun i ↦ by
          dsimp only [U₀]; rw [hdiag i, inv_mul_cancel₀ (hR_pos i).ne']
        simp [h1]
      have hU₀_le1 : ∀ i k : Fin n, |U₀ i k| ≤ 1 := fun i k ↦ by
        dsimp only [U₀]
        rw [abs_mul, abs_inv, abs_of_pos (hR_pos i), inv_mul_le_iff₀ (hR_pos i), mul_one]
        exact hmax i (c k) (hc_mem k)
      let W : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (R i)⁻¹) * (Q * B)
      have hW_apply : ∀ i k : Fin n,
          W i k = (R i)⁻¹ * ⟪q i, g (e (Fin.castSucc k)) - g (e (Fin.last n))⟫ := fun i k ↦ by
        dsimp only [W]
        rw [Matrix.diagonal_mul, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Q, B, star_trivial, mul_comm]
      have hdiff_W : ∀ i k : Fin n, |W i k - U₀ i k| ≤ 2 / M := fun i k ↦ by
        rw [hW_apply i k]
        dsimp only [U₀]
        rw [← mul_sub, ← inner_sub_right, abs_mul, abs_inv, abs_of_pos (hR_pos i)]
        have hvec_norm : ‖(g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀)‖ ≤
            2 * r_cell := by
          have hrew : (g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀) =
              (g (e (Fin.castSucc k)) - c_tup (e (Fin.castSucc k))) -
                (g (e (Fin.last n)) - c_tup (e (Fin.last n))) := by
            have hc1 : c_tup (e (Fin.castSucc k)) = c k := by
              dsimp only [c_tup]; rw [Equiv.symm_apply_apply]; simp
            have hc2 : c_tup (e (Fin.last n)) = c₀ := by
              dsimp only [c_tup]; rw [Equiv.symm_apply_apply]; simp
            rw [hc1, hc2]; abel
          rw [hrew]
          calc ‖(g (e (Fin.castSucc k)) - c_tup (e (Fin.castSucc k))) -
                (g (e (Fin.last n)) - c_tup (e (Fin.last n)))‖
              ≤ ‖g (e (Fin.castSucc k)) - c_tup (e (Fin.castSucc k))‖ +
                  ‖g (e (Fin.last n)) - c_tup (e (Fin.last n))‖ := norm_sub_le _ _
            _ ≤ r_cell + r_cell := add_le_add (hg _).2 (hg _).2
            _ = 2 * r_cell := by ring
        have hinner_le : |⟪q i, (g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀)⟫| ≤
            2 * r_cell := by
          calc |⟪q i, (g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀)⟫|
              ≤ ‖q i‖ * ‖(g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀)‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖(g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀)‖ := by
                rw [hq.1 i, one_mul]
            _ ≤ 2 * r_cell := hvec_norm
        have hRinv : (R i)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ_pos (hR_gt i).le
        calc (R i)⁻¹ * |⟪q i, (g (e (Fin.castSucc k)) - g (e (Fin.last n))) - (c k - c₀)⟫|
            ≤ τ⁻¹ * (2 * r_cell) := mul_le_mul hRinv hinner_le (abs_nonneg _) (by positivity)
          _ = 2 / M := by dsimp only [τ]; field_simp [hM_pos.ne', hr.ne']
      have hpert := abs_det_sub_det_le W U₀ (by positivity)
        ((div_le_one hM_pos).mpr hM_ge2) hU₀_le1 hdiff_W
      have hpert_half : (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n * (2 / M) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hM_pos zero_lt_two]
        dsimp only [M]; linarith
      have hW_ge : (1 / 2 : ℝ) ≤ |W.det| := by
        rw [hU₀_det] at hpert
        have htri : |1| - |W.det| ≤ |W.det - 1| := by
          have h1 : |1| ≤ |W.det| + |W.det - 1| := by
            calc |(1 : ℝ)| = |W.det - (W.det - 1)| := by congr 1; ring
              _ ≤ |W.det| + |W.det - 1| := abs_sub _ _
          linarith
        rw [abs_one] at htri
        linarith
      have hW_det_eq : |W.det| = (∏ i : Fin n, (R i)⁻¹) * |B.det| := by
        dsimp only [W]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_mul, hQ_det, one_mul,
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hR_pos i)).le)]
      have hprod_R : τ ^ n ≤ ∏ i : Fin n, R i := by
        have hlhs : τ ^ n = ∏ _i : Fin n, τ := by simp
        rw [hlhs]
        gcongr with i _
        exact (hR_gt i).le
      have hB_abs_ge : (1 / 2 : ℝ) * τ ^ n ≤ |B.det| := by
        have hprod_inv : (∏ i : Fin n, R i) * (∏ i : Fin n, (R i)⁻¹) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hR_pos i).ne'
        have h1 : (∏ i : Fin n, R i) * |W.det| = |B.det| := by
          rw [hW_det_eq, ← mul_assoc, hprod_inv, one_mul]
        rw [← h1]
        calc (1 / 2 : ℝ) * τ ^ n = τ ^ n * (1 / 2 : ℝ) := mul_comm _ _
          _ ≤ (∏ i : Fin n, R i) * |W.det| :=
              mul_le_mul hprod_R hW_ge (by norm_num) (Finset.prod_nonneg fun i _ ↦ (hR_pos i).le)
      calc (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * (1 / 2 : ℝ) * τ ^ n
          = (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * ((1 / 2 : ℝ) * τ ^ n) := by ring
        _ ≤ (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * |B.det| := by gcongr
        _ ≤ |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det| := hB_ge

end SimplexOrSlab

section BroadNarrowStep

/-- Single-color broad–narrow estimate on a `4 K⁻¹`-separated family `T_a` of dyadic
representatives at scale `K⁻²`, combining local weighted slab decoupling (narrow) with
`multilinear_multiscale_bound` (broad). -/
private lemma broadNarrow_color_bound {d s : ℕ} (hd : 2 ≤ d)
    {K δ C_slab C_ms ε_dim γ_m : ℝ}
    (hK : 2 ≤ K) (hδ0 : 0 < δ) (hδ_small : δ ≤ (1 / 16 : ℝ) * K ^ (-(2 : ℝ)))
    (hC_slab : 0 < C_slab) (_hC_ms : 0 < C_ms) (hε_dim : 0 ≤ ε_dim)
    {D_coarse : ℝ≥0∞}
    (hcoarse : HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d))
      (δ * K ^ 2) D_coarse)
    (hslab_loc : ∀ (u : EuclideanSpace ℝ (Fin (d - 1))), ‖u‖ = 1 → ∀ t₀ : ℝ,
      ∀ (U : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ c ∈ U, ‖c‖ ≤ 1) →
        (∀ c₁ ∈ U, ∀ c₂ ∈ U, c₁ ≠ c₂ → 4 * K⁻¹ ≤ ‖c₁ - c₂‖) →
        (∀ c ∈ U, |⟪c, u⟫ - t₀| ≤
          ((4 * ((d - 1).factorial : ℝ) * ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) + 2) / 4) *
            K⁻¹) →
        ∀ (F : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ U, tsupport ((𝓕 (F c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (K ^ (-(2 : ℝ)))) →
          ∀ x₀ : EuclideanSpace ℝ (Fin d),
            weightedAvgLp (paraboloidCriticalReal d) (K ^ 2) (multiscaleTopWeightExp d s)
              (fun y ↦ ∑ c ∈ U, F c y) x₀ ≤
              ENNReal.ofReal (C_slab * K ^ (2 * ε_dim)) *
                finsetL2Norm U (fun c ↦ weightedAvgLp (paraboloidCriticalReal d) (K ^ 2)
                  (multiscaleTopWeightExp d s) (F c) x₀))
    (hmult : ∀ (Sc : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)))),
      (∀ j, IsSeparatedBallCaps d δ (Sc j)) →
      (∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, g j ∈ Sc j) →
        (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) *
          (((4 * ((d - 1).factorial : ℝ) * ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) + 2) *
            ((1 / 4 : ℝ) * K⁻¹)) ^ (d - 1)) ≤
          |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|) →
      ∀ (fc : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        (∀ j, ∀ c ∈ Sc j, tsupport ((𝓕 (fc j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) →
        (∫⁻ x : EuclideanSpace ℝ (Fin d),
          ∏ j : Fin d, weightedAvgLp (paraboloidCriticalReal d) (K ^ 2)
            (multiscaleTopWeightExp d s) (fun y ↦ ∑ c ∈ Sc j, fc j c y) x ^
              (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d) ≤
          ENNReal.ofReal (C_ms * δ ^ (-γ_m)) *
            ∏ j : Fin d, finsetL2Norm (Sc j)
              (fun c ↦ eLpNorm (fc j c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal (paraboloidCriticalReal d)) volume) ^ (1 / (d : ℝ)))
    (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))) (hS : IsSeparatedBallCaps d δ S)
    (T_a : Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hTa_norm : ∀ c ∈ T_a, ‖c‖ ≤ 1)
    (hTa_sep : ∀ c₁ ∈ T_a, ∀ c₂ ∈ T_a, c₁ ≠ c₂ → 4 * K⁻¹ ≤ ‖c₁ - c₂‖)
    (S_cell : EuclideanSpace ℝ (Fin (d - 1)) → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hScell_sub : ∀ c₀ ∈ T_a, S_cell c₀ ⊆ S)
    (hScell_dist : ∀ c₀ ∈ T_a, ∀ c ∈ S_cell c₀, ‖c - c₀‖ ≤ (1 / 4 : ℝ) * K⁻¹)
    (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    let pc : ℝ := paraboloidCriticalReal d
    let E : ℝ := multiscaleTopWeightExp d s
    let cardB : ℝ := ((d : ℝ) + 4) ^ (d - 1) * K ^ ((d - 1 : ℕ) : ℝ)
    let Mass : ℝ := (polyWeightMass d E).toReal
    eLpNorm (fun y ↦ ∑ c₀ ∈ T_a, ∑ c ∈ S_cell c₀, f c y) (ENNReal.ofReal pc) volume ≤
      ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
        finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
          (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume)) +
      ENNReal.ofReal (Mass ^ (-(1 / pc)) * (cardB * K ^ (d : ℝ)) *
          (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-γ_m)) *
        finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal pc) volume) := by
  classical
  intro pc E cardB Mass
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hK_pos : 0 < K := by linarith
  have hr_pos : 0 < K ^ 2 := sq_pos_of_pos hK_pos
  have hpc_ge2 : 2 ≤ pc := (paraboloidCriticalReal_gt_two hd).le
  have hpc_pos : 0 < pc := by linarith
  have hpc1 : (1 : ℝ) ≤ pc := by linarith
  have hE_gt : (d : ℝ) < E := multiscaleTopWeightExp_gt_d hd s
  have hMass_fin : polyWeightMass d E ≠ (∞ : ℝ≥0∞) := polyWeightMass_ne_top hE_gt
  have hMass_pos : 0 < Mass := ENNReal.toReal_pos (polyWeightMass_pos d E).ne' hMass_fin
  have hMass_eq : polyWeightMass d E = ENNReal.ofReal Mass :=
    (ENNReal.ofReal_toReal hMass_fin).symm
  have hKinv : (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = K⁻¹ := by
    rw [← Real.rpow_mul hK_pos.le, show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hK2_le1 : K ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hK_pos.le, Real.rpow_two]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hTa_is : IsSeparatedBallCaps d (K ^ (-(2 : ℝ))) T_a :=
    ⟨hTa_norm, fun c₁ hc₁ c₂ hc₂ hne ↦ by rw [hKinv]; exact hTa_sep c₁ hc₁ c₂ hc₂ hne⟩
  have hTa_card_le : (T_a.card : ℝ) ≤ cardB := by
    have h1 := card_le_of_isSeparatedBallCaps (by positivity) hK2_le1 hTa_is
    refine h1.trans (le_of_eq ?_)
    dsimp only [cardB]
    congr 1
    rw [← Real.rpow_mul hK_pos.le]
    congr 1; ring
  have hcardB_pos : 0 < cardB := by dsimp only [cardB]; positivity
  -- Define grouped Schwartz packets `F c₀ = ∑ c ∈ S_cell c₀, f c`.
  let F : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c₀ ↦ ∑ c ∈ S_cell c₀, f c
  have hF_eval : ∀ c₀ y, F c₀ y = ∑ c ∈ S_cell c₀, f c y := fun c₀ y ↦ by
    dsimp only [F]; simp
  have hF_supp : ∀ c₀ ∈ T_a,
      tsupport ((𝓕 (F c₀) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        paraboloidBallCap d c₀ (K ^ (-(2 : ℝ))) := by
    intro c₀ hc₀
    have hδ_sqrt : δ ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * K⁻¹ := by
      calc δ ^ (1 / 2 : ℝ)
          ≤ ((1 / 16 : ℝ) * K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hδ0.le hδ_small (by norm_num)
        _ = (1 / 16 : ℝ) ^ (1 / 2 : ℝ) * (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (1 / 4 : ℝ) * K⁻¹ := by
            rw [hKinv, show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]; norm_num
    have hF_four : ((𝓕 (F c₀) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ ∑ c ∈ S_cell c₀, (𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
      ext ξ
      dsimp only [F]
      rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]; simp
    rw [hF_four]
    refine closure_minimal (fun ξ hξ ↦ ?_) (isClosed_paraboloidBallCap hd0 c₀ _)
    rw [Function.mem_support] at hξ
    have hex : ∃ c ∈ S_cell c₀, (𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hξ (Finset.sum_eq_zero hall)
    obtain ⟨c, hc, hne⟩ := hex
    have hmem := hf c (hScell_sub c₀ hc₀ hc) (subset_tsupport _ hne)
    rw [mem_paraboloidBallCap_iff] at hmem ⊢
    rw [hKinv]
    refine ⟨?_, ?_⟩
    · have htri : ‖euclidInit ξ - c₀‖ ≤ ‖euclidInit ξ - c‖ + ‖c - c₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (euclidInit ξ - c) (c - c₀)
      linarith [hmem.1, hScell_dist c₀ hc₀ c hc, hδ_sqrt, inv_pos.mpr hK_pos]
    · exact hmem.2.trans (hδ_small.trans
        (by nlinarith [show (0 : ℝ) < K ^ (-(2 : ℝ)) by positivity]))
  -- Define transverse `d`-tuples in `T_a` (independent of `x`!).
  let n : ℕ := d - 1
  let M : ℝ := 4 * (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n + 2
  let ν : ℝ := (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * (1 / 2 : ℝ) *
    ((M * ((1 / 4 : ℝ) * K⁻¹)) ^ n)
  let Trans : Finset (Fin d → EuclideanSpace ℝ (Fin (d - 1))) :=
    (Fintype.piFinset fun _ : Fin d ↦ T_a).filter fun c_tup ↦
      ∀ g : Fin d → EuclideanSpace ℝ (Fin (d - 1)),
        (∀ j, ‖g j‖ ≤ 1 ∧ ‖g j - c_tup j‖ ≤ (1 / 4 : ℝ) * K⁻¹) →
          ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (g j))).det|
  have hTrans_card : (Trans.card : ℝ) ≤ cardB ^ d := by
    have h1 : Trans.card ≤ (Fintype.piFinset fun _ : Fin d ↦ T_a).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    calc (Trans.card : ℝ) ≤ ((T_a.card ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (T_a.card : ℝ) ^ d := by push_cast; rfl
      _ ≤ cardB ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hTa_card_le d
  -- Pointwise broad–narrow inequality at every `x : EuclideanSpace ℝ (Fin d)`.
  let w : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun c₀ x ↦ weightedAvgLp pc (K ^ 2) E (F c₀) x
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) x ≤
        ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
          finsetL2Norm T_a (fun c₀ ↦ w c₀ x) +
        ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
          (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
    intro x
    by_cases hTa_empty : T_a = ∅
    · subst hTa_empty
      have h0 : weightedAvgLp pc (K ^ 2) E (fun _ ↦ (0 : ℂ)) x = 0 := by
        rw [weightedAvgLp_apply]; simp [hpc_pos]
      simpa using h0.trans_le bot_le
    · have hTa_ne : T_a.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTa_empty
      set w_max : ℝ≥0∞ := T_a.sup' hTa_ne (fun c₀ ↦ w c₀ x)
      obtain ⟨c_max, hc_max_mem, hc_max_eq⟩ := Finset.exists_mem_eq_sup' hTa_ne (fun c₀ ↦ w c₀ x)
      have hc_max_eq' : w_max = w c_max x := hc_max_eq
      have hw_max_le_l2 : w_max ≤ finsetL2Norm T_a (fun c₀ ↦ w c₀ x) := by
        rw [hc_max_eq', finsetL2Norm_def]
        calc w c_max x
            = (w c_max x ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
          _ ≤ (∑ c₀ ∈ T_a, w c₀ x ^ 2) ^ (1 / 2 : ℝ) := by
              gcongr
              simpa using Finset.sum_le_sum_of_subset (f := fun c₀ ↦ w c₀ x ^ 2)
                (Finset.singleton_subset_iff.mpr hc_max_mem)
      let T_sig : Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
        T_a.filter fun c₀ ↦ ENNReal.ofReal (K ^ (-(d : ℝ))) * w_max ≤ w c₀ x
      let T_insig : Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
        T_a.filter fun c₀ ↦ ¬ (ENNReal.ofReal (K ^ (-(d : ℝ))) * w_max ≤ w c₀ x)
      have hsplit_sum : (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) =
          fun y ↦ ∑ b : Bool, if b then ∑ c₀ ∈ T_sig, F c₀ y else ∑ c₀ ∈ T_insig, F c₀ y := by
        ext y
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        exact (Finset.sum_filter_add_sum_filter_not T_a _ (fun c₀ ↦ F c₀ y)).symm
      have htri_pt : weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) x ≤
          weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_sig, F c₀ y) x +
          weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_insig, F c₀ y) x := by
        rw [hsplit_sum]
        have h1 := weightedAvgLp_sum_le (E := E) hpc1 hr_pos (Finset.univ : Finset Bool)
          (f := fun b y ↦ if b then ∑ c₀ ∈ T_sig, F c₀ y else ∑ c₀ ∈ T_insig, F c₀ y)
          (fun b _ ↦ by
            cases b
            · exact Finset.measurable_sum T_insig fun c _ ↦ (F c).continuous.measurable
            · exact Finset.measurable_sum T_sig fun c _ ↦ (F c).continuous.measurable) x
        simpa [Fintype.sum_bool] using h1
      -- Bound the insignificant caps directly via `T_a.card * K^(-d) ≤ (d + 4)^(d - 1)`.
      have hinsig_bd : weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_insig, F c₀ y) x ≤
          ENNReal.ofReal (((d : ℝ) + 4) ^ (d - 1) * K ^ (2 * ε_dim)) *
            finsetL2Norm T_a (fun c₀ ↦ w c₀ x) := by
        have hcard_mul : (T_insig.card : ℝ) * K ^ (-(d : ℝ)) ≤
            ((d : ℝ) + 4) ^ (d - 1) * K ^ (2 * ε_dim) := by
          have hsub_card : (T_insig.card : ℝ) ≤ cardB :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hTa_card_le
          have hK_ge1 : (1 : ℝ) ≤ K ^ (2 * ε_dim) := Real.one_le_rpow (by linarith) (by positivity)
          have hK_pow : K ^ ((d - 1 : ℕ) : ℝ) * K ^ (-(d : ℝ)) ≤ 1 := by
            rw [← Real.rpow_add hK_pos, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
              show (d : ℝ) - 1 + -(d : ℝ) = -1 by ring, Real.rpow_neg_one]
            exact inv_le_one_of_one_le₀ (by linarith)
          calc (T_insig.card : ℝ) * K ^ (-(d : ℝ))
              ≤ cardB * K ^ (-(d : ℝ)) := by gcongr
            _ = ((d : ℝ) + 4) ^ (d - 1) * (K ^ ((d - 1 : ℕ) : ℝ) * K ^ (-(d : ℝ))) := by
                dsimp only [cardB]; ring
            _ ≤ ((d : ℝ) + 4) ^ (d - 1) * 1 := by gcongr
            _ ≤ ((d : ℝ) + 4) ^ (d - 1) * K ^ (2 * ε_dim) := by gcongr
        calc weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_insig, F c₀ y) x
            ≤ ∑ c₀ ∈ T_insig, w c₀ x :=
              weightedAvgLp_sum_le hpc1 hr_pos T_insig
                (fun c₀ _ ↦ (F c₀).continuous.measurable) x
          _ ≤ ∑ _c₀ ∈ T_insig, ENNReal.ofReal (K ^ (-(d : ℝ))) * w_max :=
              Finset.sum_le_sum fun c₀ hc₀ ↦ le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hc₀).2)
          _ = (T_insig.card : ℝ≥0∞) * (ENNReal.ofReal (K ^ (-(d : ℝ))) * w_max) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal ((T_insig.card : ℝ) * K ^ (-(d : ℝ))) * w_max := by
              rw [← mul_assoc, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (((d : ℝ) + 4) ^ (d - 1) * K ^ (2 * ε_dim)) *
                finsetL2Norm T_a (fun c₀ ↦ w c₀ x) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hcard_mul) hw_max_le_l2
      -- Apply the simplex-or-slab dichotomy to the nonempty finset `T_sig`.
      have hTsig_ne : T_sig.Nonempty := by
        refine ⟨c_max, Finset.mem_filter.mpr ⟨hc_max_mem, ?_⟩⟩
        have hKnd_le1 : K ^ (-(d : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        calc ENNReal.ofReal (K ^ (-(d : ℝ))) * w_max
            ≤ ENNReal.ofReal 1 * w_max := by gcongr
          _ = w c_max x := by rw [ENNReal.ofReal_one, one_mul, hc_max_eq']
      have hsig_bd : weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_sig, F c₀ y) x ≤
          ENNReal.ofReal (C_slab * K ^ (2 * ε_dim)) * finsetL2Norm T_a (fun c₀ ↦ w c₀ x) +
          ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
            (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
        rcases robust_simplex_or_slab hd (show (0 : ℝ) < (1 / 4 : ℝ) * K⁻¹ by positivity)
            T_sig hTsig_ne with ⟨u, hu, t₀, hslab_T⟩ | ⟨c_tup, hc_tup_mem, hdet_tup⟩
        · -- Narrow case: apply `localWeightedSlabDecoupling`.
          have hslab_arg : ∀ c₀ ∈ T_sig, |⟪c₀, u⟫ - t₀| ≤ (M / 4) * K⁻¹ := fun c₀ hc₀ ↦ by
            have h1 := hslab_T c₀ hc₀
            simpa [M, mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using h1
          have hloc := hslab_loc u hu t₀ T_sig
            (fun c₀ hc₀ ↦ hTa_norm c₀ (Finset.mem_filter.mp hc₀).1)
            (fun c₁ hc₁ c₂ hc₂ hne ↦ hTa_sep c₁ (Finset.mem_filter.mp hc₁).1
              c₂ (Finset.mem_filter.mp hc₂).1 hne)
            hslab_arg F (fun c₀ hc₀ ↦ hF_supp c₀ (Finset.mem_filter.mp hc₀).1) x
          have hsub_l2 : finsetL2Norm T_sig (fun c₀ ↦ w c₀ x) ≤
              finsetL2Norm T_a (fun c₀ ↦ w c₀ x) := by
            rw [finsetL2Norm_def, finsetL2Norm_def]
            gcongr
            exact Finset.filter_subset _ _
          exact (hloc.trans (mul_le_mul_right hsub_l2 _)).trans le_self_add
        · -- Broad case: dominate `w_max` by the geometric mean over `c_tup ∈ Trans`.
          have hc_tup_trans : c_tup ∈ Trans := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
              (Finset.mem_filter.mp (hc_tup_mem j)).1, fun g hg ↦ ?_⟩
            exact hdet_tup g hg
          have hw_max_le_j : ∀ j : Fin d,
              w_max ≤ ENNReal.ofReal (K ^ (d : ℝ)) * w (c_tup j) x := fun j ↦ by
            have h1 := (Finset.mem_filter.mp (hc_tup_mem j)).2
            have h2 := mul_le_mul_right h1 (ENNReal.ofReal (K ^ (d : ℝ)))
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hK_pos,
              add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h2
            exact h2
          have hw_max_prod : w_max ≤ ENNReal.ofReal (K ^ (d : ℝ)) *
              ∏ j : Fin d, w (c_tup j) x ^ (1 / (d : ℝ)) := by
            have hlhs : ∏ _j : Fin d, w_max ^ (1 / (d : ℝ)) = w_max := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one]
            have hrhs : ∏ _j : Fin d, ENNReal.ofReal (K ^ (d : ℝ)) ^ (1 / (d : ℝ)) =
                ENNReal.ofReal (K ^ (d : ℝ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one]
            calc w_max = ∏ _j : Fin d, w_max ^ (1 / (d : ℝ)) := hlhs.symm
              _ ≤ ∏ j : Fin d,
                    (ENNReal.ofReal (K ^ (d : ℝ)) * w (c_tup j) x) ^ (1 / (d : ℝ)) := by
                  gcongr with j _
                  exact hw_max_le_j j
              _ = ∏ j : Fin d, (ENNReal.ofReal (K ^ (d : ℝ)) ^ (1 / (d : ℝ)) *
                    w (c_tup j) x ^ (1 / (d : ℝ))) :=
                  Finset.prod_congr rfl fun j _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
              _ = (∏ _j : Fin d, ENNReal.ofReal (K ^ (d : ℝ)) ^ (1 / (d : ℝ))) *
                    ∏ j : Fin d, w (c_tup j) x ^ (1 / (d : ℝ)) := Finset.prod_mul_distrib
              _ = ENNReal.ofReal (K ^ (d : ℝ)) *
                    ∏ j : Fin d, w (c_tup j) x ^ (1 / (d : ℝ)) := by rw [hrhs]
          have hprod_sum : ∏ j : Fin d, w (c_tup j) x ^ (1 / (d : ℝ)) ≤
              (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
            have heq : ∏ j : Fin d, w (c_tup j) x ^ (1 / (d : ℝ)) =
                (∏ j : Fin d, w (c_tup j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
              rw [ennreal_prod_rpow _ _ (by positivity)]
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [← ENNReal.rpow_mul,
                show pc / (d : ℝ) * (1 / pc) = 1 / (d : ℝ) by field_simp [hpc_pos.ne']]
            rw [heq]
            gcongr
            simpa using Finset.sum_le_sum_of_subset
              (f := fun c_t ↦ ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ)))
              (Finset.singleton_subset_iff.mpr hc_tup_trans)
          have hsig_card : (T_sig.card : ℝ≥0∞) ≤ ENNReal.ofReal cardB := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal
              ((Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hTa_card_le)
          have hbroad_pt : weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_sig, F c₀ y) x ≤
              ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
                (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
            calc weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_sig, F c₀ y) x
                ≤ ∑ c₀ ∈ T_sig, w c₀ x :=
                  weightedAvgLp_sum_le hpc1 hr_pos T_sig
                    (fun c₀ _ ↦ (F c₀).continuous.measurable) x
              _ ≤ ∑ _c₀ ∈ T_sig, w_max :=
                  Finset.sum_le_sum fun c₀ hc₀ ↦
                    Finset.le_sup' (fun c ↦ w c x) (Finset.mem_filter.mp hc₀).1
              _ = (T_sig.card : ℝ≥0∞) * w_max := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ENNReal.ofReal cardB * (ENNReal.ofReal (K ^ (d : ℝ)) *
                    (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) :=
                  mul_le_mul' hsig_card (hw_max_prod.trans (mul_le_mul_right hprod_sum _))
              _ = ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
                    (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul hcardB_pos.le]
          exact hbroad_pt.trans le_add_self
      calc weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) x
          ≤ (ENNReal.ofReal (C_slab * K ^ (2 * ε_dim)) * finsetL2Norm T_a (fun c₀ ↦ w c₀ x) +
              ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
                (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) +
            ENNReal.ofReal (((d : ℝ) + 4) ^ (d - 1) * K ^ (2 * ε_dim)) *
              finsetL2Norm T_a (fun c₀ ↦ w c₀ x) :=
            htri_pt.trans (add_le_add hsig_bd hinsig_bd)
        _ = ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
              finsetL2Norm T_a (fun c₀ ↦ w c₀ x) +
            ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
              (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
            rw [add_right_comm, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 3; ring
  -- Integrate `^ pc` over `x` via Minkowski (`ENNReal.lintegral_Lp_add_le`).
  have hmeas_w : ∀ c₀, Measurable (fun x ↦ w c₀ x) := fun c₀ ↦
    measurable_weightedAvgLp hr_pos (F c₀).continuous.measurable
  have hmeas_nar : Measurable (fun x ↦
      ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
        finsetL2Norm T_a (fun c₀ ↦ w c₀ x)) := by
    refine measurable_const.mul ?_
    simp_rw [finsetL2Norm_def]
    exact (Finset.measurable_sum T_a fun c₀ _ ↦ (hmeas_w c₀).pow_const 2).pow_const (1 / 2 : ℝ)
  have hmeas_br : Measurable (fun x ↦
      ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
        (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) := by
    refine measurable_const.mul ?_
    exact (Finset.measurable_sum Trans fun c_t _ ↦
      Finset.measurable_prod Finset.univ fun j _ ↦
        (hmeas_w (c_t j)).pow_const (pc / (d : ℝ))).pow_const (1 / pc)
  have hsum_meas : Measurable (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) :=
    Finset.measurable_sum T_a fun c₀ _ ↦ (F c₀).continuous.measurable
  have hLHS_eq : (∫⁻ x, weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) x ^ pc) ^
        (1 / pc) =
      ENNReal.ofReal (Mass ^ (1 / pc)) *
        eLpNorm (fun y ↦ ∑ c₀ ∈ T_a, ∑ c ∈ S_cell c₀, f c y) (ENNReal.ofReal pc) volume := by
    rw [lintegral_weightedAvgLp_rpow hpc_pos hr_pos hsum_meas.aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hMass_eq,
      ENNReal.ofReal_rpow_of_nonneg hMass_pos.le (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpc_pos.ne', ENNReal.rpow_one]
    congr 2; ext y; exact Finset.sum_congr rfl fun c₀ _ ↦ hF_eval c₀ y
  -- Narrow integral bound: `lintegral_finsetL2Norm_weightedAvgLp_le` + parabolic rescaling `K⁻¹`.
  have hnar_int : (∫⁻ x, (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
        finsetL2Norm T_a (fun c₀ ↦ w c₀ x)) ^ pc) ^ (1 / pc) ≤
      ENNReal.ofReal (Mass ^ (1 / pc)) *
        (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
          finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume))) := by
    have hpull : (∫⁻ x, (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
          finsetL2Norm T_a (fun c₀ ↦ w c₀ x)) ^ pc) ^ (1 / pc) =
        ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
          (∫⁻ x, finsetL2Norm T_a (fun c₀ ↦ w c₀ x) ^ pc) ^ (1 / pc) := by
      have h1 : ∀ x, (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
            finsetL2Norm T_a (fun c₀ ↦ w c₀ x)) ^ pc =
          ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) ^ pc *
            finsetL2Norm T_a (fun c₀ ↦ w c₀ x) ^ pc := fun x ↦
        ENNReal.mul_rpow_of_nonneg _ _ hpc_pos.le
      simp_rw [h1]
      rw [lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hpc_pos.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hpc_pos.ne', ENNReal.rpow_one]
    have hrescale : ∀ c₀ ∈ T_a,
        eLpNorm (F c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume ≤
          D_coarse * finsetL2Norm (S_cell c₀)
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
      intro c₀ hc₀
      have hscale_eq : δ / (K⁻¹) ^ 2 = δ * K ^ 2 := by
        rw [inv_pow, div_inv_eq_mul]
      have hF_fn : (F c₀ : EuclideanSpace ℝ (Fin d) → ℂ) = fun y ↦ ∑ c ∈ S_cell c₀, f c y :=
        funext (hF_eval c₀)
      rw [hF_fn]
      exact hasBallCapDecoupling_rescale hd0 hδ0 (inv_pos.mpr hK_pos) (hscale_eq.symm ▸ hcoarse)
        c₀ (S_cell c₀)
        (fun c hc ↦ (hScell_dist c₀ hc₀ c hc).trans (by nlinarith [inv_pos.mpr hK_pos]))
        (fun c₁ hc₁ c₂ hc₂ hne ↦
          hS.2 c₁ (hScell_sub c₀ hc₀ hc₁) c₂ (hScell_sub c₀ hc₀ hc₂) hne)
        f (fun c hc ↦ hf c (hScell_sub c₀ hc₀ hc))
    rw [hpull]
    have hmink := lintegral_finsetL2Norm_weightedAvgLp_le (E := E) hpc_ge2 hr_pos T_a
      (f := fun c₀ ↦ (F c₀ : EuclideanSpace ℝ (Fin d) → ℂ))
      (fun c₀ _ ↦ (F c₀).continuous.measurable)
    rw [hMass_eq, ENNReal.ofReal_rpow_of_nonneg hMass_pos.le (by positivity)] at hmink
    have hl2_le : finsetL2Norm T_a (fun c₀ ↦ eLpNorm (F c₀ : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal pc) volume) ≤
        D_coarse * finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
          (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume)) := by
      calc finsetL2Norm T_a (fun c₀ ↦ eLpNorm (F c₀ : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume)
          ≤ finsetL2Norm T_a (fun c₀ ↦ D_coarse * finsetL2Norm (S_cell c₀)
              (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) := finsetL2Norm_mono hrescale
        _ = D_coarse * finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
              (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) := finsetL2Norm_const_mul _ _ _
    calc ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
          (∫⁻ x, finsetL2Norm T_a (fun c₀ ↦ w c₀ x) ^ pc) ^ (1 / pc)
        ≤ ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
            (ENNReal.ofReal (Mass ^ (1 / pc)) *
              (D_coarse * finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume)))) :=
          mul_le_mul_right (hmink.trans (mul_le_mul_right hl2_le _)) _
      _ = ENNReal.ofReal (Mass ^ (1 / pc)) *
            (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
              finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume))) := by ring
  -- Broad integral bound: apply `hmult` to every `c_t ∈ Trans`.
  have hbr_int : (∫⁻ x, (ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
        (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) ^ pc) ^
          (1 / pc) ≤
      ENNReal.ofReal ((cardB * K ^ (d : ℝ)) * (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-γ_m)) *
        finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal pc) volume) := by
    have hpull : (∫⁻ x, (ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
          (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) ^ pc) ^
            (1 / pc) =
        ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
          (∑ c_t ∈ Trans, ∫⁻ x, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) := by
      have h1 : ∀ x, (ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
            (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) ^ pc =
          ENNReal.ofReal (cardB * K ^ (d : ℝ)) ^ pc *
            ∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ)) := fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpc_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hpc_pos.ne', ENNReal.rpow_one]
      simp_rw [h1]
      rw [lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hpc_pos.le ENNReal.ofReal_ne_top),
        lintegral_finsetSum Trans fun c_t _ ↦
          Finset.measurable_prod Finset.univ fun j _ ↦
            (hmeas_w (c_t j)).pow_const (pc / (d : ℝ)),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hpc_pos.ne', ENNReal.rpow_one]
    have hterm_ct : ∀ c_t ∈ Trans,
        (∫⁻ x, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ≤
          (ENNReal.ofReal (C_ms * δ ^ (-γ_m)) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume)) ^ pc := by
      intro c_t hc_t
      have hmem_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc_t).1
      have hdet_ct := (Finset.mem_filter.mp hc_t).2
      have hmb := hmult (fun j ↦ S_cell (c_t j))
        (fun j ↦ ⟨fun c hc ↦ hS.1 c (hScell_sub (c_t j) (hmem_pi j) hc),
          fun c₁ hc₁ c₂ hc₂ hne ↦ hS.2 c₁ (hScell_sub (c_t j) (hmem_pi j) hc₁)
            c₂ (hScell_sub (c_t j) (hmem_pi j) hc₂) hne⟩)
        (fun g hg ↦ hdet_ct g fun j ↦
          ⟨hS.1 (g j) (hScell_sub (c_t j) (hmem_pi j) (hg j)),
            hScell_dist (c_t j) (hmem_pi j) (g j) (hg j)⟩)
        (fun _ ↦ f)
        (fun j c hc ↦ hf c (hScell_sub (c_t j) (hmem_pi j) hc))
      have hF_eq_sum : ∀ j x, w (c_t j) x =
          weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c ∈ S_cell (c_t j), f c y) x := fun j x ↦ by
        dsimp only [w]; congr 1; exact funext (hF_eval (c_t j))
      have hprod_S : ∏ j : Fin d, finsetL2Norm (S_cell (c_t j))
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ)) ≤
          finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal pc) volume) := by
        calc ∏ j : Fin d, finsetL2Norm (S_cell (c_t j))
              (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ))
            ≤ ∏ _j : Fin d, finsetL2Norm S
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ)) := by
              gcongr with j _
              rw [finsetL2Norm_def, finsetL2Norm_def]
              gcongr
              exact hScell_sub (c_t j) (hmem_pi j)
          _ = finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one]
      have h1 : (∫⁻ x, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc) ≤
          ENNReal.ofReal (C_ms * δ ^ (-γ_m)) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
        simp_rw [hF_eq_sum]
        exact hmb.trans (mul_le_mul_right hprod_S _)
      have h2 := ENNReal.rpow_le_rpow h1 hpc_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpc_pos.ne', ENNReal.rpow_one] at h2
      exact h2
    rw [hpull]
    calc ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
          (∑ c_t ∈ Trans, ∫⁻ x, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)
        ≤ ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
            (∑ _c_t ∈ Trans, (ENNReal.ofReal (C_ms * δ ^ (-γ_m)) *
              finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) ^ pc) ^ (1 / pc) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum hterm_ct) (by positivity)) _
      _ = ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
            ((Trans.card : ℝ≥0∞) ^ (1 / pc) *
              (ENNReal.ofReal (C_ms * δ ^ (-γ_m)) *
                finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hpc_pos.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
            (ENNReal.ofReal ((cardB ^ d) ^ (1 / pc)) *
              (ENNReal.ofReal (C_ms * δ ^ (-γ_m)) *
                finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume))) := by
          gcongr
          rw [← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hTrans_card (by positivity))
      _ = ENNReal.ofReal ((cardB * K ^ (d : ℝ)) * (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-γ_m)) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  -- Combine LHS, Minkowski, narrow, and broad, then divide out `Mass ^ (1 / pc)`.
  have hcomb : ENNReal.ofReal (Mass ^ (1 / pc)) *
        eLpNorm (fun y ↦ ∑ c₀ ∈ T_a, ∑ c ∈ S_cell c₀, f c y) (ENNReal.ofReal pc) volume ≤
      ENNReal.ofReal (Mass ^ (1 / pc)) *
        (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
          finsetL2Norm T_a (fun c₀ ↦ finsetL2Norm (S_cell c₀)
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume))) +
      ENNReal.ofReal ((cardB * K ^ (d : ℝ)) * (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-γ_m)) *
        finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal pc) volume) := by
    rw [← hLHS_eq]
    calc (∫⁻ x, weightedAvgLp pc (K ^ 2) E (fun y ↦ ∑ c₀ ∈ T_a, F c₀ y) x ^ pc) ^ (1 / pc)
        ≤ (∫⁻ x, (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
              finsetL2Norm T_a (fun c₀ ↦ w c₀ x) +
            ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
              (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) ^ pc) ^
                (1 / pc) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hpc_pos.le)
            (by positivity)
      _ ≤ (∫⁻ x, (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
              finsetL2Norm T_a (fun c₀ ↦ w c₀ x)) ^ pc) ^ (1 / pc) +
          (∫⁻ x, (ENNReal.ofReal (cardB * K ^ (d : ℝ)) *
              (∑ c_t ∈ Trans, ∏ j : Fin d, w (c_t j) x ^ (pc / (d : ℝ))) ^ (1 / pc)) ^ pc) ^
                (1 / pc) :=
          ENNReal.lintegral_Lp_add_le hmeas_nar.aemeasurable hmeas_br.aemeasurable hpc1
      _ ≤ _ := add_le_add hnar_int hbr_int
  have hinv_mul := mul_le_mul_right hcomb (ENNReal.ofReal (Mass ^ (-(1 / pc))))
  have hcancel : ENNReal.ofReal (Mass ^ (-(1 / pc))) * ENNReal.ofReal (Mass ^ (1 / pc)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hMass_pos, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, mul_add, ← mul_assoc, hcancel, one_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hinv_mul
  refine hinv_mul.trans (le_of_eq ?_)
  congr 3; ring

/-- **Bourgain–Demeter broad–narrow decoupling step**: for every dimension `d ≥ 2` and inflation
depth `s ≥ 1`, assuming `(d - 1)`-dimensional decoupling at `p_c(d)` with exponent `ε_dim` (when
`d ≥ 3`) and `d`-dimensional critical decoupling with exponent `γ`, there exists `C_narrow > 0`
(INDEPENDENT of `K`) such that for every `K ≥ 2`, there exists `C_broad > 0` such that at every
scale `δ ∈ (0, 1]`, decoupling at scale `δ` is bounded by
`C_narrow * K^(2 * ε_dim) * D(min 1 (δ * K²)) + C_broad * δ^(-multiscaleExponent d s ε₁ γ)`. -/
theorem broadNarrow_decoupling_step {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    {ε₁ γ Cdec Cprev ε_dim : ℝ} (hε₁ : 0 < ε₁) (hγ : 0 ≤ γ)
    (hCdec : 0 < Cdec) (hCprev : 0 < Cprev) (hε_dim : 0 ≤ ε_dim)
    (hprev : 3 ≤ d → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      HasBallCapDecoupling (d - 1) (ENNReal.ofReal (paraboloidCriticalReal d)) ρ
        (ENNReal.ofReal (Cprev * ρ ^ (-ε_dim))))
    (hdec : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d)) ρ
        (ENNReal.ofReal (Cdec * ρ ^ (-γ)))) :
    ∃ C_narrow > (0 : ℝ), ∀ {K : ℝ}, 2 ≤ K →
      ∃ C_broad > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {D_coarse : ℝ≥0∞},
          HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d))
            (min 1 (δ * K ^ 2)) D_coarse →
          HasBallCapDecoupling d (ENNReal.ofReal (paraboloidCriticalReal d)) δ
            (ENNReal.ofReal (C_narrow * K ^ (2 * ε_dim)) * D_coarse +
              ENNReal.ofReal (C_broad * δ ^ (-multiscaleExponent d s ε₁ γ))) := by
  classical
  have hd0 : 0 < d := by omega
  let pc : ℝ := paraboloidCriticalReal d
  have hpc_ge2 : 2 ≤ pc := (paraboloidCriticalReal_gt_two hd).le
  have hpc_pos : 0 < pc := by linarith
  have hpc1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pc := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  let E : ℝ := multiscaleTopWeightExp d s
  have hE_gt : (d : ℝ) < E := multiscaleTopWeightExp_gt_d hd s
  let Mass : ℝ := (polyWeightMass d E).toReal
  have hMass_pos : 0 < Mass :=
    ENNReal.toReal_pos (polyWeightMass_pos d E).ne' (polyWeightMass_ne_top hE_gt)
  let n : ℕ := d - 1
  let M : ℝ := 4 * (n.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ n + 2
  have hM_nn : 0 ≤ M / 4 := by dsimp only [M]; positivity
  obtain ⟨C_slab, hC_slab_pos, hslab⟩ :=
    localWeightedSlabDecoupling hd hM_nn hpc_ge2 hE_gt hCprev hε_dim hprev
  let Mcol : ℕ := 32 * d + 2
  have hMcol_ge2 : 2 ≤ Mcol := by omega
  have hMcol_pos : 0 < Mcol := by omega
  let Ncol : ℕ := Mcol ^ (d - 1)
  have hNcol_pos : (0 : ℝ) < (Ncol : ℝ) := by dsimp only [Ncol]; positivity
  let C_narrow : ℝ := (Ncol : ℝ) ^ (1 / 2 : ℝ) * (C_slab + ((d : ℝ) + 4) ^ (d - 1))
  refine ⟨C_narrow, by positivity, fun {K} hK ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  have hK2_ge1 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
  have hK2_le1 : K ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hK_pos.le, Real.rpow_two]; exact inv_le_one_of_one_le₀ hK2_ge1
  have hKinv : (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = K⁻¹ := by
    rw [← Real.rpow_mul hK_pos.le, show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  let ν : ℝ := (5 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ n * (1 / 2 : ℝ) *
    ((M * ((1 / 4 : ℝ) * K⁻¹)) ^ n)
  have hν_pos : 0 < ν := by dsimp only [ν, M]; positivity
  obtain ⟨C_ms, hC_ms_pos, hmult⟩ :=
    multilinear_multiscale_bound hd hs hν_pos hε₁ hγ hCdec hK2_ge1 hdec
  let cardB : ℝ := ((d : ℝ) + 4) ^ (d - 1) * K ^ ((d - 1 : ℕ) : ℝ)
  let C_broad_main : ℝ := (Ncol : ℝ) * Mass ^ (-(1 / pc)) * (cardB * K ^ (d : ℝ)) *
    (cardB ^ d) ^ (1 / pc) * C_ms
  let C_broad_large : ℝ :=
    ((((d : ℝ) + 4) ^ (d - 1)) * ((1 / 16 : ℝ) * K ^ (-(2 : ℝ))) ^
      (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)
  let C_broad : ℝ := max C_broad_main C_broad_large
  have hC_broad_pos : 0 < C_broad :=
    lt_of_lt_of_le (by dsimp only [C_broad_main, cardB]; positivity) (le_max_left _ _)
  refine ⟨C_broad, hC_broad_pos, fun {δ} hδ0 hδ1 {D_coarse} hcoarse ↦ ?_⟩
  by_cases hsmall : δ ≤ (1 / 16 : ℝ) * K ^ (-(2 : ℝ))
  · -- Small-scale regime `δ ≤ (1/16) K⁻²`: dyadic grouping at `K⁻²`, coloring, broad–narrow.
    have hδK2_le1 : δ * K ^ 2 ≤ 1 := by
      have h1 : δ * K ^ 2 ≤ (1 / 16 : ℝ) * K ^ (-(2 : ℝ)) * K ^ 2 := by gcongr
      rw [mul_assoc, Real.rpow_neg hK_pos.le, Real.rpow_two,
        inv_mul_cancel₀ (sq_pos_of_pos hK_pos).ne', mul_one] at h1
      linarith
    have hcoarse' : HasBallCapDecoupling d (ENNReal.ofReal pc) (δ * K ^ 2) D_coarse := by
      rwa [min_eq_right hδK2_le1] at hcoarse
    intro S hS f hf
    let m : ℕ := dyadicLevel d (K ^ (-(2 : ℝ)))
    let T : Finset (EuclideanSpace ℝ (Fin (d - 1))) := dyadicReps S m
    let S_cell : EuclideanSpace ℝ (Fin (d - 1)) → Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
      fun c₀ ↦ S.filter fun c ↦ dyadicProj S m c = c₀
    let Col := Fin (d - 1) → Fin Mcol
    let colorOf : EuclideanSpace ℝ (Fin (d - 1)) → Col := fun c i ↦
      ⟨(dyadicCell m c i % (Mcol : ℤ)).toNat, by
        have h1 : 0 ≤ dyadicCell m c i % (Mcol : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hMcol_pos.ne')
        have h2 : dyadicCell m c i % (Mcol : ℤ) < (Mcol : ℤ) :=
          Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hMcol_pos)
        omega⟩
    let Tcol : Col → Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
      fun a ↦ T.filter fun c₀ ↦ colorOf c₀ = a
    have hT_sub_S : T ⊆ S := dyadicReps_subset S m
    have hScell_dist : ∀ c₀ ∈ T, ∀ c ∈ S_cell c₀, ‖c - c₀‖ ≤ (1 / 4 : ℝ) * K⁻¹ := by
      intro c₀ _ c hc
      have hfm := Finset.mem_filter.mp hc
      have hcell_eq : dyadicCell m c = dyadicCell m c₀ := by
        rw [← hfm.2, dyadicCell_dyadicProj hfm.1]
      have hdist := dyadicCell_dist_le hcell_eq
      have h2m := two_rpow_neg_dyadicLevel_le (d := d) (by omega)
        (by positivity : 0 < K ^ (-(2 : ℝ)))
      rw [hKinv] at h2m
      have hsqrt_le : ((d - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le d 1) (by norm_num)
      calc ‖c - c₀‖
          ≤ ((d - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := hdist
        _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * ((1 / (4 * (d : ℝ) ^ (1 / 2 : ℝ))) * K⁻¹) :=
            mul_le_mul hsqrt_le h2m (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) * K⁻¹ := by
            have hd_sqrt : (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
            field_simp [hd_sqrt]
    have hTcol_sep : ∀ a : Col, ∀ c₁ ∈ Tcol a, ∀ c₂ ∈ Tcol a, c₁ ≠ c₂ →
        4 * K⁻¹ ≤ ‖c₁ - c₂‖ := by
      intro a c₁ hc₁ c₂ hc₂ hne
      have hm1 := Finset.mem_filter.mp hc₁
      have hm2 := Finset.mem_filter.mp hc₂
      have hinj := dyadicCell_injOn_dyadicReps S m
      have hcell_ne : dyadicCell m c₁ ≠ dyadicCell m c₂ := fun heq ↦ hne (hinj hm1.1 hm2.1 heq)
      have hmod : ∀ i, dyadicCell m c₁ i % (Mcol : ℤ) = dyadicCell m c₂ i % (Mcol : ℤ) := fun i ↦ by
        have hval : (dyadicCell m c₁ i % (Mcol : ℤ)).toNat =
            (dyadicCell m c₂ i % (Mcol : ℤ)).toNat :=
          congrArg Fin.val (congrFun (hm1.2.trans hm2.2.symm) i)
        have hnn1 : 0 ≤ dyadicCell m c₁ i % (Mcol : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hMcol_pos.ne')
        have hnn2 : 0 ≤ dyadicCell m c₂ i % (Mcol : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hMcol_pos.ne')
        omega
      have hsep1 := dyadicCell_sep_of_mod_eq hMcol_ge2 hcell_ne hmod
      have hlow := lt_two_rpow_neg_dyadicLevel (d := d) (by omega)
        (by positivity : 0 < K ^ (-(2 : ℝ))) hK2_le1
      rw [hKinv] at hlow
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
      have hsqrt_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd_ge1 (by norm_num)
      have hM1 : 32 * (d : ℝ) ≤ (Mcol : ℝ) - 1 := by dsimp only [Mcol]; push_cast; linarith
      have hmul : 4 * K⁻¹ ≤ ((Mcol : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ)) := by
        calc 4 * K⁻¹ ≤ 4 * (d : ℝ) ^ (1 / 2 : ℝ) * K⁻¹ := by nlinarith [inv_pos.mpr hK_pos]
          _ = (32 * (d : ℝ)) * ((1 / (8 * (d : ℝ) ^ (1 / 2 : ℝ))) * K⁻¹) := by
              have hsq : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
                rw [← Real.rpow_add hd_pos]; norm_num
              field_simp [show (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 by positivity]
              nlinarith
          _ ≤ ((Mcol : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ)) :=
              mul_le_mul hM1 hlow.le (by positivity) (by linarith)
      exact hmul.trans hsep1
    -- Decompose `∑ c ∈ S, f c y` by color `a` and cell representative `c₀ ∈ Tcol a`.
    have hdecomp : (fun y ↦ ∑ c ∈ S, f c y) =
        ∑ a ∈ (Finset.univ : Finset Col), fun y ↦ ∑ c₀ ∈ Tcol a, ∑ c ∈ S_cell c₀, f c y := by
      ext y
      simp only [Finset.sum_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (g := dyadicProj S m)
        (fun c hc ↦ dyadicProj_mem_dyadicReps hc)]
      exact (Finset.sum_fiberwise_of_maps_to (g := colorOf) (fun _ _ ↦ Finset.mem_univ _)
        (fun c₀ ↦ ∑ c ∈ S_cell c₀, f c y)).symm
    have hcolor_bd : ∀ a : Col,
        eLpNorm (fun y ↦ ∑ c₀ ∈ Tcol a, ∑ c ∈ S_cell c₀, f c y) (ENNReal.ofReal pc) volume ≤
          ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
            finsetL2Norm (Tcol a) (fun c₀ ↦ finsetL2Norm (S_cell c₀)
              (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) +
          ENNReal.ofReal (Mass ^ (-(1 / pc)) * (cardB * K ^ (d : ℝ)) *
              (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-multiscaleExponent d s ε₁ γ)) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := fun a ↦
      broadNarrow_color_bound hd hK hδ0 hsmall hC_slab_pos hC_ms_pos hε_dim hcoarse'
        (hslab hK) (fun Sc hSc hdet fc hfc ↦ hmult hδ0 hδ1 Sc hSc hdet fc hfc)
        S hS (Tcol a)
        (fun c₀ hc₀ ↦ hS.1 c₀ (hT_sub_S (Finset.mem_filter.mp hc₀).1))
        (hTcol_sep a) S_cell
        (fun c₀ _ ↦ Finset.filter_subset _ _)
        (fun c₀ hc₀ ↦ hScell_dist c₀ (Finset.mem_filter.mp hc₀).1) f hf
    have hcard_Col : (Finset.univ : Finset Col).card = Ncol := by
      dsimp only [Col, Ncol]; simp [Fintype.card_pi, Fintype.card_fin]
    have hl2_collapse :
        finsetL2Norm (Finset.univ : Finset Col) (fun a ↦
          finsetL2Norm (Tcol a) (fun c₀ ↦ finsetL2Norm (S_cell c₀)
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume))) =
          finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal pc) volume) := by
      rw [finsetL2Norm_def, finsetL2Norm_def]
      congr 1
      have hsq1 : ∀ a : Col,
          finsetL2Norm (Tcol a) (fun c₀ ↦ finsetL2Norm (S_cell c₀)
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume)) ^ 2 =
            ∑ c₀ ∈ Tcol a, ∑ c ∈ S_cell c₀,
              eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume ^ 2 := by
        intro a
        rw [finsetL2Norm_def, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        rw [finsetL2Norm_def, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
      simp_rw [hsq1]
      rw [Finset.sum_fiberwise_of_maps_to (g := colorOf) (fun _ _ ↦ Finset.mem_univ _)
        (fun c₀ ↦ ∑ c ∈ S_cell c₀,
          eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume ^ 2)]
      exact Finset.sum_fiberwise_of_maps_to (g := dyadicProj S m)
        (fun c hc ↦ dyadicProj_mem_dyadicReps hc)
        (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal pc) volume ^ 2)
    calc eLpNorm (fun y ↦ ∑ c ∈ S, f c y) (ENNReal.ofReal pc) volume
        ≤ ∑ a ∈ (Finset.univ : Finset Col),
            eLpNorm (fun y ↦ ∑ c₀ ∈ Tcol a, ∑ c ∈ S_cell c₀, f c y)
              (ENNReal.ofReal pc) volume := by
          rw [hdecomp]; exact eLpNorm_sum_le hpc1_enn
      _ ≤ ∑ a ∈ (Finset.univ : Finset Col),
            (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
              finsetL2Norm (Tcol a) (fun c₀ ↦ finsetL2Norm (S_cell c₀)
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume)) +
            ENNReal.ofReal (Mass ^ (-(1 / pc)) * (cardB * K ^ (d : ℝ)) *
                (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-multiscaleExponent d s ε₁ γ)) *
              finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) :=
          Finset.sum_le_sum fun a _ ↦ hcolor_bd a
      _ = ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
            (∑ a ∈ (Finset.univ : Finset Col),
              finsetL2Norm (Tcol a) (fun c₀ ↦ finsetL2Norm (S_cell c₀)
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume))) +
          ((Finset.univ : Finset Col).card : ℝ≥0∞) *
            (ENNReal.ofReal (Mass ^ (-(1 / pc)) * (cardB * K ^ (d : ℝ)) *
                (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-multiscaleExponent d s ε₁ γ)) *
              finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) * D_coarse *
            (((Finset.univ : Finset Col).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal pc) volume)) +
          ENNReal.ofReal (C_broad * δ ^ (-multiscaleExponent d s ε₁ γ)) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_right ?_ _
            rw [← hl2_collapse]
            exact sum_le_sqrt_card_mul_finsetL2Norm _ _
          · rw [hcard_Col, ← mul_assoc, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            calc (Ncol : ℝ) * (Mass ^ (-(1 / pc)) * (cardB * K ^ (d : ℝ)) *
                    (cardB ^ d) ^ (1 / pc) * C_ms * δ ^ (-multiscaleExponent d s ε₁ γ))
                = C_broad_main * δ ^ (-multiscaleExponent d s ε₁ γ) := by
                  dsimp only [C_broad_main]; ring
              _ ≤ C_broad * δ ^ (-multiscaleExponent d s ε₁ γ) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = (ENNReal.ofReal (C_narrow * K ^ (2 * ε_dim)) * D_coarse +
            ENNReal.ofReal (C_broad * δ ^ (-multiscaleExponent d s ε₁ γ))) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal pc) volume) := by
          conv_rhs => rw [add_mul]
          congr 1
          rw [hcard_Col, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
          have hcoeff : ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
              ENNReal.ofReal ((Ncol : ℝ) ^ (1 / 2 : ℝ)) =
              ENNReal.ofReal (C_narrow * K ^ (2 * ε_dim)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [C_narrow]; ring
          calc _ = (ENNReal.ofReal ((C_slab + ((d : ℝ) + 4) ^ (d - 1)) * K ^ (2 * ε_dim)) *
                ENNReal.ofReal ((Ncol : ℝ) ^ (1 / 2 : ℝ))) * D_coarse *
                finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal pc) volume) := by ring
            _ = _ := by rw [hcoeff]
  · -- Large-scale regime `(1/16) K⁻² < δ ≤ 1`: trivial Cauchy–Schwarz absorbed into `C_broad`.
    have hgt : (1 / 16 : ℝ) * K ^ (-(2 : ℝ)) < δ := lt_of_not_ge hsmall
    have hγm_nn : 0 ≤ multiscaleExponent d s ε₁ γ := multiscaleExponent_nonneg d s hε₁.le hγ
    refine (hasBallCapDecoupling_trivial hpc1_enn hδ0 hδ1).mono ?_
    refine le_trans ?_ le_add_self
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_le : δ ^ (-((d - 1 : ℕ) : ℝ) / 2) ≤
        ((1 / 16 : ℝ) * K ^ (-(2 : ℝ))) ^ (-((d - 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le
        (by have : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have htriv_le : ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ) ≤
        C_broad_large := by
      dsimp only [C_broad_large]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by norm_num)
    have hδ_ge1 : (1 : ℝ) ≤ δ ^ (-multiscaleExponent d s ε₁ γ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
    calc ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)
        ≤ C_broad_large := htriv_le
      _ ≤ C_broad := le_max_right _ _
      _ = C_broad * 1 := (mul_one _).symm
      _ ≤ C_broad * δ ^ (-multiscaleExponent d s ε₁ γ) := by gcongr

end BroadNarrowStep

end MeasureTheory
