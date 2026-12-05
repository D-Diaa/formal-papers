module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceCorrection
import PaperLib.Analysis.NonlinearParabolicRegularity.OddReflection
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicMollifier

/-!
# Constant-Coefficient Half-Space Parabolic Schauder Estimate

Establishes `constant_coeff_halfSpace_estimate`: the constant-coefficient parabolic `C^{2,α}` a
priori estimate on `H_cl × [-1, 0]` for zero-initial, zero-Dirichlet solutions.

Symmetrizes the constant uniformly parabolic matrix `A` to `A_s`, applies a boundary-preserving
linear shear `S` to block-diagonalize `A_s` into its Schur-complement matrix `B`
(`B_{p, n-1} = B_{n-1, q} = 0` for `p, q ≠ n-1`), subtracts the normal-Hessian boundary correction
`W` from `exists_halfSpace_correction`, applies `oddReflect_parabolic_estimate`, adds back `W`,
and pulls back by `S⁻¹`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology
open scoped NNReal

section HalfSpaceConstant

variable {n : ℕ}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-! ### Section 1: Boundary-preserving shear and symmetric matrix entry bound -/

private def shearLinear (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i ↦ y i + c i * y (lastIdx hn)
  map_add' x y := by ext i; dsimp; ring
  map_smul' r x := by ext i; dsimp; ring
  invFun x := WithLp.toLp 2 fun i ↦ x i - c i * x (lastIdx hn)
  left_inv y := by ext i; dsimp; rw [hc_last]; ring
  right_inv x := by ext i; dsimp; rw [hc_last]; ring

private def shearEquiv (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (shearLinear hn c hc_last).toContinuousLinearEquiv

private lemma shearEquiv_apply (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    shearEquiv hn c hc_last y i = y i + c i * y (lastIdx hn) := rfl

private lemma shearEquiv_symm_apply (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (shearEquiv hn c hc_last).symm x i = x i - c i * x (lastIdx hn) := rfl

private lemma shearEquiv_last (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    shearEquiv hn c hc_last y (lastIdx hn) = y (lastIdx hn) := by
  rw [shearEquiv_apply, hc_last, zero_mul, add_zero]

private lemma shearEquiv_symm_last (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (shearEquiv hn c hc_last).symm x (lastIdx hn) = x (lastIdx hn) := by
  rw [shearEquiv_symm_apply, hc_last, zero_mul, sub_zero]

private lemma shearEquiv_single (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (p : Fin n) :
    shearEquiv hn c hc_last (EuclideanSpace.single p 1) =
      if p = lastIdx hn
      then EuclideanSpace.single (lastIdx hn) 1 + ∑ i : Fin n, c i • EuclideanSpace.single i 1
      else EuclideanSpace.single p 1 := by
  ext j
  by_cases hp : p = lastIdx hn
  · subst hp
    simp only [↓reduceIte, shearEquiv_apply, PiLp.add_apply, PiLp.single_apply,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp only [hp, ↓reduceIte, shearEquiv_apply, PiLp.single_apply]
    have hne : lastIdx hn ≠ p := Ne.symm hp
    simp [hne]

private lemma shearEquiv_norm_le (hn : 0 < n) {c : Fin n → ℝ} (hc_last : c (lastIdx hn) = 0)
    {M : ℝ} (hc : ∀ i, |c i| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    ‖shearEquiv hn c hc_last y‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ ∧
    ‖(shearEquiv hn c hc_last).symm y‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ := by
  let vc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  have hvc_le : ‖vc‖ ≤ (n : ℝ) * M := by
    have h1 : vc = ∑ i : Fin n, c i • EuclideanSpace.single i 1 := by
      ext j; simp [vc, Pi.single_apply]
    rw [h1]
    calc ‖∑ i : Fin n, c i • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin n, ‖c i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; exact hc i
      _ = (n : ℝ) * M := by simp
  have hyl : |y (lastIdx hn)| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (lastIdx hn)
  have hS : shearEquiv hn c hc_last y = y + y (lastIdx hn) • vc := by
    ext i; simp [shearEquiv_apply, vc, mul_comm]
  have hSi : (shearEquiv hn c hc_last).symm y = y - y (lastIdx hn) • vc := by
    ext i; simp [shearEquiv_symm_apply, vc, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hS]
    calc ‖y + y (lastIdx hn) • vc‖ ≤ ‖y‖ + ‖y (lastIdx hn) • vc‖ := norm_add_le _ _
      _ = ‖y‖ + |y (lastIdx hn)| * ‖vc‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖y‖ + ‖y‖ * ((n : ℝ) * M) :=
          add_le_add_right (mul_le_mul hyl hvc_le (norm_nonneg _) (norm_nonneg _)) _
      _ = (1 + (n : ℝ) * M) * ‖y‖ := by ring
  · rw [hSi]
    calc ‖y - y (lastIdx hn) • vc‖ ≤ ‖y‖ + ‖y (lastIdx hn) • vc‖ := norm_sub_le _ _
      _ = ‖y‖ + |y (lastIdx hn)| * ‖vc‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖y‖ + ‖y‖ * ((n : ℝ) * M) :=
          add_le_add_right (mul_le_mul hyl hvc_le (norm_nonneg _) (norm_nonneg _)) _
      _ = (1 + (n : ℝ) * M) * ‖y‖ := by ring

private lemma abs_symm_entry_le_Lam {A : Matrix (Fin n) (Fin n) ℝ} {Lam : ℝ}
    (hAsymm : ∀ i j, A i j = A j i)
    (hA0 : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ)
    (hALam : ∀ ξ : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (i j : Fin n) : |A i j| ≤ Lam := by
  have hLam_nn : 0 ≤ Lam := by
    have h1 := (hA0 (EuclideanSpace.single i 1)).trans (hALam (EuclideanSpace.single i 1))
    rw [PiLp.norm_single, norm_one, one_pow, mul_one] at h1; exact h1
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hnorm_add : ‖ei + ej‖ ^ 2 ≤ 4 := by
    have h1 : ‖ei + ej‖ ≤ 2 := (norm_add_le ei ej).trans (by simp [ei, ej]; norm_num)
    nlinarith [norm_nonneg (ei + ej)]
  have hnorm_sub : ‖ei - ej‖ ^ 2 ≤ 4 := by
    have h1 : ‖ei - ej‖ ≤ 2 := (norm_sub_le ei ej).trans (by simp [ei, ej]; norm_num)
    nlinarith [norm_nonneg (ei - ej)]
  have hq : ∀ s : ℝ,
      A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) =
        A i i + 2 * s * A i j + s ^ 2 * A j j := by
    intro s
    rw [toQuadraticForm'_eq_doubleSum]
    have hsum : ∀ p q : Fin n,
        A p q * (ei + s • ej) p * (ei + s • ej) q =
          A p q * ei p * ei q + s * (A p q * ei p * ej q) + s * (A p q * ej p * ei q) +
          s ^ 2 * (A p q * ej p * ej q) := fun p q ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hsum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ p : Fin n, ∑ q : Fin n, A p q * ei p * ei q = A i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [ei]
        · intro q _ hq; simp [ei, hq]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [ei, hp]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hs2 : ∑ p : Fin n, ∑ q : Fin n, A p q * ei p * ej q = A i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [ei, ej]
        · intro q _ hq; simp [ej, hq]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [ei, hp]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hs3 : ∑ p : Fin n, ∑ q : Fin n, A p q * ej p * ei q = A j i := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp [ei, ej]
        · intro q _ hq; simp [ei, hq]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [ej, hp]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hs4 : ∑ p : Fin n, ∑ q : Fin n, A p q * ej p * ej q = A j j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro q _ hq; simp [ej, hq]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [ej, hp]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs1, hs2, hs3, hs4, hAsymm j i]; ring
  have hp_lo := hA0 (ei + (1 : ℝ) • ej)
  have hp_hi : A.toQuadraticForm' (ei + (1 : ℝ) • ej : EuclideanSpace ℝ (Fin n)) ≤ Lam * 4 :=
    (hALam (ei + (1 : ℝ) • ej)).trans
      (by rw [one_smul]; exact mul_le_mul_of_nonneg_left hnorm_add hLam_nn)
  have hm_lo := hA0 (ei + (-1 : ℝ) • ej)
  have hm_hi : A.toQuadraticForm' (ei + (-1 : ℝ) • ej : EuclideanSpace ℝ (Fin n)) ≤ Lam * 4 :=
    (hALam (ei + (-1 : ℝ) • ej)).trans (by
      rw [neg_smul, one_smul, ← sub_eq_add_neg]; exact mul_le_mul_of_nonneg_left hnorm_sub hLam_nn)
  rw [hq 1] at hp_lo hp_hi
  rw [hq (-1)] at hm_lo hm_hi
  rw [abs_le]; constructor <;> linarith

/-! ### Section 2: Shear block-diagonalization and constant-coefficient half-space estimate -/

/-- Symmetrizes `A` and constructs the shear vector `c` and block-diagonal matrix `B` with
ellipticity `(lam / K_S², Lam * K_S²)` and exact pulled-back Hessian trace identity. -/
private lemma exists_shear_block_diag (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧ A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    let K_S : ℝ := 1 + (n : ℝ) * (Lam / lam)
    let lam_B : ℝ := lam / K_S ^ 2
    let Lam_B : ℝ := Lam * K_S ^ 2
    ∃ (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) (B : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, |c i| ≤ Lam / lam) ∧
      (∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0) ∧
      (∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0) ∧
      lam ≤ B (lastIdx hn) (lastIdx hn) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2) ∧
      (∀ p q, |B p q| ≤ Lam_B) ∧
      ∀ (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        (∀ v₁ v₂, H v₁ v₂ = H v₂ v₁) →
        ∑ p, ∑ q, B p q *
          H (shearEquiv hn c hc_last (EuclideanSpace.single p 1))
            (shearEquiv hn c hc_last (EuclideanSpace.single q 1)) =
        ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro K_S lam_B Lam_B
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  have hKS_ge1 : 1 ≤ K_S := by
    dsimp only [K_S]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (Lam / lam) by positivity]
  have hKS_pos : 0 < K_S := by linarith
  have hlamB_pos : 0 < lam_B := by positivity
  let As : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (A i j + A j i) / 2
  have hAs_symm : ∀ i j, As i j = As j i := fun i j ↦ by simp [As, add_comm]
  have hAs_quad : ∀ ξ : EuclideanSpace ℝ (Fin n), As.toQuadraticForm' ξ = A.toQuadraticForm' ξ := by
    intro ξ
    rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, A j i * ξ i * ξ j =
        ∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, As i j * ξ i * ξ j =
        (∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j +
          ∑ i : Fin n, ∑ j : Fin n, A j i * ξ i * ξ j) / 2 := by
      have hterm : ∀ i j : Fin n,
          As i j * ξ i * ξ j = (A i j * ξ i * ξ j) / 2 + (A j i * ξ i * ξ j) / 2 :=
        fun i j ↦ by simp only [As, Matrix.of_apply]; ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, add_div]
    rw [h2, h1]; ring
  have hAs_lam : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ As.toQuadraticForm' ξ :=
    fun ξ ↦ by rw [hAs_quad]; exact (hA ξ).1
  have hAs_Lam : ∀ ξ : EuclideanSpace ℝ (Fin n), As.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ ↦ by rw [hAs_quad]; exact (hA ξ).2
  have hAs_entry : ∀ i j, |As i j| ≤ Lam := fun i j ↦
    abs_symm_entry_le_Lam hAs_symm
      (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hAs_lam ξ)) hAs_Lam i j
  have hAs_ll : lam ≤ As (lastIdx hn) (lastIdx hn) := by
    have h1 := hAs_lam (EuclideanSpace.single (lastIdx hn) 1)
    rw [PiLp.norm_single, norm_one, one_pow, mul_one, toQuadraticForm'_eq_doubleSum] at h1
    rw [Finset.sum_eq_single (lastIdx hn)] at h1
    · rw [Finset.sum_eq_single (lastIdx hn)] at h1
      · simpa using h1
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAs_ll_pos : 0 < As (lastIdx hn) (lastIdx hn) := hlam.trans_le hAs_ll
  let c : Fin n → ℝ := fun i ↦
    if i = lastIdx hn then 0 else As i (lastIdx hn) / As (lastIdx hn) (lastIdx hn)
  have hc_last : c (lastIdx hn) = 0 := by simp [c]
  have hc_bd : ∀ i, |c i| ≤ Lam / lam := fun i ↦ by
    dsimp only [c]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_of_pos hAs_ll_pos]
      exact div_le_div₀ hLam_pos.le (hAs_entry i (lastIdx hn)) hlam hAs_ll
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q ↦
    As p q - c p * As (lastIdx hn) q - c q * As p (lastIdx hn) +
      c p * c q * As (lastIdx hn) (lastIdx hn)
  have hB_off_r : ∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0 := fun p hp ↦ by
    simp only [B, Matrix.of_apply, zero_mul, sub_zero, c, hp, ↓reduceIte]
    field_simp [hAs_ll_pos.ne']; ring
  have hB_off_l : ∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0 := fun q hq ↦ by
    simp only [B, Matrix.of_apply, zero_mul, sub_zero, add_zero, c, hq, ↓reduceIte,
      hAs_symm (lastIdx hn) q]
    field_simp [hAs_ll_pos.ne']; ring
  have hB_ll : B (lastIdx hn) (lastIdx hn) = As (lastIdx hn) (lastIdx hn) := by
    simp [B, hc_last]
  have hB_ellip : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2 := by
    intro ξ
    let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if i = lastIdx hn then ξ (lastIdx hn) - ∑ p : Fin n, c p * ξ p else ξ i
    have hB_eq : B.toQuadraticForm' ξ = As.toQuadraticForm' η := by
      rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum]
      have hη_split : ∀ i : Fin n,
          η i = ξ i - (if i = lastIdx hn then ∑ p : Fin n, c p * ξ p else 0) :=
        fun i ↦ by dsimp only [η]; split_ifs with h <;> simp [h]
      have hLHS : ∑ p : Fin n, ∑ q : Fin n, B p q * ξ p * ξ q =
          (∑ p, ∑ q, As p q * ξ p * ξ q) -
          (∑ p, c p * ξ p) * (∑ q, As (lastIdx hn) q * ξ q) -
          (∑ q, c q * ξ q) * (∑ p, As p (lastIdx hn) * ξ p) +
          As (lastIdx hn) (lastIdx hn) * (∑ p, c p * ξ p) * (∑ q, c q * ξ q) := by
        simp only [B, Matrix.of_apply]
        have hterm : ∀ p q : Fin n,
            (As p q - c p * As (lastIdx hn) q - c q * As p (lastIdx hn) +
              c p * c q * As (lastIdx hn) (lastIdx hn)) * ξ p * ξ q =
            As p q * ξ p * ξ q - (c p * ξ p) * (As (lastIdx hn) q * ξ q) -
            (c q * ξ q) * (As p (lastIdx hn) * ξ p) +
            (As (lastIdx hn) (lastIdx hn) * (c p * ξ p)) * (c q * ξ q) := fun p q ↦ by ring
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
      have hRHS : ∑ i : Fin n, ∑ j : Fin n, As i j * η i * η j =
          (∑ i, ∑ j, As i j * ξ i * ξ j) -
          (∑ p, c p * ξ p) * (∑ j, As (lastIdx hn) j * ξ j) -
          (∑ p, c p * ξ p) * (∑ i, As i (lastIdx hn) * ξ i) +
          As (lastIdx hn) (lastIdx hn) * (∑ p, c p * ξ p) * (∑ p, c p * ξ p) := by
        let s : ℝ := ∑ p : Fin n, c p * ξ p
        have hterm : ∀ i j : Fin n,
            As i j * η i * η j =
              As i j * ξ i * ξ j -
              (if i = lastIdx hn then s * (As (lastIdx hn) j * ξ j) else 0) -
              (if j = lastIdx hn then s * (As i (lastIdx hn) * ξ i) else 0) +
              (if i = lastIdx hn ∧ j = lastIdx hn
                then As (lastIdx hn) (lastIdx hn) * s * s else 0) := by
          intro i j; rw [hη_split i, hη_split j]
          by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn <;>
            simp [hi, hj, s] <;> ring
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = lastIdx hn then s * (As (lastIdx hn) j * ξ j) else 0) =
            s * ∑ j : Fin n, As (lastIdx hn) j * ξ j := by
          rw [Finset.sum_eq_single (lastIdx hn)]
          · simp [Finset.mul_sum]
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ i : Fin n, ∑ j : Fin n,
            (if j = lastIdx hn then s * (As i (lastIdx hn) * ξ i) else 0) =
            s * ∑ i : Fin n, As i (lastIdx hn) * ξ i := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        have hs3 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = lastIdx hn ∧ j = lastIdx hn
              then As (lastIdx hn) (lastIdx hn) * s * s else 0) =
            As (lastIdx hn) (lastIdx hn) * s * s := by
          rw [Finset.sum_eq_single (lastIdx hn)]
          · rw [Finset.sum_eq_single (lastIdx hn)]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2, hs3]
      rw [hLHS, hRHS]
    have hsum_c : ∀ v : EuclideanSpace ℝ (Fin n),
        |∑ p : Fin n, c p * v p| ≤ (n : ℝ) * (Lam / lam) * ‖v‖ := fun v ↦ by
      calc |∑ p : Fin n, c p * v p| ≤ ∑ p : Fin n, |c p * v p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin n, (Lam / lam) * ‖v‖ := Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hc_bd p) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p)
                (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (Lam / lam) * ‖v‖ := by simp [mul_assoc]
    have hη_le : ‖η‖ ≤ K_S * ‖ξ‖ := by
      have heq : η = ξ - (∑ p : Fin n, c p * ξ p) • EuclideanSpace.single (lastIdx hn) 1 := by
        ext i; dsimp only [η]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hi : i = lastIdx hn <;> simp [hi]
      rw [heq]
      calc ‖ξ - (∑ p : Fin n, c p * ξ p) • EuclideanSpace.single (lastIdx hn) 1‖
          ≤ ‖ξ‖ + ‖(∑ p : Fin n, c p * ξ p) • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ :=
            norm_sub_le _ _
        _ = ‖ξ‖ + |∑ p : Fin n, c p * ξ p| := by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ ‖ξ‖ + (n : ℝ) * (Lam / lam) * ‖ξ‖ := add_le_add_right (hsum_c ξ) _
        _ = K_S * ‖ξ‖ := by dsimp only [K_S]; ring
    have hξ_le : ‖ξ‖ ≤ K_S * ‖η‖ := by
      have hcs : ∑ p : Fin n, c p * η p = ∑ p : Fin n, c p * ξ p := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [η]; split_ifs with hp
        · rw [hp, hc_last, zero_mul, zero_mul]
        · rfl
      have heq : ξ = η + (∑ p : Fin n, c p * η p) • EuclideanSpace.single (lastIdx hn) 1 := by
        rw [hcs]; ext i; dsimp only [η]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hi : i = lastIdx hn <;> simp [hi]
      rw [heq]
      calc ‖η + (∑ p : Fin n, c p * η p) • EuclideanSpace.single (lastIdx hn) 1‖
          ≤ ‖η‖ + ‖(∑ p : Fin n, c p * η p) • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ :=
            norm_add_le _ _
        _ = ‖η‖ + |∑ p : Fin n, c p * η p| := by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ ‖η‖ + (n : ℝ) * (Lam / lam) * ‖η‖ := add_le_add_right (hsum_c η) _
        _ = K_S * ‖η‖ := by dsimp only [K_S]; ring
    rw [hB_eq]
    refine ⟨?_, ?_⟩
    · have hsq : ‖ξ‖ ^ 2 ≤ K_S ^ 2 * ‖η‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le 2; rwa [mul_pow] at h1
      have h2 := hAs_lam η
      dsimp only [lam_B]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K_S ^ 2)]
      nlinarith only [hsq, h2, hlam]
    · have hsq : ‖η‖ ^ 2 ≤ K_S ^ 2 * ‖ξ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg η) hη_le 2; rwa [mul_pow] at h1
      exact (hAs_Lam η).trans (by dsimp only [Lam_B]; nlinarith only [hsq, hLam_pos])
  have hB_entry : ∀ p q, |B p q| ≤ Lam_B := fun p q ↦
    abs_symm_entry_le_Lam
      (fun i j ↦ by simp only [B, Matrix.of_apply, hAs_symm i j, hAs_symm (lastIdx hn) j,
        hAs_symm i (lastIdx hn)]; ring)
      (fun ξ ↦ (by positivity : 0 ≤ lam_B * ‖ξ‖ ^ 2).trans (hB_ellip ξ).1)
      (fun ξ ↦ (hB_ellip ξ).2) p q
  refine ⟨c, hc_last, B, hc_bd, hB_off_r, hB_off_l, by rwa [hB_ll], hB_ellip, hB_entry, ?_⟩
  intro H hH_symm
  have hsymm_A : ∑ i : Fin n, ∑ j : Fin n,
      A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ i : Fin n, ∑ j : Fin n,
        As i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hswap : ∑ i : Fin n, ∑ j : Fin n,
        A j i * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ i : Fin n, ∑ j : Fin n,
          A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hH_symm]
    have hterm : ∀ i j : Fin n,
        As i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) / 2 +
          (A j i * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) / 2 :=
      fun i j ↦ by simp only [As, Matrix.of_apply]; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hswap]; ring
  rw [hsymm_A]
  let Hmat : Fin n → Fin n → ℝ := fun i j ↦
    H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hB_exp : ∀ p q : Fin n,
      B p q * H (shearEquiv hn c hc_last (EuclideanSpace.single p 1))
        (shearEquiv hn c hc_last (EuclideanSpace.single q 1)) =
        (if p = lastIdx hn ∧ q = lastIdx hn then
          As (lastIdx hn) (lastIdx hn) *
            (Hmat (lastIdx hn) (lastIdx hn) +
              (∑ i, c i * Hmat i (lastIdx hn)) + (∑ j, c j * Hmat (lastIdx hn) j) +
              ∑ i, ∑ j, c i * c j * Hmat i j) else 0) +
        (if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then
          (As p q - c p * c q * As (lastIdx hn) (lastIdx hn)) * Hmat p q else 0) := by
    intro p q
    by_cases hp : p = lastIdx hn <;> by_cases hq : q = lastIdx hn
    · subst hp; subst hq
      have hS_l : shearEquiv hn c hc_last (EuclideanSpace.single (lastIdx hn) 1) =
          EuclideanSpace.single (lastIdx hn) 1 +
            ∑ i : Fin n, c i • EuclideanSpace.single i 1 := by
        simpa using shearEquiv_single hn c hc_last (lastIdx hn)
      simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, add_zero, hB_ll, hS_l]
      congr 1
      simp only [map_add, add_apply, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum, Hmat]
      rw [← add_assoc]; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [hp, hq, hB_off_l q hq]
    · simp [hp, hq, hB_off_r p hp]
    · have hS_p : shearEquiv hn c hc_last (EuclideanSpace.single p 1) =
          EuclideanSpace.single p 1 := by simpa [hp] using shearEquiv_single hn c hc_last p
      have hS_q : shearEquiv hn c hc_last (EuclideanSpace.single q 1) =
          EuclideanSpace.single q 1 := by simpa [hq] using shearEquiv_single hn c hc_last q
      simp only [hp, hq, and_self, ↓reduceIte, zero_add, hS_p, hS_q, ne_eq, not_false_eq_true]
      have hBpq : B p q = As p q - c p * c q * As (lastIdx hn) (lastIdx hn) := by
        simp only [B, Matrix.of_apply, c, hp, hq, ↓reduceIte, hAs_symm (lastIdx hn) q]
        field_simp [hAs_ll_pos.ne']; ring
      rw [hBpq]
  simp_rw [hB_exp, Finset.sum_add_distrib]
  have h1 : ∑ p : Fin n, ∑ q : Fin n,
      (if p = lastIdx hn ∧ q = lastIdx hn then
        As (lastIdx hn) (lastIdx hn) *
          (Hmat (lastIdx hn) (lastIdx hn) +
            (∑ i, c i * Hmat i (lastIdx hn)) + (∑ j, c j * Hmat (lastIdx hn) j) +
            ∑ i, ∑ j, c i * c j * Hmat i j) else 0) =
      As (lastIdx hn) (lastIdx hn) * Hmat (lastIdx hn) (lastIdx hn) +
      (∑ i : Fin n, if i ≠ lastIdx hn then As i (lastIdx hn) * Hmat i (lastIdx hn) else 0) +
      (∑ j : Fin n, if j ≠ lastIdx hn then As (lastIdx hn) j * Hmat (lastIdx hn) j else 0) +
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ lastIdx hn ∧ j ≠ lastIdx hn then
          c i * c j * As (lastIdx hn) (lastIdx hn) * Hmat i j else 0 := by
    rw [Finset.sum_eq_single (lastIdx hn)]
    · rw [Finset.sum_eq_single (lastIdx hn)]
      · simp only [and_self, ↓reduceIte, mul_add, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = lastIdx hn
          · simp [hi, hc_last]
          · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, c]
            field_simp [hAs_ll_pos.ne']
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = lastIdx hn
          · simp [hj, hc_last]
          · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte, c, hAs_symm (lastIdx hn) j]
            field_simp [hAs_ll_pos.ne']
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn
          · simp [hi, hj, hc_last]
          · simp [hi, hc_last]
          · simp [hj, hc_last]
          · simp only [hi, hj, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ p : Fin n, ∑ q : Fin n,
      (if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then
        (As p q - c p * c q * As (lastIdx hn) (lastIdx hn)) * Hmat p q else 0) =
      (∑ p : Fin n, ∑ q : Fin n,
        if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then As p q * Hmat p q else 0) -
      ∑ p : Fin n, ∑ q : Fin n,
        if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then
          c p * c q * As (lastIdx hn) (lastIdx hn) * Hmat p q else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  have h3 : ∑ p : Fin n, ∑ q : Fin n, As p q * Hmat p q =
      As (lastIdx hn) (lastIdx hn) * Hmat (lastIdx hn) (lastIdx hn) +
      (∑ i : Fin n, if i ≠ lastIdx hn then As i (lastIdx hn) * Hmat i (lastIdx hn) else 0) +
      (∑ j : Fin n, if j ≠ lastIdx hn then As (lastIdx hn) j * Hmat (lastIdx hn) j else 0) +
      ∑ p : Fin n, ∑ q : Fin n,
        if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then As p q * Hmat p q else 0 := by
    have hdecomp : ∀ p q : Fin n, As p q * Hmat p q =
        (if p = lastIdx hn ∧ q = lastIdx hn then As p q * Hmat p q else 0) +
        (if p ≠ lastIdx hn ∧ q = lastIdx hn then As p q * Hmat p q else 0) +
        (if p = lastIdx hn ∧ q ≠ lastIdx hn then As p q * Hmat p q else 0) +
        (if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then As p q * Hmat p q else 0) := by
      intro p q; by_cases hp : p = lastIdx hn <;> by_cases hq : q = lastIdx hn <;> simp [hp, hq]
    have hsum_eq : ∑ p : Fin n, ∑ q : Fin n, As p q * Hmat p q =
        ∑ p : Fin n, ∑ q : Fin n,
          ((if p = lastIdx hn ∧ q = lastIdx hn then As p q * Hmat p q else 0) +
          (if p ≠ lastIdx hn ∧ q = lastIdx hn then As p q * Hmat p q else 0) +
          (if p = lastIdx hn ∧ q ≠ lastIdx hn then As p q * Hmat p q else 0) +
          (if p ≠ lastIdx hn ∧ q ≠ lastIdx hn then As p q * Hmat p q else 0)) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hdecomp p q
    rw [hsum_eq]
    simp only [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl
    · rw [Finset.sum_eq_single (lastIdx hn)]
      · rw [Finset.sum_eq_single (lastIdx hn)]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (lastIdx hn)]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (lastIdx hn)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3]; ring

/-- **Constant-coefficient half-space parabolic `C^{2,α}` a priori estimate.**
For every constant uniformly parabolic matrix `A` and every sufficiently regular function `w` on
`H_cl × [-1, 0]` vanishing at `t = -1` and on `{y_{n-1} = 0}` with zero initial RHS on the boundary,
the `α`-Hölder seminorms of `D²w` and `∂_t w` on `H_cl × [-1, 0]` are bounded by
`C_hs(n, α, lam, Lam) * (M_F + H_F)`. -/
theorem constant_coeff_halfSpace_estimate (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_hs > 0,
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}
        {w dtw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {Dw : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
        {D2w : EuclideanSpace ℝ (Fin n) → ℝ →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
        {Mw Hw M_F H_F : ℝ},
        0 ≤ Hw → 0 ≤ M_F → 0 ≤ H_F →
        let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        let H_cl : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y i_last}
        let H_op : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y i_last}
        (∀ ξ : EuclideanSpace ℝ (Fin n),
          lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧ A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ y ∈ H_cl, w y (-1) = 0) →
        (∀ y ∈ H_cl, y i_last = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
          w y t = 0 ∧ dtw y t = 0 ∧
          (∀ p, p ≠ i_last → Dw y t (EuclideanSpace.single p 1) = 0) ∧
          (∀ p q, p ≠ i_last → q ≠ i_last →
            D2w y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0)) →
        (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ w x t) (Dw y t) y) →
        (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ Dw x t) (D2w y t) y) →
        (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt (w y) (dtw y t) (Icc (-1) 0) t) →
        (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0, ∀ v₁ v₂, D2w y t v₁ v₂ = D2w y t v₂ v₁) →
        (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0,
          |w y t| ≤ Mw ∧ ‖Dw y t‖ ≤ Mw ∧ ‖D2w y t‖ ≤ Mw ∧ |dtw y t| ≤ Mw) →
        (∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
          let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
          |w y₁ t₁ - w y₂ t₂| ≤ Hw * dα ∧ ‖Dw y₁ t₁ - Dw y₂ t₂‖ ≤ Hw * dα ∧
          ‖D2w y₁ t₁ - D2w y₂ t₂‖ ≤ Hw * dα ∧ |dtw y₁ t₁ - dtw y₂ t₂| ≤ Hw * dα) →
        let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
          dtw y t -
            ∑ i, ∑ j, A i j * D2w y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (∀ y ∈ H_cl, y i_last = 0 → F y (-1) = 0) →
        (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0, |F y t| ≤ M_F) →
        (∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
          |F y₁ t₁ - F y₂ t₂| ≤ H_F * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) →
        ∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
          ‖D2w y₁ t₁ - D2w y₂ t₂‖ + |dtw y₁ t₁ - dtw y₂ t₂| ≤
            C_hs * (M_F + H_F) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  let K_S : ℝ := 1 + (n : ℝ) * (Lam / lam)
  have hKS_ge1 : 1 ≤ K_S := by
    dsimp only [K_S]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (Lam / lam) by positivity]
  have hKS_pos : 0 < K_S := by linarith
  let lam_B : ℝ := lam / K_S ^ 2
  let Lam_B : ℝ := Lam * K_S ^ 2
  have hlamB_pos : 0 < lam_B := by positivity
  obtain ⟨C_corr, hCcorr_pos, hcorr⟩ := exists_halfSpace_correction (n := n) hn hα hα1
  obtain ⟨C_ref₀, hCref₀_pos, href₀⟩ :=
    PaperLib.Analysis.NonlinearParabolicRegularity.oddReflect_parabolic_estimate hn hα hα1
      (Lam_B := Lam_B) hlamB_pos
  let C_ref : ℝ := 2 * C_ref₀
  have hCref_pos : 0 < C_ref := by positivity
  let C_opB : ℝ := 1 + (n : ℝ) ^ 2 * Lam_B
  let C_tot : ℝ := (C_ref * (1 + 2 * C_opB * C_corr / lam) + 2 * (C_corr / lam)) * K_S ^ 2 *
    (K_S ^ (α : ℝ) + 1) * (K_S ^ (α : ℝ) + 1)
  refine ⟨C_tot + 1, by positivity, ?_⟩
  intro A w dtw Dw D2w Mw Hw M_F H_F hHw hMF hHF i_last H_cl H_op
    hA hw_init hw_bdy hDw_fd hD2w_fd hdt_fd hD2_symm hsup hhold F hF_init hF_bd hF_h
  have hil_eq : i_last = lastIdx hn := Fin.ext (lastIdx_val hn).symm
  dsimp only [H_cl, H_op] at *
  simp only [hil_eq] at *
  -- Step 1: Symmetrize `A` and construct the shear `S` and block-diagonal matrix `B`.
  obtain ⟨c, hc_last, B, hc_bd, hB_off_r, hB_off_l, hBll_ge, hB_ellip, hB_entry, hB_trace⟩ :=
    exists_shear_block_diag hn hlam hLam A hA
  let S := shearEquiv hn c hc_last
  have hS_norm : ∀ y, ‖S y‖ ≤ K_S * ‖y‖ := fun y ↦ (shearEquiv_norm_le hn hc_last hc_bd y).1
  have hSi_norm : ∀ x, ‖S.symm x‖ ≤ K_S * ‖x‖ := fun x ↦ (shearEquiv_norm_le hn hc_last hc_bd x).2
  have hS_dist : ∀ y₁ y₂ t₁ t₂,
      parabolicDist (S y₁, t₁) (S y₂, t₂) ≤ K_S * parabolicDist (y₁, t₁) (y₂, t₂) := by
    intro y₁ y₂ t₁ t₂
    rw [parabolicDist_def, parabolicDist_def, ← map_sub]
    have h1 := hS_norm (y₁ - y₂)
    have h2 : Real.sqrt |t₁ - t₂| ≤ K_S * Real.sqrt |t₁ - t₂| :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hKS_ge1
    linarith
  have hSi_dist : ∀ x₁ x₂ t₁ t₂,
      parabolicDist (S.symm x₁, t₁) (S.symm x₂, t₂) ≤ K_S * parabolicDist (x₁, t₁) (x₂, t₂) := by
    intro x₁ x₂ t₁ t₂
    rw [parabolicDist_def, parabolicDist_def, ← map_sub]
    have h1 := hSi_norm (x₁ - x₂)
    have h2 : Real.sqrt |t₁ - t₂| ≤ K_S * Real.sqrt |t₁ - t₂| :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hKS_ge1
    linarith
  -- Step 2: Pull back `w` by `S` to `ũ(y, t) = w(S y, t)` and verify its PDE with `B`.
  let ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ w (S y) t
  let dtut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ dtw (S y) t
  let Dut : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    (Dw (S y) t).comp S.toContinuousLinearMap
  let D2ut : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    ((ContinuousLinearMap.compL ℝ _ _ _).flip S.toContinuousLinearMap).comp
      ((D2w (S y) t).comp S.toContinuousLinearMap)
  have hD2ut_apply : ∀ y t v₁ v₂, D2ut y t v₁ v₂ = D2w (S y) t (S v₁) (S v₂) := fun _ _ _ _ ↦ rfl
  have hB_pde : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      dtut y t -
        ∑ p, ∑ q, B p q * D2ut y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        F (S y) t := by
    intro y hy t ht
    have hSy : 0 ≤ (S y) (lastIdx hn) := by rwa [shearEquiv_last]
    dsimp only [dtut, F]
    congr 1
    simpa only [hD2ut_apply, S] using hB_trace (D2w (S y) t) (hD2_symm (S y) hSy t ht)
  -- Step 3: Build correction `W` for `g(y, t) := -F(S y, t) / B_{ll}` and subtract from `ũ`.
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ -F (S y) t / B (lastIdx hn) (lastIdx hn)
  have hBll_pos : 0 < B (lastIdx hn) (lastIdx hn) := hlam.trans_le hBll_ge
  have hg_init : ∀ y, y (lastIdx hn) = 0 → g y (-1) = 0 := fun y hy ↦ by
    have hSy0 : (S y) (lastIdx hn) = 0 := by rw [shearEquiv_last, hy]
    have hF0 : F (S y) (-1) = 0 := hF_init (S y) hSy0.ge hSy0
    simp [g, hF0]
  have hg_bd : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, |g y t| ≤ M_F / lam := by
    intro y hy t ht
    have hSy : 0 ≤ (S y) (lastIdx hn) := by rw [shearEquiv_last, hy]
    rw [show |g y t| = |F (S y) t| / B (lastIdx hn) (lastIdx hn) by
      simp [g, abs_div, abs_neg, abs_of_pos hBll_pos]]
    exact div_le_div₀ hMF (hF_bd (S y) hSy t ht) hlam hBll_ge
  have hg_h : ∀ y₁, y₁ (lastIdx hn) = 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, y₂ (lastIdx hn) = 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        |g y₁ t₁ - g y₂ t₂| ≤
          (H_F * K_S ^ (α : ℝ) / lam) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
    have hSy₁ : 0 ≤ (S y₁) (lastIdx hn) := by rw [shearEquiv_last, hy₁]
    have hSy₂ : 0 ≤ (S y₂) (lastIdx hn) := by rw [shearEquiv_last, hy₂]
    have hsub : |g y₁ t₁ - g y₂ t₂| =
        |F (S y₁) t₁ - F (S y₂) t₂| / B (lastIdx hn) (lastIdx hn) := by
      dsimp only [g]
      rw [← sub_div, abs_div, abs_of_pos hBll_pos,
        show -F (S y₁) t₁ - -F (S y₂) t₂ = -(F (S y₁) t₁ - F (S y₂) t₂) by ring, abs_neg]
    rw [hsub]
    calc |F (S y₁) t₁ - F (S y₂) t₂| / B (lastIdx hn) (lastIdx hn)
        ≤ (H_F * parabolicDist (S y₁, t₁) (S y₂, t₂) ^ (α : ℝ)) / lam :=
          div_le_div₀ (mul_nonneg hHF (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
            (hF_h (S y₁) hSy₁ t₁ ht₁ (S y₂) hSy₂ t₂ ht₂) hlam hBll_ge
      _ ≤ (H_F * (K_S * parabolicDist (y₁, t₁) (y₂, t₂)) ^ (α : ℝ)) / lam :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (parabolicDist_nonneg _ _) (hS_dist y₁ y₂ t₁ t₂)
              (NNReal.coe_nonneg α))
            hHF) hlam.le
      _ = (H_F * K_S ^ (α : ℝ) / lam) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
          rw [Real.mul_rpow hKS_pos.le (parabolicDist_nonneg _ _)]; ring
  have hlast_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
    Fin.ext (lastIdx_val hn).symm
  obtain ⟨W, DW, D2W, dtW, hW_init, hW_bdy, hDW_fd, hD2W_fd, hdtW_fd, hW_sup, hW_h⟩ :=
    hcorr (g := g) (M_g := M_F / lam) (H_g := H_F * K_S ^ (α : ℝ) / lam)
      (by positivity) (by positivity)
      (by simpa only [← hlast_eq] using hg_init)
      (by simpa only [← hlast_eq] using hg_bd)
      (by simpa only [← hlast_eq] using hg_h)
  simp only [hlast_eq] at hW_init hW_bdy hDW_fd hD2W_fd hdtW_fd hW_sup hW_h
  let BW : ℝ := C_corr * (M_F / lam + H_F * K_S ^ (α : ℝ) / lam)
  have hBW_nn : 0 ≤ BW := by positivity
  -- Step 4: Form `z := ũ - W` and apply `oddReflect_parabolic_estimate`.
  let z : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ ut y t - W y t
  let dtz : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ dtut y t - dtW y t
  let Dz : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    Dut y t - DW y t
  let D2z : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    D2ut y t - D2W y t
  have hS_opnorm : ‖S.toContinuousLinearMap‖ ≤ K_S :=
    ContinuousLinearMap.opNorm_le_bound _ hKS_pos.le hS_norm
  have hz_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
      z y t = 0 ∧ dtz y t = 0 ∧
      (∀ p, p ≠ lastIdx hn → Dz y t (EuclideanSpace.single p 1) = 0) ∧
      (∀ p q, (p ≠ lastIdx hn ∧ q ≠ lastIdx hn) ∨ (p = lastIdx hn ∧ q = lastIdx hn) →
        D2z y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0) := by
    intro y hy t ht
    have hSy0 : (S y) (lastIdx hn) = 0 := by rw [shearEquiv_last, hy]
    have hwb := hw_bdy (S y) hSy0.ge hSy0 t ht
    have hWb := hW_bdy y hy.ge hy t ht
    have hD2ut_tan : ∀ p q, p ≠ lastIdx hn → q ≠ lastIdx hn →
        D2ut y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0 := fun p q hp hq ↦ by
      have hS_p : S (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 := by
        simpa [S, hp] using shearEquiv_single hn c hc_last p
      have hS_q : S (EuclideanSpace.single q 1) = EuclideanSpace.single q 1 := by
        simpa [S, hq] using shearEquiv_single hn c hc_last q
      rw [hD2ut_apply, hS_p, hS_q]
      exact hwb.2.2.2 p q hp hq
    refine ⟨by simp [z, ut, hwb.1, hWb.1], by simp [dtz, dtut, hwb.2.1, hWb.2.2.1],
      fun p hp ↦ ?_, fun p q hpq ↦ ?_⟩
    · have hS_p : S (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 := by
        simpa [S, hp] using shearEquiv_single hn c hc_last p
      simp only [Dz, Dut, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hS_p, hwb.2.2.1 p hp, hWb.2.1, sub_zero]
    · rcases hpq with ⟨hp, hq⟩ | ⟨rfl, rfl⟩
      · simp [D2z, hD2ut_tan p q hp hq, hWb.2.2.2 p q, hp]
      · have hpde0 := hB_pde y hy.ge t ht
        have hsum_ll : ∑ p : Fin n, ∑ q : Fin n,
            B p q * D2ut y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
            B (lastIdx hn) (lastIdx hn) *
              D2ut y t (EuclideanSpace.single (lastIdx hn) 1)
                (EuclideanSpace.single (lastIdx hn) 1) := by
          rw [Finset.sum_eq_single (lastIdx hn)]
          · rw [Finset.sum_eq_single (lastIdx hn)]
            · intro q _ hq; rw [hB_off_l q hq, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro p _ hp
            refine Finset.sum_eq_zero fun q _ ↦ ?_
            by_cases hq : q = lastIdx hn
            · rw [hq, hB_off_r p hp, zero_mul]
            · rw [hD2ut_tan p q hp hq, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_ll, show dtut y t = 0 from hwb.2.1, zero_sub] at hpde0
        have hD2ll : D2ut y t (EuclideanSpace.single (lastIdx hn) 1)
            (EuclideanSpace.single (lastIdx hn) 1) = g y t := by
          dsimp only [g]; rw [← hpde0]; field_simp [hBll_pos.ne']
        simp [D2z, hD2ll, hWb.2.2.2 (lastIdx hn) (lastIdx hn)]
  have hDut_norm : ∀ y t, ‖Dut y t‖ ≤ ‖Dw (S y) t‖ * K_S := fun y t ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hS_opnorm (norm_nonneg _))
  have hD2ut_norm : ∀ y t, ‖D2ut y t‖ ≤ ‖D2w (S y) t‖ * K_S ^ 2 := fun y t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ ↦ ?_
    have h1 : ‖D2ut y t v₁‖ ≤ ‖D2w (S y) t (S v₁)‖ * K_S :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hS_opnorm (norm_nonneg _))
    have h2 : ‖D2w (S y) t (S v₁)‖ ≤ ‖D2w (S y) t‖ * (K_S * ‖v₁‖) :=
      (D2w (S y) t).le_opNorm (S v₁) |>.trans
        (mul_le_mul_of_nonneg_left (hS_norm v₁) (norm_nonneg _))
    calc ‖D2ut y t v₁‖ ≤ ‖D2w (S y) t (S v₁)‖ * K_S := h1
      _ ≤ (‖D2w (S y) t‖ * (K_S * ‖v₁‖)) * K_S := mul_le_mul_of_nonneg_right h2 hKS_pos.le
      _ = ‖D2w (S y) t‖ * K_S ^ 2 * ‖v₁‖ := by ring
  have hDut_sub_norm : ∀ y₁ t₁ y₂ t₂,
      ‖Dut y₁ t₁ - Dut y₂ t₂‖ ≤ ‖Dw (S y₁) t₁ - Dw (S y₂) t₂‖ * K_S := fun y₁ t₁ y₂ t₂ ↦ by
    have heq : Dut y₁ t₁ - Dut y₂ t₂ =
        (Dw (S y₁) t₁ - Dw (S y₂) t₂).comp S.toContinuousLinearMap := by ext v; simp [Dut]
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hS_opnorm (norm_nonneg _))
  have hD2ut_sub_norm : ∀ y₁ t₁ y₂ t₂,
      ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ ≤ ‖D2w (S y₁) t₁ - D2w (S y₂) t₂‖ * K_S ^ 2 := fun y₁ t₁ y₂ t₂ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ ↦ ?_
    have hev : (D2ut y₁ t₁ - D2ut y₂ t₂) v₁ v₂ =
        (D2w (S y₁) t₁ - D2w (S y₂) t₂) (S v₁) (S v₂) := rfl
    rw [hev]
    calc ‖(D2w (S y₁) t₁ - D2w (S y₂) t₂) (S v₁) (S v₂)‖
        ≤ ‖(D2w (S y₁) t₁ - D2w (S y₂) t₂) (S v₁)‖ * ‖S v₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2w (S y₁) t₁ - D2w (S y₂) t₂‖ * ‖S v₁‖) * ‖S v₂‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖D2w (S y₁) t₁ - D2w (S y₂) t₂‖ * (K_S * ‖v₁‖)) * (K_S * ‖v₂‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hS_norm v₁) (norm_nonneg _)) (hS_norm v₂)
            (norm_nonneg _) (by positivity)
      _ = ‖D2w (S y₁) t₁ - D2w (S y₂) t₂‖ * K_S ^ 2 * ‖v₁‖ * ‖v₂‖ := by ring
  let Mz : ℝ := max Mw 0 * K_S ^ 2 + BW
  let Hz : ℝ := Hw * K_S ^ 2 * K_S ^ (α : ℝ) + BW
  have hKS_sq : 1 ≤ K_S ^ 2 := by nlinarith only [hKS_ge1]
  let LBz : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    dtz y t - ∑ p, ∑ q, B p q * D2z y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
  have hLBz_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      LBz y t = F (S y) t - (dtW y t -
        ∑ p, ∑ q, B p q * D2W y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
    intro y hy t ht
    have hpde := hB_pde y hy t ht
    dsimp only [LBz, dtz, D2z]
    simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hLBz_sup : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      |LBz y t| ≤ M_F + C_opB * BW := fun y hy t ht ↦ by
    rw [hLBz_eq y hy t ht]
    have hWs := hW_sup y hy t ht
    have hSy : 0 ≤ (S y) (lastIdx hn) := by rwa [shearEquiv_last]
    have hsum_bd : |∑ p : Fin n, ∑ q : Fin n,
        B p q * D2W y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
        (n : ℝ) ^ 2 * Lam_B * BW := by
      calc |∑ p : Fin n, ∑ q : Fin n,
            B p q * D2W y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)|
          ≤ ∑ p : Fin n, |∑ q : Fin n,
            B p q * D2W y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin n, ∑ q : Fin n,
            |B p q * D2W y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, Lam_B * BW :=
              Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
                rw [abs_mul]
                have hd :
                    |D2W y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ BW := by
                  have h1 := (D2W y t (EuclideanSpace.single p 1)).le_opNorm
                    (EuclideanSpace.single q 1)
                  have h2 := (D2W y t).le_opNorm (EuclideanSpace.single p 1)
                  rw [PiLp.norm_single, norm_one, mul_one] at h1 h2
                  rw [← Real.norm_eq_abs]; exact h1.trans (h2.trans hWs.2.2.1)
                exact mul_le_mul (hB_entry p q) hd (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * Lam_B * BW := by simp [sq, mul_assoc]
    calc |F (S y) t - (dtW y t - ∑ p, ∑ q, B p q * D2W y t (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1))|
        ≤ |F (S y) t| + |dtW y t - ∑ p, ∑ q, B p q * D2W y t (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1)| := abs_sub _ _
      _ ≤ M_F + (|dtW y t| + |∑ p, ∑ q, B p q * D2W y t (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1)|) :=
          add_le_add (hF_bd (S y) hSy t ht) (abs_sub _ _)
      _ ≤ M_F + (BW + (n : ℝ) ^ 2 * Lam_B * BW) :=
          add_le_add_right (add_le_add hWs.2.2.2 hsum_bd) _
      _ = M_F + C_opB * BW := by dsimp only [C_opB]; ring
  have hLBz_h : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        |LBz y₁ t₁ - LBz y₂ t₂| ≤
          (H_F * K_S ^ (α : ℝ) + C_opB * BW) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
    rw [hLBz_eq y₁ hy₁ t₁ ht₁, hLBz_eq y₂ hy₂ t₂ ht₂]
    have hWh := hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
    have hSy₁ : 0 ≤ (S y₁) (lastIdx hn) := by rwa [shearEquiv_last]
    have hSy₂ : 0 ≤ (S y₂) (lastIdx hn) := by rwa [shearEquiv_last]
    let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
    have hF_diff : |F (S y₁) t₁ - F (S y₂) t₂| ≤ H_F * K_S ^ (α : ℝ) * dα := by
      refine (hF_h (S y₁) hSy₁ t₁ ht₁ (S y₂) hSy₂ t₂ ht₂).trans ?_
      rw [mul_assoc, ← Real.mul_rpow hKS_pos.le (parabolicDist_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (parabolicDist_nonneg _ _) (hS_dist y₁ y₂ t₁ t₂) (NNReal.coe_nonneg α))
        hHF
    have hsum_diff : |(∑ p : Fin n, ∑ q : Fin n,
          B p q * D2W y₁ t₁ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
        (∑ p : Fin n, ∑ q : Fin n,
          B p q * D2W y₂ t₂ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))| ≤
        (n : ℝ) ^ 2 * Lam_B * BW * dα := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ p : Fin n, ((∑ q : Fin n, B p q * D2W y₁ t₁ (EuclideanSpace.single p 1)
              (EuclideanSpace.single q 1)) -
            (∑ q : Fin n, B p q * D2W y₂ t₂ (EuclideanSpace.single p 1)
              (EuclideanSpace.single q 1)))|
          ≤ ∑ p : Fin n, |∑ q : Fin n, B p q *
              (D2W y₁ t₁ - D2W y₂ t₂) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
              rw [← Finset.sum_sub_distrib]
              simp only [← mul_sub, sub_apply]; rfl)
        _ ≤ ∑ p : Fin n, ∑ q : Fin n, |B p q *
              (D2W y₁ t₁ - D2W y₂ t₂) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
            Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, Lam_B * (BW * dα) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul]
              have hd : |(D2W y₁ t₁ - D2W y₂ t₂) (EuclideanSpace.single p 1)
                  (EuclideanSpace.single q 1)| ≤ BW * dα := by
                have h1 := ((D2W y₁ t₁ - D2W y₂ t₂) (EuclideanSpace.single p 1)).le_opNorm
                  (EuclideanSpace.single q 1)
                have h2 := (D2W y₁ t₁ - D2W y₂ t₂).le_opNorm (EuclideanSpace.single p 1)
                rw [PiLp.norm_single, norm_one, mul_one] at h1 h2
                rw [← Real.norm_eq_abs]; exact h1.trans (h2.trans hWh.2.2.1)
              exact mul_le_mul (hB_entry p q) hd (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * Lam_B * BW * dα := by simp [sq, mul_assoc]
    have htri : |(F (S y₁) t₁ - (dtW y₁ t₁ - ∑ p, ∑ q, B p q * D2W y₁ t₁
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) -
        (F (S y₂) t₂ - (dtW y₂ t₂ - ∑ p, ∑ q, B p q * D2W y₂ t₂
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)))| ≤
        |F (S y₁) t₁ - F (S y₂) t₂| + |dtW y₁ t₁ - dtW y₂ t₂| +
        |(∑ p, ∑ q, B p q * D2W y₁ t₁ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
          (∑ p, ∑ q, B p q * D2W y₂ t₂
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))| := by
      have hre : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
          (a₁ - (b₁ - c₁)) - (a₂ - (b₂ - c₂)) = (a₁ - a₂) + (-(b₁ - b₂) + (c₁ - c₂)) := by
        intros; ring
      rw [hre]
      have h1 := abs_add_le (F (S y₁) t₁ - F (S y₂) t₂)
        (-(dtW y₁ t₁ - dtW y₂ t₂) +
          ((∑ p, ∑ q, B p q * D2W y₁ t₁ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
            (∑ p, ∑ q, B p q * D2W y₂ t₂
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))))
      have h2 := abs_add_le (-(dtW y₁ t₁ - dtW y₂ t₂))
        ((∑ p, ∑ q, B p q * D2W y₁ t₁ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
          (∑ p, ∑ q, B p q * D2W y₂ t₂ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)))
      rw [abs_neg] at h2
      linarith
    calc _ ≤ H_F * K_S ^ (α : ℝ) * dα + BW * dα + (n : ℝ) ^ 2 * Lam_B * BW * dα :=
          htri.trans (add_le_add (add_le_add hF_diff hWh.2.2.2) hsum_diff)
      _ = (H_F * K_S ^ (α : ℝ) + C_opB * BW) * dα := by dsimp only [C_opB]; ring
  have hKS_le_sq : K_S ≤ K_S ^ 2 := by nlinarith only [hKS_ge1]
  have hz_sup : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      |z y t| ≤ Mz ∧ ‖Dz y t‖ ≤ Mz ∧ ‖D2z y t‖ ≤ Mz ∧ |dtz y t| ≤ Mz := fun y hy t ht ↦ by
    have hSy : 0 ≤ (S y) (lastIdx hn) := by rwa [shearEquiv_last]
    have hs := hsup (S y) hSy t ht
    have hWs := hW_sup y hy t ht
    have hM0 : Mw ≤ max Mw 0 := le_max_left _ _
    have hM0_nn : 0 ≤ max Mw 0 := le_max_right _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc |z y t| ≤ |w (S y) t| + |W y t| := abs_sub _ _
        _ ≤ max Mw 0 * 1 + BW := add_le_add (by linarith [hs.1]) hWs.1
        _ ≤ Mz := add_le_add (mul_le_mul_of_nonneg_left hKS_sq hM0_nn) le_rfl
    · calc ‖Dz y t‖ ≤ ‖Dut y t‖ + ‖DW y t‖ := norm_sub_le _ _
        _ ≤ ‖Dw (S y) t‖ * K_S + BW := add_le_add (hDut_norm y t) hWs.2.1
        _ ≤ max Mw 0 * K_S + BW :=
            add_le_add (mul_le_mul_of_nonneg_right (hs.2.1.trans hM0) hKS_pos.le) le_rfl
        _ ≤ Mz := add_le_add (mul_le_mul_of_nonneg_left hKS_le_sq hM0_nn) le_rfl
    · calc ‖D2z y t‖ ≤ ‖D2ut y t‖ + ‖D2W y t‖ := norm_sub_le _ _
        _ ≤ ‖D2w (S y) t‖ * K_S ^ 2 + BW := add_le_add (hD2ut_norm y t) hWs.2.2.1
        _ ≤ Mz := add_le_add (mul_le_mul_of_nonneg_right (hs.2.2.1.trans hM0)
            (sq_nonneg K_S)) le_rfl
    · calc |dtz y t| ≤ |dtw (S y) t| + |dtW y t| := abs_sub _ _
        _ ≤ max Mw 0 * 1 + BW := add_le_add (by linarith [hs.2.2.2]) hWs.2.2.2
        _ ≤ Mz := add_le_add (mul_le_mul_of_nonneg_left hKS_sq hM0_nn) le_rfl
  have hz_hold : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
        |z y₁ t₁ - z y₂ t₂| ≤ Hz * dα ∧ ‖Dz y₁ t₁ - Dz y₂ t₂‖ ≤ Hz * dα ∧
        ‖D2z y₁ t₁ - D2z y₂ t₂‖ ≤ Hz * dα ∧ |dtz y₁ t₁ - dtz y₂ t₂| ≤ Hz * dα :=
    fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ by
      have hSy₁ : 0 ≤ (S y₁) (lastIdx hn) := by rwa [shearEquiv_last]
      have hSy₂ : 0 ≤ (S y₂) (lastIdx hn) := by rwa [shearEquiv_last]
      have hh := hhold (S y₁) hSy₁ t₁ ht₁ (S y₂) hSy₂ t₂ ht₂
      have hWh := hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
      let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
      have hdα_nn : 0 ≤ dα := Real.rpow_nonneg (parabolicDist_nonneg _ _) _
      have hSd : parabolicDist (S y₁, t₁) (S y₂, t₂) ^ (α : ℝ) ≤ K_S ^ (α : ℝ) * dα := by
        rw [← Real.mul_rpow hKS_pos.le (parabolicDist_nonneg _ _)]
        exact Real.rpow_le_rpow (parabolicDist_nonneg _ _) (hS_dist y₁ y₂ t₁ t₂)
          (NNReal.coe_nonneg α)
      have hHw_le : Hw * parabolicDist (S y₁, t₁) (S y₂, t₂) ^ (α : ℝ) ≤
          Hw * K_S ^ 2 * K_S ^ (α : ℝ) * dα := by
        calc Hw * parabolicDist (S y₁, t₁) (S y₂, t₂) ^ (α : ℝ)
            ≤ Hw * (K_S ^ (α : ℝ) * dα) := mul_le_mul_of_nonneg_left hSd hHw
          _ = Hw * 1 * (K_S ^ (α : ℝ) * dα) := by ring
          _ ≤ Hw * K_S ^ 2 * (K_S ^ (α : ℝ) * dα) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKS_sq hHw)
                (mul_nonneg (Real.rpow_nonneg hKS_pos.le _) hdα_nn)
          _ = Hw * K_S ^ 2 * K_S ^ (α : ℝ) * dα := by ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc |z y₁ t₁ - z y₂ t₂|
            = |(w (S y₁) t₁ - w (S y₂) t₂) - (W y₁ t₁ - W y₂ t₂)| := by dsimp only [z, ut]; ring_nf
          _ ≤ |w (S y₁) t₁ - w (S y₂) t₂| + |W y₁ t₁ - W y₂ t₂| := abs_sub _ _
          _ ≤ Hw * K_S ^ 2 * K_S ^ (α : ℝ) * dα + BW * dα := add_le_add (hh.1.trans hHw_le) hWh.1
          _ = Hz * dα := by dsimp only [Hz]; ring
      · calc ‖Dz y₁ t₁ - Dz y₂ t₂‖
            = ‖(Dut y₁ t₁ - Dut y₂ t₂) - (DW y₁ t₁ - DW y₂ t₂)‖ := by dsimp only [Dz]; abel_nf
          _ ≤ ‖Dut y₁ t₁ - Dut y₂ t₂‖ + ‖DW y₁ t₁ - DW y₂ t₂‖ := norm_sub_le _ _
          _ ≤ ‖Dw (S y₁) t₁ - Dw (S y₂) t₂‖ * K_S + BW * dα :=
              add_le_add (hDut_sub_norm y₁ t₁ y₂ t₂) hWh.2.1
          _ ≤ (Hw * (K_S ^ (α : ℝ) * dα)) * K_S + BW * dα :=
              add_le_add (mul_le_mul_of_nonneg_right
                (hh.2.1.trans (mul_le_mul_of_nonneg_left hSd hHw)) hKS_pos.le) le_rfl
          _ ≤ (Hw * (K_S ^ (α : ℝ) * dα)) * K_S ^ 2 + BW * dα :=
              add_le_add (mul_le_mul_of_nonneg_left hKS_le_sq
                (mul_nonneg hHw (mul_nonneg (Real.rpow_nonneg hKS_pos.le _) hdα_nn))) le_rfl
          _ = Hz * dα := by dsimp only [Hz]; ring
      · calc ‖D2z y₁ t₁ - D2z y₂ t₂‖
            = ‖(D2ut y₁ t₁ - D2ut y₂ t₂) - (D2W y₁ t₁ - D2W y₂ t₂)‖ := by dsimp only [D2z]; abel_nf
          _ ≤ ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ + ‖D2W y₁ t₁ - D2W y₂ t₂‖ := norm_sub_le _ _
          _ ≤ ‖D2w (S y₁) t₁ - D2w (S y₂) t₂‖ * K_S ^ 2 + BW * dα :=
              add_le_add (hD2ut_sub_norm y₁ t₁ y₂ t₂) hWh.2.2.1
          _ ≤ (Hw * (K_S ^ (α : ℝ) * dα)) * K_S ^ 2 + BW * dα :=
              add_le_add (mul_le_mul_of_nonneg_right
                (hh.2.2.1.trans (mul_le_mul_of_nonneg_left hSd hHw)) (by positivity)) le_rfl
          _ = Hz * dα := by dsimp only [Hz]; ring
      · calc |dtz y₁ t₁ - dtz y₂ t₂|
            = |(dtw (S y₁) t₁ - dtw (S y₂) t₂) - (dtW y₁ t₁ - dtW y₂ t₂)| := by
                dsimp only [dtz, dtut]; ring_nf
          _ ≤ |dtw (S y₁) t₁ - dtw (S y₂) t₂| + |dtW y₁ t₁ - dtW y₂ t₂| := abs_sub _ _
          _ ≤ Hw * K_S ^ 2 * K_S ^ (α : ℝ) * dα + BW * dα :=
              add_le_add (hh.2.2.2.trans hHw_le) hWh.2.2.2
          _ = Hz * dα := by dsimp only [Hz]; ring
  have hz_est : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖D2z y₁ t₁ - D2z y₂ t₂‖ + |dtz y₁ t₁ - dtz y₂ t₂| ≤
          C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) *
            parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    have hraw := href₀ (by norm_num : (-1 : ℝ) < 0) (B := B) (z := z) (dtz := dtz)
      (Dz := Dz) (D2z := D2z) (M₀ := Mz) (M₁ := Mz) (M₂ := Mz) (M_t := Mz)
      (H₀ := Hz) (H₁ := Hz) (H₂ := Hz) (H_t := Hz)
      (M_L := M_F + C_opB * BW) (H_L := H_F * K_S ^ (α : ℝ) + C_opB * BW)
      hB_ellip hB_off_r hB_off_l
      (fun y hy ↦ by
        have hSy : 0 ≤ (S y) (lastIdx hn) := by rwa [shearEquiv_last]
        simp [z, ut, hw_init (S y) hSy, hW_init y hy])
      hz_bdy
      (fun y hy t ht ↦ by
        have hSy : 0 < (S y) (lastIdx hn) := by rwa [shearEquiv_last]
        exact ((hDw_fd (S y) hSy t ht).comp y S.toContinuousLinearMap.hasFDerivAt).sub
          (hDW_fd y hy t ht))
      (fun y hy t ht ↦ by
        have hSy : 0 < (S y) (lastIdx hn) := by rwa [shearEquiv_last]
        have h1 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).flip S.toContinuousLinearMap).hasFDerivAt.comp y
          ((hD2w_fd (S y) hSy t ht).comp y S.toContinuousLinearMap.hasFDerivAt)
        exact h1.sub (hD2W_fd y hy t ht))
      (fun y hy t ht ↦ by
        have hSy : 0 ≤ (S y) (lastIdx hn) := by rwa [shearEquiv_last]
        exact (hdt_fd (S y) hSy t ht).sub (hdtW_fd y hy t ht).hasDerivWithinAt)
      (fun y hy t ht ↦ (hz_sup y hy t ht).1)
      (fun y hy t ht ↦ (hz_sup y hy t ht).2.1)
      (fun y hy t ht ↦ (hz_sup y hy t ht).2.2.1)
      (fun y hy t ht ↦ (hz_sup y hy t ht).2.2.2)
      (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hz_hold y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).1)
      (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hz_hold y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.1)
      (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hz_hold y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.2.1)
      (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hz_hold y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.2.2)
      hLBz_sup hLBz_h
    simpa only [show C_ref₀ * (1 + (0 - (-1 : ℝ))) = C_ref by dsimp only [C_ref]; ring] using hraw
  -- Step 5: Add back `W` and pull back by `S⁻¹` to recover `D²w` and `∂_t w`.
  intro x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂
  let y₁ := S.symm x₁
  let y₂ := S.symm x₂
  have hy₁ : 0 ≤ y₁ (lastIdx hn) := by dsimp only [y₁]; rwa [shearEquiv_symm_last]
  have hy₂ : 0 ≤ y₂ (lastIdx hn) := by dsimp only [y₂]; rwa [shearEquiv_symm_last]
  have hD2w_via_ut : ‖D2w x₁ t₁ - D2w x₂ t₂‖ ≤ ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ * K_S ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ ↦ ?_
    have hev : (D2w x₁ t₁ - D2w x₂ t₂) v₁ v₂ =
        (D2ut y₁ t₁ - D2ut y₂ t₂) (S.symm v₁) (S.symm v₂) := by simp [D2ut, y₁, y₂]
    rw [hev]
    calc ‖(D2ut y₁ t₁ - D2ut y₂ t₂) (S.symm v₁) (S.symm v₂)‖
        ≤ ‖(D2ut y₁ t₁ - D2ut y₂ t₂) (S.symm v₁)‖ * ‖S.symm v₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2ut y₁ t₁ - D2ut y₂ t₂‖ * ‖S.symm v₁‖) * ‖S.symm v₂‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖D2ut y₁ t₁ - D2ut y₂ t₂‖ * (K_S * ‖v₁‖)) * (K_S * ‖v₂‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hSi_norm v₁) (norm_nonneg _)) (hSi_norm v₂)
            (norm_nonneg _) (by positivity)
      _ = ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ * K_S ^ 2 * ‖v₁‖ * ‖v₂‖ := by ring
  have hdtw_eq : dtw x₁ t₁ - dtw x₂ t₂ = dtut y₁ t₁ - dtut y₂ t₂ := by simp [dtut, y₁, y₂]
  have hWh := hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
  have hzh := hz_est y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
  let d_y := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
  let d_x := parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ)
  have hdy_le : d_y ≤ K_S ^ (α : ℝ) * d_x := by
    dsimp only [d_y, d_x]
    rw [← Real.mul_rpow hKS_pos.le (parabolicDist_nonneg _ _)]
    exact Real.rpow_le_rpow (parabolicDist_nonneg _ _) (hSi_dist x₁ x₂ t₁ t₂) (NNReal.coe_nonneg α)
  have htri_d2 : ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ ≤ ‖D2z y₁ t₁ - D2z y₂ t₂‖ + ‖D2W y₁ t₁ - D2W y₂ t₂‖ := by
    have : D2ut y₁ t₁ - D2ut y₂ t₂ = (D2z y₁ t₁ - D2z y₂ t₂) + (D2W y₁ t₁ - D2W y₂ t₂) := by
      dsimp only [D2z]; abel
    rw [this]; exact norm_add_le _ _
  have htri_dt : |dtut y₁ t₁ - dtut y₂ t₂| ≤ |dtz y₁ t₁ - dtz y₂ t₂| + |dtW y₁ t₁ - dtW y₂ t₂| := by
    have : dtut y₁ t₁ - dtut y₂ t₂ = (dtz y₁ t₁ - dtz y₂ t₂) + (dtW y₁ t₁ - dtW y₂ t₂) := by
      dsimp only [dtz]; ring
    rw [this]; exact abs_add_le _ _
  have hcomb : ‖D2w x₁ t₁ - D2w x₂ t₂‖ + |dtw x₁ t₁ - dtw x₂ t₂| ≤
      (C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW) *
        K_S ^ 2 * d_y := by
    rw [hdtw_eq]
    have hdt_le : |dtut y₁ t₁ - dtut y₂ t₂| ≤ |dtut y₁ t₁ - dtut y₂ t₂| * K_S ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg _) hKS_sq
    have hsum_ut : ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ + |dtut y₁ t₁ - dtut y₂ t₂| ≤
        (C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW) * d_y := by
      linarith [htri_d2, htri_dt, hzh, hWh.2.2.1, hWh.2.2.2]
    calc ‖D2w x₁ t₁ - D2w x₂ t₂‖ + |dtut y₁ t₁ - dtut y₂ t₂|
        ≤ ‖D2ut y₁ t₁ - D2ut y₂ t₂‖ * K_S ^ 2 + |dtut y₁ t₁ - dtut y₂ t₂| * K_S ^ 2 :=
          add_le_add hD2w_via_ut hdt_le
      _ = (‖D2ut y₁ t₁ - D2ut y₂ t₂‖ + |dtut y₁ t₁ - dtut y₂ t₂|) * K_S ^ 2 := by ring
      _ ≤ ((C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW) * d_y) *
            K_S ^ 2 := mul_le_mul_of_nonneg_right hsum_ut (by positivity)
      _ = (C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW) *
            K_S ^ 2 * d_y := by ring
  have hBW_le : BW ≤ (C_corr / lam) * (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by
    dsimp only [BW]
    have h1 : M_F / lam + H_F * K_S ^ (α : ℝ) / lam ≤
        ((K_S ^ (α : ℝ) + 1) / lam) * (M_F + H_F) := by
      have hpos : 0 ≤ K_S ^ (α : ℝ) := by positivity
      rw [← add_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith only [hpos, hMF, hHF]) hlam.le
    calc C_corr * (M_F / lam + H_F * K_S ^ (α : ℝ) / lam)
        ≤ C_corr * (((K_S ^ (α : ℝ) + 1) / lam) * (M_F + H_F)) :=
          mul_le_mul_of_nonneg_left h1 hCcorr_pos.le
      _ = (C_corr / lam) * (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by ring
  have hMLHL : (M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW) ≤
      (1 + 2 * C_opB * C_corr / lam) * (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by
    have h1 : M_F + H_F * K_S ^ (α : ℝ) ≤ (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by
      have hpos : 0 ≤ K_S ^ (α : ℝ) := by positivity
      nlinarith only [hpos, hMF, hHF]
    have h2 : 2 * C_opB * BW ≤
        (2 * C_opB * C_corr / lam) * (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by
      calc 2 * C_opB * BW
          ≤ 2 * C_opB * ((C_corr / lam) * (K_S ^ (α : ℝ) + 1) * (M_F + H_F)) :=
            mul_le_mul_of_nonneg_left hBW_le (by positivity)
        _ = (2 * C_opB * C_corr / lam) * (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by ring
    linarith
  have hcoef : (C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW) *
      K_S ^ 2 * K_S ^ (α : ℝ) ≤ (C_tot + 1) * (M_F + H_F) := by
    have hsum_bd : C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW ≤
        (C_ref * (1 + 2 * C_opB * C_corr / lam) + 2 * (C_corr / lam)) *
          (K_S ^ (α : ℝ) + 1) * (M_F + H_F) := by
      have h1 := mul_le_mul_of_nonneg_left hMLHL hCref_pos.le
      linarith
    have h1 : (C_ref * ((M_F + C_opB * BW) + (H_F * K_S ^ (α : ℝ) + C_opB * BW)) + 2 * BW) *
        K_S ^ 2 * K_S ^ (α : ℝ) ≤ C_tot * (M_F + H_F) := by
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hsum_bd (sq_nonneg K_S))
        (by linarith : K_S ^ (α : ℝ) ≤ K_S ^ (α : ℝ) + 1)
        (Real.rpow_nonneg hKS_pos.le _) (by positivity)
      exact h2.trans_eq (by dsimp only [C_tot]; ring)
    linarith
  refine hcomb.trans ((mul_le_mul_of_nonneg_left hdy_le (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)

end HalfSpaceConstant

end TauCeti.PDE

end
