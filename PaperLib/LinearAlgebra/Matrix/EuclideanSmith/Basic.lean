module

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic

import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Euclidean Smith Normal Form, Polynomial Invariant Factors, and Unimodular Block Partitions

This module extends rectangular principal-ideal-domain diagonalization to the full rectangular
Smith normal form over an arbitrary Euclidean domain, specializes it to monic invariant factors
over univariate polynomial rings `K[X]` (`[Field K]`), and develops unimodular block partitions
and projections (`PaperLib.Matrix.colsPrefix`, `PaperLib.Matrix.colsSuffix`,
`PaperLib.Matrix.rowsPrefix`, `PaperLib.Matrix.rowsSuffix`) with exact biorthogonality,
completeness, and rectangular Smith reconstruction identities.

## Main declarations

* `PaperLib.Matrix.exists_rect_smith_normal_form_euclidean`,
  `PaperLib.Matrix.exists_smith_normal_form_euclidean`: rectangular and square Smith normal forms
  over any Euclidean domain `R` (`U * A * V = rectDiagonal k m d` with nonzero divisibility chain
  `i ≤ j → d i ∣ d j`).
* `PaperLib.Matrix.exists_rect_smith_normal_form_polynomial`: rectangular polynomial Smith normal
  form over `K[X]` (`[Field K]`) with monic invariant factors (`∀ i, (d i).Monic`).
* `PaperLib.Matrix.colsPrefix`, `PaperLib.Matrix.colsPrefix_def`,
  `PaperLib.Matrix.colsPrefix_apply`, `PaperLib.Matrix.colsSuffix`,
  `PaperLib.Matrix.colsSuffix_def`, `PaperLib.Matrix.colsSuffix_apply`,
  `PaperLib.Matrix.rowsPrefix`, `PaperLib.Matrix.rowsPrefix_def`,
  `PaperLib.Matrix.rowsPrefix_apply`, `PaperLib.Matrix.rowsSuffix`,
  `PaperLib.Matrix.rowsSuffix_def`, `PaperLib.Matrix.rowsSuffix_apply`: leading `r`-block and
  trailing `(k - r)`-block column/row submatrices of a `k × k` matrix.
* `PaperLib.Matrix.rowsPrefix_inv_mul_colsPrefix`,
  `PaperLib.Matrix.rowsSuffix_inv_mul_colsPrefix`,
  `PaperLib.Matrix.rowsPrefix_inv_mul_colsSuffix`,
  `PaperLib.Matrix.rowsSuffix_inv_mul_colsSuffix`,
  `PaperLib.Matrix.colsPrefix_mul_rowsPrefix_inv_add`,
  `PaperLib.Matrix.rowsPrefix_mul_colsPrefix_inv`,
  `PaperLib.Matrix.rowsSuffix_mul_colsPrefix_inv`,
  `PaperLib.Matrix.rowsPrefix_mul_colsSuffix_inv`,
  `PaperLib.Matrix.rowsSuffix_mul_colsSuffix_inv`,
  `PaperLib.Matrix.colsPrefix_inv_mul_rowsPrefix_add`: block biorthogonality and resolutions of the
  identity for `U : GL (Fin k) R`.
* `PaperLib.Matrix.colsPrefix_eq_mul_rectDiagonal`,
  `PaperLib.Matrix.rowsPrefix_eq_rectDiagonal_mul`,
  `PaperLib.Matrix.rectDiagonal_eq_mul_diagonal_mul`,
  `PaperLib.Matrix.eq_colsPrefix_mul_diagonal_mul_rowsPrefix`,
  `PaperLib.Matrix.rowsSuffix_mul_eq_zero_of_mul_mul_eq`,
  `PaperLib.Matrix.mul_colsSuffix_eq_zero_of_mul_mul_eq`,
  `PaperLib.Matrix.rowsPrefix_mul_colsPrefix_of_mul_mul_eq`: unimodular block reconstruction and
  annihilation identities from `U * A * V = rectDiagonal k m d`.
* `PaperLib.Matrix.rect_smith_normal_form_polynomial_witness_two_by_three`,
  `PaperLib.Matrix.rect_smith_normal_form_polynomial_witness_rank_deficient_two_by_two`: `2 × 3`
  full-rank and `2 × 2` rank-deficient witnesses over `ℝ[X]`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Rectangular Smith normal form over Euclidean domains -/

section EuclideanSmithNormalForm

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private def diag2 {R : Type*} [Zero R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  diagonal fun i ↦ if i = 0 then a else b

private lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by rw [det_fin_two]; rfl

private def fromBlocksGL {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Semiring R] (A : GL α R) (B : GL β R) : GL (α ⊕ β) R :=
  ⟨fromBlocks (A : Matrix α α R) 0 0 (B : Matrix β β R),
    fromBlocks (↑A⁻¹ : Matrix α α R) 0 0 (↑B⁻¹ : Matrix β β R),
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

private lemma gcd_ne_zero_of_ne_zero_left {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {a b : R} (ha : a ≠ 0) : EuclideanDomain.gcd a b ≠ 0 := fun hg ↦ by
  have hd := EuclideanDomain.gcd_dvd_left a b; rw [hg, zero_dvd_iff] at hd; exact ha hd

private lemma bezout_pq_eq_one {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {a b : R} (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd a b
    EuclideanDomain.gcdA a b * (a / g) + EuclideanDomain.gcdB a b * (b / g) = 1 := by
  intro g; have hg : g ≠ 0 := gcd_ne_zero_of_ne_zero_left ha
  have hpg : (a / g) * g = a :=
    (mul_comm _ g).trans (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left a b))
  have hqg : (b / g) * g = b :=
    (mul_comm _ g).trans (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right a b))
  have hbez : EuclideanDomain.gcdA a b * a + EuclideanDomain.gcdB a b * b = g := by
    rw [mul_comm _ a, mul_comm _ b]; exact (EuclideanDomain.gcd_eq_gcd_ab a b).symm
  refine mul_right_cancel₀ hg ?_
  calc (EuclideanDomain.gcdA a b * (a / g) + EuclideanDomain.gcdB a b * (b / g)) * g
        = EuclideanDomain.gcdA a b * ((a / g) * g) +
            EuclideanDomain.gcdB a b * ((b / g) * g) := by ring
    _ = 1 * g := by rw [hpg, hqg, hbez, one_mul]

private lemma bezout_2x2_det_L {R : Type*} [EuclideanDomain R] [DecidableEq R]
    (a b : R) (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd a b
    (mat2 (EuclideanDomain.gcdA a b) (EuclideanDomain.gcdB a b) (-(b / g)) (a / g)).det = 1 := by
  intro g; rw [det_mat2]
  simpa [sub_neg_eq_add] using bezout_pq_eq_one ha

private lemma bezout_2x2_det_R {R : Type*} [EuclideanDomain R] [DecidableEq R] (a b : R) :
    let g := EuclideanDomain.gcd a b
    let t := EuclideanDomain.gcdB a b
    (mat2 (1 : R) (-(t * (b / g))) 1 (1 - t * (b / g))).det = 1 := by
  intro g t; rw [det_mat2]; ring

private lemma bezout_2x2_mul {R : Type*} [EuclideanDomain R] [DecidableEq R]
    (a b : R) (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd a b
    let s := EuclideanDomain.gcdA a b
    let t := EuclideanDomain.gcdB a b
    let p := a / g; let q := b / g
    mat2 s t (-q) p * diag2 a b * mat2 1 (-(t * q)) 1 (1 - t * q) = diag2 g (p * q * g) := by
  intro g s t p q
  have hg : g ≠ 0 := gcd_ne_zero_of_ne_zero_left ha
  have hpg : p * g = a :=
    (mul_comm p g).trans (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left a b))
  have hqg : q * g = b :=
    (mul_comm q g).trans (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right a b))
  have hpq : s * p + t * q = 1 := bezout_pq_eq_one ha
  ext i j; fin_cases i <;> fin_cases j
  · have h : s * a + t * b = g := by
      calc s * a + t * b = (s * p + t * q) * g := by rw [← hpg, ← hqg]; ring
        _ = g := by rw [hpq, one_mul]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2, diag2] using h
  · have h : s * a * -(t * q) + t * b * (1 - t * q) = 0 := by
      calc s * a * -(t * q) + t * b * (1 - t * q)
            = t * q * g * (1 - (s * p + t * q)) := by rw [← hpg, ← hqg]; ring
        _ = 0 := by rw [hpq, sub_self, mul_zero]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2, diag2] using h
  · have h : -q * a + p * b = 0 := by rw [← hpg, ← hqg]; ring
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2, diag2] using h
  · have h : -q * a * -(t * q) + p * b * (1 - t * q) = p * q * g := by rw [← hpg, ← hqg]; ring
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2, diag2] using h

private def genEquiv (r : ℕ) (j : Fin (r + 2)) (_hj : j.val ≠ 0) : Fin (r + 2) ≃ Fin 2 ⊕ Fin r :=
  (Equiv.swap (⟨1, by omega⟩ : Fin (r + 2)) j).trans
    ((Fin.castOrderIso (by omega : r + 2 = 2 + r)).toEquiv.trans finSumFinEquiv.symm)

private lemma genEquiv_zero (r : ℕ) (j : Fin (r + 2)) (hj : j.val ≠ 0) :
    genEquiv r j hj (0 : Fin (r + 2)) = Sum.inl (0 : Fin 2) := by
  simp only [genEquiv, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by intro h; simp at h) (fun h ↦ hj (by rw [← h]; rfl))]; rfl

private lemma genEquiv_j (r : ℕ) (j : Fin (r + 2)) (hj : j.val ≠ 0) :
    genEquiv r j hj j = Sum.inl (1 : Fin 2) := by
  simp only [genEquiv, Equiv.trans_apply, Equiv.swap_apply_right]; rfl

private lemma genEquiv_symm_inl0 (r : ℕ) (j : Fin (r + 2)) (hj : j.val ≠ 0) :
    (genEquiv r j hj).symm (Sum.inl (0 : Fin 2)) = (0 : Fin (r + 2)) :=
  (genEquiv r j hj).symm_apply_eq.mpr (genEquiv_zero r j hj).symm

private lemma genEquiv_symm_inl1 (r : ℕ) (j : Fin (r + 2)) (hj : j.val ≠ 0) :
    (genEquiv r j hj).symm (Sum.inl (1 : Fin 2)) = j :=
  (genEquiv r j hj).symm_apply_eq.mpr (genEquiv_j r j hj).symm

private lemma genEquiv_symm_inr_ne_zero (r : ℕ) (j : Fin (r + 2)) (hj : j.val ≠ 0) (i : Fin r) :
    (genEquiv r j hj).symm (Sum.inr i) ≠ (0 : Fin (r + 2)) := fun h ↦ by
  have heq := (genEquiv r j hj).apply_symm_apply (Sum.inr i); rw [h, genEquiv_zero] at heq
  nomatch heq

private lemma genEquiv_symm_inr_ne_j (r : ℕ) (j : Fin (r + 2)) (hj : j.val ≠ 0) (i : Fin r) :
    (genEquiv r j hj).symm (Sum.inr i) ≠ j := fun h ↦ by
  have heq := (genEquiv r j hj).apply_symm_apply (Sum.inr i); rw [h, genEquiv_j] at heq
  nomatch heq

private lemma blockEmbed_mul_diagonal_eq {R : Type*} [CommRing R] (r : ℕ)
    (e : Fin (r + 2) ≃ Fin 2 ⊕ Fin r) (d d' : Fin (r + 2) → R)
    (L22 R22 H H' : Matrix (Fin 2) (Fin 2) R)
    (hH : diagonal (fun i : Fin 2 ↦ (d ∘ e.symm) (Sum.inl i)) = H)
    (hH' : diagonal (fun i : Fin 2 ↦ (d' ∘ e.symm) (Sum.inl i)) = H')
    (hmul : L22 * H * R22 = H')
    (htail : ∀ i : Fin r, (d' ∘ e.symm) (Sum.inr i) = (d ∘ e.symm) (Sum.inr i)) :
    ((fromBlocks L22 0 0 (1 : Matrix (Fin r) (Fin r) R)).submatrix e e) * diagonal d *
      ((fromBlocks R22 0 0 (1 : Matrix (Fin r) (Fin r) R)).submatrix e e) = diagonal d' := by
  have hsub : ∀ f : Fin (r + 2) → R,
      (diagonal (f ∘ e.symm)).submatrix e e = diagonal f := fun f ↦ by simp [Function.comp_def]
  rw [show diagonal d = (diagonal (d ∘ e.symm)).submatrix e e from (hsub d).symm]
  simp only [Matrix.submatrix_mul_equiv]
  rw [show diagonal d' = (diagonal (d' ∘ e.symm)).submatrix e e from (hsub d').symm]
  congr 1
  have hdecomp : ∀ f : Fin (r + 2) → R, diagonal (f ∘ e.symm) =
      fromBlocks (diagonal (fun i : Fin 2 ↦ (f ∘ e.symm) (Sum.inl i)))
        0 0 (diagonal (fun i : Fin r ↦ (f ∘ e.symm) (Sum.inr i))) := fun f ↦ by
    rw [Matrix.fromBlocks_diagonal]; congr 1; funext x; cases x <;> rfl
  rw [hdecomp d, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [hdecomp d', hH, hmul, hH']
  congr 2; ext i; exact (htail i).symm

private lemma gcd_step_general {R : Type*} [EuclideanDomain R] [DecidableEq R]
    (r : ℕ) (d : Fin (r + 2) → R) (hd : ∀ i, d i ≠ 0) (j : Fin (r + 2)) (hj : j.val ≠ 0) :
    let a := d (0 : Fin (r + 2))
    let b := d j
    let g := EuclideanDomain.gcd a b
    ∃ (L R₀ : GL (Fin (r + 2)) R) (d' : Fin (r + 2) → R),
      (∀ i, d' i ≠ 0) ∧ d' (0 : Fin (r + 2)) = g ∧
      (∀ i, i ≠ (0 : Fin (r + 2)) → i ≠ j → d' i = d i) ∧
      (L : Matrix (Fin (r + 2)) (Fin (r + 2)) R) * diagonal d *
        (R₀ : Matrix (Fin (r + 2)) (Fin (r + 2)) R) = diagonal d' := by
  intro a b g
  let e := genEquiv r j hj
  let p := a / g
  let q := b / g
  let d' : Fin (r + 2) → R := fun i ↦
    if i = (0 : Fin (r + 2)) then g else if i = j then p * q * g else d i
  have ha : a ≠ 0 := hd 0
  have hb : b ≠ 0 := hd j
  have hg : g ≠ 0 := gcd_ne_zero_of_ne_zero_left ha
  have hpg : p * g = a :=
    (mul_comm p g).trans (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left a b))
  have hqg : q * g = b :=
    (mul_comm q g).trans (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right a b))
  have hpqg : p * q * g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (hpg.symm ▸ ha))
      (left_ne_zero_of_mul (hqg.symm ▸ hb))) hg
  have hd'_ne : ∀ i, d' i ≠ 0 := fun i ↦ by
    dsimp only [d']
    split_ifs <;> [exact hg; exact hpqg; exact hd i]
  let L22 : SpecialLinearGroup (Fin 2) R :=
    ⟨mat2 (EuclideanDomain.gcdA a b) (EuclideanDomain.gcdB a b) (-q) p, bezout_2x2_det_L a b ha⟩
  let R22 : SpecialLinearGroup (Fin 2) R :=
    ⟨mat2 (1 : R) (-(EuclideanDomain.gcdB a b * q)) 1 (1 - EuclideanDomain.gcdB a b * q),
      bezout_2x2_det_R a b⟩
  let L_big : GL (Fin (r + 2)) R := e.symm.reindexGL R (fromBlocksGL (L22 : GL (Fin 2) R) 1)
  let R_big : GL (Fin (r + 2)) R := e.symm.reindexGL R (fromBlocksGL (R22 : GL (Fin 2) R) 1)
  refine ⟨L_big, R_big, d', hd'_ne, by simp [d'],
    fun i hi1 hi2 ↦ by simp only [d', ite_eq_right hi1, ite_eq_right hi2], ?_⟩
  · have hH : diagonal (fun i : Fin 2 ↦ (d ∘ e.symm) (Sum.inl i)) = diag2 a b := by
      ext i m; fin_cases i <;> fin_cases m <;>
        simp [diag2, Function.comp_apply, e, genEquiv_symm_inl0, genEquiv_symm_inl1, a, b]
    have hH' : diagonal (fun i : Fin 2 ↦ (d' ∘ e.symm) (Sum.inl i)) = diag2 g (p * q * g) := by
      have hj0 : j ≠ (0 : Fin (r + 2)) := fun h ↦ hj (by rw [h]; rfl)
      ext i m; fin_cases i <;> fin_cases m <;>
        simp [diag2, Function.comp_apply, e, genEquiv_symm_inl0, genEquiv_symm_inl1, d', hj0]
    simpa only [L_big, R_big, Equiv.coe_reindexGL, Equiv.symm_symm, fromBlocksGL,
      SpecialLinearGroup.coe_GL_coe_matrix, GeneralLinearGroup.coe_one] using
      blockEmbed_mul_diagonal_eq r e d d' _ _ (diag2 a b) (diag2 g (p * q * g)) hH hH'
        (bezout_2x2_mul a b ha) fun i ↦ by
          simp only [Function.comp_apply, d']
          rw [ite_eq_right (genEquiv_symm_inr_ne_zero r j hj i),
            ite_eq_right (genEquiv_symm_inr_ne_j r j hj i)]

private lemma ideal_span_lt_gcd_of_not_dvd {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {a b : R} (hndvd : ¬ a ∣ b) : Ideal.span {a} < Ideal.span {EuclideanDomain.gcd a b} := by
  refine lt_of_le_of_ne
    (Ideal.span_singleton_le_span_singleton.mpr (EuclideanDomain.gcd_dvd_left a b)) fun heq ↦ ?_
  exact hndvd ((Ideal.span_singleton_le_span_singleton.mp heq.symm.le).trans
    (EuclideanDomain.gcd_dvd_right a b))

private lemma make_first_divide_all {R : Type*} [EuclideanDomain R]
    (r : ℕ) (d : Fin (r + 2) → R) (hd : ∀ i, d i ≠ 0) :
    ∃ (d' : Fin (r + 2) → R) (_ : ∀ i, d' i ≠ 0) (_ : ∀ j, d' (0 : Fin (r + 2)) ∣ d' j)
      (L R₀ : GL (Fin (r + 2)) R),
      (L : Matrix (Fin (r + 2)) (Fin (r + 2)) R) * diagonal d *
        (R₀ : Matrix (Fin (r + 2)) (Fin (r + 2)) R) = diagonal d' := by
  classical
  suffices h : ∀ (I : Ideal R) (d : Fin (r + 2) → R), (∀ i, d i ≠ 0) →
      Ideal.span {d (0 : Fin (r + 2))} = I →
      ∃ (d' : Fin (r + 2) → R) (_ : ∀ i, d' i ≠ 0) (_ : ∀ j, d' (0 : Fin (r + 2)) ∣ d' j)
        (L R₀ : GL (Fin (r + 2)) R),
        (L : Matrix (Fin (r + 2)) (Fin (r + 2)) R) * diagonal d *
          (R₀ : Matrix (Fin (r + 2)) (Fin (r + 2)) R) = diagonal d' from
    h (Ideal.span {d 0}) d hd rfl
  intro I
  induction I using WellFounded.induction
    (wellFounded_gt : WellFounded (· > · : Ideal R → Ideal R → Prop))
  case h I ih =>
    intro d hd hI
    by_cases hall : ∀ j, d (0 : Fin (r + 2)) ∣ d j
    · exact ⟨d, hd, hall, 1, 1, by simp⟩
    · push Not at hall
      obtain ⟨j, hj_ndvd⟩ := hall
      have hj_ne : j.val ≠ 0 := fun h ↦ hj_ndvd ((Fin.ext h : j = 0) ▸ dvd_refl _)
      obtain ⟨L₁, R₁, d₁, hd₁_ne, hd₁_zero, _, hmul₁⟩ := gcd_step_general r d hd j hj_ne
      have hlt : Ideal.span {d₁ (0 : Fin (r + 2))} > I := by
        rw [← hI, hd₁_zero]; exact ideal_span_lt_gcd_of_not_dvd hj_ndvd
      obtain ⟨d₂, hd₂_ne, hd₂_div, L₂, R₂, hmul₂⟩ :=
        ih (Ideal.span {d₁ (0 : Fin (r + 2))}) hlt d₁ hd₁_ne rfl
      refine ⟨d₂, hd₂_ne, hd₂_div, L₂ * L₁, R₁ * R₂, ?_⟩
      simp only [Units.val_mul]
      calc (L₂ : Matrix _ _ R) * (L₁ : Matrix _ _ R) * diagonal d *
          ((R₁ : Matrix _ _ R) * (R₂ : Matrix _ _ R))
          = (L₂ : Matrix _ _ R) * ((L₁ : Matrix _ _ R) * diagonal d * (R₁ : Matrix _ _ R)) *
              (R₂ : Matrix _ _ R) := by simp only [Matrix.mul_assoc]
        _ = diagonal d₂ := by rw [hmul₁, hmul₂]

private def fin1Sum (r : ℕ) : Fin (r + 1) ≃ Fin 1 ⊕ Fin r :=
  (Fin.castOrderIso (show r + 1 = 1 + r by omega)).toEquiv.trans finSumFinEquiv.symm

private lemma fin1Sum_zero (r : ℕ) : fin1Sum r (0 : Fin (r + 1)) = Sum.inl (0 : Fin 1) := by
  unfold fin1Sum; simp [Equiv.trans_apply, Fin.castOrderIso]; rfl

private lemma fin1Sum_succ (r : ℕ) (i : Fin r) :
    fin1Sum r ⟨i.val + 1, by omega⟩ = Sum.inr i := by
  unfold fin1Sum; simp only [Equiv.trans_apply, Fin.castOrderIso]; rw [Equiv.symm_apply_eq]
  simp only [finSumFinEquiv, Fin.addCases, Equiv.coe_fn_mk, Fin.cast_mk, Order.lt_one_iff,
    Fin.val_eq_zero_iff, eq_rec_constant, Sum.elim_inr]
  ext; simp only [Fin.val_natAdd]; omega

private lemma diagonal_comp_fin1Sum_symm {α : Type*} [Zero α] {r : ℕ} (f : Fin (r + 1) → α) :
    diagonal (f ∘ (fin1Sum r).symm) =
      fromBlocks (diagonal (fun _ : Fin 1 ↦ f 0)) 0 0
        (diagonal (fun i : Fin r ↦ f ⟨i.val + 1, by omega⟩)) := by
  rw [Matrix.fromBlocks_diagonal]; congr 1; funext x
  cases x with
  | inl i =>
    fin_cases i
    simp [(fin1Sum r).symm_apply_eq.mpr (fin1Sum_zero r).symm]
  | inr i =>
    simp [(fin1Sum r).symm_apply_eq.mpr (fin1Sum_succ r i).symm]

private lemma glSuccEmbed_mul_diagonal {R : Type*} [CommRing R] (r : ℕ) (d : Fin (r + 2) → R)
    (L R₀ : GL (Fin (r + 1)) R) (d'_tail : Fin (r + 1) → R) (hmul :
      (L : Matrix (Fin (r + 1)) (Fin (r + 1)) R) *
        diagonal (fun i : Fin (r + 1) ↦ d ⟨i.val + 1, by omega⟩) *
        (R₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = diagonal d'_tail) :
    let e := fin1Sum (r + 1)
    let d_out : Fin (r + 2) → R := fun i ↦
      if i = (0 : Fin (r + 2)) then d 0 else d'_tail ⟨i.val - 1, by omega⟩
    (e.symm.reindexGL R (fromBlocksGL 1 L) : Matrix (Fin (r + 2)) (Fin (r + 2)) R) * diagonal d *
      (e.symm.reindexGL R (fromBlocksGL 1 R₀) : Matrix (Fin (r + 2)) (Fin (r + 2)) R) =
      diagonal d_out := by
  intro e d_out
  have hsub : ∀ f : Fin (r + 2) → R,
      (diagonal (f ∘ e.symm)).submatrix e e = diagonal f := fun f ↦ by simp [Function.comp_def]
  rw [show diagonal d = (diagonal (d ∘ e.symm)).submatrix e e from (hsub d).symm]
  simp only [Equiv.coe_reindexGL, Equiv.symm_symm, fromBlocksGL,
    GeneralLinearGroup.coe_one, Matrix.submatrix_mul_equiv]
  rw [diagonal_comp_fin1Sum_symm d, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [show diagonal d_out = (diagonal (d_out ∘ e.symm)).submatrix e e from (hsub d_out).symm]
  congr 1; rw [diagonal_comp_fin1Sum_symm d_out]
  have h0 : d_out 0 = d 0 := by simp [d_out]
  have htail : (fun i : Fin (r + 1) ↦ d_out ⟨i.val + 1, by omega⟩) = d'_tail := by
    funext i; simp [d_out]
  rw [h0, htail, hmul]

private lemma divChain_prepend {R : Type*} [CommRing R] (r : ℕ) (c : R)
    (d_tail' : Fin (r + 1) → R) (hc : ∀ i, c ∣ d_tail' i)
    (htail : ∀ (i : ℕ) (hi : i + 1 < r + 1), d_tail' ⟨i, by omega⟩ ∣ d_tail' ⟨i + 1, hi⟩)
    (i : ℕ) (hi : i + 1 < r + 2) :
    (if (⟨i, by omega⟩ : Fin (r + 2)) = 0 then c else d_tail' ⟨i - 1, by omega⟩) ∣
      (if (⟨i + 1, hi⟩ : Fin (r + 2)) = 0 then c else d_tail' ⟨i + 1 - 1, by omega⟩) := by
  cases i with
  | zero =>
    rw [ite_eq_left (show (⟨0, by omega⟩ : Fin (r + 2)) = 0 from rfl),
      ite_eq_right (show (⟨1, hi⟩ : Fin (r + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp))]
    exact hc ⟨0, by omega⟩
  | succ i =>
    rw [ite_eq_right (show (⟨i + 1, by omega⟩ : Fin (r + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp)),
      ite_eq_right (show (⟨i + 2, hi⟩ : Fin (r + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp))]
    exact htail i (by omega)

private lemma exists_divChain_of_ne_zero_diagonal_succ {R : Type*} [EuclideanDomain R] {r : ℕ}
    (ih : ∀ d : Fin (r + 1) → R, (∀ i, d i ≠ 0) →
      ∃ (d' : Fin (r + 1) → R) (_ : ∀ i, d' i ≠ 0)
        (_ : ∀ (i : ℕ) (hi : i + 1 < r + 1), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩)
        (L R₀ : GL (Fin (r + 1)) R),
        (L : Matrix (Fin (r + 1)) (Fin (r + 1)) R) * diagonal d *
          (R₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = diagonal d')
    (d : Fin (r + 2) → R) (hd : ∀ i, d i ≠ 0) :
    ∃ (d' : Fin (r + 2) → R) (_ : ∀ i, d' i ≠ 0)
      (_ : ∀ (i : ℕ) (hi : i + 1 < r + 2), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩)
      (L R₀ : GL (Fin (r + 2)) R),
      (L : Matrix (Fin (r + 2)) (Fin (r + 2)) R) * diagonal d *
        (R₀ : Matrix (Fin (r + 2)) (Fin (r + 2)) R) = diagonal d' := by
  classical
  obtain ⟨d₁, hd₁_ne, hd₁_div, L₁, R₁, hmul₁⟩ := make_first_divide_all r d hd
  obtain ⟨d_tail', hd_tail'_ne, hd_tail'_chain, L_tail, R_tail, hmul_tail⟩ :=
    ih (fun i : Fin (r + 1) ↦ d₁ ⟨i.val + 1, by omega⟩) (fun i ↦ hd₁_ne ⟨i.val + 1, by omega⟩)
  let d₂ : Fin (r + 2) → R := fun i ↦
    if i = (0 : Fin (r + 2)) then d₁ 0 else d_tail' ⟨i.val - 1, by omega⟩
  have hd₂_ne : ∀ i, d₂ i ≠ 0 := fun i ↦ by
    dsimp only [d₂]; split_ifs <;> [exact hd₁_ne 0; exact hd_tail'_ne _]
  have hd₂_chain := divChain_prepend r (d₁ 0) d_tail'
    (fun i ↦ dvd_diag_of_dvd_entries
      (diagonal fun j : Fin (r + 1) ↦ d₁ ⟨j.val + 1, by omega⟩) (d₁ 0) d_tail'
      (L_tail : Matrix _ _ R) (R_tail : Matrix _ _ R) hmul_tail
      (fun p q ↦ by
        rcases eq_or_ne p q with rfl | hpq
        · simpa using hd₁_div ⟨p.val + 1, by omega⟩
        · simp [diagonal_apply_ne _ hpq]) i) hd_tail'_chain
  let e := fin1Sum (r + 1)
  refine ⟨d₂, hd₂_ne, hd₂_chain, e.symm.reindexGL R (fromBlocksGL 1 L_tail) * L₁,
    R₁ * e.symm.reindexGL R (fromBlocksGL 1 R_tail), ?_⟩
  simp only [Units.val_mul]
  rw [show (_ * (L₁ : Matrix _ _ R)) * diagonal d * ((R₁ : Matrix _ _ R) * _) =
        (e.symm.reindexGL R (fromBlocksGL 1 L_tail) : Matrix _ _ R) *
          ((L₁ : Matrix _ _ R) * diagonal d * (R₁ : Matrix _ _ R)) *
          (e.symm.reindexGL R (fromBlocksGL 1 R_tail) : Matrix _ _ R) by simp [Matrix.mul_assoc],
    hmul₁, glSuccEmbed_mul_diagonal r d₁ L_tail R_tail d_tail' hmul_tail]

private lemma dvd_of_le_of_chain {R : Type*} [CommRing R] {r : ℕ} {d : Fin r → R}
    (hchain : ∀ (i : ℕ) (hi : i + 1 < r), d ⟨i, by omega⟩ ∣ d ⟨i + 1, hi⟩)
    {i j : Fin r} (hij : i ≤ j) : d i ∣ d j := by
  suffices h : ∀ (t : ℕ) (ht : i.val + t < r), d i ∣ d ⟨i.val + t, ht⟩ by
    simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.val - i.val) (by omega)
  intro t; induction t with
  | zero => intro _; exact dvd_rfl
  | succ m ih => exact fun ht ↦ dvd_trans (ih (by omega)) (hchain (i.val + m) ht)

private lemma exists_divChain_of_ne_zero_diagonal {R : Type*} [EuclideanDomain R]
    {r : ℕ} (d : Fin r → R) (hd : ∀ i, d i ≠ 0) :
    ∃ (d' : Fin r → R) (_ : ∀ i, d' i ≠ 0) (_ : ∀ ⦃i j : Fin r⦄, i ≤ j → d' i ∣ d' j)
      (L R₀ : GL (Fin r) R),
      (L : Matrix (Fin r) (Fin r) R) * diagonal d * (R₀ : Matrix (Fin r) (Fin r) R) =
        diagonal d' := by
  classical
  suffices h : ∀ (m : ℕ) (d : Fin m → R), (∀ i, d i ≠ 0) →
      ∃ (d' : Fin m → R) (_ : ∀ i, d' i ≠ 0)
        (_ : ∀ (i : ℕ) (hi : i + 1 < m), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩)
        (L R₀ : GL (Fin m) R),
        (L : Matrix (Fin m) (Fin m) R) * diagonal d * (R₀ : Matrix (Fin m) (Fin m) R) =
          diagonal d' by
    obtain ⟨d', hd'_ne, hd'_chain, L, R₀, hmul⟩ := h r d hd
    exact ⟨d', hd'_ne, fun _ _ hij ↦ dvd_of_le_of_chain hd'_chain hij, L, R₀, hmul⟩
  intro m; induction m with
  | zero => exact fun d hd ↦ ⟨d, hd, fun i hi ↦ by omega, 1, 1, by simp⟩
  | succ m ih => cases m with
    | zero => exact fun d hd ↦ ⟨d, hd, fun i hi ↦ by omega, 1, 1, by simp⟩
    | succ k => exact exists_divChain_of_ne_zero_diagonal_succ ih

private lemma rectDiagonal_submatrix_finSum {R : Type*} [Zero R] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) (a : Fin r → R) :
    let eK := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrk))
    let eM := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrm))
    (rectDiagonal k m a).submatrix eK eM = fromBlocks (diagonal a) 0 0 0 := by
  intro eK eM; ext i j
  cases i with
  | inl i => cases j with
    | inl j =>
      have hi : (eK (Sum.inl i) : ℕ) = (i : ℕ) := by simp [eK]
      have hj : (eM (Sum.inl j) : ℕ) = (j : ℕ) := by simp [eM]
      by_cases hij : i = j
      · subst hij
        have heq : (⟨(eK (Sum.inl i) : ℕ), hi ▸ i.isLt⟩ : Fin r) = i := Fin.ext hi
        simp [rectDiagonal_apply_same k m a _ _ (hi.trans hj.symm) (hi ▸ i.isLt), heq]
      · have hne : (eK (Sum.inl i) : ℕ) ≠ (eM (Sum.inl j) : ℕ) := by
          rw [hi, hj]; exact Fin.val_ne_of_ne hij
        simp [rectDiagonal_apply_ne k m a hne, hij]
    | inr j =>
      have hi : (eK (Sum.inl i) : ℕ) = (i : ℕ) := by simp [eK]
      have hj : (eM (Sum.inr j) : ℕ) = r + (j : ℕ) := by simp [eM]
      have hne : (eK (Sum.inl i) : ℕ) ≠ (eM (Sum.inr j) : ℕ) := by omega
      simp [rectDiagonal_apply_ne k m a hne]
  | inr i =>
    have hi : (eK (Sum.inr i) : ℕ) = r + (i : ℕ) := by simp [eK]
    cases j <;> simp [rectDiagonal_apply_of_ge k m a (by omega : r ≤ (eK (Sum.inr i) : ℕ))]

private lemma liftGL_mul_rectDiagonal_mul_liftGL {R : Type*} [Semiring R] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) (L₁ R₁ : GL (Fin r) R) (a d : Fin r → R)
    (hSNF : (L₁ : Matrix (Fin r) (Fin r) R) * diagonal a * (R₁ : Matrix (Fin r) (Fin r) R) =
      diagonal d) :
    let eK := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrk))
    let eM := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrm))
    (eK.reindexGL R (fromBlocksGL L₁ 1) : Matrix (Fin k) (Fin k) R) * rectDiagonal k m a *
      (eM.reindexGL R (fromBlocksGL R₁ 1) : Matrix (Fin m) (Fin m) R) = rectDiagonal k m d := by
  intro eK eM
  have hsubA : rectDiagonal k m a = (fromBlocks (diagonal a) 0 0 0).submatrix eK.symm eM.symm := by
    rw [← rectDiagonal_submatrix_finSum hrk hrm a, submatrix_submatrix, Equiv.self_comp_symm,
      Equiv.self_comp_symm, submatrix_id_id]
  have hsubD : rectDiagonal k m d = (fromBlocks (diagonal d) 0 0 0).submatrix eK.symm eM.symm := by
    rw [← rectDiagonal_submatrix_finSum hrk hrm d, submatrix_submatrix, Equiv.self_comp_symm,
      Equiv.self_comp_symm, submatrix_id_id]
  rw [hsubA, hsubD]
  simp only [Equiv.coe_reindexGL, fromBlocksGL, Matrix.submatrix_mul_equiv]
  congr 1
  rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hSNF]

/-- **General rectangular Smith normal form over a Euclidean domain.** Every `k × m` matrix `A`
over a Euclidean domain `R` admits `r ≤ k`, `r ≤ m`, unimodular matrices `U : GL (Fin k) R` and
`V : GL (Fin m) R`, and nonzero invariant factors `d : Fin r → R` forming a divisibility chain
`i ≤ j → d i ∣ d j` such that `U * A * V = rectDiagonal k m d`. -/
theorem exists_rect_smith_normal_form_euclidean {R : Type*} [EuclideanDomain R]
    {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) :
    ∃ (r : ℕ) (_ : r ≤ k) (_ : r ≤ m) (U : GL (Fin k) R) (V : GL (Fin m) R)
      (d : Fin r → R),
      (∀ i : Fin r, d i ≠ 0) ∧
      (∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin k) (Fin k) R) * A * (V : Matrix (Fin m) (Fin m) R) =
        rectDiagonal k m d := by
  classical
  obtain ⟨r, hrk, hrm, U₀, V₀, a, ha_ne, hdiag⟩ := exists_mul_mul_eq_rectDiagonal A
  obtain ⟨d, hd_ne, hd_dvd, L₁, R₁, hSNF⟩ := exists_divChain_of_ne_zero_diagonal a ha_ne
  let eK := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrk))
  let eM := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrm))
  let U₁ : GL (Fin k) R := eK.reindexGL R (fromBlocksGL L₁ 1)
  let V₁ : GL (Fin m) R := eM.reindexGL R (fromBlocksGL R₁ 1)
  refine ⟨r, hrk, hrm, U₁ * U₀, V₀ * V₁, d, hd_ne, hd_dvd, ?_⟩; simp only [Units.val_mul]
  calc (U₁ : Matrix (Fin k) (Fin k) R) * (U₀ : Matrix (Fin k) (Fin k) R) * A *
      ((V₀ : Matrix (Fin m) (Fin m) R) * (V₁ : Matrix (Fin m) (Fin m) R))
      = (U₁ : Matrix (Fin k) (Fin k) R) * ((U₀ : Matrix (Fin k) (Fin k) R) * A *
          (V₀ : Matrix (Fin m) (Fin m) R)) * (V₁ : Matrix (Fin m) (Fin m) R) := by
        simp only [Matrix.mul_assoc]
    _ = (U₁ : Matrix (Fin k) (Fin k) R) * rectDiagonal k m a * (V₁ : Matrix (Fin m) (Fin m) R) := by
        rw [hdiag]
    _ = rectDiagonal k m d := liftGL_mul_rectDiagonal_mul_liftGL hrk hrm L₁ R₁ a d hSNF

/-- **Square Smith normal form over a Euclidean domain.** Every `n × n` matrix `A` over a
Euclidean domain `R` is `GL_n(R) × GL_n(R)`-equivalent to `diagonal d` whose entries form a
divisibility chain `i ≤ j → d i ∣ d j` (trailing zeros appear when `A` is singular). -/
theorem exists_smith_normal_form_euclidean {R : Type*} [EuclideanDomain R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∃ (U V : GL (Fin n) R) (d : Fin n → R),
      (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) = diagonal d := by
  obtain ⟨r, hrn, _, U, V, d₀, _, hd₀_dvd, hSNF⟩ := exists_rect_smith_normal_form_euclidean A
  let d : Fin n → R := fun i ↦ if hi : (i : ℕ) < r then d₀ ⟨i, hi⟩ else 0
  refine ⟨U, V, d, fun i j hij ↦ ?_, ?_⟩
  · dsimp only [d]; split_ifs with hi hj hj
    · exact hd₀_dvd (Fin.mk_le_mk.mpr (Fin.val_le_of_le hij))
    · exact dvd_zero _
    · exact False.elim (hi (lt_of_le_of_lt (Fin.val_le_of_le hij) hj))
    · exact dvd_zero _
  · rw [hSNF]; ext i j
    by_cases h : (i : ℕ) = (j : ℕ)
    · obtain rfl : i = j := Fin.ext h; rw [diagonal_apply_eq]
      by_cases hi : (i : ℕ) < r
      · rw [rectDiagonal_apply_same n n d₀ i i rfl hi]; simp [d, hi]
      · rw [rectDiagonal_apply_of_ge n n d₀ (Nat.le_of_not_lt hi)]; simp [d, hi]
    · rw [rectDiagonal_apply_ne n n d₀ h, diagonal_apply_ne d (fun hij ↦ h (congrArg Fin.val hij))]

end EuclideanSmithNormalForm

/-! ### Monic rectangular Smith normal form over polynomial rings `K[X]` -/

section PolynomialSmithNormalForm

open Polynomial

/-- **Monic rectangular Smith normal form over `K[X]`.** For any field `K` and any `k × m`
polynomial matrix `A : Matrix (Fin k) (Fin m) K[X]`, there exist `r ≤ k`, `r ≤ m`, unimodular
polynomial matrices `U : GL (Fin k) K[X]` and `V : GL (Fin m) K[X]`, and monic invariant factors
`d : Fin r → K[X]` forming a divisibility chain `i ≤ j → d i ∣ d j` such that
`U * A * V = rectDiagonal k m d`. -/
theorem exists_rect_smith_normal_form_polynomial {K : Type*} [Field K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K[X]) :
    ∃ (r : ℕ) (_ : r ≤ k) (_ : r ≤ m) (U : GL (Fin k) K[X]) (V : GL (Fin m) K[X])
      (d : Fin r → K[X]),
      (∀ i : Fin r, (d i).Monic) ∧
      (∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
        rectDiagonal k m d := by
  obtain ⟨r, hrk, hrm, U₀, V₀, d₀, hd₀_ne, hd₀_dvd, hSNF⟩ :=
    exists_rect_smith_normal_form_euclidean A
  let u : Fin k → K[X] := fun i ↦
    if hi : (i : ℕ) < r then Polynomial.C (d₀ ⟨i, hi⟩).leadingCoeff⁻¹ else 1
  let uInv : Fin k → K[X] := fun i ↦
    if hi : (i : ℕ) < r then Polynomial.C (d₀ ⟨i, hi⟩).leadingCoeff else 1
  have hu_pair : diagonal u * diagonal uInv = 1 ∧ diagonal uInv * diagonal u = 1 := by
    constructor <;>
    · rw [diagonal_mul_diagonal, diagonal_eq_one]; funext i; dsimp only [u, uInv]
      split_ifs with hi
      · have hlc : (d₀ ⟨i, hi⟩).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (hd₀_ne ⟨i, hi⟩)
        rw [← Polynomial.C_mul]; simp [inv_mul_cancel₀ hlc, mul_inv_cancel₀ hlc]
      · exact one_mul 1
  let D : GL (Fin k) K[X] := ⟨diagonal u, diagonal uInv, hu_pair.1, hu_pair.2⟩
  let d : Fin r → K[X] := fun i ↦ d₀ i * Polynomial.C (d₀ i).leadingCoeff⁻¹
  have hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j := fun i j hij ↦
    (Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr (hd₀_ne i))))).mul_right_dvd.mpr
      ((hd₀_dvd hij).trans (dvd_mul_right _ _))
  refine ⟨r, hrk, hrm, D * U₀, V₀, d, fun i ↦ Polynomial.monic_mul_leadingCoeff_inv (hd₀_ne i),
    hd_dvd, ?_⟩
  simp only [Units.val_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U₀ : Matrix (Fin k) (Fin k) K[X]), hSNF]
  refine Matrix.ext fun i j ↦ ?_; rw [diagonal_mul]
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
  · rw [rectDiagonal_apply_same k m d₀ i j h.1 h.2, rectDiagonal_apply_same k m d i j h.1 h.2]
    dsimp only [u, d]; rw [dite_eq_left h.2, mul_comm]
  · simp [rectDiagonal_def, h]

end PolynomialSmithNormalForm

/-! ### Unimodular block partitions and projections -/

section BlockPartitions

section

variable {k r : ℕ} {R : Type*}

/-- The leading `r` columns `M_{*, 0..r-1}` of a `k × k` matrix `M`, given `r ≤ k`. -/
@[expose]
def colsPrefix (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin r) R :=
  M.submatrix id (Fin.castLE hrk)

theorem colsPrefix_def (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) :
    colsPrefix hrk M = M.submatrix id (Fin.castLE hrk) := rfl

@[simp, grind =]
theorem colsPrefix_apply (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) (i : Fin k) (j : Fin r) :
    colsPrefix hrk M i j = M i (Fin.castLE hrk j) := rfl

/-- The trailing `k - r` columns `M_{*, r..k-1}` of a `k × k` matrix `M`, given `r ≤ k`. -/
@[expose]
def colsSuffix (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin (k - r)) R :=
  M.submatrix id (fun i ↦ ⟨r + i.1, by omega⟩)

theorem colsSuffix_def (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) :
    colsSuffix hrk M = M.submatrix id (fun i ↦ ⟨r + i.1, by omega⟩) := rfl

@[simp, grind =]
theorem colsSuffix_apply (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R)
    (i : Fin k) (j : Fin (k - r)) : colsSuffix hrk M i j = M i ⟨r + j.1, by omega⟩ := rfl

/-- The leading `r` rows `M_{0..r-1, *}` of a `k × k` matrix `M`, given `r ≤ k`. -/
@[expose]
def rowsPrefix (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin r) (Fin k) R :=
  M.submatrix (Fin.castLE hrk) id

theorem rowsPrefix_def (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) :
    rowsPrefix hrk M = M.submatrix (Fin.castLE hrk) id := rfl

@[simp, grind =]
theorem rowsPrefix_apply (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) (i : Fin r) (j : Fin k) :
    rowsPrefix hrk M i j = M (Fin.castLE hrk i) j := rfl

/-- The trailing `k - r` rows `M_{r..k-1, *}` of a `k × k` matrix `M`, given `r ≤ k`. -/
@[expose]
def rowsSuffix (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin (k - r)) (Fin k) R :=
  M.submatrix (fun i ↦ ⟨r + i.1, by omega⟩) id

theorem rowsSuffix_def (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) :
    rowsSuffix hrk M = M.submatrix (fun i ↦ ⟨r + i.1, by omega⟩) id := rfl

@[simp, grind =]
theorem rowsSuffix_apply (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R)
    (i : Fin (k - r)) (j : Fin k) : rowsSuffix hrk M i j = M ⟨r + i.1, by omega⟩ j := rfl

end

section BlockIdentities

section

variable {k r : ℕ} {R : Type*} [Semiring R]

private lemma rowsPrefix_mul_colsPrefix_of_mul_eq_one
    (hrk : r ≤ k) {M N : Matrix (Fin k) (Fin k) R} (hMN : M * N = 1) :
    rowsPrefix hrk M * colsPrefix hrk N = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congrFun (congrFun hMN (Fin.castLE hrk i)) (Fin.castLE hrk j)

private lemma rowsSuffix_mul_colsPrefix_of_mul_eq_one
    (hrk : r ≤ k) {M N : Matrix (Fin k) (Fin k) R} (hMN : M * N = 1) :
    rowsSuffix hrk M * colsPrefix hrk N = 0 := by
  ext i j
  have hne : (⟨r + i.1, by omega⟩ : Fin k) ≠ Fin.castLE hrk j :=
    fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
    congrFun (congrFun hMN ⟨r + i.1, by omega⟩) (Fin.castLE hrk j)

private lemma rowsPrefix_mul_colsSuffix_of_mul_eq_one
    (hrk : r ≤ k) {M N : Matrix (Fin k) (Fin k) R} (hMN : M * N = 1) :
    rowsPrefix hrk M * colsSuffix hrk N = 0 := by
  ext i j
  have hne : Fin.castLE hrk i ≠ (⟨r + j.1, by omega⟩ : Fin k) :=
    fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
    congrFun (congrFun hMN (Fin.castLE hrk i)) ⟨r + j.1, by omega⟩

private lemma rowsSuffix_mul_colsSuffix_of_mul_eq_one
    (hrk : r ≤ k) {M N : Matrix (Fin k) (Fin k) R} (hMN : M * N = 1) :
    rowsSuffix hrk M * colsSuffix hrk N = 1 := by
  ext i j
  have heq_iff : (⟨r + i.1, by omega⟩ : Fin k) = ⟨r + j.1, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  simpa [Matrix.mul_apply, Matrix.one_apply, heq_iff] using
    congrFun (congrFun hMN ⟨r + i.1, by omega⟩) ⟨r + j.1, by omega⟩

private lemma colsPrefix_mul_rowsPrefix_add_of_mul_eq_one
    (hrk : r ≤ k) {M N : Matrix (Fin k) (Fin k) R} (hMN : M * N = 1) :
    colsPrefix hrk M * rowsPrefix hrk N + colsSuffix hrk M * rowsSuffix hrk N = 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, colsPrefix_apply, rowsPrefix_apply,
    colsSuffix_apply, rowsSuffix_apply]
  let e : Fin r ⊕ Fin (k - r) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrk))
  have hsum : (∑ t : Fin k, M i t * N t j) =
      (∑ t : Fin r, M i (Fin.castLE hrk t) * N (Fin.castLE hrk t) j) +
        (∑ t : Fin (k - r), M i ⟨r + t.1, by omega⟩ * N ⟨r + t.1, by omega⟩ j) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hl : ∀ t : Fin r, e (Sum.inl t) = Fin.castLE hrk t := fun t ↦ by ext; simp [e]
    have hr : ∀ t : Fin (k - r), e (Sum.inr t) = ⟨r + t.1, by omega⟩ := fun t ↦ by ext; simp [e]
    simp_rw [hl, hr]
  rw [← hsum, ← Matrix.mul_apply, hMN]

/-- Biorthogonality of leading inverse rows and leading columns of `U : GL (Fin k) R`. -/
theorem rowsPrefix_inv_mul_colsPrefix (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
      colsPrefix hrk (U : Matrix (Fin k) (Fin k) R) = 1 :=
  rowsPrefix_mul_colsPrefix_of_mul_eq_one hrk U.inv_mul

/-- Biorthogonality of trailing inverse rows and leading columns of `U : GL (Fin k) R`. -/
theorem rowsSuffix_inv_mul_colsPrefix (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsSuffix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
      colsPrefix hrk (U : Matrix (Fin k) (Fin k) R) = 0 :=
  rowsSuffix_mul_colsPrefix_of_mul_eq_one hrk U.inv_mul

/-- Biorthogonality of leading inverse rows and trailing columns of `U : GL (Fin k) R`. -/
theorem rowsPrefix_inv_mul_colsSuffix (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
      colsSuffix hrk (U : Matrix (Fin k) (Fin k) R) = 0 :=
  rowsPrefix_mul_colsSuffix_of_mul_eq_one hrk U.inv_mul

/-- Biorthogonality of trailing inverse rows and trailing columns of `U : GL (Fin k) R`. -/
theorem rowsSuffix_inv_mul_colsSuffix (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsSuffix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
      colsSuffix hrk (U : Matrix (Fin k) (Fin k) R) = 1 :=
  rowsSuffix_mul_colsSuffix_of_mul_eq_one hrk U.inv_mul

/-- Block resolution of the identity for `U : GL (Fin k) R`. -/
theorem colsPrefix_mul_rowsPrefix_inv_add (hrk : r ≤ k) (U : GL (Fin k) R) :
    colsPrefix hrk (U : Matrix (Fin k) (Fin k) R) *
        rowsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) +
      colsSuffix hrk (U : Matrix (Fin k) (Fin k) R) *
        rowsSuffix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) = 1 :=
  colsPrefix_mul_rowsPrefix_add_of_mul_eq_one hrk U.mul_inv

/-- Biorthogonality of leading rows and leading inverse columns of `U : GL (Fin k) R`. -/
theorem rowsPrefix_mul_colsPrefix_inv (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsPrefix hrk (U : Matrix (Fin k) (Fin k) R) *
      colsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) = 1 :=
  rowsPrefix_mul_colsPrefix_of_mul_eq_one hrk U.mul_inv

/-- Biorthogonality of trailing rows and leading inverse columns of `U : GL (Fin k) R`. -/
theorem rowsSuffix_mul_colsPrefix_inv (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsSuffix hrk (U : Matrix (Fin k) (Fin k) R) *
      colsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) = 0 :=
  rowsSuffix_mul_colsPrefix_of_mul_eq_one hrk U.mul_inv

/-- Biorthogonality of leading rows and trailing inverse columns of `U : GL (Fin k) R`. -/
theorem rowsPrefix_mul_colsSuffix_inv (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsPrefix hrk (U : Matrix (Fin k) (Fin k) R) *
      colsSuffix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) = 0 :=
  rowsPrefix_mul_colsSuffix_of_mul_eq_one hrk U.mul_inv

/-- Biorthogonality of trailing rows and trailing inverse columns of `U : GL (Fin k) R`. -/
theorem rowsSuffix_mul_colsSuffix_inv (hrk : r ≤ k) (U : GL (Fin k) R) :
    rowsSuffix hrk (U : Matrix (Fin k) (Fin k) R) *
      colsSuffix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) = 1 :=
  rowsSuffix_mul_colsSuffix_of_mul_eq_one hrk U.mul_inv

/-- Block resolution of the identity for `U⁻¹` (`U : GL (Fin k) R`). -/
theorem colsPrefix_inv_mul_rowsPrefix_add (hrk : r ≤ k) (U : GL (Fin k) R) :
    colsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
        rowsPrefix hrk (U : Matrix (Fin k) (Fin k) R) +
      colsSuffix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
        rowsSuffix hrk (U : Matrix (Fin k) (Fin k) R) = 1 :=
  colsPrefix_mul_rowsPrefix_add_of_mul_eq_one hrk U.inv_mul

end

/-- Express `colsPrefix hrk M` as right multiplication by `rectDiagonal k r 1`. -/
theorem colsPrefix_eq_mul_rectDiagonal {k r : ℕ} {R : Type*} [Semiring R]
    (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) R) :
    colsPrefix hrk M = M * rectDiagonal k r (fun _ : Fin r ↦ (1 : R)) := by
  ext i j; rw [colsPrefix_apply, Matrix.mul_apply]; symm
  refine (Finset.sum_eq_single (Fin.castLE hrk j) ?_ ?_).trans ?_
  · intro t _ ht; rw [rectDiagonal_apply_ne k r _ (fun heq ↦ ht (Fin.ext heq)), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [rectDiagonal_apply_same k r _ (Fin.castLE hrk j) j rfl j.isLt, mul_one]

/-- Express `rowsPrefix hrm N` as left multiplication by `rectDiagonal r m 1`. -/
theorem rowsPrefix_eq_rectDiagonal_mul {m r : ℕ} {R : Type*} [Semiring R]
    (hrm : r ≤ m) (N : Matrix (Fin m) (Fin m) R) :
    rowsPrefix hrm N = rectDiagonal r m (fun _ : Fin r ↦ (1 : R)) * N := by
  ext i j; rw [rowsPrefix_apply, Matrix.mul_apply]; symm
  refine (Finset.sum_eq_single (Fin.castLE hrm i) ?_ ?_).trans ?_
  · intro t _ ht; rw [rectDiagonal_apply_ne r m _ (fun heq ↦ ht (Fin.ext heq.symm)), zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [rectDiagonal_apply_same r m _ i (Fin.castLE hrm i) rfl i.isLt, one_mul]

section

variable {k m r : ℕ} {R : Type*} [Semiring R]

/-- Rectangular diagonal factorization `rectDiagonal k m d =
rectDiagonal k r 1 * diagonal d * rectDiagonal r m 1`. -/
theorem rectDiagonal_eq_mul_diagonal_mul (d : Fin r → R) :
    rectDiagonal k m d =
      rectDiagonal k r (fun _ : Fin r ↦ (1 : R)) * diagonal d *
        rectDiagonal r m (fun _ : Fin r ↦ (1 : R)) := by
  rw [← rectDiagonal_eq_diagonal d, rectDiagonal_mul_rectDiagonal, rectDiagonal_mul_rectDiagonal]
  simp

/-- **Unimodular block reconstruction from a rectangular diagonalization.** If
`U * A * V = rectDiagonal k m d` with `U : GL (Fin k) R`, `V : GL (Fin m) R`, `r ≤ k`, and
`r ≤ m`, then `A = colsPrefix hrk (↑U⁻¹) * diagonal d * rowsPrefix hrm (↑V⁻¹)`. -/
theorem eq_colsPrefix_mul_diagonal_mul_rowsPrefix (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) R} {U : GL (Fin k) R} {V : GL (Fin m) R} {d : Fin r → R}
    (hSNF : (U : Matrix (Fin k) (Fin k) R) * A * (V : Matrix (Fin m) (Fin m) R) =
      rectDiagonal k m d) :
    A = colsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) * diagonal d *
      rowsPrefix hrm (↑V⁻¹ : Matrix (Fin m) (Fin m) R) := by
  have hA : A = (↑U⁻¹ : Matrix (Fin k) (Fin k) R) * rectDiagonal k m d *
      (↑V⁻¹ : Matrix (Fin m) (Fin m) R) :=
    ((U.inv_mul_mul_inv_eq_iff_mul_mul_eq V).mpr hSNF).symm
  rw [hA, rectDiagonal_eq_mul_diagonal_mul d, colsPrefix_eq_mul_rectDiagonal hrk,
    rowsPrefix_eq_rectDiagonal_mul hrm]
  simp only [Matrix.mul_assoc]

/-- Left annihilation of `A` by trailing rows of `U` when `U * A * V = rectDiagonal k m d`. -/
theorem rowsSuffix_mul_eq_zero_of_mul_mul_eq (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) R} {U : GL (Fin k) R} {V : GL (Fin m) R} {d : Fin r → R}
    (hSNF : (U : Matrix (Fin k) (Fin k) R) * A * (V : Matrix (Fin m) (Fin m) R) =
      rectDiagonal k m d) :
    rowsSuffix hrk (U : Matrix (Fin k) (Fin k) R) * A = 0 := by
  rw [eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, rowsSuffix_mul_colsPrefix_inv hrk U, Matrix.zero_mul, Matrix.zero_mul]

/-- Right annihilation of `A` by trailing columns of `V` when `U * A * V = rectDiagonal k m d`. -/
theorem mul_colsSuffix_eq_zero_of_mul_mul_eq (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) R} {U : GL (Fin k) R} {V : GL (Fin m) R} {d : Fin r → R}
    (hSNF : (U : Matrix (Fin k) (Fin k) R) * A * (V : Matrix (Fin m) (Fin m) R) =
      rectDiagonal k m d) :
    A * colsSuffix hrm (V : Matrix (Fin m) (Fin m) R) = 0 := by
  rw [eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF, Matrix.mul_assoc,
    rowsPrefix_inv_mul_colsSuffix hrm V, Matrix.mul_zero]

/-- Leading `r × r` diagonal extraction from `U * A * V = rectDiagonal k m d`. -/
theorem rowsPrefix_mul_colsPrefix_of_mul_mul_eq (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) R} {U : GL (Fin k) R} {V : GL (Fin m) R} {d : Fin r → R}
    (hSNF : (U : Matrix (Fin k) (Fin k) R) * A * (V : Matrix (Fin m) (Fin m) R) =
      rectDiagonal k m d) :
    rowsPrefix hrk (U : Matrix (Fin k) (Fin k) R) * A *
      colsPrefix hrm (V : Matrix (Fin m) (Fin m) R) = diagonal d := by
  rw [eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF]
  calc rowsPrefix hrk (U : Matrix (Fin k) (Fin k) R) *
      (colsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R) * diagonal d *
        rowsPrefix hrm (↑V⁻¹ : Matrix (Fin m) (Fin m) R)) *
      colsPrefix hrm (V : Matrix (Fin m) (Fin m) R)
      = (rowsPrefix hrk (U : Matrix (Fin k) (Fin k) R) *
          colsPrefix hrk (↑U⁻¹ : Matrix (Fin k) (Fin k) R)) *
          (diagonal d * (rowsPrefix hrm (↑V⁻¹ : Matrix (Fin m) (Fin m) R) *
            colsPrefix hrm (V : Matrix (Fin m) (Fin m) R))) := by simp only [Matrix.mul_assoc]
    _ = 1 * (diagonal d * 1) := by
          rw [rowsPrefix_mul_colsPrefix_inv hrk U, rowsPrefix_inv_mul_colsPrefix hrm V]
    _ = diagonal d := by simp

end

end BlockIdentities

end BlockPartitions

/-! ### Concrete polynomial Smith normal form witnesses over `ℝ[X]` -/

section Witnesses

open Polynomial

private def lowerShear2 {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨mat2 1 0 x 1, mat2 1 0 (-x) 1,
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2, Matrix.mul_apply, Fin.sum_univ_two],
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]⟩

private def upperShear2 {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨mat2 1 x 0 1, mat2 1 (-x) 0 1,
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2, Matrix.mul_apply, Fin.sum_univ_two],
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma not_isUnit_of_degree_pos {K : Type*} [Field K] {p : K[X]}
    (hpos : 0 < p.degree) : ¬ IsUnit p := fun hu ↦ by
  rw [Polynomial.degree_eq_zero_of_isUnit hu] at hpos
  exact lt_irrefl _ hpos

/-- Full-row-rank `2 × 3` polynomial Smith normal form witness over `ℝ[X]`, with nontrivial
non-unit monic invariant factors `d = (X - 1, X ^ 2 - 1)`, explicit unimodular transformations
`U : GL (Fin 2) ℝ[X]` and `V : GL (Fin 3) ℝ[X]`, and exact unimodular block reconstruction. -/
theorem rect_smith_normal_form_polynomial_witness_two_by_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ[X] :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then X - 1 else if j = 1 then X - 1 else 0)
        else (if j = 0 then X ^ 2 - X else if j = 1 then 2 * X ^ 2 - X - 1 else X ^ 3 - X)
    let d : Fin 2 → ℝ[X] := fun i ↦ if i = 0 then X - 1 else X ^ 2 - 1
    ∃ (U : GL (Fin 2) ℝ[X]) (V : GL (Fin 3) ℝ[X]),
      (∀ i : Fin 2, (d i).Monic) ∧
      (∀ ⦃i j : Fin 2⦄, i ≤ j → d i ∣ d j) ∧
      ¬ IsUnit (d 0) ∧ ¬ IsUnit (d 1) ∧
      (U : Matrix (Fin 2) (Fin 2) ℝ[X]) * A * (V : Matrix (Fin 3) (Fin 3) ℝ[X]) =
        rectDiagonal 2 3 d ∧
      A = colsPrefix (le_refl 2) (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ[X]) * diagonal d *
        rowsPrefix (by decide : 2 ≤ 3) (↑V⁻¹ : Matrix (Fin 3) (Fin 3) ℝ[X]) := by
  intro A d
  let U : GL (Fin 2) ℝ[X] := lowerShear2 (-X)
  let V_mat : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then -1 else X)
    else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 else -X) else if j = 2 then 1 else 0
  let V_inv : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 else X) else if j = 2 then 1 else 0
  let V : GL (Fin 3) ℝ[X] := ⟨V_mat, V_inv,
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [V_mat, V_inv, Matrix.mul_apply, Fin.sum_univ_three],
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [V_mat, V_inv, Matrix.mul_apply, Fin.sum_univ_three]⟩
  have hmonic : ∀ i : Fin 2, (d i).Monic := fun i ↦ by
    fin_cases i
    · simpa [d] using Polynomial.monic_X_sub_C (1 : ℝ)
    · simpa [d] using Polynomial.monic_X_pow_sub_C (1 : ℝ) (by decide : 2 ≠ 0)
  have hdvd : ∀ ⦃i j : Fin 2⦄, i ≤ j → d i ∣ d j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · exact ⟨X + 1, by simp [d]; ring⟩
    · exact absurd hij (by decide)
    · exact dvd_rfl
  have hnu0 : ¬ IsUnit (d 0) := not_isUnit_of_degree_pos
    ((by simpa [d] using Polynomial.degree_X_sub_C (1 : ℝ) : (d 0).degree = 1) ▸
      WithBot.coe_lt_coe.mpr (by decide : 0 < 1))
  have hnu1 : ¬ IsUnit (d 1) := not_isUnit_of_degree_pos
    ((by simpa [d] using Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) (1 : ℝ) :
        (d 1).degree = 2) ▸ WithBot.coe_lt_coe.mpr (by decide : 0 < 2))
  have hSNF : (U : Matrix (Fin 2) (Fin 2) ℝ[X]) * A * (V : Matrix (Fin 3) (Fin 3) ℝ[X]) =
      rectDiagonal 2 3 d := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [U, lowerShear2, mat2, V, V_mat, A, d, rectDiagonal_def, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  exact ⟨U, V, hmonic, hdvd, hnu0, hnu1, hSNF,
    eq_colsPrefix_mul_diagonal_mul_rowsPrefix (le_refl 2) (by decide : 2 ≤ 3) hSNF⟩

/-- Rank-deficient `2 × 2` polynomial Smith normal form witness over `ℝ[X]` (`A.det = 0`), with
rank-`1` monic invariant factor `d = (X + 1)`, explicit unimodular transformations
`U, V : GL (Fin 2) ℝ[X]`, and exact unimodular block reconstruction. -/
theorem rect_smith_normal_form_polynomial_witness_rank_deficient_two_by_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ[X] :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then X + 1 else X ^ 2 - 1)
        else (if j = 0 then X ^ 2 + X else X ^ 3 - X)
    let d : Fin 1 → ℝ[X] := fun _ ↦ X + 1
    ∃ (U V : GL (Fin 2) ℝ[X]),
      A.det = 0 ∧ (∀ i : Fin 1, (d i).Monic) ∧ ¬ IsUnit (d 0) ∧
      (U : Matrix (Fin 2) (Fin 2) ℝ[X]) * A * (V : Matrix (Fin 2) (Fin 2) ℝ[X]) =
        rectDiagonal 2 2 d ∧
      A = colsPrefix (by decide : 1 ≤ 2) (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ[X]) * diagonal d *
        rowsPrefix (by decide : 1 ≤ 2) (↑V⁻¹ : Matrix (Fin 2) (Fin 2) ℝ[X]) := by
  intro A d
  let U : GL (Fin 2) ℝ[X] := lowerShear2 (-X)
  let V : GL (Fin 2) ℝ[X] := upperShear2 (-(X - 1))
  have hdet : A.det = 0 := by rw [det_fin_two]; simp [A]; ring
  have hmonic : ∀ i : Fin 1, (d i).Monic :=
    fun _ ↦ by simpa [d] using Polynomial.monic_X_add_C (1 : ℝ)
  have hnu : ¬ IsUnit (d 0) := not_isUnit_of_degree_pos
    ((by simpa [d] using Polynomial.degree_X_add_C (1 : ℝ) : (d 0).degree = 1) ▸
      WithBot.coe_lt_coe.mpr (by decide : 0 < 1))
  have hSNF : (U : Matrix (Fin 2) (Fin 2) ℝ[X]) * A * (V : Matrix (Fin 2) (Fin 2) ℝ[X]) =
      rectDiagonal 2 2 d := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [U, lowerShear2, V, upperShear2, mat2, A, d, rectDiagonal_def, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  exact ⟨U, V, hdet, hmonic, hnu, hSNF,
    eq_colsPrefix_mul_diagonal_mul_rowsPrefix (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hSNF⟩

end Witnesses

end PaperLib.Matrix
