module

public import PaperLib.Combinatorics.AlternatingSignMatrix.DoubleStaircase

import PaperLib.Combinatorics.SymmetricFunction.HookContent
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Okada–Stroganov Pinching Identity and All-Ones Hook–Content Evaluation

This module establishes the two main symmetric-function identities on the double-staircase Young
diagram $\delta_n = (n-1, n-1, \dots, 1, 1, 0, 0)$ (`AlternatingSignMatrix.doubleStaircase`)
driving the Kuperberg–Okada–Stroganov proof of alternating sign matrix enumeration:

1. **Okada–Stroganov specialization/pinching identity**
   (`AlternatingSignMatrix.doubleStaircaseEval_pinch`): over any commutative ring `R` equipped with
   a root `ω : R` of `ω ^ 2 + ω + 1 = 0`, specializing the first variable to `ω ^ 2 * v₀` against
   the first column variable `v₀` factors `doubleStaircaseEval (n + 1)` into
   `(-ω) ^ n * (∏ j, (ω * v₀ - v j)) * (∏ i, (ω ^ 2 * u i - v₀)) * doubleStaircaseEval n u v`.
   The proof works first in the universal polynomial integral domain
   `MvPolynomial (Option (Fin (2 * n))) EisensteinInt` via column reduction of Jacobi's bialternant
   determinant (`eval_diagramSchurPoly_mul_vandermondeDet`) and cancellation of the nonzero
   Vandermonde determinant, then specializes via `eisensteinLift` to arbitrary `(R, ω)`.
2. **All-ones hook–content evaluation**
   (`AlternatingSignMatrix.card_boundedSSYT_doubleStaircase_mul_prod_factorial`,
   `AlternatingSignMatrix.doubleStaircaseEval_ones`): combining Stanley's hook–content formula for
   bounded semistandard Young tableaux with the Frobenius beta-number identity for hook-length
   products yields
   `doubleStaircaseEval n 1 1 * ∏_{i=0}^{n-1} (n + i)! = 3 ^ n.choose 2 * ∏_{i=0}^{n-1} (3i + 1)!`
   over every commutative semiring `R`.

## Main declarations

* `AlternatingSignMatrix.doubleStaircaseEval_pinch`: Okada–Stroganov pinching identity for
  `doubleStaircaseEval (n + 1)` at `u₀ = ω ^ 2 * v₀` over any commutative ring with
  `ω ^ 2 + ω + 1 = 0`.
* `AlternatingSignMatrix.card_boundedSSYT_doubleStaircase_mul_prod_factorial`: cleared-factorial
  count of bounded semistandard Young tableaux of shape `doubleStaircase n` with entries in
  `Fin (2 * n)`.
* `AlternatingSignMatrix.doubleStaircaseEval_ones`: all-ones specialization of
  `doubleStaircaseEval n` over any commutative semiring `R`.
-/

@[expose] public section

namespace AlternatingSignMatrix

/-! ### 1. Okada–Stroganov Specialization / Pinching Identity -/

section PinchingIdentity

private def pinchFun (n : ℕ) (r : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h1 : (r : ℕ) < n then ⟨(r : ℕ) + 1, by omega⟩
  else if h2 : (r : ℕ) < 2 * n then ⟨(r : ℕ) + 2, by omega⟩
  else if (r : ℕ) = 2 * n then ⟨0, by omega⟩
  else ⟨n + 1, by omega⟩

private def pinchInv (n : ℕ) (j : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if (j : ℕ) = 0 then ⟨2 * n, by omega⟩
  else if (j : ℕ) < n + 1 then ⟨(j : ℕ) - 1, by omega⟩
  else if (j : ℕ) = n + 1 then ⟨2 * n + 1, by omega⟩
  else ⟨(j : ℕ) - 2, by omega⟩

private def pinchFunVal (n r : ℕ) : ℕ :=
  if r < n then r + 1 else if r < 2 * n then r + 2 else if r = 2 * n then 0 else n + 1

private def pinchInvVal (n j : ℕ) : ℕ :=
  if j = 0 then 2 * n else if j < n + 1 then j - 1 else if j = n + 1 then 2 * n + 1 else j - 2

private theorem pinchFun_val (n : ℕ) (r : Fin (2 * (n + 1))) :
    (pinchFun n r : ℕ) = pinchFunVal n r := by
  dsimp only [pinchFun, pinchFunVal]
  split_ifs <;> rfl

private theorem pinchInv_val (n : ℕ) (j : Fin (2 * (n + 1))) :
    (pinchInv n j : ℕ) = pinchInvVal n j := by
  dsimp only [pinchInv, pinchInvVal]
  split_ifs <;> rfl

private theorem pinchFunVal_lt {n r : ℕ} (h : r < n) : pinchFunVal n r = r + 1 := by
  dsimp only [pinchFunVal]; split_ifs; omega

private theorem pinchFunVal_mid {n r : ℕ} (h1 : ¬ r < n) (h2 : r < 2 * n) :
    pinchFunVal n r = r + 2 := by
  dsimp only [pinchFunVal]; split_ifs; omega

private theorem pinchFunVal_2n {n r : ℕ} (h : r = 2 * n) : pinchFunVal n r = 0 := by
  dsimp only [pinchFunVal]; split_ifs <;> omega

private theorem pinchFunVal_2n1 {n r : ℕ} (h : r = 2 * n + 1) : pinchFunVal n r = n + 1 := by
  dsimp only [pinchFunVal]; split_ifs <;> omega

private theorem pinchInvVal_0 (n : ℕ) : pinchInvVal n 0 = 2 * n := by
  dsimp only [pinchInvVal]; split_ifs <;> omega

private theorem pinchInvVal_lt {n j : ℕ} (h0 : j ≠ 0) (h1 : j < n + 1) :
    pinchInvVal n j = j - 1 := by
  dsimp only [pinchInvVal]; split_ifs <;> omega

private theorem pinchInvVal_succ (n : ℕ) : pinchInvVal n (n + 1) = 2 * n + 1 := by
  simp [pinchInvVal]

private theorem pinchInvVal_gt {n j : ℕ} (h1 : n + 1 < j) : pinchInvVal n j = j - 2 := by
  dsimp only [pinchInvVal]; split_ifs <;> omega

private def pinchEquiv (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) where
  toFun := pinchFun n
  invFun := pinchInv n
  left_inv r := by
    have hr := r.isLt
    ext
    rw [pinchInv_val, pinchFun_val]
    by_cases h1 : (r : ℕ) < n
    · rw [pinchFunVal_lt h1, pinchInvVal_lt (by omega) (by omega)]; omega
    · by_cases h2 : (r : ℕ) < 2 * n
      · rw [pinchFunVal_mid h1 h2, pinchInvVal_gt (by omega)]; omega
      · by_cases h3 : (r : ℕ) = 2 * n
        · rw [pinchFunVal_2n h3, pinchInvVal_0]; omega
        · rw [pinchFunVal_2n1 (by omega), pinchInvVal_succ]; omega
  right_inv j := by
    have hj := j.isLt
    ext
    rw [pinchFun_val, pinchInv_val]
    by_cases g0 : (j : ℕ) = 0
    · rw [g0, pinchInvVal_0, pinchFunVal_2n rfl]
    · by_cases g1 : (j : ℕ) < n + 1
      · rw [pinchInvVal_lt g0 g1, pinchFunVal_lt (by omega)]; omega
      · by_cases g2 : (j : ℕ) = n + 1
        · rw [g2, pinchInvVal_succ, pinchFunVal_2n1 rfl]
        · rw [pinchInvVal_gt (by omega), pinchFunVal_mid (by omega) (by omega)]; omega

private abbrev pinchP (n : ℕ) : Type :=
  MvPolynomial (Option (Fin (2 * n))) EisensteinInt

private noncomputable def pinchV₀ (n : ℕ) : pinchP n := MvPolynomial.X none

private noncomputable def pinchZ (n : ℕ) (r : Fin (2 * n)) : pinchP n :=
  MvPolynomial.X (some r)

private noncomputable def pinchω (n : ℕ) : pinchP n := MvPolynomial.C eisensteinOmegaInt

private noncomputable def pinchXs (n : ℕ) (r : Fin (2 * (n + 1))) : pinchP n :=
  if h : (r : ℕ) < 2 * n then pinchZ n ⟨r, h⟩
  else if (r : ℕ) = 2 * n then pinchω n ^ 2 * pinchV₀ n else pinchV₀ n

private theorem pinchXs_lt {n : ℕ} {k : Fin (2 * (n + 1))} (hk : (k : ℕ) < 2 * n) :
    pinchXs n k = pinchZ n ⟨k, hk⟩ :=
  dite_eq_left_of_eq_true (eq_true hk)

private theorem pinchXs_2n {n : ℕ} {k : Fin (2 * (n + 1))} (hk : (k : ℕ) = 2 * n) :
    pinchXs n k = pinchω n ^ 2 * pinchV₀ n := by
  have hk1 : ¬ (k : ℕ) < 2 * n := by omega
  exact (dite_eq_right_of_eq_false (eq_false hk1)).trans (ite_eq_left_of_eq_true _ _ (eq_true hk))

private theorem pinchXs_2n1 {n : ℕ} {k : Fin (2 * (n + 1))} (hk : (k : ℕ) = 2 * n + 1) :
    pinchXs n k = pinchV₀ n := by
  have hk1 : ¬ (k : ℕ) < 2 * n := by omega
  have hk2 : (k : ℕ) ≠ 2 * n := by omega
  exact (dite_eq_right_of_eq_false (eq_false hk1)).trans
    (ite_eq_right_of_eq_false _ _ (eq_false hk2))

private theorem pinchXs_injective (n : ℕ) : Function.Injective (pinchXs n) := by
  let ψ : pinchP n →+* EisensteinInt := MvPolynomial.eval fun o ↦
    match o with | none => 1 | some r => (((r : ℕ) + 2 : ℕ) : EisensteinInt)
  have hψ_re : ∀ k : Fin (2 * (n + 1)), (ψ (pinchXs n k)).re =
      if (k : ℕ) < 2 * n then (k : ℤ) + 2 else if (k : ℕ) = 2 * n then -1 else 1 := fun k ↦ by
    by_cases hk1 : (k : ℕ) < 2 * n
    · rw [pinchXs_lt hk1]; simp [ψ, pinchZ, hk1]; rfl
    · by_cases hk2 : (k : ℕ) = 2 * n
      · rw [pinchXs_2n hk2]; simp [ψ, pinchω, pinchV₀, hk2, sq, QuadraticAlgebra.re_mul]
      · have hk3 : (k : ℕ) = 2 * n + 1 := by have := k.isLt; omega
        rw [pinchXs_2n1 hk3]; simp [ψ, pinchV₀, hk1, hk2, QuadraticAlgebra.re_one]
  intro i j hij
  have hre := congrArg (fun p ↦ (ψ p).re) hij
  simp only [hψ_re] at hre
  have hi := i.isLt; have hj := j.isLt
  split_ifs at hre <;> exact Fin.ext (by omega)

private theorem pinch_alternant_det (n : ℕ) :
    (Matrix.of fun i j : Fin (2 * (n + 1)) ↦
        pinchXs n i ^ (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) j).det =
      (pinchω n ^ 2 * pinchV₀ n - pinchV₀ n) *
        (∏ r : Fin (2 * n), (pinchZ n r ^ 3 - pinchV₀ n ^ 3)) *
        (Matrix.of fun r c : Fin (2 * n) ↦
          pinchZ n r ^ (doubleStaircase n).betaNumber (2 * n) c).det := by
  let P := pinchP n
  let V₀ : P := pinchV₀ n
  let Z : Fin (2 * n) → P := pinchZ n
  let ωP : P := pinchω n
  let xs : Fin (2 * (n + 1)) → P := pinchXs n
  have hωP : ωP ^ 2 + ωP + 1 = 0 := by
    dsimp only [ωP, pinchω]
    simpa only [map_pow, map_add, map_one, map_zero] using
      congrArg (MvPolynomial.C : EisensteinInt →+* P) eisensteinOmegaInt_sq_add_add_one
  have hωP3 : ωP ^ 3 = 1 := by linear_combination (ωP - 1) * hωP
  have hωP6 : ωP ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hωP3, one_pow]
  let β := fun j : Fin (2 * (n + 1)) ↦ (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) j
  let β' := fun j : Fin (2 * n) ↦ (doubleStaircase n).betaNumber (2 * n) j
  have hβ_last0 : β ⟨2 * n, by omega⟩ = 1 := betaNumber_doubleStaircase_two_mul n
  have hβ_last1 : β ⟨2 * n + 1, by omega⟩ = 0 := betaNumber_doubleStaircase_two_mul_add_one n
  let A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) P := Matrix.of fun i j ↦ xs i ^ β j
  let U : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) P :=
    Matrix.of fun k c ↦
      (if k = c then 1 else 0) - if (k : ℕ) = (c : ℕ) + 2 then V₀ ^ 3 else 0
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun k c hkc ↦ ?_]
    · simp [U]
    · have hkc' : k < c := OrderDual.toDual_lt_toDual.mp hkc
      have hne : (k : ℕ) ≠ (c : ℕ) + 2 := by omega
      simp [U, hkc'.ne, hne]
  have hAU_lt : ∀ i (c : Fin (2 * n)),
      (A * U) i ⟨c, by omega⟩ = (xs i ^ 3 - V₀ ^ 3) * xs i ^ β' c := by
    intro i c
    rw [Matrix.mul_apply]
    simp only [U, A, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨c + 2, by omega⟩
      (fun k _ hne ↦ ite_eq_right fun h ↦ hne (Fin.ext h))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    have h1 : β ⟨c, by omega⟩ = β' c + 3 := betaNumber_doubleStaircase_succ_lt c.isLt
    have h2 : β ⟨c + 2, by omega⟩ = β' c := betaNumber_doubleStaircase_succ_add_two c.isLt
    rw [h1, h2, pow_add]
    ring
  have hAU_last0 : ∀ i, (A * U) i ⟨2 * n, by omega⟩ = xs i := fun i ↦ by
    rw [Matrix.mul_apply]
    simp only [U, A, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega), sub_zero, hβ_last0, pow_one]
  have hAU_last1 : ∀ i, (A * U) i ⟨2 * n + 1, by omega⟩ = 1 := fun i ↦ by
    rw [Matrix.mul_apply]
    simp only [U, A, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega), sub_zero, hβ_last1, pow_zero]
  let e : Fin (2 * n) ⊕ Fin 2 ≃ Fin (2 * (n + 1)) := finSumFinEquiv.trans (finCongr (by ring))
  have he_inl : ∀ r : Fin (2 * n), e (Sum.inl r) = ⟨(r : ℕ), by omega⟩ := fun r ↦ Fin.ext (by
    dsimp only [e]; rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
      Fin.val_castAdd])
  have he_inr0 : e (Sum.inr 0) = ⟨2 * n, by omega⟩ := Fin.ext (by
    dsimp only [e]; rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd]; rfl)
  have he_inr1 : e (Sum.inr 1) = ⟨2 * n + 1, by omega⟩ := Fin.ext (by
    dsimp only [e]; rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd]; rfl)
  let B₁₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) P :=
    Matrix.of fun r c ↦ (Z r ^ 3 - V₀ ^ 3) * Z r ^ β' c
  let B₁₂ : Matrix (Fin (2 * n)) (Fin 2) P :=
    Matrix.of fun r c ↦ if c = 0 then Z r else 1
  let B₂₂ : Matrix (Fin 2) (Fin 2) P := Matrix.of ![![ωP ^ 2 * V₀, 1], ![V₀, 1]]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 :=
    fun ⟨x, hx⟩ ↦ by interval_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsub : (A * U).submatrix e e = Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with r | i <;> rcases j with c | j
    · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, he_inl, he_inl, hAU_lt,
        show xs ⟨(r : ℕ), by omega⟩ = Z r from pinchXs_lt r.isLt]
      rfl
    · rcases hfin2 j with rfl | rfl
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, he_inl, he_inr0, hAU_last0,
          show xs ⟨(r : ℕ), by omega⟩ = Z r from pinchXs_lt r.isLt]
        simp [B₁₂]
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, he_inl, he_inr1, hAU_last1]
        simp [B₁₂]
    · rcases hfin2 i with rfl | rfl
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, he_inr0, he_inl,
          hAU_lt, show xs ⟨2 * n, by omega⟩ = ωP ^ 2 * V₀ from pinchXs_2n rfl, mul_pow, ← pow_mul,
          show 2 * 3 = 6 by rfl, hωP6, one_mul, sub_self, zero_mul]
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, he_inr1, he_inl,
          hAU_lt, show xs ⟨2 * n + 1, by omega⟩ = V₀ from pinchXs_2n1 rfl, sub_self, zero_mul]
    · rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr0, hAU_last0,
          show xs ⟨2 * n, by omega⟩ = ωP ^ 2 * V₀ from pinchXs_2n rfl]
        rfl
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr0, he_inr1, hAU_last1]
        rfl
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr1, he_inr0, hAU_last0,
          show xs ⟨2 * n + 1, by omega⟩ = V₀ from pinchXs_2n1 rfl]
        rfl
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr1, hAU_last1]
        rfl
  have hB₁₁ : B₁₁.det = (∏ r : Fin (2 * n), (Z r ^ 3 - V₀ ^ 3)) *
      (Matrix.of fun r c : Fin (2 * n) ↦ Z r ^ β' c).det := by
    rw [← Matrix.det_mul_column]
    rfl
  change A.det = (ωP ^ 2 * V₀ - V₀) * (∏ r : Fin (2 * n), (Z r ^ 3 - V₀ ^ 3)) *
      (Matrix.of fun r c : Fin (2 * n) ↦ Z r ^ β' c).det
  rw [← mul_one A.det, ← hdetU, ← Matrix.det_mul, ← Matrix.det_submatrix_equiv_self e (A * U),
    hsub, Matrix.det_fromBlocks_zero₂₁, hB₁₁, Matrix.det_fin_two_of, mul_one, one_mul]
  ring

private theorem pinch_universal (n : ℕ) :
    MvPolynomial.eval (pinchXs n)
        (TauCeti.diagramSchurPoly (2 * (n + 1)) (pinchP n) (doubleStaircase (n + 1))) =
      (∏ r : Fin (2 * n), (pinchZ n r - pinchω n * pinchV₀ n)) *
        MvPolynomial.eval (pinchZ n)
          (TauCeti.diagramSchurPoly (2 * n) (pinchP n) (doubleStaircase n)) := by
  let P := pinchP n
  let V₀ : P := pinchV₀ n
  let Z : Fin (2 * n) → P := pinchZ n
  let ωP : P := pinchω n
  let xs : Fin (2 * (n + 1)) → P := pinchXs n
  have hωP : ωP ^ 2 + ωP + 1 = 0 := by
    dsimp only [ωP, pinchω]
    simpa only [map_pow, map_add, map_one, map_zero] using
      congrArg (MvPolynomial.C : EisensteinInt →+* P) eisensteinOmegaInt_sq_add_add_one
  let β := fun j : Fin (2 * (n + 1)) ↦ (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) j
  let β' := fun j : Fin (2 * n) ↦ (doubleStaircase n).betaNumber (2 * n) j
  let A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) P := Matrix.of fun i j ↦ xs i ^ β j
  have hdetA : A.det = (ωP ^ 2 * V₀ - V₀) * (∏ r : Fin (2 * n), (Z r ^ 3 - V₀ ^ 3)) *
      (Matrix.of fun r c : Fin (2 * n) ↦ Z r ^ β' c).det := pinch_alternant_det n
  let xs1 : Fin (2 * n + 1) → P := Fin.snoc (α := fun _ ↦ P) Z (ωP ^ 2 * V₀)
  let xs2 : Fin (2 * n + 1 + 1) → P := Fin.snoc (α := fun _ ↦ P) xs1 V₀
  have hxs_snoc : xs = xs2 := by
    funext i
    by_cases h1 : (i : ℕ) < 2 * n
    · calc xs i = Z ⟨i, h1⟩ := pinchXs_lt h1
        _ = xs1 (⟨(i : ℕ), h1⟩ : Fin (2 * n)).castSucc :=
            (Fin.snoc_castSucc (α := fun _ ↦ P) (ωP ^ 2 * V₀) Z _).symm
        _ = xs1 ⟨(i : ℕ), by omega⟩ := congrArg xs1 (Fin.ext rfl)
        _ = xs2 (⟨(i : ℕ), by omega⟩ : Fin (2 * n + 1)).castSucc :=
            (Fin.snoc_castSucc (α := fun _ ↦ P) V₀ xs1 _).symm
        _ = xs2 i := congrArg xs2 (Fin.ext rfl)
    · by_cases h2 : (i : ℕ) = 2 * n
      · calc xs i = ωP ^ 2 * V₀ := pinchXs_2n h2
          _ = xs1 (Fin.last (2 * n)) :=
              (Fin.snoc_last (α := fun _ ↦ P) (ωP ^ 2 * V₀) Z).symm
          _ = xs2 (Fin.last (2 * n)).castSucc :=
              (Fin.snoc_castSucc (α := fun _ ↦ P) V₀ xs1 (Fin.last (2 * n))).symm
          _ = xs2 i := congrArg xs2 (Fin.ext h2.symm)
      · have h3 : (i : ℕ) = 2 * n + 1 := by have := i.isLt; omega
        calc xs i = V₀ := pinchXs_2n1 h3
          _ = xs2 (Fin.last (2 * n + 1)) :=
              (Fin.snoc_last (α := fun _ ↦ P) V₀ xs1).symm
          _ = xs2 i := congrArg xs2 (Fin.ext (by simp [h3]))
  have hV : vandermondeDet (2 * (n + 1)) xs =
      (ωP ^ 2 * V₀ - V₀) * (∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀) * (Z r - V₀)) *
        vandermondeDet (2 * n) Z := by
    rw [hxs_snoc]
    change vandermondeDet ((2 * n + 1) + 1) (Fin.snoc (α := fun _ ↦ P) xs1 V₀) = _
    rw [vandermondeDet_snoc, vandermondeDet_snoc, Fin.prod_univ_castSucc]
    have hlast : xs1 (Fin.last (2 * n)) = ωP ^ 2 * V₀ :=
      Fin.snoc_last (α := fun _ ↦ P) (ωP ^ 2 * V₀) Z
    have hprod : ∏ i : Fin (2 * n), (xs1 i.castSucc - V₀) = ∏ i : Fin (2 * n), (Z i - V₀) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [show xs1 i.castSucc = Z i from Fin.snoc_castSucc (α := fun _ ↦ P) (ωP ^ 2 * V₀) Z i]
    have hprod2 : (∏ r : Fin (2 * n), (Z r - V₀)) * (∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀)) =
        ∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀) * (Z r - V₀) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ mul_comm _ _
    rw [hlast, hprod]
    calc (∏ r : Fin (2 * n), (Z r - V₀)) * (ωP ^ 2 * V₀ - V₀) *
          ((∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀)) * vandermondeDet (2 * n) Z)
        = (ωP ^ 2 * V₀ - V₀) *
            ((∏ r : Fin (2 * n), (Z r - V₀)) * (∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀))) *
            vandermondeDet (2 * n) Z := by ring
      _ = (ωP ^ 2 * V₀ - V₀) * (∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀) * (Z r - V₀)) *
            vandermondeDet (2 * n) Z := by rw [hprod2]
  have hV_ne : vandermondeDet (2 * (n + 1)) xs ≠ 0 :=
    vandermondeDet_ne_zero_of_injective (pinchXs_injective n)
  have hbialt1 :
      MvPolynomial.eval xs (TauCeti.diagramSchurPoly (2 * (n + 1)) P (doubleStaircase (n + 1))) *
        vandermondeDet (2 * (n + 1)) xs = A.det :=
    eval_diagramSchurPoly_mul_vandermondeDet (n + 1) xs
  have hbialt2 :
      MvPolynomial.eval Z (TauCeti.diagramSchurPoly (2 * n) P (doubleStaircase n)) *
        vandermondeDet (2 * n) Z =
      (Matrix.of fun r c : Fin (2 * n) ↦ Z r ^ β' c).det :=
    eval_diagramSchurPoly_mul_vandermondeDet n Z
  have hcube_fac : ∀ r : Fin (2 * n),
      Z r ^ 3 - V₀ ^ 3 = (Z r - ωP * V₀) * ((Z r - ωP ^ 2 * V₀) * (Z r - V₀)) := fun r ↦ by
    linear_combination (V₀ * Z r * (Z r - V₀) - (ωP - 1) * V₀ ^ 2 * (Z r - V₀)) * hωP
  refine mul_right_cancel₀ hV_ne ?_
  calc
    MvPolynomial.eval xs (TauCeti.diagramSchurPoly (2 * (n + 1)) P (doubleStaircase (n + 1))) *
        vandermondeDet (2 * (n + 1)) xs
      = A.det := hbialt1
    _ = (ωP ^ 2 * V₀ - V₀) *
          ((∏ r : Fin (2 * n), (Z r - ωP * V₀)) *
            ∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀) * (Z r - V₀)) *
          (Matrix.of fun r c : Fin (2 * n) ↦ Z r ^ β' c).det := by
        rw [hdetA, ← Finset.prod_mul_distrib]
        congr 2
        exact Finset.prod_congr rfl fun r _ ↦ hcube_fac r
    _ = (∏ r : Fin (2 * n), (Z r - ωP * V₀)) *
          ((ωP ^ 2 * V₀ - V₀) * (∏ r : Fin (2 * n), (Z r - ωP ^ 2 * V₀) * (Z r - V₀)) *
            (MvPolynomial.eval Z (TauCeti.diagramSchurPoly (2 * n) P (doubleStaircase n)) *
              vandermondeDet (2 * n) Z)) := by
        rw [hbialt2]
        ring
    _ = (∏ r : Fin (2 * n), (Z r - ωP * V₀)) *
          MvPolynomial.eval Z (TauCeti.diagramSchurPoly (2 * n) P (doubleStaircase n)) *
          vandermondeDet (2 * (n + 1)) xs := by
        rw [hV]
        ring

/-- **Okada–Stroganov pinching identity**: specializing `u₀ = ω² v₀` in
`doubleStaircaseEval (n + 1)` factors out `(-ω)^n * ∏_j (ω v₀ - v_j) * ∏_i (ω² u_i - v₀)` times
`doubleStaircaseEval n u v`, for any root `ω` of `ω ^ 2 + ω + 1 = 0` in a commutative ring `R`. -/
theorem doubleStaircaseEval_pinch {R : Type*} [CommRing R] (n : ℕ) {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (v₀ : R) (u v : Fin n → R) :
    doubleStaircaseEval (n + 1) (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) =
      (-ω) ^ n * (∏ j : Fin n, (ω * v₀ - v j)) * (∏ i : Fin n, (ω ^ 2 * u i - v₀)) *
        doubleStaircaseEval n u v := by
  let φ : pinchP n →+* R := MvPolynomial.eval₂Hom (eisensteinLift ω hω)
    (fun o ↦ match o with | none => v₀ | some r => doubleStaircaseVars u v r)
  have hφ_V₀ : φ (pinchV₀ n) = v₀ := by
    dsimp only [φ, pinchV₀]
    rw [MvPolynomial.eval₂Hom_X']
  have hφ_Z : ∀ r : Fin (2 * n), φ (pinchZ n r) = doubleStaircaseVars u v r := fun r ↦ by
    dsimp only [φ, pinchZ]
    rw [MvPolynomial.eval₂Hom_X']
  have hφ_ω : φ (pinchω n) = ω := by
    dsimp only [φ, pinchω]
    rw [MvPolynomial.eval₂Hom_C, eisensteinLift_eisensteinOmegaInt]
  have hφ_eval : ∀ (N : ℕ) (μ : YoungDiagram) (w : Fin N → pinchP n),
      φ (MvPolynomial.eval w (TauCeti.diagramSchurPoly N (pinchP n) μ)) =
        MvPolynomial.eval (φ ∘ w) (TauCeti.diagramSchurPoly N R μ) := by
    intro N μ w
    rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ map_pow φ (w i) _
  have hxs_perm : φ ∘ pinchXs n =
      doubleStaircaseVars (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) ∘ pinchEquiv n := by
    funext r
    dsimp only [Function.comp_apply]
    by_cases h1 : (r : ℕ) < n
    · have h1' : (r : ℕ) < 2 * n := by omega
      have hxs : pinchXs n r = pinchZ n ⟨r, h1'⟩ := pinchXs_lt h1'
      have hpinch : ((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) = (r : ℕ) + 1 := by
        simp [pinchEquiv, pinchFun, h1]
      have hlt : ((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) < n + 1 := by omega
      have hidx : (⟨((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ), hlt⟩ : Fin (n + 1)) =
          Fin.succ ⟨r, h1⟩ := Fin.ext hpinch
      rw [hxs, hφ_Z, doubleStaircaseVars_lt _ _ h1, doubleStaircaseVars_lt _ _ hlt, hidx,
        Fin.cons_succ]
    · by_cases h2 : (r : ℕ) < 2 * n
      · have hxs : pinchXs n r = pinchZ n ⟨r, h2⟩ := pinchXs_lt h2
        have hpinch : ((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) = (r : ℕ) + 2 := by
          simp [pinchEquiv, pinchFun, h1, h2]
        have hge : n + 1 ≤ ((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) := by omega
        have hidx : (⟨((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) - (n + 1), by omega⟩ :
            Fin (n + 1)) = Fin.succ ⟨(r : ℕ) - n, by omega⟩ := Fin.ext (by
          simp only [Fin.val_succ]; omega)
        rw [hxs, hφ_Z, doubleStaircaseVars_ge _ _ (not_lt.mp h1),
          doubleStaircaseVars_ge _ _ hge, hidx, Fin.cons_succ]
      · by_cases h3 : (r : ℕ) = 2 * n
        · have hxs : pinchXs n r = pinchω n ^ 2 * pinchV₀ n := pinchXs_2n h3
          have hpinch : pinchEquiv n r = 0 := Fin.ext (by
            dsimp only [pinchEquiv, Equiv.coe_fn_mk]
            rw [pinchFun_val, pinchFunVal_2n h3]; rfl)
          have hlt : ((0 : Fin (2 * (n + 1))) : ℕ) < n + 1 := Nat.succ_pos n
          rw [hxs, map_mul, map_pow, hφ_ω, hφ_V₀, hpinch, doubleStaircaseVars_lt _ _ hlt]
          rfl
        · have h4 : (r : ℕ) = 2 * n + 1 := by have := r.isLt; omega
          have hxs : pinchXs n r = pinchV₀ n := pinchXs_2n1 h4
          have hpinch : ((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) = n + 1 := by
            dsimp only [pinchEquiv, Equiv.coe_fn_mk]
            rw [pinchFun_val, pinchFunVal_2n1 h4]
          have hge : n + 1 ≤ ((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) := by omega
          have hidx : (⟨((pinchEquiv n r : Fin (2 * (n + 1))) : ℕ) - (n + 1), by omega⟩ :
              Fin (n + 1)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [hxs, hφ_V₀, doubleStaircaseVars_ge _ _ hge, hidx, Fin.cons_zero]
  have hZ_vars : φ ∘ pinchZ n = doubleStaircaseVars u v := funext hφ_Z
  have h := congrArg φ (pinch_universal n)
  rw [hφ_eval (2 * (n + 1)), map_mul, hφ_eval (2 * n), hxs_perm, hZ_vars,
    ← MvPolynomial.eval_rename,
    TauCeti.isSymmetric_diagramSchurPoly (2 * (n + 1)) R (doubleStaircase (n + 1)) (pinchEquiv n),
    map_prod] at h
  have hprod_split :
      (∏ r : Fin (2 * n), φ (pinchZ n r - pinchω n * pinchV₀ n)) =
        (∏ i : Fin n, (u i - ω * v₀)) * (∏ j : Fin n, (v j - ω * v₀)) := by
    let e' : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by ring))
    rw [← Fintype.prod_equiv e'
      (fun s ↦ match s with | Sum.inl i => u i - ω * v₀ | Sum.inr j => v j - ω * v₀)
      (fun r ↦ φ (pinchZ n r - pinchω n * pinchV₀ n))]
    · rw [Fintype.prod_sum_type]
    · rintro (i | j)
      · have hval : ((e' (Sum.inl i) : Fin (2 * n)) : ℕ) = i := by
          dsimp only [e']; rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_left, Fin.val_castAdd]
        have hlt : ((e' (Sum.inl i) : Fin (2 * n)) : ℕ) < n := hval ▸ i.isLt
        have hi' : (⟨((e' (Sum.inl i) : Fin (2 * n)) : ℕ), hlt⟩ : Fin n) = i := Fin.ext hval
        rw [map_sub, map_mul, hφ_Z, hφ_ω, hφ_V₀, doubleStaircaseVars_lt _ _ hlt, hi']
      · have hval : ((e' (Sum.inr j) : Fin (2 * n)) : ℕ) = n + j := by
          dsimp only [e']; rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
        have hge : n ≤ ((e' (Sum.inr j) : Fin (2 * n)) : ℕ) := by rw [hval]; omega
        have hj' : (⟨((e' (Sum.inr j) : Fin (2 * n)) : ℕ) - n, by omega⟩ : Fin n) = j :=
          Fin.ext (by simp [hval])
        rw [map_sub, map_mul, hφ_Z, hφ_ω, hφ_V₀, doubleStaircaseVars_ge _ _ hge, hj']
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hhalf1 : ∏ i : Fin n, (u i - ω * v₀) =
      ω ^ n * ∏ i : Fin n, (ω ^ 2 * u i - v₀) := by
    calc ∏ i : Fin n, (u i - ω * v₀)
        = ∏ i : Fin n, (ω * (ω ^ 2 * u i - v₀)) := Finset.prod_congr rfl fun i _ ↦ by
          linear_combination -u i * hω3
      _ = ω ^ n * ∏ i : Fin n, (ω ^ 2 * u i - v₀) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hhalf2 : ∏ j : Fin n, (v j - ω * v₀) =
      (-1 : R) ^ n * ∏ j : Fin n, (ω * v₀ - v j) := by
    calc ∏ j : Fin n, (v j - ω * v₀)
        = ∏ j : Fin n, ((-1 : R) * (ω * v₀ - v j)) := Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (-1 : R) ^ n * ∏ j : Fin n, (ω * v₀ - v j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [doubleStaircaseEval_def, doubleStaircaseEval_def, h, hprod_split, hhalf1, hhalf2]
  rw [show (-ω) ^ n = (-1 : R) ^ n * ω ^ n by rw [← mul_pow, neg_one_mul]]
  ring

end PinchingIdentity

/-! ### 2. All-Ones Hook–Content Specialization (`doubleStaircaseEval_ones`) -/

section HookContentSpecialization

private noncomputable def hookProd (n : ℕ) : ℕ :=
  ∏ c ∈ (doubleStaircase n).cells, (doubleStaircase n).hookLength c

private noncomputable def contentProd (n : ℕ) : ℕ :=
  ∏ c ∈ (doubleStaircase n).cells, (2 * n + c.2 - c.1)

private def betaDiffProd (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (2 * n), ∏ j ∈ Finset.Ico (i + 1) (2 * n),
    ((doubleStaircase n).betaNumber (2 * n) i - (doubleStaircase n).betaNumber (2 * n) j)

private def betaFactProd (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (2 * n), ((doubleStaircase n).betaNumber (2 * n) i).factorial

private theorem hookProd_pos (n : ℕ) : 0 < hookProd n :=
  YoungDiagram.prod_hookLength_pos (doubleStaircase n)

private theorem betaDiffProd_pos (n : ℕ) : 0 < betaDiffProd n := by
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨hij, hjlt⟩ := Finset.mem_Ico.mp hj
  exact Nat.sub_pos_of_lt ((doubleStaircase n).betaNumber_lt_betaNumber hij hjlt)

private theorem prod_two_mul_succ (n : ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ Finset.range (2 * (n + 1)), f i =
      (∏ r ∈ Finset.range (2 * n), f (r + 2)) * f 1 * f 0 := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.prod_range_succ',
    Finset.prod_range_succ']

private theorem prod_range_two_mul (n : ℕ) (g : ℕ → ℕ) :
    ∏ s ∈ Finset.range (2 * n), g s =
      ∏ k ∈ Finset.range n, (g (2 * k) * g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, ih]
    ring

private theorem betaFactProd_succ (n : ℕ) :
    betaFactProd (n + 1) = (3 * n + 1).factorial * (3 * n).factorial * betaFactProd n := by
  have hb0 : (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 0 = 3 * n + 1 := by
    simpa using betaNumber_doubleStaircase_even (n := n + 1) (k := 0) (Nat.succ_pos n)
  have hb1 : (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 1 = 3 * n := by
    simpa using betaNumber_doubleStaircase_odd (n := n + 1) (k := 0) (Nat.succ_pos n)
  have hrest : ∏ x ∈ Finset.range (2 * n),
      ((doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) (x + 2)).factorial =
      betaFactProd n := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [betaNumber_doubleStaircase_succ_add_two (Finset.mem_range.mp hr)]
  rw [betaFactProd, prod_two_mul_succ, hrest, hb0, hb1]
  ring

private theorem prod_three_step_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.range n, ((3 * k + 2) * (3 * (k + 1)) * (3 * k + 4)) = (3 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, show 3 * (m + 1) + 1 = (3 * m + 1) + 3 by ring]
    conv_rhs => rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring

private theorem prod_three_mul_succ_eq (n : ℕ) :
    ∏ k ∈ Finset.range n, (3 * (k + 1)) = 3 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    ring

private theorem betaDiffProd_succ (n : ℕ) :
    betaDiffProd (n + 1) = 3 ^ n * n.factorial * (3 * n + 1).factorial * betaDiffProd n := by
  have hb0 : (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 0 = 3 * n + 1 := by
    simpa using betaNumber_doubleStaircase_even (n := n + 1) (k := 0) (Nat.succ_pos n)
  have hb1 : (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 1 = 3 * n := by
    simpa using betaNumber_doubleStaircase_odd (n := n + 1) (k := 0) (Nat.succ_pos n)
  have hinner0 :
      (∏ j ∈ Finset.Ico 1 (2 * (n + 1)),
        ((doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 0 -
          (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) j)) =
      ∏ s ∈ Finset.range (2 * n),
        ((3 * n + 1) - (doubleStaircase n).betaNumber (2 * n) s) := by
    have hmem : (1 : ℕ) ∈ Finset.Ico 1 (2 * (n + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have h01 : (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 0 -
        (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 1 = 1 := by rw [hb0, hb1]; omega
    rw [h01, one_mul]
    refine Finset.prod_nbij' (fun j ↦ j - 2) (fun s ↦ s + 2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro s hs
      have hs' := Finset.mem_range.mp hs
      simp only [Finset.mem_erase, Finset.mem_Ico]
      exact ⟨by omega, by omega, by omega⟩
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      omega
    · intro s _
      omega
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      rw [hb0, show j = (j - 2) + 2 by omega,
        betaNumber_doubleStaircase_succ_add_two (by omega)]
      simp only [add_tsub_cancel_right]
  have hinner1 :
      (∏ j ∈ Finset.Ico 2 (2 * (n + 1)),
        ((doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) 1 -
          (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) j)) =
      ∏ s ∈ Finset.range (2 * n), (3 * n - (doubleStaircase n).betaNumber (2 * n) s) := by
    refine Finset.prod_nbij' (fun j ↦ j - 2) (fun s ↦ s + 2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
    · intro s hs
      exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩
    · intro j hj
      have := Finset.mem_Ico.mp hj
      omega
    · intro s _
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [hb1, show j = (j - 2) + 2 by omega,
        betaNumber_doubleStaircase_succ_add_two (by omega)]
      simp only [add_tsub_cancel_right]
  have htail :
      (∏ r ∈ Finset.range (2 * n), ∏ j ∈ Finset.Ico (r + 2 + 1) (2 * (n + 1)),
        ((doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) (r + 2) -
          (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) j)) = betaDiffProd n := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    refine Finset.prod_nbij' (fun j ↦ j - 2) (fun s ↦ s + 2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro s hs
      have := Finset.mem_Ico.mp hs
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j hj
      have := Finset.mem_Ico.mp hj
      omega
    · intro s _
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [betaNumber_doubleStaircase_succ_add_two (Finset.mem_range.mp hr),
        show j = (j - 2) + 2 by omega, betaNumber_doubleStaircase_succ_add_two (by omega)]
      simp only [add_tsub_cancel_right]
  have hcross :
      (∏ s ∈ Finset.range (2 * n), (3 * n - (doubleStaircase n).betaNumber (2 * n) s)) *
        (∏ s ∈ Finset.range (2 * n), (3 * n + 1 - (doubleStaircase n).betaNumber (2 * n) s)) =
      3 ^ n * n.factorial * (3 * n + 1).factorial := by
    rw [prod_range_two_mul, prod_range_two_mul, ← Finset.prod_mul_distrib]
    have hcongr :
        ∏ k ∈ Finset.range n,
          ((3 * n - (doubleStaircase n).betaNumber (2 * n) (2 * k)) *
            (3 * n - (doubleStaircase n).betaNumber (2 * n) (2 * k + 1)) *
            ((3 * n + 1 - (doubleStaircase n).betaNumber (2 * n) (2 * k)) *
              (3 * n + 1 - (doubleStaircase n).betaNumber (2 * n) (2 * k + 1)))) =
        ∏ k ∈ Finset.range n, (((3 * k + 2) * (3 * (k + 1)) * (3 * k + 4)) * (3 * (k + 1))) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [betaNumber_doubleStaircase_even hk', betaNumber_doubleStaircase_odd hk']
      have h1 : 3 * n - (3 * (n - 1 - k) + 1) = 3 * k + 2 := by omega
      have h2 : 3 * n - 3 * (n - 1 - k) = 3 * (k + 1) := by omega
      have h3 : 3 * n + 1 - (3 * (n - 1 - k) + 1) = 3 * (k + 1) := by omega
      have h4 : 3 * n + 1 - 3 * (n - 1 - k) = 3 * k + 4 := by omega
      rw [h1, h2, h3, h4]
      ring
    rw [hcongr, Finset.prod_mul_distrib, prod_three_step_eq_factorial, prod_three_mul_succ_eq]
    ring
  rw [betaDiffProd, prod_two_mul_succ]
  simp only [Nat.zero_add]
  rw [hinner0, hinner1, htail, mul_assoc _ _ (∏ s ∈ Finset.range (2 * n), _), hcross, mul_comm]

private theorem hookProd_succ_rel (n : ℕ) :
    hookProd (n + 1) * (3 ^ n * n.factorial) = hookProd n * (3 * n).factorial := by
  have h1 := YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial
    (doubleStaircase n) (colLen_zero_doubleStaircase_le n)
  have h2 := YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial
    (doubleStaircase (n + 1)) (colLen_zero_doubleStaircase_le (n + 1))
  change hookProd n * betaDiffProd n = betaFactProd n at h1
  change hookProd (n + 1) * betaDiffProd (n + 1) = betaFactProd (n + 1) at h2
  rw [betaDiffProd_succ, betaFactProd_succ, ← h1] at h2
  have hpos : 0 < (3 * n + 1).factorial * betaDiffProd n :=
    Nat.mul_pos (Nat.factorial_pos _) (betaDiffProd_pos n)
  refine Nat.mul_right_cancel hpos ?_
  calc hookProd (n + 1) * (3 ^ n * n.factorial) * ((3 * n + 1).factorial * betaDiffProd n)
      = hookProd (n + 1) * (3 ^ n * n.factorial * (3 * n + 1).factorial * betaDiffProd n) := by
        ring
    _ = (3 * n + 1).factorial * (3 * n).factorial * (hookProd n * betaDiffProd n) := h2
    _ = hookProd n * (3 * n).factorial * ((3 * n + 1).factorial * betaDiffProd n) := by ring

private theorem contentProd_eq_range (n : ℕ) :
    contentProd n =
      ∏ r ∈ Finset.range (2 * n), ∏ c ∈ Finset.range ((doubleStaircase n).rowLen r),
        (2 * n + c - r) := by
  rw [contentProd, YoungDiagram.prod_cells_eq_prod_range _ (colLen_zero_doubleStaircase_le n)]

private theorem prod_range_shift_factorial (a n : ℕ) :
    a.factorial * ∏ c ∈ Finset.range n, (a + 1 + c) = (a + n).factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + 1 + m = a + m + 1 by ring, mul_comm,
      ← Nat.factorial_succ, show a + m + 1 = a + (m + 1) by ring]

private theorem contentProd_succ_rel (n : ℕ) :
    contentProd (n + 1) * (2 * n + 1).factorial * (2 * n).factorial =
      contentProd n * (3 * n + 1).factorial * (3 * n).factorial := by
  rw [contentProd_eq_range (n + 1), contentProd_eq_range n, prod_two_mul_succ]
  have hrest :
      (∏ r ∈ Finset.range (2 * n),
        ∏ c ∈ Finset.range ((doubleStaircase (n + 1)).rowLen (r + 2)),
          (2 * (n + 1) + c - (r + 2))) =
      ∏ r ∈ Finset.range (2 * n),
        ∏ c ∈ Finset.range ((doubleStaircase n).rowLen r), (2 * n + c - r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [rowLen_doubleStaircase_lt (by omega), rowLen_doubleStaircase_lt hr']
    have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
    have hlen : n + 1 - 1 - (r + 2) / 2 = n - 1 - r / 2 := by omega
    rw [hlen]
    refine Finset.prod_congr rfl fun c _ ↦ by omega
  rw [hrest, rowLen_doubleStaircase_lt (by omega), rowLen_doubleStaircase_lt (by omega)]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_div]
  have hrow0 : (2 * n + 1).factorial *
      ∏ c ∈ Finset.range n, (2 * (n + 1) + c - 0) = (3 * n + 1).factorial := by
    have hcongr : ∏ c ∈ Finset.range n, (2 * (n + 1) + c - 0) =
        ∏ c ∈ Finset.range n, (2 * n + 1 + 1 + c) :=
      Finset.prod_congr rfl fun c _ ↦ by omega
    rw [hcongr, prod_range_shift_factorial (2 * n + 1) n, show 2 * n + 1 + n = 3 * n + 1 by ring]
  have hrow1 : (2 * n).factorial *
      ∏ c ∈ Finset.range n, (2 * (n + 1) + c - 1) = (3 * n).factorial := by
    have hcongr : ∏ c ∈ Finset.range n, (2 * (n + 1) + c - 1) =
        ∏ c ∈ Finset.range n, (2 * n + 1 + c) :=
      Finset.prod_congr rfl fun c _ ↦ by omega
    rw [hcongr, prod_range_shift_factorial (2 * n) n, show 2 * n + n = 3 * n by ring]
  calc (∏ r ∈ Finset.range (2 * n),
          ∏ c ∈ Finset.range ((doubleStaircase n).rowLen r), (2 * n + c - r)) *
        (∏ c ∈ Finset.range n, (2 * (n + 1) + c - 1)) *
        (∏ c ∈ Finset.range n, (2 * (n + 1) + c - 0)) *
        (2 * n + 1).factorial * (2 * n).factorial
      = (∏ r ∈ Finset.range (2 * n),
          ∏ c ∈ Finset.range ((doubleStaircase n).rowLen r), (2 * n + c - r)) *
          ((2 * n + 1).factorial * ∏ c ∈ Finset.range n, (2 * (n + 1) + c - 0)) *
          ((2 * n).factorial * ∏ c ∈ Finset.range n, (2 * (n + 1) + c - 1)) := by ring
    _ = (∏ r ∈ Finset.range (2 * n),
          ∏ c ∈ Finset.range ((doubleStaircase n).rowLen r), (2 * n + c - r)) *
          (3 * n + 1).factorial * (3 * n).factorial := by rw [hrow0, hrow1]

private theorem prod_add_succ_rel (n : ℕ) :
    (∏ i ∈ Finset.range (n + 1), (n + 1 + i).factorial) * n.factorial =
      (∏ i ∈ Finset.range n, (n + i).factorial) * (2 * n).factorial * (2 * n + 1).factorial := by
  cases n with
  | zero => simp
  | succ m =>
    have hshift :
        ∏ i ∈ Finset.range m, ((m + 1) + (i + 1)).factorial =
          ∏ i ∈ Finset.range m, ((m + 1) + 1 + i).factorial :=
      Finset.prod_congr rfl fun i _ ↦ by ring_nf
    have hL : ∏ i ∈ Finset.range (m + 1 + 1), (m + 1 + 1 + i).factorial =
        (∏ i ∈ Finset.range m, (m + 1 + 1 + i).factorial) *
          (2 * (m + 1)).factorial * (2 * (m + 1) + 1).factorial := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      rw [show m + 1 + 1 + m = 2 * (m + 1) by ring,
        show m + 1 + 1 + (m + 1) = 2 * (m + 1) + 1 by ring]
    have hR : ∏ i ∈ Finset.range (m + 1), (m + 1 + i).factorial =
        (∏ i ∈ Finset.range m, (m + 1 + 1 + i).factorial) * (m + 1).factorial := by
      rw [Finset.prod_range_succ', hshift]
    rw [hL, hR]
    ring

/-- **All-ones bounded tableau count for `doubleStaircase n`**:
`Nat.card (BoundedSSYT (2 * n) (doubleStaircase n)) * ∏ i < n, (n + i)!` equals
`3 ^ n.choose 2 * ∏ i < n, (3 * i + 1)!`. -/
theorem card_boundedSSYT_doubleStaircase_mul_prod_factorial (n : ℕ) :
    Nat.card (TauCeti.BoundedSSYT (2 * n) (doubleStaircase n)) *
      ∏ i ∈ Finset.range n, (n + i).factorial =
    3 ^ n.choose 2 * ∏ i ∈ Finset.range n, (3 * i + 1).factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hcard_m : Nat.card (TauCeti.BoundedSSYT (2 * m) (doubleStaircase m)) * hookProd m =
        contentProd m :=
      TauCeti.card_boundedSSYT_mul_prod_hookLength (colLen_zero_doubleStaircase_le m)
    have hcard_succ :
        Nat.card (TauCeti.BoundedSSYT (2 * (m + 1)) (doubleStaircase (m + 1))) *
          hookProd (m + 1) = contentProd (m + 1) :=
      TauCeti.card_boundedSSYT_mul_prod_hookLength (colLen_zero_doubleStaircase_le (m + 1))
    have hpos : 0 < hookProd (m + 1) * m.factorial :=
      Nat.mul_pos (hookProd_pos (m + 1)) (Nat.factorial_pos m)
    refine Nat.mul_right_cancel hpos ?_
    calc (Nat.card (TauCeti.BoundedSSYT (2 * (m + 1)) (doubleStaircase (m + 1))) *
            ∏ i ∈ Finset.range (m + 1), (m + 1 + i).factorial) *
          (hookProd (m + 1) * m.factorial)
        = (Nat.card (TauCeti.BoundedSSYT (2 * (m + 1)) (doubleStaircase (m + 1))) *
            hookProd (m + 1)) *
            ((∏ i ∈ Finset.range (m + 1), (m + 1 + i).factorial) * m.factorial) := by ring
      _ = contentProd (m + 1) * (2 * m + 1).factorial * (2 * m).factorial *
            ∏ i ∈ Finset.range m, (m + i).factorial := by
          rw [hcard_succ, prod_add_succ_rel]
          ring
      _ = contentProd m * (3 * m + 1).factorial * (3 * m).factorial *
            ∏ i ∈ Finset.range m, (m + i).factorial := by rw [contentProd_succ_rel]
      _ = (Nat.card (TauCeti.BoundedSSYT (2 * m) (doubleStaircase m)) *
            ∏ i ∈ Finset.range m, (m + i).factorial) *
            (hookProd m * (3 * m).factorial) * (3 * m + 1).factorial := by
          rw [← hcard_m]
          ring
      _ = (3 ^ m.choose 2 * ∏ i ∈ Finset.range m, (3 * i + 1).factorial) *
            (hookProd (m + 1) * (3 ^ m * m.factorial)) * (3 * m + 1).factorial := by
          rw [ih, hookProd_succ_rel]
      _ = (3 ^ (m.choose 2 + m) *
            ((∏ i ∈ Finset.range m, (3 * i + 1).factorial) * (3 * m + 1).factorial)) *
            (hookProd (m + 1) * m.factorial) := by
          rw [pow_add]
          ring
      _ = (3 ^ (m + 1).choose 2 * ∏ i ∈ Finset.range (m + 1), (3 * i + 1).factorial) *
            (hookProd (m + 1) * m.factorial) := by
          have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
            rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
          rw [hchoose, Finset.prod_range_succ]

/-- **All-ones specialization of `doubleStaircaseEval`**: over any commutative semiring `R`,
`doubleStaircaseEval n 1 1 * ∏ i < n, (n + i)! = 3^(n choose 2) * ∏ i < n, (3i+1)!`. -/
theorem doubleStaircaseEval_ones {R : Type*} [CommSemiring R] (n : ℕ) :
    doubleStaircaseEval n (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R)) *
      ∏ i ∈ Finset.range n, ((n + i).factorial : R) =
    (3 : R) ^ n.choose 2 * ∏ i ∈ Finset.range n, ((3 * i + 1).factorial : R) := by
  have hvars : doubleStaircaseVars (fun _ : Fin n ↦ (1 : R)) (fun _ : Fin n ↦ (1 : R)) =
      fun _ ↦ 1 := by
    funext i
    by_cases hi : (i : ℕ) < n
    · simp [hi]
    · simp [not_lt.mp hi]
  rw [doubleStaircaseEval_def, hvars, TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT]
  have hcast := congrArg (Nat.cast (R := R))
    (card_boundedSSYT_doubleStaircase_mul_prod_factorial n)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] using hcast

end HookContentSpecialization

end AlternatingSignMatrix
