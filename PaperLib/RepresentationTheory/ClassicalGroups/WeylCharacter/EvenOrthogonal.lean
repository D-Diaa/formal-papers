/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Dimension

/-!
# Even-Orthogonal (`Dₙ` / `SO(2n)`) and `Spin(2n)` Weyl Character Formulas

Symmetric and skew Laurent determinant matrices, Weyl denominators and numerators, regular torus
predicates, division-free polynomial Weyl characters, complex continuity/limit formulas, and
`q`-deformed transpose specializations at `1` for `SO(2n)` and `Spin(2n)`.

## Main declarations

* **Laurent matrices**: `soEvenSumMatrix`, `soEvenDiffMatrix` and invariance under `e ↦ -e`,
  single-entry sign flip, `x ↦ x⁻¹`, and `x ↦ -x`.
* **`SO(2n)` (`Dₙ`)**: `soEvenWeylDenom`, `soEvenWeylDenom_eq_prod`, `IsSOEvenRegularTorus`,
  `soEvenWeylDenom_ne_zero_iff`, `soEvenWeylDenom_sq`, `soEvenWeylNum`, `soEvenSumPoly`,
  `soEvenDiffPoly`, `soEvenCharacter`, `soEvenCharacter_neg_last`, `soEvenSum_mul_denom`,
  `soEvenDiff_mul_denom`, `soEvenCharacter_mul_soEvenWeylDenom`, `soEvenCharacter_eq_div`,
  `eval_two_soEvenSumPoly_eq_two_mul_soEvenWeylDim`, `soEvenCharacter_one`.
* **`Spin(2n)`**: `spinEvenWeylDenom`, `IsSpinEvenRegularTorus`, `spinEvenWeylDenom_ne_zero_iff`,
  `spinEvenWeylNum`, `spinEvenSumPoly`, `spinEvenDiffPoly`, `spinEvenCharacter`,
  `spinEvenSum_mul_denom`, `spinEvenDiff_mul_denom`, `spinEvenCharacter_mul_spinEvenWeylDenom`,
  `spinEvenCharacter_eq_div`, `two_pow_mul_eval_two_spinEvenSumPoly`, `spinEvenCharacter_one`.
* **Limits & witnesses**: `tendsto_soEvenCharacter`, `tendsto_soEvenWeylNum_div_soEvenWeylDenom`,
  `tendsto_det_soEvenSumMatrix_div_soEvenWeylDenom`,
  `tendsto_det_soEvenDiffMatrix_div_soEvenWeylDenom`, `tendsto_spinEvenCharacter`,
  `tendsto_spinEvenWeylNum_div_spinEvenWeylDenom`,
  `tendsto_det_soEvenSumMatrix_div_spinEvenWeylDenom`,
  `tendsto_det_soEvenDiffMatrix_div_spinEvenWeylDenom`, `soEvenCharacter_one_dim`,
  `soEvenCharacter_two_one_one`, `soEvenCharacter_two_one_neg_one`,
  `spinEvenCharacter_two_spin_pos`, `spinEvenCharacter_two_spin_neg`,
  `isSOEvenRegularTorus_witness_pos_neg`, `isSpinEvenRegularTorus_witness_pos_neg`.
-/

@[expose] public section

namespace TauCeti
open Finset Filter
open MvPolynomial (aeval eval)

/-! ## Section 1: Symmetric and Skew Laurent Determinant Matrices -/

section LaurentMatrices
variable {K : Type*} [CommRing K]

/-- The `n × n` symmetric Laurent matrix `(x j ^ e i + x j ^ (-e i))_{i, j}` for type `Dₙ`. -/
def soEvenSumMatrix (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (x j ^ e i).val + (x j ^ (-e i)).val

theorem soEvenSumMatrix_def (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenSumMatrix n e x = Matrix.of fun i j ↦ (x j ^ e i).val + (x j ^ (-e i)).val := rfl

@[simp, grind =] theorem soEvenSumMatrix_apply (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ)
    (i j : Fin n) : soEvenSumMatrix n e x i j = (x j ^ e i).val + (x j ^ (-e i)).val := rfl

/-- The `n × n` skew Laurent matrix `(x j ^ e i - x j ^ (-e i))_{i, j}` for type `Dₙ`. -/
def soEvenDiffMatrix (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (x j ^ e i).val - (x j ^ (-e i)).val

theorem soEvenDiffMatrix_def (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenDiffMatrix n e x = Matrix.of fun i j ↦ (x j ^ e i).val - (x j ^ (-e i)).val := rfl

@[simp, grind =] theorem soEvenDiffMatrix_apply (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ)
    (i j : Fin n) : soEvenDiffMatrix n e x i j = (x j ^ e i).val - (x j ^ (-e i)).val := rfl

/-- Negating `e` preserves `soEvenSumMatrix`. -/
theorem soEvenSumMatrix_neg_exp (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenSumMatrix n (-e) x = soEvenSumMatrix n e x := by ext i j; simp [add_comm]

/-- Negating `e` negates `soEvenDiffMatrix`. -/
theorem soEvenDiffMatrix_neg_exp (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenDiffMatrix n (-e) x = -soEvenDiffMatrix n e x := by ext i j; simp

/-- Negating a single exponent entry preserves `soEvenSumMatrix`. -/
theorem soEvenSumMatrix_update_neg (n : ℕ) (e : Fin n → ℤ) (k : Fin n) (x : Fin n → Kˣ) :
    soEvenSumMatrix n (Function.update e k (-e k)) x = soEvenSumMatrix n e x := by
  classical ext i j; by_cases hi : i = k <;> simp_all [add_comm]

/-- Negating a single exponent entry preserves `(soEvenSumMatrix n e x).det`. -/
theorem det_soEvenSumMatrix_update_neg (n : ℕ) (e : Fin n → ℤ) (k : Fin n) (x : Fin n → Kˣ) :
    (soEvenSumMatrix n (Function.update e k (-e k)) x).det = (soEvenSumMatrix n e x).det := by
  rw [soEvenSumMatrix_update_neg]

/-- Negating a single exponent entry negates `(soEvenDiffMatrix n e x).det`. -/
theorem det_soEvenDiffMatrix_update_neg (n : ℕ) (e : Fin n → ℤ) (k : Fin n) (x : Fin n → Kˣ) :
    (soEvenDiffMatrix n (Function.update e k (-e k)) x).det = -(soEvenDiffMatrix n e x).det := by
  classical rw [show soEvenDiffMatrix n (Function.update e k (-e k)) x = Matrix.of fun i j ↦
      (if i = k then (-1 : K) else 1) * soEvenDiffMatrix n e x i j by
        ext i j; by_cases hi : i = k <;> simp_all,
    Matrix.det_mul_column, Finset.prod_ite_eq' univ k]; simp

/-- Inverting every torus coordinate preserves `soEvenSumMatrix`. -/
theorem soEvenSumMatrix_inv (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenSumMatrix n e (fun j ↦ (x j)⁻¹) = soEvenSumMatrix n e x := by
  ext i j; simp [inv_zpow', add_comm]

/-- Inverting every torus coordinate negates `soEvenDiffMatrix`. -/
theorem soEvenDiffMatrix_inv (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenDiffMatrix n e (fun j ↦ (x j)⁻¹) = -soEvenDiffMatrix n e x := by ext i j; simp [inv_zpow']

private theorem neg_zpow_pair (u : Kˣ) (m : ℤ) : ((-u) ^ m : Kˣ) = (-1 : Kˣ) ^ m * u ^ m ∧
    ((-u) ^ (-m) : Kˣ) = (-1 : Kˣ) ^ m * u ^ (-m) :=
  ⟨by rw [← neg_one_mul u, mul_zpow],
    by rw [← neg_one_mul u, mul_zpow, zpow_neg, ← inv_zpow, show (-1 : Kˣ)⁻¹ = -1 by simp]⟩

theorem soEvenSumMatrix_neg_torus_apply (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) (i j : Fin n) :
    soEvenSumMatrix n e (fun k ↦ -x k) i j = ((-1 : Kˣ) ^ e i).val * soEvenSumMatrix n e x i j := by
  have ⟨h1, h2⟩ := neg_zpow_pair (x j) (e i)
  rw [soEvenSumMatrix_apply, soEvenSumMatrix_apply, h1, h2, Units.val_mul, Units.val_mul, mul_add]

theorem soEvenDiffMatrix_neg_torus_apply (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) (i j : Fin n) :
    soEvenDiffMatrix n e (fun k ↦ -x k) i j =
      ((-1 : Kˣ) ^ e i).val * soEvenDiffMatrix n e x i j := by
  have ⟨h1, h2⟩ := neg_zpow_pair (x j) (e i)
  rw [soEvenDiffMatrix_apply, soEvenDiffMatrix_apply, h1, h2, Units.val_mul, Units.val_mul, mul_sub]

/-- Sign-flipping all torus coordinates scales `(soEvenSumMatrix n e x).det` by `∏ (-1)^{e i}`. -/
theorem det_soEvenSumMatrix_neg_torus (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    (soEvenSumMatrix n e (fun j ↦ -x j)).det =
      (∏ i : Fin n, ((-1 : Kˣ) ^ e i).val) * (soEvenSumMatrix n e x).det := by
  rw [← Matrix.det_mul_column]; congr 1; ext i j; exact soEvenSumMatrix_neg_torus_apply n e x i j

/-- Sign-flipping all torus coordinates scales `(soEvenDiffMatrix n e x).det` by `∏ (-1)^{e i}`. -/
theorem det_soEvenDiffMatrix_neg_torus (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) :
    (soEvenDiffMatrix n e (fun j ↦ -x j)).det =
      (∏ i : Fin n, ((-1 : Kˣ) ^ e i).val) * (soEvenDiffMatrix n e x).det := by
  rw [← Matrix.det_mul_column]; congr 1; ext i j; exact soEvenDiffMatrix_neg_torus_apply n e x i j

private theorem det_scaled_aeval {n : ℕ} (a b y : Fin n → K) (f : Fin n → Polynomial ℤ) :
    (Matrix.of fun i j ↦ a i * b j * Polynomial.aeval (y j) (f i)).det = (∏ i, a i) *
      (∏ j, b j) * aeval y (bialternantQuotient f) * ∏ i : Fin n, ∏ j ∈ Ioi i, (y i - y j) := by
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ Polynomial.aeval (y j) (f i)
  rw [show (Matrix.of fun i j ↦ a i * b j * Polynomial.aeval (y j) (f i)) = Matrix.of fun i j ↦
      a i * (Matrix.of fun r s ↦ b s * A r s) i j by ext; simp [A, mul_assoc],
    Matrix.det_mul_column, Matrix.det_mul_row,
    show A.det = _ from det_aeval_bialternant_eq_mul_prod_sub f y]; ring

private theorem zpow_natAbs_add (u : Kˣ) (m : ℤ) :
    (u ^ m).val + (u ^ (-m)).val = u.val ^ m.natAbs + (u⁻¹).val ^ m.natAbs := by
  generalize hk : m.natAbs = k; rcases Int.natAbs_eq m with h | h <;> rw [hk] at h
  · rw [h, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]; simp
  · rw [add_comm, h, neg_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]; simp

private theorem zpow_natAbs_sub (u : Kˣ) (m : ℤ) : ((m.sign : ℤ) : K) *
    (u.val ^ m.natAbs - (u⁻¹).val ^ m.natAbs) = (u ^ m).val - (u ^ (-m)).val := by
  generalize hk : m.natAbs = k; rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_neg_one_of_neg hm, show m = -(k : ℤ) by omega, neg_neg, zpow_neg, zpow_natCast,
      ← inv_pow]; simp
  · simp
  · rw [Int.sign_eq_one_of_pos hm, show m = (k : ℤ) by omega, zpow_natCast, zpow_neg, zpow_natCast,
      ← inv_pow]; simp

private theorem aeval_chebyshevC_natAbs (u : Kˣ) (m : ℤ) : Polynomial.aeval
    (u.val + (u⁻¹).val) (chebyshevC m.natAbs) = (u ^ m).val + (u ^ (-m)).val := by
  rw [aeval_chebyshevC, zpow_natAbs_add]

private theorem sub_inv_mul_aeval_chebyshevS_natAbs (u : Kˣ) (m : ℤ) : ((m.sign : ℤ) : K) *
    (u.val - (u⁻¹).val) * Polynomial.aeval (u.val + (u⁻¹).val) (chebyshevS m.natAbs) =
    (u ^ m).val - (u ^ (-m)).val := by rw [mul_assoc, sub_inv_mul_aeval_chebyshevS, zpow_natAbs_sub]

private theorem sq_add_inv_sq_eq (u : Kˣ) :
    (u ^ 2).val + ((u ^ 2)⁻¹).val = u.val ^ 2 + (u⁻¹).val ^ 2 := by
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

private theorem aeval_const_two_eq_intCast {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) :
    aeval (fun _ : Fin n ↦ (2 : R)) p = ((eval (fun _ : Fin n ↦ (2 : ℤ)) p : ℤ) : R) := by
  induction p using MvPolynomial.induction_on with
  | C => simp | add _ _ h1 h2 => simp [h1, h2] | mul_X _ _ h => simp [h]

private theorem continuous_aeval_int {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    Continuous (fun y : Fin n → R ↦ aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C => simpa using continuous_const
  | add _ _ h1 h2 => simp only [map_add]; exact h1.add h2
  | mul_X _ i h => simp only [map_mul, MvPolynomial.aeval_X]; exact h.mul (continuous_apply i)

private theorem prod_neg_at {R : Type*} [CommRing R] {n : ℕ} (f g : Fin n → R) (p : Fin n)
    (hrest : ∀ i, i ≠ p → f i = g i) (hp : f p = -g p) : (∏ i, f i) = -(∏ i, g i) := by
  classical rw [← mul_prod_erase univ f (mem_univ p), ← mul_prod_erase univ g (mem_univ p), hp,
    prod_congr rfl fun i hi ↦ hrest i (ne_of_mem_erase hi)]; ring

/-! ## Section 2: Type `Dₙ` (`SO(2n)`) Weyl Denominator, Regularity, and Numerator -/

/-- The type `Dₙ` (`SO(2n)`) Weyl denominator `det (x j ^ ρ i + x j ^ (-ρ i))`. -/
def soEvenWeylDenom (n : ℕ) (x : Fin n → Kˣ) : K := (soEvenSumMatrix n (soEvenRho n) x).det

theorem soEvenWeylDenom_def (n : ℕ) (x : Fin n → Kˣ) :
    soEvenWeylDenom n x = (soEvenSumMatrix n (soEvenRho n) x).det := rfl

@[simp] theorem soEvenWeylDenom_zero (x : Fin 0 → Kˣ) : soEvenWeylDenom 0 x = 1 := by
  simp [soEvenWeylDenom_def]

private theorem bialternantQuotient_chebyshevC_staircase {n : ℕ} (hn : 1 ≤ n) :
    bialternantQuotient (fun i : Fin n ↦ chebyshevC (n - 1 - (i : ℕ))) =
      (2 : MvPolynomial (Fin n) ℤ) := by
  let δ : Fin n → ℕ := fun i ↦ n - 1 - (i : ℕ)
  have hcoeff (i : Fin n) : (chebyshevC (δ i)).coeff (δ i) = if (i : ℕ) = n - 1 then 2 else 1 := by
    split_ifs with hi
    · simp [δ, hi]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by dsimp [δ]; omega : δ i ≠ 0)
      rw [hk]; simpa [natDegree_chebyshevC] using (monic_chebyshevC_succ k).coeff_natDegree
  have huniq : ∀ k ∈ Fintype.piFinset (fun i : Fin n ↦ (chebyshevC (δ i)).support),
      Function.Injective k → k = δ := fun k hk hkinj ↦ by
    have hle (i : Fin n) : k i ≤ δ i := by
      simpa [natDegree_chebyshevC] using
        Polynomial.le_natDegree_of_mem_supp (k i) ((Fintype.mem_piFinset.mp hk) i)
    have himg : image k univ = range n := eq_of_subset_of_card_le (fun m hm ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (lt_of_le_of_lt (hle i) (by dsimp [δ]; omega)))
      (by rw [card_image_of_injective _ hkinj, card_univ, Fintype.card_fin, card_range])
    have h1 : ∑ m ∈ image k univ, m = ∑ i : Fin n, k i :=
      Finset.sum_image (f := id) fun _ _ _ _ hab ↦ hkinj hab
    funext i; exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp (by
      rw [← h1, himg, Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
        sum_range_reflect (fun m ↦ m) n]) i (mem_univ i)
  have hterm : alternantQuotientTerm n ℤ δ = 1 :=
    bialternantQuotient_unique (by rw [alternantQuotientTerm_mul_alternant, one_mul])
  rw [bialternantQuotient_def, Finset.sum_eq_single δ]
  · rw [hterm, MvPolynomial.smul_eq_C_mul, mul_one,
      Finset.prod_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · simp [δ]
    · exact fun i _ hne ↦
        (hcoeff i).trans (by simp [show (i : ℕ) ≠ n - 1 from fun h ↦ hne (Fin.ext h)])
    · exact fun habs ↦ absurd (mem_univ _) habs
  · exact fun k hk hne ↦ by
      rw [alternantQuotientTerm_eq_zero_of_not_injective (fun hi ↦ hne (huniq k hk hi)), smul_zero]
  · exact fun habs ↦ absurd (Fintype.mem_piFinset.mpr fun i ↦
      Polynomial.mem_support_iff.mpr (by rw [hcoeff i]; split_ifs <;> norm_num)) habs

/-- Product formula for the `SO(2n)` Weyl denominator (`1 ≤ n`). -/
theorem soEvenWeylDenom_eq_prod {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Kˣ) :
    soEvenWeylDenom n x = 2 * ∏ i : Fin n, ∏ j ∈ Ioi i,
      (((x i).val + ((x i)⁻¹).val) - ((x j).val + ((x j)⁻¹).val)) := by
  rw [soEvenWeylDenom_def, show soEvenSumMatrix n (soEvenRho n) x = Matrix.of fun (i j : Fin n) ↦
      Polynomial.aeval ((x j).val + ((x j)⁻¹).val) (chebyshevC (n - 1 - (i : ℕ))) by
        ext i j; rw [soEvenSumMatrix_apply, Matrix.of_apply, show n - 1 - (i : ℕ) =
          (soEvenRho n i).natAbs by simp only [soEvenRho_apply]; omega, aeval_chebyshevC_natAbs],
    det_aeval_bialternant_eq_mul_prod_sub, bialternantQuotient_chebyshevC_staircase hn, map_ofNat]

/-- Regular torus predicate for `SO(2n)`: the values `x j + (x j)⁻¹` are pairwise distinct. -/
def IsSOEvenRegularTorus (n : ℕ) (x : Fin n → Kˣ) : Prop :=
  Function.Injective fun j : Fin n ↦ (x j).val + ((x j)⁻¹).val

@[simp, grind =] theorem isSOEvenRegularTorus_iff (n : ℕ) (x : Fin n → Kˣ) :
    IsSOEvenRegularTorus n x ↔ Function.Injective (fun j ↦ (x j).val + ((x j)⁻¹).val) := Iff.rfl

/-- Over an integral domain `K` with `2 ≠ 0`, `soEvenWeylDenom n x ≠ 0` iff `x` is regular. -/
theorem soEvenWeylDenom_ne_zero_iff [IsDomain K] [NeZero (2 : K)] (n : ℕ) (x : Fin n → Kˣ) :
    soEvenWeylDenom n x ≠ 0 ↔ IsSOEvenRegularTorus n x := by
  cases n with
  | zero => simp [isSOEvenRegularTorus_iff, Function.Injective]
  | succ m =>
    rw [soEvenWeylDenom_eq_prod (Nat.succ_pos m), mul_ne_zero_iff,
      and_iff_right (NeZero.ne (2 : K)), isSOEvenRegularTorus_iff]
    simp only [prod_ne_zero_iff, mem_univ, true_implies, mem_Ioi, sub_ne_zero]
    refine ⟨fun h i j hij ↦ ?_, fun hinj i j hij hval ↦ (ne_of_lt hij) (hinj hval)⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h i j hlt)
    · rfl
    · exact absurd hij.symm (h j i hgt)

/-- Squaring identity for `soEvenWeylDenom` (valid for all `m : ℕ`). -/
theorem soEvenWeylDenom_sq (m : ℕ) (u : Fin m → Kˣ) :
    soEvenWeylDenom m (fun j ↦ u j ^ 2) = soEvenWeylDenom m u * ∏ i : Fin m, ∏ j ∈ Ioi i,
      (((u i).val + ((u i)⁻¹).val) + ((u j).val + ((u j)⁻¹).val)) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [soEvenWeylDenom_eq_prod (Nat.succ_pos k), soEvenWeylDenom_eq_prod (Nat.succ_pos k),
      mul_assoc, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ ↦ by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun j _ ↦ ?_
      have hsq (v : Kˣ) : (v ^ 2).val + ((v ^ 2)⁻¹).val = (v.val + (v⁻¹).val) ^ 2 - 2 := by
        have hm : v.val * (v⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [sq_add_inv_sq_eq]; linear_combination -2 * hm
      rw [hsq (u i), hsq (u j)]; ring)

/-- The type `Dₙ` (`SO(2n)`) Weyl numerator: sum of symmetric and skew Laurent determinants. -/
def soEvenWeylNum (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : K :=
  (soEvenSumMatrix n (lam + soEvenRho n) x).det + (soEvenDiffMatrix n (lam + soEvenRho n) x).det

theorem soEvenWeylNum_def (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : soEvenWeylNum n lam x =
    (soEvenSumMatrix n (lam + soEvenRho n) x).det +
      (soEvenDiffMatrix n (lam + soEvenRho n) x).det := rfl

@[simp] theorem soEvenWeylNum_zero_weight {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Kˣ) :
    soEvenWeylNum n 0 x = soEvenWeylDenom n x := by
  have hd : (soEvenDiffMatrix n (soEvenRho n) x).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (⟨n - 1, by omega⟩ : Fin n) fun j ↦ by
      rw [soEvenDiffMatrix_apply, show soEvenRho n ⟨n - 1, by omega⟩ = 0 by simp; omega]; simp
  rw [soEvenWeylNum_def, zero_add, hd, add_zero, soEvenWeylDenom_def]

/-- Integral symmetric polynomial quotient for the `soEvenSumMatrix` determinant. -/
noncomputable def soEvenSumPoly (n : ℕ) (lam : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient fun i ↦ chebyshevC (lam i + soEvenRho n i).natAbs

theorem soEvenSumPoly_def (n : ℕ) (lam : Fin n → ℤ) : soEvenSumPoly n lam =
    bialternantQuotient fun i ↦ chebyshevC (lam i + soEvenRho n i).natAbs := rfl

/-- `soEvenSumPoly n lam` is a symmetric polynomial. -/
theorem isSymmetric_soEvenSumPoly (n : ℕ) (lam : Fin n → ℤ) :
    (soEvenSumPoly n lam).IsSymmetric := isSymmetric_bialternantQuotient _

/-- Integral symmetric polynomial quotient for the `soEvenDiffMatrix` determinant. -/
noncomputable def soEvenDiffPoly (n : ℕ) (lam : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient fun i ↦ chebyshevS (lam i + soEvenRho n i).natAbs

theorem soEvenDiffPoly_def (n : ℕ) (lam : Fin n → ℤ) : soEvenDiffPoly n lam =
    bialternantQuotient fun i ↦ chebyshevS (lam i + soEvenRho n i).natAbs := rfl

/-- `soEvenDiffPoly n lam` is a symmetric polynomial. -/
theorem isSymmetric_soEvenDiffPoly (n : ℕ) (lam : Fin n → ℤ) :
    (soEvenDiffPoly n lam).IsSymmetric := isSymmetric_bialternantQuotient _

/-- Factorization of `(soEvenSumMatrix n (lam + ρ) x).det` via `soEvenSumPoly`. -/
theorem det_soEvenSumMatrix_eq_aeval_mul_prod (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    (soEvenSumMatrix n (lam + soEvenRho n) x).det =
      aeval (fun j ↦ (x j).val + ((x j)⁻¹).val) (soEvenSumPoly n lam) * ∏ i : Fin n, ∏ j ∈ Ioi i,
        (((x i).val + ((x i)⁻¹).val) - ((x j).val + ((x j)⁻¹).val)) := by
  rw [show soEvenSumMatrix n (lam + soEvenRho n) x = Matrix.of fun (i j : Fin n) ↦
      Polynomial.aeval ((x j).val + ((x j)⁻¹).val) (chebyshevC (lam i + soEvenRho n i).natAbs) by
        ext i j; rw [soEvenSumMatrix_apply, Pi.add_apply, Matrix.of_apply, aeval_chebyshevC_natAbs],
    soEvenSumPoly_def, det_aeval_bialternant_eq_mul_prod_sub]

/-- Factorization of `(soEvenDiffMatrix n (lam + ρ) x).det` via `soEvenDiffPoly`. -/
theorem det_soEvenDiffMatrix_eq_aeval_mul_prod (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    (soEvenDiffMatrix n (lam + soEvenRho n) x).det =
      ((∏ i : Fin n, (lam i + soEvenRho n i).sign : ℤ) : K) * (∏ j, ((x j).val - ((x j)⁻¹).val)) *
        aeval (fun j ↦ (x j).val + ((x j)⁻¹).val) (soEvenDiffPoly n lam) * ∏ i : Fin n,
          ∏ j ∈ Ioi i, (((x i).val + ((x i)⁻¹).val) - ((x j).val + ((x j)⁻¹).val)) := by
  rw [show soEvenDiffMatrix n (lam + soEvenRho n) x = Matrix.of fun i j ↦
      ((lam i + soEvenRho n i).sign : K) * ((x j).val - ((x j)⁻¹).val) * Polynomial.aeval
        ((x j).val + ((x j)⁻¹).val) (chebyshevS (lam i + soEvenRho n i).natAbs) by
      ext i j; simp only [soEvenDiffMatrix_apply, Pi.add_apply, Matrix.of_apply]
      rw [sub_inv_mul_aeval_chebyshevS_natAbs],
    det_scaled_aeval, Int.cast_prod, ← soEvenDiffPoly_def]

/-! ## Section 3: `Spin(2n)` Weyl Denominator, Numerator, and Polynomials -/

/-- The `Spin(2n)` Weyl denominator on the double-cover torus `u : Fin n → Kˣ` (`x = u²`). -/
def spinEvenWeylDenom (n : ℕ) (u : Fin n → Kˣ) : K := soEvenWeylDenom n fun j ↦ u j ^ 2

theorem spinEvenWeylDenom_def (n : ℕ) (u : Fin n → Kˣ) :
    spinEvenWeylDenom n u = soEvenWeylDenom n fun j ↦ u j ^ 2 := rfl

@[simp] theorem spinEvenWeylDenom_zero (u : Fin 0 → Kˣ) : spinEvenWeylDenom 0 u = 1 :=
  soEvenWeylDenom_zero _

/-- Product formula for the `Spin(2n)` Weyl denominator (`1 ≤ n`). -/
theorem spinEvenWeylDenom_eq_prod {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Kˣ) :
    spinEvenWeylDenom n u = 2 * ∏ i : Fin n, ∏ j ∈ Ioi i,
      (((u i ^ 2).val + ((u i ^ 2)⁻¹).val) - ((u j ^ 2).val + ((u j ^ 2)⁻¹).val)) :=
  soEvenWeylDenom_eq_prod hn fun j ↦ u j ^ 2

/-- Regular double-cover torus predicate for `Spin(2n)`: `u²` is `SO(2n)`-regular. -/
def IsSpinEvenRegularTorus (n : ℕ) (u : Fin n → Kˣ) : Prop :=
  IsSOEvenRegularTorus n fun j ↦ u j ^ 2

@[simp, grind =] theorem isSpinEvenRegularTorus_iff (n : ℕ) (u : Fin n → Kˣ) :
    IsSpinEvenRegularTorus n u ↔ IsSOEvenRegularTorus n fun j ↦ u j ^ 2 := Iff.rfl

/-- Over an integral domain `K` with `2 ≠ 0`, `spinEvenWeylDenom n u ≠ 0` iff `u` is regular. -/
theorem spinEvenWeylDenom_ne_zero_iff [IsDomain K] [NeZero (2 : K)] (n : ℕ) (u : Fin n → Kˣ) :
    spinEvenWeylDenom n u ≠ 0 ↔ IsSpinEvenRegularTorus n u :=
  soEvenWeylDenom_ne_zero_iff n fun j ↦ u j ^ 2

/-- The `Spin(2n)` Weyl numerator for doubled weights `L : Fin n → ℤ`. -/
def spinEvenWeylNum (n : ℕ) (L : Fin n → ℤ) (u : Fin n → Kˣ) : K :=
  (soEvenSumMatrix n (L + spinEvenDoubledRho n) u).det +
    (soEvenDiffMatrix n (L + spinEvenDoubledRho n) u).det

theorem spinEvenWeylNum_def (n : ℕ) (L : Fin n → ℤ) (u : Fin n → Kˣ) : spinEvenWeylNum n L u =
    (soEvenSumMatrix n (L + spinEvenDoubledRho n) u).det +
      (soEvenDiffMatrix n (L + spinEvenDoubledRho n) u).det := rfl

private theorem two_smul_zpow (v : Kˣ) (a : ℤ) :
    v ^ (2 * a) = (v ^ 2) ^ a ∧ v ^ (-(2 * a)) = (v ^ 2) ^ (-a) :=
  ⟨by rw [← zpow_natCast v 2, ← zpow_mul, Nat.cast_ofNat],
    by rw [← zpow_natCast v 2, ← zpow_mul, Nat.cast_ofNat]; congr 1; ring⟩

private theorem two_smul_exp {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) :
    (2 • lam) i + spinEvenDoubledRho n i = 2 * (lam i + soEvenRho n i) := by
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    spinEvenDoubledRho_eq_two_mul_soEvenRho]; ring

private theorem soEvenSumMatrix_two_smul (n : ℕ) (lam : Fin n → ℤ) (u : Fin n → Kˣ) :
    soEvenSumMatrix n (2 • lam + spinEvenDoubledRho n) u =
      soEvenSumMatrix n (lam + soEvenRho n) (fun j ↦ u j ^ 2) := by
  ext i j; simp only [soEvenSumMatrix_apply, Pi.add_apply, two_smul_exp,
    (two_smul_zpow (u j) _).1, (two_smul_zpow (u j) _).2]

private theorem soEvenDiffMatrix_two_smul (n : ℕ) (lam : Fin n → ℤ) (u : Fin n → Kˣ) :
    soEvenDiffMatrix n (2 • lam + spinEvenDoubledRho n) u =
      soEvenDiffMatrix n (lam + soEvenRho n) (fun j ↦ u j ^ 2) := by
  ext i j; simp only [soEvenDiffMatrix_apply, Pi.add_apply, two_smul_exp,
    (two_smul_zpow (u j) _).1, (two_smul_zpow (u j) _).2]

/-- On doubled vector weights `2 • lam`, `spinEvenWeylNum` reduces to `soEvenWeylNum` at `u²`. -/
theorem spinEvenWeylNum_two_smul (n : ℕ) (lam : Fin n → ℤ) (u : Fin n → Kˣ) :
    spinEvenWeylNum n (2 • lam) u = soEvenWeylNum n lam fun j ↦ u j ^ 2 := by
  rw [spinEvenWeylNum_def, soEvenWeylNum_def, soEvenSumMatrix_two_smul, soEvenDiffMatrix_two_smul]

/-- Integral symmetric polynomial quotient for the odd-parity `Spin(2n)` symmetric determinant. -/
noncomputable def spinEvenSumPoly (n : ℕ) (L : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient fun i ↦ chebyshevSpinPlus ((L i + spinEvenDoubledRho n i).natAbs / 2)

theorem spinEvenSumPoly_def (n : ℕ) (L : Fin n → ℤ) : spinEvenSumPoly n L =
    bialternantQuotient fun i ↦ chebyshevSpinPlus ((L i + spinEvenDoubledRho n i).natAbs / 2) := rfl

/-- `spinEvenSumPoly n L` is a symmetric polynomial. -/
theorem isSymmetric_spinEvenSumPoly (n : ℕ) (L : Fin n → ℤ) :
    (spinEvenSumPoly n L).IsSymmetric := isSymmetric_bialternantQuotient _

/-- Integral symmetric polynomial quotient for the odd-parity `Spin(2n)` skew determinant. -/
noncomputable def spinEvenDiffPoly (n : ℕ) (L : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient fun i ↦ chebyshevOdd ((L i + spinEvenDoubledRho n i).natAbs / 2)

theorem spinEvenDiffPoly_def (n : ℕ) (L : Fin n → ℤ) : spinEvenDiffPoly n L =
    bialternantQuotient fun i ↦ chebyshevOdd ((L i + spinEvenDoubledRho n i).natAbs / 2) := rfl

/-- `spinEvenDiffPoly n L` is a symmetric polynomial. -/
theorem isSymmetric_spinEvenDiffPoly (n : ℕ) (L : Fin n → ℤ) :
    (spinEvenDiffPoly n L).IsSymmetric := isSymmetric_bialternantQuotient _

private theorem odd_add_rho {n : ℕ} {L : Fin n → ℤ} (hodd : ∀ i, Odd (L i)) (i : Fin n) :
    Odd (L i + spinEvenDoubledRho n i) := by
  obtain ⟨k, hk⟩ := hodd i
  exact ⟨k + soEvenRho n i, by rw [hk, spinEvenDoubledRho_eq_two_mul_soEvenRho]; ring⟩

private theorem even_eq_two_smul {n : ℕ} {L : Fin n → ℤ} (heven : ∀ i, Even (L i)) :
    L = 2 • (fun i : Fin n ↦ L i / 2) := by
  funext i; obtain ⟨k, hk⟩ := heven i
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; omega

private theorem isSOEvenDominantWeight_div_two {n : ℕ} {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) (heven : ∀ i, Even (L i)) :
    IsSOEvenDominantWeight n (fun i ↦ L i / 2) := fun i j hij ↦ by
  have h := hL.1 i j hij; rw [even_eq_two_smul heven] at h
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℤ) ≤ 2)] at h; dsimp only; omega

/-- Factorization of `(soEvenSumMatrix n (L + 2ρ) u).det` for all-odd doubled weights `L`. -/
theorem det_soEvenSumMatrix_spin_eq_aeval_mul_prod {n : ℕ} {L : Fin n → ℤ}
    (hodd : ∀ i, Odd (L i)) (u : Fin n → Kˣ) :
    (soEvenSumMatrix n (L + spinEvenDoubledRho n) u).det = (∏ j, ((u j).val + ((u j)⁻¹).val)) *
      aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenSumPoly n L) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((u i ^ 2).val + ((u i ^ 2)⁻¹).val) - ((u j ^ 2).val + ((u j ^ 2)⁻¹).val)) := by
  rw [show soEvenSumMatrix n (L + spinEvenDoubledRho n) u = Matrix.of fun i j ↦
      (1 : K) * ((u j).val + ((u j)⁻¹).val) * Polynomial.aeval ((u j ^ 2).val + ((u j ^ 2)⁻¹).val)
        (chebyshevSpinPlus ((L i + spinEvenDoubledRho n i).natAbs / 2)) by
      ext i j; simp only [soEvenSumMatrix_apply, Pi.add_apply, Matrix.of_apply, one_mul]
      rw [sq_add_inv_sq_eq, add_inv_mul_aeval_chebyshevSpinPlus,
        show 2 * ((L i + spinEvenDoubledRho n i).natAbs / 2) + 1 =
          (L i + spinEvenDoubledRho n i).natAbs by obtain ⟨k, hk⟩ := odd_add_rho hodd i; omega,
        zpow_natAbs_add],
    det_scaled_aeval, prod_const_one, one_mul, ← spinEvenSumPoly_def]

/-- Factorization of `(soEvenDiffMatrix n (L + 2ρ) u).det` for all-odd doubled weights `L`. -/
theorem det_soEvenDiffMatrix_spin_eq_aeval_mul_prod {n : ℕ} {L : Fin n → ℤ}
    (hodd : ∀ i, Odd (L i)) (u : Fin n → Kˣ) :
    (soEvenDiffMatrix n (L + spinEvenDoubledRho n) u).det =
      ((∏ i : Fin n, (L i + spinEvenDoubledRho n i).sign : ℤ) : K) *
        (∏ j, ((u j).val - ((u j)⁻¹).val)) * aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val)
          (spinEvenDiffPoly n L) * ∏ i : Fin n, ∏ j ∈ Ioi i,
            (((u i ^ 2).val + ((u i ^ 2)⁻¹).val) - ((u j ^ 2).val + ((u j ^ 2)⁻¹).val)) := by
  rw [show soEvenDiffMatrix n (L + spinEvenDoubledRho n) u = Matrix.of fun i j ↦
      ((L i + spinEvenDoubledRho n i).sign : K) * ((u j).val - ((u j)⁻¹).val) * Polynomial.aeval
        ((u j ^ 2).val + ((u j ^ 2)⁻¹).val)
          (chebyshevOdd ((L i + spinEvenDoubledRho n i).natAbs / 2))
      by ext i j; simp only [soEvenDiffMatrix_apply, Pi.add_apply, Matrix.of_apply]
         rw [sq_add_inv_sq_eq, mul_assoc, sub_inv_mul_aeval_chebyshevOdd,
           show 2 * ((L i + spinEvenDoubledRho n i).natAbs / 2) + 1 =
             (L i + spinEvenDoubledRho n i).natAbs by obtain ⟨k, hk⟩ := odd_add_rho hodd i; omega,
           zpow_natAbs_sub],
    det_scaled_aeval, Int.cast_prod, ← spinEvenDiffPoly_def]
end LaurentMatrices

/-! ## Section 4: Division-Free `SO(2n)` and `Spin(2n)` Weyl Characters -/

section Characters
/-- Division-free polynomial Weyl character for `SO(2n)` (`Dₙ`) over a field `K`. -/
noncomputable def soEvenCharacter {K : Type*} [Field K] (n : ℕ) (lam : Fin n → ℤ)
    (x : Fin n → Kˣ) : K := (1 / 2 : K) * (aeval (fun j ↦ (x j).val + ((x j)⁻¹).val)
    (soEvenSumPoly n lam) + ((∏ i : Fin n, (lam i + soEvenRho n i).sign : ℤ) : K) *
      (∏ j : Fin n, ((x j).val - ((x j)⁻¹).val)) *
      aeval (fun j ↦ (x j).val + ((x j)⁻¹).val) (soEvenDiffPoly n lam))

theorem soEvenCharacter_def {K : Type*} [Field K] (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    soEvenCharacter n lam x = (1 / 2 : K) * (aeval (fun j ↦ (x j).val + ((x j)⁻¹).val)
      (soEvenSumPoly n lam) + ((∏ i : Fin n, (lam i + soEvenRho n i).sign : ℤ) : K) *
        (∏ j : Fin n, ((x j).val - ((x j)⁻¹).val)) *
        aeval (fun j ↦ (x j).val + ((x j)⁻¹).val) (soEvenDiffPoly n lam)) := rfl

/-- Outer-automorphism equivariance: negating `λₙ₋₁` equals inverting any torus coordinate `x k`. -/
theorem soEvenCharacter_neg_last {K : Type*} [Field K] {n : ℕ} (lam : Fin (n + 1) → ℤ)
    (x : Fin (n + 1) → Kˣ) (k : Fin (n + 1)) :
    soEvenCharacter (n + 1) (Function.update lam (Fin.last n) (-lam (Fin.last n))) x =
      soEvenCharacter (n + 1) lam (Function.update x k (x k)⁻¹) := by
  classical
  have hy : (fun j : Fin (n + 1) ↦ (Function.update x k (x k)⁻¹ j).val +
      ((Function.update x k (x k)⁻¹ j)⁻¹).val) = fun j ↦ (x j).val + ((x j)⁻¹).val := by
    funext j; by_cases hj : j = k <;> simp_all [add_comm]
  have habs (i : Fin (n + 1)) : (Function.update lam (Fin.last n) (-lam (Fin.last n)) i +
      soEvenRho (n + 1) i).natAbs = (lam i + soEvenRho (n + 1) i).natAbs := by
    by_cases hi : i = Fin.last n <;> simp_all
  have hsign := prod_neg_at (fun i ↦ (Function.update lam (Fin.last n) (-lam (Fin.last n)) i +
      soEvenRho (n + 1) i).sign) (fun i ↦ (lam i + soEvenRho (n + 1) i).sign) (Fin.last n)
    (fun i hi ↦ by simp [Function.update_of_ne hi]) (by simp [Int.sign_neg])
  have hprod := prod_neg_at (fun j ↦ (Function.update x k (x k)⁻¹ j).val -
      ((Function.update x k (x k)⁻¹ j)⁻¹).val) (fun j ↦ (x j).val - ((x j)⁻¹).val) k
    (fun j hj ↦ by simp [Function.update_of_ne hj]) (by simp)
  rw [soEvenCharacter_def, soEvenCharacter_def, hy, hsign, hprod, Int.cast_neg]
  simp only [soEvenSumPoly_def, soEvenDiffPoly_def, habs]; ring

/-- Division-free Weyl character for `Spin(2n)` on the double-cover torus `u : Fin n → Kˣ`. -/
noncomputable def spinEvenCharacter {K : Type*} [Field K] (n : ℕ) (L : Fin n → ℤ)
    (u : Fin n → Kˣ) : K := by
  classical
  exact if ∀ i : Fin n, Even (L i) then soEvenCharacter n (fun i ↦ L i / 2) (fun j ↦ u j ^ 2)
  else (1 / 2 : K) * ((∏ j : Fin n, ((u j).val + ((u j)⁻¹).val)) *
      aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenSumPoly n L) +
    ((∏ i : Fin n, (L i + spinEvenDoubledRho n i).sign : ℤ) : K) *
      (∏ j : Fin n, ((u j).val - ((u j)⁻¹).val)) *
      aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenDiffPoly n L))

/-- `spinEvenCharacter` on all-even doubled weights reduces to `soEvenCharacter` at `u²`. -/
theorem spinEvenCharacter_of_even {K : Type*} [Field K] {n : ℕ} {L : Fin n → ℤ}
    (heven : ∀ i : Fin n, Even (L i)) (u : Fin n → Kˣ) :
    spinEvenCharacter n L u = soEvenCharacter n (fun i ↦ L i / 2) (fun j ↦ u j ^ 2) := by
  classical simp [spinEvenCharacter, heven]

/-- `spinEvenCharacter` on doubled vector weights `2 • lam` equals `soEvenCharacter n lam (u²)`. -/
theorem spinEvenCharacter_two_smul {K : Type*} [Field K] (n : ℕ) (lam : Fin n → ℤ)
    (u : Fin n → Kˣ) :
    spinEvenCharacter n (2 • lam) u = soEvenCharacter n lam (fun j ↦ u j ^ 2) := by
  rw [spinEvenCharacter_of_even fun i ↦ ⟨lam i, by
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; ring⟩]
  congr 1; funext i; simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; omega

/-- `spinEvenCharacter` on all-odd doubled weights (`1 ≤ n`). -/
theorem spinEvenCharacter_of_odd {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hodd : ∀ i : Fin n, Odd (L i)) (u : Fin n → Kˣ) :
    spinEvenCharacter n L u = (1 / 2 : K) * ((∏ j : Fin n, ((u j).val + ((u j)⁻¹).val)) *
        aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenSumPoly n L) +
      ((∏ i : Fin n, (L i + spinEvenDoubledRho n i).sign : ℤ) : K) *
        (∏ j : Fin n, ((u j).val - ((u j)⁻¹).val)) *
        aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenDiffPoly n L)) := by
  classical have hnot : ¬ ∀ i : Fin n, Even (L i) := fun h ↦
    (Int.not_even_iff_odd.mpr (hodd ⟨0, hn⟩)) (h ⟨0, hn⟩)
  simp [spinEvenCharacter, hnot]

section FieldChar
variable {K : Type*} [Field K] [NeZero (2 : K)]

@[simp] theorem soEvenCharacter_zero (lam : Fin 0 → ℤ) (x : Fin 0 → Kˣ) :
    soEvenCharacter 0 lam x = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h0 (f : Fin 0 → Polynomial ℤ) : bialternantQuotient f = 1 :=
    (eq_bialternantQuotient_of_mul_alternant_eq f
      (by rw [alternant_staircase_eq_prod_sub, bialternantMatrix_def]; simp)).symm
  rw [soEvenCharacter_def, soEvenSumPoly_def, soEvenDiffPoly_def, h0, h0]; simp; field_simp; ring

@[simp] theorem soEvenCharacter_trivial (n : ℕ) (x : Fin n → Kˣ) :
    soEvenCharacter n 0 x = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  cases n with
  | zero => exact soEvenCharacter_zero 0 x
  | succ m =>
    have hsum : soEvenSumPoly (m + 1) 0 = (2 : MvPolynomial (Fin (m + 1)) ℤ) := by
      rw [soEvenSumPoly_def]; convert bialternantQuotient_chebyshevC_staircase (Nat.succ_pos m)
        using 2; ext i; rw [show ((0 : Fin (m + 1) → ℤ) i + soEvenRho (m + 1) i).natAbs =
          m + 1 - 1 - (i : ℕ) by simp; omega]
    have hsign : (∏ i : Fin (m + 1), ((0 : Fin (m + 1) → ℤ) i + soEvenRho (m + 1) i).sign) = 0 :=
      prod_eq_zero (mem_univ (Fin.last m)) (by simp)
    rw [soEvenCharacter_def, hsum, hsign]; simp; field_simp

/-- Symmetric half of the `SO(2n)` character formula (`1 ≤ n`). -/
theorem soEvenSum_mul_denom {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    (1 / 2 : K) * aeval (fun j ↦ (x j).val + ((x j)⁻¹).val) (soEvenSumPoly n lam) *
      soEvenWeylDenom n x = (soEvenSumMatrix n (lam + soEvenRho n) x).det := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [det_soEvenSumMatrix_eq_aeval_mul_prod, soEvenWeylDenom_eq_prod hn]; field_simp

/-- Skew half of the `SO(2n)` character formula (`1 ≤ n`). -/
theorem soEvenDiff_mul_denom {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    (1 / 2 : K) * ((∏ i : Fin n, (lam i + soEvenRho n i).sign : ℤ) : K) *
      (∏ j : Fin n, ((x j).val - ((x j)⁻¹).val)) * aeval (fun j ↦ (x j).val + ((x j)⁻¹).val)
        (soEvenDiffPoly n lam) * soEvenWeylDenom n x =
      (soEvenDiffMatrix n (lam + soEvenRho n) x).det := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [det_soEvenDiffMatrix_eq_aeval_mul_prod, soEvenWeylDenom_eq_prod hn]; field_simp

/-- **Division-free Weyl character formula for `SO(2n)`** (`1 ≤ n`, arbitrary `lam : Fin n → ℤ`). -/
theorem soEvenCharacter_mul_soEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ)
    (x : Fin n → Kˣ) : soEvenCharacter n lam x * soEvenWeylDenom n x = soEvenWeylNum n lam x := by
  rw [soEvenCharacter_def, soEvenWeylNum_def, ← soEvenSum_mul_denom hn lam x,
    ← soEvenDiff_mul_denom hn lam x]; ring

/-- Quotient form of the `SO(2n)` Weyl character formula when `soEvenWeylDenom n x ≠ 0`. -/
theorem soEvenCharacter_eq_div_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ)
    {x : Fin n → Kˣ} (hden : soEvenWeylDenom n x ≠ 0) :
    soEvenCharacter n lam x = soEvenWeylNum n lam x / soEvenWeylDenom n x :=
  eq_div_of_mul_eq hden (soEvenCharacter_mul_soEvenWeylDenom hn lam x)

/-- Quotient form of the `SO(2n)` Weyl character formula on regular torus elements. -/
theorem soEvenCharacter_eq_div {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ)
    {x : Fin n → Kˣ} (hx : IsSOEvenRegularTorus n x) :
    soEvenCharacter n lam x = soEvenWeylNum n lam x / soEvenWeylDenom n x :=
  soEvenCharacter_eq_div_of_ne_zero hn lam ((soEvenWeylDenom_ne_zero_iff n x).mpr hx)

@[simp] theorem spinEvenCharacter_zero (L : Fin 0 → ℤ) (u : Fin 0 → Kˣ) :
    spinEvenCharacter 0 L u = 1 := by
  rw [spinEvenCharacter_of_even (fun i ↦ i.elim0), soEvenCharacter_zero]

@[simp] theorem spinEvenCharacter_trivial (n : ℕ) (u : Fin n → Kˣ) :
    spinEvenCharacter n 0 u = 1 := by simpa using spinEvenCharacter_two_smul (K := K) n 0 u

/-- Symmetric half of the odd-parity `Spin(2n)` character formula (`1 ≤ n`). -/
theorem spinEvenSum_mul_denom {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hodd : ∀ i, Odd (L i)) (u : Fin n → Kˣ) :
    (1 / 2 : K) * (∏ j : Fin n, ((u j).val + ((u j)⁻¹).val)) *
      aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenSumPoly n L) *
      spinEvenWeylDenom n u = (soEvenSumMatrix n (L + spinEvenDoubledRho n) u).det := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [det_soEvenSumMatrix_spin_eq_aeval_mul_prod hodd, spinEvenWeylDenom_eq_prod hn]; field_simp

/-- Skew half of the odd-parity `Spin(2n)` character formula (`1 ≤ n`). -/
theorem spinEvenDiff_mul_denom {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hodd : ∀ i, Odd (L i)) (u : Fin n → Kˣ) :
    (1 / 2 : K) * ((∏ i : Fin n, (L i + spinEvenDoubledRho n i).sign : ℤ) : K) *
      (∏ j : Fin n, ((u j).val - ((u j)⁻¹).val)) *
      aeval (fun j ↦ (u j ^ 2).val + ((u j ^ 2)⁻¹).val) (spinEvenDiffPoly n L) *
      spinEvenWeylDenom n u = (soEvenDiffMatrix n (L + spinEvenDoubledRho n) u).det := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [det_soEvenDiffMatrix_spin_eq_aeval_mul_prod hodd, spinEvenWeylDenom_eq_prod hn]; field_simp

/-- **Division-free `Spin(2n)` Weyl character formula** for uniform-parity doubled weights. -/
theorem spinEvenCharacter_mul_spinEvenWeylDenom_of_parity {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hpar : ∀ i j : Fin n, L i % 2 = L j % 2) (u : Fin n → Kˣ) :
    spinEvenCharacter n L u * spinEvenWeylDenom n u = spinEvenWeylNum n L u := by
  rcases Int.even_or_odd (L ⟨0, hn⟩) with h0 | h0
  · have heven : ∀ i, Even (L i) := fun i ↦
      Int.even_iff.mpr ((hpar i ⟨0, hn⟩).trans (Int.even_iff.mp h0))
    rw [even_eq_two_smul heven, spinEvenCharacter_two_smul, spinEvenWeylDenom_def,
      spinEvenWeylNum_two_smul, soEvenCharacter_mul_soEvenWeylDenom hn]
  · have hodd : ∀ i, Odd (L i) := fun i ↦
      Int.odd_iff.mpr ((hpar i ⟨0, hn⟩).trans (Int.odd_iff.mp h0))
    rw [spinEvenCharacter_of_odd hn hodd, spinEvenWeylNum_def,
      ← spinEvenSum_mul_denom hn hodd u, ← spinEvenDiff_mul_denom hn hodd u]; ring

/-- **Division-free `Spin(2n)` Weyl character formula** on dominant doubled weights (`1 ≤ n`). -/
theorem spinEvenCharacter_mul_spinEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) (u : Fin n → Kˣ) :
    spinEvenCharacter n L u * spinEvenWeylDenom n u = spinEvenWeylNum n L u :=
  spinEvenCharacter_mul_spinEvenWeylDenom_of_parity hn hL.2 u

/-- Quotient form of the `Spin(2n)` Weyl character formula when `spinEvenWeylDenom n u ≠ 0`. -/
theorem spinEvenCharacter_eq_div_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) {u : Fin n → Kˣ} (hden : spinEvenWeylDenom n u ≠ 0) :
    spinEvenCharacter n L u = spinEvenWeylNum n L u / spinEvenWeylDenom n u :=
  eq_div_of_mul_eq hden (spinEvenCharacter_mul_spinEvenWeylDenom hn hL u)

/-- Quotient form of the `Spin(2n)` Weyl character formula on regular torus elements. -/
theorem spinEvenCharacter_eq_div {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) {u : Fin n → Kˣ} (hu : IsSpinEvenRegularTorus n u) :
    spinEvenCharacter n L u = spinEvenWeylNum n L u / spinEvenWeylDenom n u :=
  spinEvenCharacter_eq_div_of_ne_zero hn hL ((spinEvenWeylDenom_ne_zero_iff n u).mpr hu)
end FieldChar

/-! ## Section 5: `q`-Specialization Transpose Engine and Identity Evaluations -/

private theorem tendsto_q_zpow_add_neg (e : ℤ) :
    Tendsto (fun q : ℝ ↦ q ^ e + q ^ (-e)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (2 : ℝ)) := by
  have ht (m : ℤ) : Tendsto (fun q : ℝ ↦ q ^ m) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    simpa using (continuousAt_zpow₀ (1 : ℝ) m (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using (ht e).add (ht (-e))

private theorem real_zpow_add_neg_sub_pos {q : ℝ} (hq : 1 < q) {a b : ℤ}
    (hb0 : 0 ≤ b) (hba : b < a) : 0 < (q ^ a + q ^ (-a)) - (q ^ b + q ^ (-b)) := by
  have hq0 : q ≠ 0 := by linarith
  have h1 : q ^ a * q ^ (-(a + b)) = q ^ (-b) := by rw [← zpow_add₀ hq0]; congr 1; omega
  have h2 : q ^ b * q ^ (-(a + b)) = q ^ (-a) := by rw [← zpow_add₀ hq0]; congr 1; omega
  rw [show (q ^ a + q ^ (-a)) - (q ^ b + q ^ (-b)) = (q ^ a - q ^ b) * (1 - q ^ (-(a + b))) by
    rw [mul_sub, sub_mul, mul_one, sub_mul, mul_one, h1, h2]; ring]
  exact mul_pos (sub_pos.mpr (zpow_lt_zpow_right₀ hq hba))
    (sub_pos.mpr (by rw [zpow_neg, inv_lt_one_iff₀]; exact Or.inr (one_lt_zpow₀ hq (by omega))))

private theorem tendsto_laurent_sub_two_div_sq (m : ℤ) :
    Tendsto (fun q : ℝ ↦ (q ^ m + q ^ (-m) - 2) / (q - 1) ^ 2)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((m : ℝ) ^ 2)) := by
  let k : ℕ := m.natAbs
  have h1 : Tendsto (fun q : ℝ ↦ (q ^ k)⁻¹) (nhdsWithin 1 (Set.Ioi 1)) (nhds ((1 : ℝ) ^ k)⁻¹) :=
    ((continuous_id.pow k).tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds).inv₀ (by simp)
  have h2 : Tendsto (fun q : ℝ ↦ ∑ i ∈ range k, q ^ i) (nhdsWithin 1 (Set.Ioi 1)) (nhds (k : ℝ)) :=
    by simpa using tendsto_finsetSum (range k) fun i _ ↦
      (continuous_id.pow i).tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds
  refine (show Tendsto (fun q : ℝ ↦ (q ^ k)⁻¹ * (∑ i ∈ range k, q ^ i) ^ 2) _ (nhds ((m : ℝ) ^ 2))
    by have : ((k : ℝ) ^ 2) = (m : ℝ) ^ 2 := by exact_mod_cast Int.natAbs_sq m
       simpa [this] using h1.mul (h2.pow 2)).congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)
  dsimp only; have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k (by have : (1 : ℝ) < q := hq; linarith)
  have hqm : q ^ m + q ^ (-m) = q ^ k + (q ^ k)⁻¹ := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h, zpow_natCast, zpow_neg, zpow_natCast]
    · conv_lhs => rw [add_comm, show -m = (k : ℤ) by dsimp [k]; omega,
        show m = -(k : ℤ) by dsimp [k]; omega, zpow_natCast, zpow_neg, zpow_natCast]
  rw [hqm, show q ^ k + (q ^ k)⁻¹ - 2 = (q ^ k)⁻¹ * (q ^ k - 1) ^ 2 by field_simp; ring,
    ← geom_sum_mul q k]; field_simp

private theorem tendsto_laurent_ratio (a b c d : ℤ) (hcd : (c : ℝ) ^ 2 - (d : ℝ) ^ 2 ≠ 0) :
    Tendsto (fun q : ℝ ↦ ((q ^ a + q ^ (-a)) - (q ^ b + q ^ (-b))) /
      ((q ^ c + q ^ (-c)) - (q ^ d + q ^ (-d)))) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) / ((c : ℝ) ^ 2 - (d : ℝ) ^ 2))) := by
  refine (((tendsto_laurent_sub_two_div_sq a).sub (tendsto_laurent_sub_two_div_sq b)).div
    ((tendsto_laurent_sub_two_div_sq c).sub (tendsto_laurent_sub_two_div_sq d)) hcd).congr'
    (eventually_nhdsWithin_of_forall fun q hq ↦ ?_); simp only [Pi.div_apply]
  rw [← sub_div, ← sub_div, div_div_div_cancel_right₀
    (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hq)))]; ring_nf

private theorem det_soEvenSumMatrix_q_transpose {K : Type*} [CommRing K] (n : ℕ)
    (e e' : Fin n → ℤ) (u : Kˣ) : (soEvenSumMatrix n e (fun j ↦ u ^ e' j)).det =
      (soEvenSumMatrix n e' (fun i ↦ u ^ e i)).det := by
  rw [← Matrix.det_transpose]; congr 1; ext i j
  simp only [Matrix.transpose_apply, soEvenSumMatrix_apply, ← zpow_mul]
  congr 2 <;> congr 1 <;> ring

private theorem unit_q_pow_add {q : ℝ} (hq0 : q ≠ 0) (m : ℤ) :
    (Units.mk0 q hq0 ^ m).val + ((Units.mk0 q hq0 ^ m)⁻¹).val = q ^ m + q ^ (-m) := by
  simp [← zpow_neg, Units.val_zpow_eq_zpow_val]

private theorem q_unit_denom_eq {n : ℕ} (hn : 1 ≤ n) (e : Fin n → ℤ) {q : ℝ} (hq0 : q ≠ 0) :
    (soEvenSumMatrix n (soEvenRho n) (fun i ↦ Units.mk0 q hq0 ^ e i)).det =
      2 * ∏ i : Fin n, ∏ j ∈ Ioi i, ((q ^ e i + q ^ (-e i)) - (q ^ e j + q ^ (-e j))) := by
  simpa [soEvenWeylDenom_def, unit_q_pow_add hq0] using
    soEvenWeylDenom_eq_prod hn (fun i ↦ Units.mk0 q hq0 ^ e i)

private theorem q_transpose_eval_two {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (numExp denomExp : Fin n → ℤ) (hanti : StrictAnti denomExp) (hnn : ∀ i, 0 ≤ denomExp i)
    (c : ℝ → ℝ) (C : ℝ) (hc : Tendsto c (nhdsWithin 1 (Set.Ioi 1)) (nhds C))
    (hid : ∀ q : ℝ, 1 < q → c q * aeval (fun j ↦ q ^ denomExp j + q ^ (-denomExp j)) p *
        (∏ i : Fin n, ∏ j ∈ Ioi i, ((q ^ denomExp i + q ^ (-denomExp i)) -
          (q ^ denomExp j + q ^ (-denomExp j)))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((q ^ numExp i + q ^ (-numExp i)) -
        (q ^ numExp j + q ^ (-numExp j)))) :
    C * ((eval (fun _ ↦ (2 : ℤ)) p : ℤ) : ℝ) = ∏ i : Fin n, ∏ j ∈ Ioi i,
      (((numExp i : ℝ) ^ 2 - (numExp j : ℝ) ^ 2) /
        ((denomExp i : ℝ) ^ 2 - (denomExp j : ℝ) ^ 2)) := by
  have hlhs : Tendsto (fun q : ℝ ↦ c q * aeval (fun j ↦ q ^ denomExp j + q ^ (-denomExp j)) p)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (C * ((eval (fun _ ↦ (2 : ℤ)) p : ℤ) : ℝ))) := by
    rw [← aeval_const_two_eq_intCast (R := ℝ) p]
    exact hc.mul (((continuous_aeval_int p).tendsto _).comp
      (tendsto_pi_nhds.mpr fun j ↦ tendsto_q_zpow_add_neg (denomExp j)))
  have hrhs := tendsto_finsetProd (univ : Finset (Fin n)) fun i _ ↦
    tendsto_finsetProd (Ioi i) fun j hj ↦
      tendsto_laurent_ratio (numExp i) (numExp j) (denomExp i) (denomExp j) (by
        have : (denomExp j : ℝ) < (denomExp i : ℝ) := by exact_mod_cast hanti (mem_Ioi.mp hj)
        have : (0 : ℝ) ≤ (denomExp j : ℝ) := by exact_mod_cast hnn j
        nlinarith)
  refine tendsto_nhds_unique hlhs (hrhs.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_))
  have hden_ne : (∏ i : Fin n, ∏ j ∈ Ioi i, ((q ^ denomExp i + q ^ (-denomExp i)) -
      (q ^ denomExp j + q ^ (-denomExp j)))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
      (real_zpow_add_neg_sub_pos hq (hnn j) (hanti (mem_Ioi.mp hj))).ne'
  dsimp only; simp only [prod_div_distrib]; exact (div_eq_iff hden_ne).mpr (hid q hq).symm

/-- Exact integer evaluation of `soEvenSumPoly` at `(2, …, 2)` (`1 ≤ n`). -/
theorem eval_two_soEvenSumPoly_eq_two_mul_soEvenWeylDim {n : ℕ} (hn : 1 ≤ n)
    {lam : Fin n → ℤ} (hlam : IsSOEvenDominantWeight n lam) :
    eval (fun _ ↦ (2 : ℤ)) (soEvenSumPoly n lam) = 2 * (soEvenWeylDim n lam : ℤ) := by
  suffices hreal : ((eval (fun _ ↦ (2 : ℤ)) (soEvenSumPoly n lam) : ℤ) : ℝ) =
      2 * (soEvenWeylDim n lam : ℝ) by exact_mod_cast hreal
  have hq := q_transpose_eval_two (soEvenSumPoly n lam) (lam + soEvenRho n) (soEvenRho n)
    (strictAnti_soEvenRho n) (soEvenRho_nonneg n) (fun _ ↦ (1 / 2 : ℝ)) (1 / 2)
    tendsto_const_nhds fun q hq ↦ by
      have hq0 : q ≠ 0 := by linarith
      have hdet := det_soEvenSumMatrix_eq_aeval_mul_prod n lam
        (fun j ↦ Units.mk0 q hq0 ^ soEvenRho n j)
      simp_rw [unit_q_pow_add hq0] at hdet
      have htr := det_soEvenSumMatrix_q_transpose n (lam + soEvenRho n) (soEvenRho n)
        (Units.mk0 q hq0)
      rw [hdet, q_unit_denom_eq hn (lam + soEvenRho n) hq0] at htr; linarith
  simp only [Pi.add_apply, Int.cast_add] at hq
  rw [← soEvenWeylDim_eq_prod_div (K := ℝ) hlam] at hq; linarith

/-- At the identity `1`, `soEvenCharacter n lam 1 = (soEvenWeylDim n lam : K)`. -/
theorem soEvenCharacter_one {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {lam : Fin n → ℤ} (hlam : IsSOEvenDominantWeight n lam) :
    soEvenCharacter n lam (1 : Fin n → Kˣ) = (soEvenWeylDim n lam : K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  cases n with
  | zero => simp
  | succ m =>
    rw [soEvenCharacter_def]; simp only [Pi.one_apply, inv_one, Units.val_one,
      show (1 : K) + 1 = 2 by ring, show (1 : K) - 1 = 0 by ring, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul,
      add_zero, aeval_const_two_eq_intCast,
      eval_two_soEvenSumPoly_eq_two_mul_soEvenWeylDim (Nat.succ_pos m) hlam,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; field_simp

/-- Exact integer evaluation of `spinEvenSumPoly` at `(2, …, 2)` (`1 ≤ n`, odd-parity `L`). -/
theorem two_pow_mul_eval_two_spinEvenSumPoly {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) (hodd : ∀ i, Odd (L i)) :
    2 ^ (n - 1) * eval (fun _ ↦ (2 : ℤ)) (spinEvenSumPoly n L) = (spinEvenWeylDim n L : ℤ) := by
  suffices hreal : ((2 : ℝ) ^ (n - 1)) * ((eval (fun _ ↦ (2 : ℤ)) (spinEvenSumPoly n L) : ℤ) : ℝ) =
      (spinEvenWeylDim n L : ℝ) by exact_mod_cast hreal
  have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one, pow_succ]; ring
  have hp : Tendsto (fun q : ℝ ↦ ∏ j : Fin n, (q ^ soEvenRho n j + q ^ (-soEvenRho n j)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((2 : ℝ) ^ n)) := by
    simpa using tendsto_finsetProd (univ : Finset (Fin n)) fun j _ ↦
      tendsto_q_zpow_add_neg (soEvenRho n j)
  have hq := q_transpose_eval_two (spinEvenSumPoly n L) (L + spinEvenDoubledRho n)
    (spinEvenDoubledRho n) (strictAnti_spinEvenDoubledRho n) (spinEvenDoubledRho_nonneg n) _
    ((2 : ℝ) ^ (n - 1)) (hpow ▸ tendsto_const_nhds.mul hp) fun q hq ↦ by
      have hq0 : q ≠ 0 := by linarith
      have hsq (j : Fin n) : (Units.mk0 q hq0 ^ soEvenRho n j) ^ 2 =
          Units.mk0 q hq0 ^ spinEvenDoubledRho n j := by
        rw [spinEvenDoubledRho_eq_two_mul_soEvenRho, ← zpow_natCast _ 2, ← zpow_mul, mul_comm]; rfl
      have hdet := det_soEvenSumMatrix_spin_eq_aeval_mul_prod hodd
        (fun j ↦ Units.mk0 q hq0 ^ soEvenRho n j)
      simp_rw [hsq, unit_q_pow_add hq0] at hdet
      have htr := det_soEvenSumMatrix_q_transpose n (L + spinEvenDoubledRho n) (soEvenRho n)
        (Units.mk0 q hq0)
      rw [hdet, q_unit_denom_eq hn (L + spinEvenDoubledRho n) hq0] at htr; linarith
  simp only [Pi.add_apply, Int.cast_add] at hq
  rw [← spinEvenWeylDim_eq_prod_div (K := ℝ) hL] at hq; exact hq

/-- At the identity `1`, `spinEvenCharacter n L 1 = (spinEvenWeylDim n L : K)`. -/
theorem spinEvenCharacter_one {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {L : Fin n → ℤ} (hL : IsSpinEvenDominantWeight n L) :
    spinEvenCharacter n L (1 : Fin n → Kˣ) = (spinEvenWeylDim n L : K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rcases hL.even_or_odd with heven | hodd
  · have hlam := isSOEvenDominantWeight_div_two hL heven
    rw [even_eq_two_smul heven, spinEvenCharacter_two_smul,
      show (fun j : Fin n ↦ ((1 : Fin n → Kˣ) j) ^ 2) = 1 by funext j; simp,
      soEvenCharacter_one hlam, spinEvenWeylDim_two_mul_eq_soEvenWeylDim hlam]
  · cases n with
    | zero => simp
    | succ k =>
      rw [spinEvenCharacter_of_odd (Nat.succ_pos k) hodd]; simp only [Pi.one_apply, one_pow,
        inv_one, Units.val_one, show (1 : K) + 1 = 2 by ring, show (1 : K) - 1 = 0 by ring,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (Nat.succ_ne_zero k),
        mul_zero, zero_mul, add_zero, aeval_const_two_eq_intCast]
      have hi := two_pow_mul_eval_two_spinEvenSumPoly (Nat.succ_pos k) hL hodd
      rw [Nat.succ_sub_one] at hi
      have hcast : (2 : K) ^ k * ((eval (fun _ ↦ (2 : ℤ)) (spinEvenSumPoly (k + 1) L) : ℤ) : K) =
          (spinEvenWeylDim (k + 1) L : K) := by
        simpa [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using congrArg (Int.cast (R := K)) hi
      rw [pow_succ, ← hcast]; field_simp
end Characters

/-! ## Section 6: Complex Continuity and Limit Theorems -/

section ComplexLimits
variable {ι : Type*} {F : Filter ι}
private theorem tendsto_add_inv {g : ι → ℂˣ} {z₀ : ℂˣ} (hg : Tendsto (fun a ↦ (g a).val) F
    (nhds z₀.val)) : Tendsto (fun a ↦ (g a).val + ((g a)⁻¹).val) F (nhds (z₀.val + (z₀⁻¹).val)) :=
  hg.add (by simpa [Units.val_inv_eq_inv_val] using hg.inv₀ z₀.ne_zero)

private theorem tendsto_sub_inv {g : ι → ℂˣ} {z₀ : ℂˣ} (hg : Tendsto (fun a ↦ (g a).val) F
    (nhds z₀.val)) : Tendsto (fun a ↦ (g a).val - ((g a)⁻¹).val) F (nhds (z₀.val - (z₀⁻¹).val)) :=
  hg.sub (by simpa [Units.val_inv_eq_inv_val] using hg.inv₀ z₀.ne_zero)

private theorem tendsto_sq_units {g : ι → ℂˣ} {z₀ : ℂˣ} (hg : Tendsto (fun a ↦ (g a).val) F
    (nhds z₀.val)) : Tendsto (fun a ↦ (g a ^ 2).val) F (nhds (z₀ ^ 2).val) := by
  simpa [Units.val_pow_eq_pow_val] using hg.pow 2

private theorem tendsto_add_inv_one {g : ι → ℂˣ} (hg : Tendsto (fun a ↦ (g a).val) F (nhds 1)) :
    Tendsto (fun a ↦ (g a).val + ((g a)⁻¹).val) F (nhds 2) := by
  simpa only [Units.val_one, inv_one, show (1 : ℂ) + 1 = 2 by norm_num] using
    tendsto_add_inv (z₀ := (1 : ℂˣ)) hg

private theorem tendsto_scaled_diff_zero {n : ℕ} (hn : 1 ≤ n) (c : ℂ)
    (p : MvPolynomial (Fin n) ℤ) {y : ι → Fin n → ℂ} {γ : ι → Fin n → ℂˣ}
    (hy : Tendsto y F (nhds fun _ ↦ (2 : ℂ)))
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds 1)) :
    Tendsto (fun a ↦ c * (∏ j : Fin n, ((γ a j).val - ((γ a j)⁻¹).val)) * aeval (y a) p) F
      (nhds 0) := by
  have hp := tendsto_finsetProd (univ : Finset (Fin n)) fun j _ ↦ by
    simpa only [Units.val_one, inv_one, sub_self] using tendsto_sub_inv (z₀ := (1 : ℂˣ)) (hγ j)
  have hp0 : Tendsto (fun a ↦ ∏ j : Fin n, ((γ a j).val - ((γ a j)⁻¹).val)) F (nhds 0) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zero_pow (by omega : n ≠ 0)] using hp
  have ht := ((tendsto_const_nhds (x := c)).mul hp0).mul
    (((continuous_aeval_int (R := ℂ) p).tendsto _).comp hy)
  simp only [mul_zero, zero_mul] at ht; exact ht

/-- Continuity of `soEvenCharacter` along any converging net of complex torus elements. -/
theorem tendsto_soEvenCharacter {n : ℕ} (lam : Fin n → ℤ) {γ : ι → Fin n → ℂˣ} {x₀ : Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds (x₀ j).val)) :
    Tendsto (fun a ↦ soEvenCharacter n lam (γ a)) F (nhds (soEvenCharacter n lam x₀)) := by
  simp_rw [soEvenCharacter_def]; have hy := tendsto_pi_nhds.mpr fun j ↦ tendsto_add_inv (hγ j)
  exact tendsto_const_nhds.mul
    ((((continuous_aeval_int (R := ℂ) (soEvenSumPoly n lam)).tendsto _).comp hy).add
      ((tendsto_const_nhds.mul (tendsto_finsetProd (univ : Finset (Fin n)) fun j _ ↦
        tendsto_sub_inv (hγ j))).mul
        (((continuous_aeval_int (R := ℂ) (soEvenDiffPoly n lam)).tendsto _).comp hy)))

/-- Limit of `soEvenWeylNum / soEvenWeylDenom` along any converging regular net (`1 ≤ n`). -/
theorem tendsto_soEvenWeylNum_div_soEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ)
    {γ : ι → Fin n → ℂˣ} {x₀ : Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds (x₀ j).val))
    (hden : ∀ᶠ a in F, soEvenWeylDenom n (γ a) ≠ 0) :
    Tendsto (fun a ↦ soEvenWeylNum n lam (γ a) / soEvenWeylDenom n (γ a)) F
      (nhds (soEvenCharacter n lam x₀)) :=
  (tendsto_soEvenCharacter lam hγ).congr'
    (hden.mono fun _ ha ↦ soEvenCharacter_eq_div_of_ne_zero hn lam ha)

/-- Along any regular net converging to `1`, the `SO(2n)` skew determinant ratio tends to `0`. -/
theorem tendsto_det_soEvenDiffMatrix_div_soEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℤ)
    {γ : ι → Fin n → ℂˣ} (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds 1))
    (hden : ∀ᶠ a in F, soEvenWeylDenom n (γ a) ≠ 0) :
    Tendsto (fun a ↦ (soEvenDiffMatrix n (lam + soEvenRho n) (γ a)).det /
      soEvenWeylDenom n (γ a)) F (nhds 0) :=
  (tendsto_scaled_diff_zero hn ((1 / 2 : ℂ) * ((∏ i : Fin n, (lam i + soEvenRho n i).sign : ℤ) : ℂ))
    (soEvenDiffPoly n lam) (tendsto_pi_nhds.mpr fun j ↦ tendsto_add_inv_one (hγ j)) hγ).congr'
    (hden.mono fun a ha ↦ eq_div_of_mul_eq ha (by
      simpa [mul_assoc] using soEvenDiff_mul_denom hn lam (γ a)))

/-- Along any regular net to `1`, the `SO(2n)` symmetric ratio tends to `soEvenWeylDim n lam`. -/
theorem tendsto_det_soEvenSumMatrix_div_soEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsSOEvenDominantWeight n lam) {γ : ι → Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds 1))
    (hden : ∀ᶠ a in F, soEvenWeylDenom n (γ a) ≠ 0) :
    Tendsto (fun a ↦ (soEvenSumMatrix n (lam + soEvenRho n) (γ a)).det /
      soEvenWeylDenom n (γ a)) F (nhds (soEvenWeylDim n lam : ℂ)) := by
  have hnum := tendsto_soEvenWeylNum_div_soEvenWeylDenom hn lam (x₀ := 1) (by simpa using hγ) hden
  rw [soEvenCharacter_one hlam] at hnum
  simpa [soEvenWeylNum_def, add_div] using
    hnum.sub (tendsto_det_soEvenDiffMatrix_div_soEvenWeylDenom hn lam hγ hden)

/-- Continuity of `spinEvenCharacter` along any converging net of complex torus elements. -/
theorem tendsto_spinEvenCharacter {n : ℕ} (L : Fin n → ℤ) {γ : ι → Fin n → ℂˣ} {u₀ : Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds (u₀ j).val)) :
    Tendsto (fun a ↦ spinEvenCharacter n L (γ a)) F (nhds (spinEvenCharacter n L u₀)) := by
  classical by_cases hev : ∀ i : Fin n, Even (L i)
  · simp_rw [spinEvenCharacter_of_even hev]
    exact tendsto_soEvenCharacter (fun i ↦ L i / 2) fun j ↦ tendsto_sq_units (hγ j)
  · simp only [spinEvenCharacter, hev, ↓reduceIte]
    have hy := tendsto_pi_nhds.mpr fun j ↦ tendsto_add_inv (tendsto_sq_units (hγ j))
    exact tendsto_const_nhds.mul
      (((tendsto_finsetProd (univ : Finset (Fin n)) fun j _ ↦ tendsto_add_inv (hγ j)).mul
        (((continuous_aeval_int (R := ℂ) (spinEvenSumPoly n L)).tendsto _).comp hy)).add
        ((tendsto_const_nhds.mul (tendsto_finsetProd (univ : Finset (Fin n)) fun j _ ↦
          tendsto_sub_inv (hγ j))).mul
          (((continuous_aeval_int (R := ℂ) (spinEvenDiffPoly n L)).tendsto _).comp hy)))

/-- Limit of `spinEvenWeylNum / spinEvenWeylDenom` along any converging regular net (`1 ≤ n`). -/
theorem tendsto_spinEvenWeylNum_div_spinEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) {γ : ι → Fin n → ℂˣ} {u₀ : Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds (u₀ j).val))
    (hden : ∀ᶠ a in F, spinEvenWeylDenom n (γ a) ≠ 0) :
    Tendsto (fun a ↦ spinEvenWeylNum n L (γ a) / spinEvenWeylDenom n (γ a)) F
      (nhds (spinEvenCharacter n L u₀)) :=
  (tendsto_spinEvenCharacter L hγ).congr'
    (hden.mono fun _ ha ↦ spinEvenCharacter_eq_div_of_ne_zero hn hL ha)

/-- Along any regular net converging to `1`, the `Spin(2n)` skew determinant ratio tends to `0`. -/
theorem tendsto_det_soEvenDiffMatrix_div_spinEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) {γ : ι → Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds 1))
    (hden : ∀ᶠ a in F, spinEvenWeylDenom n (γ a) ≠ 0) :
    Tendsto (fun a ↦ (soEvenDiffMatrix n (L + spinEvenDoubledRho n) (γ a)).det /
      spinEvenWeylDenom n (γ a)) F (nhds 0) := by
  rcases hL.even_or_odd with heven | hodd
  · rw [even_eq_two_smul heven]; simp_rw [soEvenDiffMatrix_two_smul, spinEvenWeylDenom_def]
    exact tendsto_det_soEvenDiffMatrix_div_soEvenWeylDenom hn (fun i ↦ L i / 2)
      (fun j ↦ by simpa using tendsto_sq_units (z₀ := (1 : ℂˣ)) (hγ j)) hden
  · exact (tendsto_scaled_diff_zero hn ((1 / 2 : ℂ) * ((∏ i : Fin n,
      (L i + spinEvenDoubledRho n i).sign : ℤ) : ℂ)) (spinEvenDiffPoly n L)
      (tendsto_pi_nhds.mpr fun j ↦ tendsto_add_inv_one (g := fun a ↦ γ a j ^ 2)
        (by simpa using tendsto_sq_units (z₀ := (1 : ℂˣ)) (hγ j))) hγ).congr'
      (hden.mono fun a ha ↦ eq_div_of_mul_eq ha (by
        simpa [mul_assoc] using spinEvenDiff_mul_denom hn hodd (γ a)))

/-- Along any regular net to `1`, the `Spin(2n)` symmetric ratio tends to `spinEvenWeylDim n L`. -/
theorem tendsto_det_soEvenSumMatrix_div_spinEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) {γ : ι → Fin n → ℂˣ}
    (hγ : ∀ j, Tendsto (fun a ↦ (γ a j).val) F (nhds 1))
    (hden : ∀ᶠ a in F, spinEvenWeylDenom n (γ a) ≠ 0) :
    Tendsto (fun a ↦ (soEvenSumMatrix n (L + spinEvenDoubledRho n) (γ a)).det /
      spinEvenWeylDenom n (γ a)) F (nhds (spinEvenWeylDim n L : ℂ)) := by
  have hnum := tendsto_spinEvenWeylNum_div_spinEvenWeylDenom hn hL (u₀ := 1) (by simpa using hγ)
    hden
  rw [spinEvenCharacter_one hL] at hnum
  simpa [spinEvenWeylNum_def, add_div] using
    hnum.sub (tendsto_det_soEvenDiffMatrix_div_spinEvenWeylDenom hn hL hγ hden)
end ComplexLimits

/-! ## Section 7: Concrete Non-Vacuity Witnesses (`n = 1, 2`) -/

section Witnesses
open MvPolynomial
private theorem bialternantQuotient_fin_two_eq {f : Fin 2 → Polynomial ℤ}
    {p : MvPolynomial (Fin 2) ℤ} (hp : p * (X 0 - X 1) =
      Polynomial.aeval (X 0) (f 0) * Polynomial.aeval (X 1) (f 1) -
        Polynomial.aeval (X 1) (f 0) * Polynomial.aeval (X 0) (f 1)) :
    bialternantQuotient f = p := by
  symm; refine eq_bialternantQuotient_of_mul_alternant_eq f ?_
  rw [alternant_staircase_eq_prod_sub, show (∏ i : Fin 2, ∏ j ∈ Ioi i,
      ((X i : MvPolynomial (Fin 2) ℤ) - X j)) = X 0 - X 1 by
      rw [Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
        show Ioi (1 : Fin 2) = ∅ by decide]; simp,
    bialternantMatrix_def, Matrix.det_fin_two]; simpa only [Matrix.of_apply] using hp

/-- Rank-`1` witness (`SO(2)`): `soEvenCharacter 1 ![m] ![x] = x^m`. -/
theorem soEvenCharacter_one_dim {K : Type*} [Field K] [NeZero (2 : K)] (m : ℤ) (x : Kˣ) :
    soEvenCharacter 1 ![m] ![x] = (x ^ m).val := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hmul := soEvenCharacter_mul_soEvenWeylDenom (K := K) (le_refl 1) ![m] ![x]
  have hd : soEvenWeylDenom (K := K) 1 ![x] = 2 := by
    rw [soEvenWeylDenom_eq_prod (le_refl 1)]; simp
  have hn : soEvenWeylNum (K := K) 1 ![m] ![x] = (x ^ m).val * 2 := by
    simp only [soEvenWeylNum_def, Matrix.det_fin_one, soEvenSumMatrix_apply, soEvenDiffMatrix_apply,
      Pi.add_apply, Matrix.cons_val_zero, show soEvenRho 1 0 = 0 by decide, add_zero]; ring
  rw [hd, hn] at hmul; exact mul_right_cancel₀ h2 hmul

/-- Rank-`2` (`SO(4)`) witness for weight `![1, 1]` (dimension `3`). -/
theorem soEvenCharacter_two_one_one {K : Type*} [Field K] [NeZero (2 : K)] (x z : Kˣ) :
    soEvenCharacter 2 ![1, 1] ![x, z] = x.val * z.val + ((x * z)⁻¹).val + 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hsum : soEvenSumPoly 2 ![1, 1] = X 0 * X 1 + 2 := bialternantQuotient_fin_two_eq <| by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, soEvenRho_apply, Fin.val_zero,
      Fin.val_one]; norm_num [chebyshevC_two, map_ofNat]; ring
  have hdiff : soEvenDiffPoly 2 ![1, 1] = 1 := bialternantQuotient_fin_two_eq <| by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, soEvenRho_apply, Fin.val_zero,
      Fin.val_one]; norm_num [chebyshevS_two]
  rw [soEvenCharacter_def, hsum, hdiff, show (∏ i : Fin 2, ((![1, 1] : Fin 2 → ℤ) i +
      soEvenRho 2 i).sign) = 1 by rw [Fin.prod_univ_two]; decide, Fin.prod_univ_two]
  simp only [map_add, map_mul, map_ofNat, map_one, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_one, one_mul, mul_one, mul_inv_rev, Units.val_mul]
  field_simp; ring

/-- Rank-`2` (`SO(4)`) negative-last-coordinate witness for weight `![1, -1]` (dimension `3`). -/
theorem soEvenCharacter_two_one_neg_one {K : Type*} [Field K] [NeZero (2 : K)] (x z : Kˣ) :
    soEvenCharacter 2 ![1, -1] ![x, z] = x.val * (z⁻¹).val + (x⁻¹).val * z.val + 1 := by
  rw [show (![1, -1] : Fin 2 → ℤ) = Function.update (![1, 1] : Fin 2 → ℤ) (Fin.last 1)
      (-(![1, 1] : Fin 2 → ℤ) (Fin.last 1)) by ext i; fin_cases i <;> decide,
    soEvenCharacter_neg_last ![1, 1] ![x, z] 1,
    show Function.update (![x, z] : Fin 2 → Kˣ) 1 ((![x, z] : Fin 2 → Kˣ) 1)⁻¹ = ![x, z⁻¹] by
      ext i; fin_cases i <;> simp, soEvenCharacter_two_one_one]
  simp [mul_inv_rev, Units.val_mul, mul_comm]

private theorem spinEven_two_eval {K : Type*} [Field K] {s : ℤ} (hs : s.natAbs = 1)
    (hodd : Odd s) (u v : Kˣ) : spinEvenCharacter 2 ![1, s] ![u, v] = (1 / 2 : K) *
      ((u.val + (u⁻¹).val) * (v.val + (v⁻¹).val) +
        (s.sign : K) * ((u.val - (u⁻¹).val) * (v.val - (v⁻¹).val))) := by
  have hs0 : (s + spinEvenDoubledRho 2 1).natAbs / 2 = 0 := by simp [hs]
  have h1 : (1 + spinEvenDoubledRho 2 0).natAbs / 2 = 1 := by decide
  have hp : spinEvenSumPoly 2 ![1, s] = 1 ∧ spinEvenDiffPoly 2 ![1, s] = 1 := by
    constructor <;> refine bialternantQuotient_fin_two_eq ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, hs0, chebyshevSpinPlus_one,
        chebyshevSpinPlus_zero, chebyshevOdd_one, chebyshevOdd_zero, map_sub, map_add, map_one,
        Polynomial.aeval_X] <;> ring
  have hsign : (∏ i : Fin 2, ((![1, s] : Fin 2 → ℤ) i + spinEvenDoubledRho 2 i).sign) = s.sign := by
    rw [Fin.prod_univ_two]; simp [spinEvenDoubledRho_apply, show (3 : ℤ).sign = 1 by decide]
  rw [spinEvenCharacter_of_odd (by decide) (fun i ↦ by fin_cases i <;> simp [hodd]),
    hp.1, hp.2, hsign, Fin.prod_univ_two, Fin.prod_univ_two]; simp

/-- Rank-`2` (`Spin(4)`) half-spin `S⁺` witness (`![1, 1]`, dimension `2`). -/
theorem spinEvenCharacter_two_spin_pos {K : Type*} [Field K] [NeZero (2 : K)] (u v : Kˣ) :
    spinEvenCharacter 2 ![1, 1] ![u, v] = u.val * v.val + ((u * v)⁻¹).val := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [spinEven_two_eval rfl ⟨0, by norm_num⟩]
  simp only [Int.sign_one, Int.cast_one, one_mul, mul_inv_rev, Units.val_mul]; field_simp; ring

/-- Rank-`2` (`Spin(4)`) half-spin `S⁻` witness (`![1, -1]`, dimension `2`). -/
theorem spinEvenCharacter_two_spin_neg {K : Type*} [Field K] [NeZero (2 : K)] (u v : Kˣ) :
    spinEvenCharacter 2 ![1, -1] ![u, v] = u.val * (v⁻¹).val + (u⁻¹).val * v.val := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [spinEven_two_eval rfl ⟨-1, by norm_num⟩]
  simp only [show (-1 : ℤ).sign = -1 by decide, Int.cast_neg, Int.cast_one]; field_simp; ring

/-- Positive and negative non-vacuity witnesses for `IsSOEvenRegularTorus` over `ℚ`. -/
theorem isSOEvenRegularTorus_witness_pos_neg :
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    IsSOEvenRegularTorus (K := ℚ) 2 ![1, u2] ∧ ¬ IsSOEvenRegularTorus (K := ℚ) 2 ![u2, u2⁻¹] := by
  intro u2; constructor
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [u2] at h ⊢ <;> norm_num at h
  · intro h; have heq : (0 : Fin 2) = 1 := h (by simp [u2]; ring); exact absurd heq (by decide)

/-- Positive and negative non-vacuity witnesses for `IsSpinEvenRegularTorus` over `ℚ`. -/
theorem isSpinEvenRegularTorus_witness_pos_neg :
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    IsSpinEvenRegularTorus (K := ℚ) 2 ![1, u2] ∧ ¬ IsSpinEvenRegularTorus (K := ℚ) 2 ![1, -1] := by
  intro u2; constructor
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [u2] at h ⊢ <;> norm_num at h
  · intro h; have heq : (0 : Fin 2) = 1 := h (by norm_num); exact absurd heq (by decide)
end Witnesses
end TauCeti
