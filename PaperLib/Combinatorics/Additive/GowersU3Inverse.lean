module

public import PaperLib.Combinatorics.Additive.WeakIntPFR
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Combinatorics.Additive.BilinearPhaseSymmetry
import PaperLib.Combinatorics.Additive.MartonGraphLinearity
import Mathlib.Tactic.FinCases

/-!
# Polynomial $U^3(\mathbb{F}_2^n)$ Inverse Theorem from Marton's PFR, Converses, and Sharpness

This module formalizes the polynomial equivalence from Marton's polynomial Freiman–Ruzsa
formulation in characteristic `2` (`ZMod.IsMartonPFRExponent`) to the polynomial inverse theorem
for the Gowers $U^3(\mathbb{F}_2^n)$ uniformity norm (`AddCommGroup.gowersNorm 3` on
`Fin n → ZMod 2`), together with expectation and unnormalized-sum corollaries, the unconditional
quadratic-phase converse, the zero-dimensional base case, and the bent-function refutation of any
degree-`1` $U^3(\mathbb{F}_2^n)$ inverse bound.

1. **Quadratic-phase converse under standard Lean axioms**: for every `n : ℕ` and every polynomial
   `P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, the third discrete additive
   derivative of `x ↦ MvPolynomial.eval x P` vanishes identically across every `3`-cube
   (`AddCommGroup.sum_cube_eval_eq_zero_of_totalDegree_le_two`), so the phase
   `f x = (-1 : ℂ) ^ (MvPolynomial.eval x P).val` satisfies `AddCommGroup.iterMulDeriv h f x = 1`,
   `AddCommGroup.gowersNorm 3 f = 1`, and unit self-correlation.
2. **Unconditional `n = 0` base case and degree-`1` bent sharpness under standard Lean axioms**:
   on `Fin 0 → ZMod 2`, `AddCommGroup.gowersNorm 3 f = ‖f 0‖` yields an unconditional degree-`0`
   correlation bound (`AddCommGroup.exists_quadratic_corr_fin_zero`); on `Fin (m + m) → ZMod 2`,
   the inner-product quadratic phase has $U^3$ norm `1` while its normalized correlation against
   every degree-`≤ 1` polynomial equals `2 ^ (-m)`
   (`AddCommGroup.bent_phase_gowersNorm_three_and_linear_corr`), refuting the degree-`1` analogue
   of the $U^3(\mathbb{F}_2^n)$ inverse theorem (`AddCommGroup.not_u3_inverse_degree_one`).
3. **Polynomial $U^3(\mathbb{F}_2^n)$ inverse theorem from Marton's PFR under standard Lean
   axioms**: by the equivalence theorems of Green–Tao (2010), Lovett (2012), and Samorodnitsky
   (2007), any Marton PFR exponent `C` yields positive constants `c, C₅ > 0` such that every
   `1`-bounded function `f : (Fin n → ZMod 2) → ℂ` with `1 / K ≤ gowersNorm 3 f` (`0 < K`)
   correlates by at least `c * K ^ (-C₅)` with `(-1 : ℂ) ^ (MvPolynomial.eval · P).val` for some
   quadratic multivariate polynomial `P` (`P.totalDegree ≤ 2`).

## Main declarations

* `AddCommGroup.one_le_of_norm_le_one_of_one_div_le_gowersNorm`: `1 ≤ K` whenever `‖f x‖ ≤ 1`,
  `0 < K`, and `1 / K ≤ gowersNorm d f` (`1 ≤ d`).
* `AddCommGroup.sum_cube_eval_eq_zero_of_totalDegree_le_two`,
  `AddCommGroup.iterMulDeriv_zmod2_quadratic_phase_eq_one`,
  `AddCommGroup.gowersNorm_three_zmod2_quadratic_phase_eq_one`,
  `AddCommGroup.exists_quadratic_corr_eq_one_of_quadratic_phase`: vanishing third additive
  derivative, unit third multiplicative derivative, exact $U^3$ norm `1`, and unit correlation
  for quadratic `ZMod 2` polynomial phases.
* `AddCommGroup.gowersNorm_three_fin_zero`, `AddCommGroup.exists_quadratic_corr_fin_zero`: exact
  $U^3$ norm evaluation and unconditional $U^3$ inverse bound on `Fin 0 → ZMod 2`.
* `AddCommGroup.bent_phase_gowersNorm_three_and_linear_corr`,
  `AddCommGroup.not_u3_inverse_degree_one`: inner-product bent quadratic phase evaluation and
  refutation of degree-`1` $U^3(\mathbb{F}_2^n)$ inverse bounds.
* `AddCommGroup.IsGowersU3InverseExponent`, `AddCommGroup.isGowersU3InverseExponent_def`,
  `AddCommGroup.isGowersU3InverseExponent_iff`, `AddCommGroup.IsGowersU3InverseExponent.mono`,
  `AddCommGroup.IsGowersU3InverseExponent.le_one_left`: polynomial $U^3(\mathbb{F}_2^n)$ inverse
  exponent-pair predicate and parameter laws under standard Lean axioms.
* `AddCommGroup.green_tao_lovett_samorodnitsky_u3_inverse_of_marton_pfr`: polynomial
  $U^3(\mathbb{F}_2^n)$ inverse theorem deduced from `ZMod.IsMartonPFRExponent C`.
* `AddCommGroup.exists_quadratic_mvPolynomial_of_marton_pfr`,
  `AddCommGroup.exists_quadratic_mvPolynomial_expect_of_marton_pfr`,
  `AddCommGroup.exists_quadratic_mvPolynomial_sum_of_marton_pfr`: normalized-sum, expectation, and
  unnormalized-sum corollaries under standard Lean axioms.
-/

public section

open Finset
open scoped BigOperators

namespace AddCommGroup

/-! ### Parameter Bounds and Zero-Dimensional Base Case -/

section ParameterAndFinZero

/-- For any finite abelian group `G`, degree `d ≥ 1`, pointwise `1`-bounded function `f : G → ℂ`,
and positive real `K > 0` satisfying `1 / K ≤ gowersNorm d f`, one necessarily has `1 ≤ K`, proved
under standard Lean axioms. -/
theorem one_le_of_norm_le_one_of_one_div_le_gowersNorm {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} (hd : 1 ≤ d) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {K : ℝ} (hK : 0 < K)
    (hnorm : 1 / K ≤ gowersNorm d f) :
    1 ≤ K := by
  have hle : 1 / K ≤ 1 := hnorm.trans (gowersNorm_le_one_of_norm_le_one hd hf)
  have hmul := mul_le_mul_of_nonneg_left hle hK.le
  rwa [mul_one_div_cancel hK.ne', mul_one] at hmul

private lemma univ_fin_zero_zmod2 :
    (Finset.univ : Finset (Fin 0 → ZMod 2)) = {0} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Subsingleton.elim x 0

/-- On the zero-dimensional vector space `Fin 0 → ZMod 2`, the $U^3$ norm of any `f` equals
`‖f 0‖`, proved under standard Lean axioms. -/
theorem gowersNorm_three_fin_zero (f : (Fin 0 → ZMod 2) → ℂ) :
    gowersNorm 3 f = ‖f 0‖ := by
  apply le_antisymm
  · refine (gowersNorm_le_expect_norm_pow (by decide : 1 ≤ 3) f).trans ?_
    rw [univ_fin_zero_zmod2, Finset.expect_singleton,
      show (1 : ℝ) / (2 ^ 3 : ℝ) = (((8 : ℕ) : ℝ))⁻¹ by norm_num,
      show (2 ^ 3 : ℕ) = 8 by rfl, Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide)]
  · calc
      ‖f 0‖ = ‖𝔼 x : Fin 0 → ZMod 2, f x‖ := by rw [univ_fin_zero_zmod2, Finset.expect_singleton]
      _ = gowersNorm 1 f := (gowersNorm_one_eq_norm_expect f).symm
      _ ≤ gowersNorm 3 f := gowersNorm_one_le (by decide : 1 ≤ 3) f

/-- Unconditional zero-dimensional $U^3(\mathbb{F}_2^0)$ inverse bound: for every `1`-bounded
`f : (Fin 0 → ZMod 2) → ℂ` and `K > 0` with `1 / K ≤ gowersNorm 3 f`, one has `1 ≤ K` and `P = 0`
(`P.totalDegree ≤ 2`) achieves correlation at least `1 / K`, proved under standard Lean axioms. -/
theorem exists_quadratic_corr_fin_zero (f : (Fin 0 → ZMod 2) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {K : ℝ} (hK : 0 < K) (hnorm : 1 / K ≤ gowersNorm 3 f) :
    1 ≤ K ∧
      ∃ P : MvPolynomial (Fin 0) (ZMod 2), P.totalDegree ≤ 2 ∧
        1 / K ≤
          ‖((2 : ℂ) ^ 0)⁻¹ *
            ∑ x : Fin 0 → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x P).val‖ := by
  have hK1 : 1 ≤ K :=
    one_le_of_norm_le_one_of_one_div_le_gowersNorm (by decide : 1 ≤ 3) hf hK hnorm
  refine ⟨hK1, 0, by simp, ?_⟩
  rw [gowersNorm_three_fin_zero] at hnorm
  rw [univ_fin_zero_zmod2, Finset.sum_singleton]
  simpa using hnorm

end ParameterAndFinZero

/-! ### Quadratic-Phase Converse over $\mathbb{F}_2^n$ -/

section QuadraticPhaseConverse

private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_val_two : (2 : ZMod 2).val = 0 := rfl

private lemma zmod2_val_three : (3 : ZMod 2).val = 1 := rfl

private lemma zmod2_forall_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  zmod2_forall_zero_or_one a

private lemma neg_one_pow_zmod2_conj (a : ZMod 2) :
    starRingEnd ℂ ((-1 : ℂ) ^ a.val) = (-1 : ℂ) ^ a.val := by
  simp

private lemma parityConj_neg_one_pow_zmod2 (k : ℕ) (a : ZMod 2) :
    parityConj k ((-1 : ℂ) ^ a.val) = (-1 : ℂ) ^ a.val := by
  rw [parityConj_def]
  split_ifs
  exacts [rfl, neg_one_pow_zmod2_conj a]

private lemma neg_one_pow_zmod2_mul_self (a : ZMod 2) :
    (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ a.val = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    norm_num [zmod2_val_zero, zmod2_val_one]

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [zmod2_val_zero, zmod2_val_one, zmod2_val_two]

private lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, g i).val = ∏ i ∈ s, (-1 : ℂ) ^ (g i).val := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.sum_cons, Finset.prod_cons, neg_one_pow_zmod2_add, ih]

private lemma zmod2_pow_eq_self (a : ZMod 2) {k : ℕ} (hk : k ≠ 0) : a ^ k = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact zero_pow hk
  · exact one_pow k

private lemma card_support_le_sum {σ : Type*} (s : σ →₀ ℕ) :
    #s.support ≤ s.sum (fun _ e ↦ e) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

private lemma eval_monomial_zmod2 {n : ℕ} (y : Fin n → ZMod 2) (s : Fin n →₀ ℕ) (c : ZMod 2) :
    MvPolynomial.eval y (MvPolynomial.monomial s c) = c * ∏ i ∈ s.support, y i := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ zmod2_pow_eq_self (y i) (Finsupp.mem_support_iff.mp hi)

private def cubeAffine3 (a₀ : ZMod 2) (a : Fin 3 → ZMod 2) (ω : Fin 3 → Bool) : ZMod 2 :=
  a₀ + ∑ r : Fin 3, a r * if ω r then 1 else 0

private lemma sum_cube3_const : ∑ _ω : Fin 3 → Bool, (1 : ZMod 2) = 0 := by decide

private lemma sum_cube3_coord (r : Fin 3) :
    ∑ ω : Fin 3 → Bool, (if ω r then (1 : ZMod 2) else 0) = 0 := by
  fin_cases r <;> decide

private lemma sum_cube3_coord_mul (r₁ r₂ : Fin 3) :
    ∑ ω : Fin 3 → Bool,
      (if ω r₁ then (1 : ZMod 2) else 0) * (if ω r₂ then (1 : ZMod 2) else 0) = 0 := by
  fin_cases r₁ <;> fin_cases r₂ <;> decide

private lemma sum_cube3_affine (b₀ : ZMod 2) (b : Fin 3 → ZMod 2) :
    ∑ ω : Fin 3 → Bool, cubeAffine3 b₀ b ω = 0 := by
  simp only [cubeAffine3, Finset.sum_add_distrib]
  have h0 : ∑ _ω : Fin 3 → Bool, b₀ = 0 := by
    have h1 : ∑ _ω : Fin 3 → Bool, b₀ * (1 : ZMod 2) = 0 := by
      rw [← Finset.mul_sum, sum_cube3_const, mul_zero]
    simpa only [mul_one] using h1
  have h1 : ∑ ω : Fin 3 → Bool, ∑ r : Fin 3, b r * (if ω r then (1 : ZMod 2) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.mul_sum, sum_cube3_coord, mul_zero]
  rw [h0, h1, add_zero]

private lemma sum_cube3_ind_mul_affine (r₁ : Fin 3) (b₀ : ZMod 2) (b : Fin 3 → ZMod 2) :
    ∑ ω : Fin 3 → Bool, (if ω r₁ then (1 : ZMod 2) else 0) * cubeAffine3 b₀ b ω = 0 := by
  have hpt (ω : Fin 3 → Bool) :
      (if ω r₁ then (1 : ZMod 2) else 0) * cubeAffine3 b₀ b ω =
        b₀ * (if ω r₁ then (1 : ZMod 2) else 0) +
          ∑ r₂ : Fin 3, b r₂ *
            ((if ω r₁ then (1 : ZMod 2) else 0) * (if ω r₂ then (1 : ZMod 2) else 0)) := by
    simp only [cubeAffine3, mul_add, Finset.mul_sum]
    congr 1
    · exact mul_comm _ _
    · exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have h0 : ∑ ω : Fin 3 → Bool, b₀ * (if ω r₁ then (1 : ZMod 2) else 0) = 0 := by
    rw [← Finset.mul_sum, sum_cube3_coord, mul_zero]
  have h1 : ∑ ω : Fin 3 → Bool, ∑ r₂ : Fin 3,
      b r₂ * ((if ω r₁ then (1 : ZMod 2) else 0) * (if ω r₂ then (1 : ZMod 2) else 0)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
    rw [← Finset.mul_sum, sum_cube3_coord_mul, mul_zero]
  rw [h0, h1, add_zero]

private lemma sum_cube3_affine_mul (a₀ b₀ : ZMod 2) (a b : Fin 3 → ZMod 2) :
    ∑ ω : Fin 3 → Bool, cubeAffine3 a₀ a ω * cubeAffine3 b₀ b ω = 0 := by
  have hpt (ω : Fin 3 → Bool) :
      cubeAffine3 a₀ a ω * cubeAffine3 b₀ b ω =
        a₀ * cubeAffine3 b₀ b ω +
          ∑ r₁ : Fin 3, a r₁ * ((if ω r₁ then (1 : ZMod 2) else 0) * cubeAffine3 b₀ b ω) := by
    simp only [cubeAffine3, add_mul, Finset.sum_mul, mul_assoc]
  simp_rw [hpt, Finset.sum_add_distrib]
  have h0 : ∑ ω : Fin 3 → Bool, a₀ * cubeAffine3 b₀ b ω = 0 := by
    rw [← Finset.mul_sum, sum_cube3_affine, mul_zero]
  have h1 : ∑ ω : Fin 3 → Bool, ∑ r₁ : Fin 3,
      a r₁ * ((if ω r₁ then (1 : ZMod 2) else 0) * cubeAffine3 b₀ b ω) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
    rw [← Finset.mul_sum, sum_cube3_ind_mul_affine, mul_zero]
  rw [h0, h1, add_zero]

private lemma shift_coord_eq_cubeAffine3 {n : ℕ} (x : Fin n → ZMod 2)
    (h : Fin 3 → (Fin n → ZMod 2)) (i : Fin n) (ω : Fin 3 → Bool) :
    (x + cubeShift ω h) i = cubeAffine3 (x i) (fun r ↦ h r i) ω := by
  simp only [Pi.add_apply, cubeShift_def, Finset.sum_apply, cubeAffine3]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases ω r <;> simp

private lemma sum_cube3_prod_coords_eq_zero {n : ℕ} (S : Finset (Fin n)) (hS : #S ≤ 2)
    (x : Fin n → ZMod 2) (h : Fin 3 → (Fin n → ZMod 2)) :
    ∑ ω : Fin 3 → Bool, ∏ i ∈ S, (x + cubeShift ω h) i = 0 := by
  have hcases : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    simpa [cubeAffine3] using sum_cube3_affine_mul 1 1 0 0
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hpt (ω : Fin 3 → Bool) :
        (∏ k ∈ ({i} : Finset (Fin n)), (x + cubeShift ω h) k) =
          cubeAffine3 (x i) (fun r ↦ h r i) ω * cubeAffine3 1 0 ω := by
      rw [Finset.prod_singleton, shift_coord_eq_cubeAffine3]
      simp [cubeAffine3]
    simp_rw [hpt]
    exact sum_cube3_affine_mul (x i) 1 (fun r ↦ h r i) 0
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    have hpt (ω : Fin 3 → Bool) :
        (∏ k ∈ ({i, j} : Finset (Fin n)), (x + cubeShift ω h) k) =
          cubeAffine3 (x i) (fun r ↦ h r i) ω * cubeAffine3 (x j) (fun r ↦ h r j) ω := by
      rw [Finset.prod_pair hij, shift_coord_eq_cubeAffine3, shift_coord_eq_cubeAffine3]
    simp_rw [hpt]
    exact sum_cube3_affine_mul (x i) (x j) (fun r ↦ h r i) (fun r ↦ h r j)

/-- **Vanishing third discrete derivative of quadratic polynomials over $\mathbb{F}_2$**: for
every `n : ℕ` and every `P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, the sum of
`MvPolynomial.eval (x + cubeShift ω h) P` over the `8` vertices `ω : Fin 3 → Bool` of any `3`-cube
is `0`, proved under standard Lean axioms. -/
theorem sum_cube_eval_eq_zero_of_totalDegree_le_two {n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod 2)) (hP : P.totalDegree ≤ 2)
    (x : Fin n → ZMod 2) (h : Fin 3 → (Fin n → ZMod 2)) :
    ∑ ω : Fin 3 → Bool, MvPolynomial.eval (x + cubeShift ω h) P = 0 := by
  conv_lhs =>
    arg 2
    ext ω
    rw [P.as_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_card : #s.support ≤ 2 :=
    (card_support_le_sum s).trans ((MvPolynomial.le_totalDegree hs).trans hP)
  simp_rw [eval_monomial_zmod2, ← Finset.mul_sum, sum_cube3_prod_coords_eq_zero s.support hs_card,
    mul_zero]

/-- For every `P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, the third iterated
multiplicative derivative of the quadratic phase `y ↦ (-1 : ℂ) ^ (MvPolynomial.eval y P).val` is
identically `1`, proved under standard Lean axioms. -/
theorem iterMulDeriv_zmod2_quadratic_phase_eq_one {n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod 2)) (hP : P.totalDegree ≤ 2)
    (h : Fin 3 → (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    iterMulDeriv h (fun y : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (MvPolynomial.eval y P).val) x = 1 := by
  rw [iterMulDeriv_eq_prod]
  simp_rw [parityConj_neg_one_pow_zmod2, ← neg_one_pow_zmod2_sum,
    sum_cube_eval_eq_zero_of_totalDegree_le_two P hP x h]
  rfl

/-- **Exact $U^3(\mathbb{F}_2^n)$ norm of quadratic polynomial phases**: for every `n : ℕ` and
every `P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, the phase function
`x ↦ (-1 : ℂ) ^ (MvPolynomial.eval x P).val` has exact $U^3$ norm `1`, proved under standard Lean
axioms. -/
theorem gowersNorm_three_zmod2_quadratic_phase_eq_one {n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod 2)) (hP : P.totalDegree ≤ 2) :
    gowersNorm 3 (fun x : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (MvPolynomial.eval x P).val) = 1 := by
  let f : (Fin n → ZMod 2) → ℂ := fun x ↦ (-1 : ℂ) ^ (MvPolynomial.eval x P).val
  have hexp : (𝔼 x : Fin n → ZMod 2, 𝔼 h : Fin 3 → (Fin n → ZMod 2), iterMulDeriv h f x) = 1 :=
    (Finset.expect_congr rfl fun x _ ↦
      (Finset.expect_congr rfl fun h _ ↦
        iterMulDeriv_zmod2_quadratic_phase_eq_one P hP h x).trans
        (Finset.expect_const Finset.univ_nonempty 1)).trans
      (Finset.expect_const Finset.univ_nonempty 1)
  have hdiag : gowersBoxDiag 3 f = 1 := by
    have hp := expect_iterMulDeriv_eq_parityConj_gowersBoxDiag (d := 3) f
    rw [hexp] at hp
    have hp' := congrArg (parityConj 3) hp
    simpa only [parityConj_one_right, parityConj_involutive] using hp'.symm
  rw [gowersNorm_def, hdiag, Complex.one_re, Real.one_rpow]

private lemma card_pi_zmod2_complex (n : ℕ) :
    (Fintype.card (Fin n → ZMod 2) : ℂ) = (2 : ℂ) ^ n := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Quadratic-phase converse**: for every `n : ℕ` and every `P : MvPolynomial (Fin n) (ZMod 2)`
with `P.totalDegree ≤ 2`, the phase `f x = (-1 : ℂ) ^ (MvPolynomial.eval x P).val` has unit
modulus everywhere, exact $U^3$ norm `1`, and normalized quadratic correlation `1`, proved under
standard Lean axioms. -/
theorem exists_quadratic_corr_eq_one_of_quadratic_phase {n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod 2)) (hP : P.totalDegree ≤ 2) :
    let f : (Fin n → ZMod 2) → ℂ :=
      fun x ↦ (-1 : ℂ) ^ (MvPolynomial.eval x P).val
    (∀ x, ‖f x‖ = 1) ∧
      gowersNorm 3 f = 1 ∧
      ∃ Q : MvPolynomial (Fin n) (ZMod 2), Q.totalDegree ≤ 2 ∧
        ‖((2 : ℂ) ^ n)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x Q).val‖ = 1 := by
  refine ⟨fun x ↦ by dsimp; simp, gowersNorm_three_zmod2_quadratic_phase_eq_one P hP, P, hP, ?_⟩
  dsimp only
  simp_rw [neg_one_pow_zmod2_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_pi_zmod2_complex]
  have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [inv_mul_cancel₀ hne, norm_one]

end QuadraticPhaseConverse

/-! ### Inner-Product Bent Phase and Degree-`1` Sharpness -/

section DegreeOneSharpness

private lemma exists_affine_eval_of_monomial_le_one {n : ℕ} (s : Fin n →₀ ℕ) (hs : #s.support ≤ 1)
    (c : ZMod 2) :
    ∃ (c₀ : ZMod 2) (a : Fin n → ZMod 2),
      ∀ x : Fin n → ZMod 2,
        MvPolynomial.eval x (MvPolynomial.monomial s c) = c₀ + ∑ j : Fin n, a j * x j := by
  have h01 : #s.support = 0 ∨ #s.support = 1 := by omega
  rcases h01 with h0 | h1
  · refine ⟨c, 0, fun x ↦ ?_⟩
    rw [eval_monomial_zmod2, Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    refine ⟨0, Pi.single i c, fun x ↦ ?_⟩
    rw [eval_monomial_zmod2, hi, Finset.prod_singleton, zero_add,
      Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]), Pi.single_eq_same]

private lemma exists_affine_eval_sum_monomials {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (hS : ∀ s ∈ S, #s.support ≤ 1) (coeffFn : (Fin n →₀ ℕ) → ZMod 2) :
    ∃ (c₀ : ZMod 2) (a : Fin n → ZMod 2),
      ∀ x : Fin n → ZMod 2,
        MvPolynomial.eval x (∑ s ∈ S, MvPolynomial.monomial s (coeffFn s)) =
          c₀ + ∑ j : Fin n, a j * x j := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, 0, fun _ ↦ by simp⟩
  | cons s t _ ih =>
    obtain ⟨c₁, a₁, h₁⟩ :=
      exists_affine_eval_of_monomial_le_one s (hS s (Finset.mem_cons_self s t)) (coeffFn s)
    obtain ⟨c₂, a₂, h₂⟩ := ih fun u hu ↦ hS u (Finset.mem_cons.mpr (Or.inr hu))
    refine ⟨c₁ + c₂, a₁ + a₂, fun x ↦ ?_⟩
    rw [Finset.sum_cons, map_add, h₁ x, h₂ x]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel

private lemma exists_affine_eval_of_totalDegree_le_one {n : ℕ}
    (L : MvPolynomial (Fin n) (ZMod 2)) (hL : L.totalDegree ≤ 1) :
    ∃ (c₀ : ZMod 2) (a : Fin n → ZMod 2),
      ∀ x : Fin n → ZMod 2, MvPolynomial.eval x L = c₀ + ∑ j : Fin n, a j * x j := by
  obtain ⟨c₀, a, ha⟩ := exists_affine_eval_sum_monomials L.support
    (fun s hs ↦ (card_support_le_sum s).trans ((MvPolynomial.le_totalDegree hs).trans hL))
    (fun s ↦ L.coeff s)
  exact ⟨c₀, a, fun x ↦ by rw [L.as_sum, ha x]⟩

private def finAddPairEquiv (m : ℕ) :
    (Fin m → ZMod 2 × ZMod 2) ≃ (Fin (m + m) → ZMod 2) where
  toFun p := Fin.append (fun i ↦ (p i).1) (fun i ↦ (p i).2)
  invFun x i := (x (Fin.castAdd m i), x (Fin.natAdd m i))
  left_inv p := by
    ext i
    · dsimp; rw [Fin.append_left]
    · dsimp; rw [Fin.append_right]
  right_inv x := funext fun j ↦
    Fin.addCases (fun i ↦ by dsimp; rw [Fin.append_left])
      (fun i ↦ by dsimp; rw [Fin.append_right]) j

private lemma finAddPairEquiv_castAdd {m : ℕ} (p : Fin m → ZMod 2 × ZMod 2) (i : Fin m) :
    finAddPairEquiv m p (Fin.castAdd m i) = (p i).1 := by
  dsimp [finAddPairEquiv]
  rw [Fin.append_left]

private lemma finAddPairEquiv_natAdd {m : ℕ} (p : Fin m → ZMod 2 × ZMod 2) (i : Fin m) :
    finAddPairEquiv m p (Fin.natAdd m i) = (p i).2 := by
  dsimp [finAddPairEquiv]
  rw [Fin.append_right]

private def finSnocPairEquiv (d : ℕ) (α : Type*) : ((Fin d → α) × α) ≃ (Fin (d + 1) → α) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last d)),
    fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩

private lemma sum_pi_prod_eq_prod_sum {m : ℕ} {α : Type*} [Fintype α]
    (g : Fin m → α → ℂ) :
    (∑ p : Fin m → α, ∏ i : Fin m, g i (p i)) =
      ∏ i : Fin m, ∑ a : α, g i a := by
  induction m with
  | zero =>
    have hu : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := Finset.univ_unique
    rw [hu, Finset.sum_singleton]
    simp
  | succ m ih =>
    have heq :
        (∑ p : Fin (m + 1) → α, ∏ i : Fin (m + 1), g i (p i)) =
          ∑ q : (Fin m → α) × α, ∏ i : Fin (m + 1), g i (finSnocPairEquiv m α q i) :=
      (Fintype.sum_equiv (finSnocPairEquiv m α)
        (fun q : (Fin m → α) × α ↦ ∏ i : Fin (m + 1), g i (finSnocPairEquiv m α q i))
        (fun p : Fin (m + 1) → α ↦ ∏ i : Fin (m + 1), g i (p i))
        (fun _ ↦ rfl)).symm
    have hcast (q : (Fin m → α) × α) (i : Fin m) :
        finSnocPairEquiv m α q i.castSucc = q.1 i := by
      dsimp [finSnocPairEquiv]
      exact Fin.snoc_castSucc _ _ _
    have hlast (q : (Fin m → α) × α) :
        finSnocPairEquiv m α q (Fin.last m) = q.2 := by
      dsimp [finSnocPairEquiv]
      exact Fin.snoc_last _ _
    rw [heq, Fintype.sum_prod_type]
    simp_rw [Fin.prod_univ_castSucc, hcast, hlast]
    rw [Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul,
      ih (fun i ↦ g i.castSucc)]

private lemma univ_zmod2_eq_pair : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private lemma norm_sum_zmod2_prod_bent (a b : ZMod 2) :
    ‖∑ uv : ZMod 2 × ZMod 2, (-1 : ℂ) ^ (uv.1 * uv.2 + a * uv.1 + b * uv.2).val‖ = 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [univ_zmod2_eq_pair, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [zmod2_val_zero, zmod2_val_one, zmod2_val_two, zmod2_val_three]

private lemma norm_bent_corr_of_affine (m : ℕ) (c₀ : ZMod 2) (c : Fin (m + m) → ZMod 2) :
    ‖((2 : ℂ) ^ (m + m))⁻¹ *
      ∑ x : Fin (m + m) → ZMod 2,
        (-1 : ℂ) ^ (∑ i : Fin m, x (Fin.castAdd m i) * x (Fin.natAdd m i)).val *
          (-1 : ℂ) ^ (c₀ + ∑ j : Fin (m + m), c j * x j).val‖ =
      (2 : ℝ) ^ (-(m : ℝ)) := by
  let gTerm (x : Fin (m + m) → ZMod 2) : ℂ :=
    (-1 : ℂ) ^ (∑ i : Fin m, x (Fin.castAdd m i) * x (Fin.natAdd m i)).val *
      (-1 : ℂ) ^ (c₀ + ∑ j : Fin (m + m), c j * x j).val
  have hsum :
      (∑ x : Fin (m + m) → ZMod 2, gTerm x) =
        (-1 : ℂ) ^ c₀.val *
          ∏ i : Fin m, ∑ uv : ZMod 2 × ZMod 2,
            (-1 : ℂ) ^ (uv.1 * uv.2 + c (Fin.castAdd m i) * uv.1 +
              c (Fin.natAdd m i) * uv.2).val := by
    rw [← Fintype.sum_equiv (finAddPairEquiv m) (fun p ↦ gTerm (finAddPairEquiv m p)) gTerm
      (fun _ ↦ rfl)]
    have hterm (p : Fin m → ZMod 2 × ZMod 2) :
        gTerm (finAddPairEquiv m p) =
          (-1 : ℂ) ^ c₀.val *
            ∏ i : Fin m, (-1 : ℂ) ^
              ((p i).1 * (p i).2 + c (Fin.castAdd m i) * (p i).1 +
                c (Fin.natAdd m i) * (p i).2).val := by
      dsimp only [gTerm]
      rw [Fin.sum_univ_add]
      simp_rw [finAddPairEquiv_castAdd, finAddPairEquiv_natAdd]
      rw [← neg_one_pow_zmod2_add,
        show (∑ i : Fin m, (p i).1 * (p i).2) +
            (c₀ + (∑ i : Fin m, c (Fin.castAdd m i) * (p i).1 +
              ∑ i : Fin m, c (Fin.natAdd m i) * (p i).2)) =
          c₀ + ∑ i : Fin m,
            ((p i).1 * (p i).2 + c (Fin.castAdd m i) * (p i).1 +
              c (Fin.natAdd m i) * (p i).2) by
          simp only [Finset.sum_add_distrib]
          abel,
        neg_one_pow_zmod2_add, neg_one_pow_zmod2_sum]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.mul_sum,
      sum_pi_prod_eq_prod_sum (g := fun i (uv : ZMod 2 × ZMod 2) ↦
        (-1 : ℂ) ^ (uv.1 * uv.2 + c (Fin.castAdd m i) * uv.1 + c (Fin.natAdd m i) * uv.2).val)]
  change ‖((2 : ℂ) ^ (m + m))⁻¹ * ∑ x : Fin (m + m) → ZMod 2, gTerm x‖ = _
  rw [hsum, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_mul,
    show ‖(-1 : ℂ) ^ c₀.val‖ = 1 by simp, one_mul, norm_prod]
  simp_rw [norm_sum_zmod2_prod_bent, Finset.prod_const, Finset.card_fin]
  rw [pow_add, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), mul_one,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- **Bent quadratic phase $U^3$ norm and exact linear correlation**: for every `m : ℕ`, the
inner-product polynomial `P = ∑ i : Fin m, X (castAdd m i) * X (natAdd m i)` on `Fin (m + m)` over
`ZMod 2` has total degree at most `2`, its phase `f x = (-1 : ℂ) ^ (MvPolynomial.eval x P).val`
satisfies `‖f x‖ = 1` and `gowersNorm 3 f = 1`, and for every `L : MvPolynomial (Fin (m + m))
(ZMod 2)` with `L.totalDegree ≤ 1`, the normalized correlation of `f` against `L` has modulus
`2 ^ (-m)`, proved under standard Lean axioms. -/
theorem bent_phase_gowersNorm_three_and_linear_corr (m : ℕ) :
    let P : MvPolynomial (Fin (m + m)) (ZMod 2) :=
      ∑ i : Fin m, MvPolynomial.X (Fin.castAdd m i) * MvPolynomial.X (Fin.natAdd m i)
    let f : (Fin (m + m) → ZMod 2) → ℂ :=
      fun x ↦ (-1 : ℂ) ^ (MvPolynomial.eval x P).val
    P.totalDegree ≤ 2 ∧
      (∀ x, ‖f x‖ = 1) ∧
      gowersNorm 3 f = 1 ∧
      ∀ L : MvPolynomial (Fin (m + m)) (ZMod 2), L.totalDegree ≤ 1 →
        ‖((2 : ℂ) ^ (m + m))⁻¹ *
          ∑ x : Fin (m + m) → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x L).val‖ =
            (2 : ℝ) ^ (-(m : ℝ)) := by
  intro P f
  have hP_deg : P.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  refine ⟨hP_deg, fun _ ↦ by dsimp [f]; simp,
    gowersNorm_three_zmod2_quadratic_phase_eq_one P hP_deg, fun L hL ↦ ?_⟩
  obtain ⟨c₀, c, hc⟩ := exists_affine_eval_of_totalDegree_le_one L hL
  have hevalP (x : Fin (m + m) → ZMod 2) :
      MvPolynomial.eval x P = ∑ i : Fin m, x (Fin.castAdd m i) * x (Fin.natAdd m i) := by
    simp [P]
  have hcongr :
      (∑ x : Fin (m + m) → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x L).val) =
        ∑ x : Fin (m + m) → ZMod 2,
          (-1 : ℂ) ^ (∑ i : Fin m, x (Fin.castAdd m i) * x (Fin.natAdd m i)).val *
            (-1 : ℂ) ^ (c₀ + ∑ j : Fin (m + m), c j * x j).val :=
    Finset.sum_congr rfl fun x _ ↦ by dsimp only [f]; rw [hevalP x, hc x]
  rw [hcongr]
  exact norm_bent_corr_of_affine m c₀ c

/-- **Degree-`1` sharpness of the $U^3(\mathbb{F}_2^n)$ inverse theorem**: no positive constants
`c, C₅ > 0` satisfy the $U^3(\mathbb{F}_2^n)$ inverse bound when quadratic polynomials
(`P.totalDegree ≤ 2`) are replaced by affine-linear polynomials (`P.totalDegree ≤ 1`), proved
under standard Lean axioms via inner-product bent phases on `Fin (m + m) → ZMod 2`. -/
theorem not_u3_inverse_degree_one :
    ¬ ∃ c C₅ : ℝ, 0 < c ∧ 0 < C₅ ∧
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ gowersNorm 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 1 ∧
            c * K ^ (-C₅) ≤
              ‖((2 : ℂ) ^ n)⁻¹ *
                ∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x P).val‖ := by
  rintro ⟨c, C₅, hc, _, hall⟩
  obtain ⟨m, hm⟩ := exists_nat_gt c⁻¹
  obtain ⟨_, hf_norm, hf_u3, hf_corr⟩ := bent_phase_gowersNorm_three_and_linear_corr m
  obtain ⟨L, hL_deg, hL_corr⟩ :=
    hall _ (fun x ↦ (hf_norm x).le) zero_lt_one (by rw [div_one, hf_u3])
  rw [Real.one_rpow, mul_one, hf_corr L hL_deg, Real.rpow_neg (by norm_num),
    Real.rpow_natCast] at hL_corr
  have hm_pow : (2 : ℝ) ^ m ≤ c⁻¹ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hmul := mul_le_mul_of_nonneg_left hL_corr hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hc.le)
    rwa [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one, one_mul] at hmul2
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
  linarith

end DegreeOneSharpness

/-! ### Polynomial $U^3(\mathbb{F}_2^n)$ Inverse Exponent Predicate -/

section InverseExponentPredicate

/-- `AddCommGroup.IsGowersU3InverseExponent c C₅` asserts that `(c, C₅)` is a polynomial inverse
exponent pair for the Gowers $U^3(\mathbb{F}_2^n)$ uniformity norm: for every `n : ℕ`, every
pointwise `1`-bounded `f : (Fin n → ZMod 2) → ℂ`, and every `K > 0` with
`1 / K ≤ AddCommGroup.gowersNorm 3 f`, there exists a multivariate polynomial
`P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2` such that
`c * K ^ (-C₅) ≤ ‖((2 : ℂ) ^ n)⁻¹ * ∑ x, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖`. -/
def IsGowersU3InverseExponent (c C₅ : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
    ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ AddCommGroup.gowersNorm 3 f →
      ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
        c * K ^ (-C₅) ≤
          ‖((2 : ℂ) ^ n)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖

/-- Definitional unfolding of `AddCommGroup.IsGowersU3InverseExponent`. -/
theorem isGowersU3InverseExponent_def (c C₅ : ℝ) :
    IsGowersU3InverseExponent c C₅ =
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ AddCommGroup.gowersNorm 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * K ^ (-C₅) ≤
              ‖((2 : ℂ) ^ n)⁻¹ *
                ∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖ := by
  rfl

/-- Equivalence unfolding of `AddCommGroup.IsGowersU3InverseExponent`. -/
@[simp, grind =]
theorem isGowersU3InverseExponent_iff {c C₅ : ℝ} :
    IsGowersU3InverseExponent c C₅ ↔
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ AddCommGroup.gowersNorm 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * K ^ (-C₅) ≤
              ‖((2 : ℂ) ^ n)⁻¹ *
                ∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖ := by
  rfl

/-- Monotonicity of `AddCommGroup.IsGowersU3InverseExponent`: decreasing the multiplicative factor
`c' ≤ c` and increasing the polynomial loss `C₅ ≤ C₅'` preserves the inverse property, proved under
standard Lean axioms. -/
theorem IsGowersU3InverseExponent.mono {c c' C₅ C₅' : ℝ}
    (h : IsGowersU3InverseExponent c C₅) (hc : c' ≤ c) (hC₅ : C₅ ≤ C₅') :
    IsGowersU3InverseExponent c' C₅' := by
  intro n f hf K hK hnorm
  obtain ⟨P, hP_deg, hP_corr⟩ := h f hf hK hnorm
  refine ⟨P, hP_deg, ?_⟩
  by_cases hc' : c' ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc' (Real.rpow_nonneg hK.le _)).trans (norm_nonneg _)
  · have hc'_pos : 0 < c' := not_le.mp hc'
    have hK1 : 1 ≤ K :=
      one_le_of_norm_le_one_of_one_div_le_gowersNorm (by decide : 1 ≤ 3) hf hK hnorm
    have hpow : K ^ (-C₅') ≤ K ^ (-C₅) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (neg_le_neg hC₅)
    exact (mul_le_mul hc hpow (Real.rpow_nonneg hK.le _) (hc'_pos.le.trans hc)).trans hP_corr

/-- Every `U^3(\mathbb{F}_2^n)` inverse exponent pair `(c, C₅)` satisfies `c ≤ 1`, proved under
standard Lean axioms by evaluating at the constant function `1` on `Fin 0 → ZMod 2`. -/
theorem IsGowersU3InverseExponent.le_one_left {c C₅ : ℝ}
    (h : IsGowersU3InverseExponent c C₅) :
    c ≤ 1 := by
  have hf1 : ∀ _ : Fin 0 → ZMod 2, ‖(1 : ℂ)‖ ≤ 1 := fun _ ↦ by simp
  have hnorm1 : 1 / (1 : ℝ) ≤ gowersNorm 3 (fun _ : Fin 0 → ZMod 2 ↦ (1 : ℂ)) := by
    rw [div_one, gowersNorm_three_fin_zero, norm_one]
  obtain ⟨P, _, hP_corr⟩ := h (fun _ : Fin 0 → ZMod 2 ↦ (1 : ℂ)) hf1 zero_lt_one hnorm1
  rw [Real.one_rpow, mul_one, pow_zero, inv_one, one_mul, univ_fin_zero_zmod2,
    Finset.sum_singleton, one_mul, norm_pow, norm_neg, norm_one, one_pow] at hP_corr
  exact hP_corr

end InverseExponentPredicate

/-! ### Polynomial $U^3(\mathbb{F}_2^n)$ Inverse Theorem from Marton's PFR -/

section InverseFromMarton

open scoped Pointwise Combinatorics.Additive

private lemma add_self_zmod2_vec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc
    x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul (ZMod 2) x

private lemma sub_eq_add_zmod2_vec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (add_self_zmod2_vec y)]

private lemma norm_expect_le_expect_norm_gu3 {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

private lemma norm_mulDeriv_le_one {G : Type*} [Add G] {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h x : G) : ‖mulDeriv h f x‖ ≤ 1 := by
  rw [mulDeriv_apply, norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hf (x + h)) (hf x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma expect_neg_one_pow_dot_zmod2 {n : ℕ} (v : Fin n → ZMod 2) [Decidable (v = 0)] :
    (𝔼 k : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, k i * v i).val) =
      if v = 0 then 1 else 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hi₀1 : v i₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hi₀
    let e : Fin n → ZMod 2 := Pi.single i₀ 1
    let S : ℂ := 𝔼 k : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, k i * v i).val
    have hS_neg : S = -S := by
      have he_dot : ∑ i : Fin n, e i * v i = 1 := by
        rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ by simp [e, Pi.single_eq_of_ne hi])
          (fun habs ↦ absurd (Finset.mem_univ i₀) habs)]
        simp only [e, Pi.single_eq_same, one_mul, hi₀1]
      calc
        S = 𝔼 k : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, (k + e) i * v i).val :=
            (Fintype.expect_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl).symm
        _ = 𝔼 k : Fin n → ZMod 2,
              (-1 : ℂ) ^ (∑ i : Fin n, e i * v i).val *
                (-1 : ℂ) ^ (∑ i : Fin n, k i * v i).val := by
            refine Finset.expect_congr rfl fun k _ ↦ ?_
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            rw [add_comm (∑ i, k i * v i), neg_one_pow_zmod2_add]
        _ = (-1 : ℂ) ^ (∑ i : Fin n, e i * v i).val * S := (Finset.mul_expect _ _ _).symm
        _ = -S := by rw [he_dot, zmod2_val_one]; ring
    have h2S : (2 : ℂ) * S = 0 := by
      calc
        (2 : ℂ) * S = S + S := two_mul S
        _ = -S + S := by nth_rw 1 [hS_neg]
        _ = 0 := neg_add_cancel S
    exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

private noncomputable def derivFreqCorr {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (h ξ : Fin n → ZMod 2) : ℝ :=
  ‖𝔼 x : Fin n → ZMod 2, mulDeriv h f x * (-1 : ℂ) ^ (∑ i : Fin n, x i * ξ i).val‖ ^ 2

private lemma derivFreqCorr_le_one {n : ℕ} {f : (Fin n → ZMod 2) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h ξ : Fin n → ZMod 2) : derivFreqCorr f h ξ ≤ 1 := by
  dsimp [derivFreqCorr]
  refine pow_le_one₀ (norm_nonneg _) ((norm_expect_le_expect_norm_gu3 Finset.univ _).trans ?_)
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  rw [norm_mul, show ‖(-1 : ℂ) ^ (∑ i : Fin n, x i * ξ i).val‖ = 1 by simp, mul_one]
  exact norm_mulDeriv_le_one hf h x

private lemma exists_freq_eq_charFourierCoeff {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (χ : AddChar (Fin n → ZMod 2) ℂ) :
    ∃ ξ : Fin n → ZMod 2,
      ‖AddChar.charFourierCoeff g χ‖ ^ 2 =
        ‖𝔼 x : Fin n → ZMod 2, g x * (-1 : ℂ) ^ (∑ i : Fin n, x i * ξ i).val‖ ^ 2 := by
  classical
  let ξ : Fin n → ZMod 2 := fun i ↦ if χ (Pi.single i 1) = 1 then 0 else 1
  have h11 : (-1 : ℂ) ≠ 1 := by norm_num
  have hsingle : ∀ i : Fin n, χ (Pi.single i 1) = (-1 : ℂ) ^ (ξ i).val := fun i ↦ by
    have hsq : χ (Pi.single i 1) * χ (Pi.single i 1) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_self_zmod2_vec, AddChar.map_zero_eq_one]
    rcases mul_self_eq_one_iff.mp hsq with h1 | hneg1
    · simp [ξ, h1]
    · simp [ξ, hneg1, h11, zmod2_val_one]
  have hsmul : ∀ (i : Fin n) (a : ZMod 2),
      χ (a • Pi.single i 1) = (-1 : ℂ) ^ (a * ξ i).val := fun i a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · rw [zero_smul, AddChar.map_zero_eq_one, zero_mul, zmod2_val_zero, pow_zero]
    · rw [one_smul, one_mul, hsingle i]
  have hmap_sum : ∀ (s : Finset (Fin n)) (u : Fin n → (Fin n → ZMod 2)),
      χ (∑ i ∈ s, u i) = ∏ i ∈ s, χ (u i) := fun s u ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [AddChar.map_zero_eq_one]
    | cons i t _ ih => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]
  have hchar_eq : ∀ x : Fin n → ZMod 2,
      starRingEnd ℂ (χ x) = (-1 : ℂ) ^ (∑ i : Fin n, x i * ξ i).val := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply]
    have hχx : χ x = (-1 : ℂ) ^ (∑ i : Fin n, x i * ξ i).val := by
      conv_lhs => rw [hx]
      rw [hmap_sum, Finset.prod_congr rfl fun i _ ↦ hsmul i (x i), ← neg_one_pow_zmod2_sum]
    rw [hχx, neg_one_pow_zmod2_conj]
  refine ⟨ξ, ?_⟩
  rw [AddChar.charFourierCoeff_apply]
  congr 2
  exact Finset.expect_congr rfl fun x _ ↦ by rw [hchar_eq x]

private lemma exists_popular_derivative_graph {n : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) {K : ℝ} (hK : 0 < K) (hnorm : 1 / K ≤ gowersNorm 3 f) :
    ∃ (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (A : Finset (Fin n → ZMod 2)),
      (Fintype.card (Fin n → ZMod 2) : ℝ) / (2 * K ^ 8) ≤ (#A : ℝ) ∧
      (∀ h ∈ A, (K ^ 8)⁻¹ / 2 ≤ derivFreqCorr f h (φ h)) ∧
      (K ^ 8)⁻¹ / 2 ≤
        𝔼 h : Fin n → ZMod 2, if h ∈ A then derivFreqCorr f h (φ h) else 0 := by
  classical
  let φ : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun h ↦
    Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (derivFreqCorr f h))
  have hφ_sup : ∀ h : Fin n → ZMod 2,
      Finset.univ.sup' Finset.univ_nonempty (derivFreqCorr f h) = derivFreqCorr f h (φ h) :=
    fun h ↦ (Classical.choose_spec
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (derivFreqCorr f h))).2
  have hu3_eq : (gowersNorm 3 f) ^ 8 =
      𝔼 h : Fin n → ZMod 2, (gowersNorm 2 (mulDeriv h f)) ^ 4 := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, gowersNorm_pow_two_pow (by decide : 1 ≤ 3) f,
      gowersBoxDiag_succ_eq_expect_mulDeriv (by decide : 1 ≤ 2) f]
    have hre : (𝔼 h : Fin n → ZMod 2, gowersBoxDiag 2 (mulDeriv h f)) =
        (((𝔼 h : Fin n → ZMod 2, (gowersBoxDiag 2 (mulDeriv h f)).re) : ℝ) : ℂ) := by
      rw [Complex.ofReal_expect]
      exact Finset.expect_congr rfl fun h _ ↦
        (ofReal_gowersBoxDiag_re (by decide : 1 ≤ 2) (mulDeriv h f)).symm
    rw [hre, Complex.ofReal_re]
    exact Finset.expect_congr rfl fun h _ ↦
      (gowersNorm_pow_two_pow (by decide : 1 ≤ 2) (mulDeriv h f)).symm
  have hu2_le : ∀ h : Fin n → ZMod 2,
      (gowersNorm 2 (mulDeriv h f)) ^ 4 ≤ derivFreqCorr f h (φ h) := fun h ↦ by
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun χ : AddChar (Fin n → ZMod 2) ℂ ↦
        ‖AddChar.charFourierCoeff (mulDeriv h f) χ‖ ^ 2) ≤ derivFreqCorr f h (φ h) := by
      rw [← hφ_sup h]
      refine Finset.sup'_le Finset.univ_nonempty _ fun χ _ ↦ ?_
      obtain ⟨ξ, hξ⟩ := exists_freq_eq_charFourierCoeff (mulDeriv h f) χ
      rw [hξ]; exact Finset.le_sup' (derivFreqCorr f h) (Finset.mem_univ ξ)
    have hl2_le : (𝔼 x : Fin n → ZMod 2, ‖mulDeriv h f x‖ ^ 2) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun x _ ↦
        pow_le_one₀ (norm_nonneg _) (norm_mulDeriv_le_one hf h x)
    refine (AddChar.gowersNorm_two_pow_four_le_sup_mul_expect (mulDeriv h f)).trans ?_
    exact (mul_le_mul hsup_le hl2_le (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _)).trans_eq (mul_one _)
  have hexp_all : (K ^ 8)⁻¹ ≤ 𝔼 h : Fin n → ZMod 2, derivFreqCorr f h (φ h) := by
    have hpow8 : (K ^ 8)⁻¹ ≤ (gowersNorm 3 f) ^ 8 := by
      rw [← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hnorm 8
    exact hpow8.trans (hu3_eq.trans_le (Finset.expect_le_expect fun h _ ↦ hu2_le h))
  let A : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun h ↦ (K ^ 8)⁻¹ / 2 ≤ derivFreqCorr f h (φ h)
  have hsplit : (𝔼 h : Fin n → ZMod 2, derivFreqCorr f h (φ h)) ≤
      (𝔼 h : Fin n → ZMod 2, if h ∈ A then derivFreqCorr f h (φ h) else 0) + (K ^ 8)⁻¹ / 2 := by
    have hpt : ∀ h : Fin n → ZMod 2, derivFreqCorr f h (φ h) ≤
        (if h ∈ A then derivFreqCorr f h (φ h) else 0) + (K ^ 8)⁻¹ / 2 := fun h ↦ by
      by_cases hh : h ∈ A
      · simp only [hh, ↓reduceIte]; linarith [show 0 ≤ (K ^ 8)⁻¹ / 2 by positivity]
      · simp only [hh, ↓reduceIte, zero_add]
        have hlt : ¬ (K ^ 8)⁻¹ / 2 ≤ derivFreqCorr f h (φ h) := fun hge ↦
          hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hge⟩)
        linarith
    exact (Finset.expect_le_expect fun h _ ↦ hpt h).trans_eq
      ((Finset.expect_add_distrib _ _ _).trans
        (by rw [Finset.expect_const Finset.univ_nonempty]))
  have hA_exp : (K ^ 8)⁻¹ / 2 ≤
      𝔼 h : Fin n → ZMod 2, if h ∈ A then derivFreqCorr f h (φ h) else 0 := by linarith
  have hA_card : (Fintype.card (Fin n → ZMod 2) : ℝ) / (2 * K ^ 8) ≤ (#A : ℝ) := by
    have hle_ind : (𝔼 h : Fin n → ZMod 2, if h ∈ A then derivFreqCorr f h (φ h) else 0) ≤
        (#A : ℝ) / (Fintype.card (Fin n → ZMod 2) : ℝ) := by
      refine (Finset.expect_le_expect (g := fun h ↦ if h ∈ A then (1 : ℝ) else 0) fun h _ ↦ ?_
        ).trans_eq ?_
      · split_ifs
        · exact derivFreqCorr_le_one hf h (φ h)
        · exact le_refl 0
      · have hfilt : Finset.univ.filter (fun h ↦ h ∈ A) = A := by ext h; simp
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
    have hratio : (K ^ 8)⁻¹ / 2 ≤ (#A : ℝ) / (Fintype.card (Fin n → ZMod 2) : ℝ) :=
      hA_exp.trans hle_ind
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → ZMod 2) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hcard_pos] at hratio
    calc
      (Fintype.card (Fin n → ZMod 2) : ℝ) / (2 * K ^ 8)
        = ((K ^ 8)⁻¹ / 2) * (Fintype.card (Fin n → ZMod 2) : ℝ) := by field_simp
      _ ≤ (#A : ℝ) := hratio
  exact ⟨φ, A, hA_card, fun h hh ↦ (Finset.mem_filter.mp hh).2, hA_exp⟩

private lemma derivFreqCorr_parallelogram_eq {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (h ξ : Fin n → ZMod 2) :
    ((derivFreqCorr f h ξ : ℝ) : ℂ) =
      𝔼 x : Fin n → ZMod 2, 𝔼 k : Fin n → ZMod 2,
        mulDeriv k f x *
          (starRingEnd ℂ (mulDeriv k f (x + h)) *
            (-1 : ℂ) ^ (∑ i : Fin n, k i * ξ i).val) := by
  dsimp only [derivFreqCorr]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  have hreidx : ∀ x : Fin n → ZMod 2,
      starRingEnd ℂ
        (𝔼 x' : Fin n → ZMod 2, mulDeriv h f x' * (-1 : ℂ) ^ (∑ i : Fin n, x' i * ξ i).val) =
      𝔼 k : Fin n → ZMod 2, starRingEnd ℂ
        (mulDeriv h f (x + k) * (-1 : ℂ) ^ (∑ i : Fin n, (x + k) i * ξ i).val) := fun x ↦ by
    rw [map_expect]
    exact (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
  conv_lhs =>
    rw [Finset.expect_mul]
    arg 2; ext x
    rw [hreidx x, Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun k _ ↦ ?_
  have hexp : ∑ i : Fin n, x i * ξ i + ∑ i : Fin n, (x + k) i * ξ i =
      ∑ i : Fin n, k i * ξ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    calc
      x i * ξ i + (x i + k i) * ξ i = (x i + x i + k i) * ξ i := by ring
      _ = k i * ξ i := by rw [add_self_zmod2_vec, zero_add]
  simp only [mulDeriv_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    neg_one_pow_zmod2_conj]
  rw [show (x + k) + h = (x + h) + k by abel]
  calc
    (f (x + h) * starRingEnd ℂ (f x) * (-1 : ℂ) ^ (∑ i, x i * ξ i).val) *
        (starRingEnd ℂ (f ((x + h) + k)) * f (x + k) *
          (-1 : ℂ) ^ (∑ i, (x + k) i * ξ i).val)
      = (f (x + k) * starRingEnd ℂ (f x)) *
          (starRingEnd ℂ (f ((x + h) + k)) * f (x + h) *
            ((-1 : ℂ) ^ (∑ i, x i * ξ i).val *
              (-1 : ℂ) ^ (∑ i, (x + k) i * ξ i).val)) := by ring
    _ = _ := by rw [← neg_one_pow_zmod2_add, hexp]

private lemma expect_norm_sq_shift_sum_eq {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (A : Finset (Fin n → ZMod 2))
    (k : Fin n → ZMod 2) :
    (((𝔼 x : Fin n → ZMod 2,
        ‖𝔼 h : Fin n → ZMod 2, if h ∈ A then
            g (x + h) * (-1 : ℂ) ^ (∑ i : Fin n, k i * φ h i).val else 0‖ ^ 2) : ℝ) : ℂ) =
      𝔼 s : Fin n → ZMod 2,
        (𝔼 z : Fin n → ZMod 2, g z * starRingEnd ℂ (g (z + s))) *
          (𝔼 h₁ : Fin n → ZMod 2, if h₁ ∈ A ∧ h₁ + s ∈ A then
              (-1 : ℂ) ^ (∑ i : Fin n, k i * (φ h₁ + φ (h₁ + s)) i).val else 0) := by
  rw [Complex.ofReal_expect]
  have hsq : ∀ x : Fin n → ZMod 2,
      ((‖𝔼 h : Fin n → ZMod 2, if h ∈ A then
          g (x + h) * (-1 : ℂ) ^ (∑ i : Fin n, k i * φ h i).val else 0‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h₁ : Fin n → ZMod 2, 𝔼 h₂ : Fin n → ZMod 2,
        if h₁ ∈ A ∧ h₂ ∈ A then
          (g (x + h₁) * starRingEnd ℂ (g (x + h₂))) *
            (-1 : ℂ) ^ (∑ i : Fin n, k i * (φ h₁ + φ h₂) i).val
        else 0 := fun x ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Finset.expect_mul]
    refine Finset.expect_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun h₂ _ ↦ ?_
    by_cases hh₁ : h₁ ∈ A <;> by_cases hh₂ : h₂ ∈ A
    · simp only [hh₁, hh₂, and_self, ↓reduceIte, map_mul, neg_one_pow_zmod2_conj]
      have hexp : ∑ i : Fin n, k i * φ h₁ i + ∑ i : Fin n, k i * φ h₂ i =
          ∑ i : Fin n, k i * (φ h₁ + φ h₂) i := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      calc
        (g (x + h₁) * (-1 : ℂ) ^ (∑ i, k i * φ h₁ i).val) *
            (starRingEnd ℂ (g (x + h₂)) * (-1 : ℂ) ^ (∑ i, k i * φ h₂ i).val)
          = (g (x + h₁) * starRingEnd ℂ (g (x + h₂))) *
              ((-1 : ℂ) ^ (∑ i, k i * φ h₁ i).val *
                (-1 : ℂ) ^ (∑ i, k i * φ h₂ i).val) := by ring
        _ = _ := by rw [← neg_one_pow_zmod2_add, hexp]
    · simp [hh₁, hh₂]
    · simp [hh₁, hh₂]
    · simp [hh₁, hh₂]
  simp_rw [hsq]
  rw [Finset.expect_comm]
  conv_lhs =>
    arg 2; ext h₁
    rw [Finset.expect_comm]
    rw [← Fintype.expect_equiv (Equiv.addLeft h₁)
      (fun s : Fin n → ZMod 2 ↦ 𝔼 x : Fin n → ZMod 2,
        if h₁ ∈ A ∧ h₁ + s ∈ A then
          (g (x + h₁) * starRingEnd ℂ (g (x + (h₁ + s)))) *
            (-1 : ℂ) ^ (∑ i : Fin n, k i * (φ h₁ + φ (h₁ + s)) i).val
        else 0)
      _ (fun _ ↦ rfl)]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun h₁ _ ↦ ?_
  by_cases hh : h₁ ∈ A ∧ h₁ + s ∈ A
  · rcases hh with ⟨hh₁, hh₁s⟩
    simp only [hh₁, hh₁s, and_self, ↓reduceIte]
    rw [← Finset.expect_mul]
    congr 1
    refine (Fintype.expect_equiv (Equiv.addRight h₁)
      (fun z : Fin n → ZMod 2 ↦ g ((z + h₁) + h₁) * starRingEnd ℂ (g ((z + h₁) + (h₁ + s))))
      _ (fun _ ↦ rfl)).symm.trans (Finset.expect_congr rfl fun z _ ↦ ?_)
    have hz1 : (z + h₁) + h₁ = z := by rw [add_assoc, add_self_zmod2_vec, add_zero]
    have hz2 : (z + h₁) + (h₁ + s) = z + s := by
      calc
        (z + h₁) + (h₁ + s) = z + s + (h₁ + h₁) := by abel
        _ = z + s := by rw [add_self_zmod2_vec, add_zero]
    rw [hz1, hz2]
  · simp [hh]

private lemma expect_orthog_le_addEnergy_graph {n : ℕ}
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (A : Finset (Fin n → ZMod 2))
    {μ : ℝ} (hcs2 : μ ^ 4 ≤ 𝔼 s : Fin n → ZMod 2, 𝔼 k : Fin n → ZMod 2,
      ‖𝔼 h₁ : Fin n → ZMod 2, if h₁ ∈ A ∧ h₁ + s ∈ A then
          (-1 : ℂ) ^ (∑ i : Fin n, k i * (φ h₁ + φ (h₁ + s)) i).val else 0‖ ^ 2) :
    μ ^ 4 * (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 ≤
      (E[A.image (fun h ↦ (h, φ h))] : ℝ) := by
  classical
  let R : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ := fun s k ↦
    𝔼 h₁ : Fin n → ZMod 2, if h₁ ∈ A ∧ h₁ + s ∈ A then
      (-1 : ℂ) ^ (∑ i : Fin n, k i * (φ h₁ + φ (h₁ + s)) i).val else 0
  have horth_s : ∀ s : Fin n → ZMod 2, (𝔼 k : Fin n → ZMod 2, ‖R s k‖ ^ 2) =
      𝔼 h₁ : Fin n → ZMod 2, 𝔼 h₃ : Fin n → ZMod 2,
        if (h₁ ∈ A ∧ h₁ + s ∈ A) ∧ (h₃ ∈ A ∧ h₃ + s ∈ A) ∧
            φ h₁ + φ (h₁ + s) + φ h₃ + φ (h₃ + s) = 0 then (1 : ℝ) else 0 := fun s ↦ by
    refine Complex.ofReal_inj.mp ?_
    rw [Complex.ofReal_expect, Complex.ofReal_expect]
    have hR_sq : ∀ k : Fin n → ZMod 2, ((‖R s k‖ ^ 2 : ℝ) : ℂ) =
        𝔼 h₁ : Fin n → ZMod 2, 𝔼 h₃ : Fin n → ZMod 2,
          if (h₁ ∈ A ∧ h₁ + s ∈ A) ∧ (h₃ ∈ A ∧ h₃ + s ∈ A) then
            (-1 : ℂ) ^ (∑ i : Fin n,
              k i * (φ h₁ + φ (h₁ + s) + φ h₃ + φ (h₃ + s)) i).val
          else 0 := fun k ↦ by
      dsimp [R]; rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Finset.expect_mul]
      refine Finset.expect_congr rfl fun h₁ _ ↦ ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun h₃ _ ↦ ?_
      by_cases hh₁ : h₁ ∈ A ∧ h₁ + s ∈ A <;> by_cases hh₃ : h₃ ∈ A ∧ h₃ + s ∈ A
      · simp only [hh₁, hh₃, and_self, ↓reduceIte, neg_one_pow_zmod2_conj,
          ← neg_one_pow_zmod2_add]
        congr 2
        simp only [mul_add, Finset.sum_add_distrib, add_assoc]
      · simp [hh₁, hh₃]
      · simp [hh₁, hh₃]
      · simp [hh₁, hh₃]
    simp_rw [hR_sq]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.expect_comm, Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun h₃ _ ↦ ?_
    by_cases hh : (h₁ ∈ A ∧ h₁ + s ∈ A) ∧ (h₃ ∈ A ∧ h₃ + s ∈ A)
    · rcases hh with ⟨⟨hh₁, hh₁s⟩, hh₃, hh₃s⟩
      simp only [hh₁, hh₁s, hh₃, hh₃s, and_self, true_and, ↓reduceIte]
      rw [expect_neg_one_pow_dot_zmod2]
      split_ifs <;> simp
    · have hh' : ¬ ((h₁ ∈ A ∧ h₁ + s ∈ A) ∧ (h₃ ∈ A ∧ h₃ + s ∈ A) ∧
          φ h₁ + φ (h₁ + s) + φ h₃ + φ (h₃ + s) = 0) := fun h ↦ hh ⟨h.1, h.2.1⟩
      simp [hh, hh']
  change μ ^ 4 ≤ 𝔼 s : Fin n → ZMod 2, 𝔼 k : Fin n → ZMod 2, ‖R s k‖ ^ 2 at hcs2
  simp_rw [horth_s] at hcs2
  let Q := (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2))).filter
    fun t ↦ (t.2.1 ∈ A ∧ t.2.1 + t.1 ∈ A) ∧ (t.2.2 ∈ A ∧ t.2.2 + t.1 ∈ A) ∧
      φ t.2.1 + φ (t.2.1 + t.1) + φ t.2.2 + φ (t.2.2 + t.1) = 0
  have hQ_sum : (∑ s : Fin n → ZMod 2, ∑ h₁ : Fin n → ZMod 2, ∑ h₃ : Fin n → ZMod 2,
      if (h₁ ∈ A ∧ h₁ + s ∈ A) ∧ (h₃ ∈ A ∧ h₃ + s ∈ A) ∧
          φ h₁ + φ (h₁ + s) + φ h₃ + φ (h₃ + s) = 0 then (1 : ℝ) else 0) = (#Q : ℝ) := by
    have h1 : (#Q : ℝ) = ∑ t : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
        if (t.2.1 ∈ A ∧ t.2.1 + t.1 ∈ A) ∧ (t.2.2 ∈ A ∧ t.2.2 + t.1 ∈ A) ∧
            φ t.2.1 + φ (t.2.1 + t.1) + φ t.2.2 + φ (t.2.2 + t.1) = 0 then (1 : ℝ) else 0 := by
      dsimp only [Q]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [h1, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.univ_product_univ, Finset.sum_product]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3
  have hQ_lb : μ ^ 4 * (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 ≤ (#Q : ℝ) := by
    simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div] at hcs2
    rw [hQ_sum, div_div, div_div, show (Fintype.card (Fin n → ZMod 2) : ℝ) *
        ((Fintype.card (Fin n → ZMod 2) : ℝ) * (Fintype.card (Fin n → ZMod 2) : ℝ)) =
        (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 by ring] at hcs2
    exact (le_div_iff₀ hcard_pos).mp hcs2
  let Γ := A.image (fun h ↦ (h, φ h))
  have hQ_le_E : #Q ≤ E[Γ] := by
    rw [Finset.addEnergy]
    refine Finset.card_le_card_of_injOn
      (fun t ↦ (((t.2.1, φ t.2.1), (t.2.1 + t.1, φ (t.2.1 + t.1))),
        ((t.2.2 + t.1, φ (t.2.2 + t.1)), (t.2.2, φ t.2.2)))) ?_ ?_
    · rintro ⟨s, h₁, h₃⟩ ht
      obtain ⟨_, ⟨hh₁, hh₁s⟩, ⟨hh₃, hh₃s⟩, hz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product]
      refine ⟨⟨⟨Finset.mem_image_of_mem _ hh₁, Finset.mem_image_of_mem _ hh₁s⟩,
        Finset.mem_image_of_mem _ hh₃s, Finset.mem_image_of_mem _ hh₃⟩,
        Prod.ext (by dsimp only [Prod.fst_add]; abel) ?_⟩
      dsimp only [Prod.snd_add]
      calc
        φ h₁ + φ (h₃ + s)
          = φ h₁ + φ (h₃ + s) + (φ h₁ + φ (h₁ + s) + φ h₃ + φ (h₃ + s)) := by rw [hz, add_zero]
        _ = φ (h₁ + s) + φ h₃ + (φ h₁ + φ h₁) + (φ (h₃ + s) + φ (h₃ + s)) := by abel
        _ = φ (h₁ + s) + φ h₃ := by
            rw [add_self_zmod2_vec, add_self_zmod2_vec, add_zero, add_zero]
    · rintro ⟨s, h₁, h₃⟩ _ ⟨s', h₁', h₃'⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨⟨rfl, _⟩, h1s, _⟩, _, rfl, _⟩ := heq
      have hs : s = s' := by
        calc
          s = h₁ + (h₁ + s) := by rw [← add_assoc, add_self_zmod2_vec, zero_add]
          _ = h₁ + (h₁ + s') := by rw [h1s]
          _ = s' := by rw [← add_assoc, add_self_zmod2_vec, zero_add]
      subst hs; rfl
  exact hQ_lb.trans (Nat.cast_le.mpr hQ_le_E)

private lemma addEnergy_derivative_graph_ge {n : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 𝔼 h : Fin n → ZMod 2, if h ∈ A then derivFreqCorr f h (φ h) else 0) :
    μ ^ 4 * (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 ≤
      (E[A.image (fun h ↦ (h, φ h))] : ℝ) := by
  classical
  let M : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ := fun k x ↦
    𝔼 h : Fin n → ZMod 2, if h ∈ A then
      starRingEnd ℂ (mulDeriv k f (x + h)) * (-1 : ℂ) ^ (∑ i : Fin n, k i * φ h i).val else 0
  have hcs1 : μ ^ 2 ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, ‖M k x‖ ^ 2 := by
    let S₁ : ℝ := 𝔼 h : Fin n → ZMod 2, if h ∈ A then derivFreqCorr f h (φ h) else 0
    have hS₁_id : (S₁ : ℂ) =
        𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, mulDeriv k f x * M k x := by
      dsimp only [S₁]; rw [Complex.ofReal_expect]
      have hite_c : ∀ h : Fin n → ZMod 2,
          (((if h ∈ A then derivFreqCorr f h (φ h) else 0 : ℝ)) : ℂ) =
          𝔼 x : Fin n → ZMod 2, 𝔼 k : Fin n → ZMod 2,
            mulDeriv k f x * (if h ∈ A then
              starRingEnd ℂ (mulDeriv k f (x + h)) *
                (-1 : ℂ) ^ (∑ i : Fin n, k i * φ h i).val else 0) := fun h ↦ by
        by_cases hh : h ∈ A
        · simp only [hh, ↓reduceIte]; exact derivFreqCorr_parallelogram_eq f h (φ h)
        · simp [hh]
      simp_rw [hite_c]
      rw [Finset.expect_comm]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.expect_comm]
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun k _ ↦ Finset.expect_congr rfl fun x _ ↦ by
        rw [← Finset.mul_expect]
    have hS₁_le : S₁ ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, ‖M k x‖ := by
      calc
        S₁ = ‖(S₁ : ℂ)‖ := (Complex.norm_of_nonneg (hμ0.trans hμ)).symm
        _ ≤ 𝔼 k : Fin n → ZMod 2, ‖𝔼 x : Fin n → ZMod 2, mulDeriv k f x * M k x‖ := by
            rw [hS₁_id]; exact norm_expect_le_expect_norm_gu3 Finset.univ _
        _ ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, ‖mulDeriv k f x * M k x‖ :=
            Finset.expect_le_expect fun k _ ↦ norm_expect_le_expect_norm_gu3 Finset.univ _
        _ ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, ‖M k x‖ :=
            Finset.expect_le_expect fun k _ ↦ Finset.expect_le_expect fun x _ ↦ by
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_right (norm_mulDeriv_le_one hf k x)
                (norm_nonneg _)).trans_eq (one_mul _)
    refine (pow_le_pow_left₀ hμ0 (hμ.trans hS₁_le) 2).trans ?_
    have hsq1 : (𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, ‖M k x‖) ^ 2 ≤
        𝔼 k : Fin n → ZMod 2, (𝔼 x : Fin n → ZMod 2, ‖M k x‖) ^ 2 := by
      simpa using Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod 2))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ 𝔼 x : Fin n → ZMod 2, ‖M k x‖)
    refine hsq1.trans (Finset.expect_le_expect fun k _ ↦ ?_)
    simpa using Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod 2))
      (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖M k x‖)
  let R : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ := fun s k ↦
    𝔼 h₁ : Fin n → ZMod 2, if h₁ ∈ A ∧ h₁ + s ∈ A then
      (-1 : ℂ) ^ (∑ i : Fin n, k i * (φ h₁ + φ (h₁ + s)) i).val else 0
  have hcs2 : μ ^ 4 ≤ 𝔼 s : Fin n → ZMod 2, 𝔼 k : Fin n → ZMod 2, ‖R s k‖ ^ 2 := by
    let S₂ : ℝ := 𝔼 k : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2, ‖M k x‖ ^ 2
    have hS₂_le : S₂ ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2, ‖R s k‖ := by
      have hS₂_nn : 0 ≤ S₂ :=
        Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
      have hS₂_id : (S₂ : ℂ) = 𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2,
          (𝔼 z : Fin n → ZMod 2,
            starRingEnd ℂ (mulDeriv k f z) *
              starRingEnd ℂ (starRingEnd ℂ (mulDeriv k f (z + s)))) * R s k := by
        dsimp [S₂]; rw [Complex.ofReal_expect]
        exact Finset.expect_congr rfl fun k _ ↦
          expect_norm_sq_shift_sum_eq (fun z ↦ starRingEnd ℂ (mulDeriv k f z)) φ A k
      calc
        S₂ = ‖(S₂ : ℂ)‖ := (Complex.norm_of_nonneg hS₂_nn).symm
        _ ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2,
              ‖(𝔼 z : Fin n → ZMod 2,
                starRingEnd ℂ (mulDeriv k f z) *
                  starRingEnd ℂ (starRingEnd ℂ (mulDeriv k f (z + s)))) * R s k‖ := by
            rw [hS₂_id]
            exact (norm_expect_le_expect_norm_gu3 Finset.univ _).trans
              (Finset.expect_le_expect fun k _ ↦ norm_expect_le_expect_norm_gu3 Finset.univ _)
        _ ≤ 𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2, ‖R s k‖ :=
            Finset.expect_le_expect fun k _ ↦ Finset.expect_le_expect fun s _ ↦ by
              rw [norm_mul]
              have hΨ : ‖𝔼 z : Fin n → ZMod 2,
                  starRingEnd ℂ (mulDeriv k f z) *
                    starRingEnd ℂ (starRingEnd ℂ (mulDeriv k f (z + s)))‖ ≤ 1 := by
                refine (norm_expect_le_expect_norm_gu3 Finset.univ _).trans
                  (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
                simp only [norm_mul, Complex.norm_conj]
                exact (mul_le_mul (norm_mulDeriv_le_one hf k z)
                  (norm_mulDeriv_le_one hf k (z + s)) (norm_nonneg _) zero_le_one).trans_eq
                  (one_mul 1)
              exact (mul_le_mul_of_nonneg_right hΨ (norm_nonneg _)).trans_eq (one_mul _)
    have hpow4 : μ ^ 4 ≤ (𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2, ‖R s k‖) ^ 2 := by
      rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg μ) (hcs1.trans hS₂_le) 2
    have hsq2 : (𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2, ‖R s k‖) ^ 2 ≤
        𝔼 k : Fin n → ZMod 2, 𝔼 s : Fin n → ZMod 2, ‖R s k‖ ^ 2 := by
      refine (show _ ≤ 𝔼 k : Fin n → ZMod 2, (𝔼 s : Fin n → ZMod 2, ‖R s k‖) ^ 2 by
        simpa using Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod 2))
          (fun _ ↦ (1 : ℝ)) (fun k ↦ 𝔼 s : Fin n → ZMod 2, ‖R s k‖)).trans
        (Finset.expect_le_expect fun k _ ↦ ?_)
      simpa using Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod 2))
        (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖R s k‖)
    exact (hpow4.trans hsq2).trans_eq (by rw [Finset.expect_comm])
  exact expect_orthog_le_addEnergy_graph φ A hcs2

private lemma rpow_bound_u3_inverse {C' K : ℝ} (hK1 : 1 ≤ K) :
    let K₂ : ℝ := (2 : ℝ) ^ 56 * K ^ 256
    let δ : ℝ := (256 * K ^ 40 * K₂ ^ C')⁻¹
    let γ' : ℝ := (2 : ℝ) ^ (-(18 + 112 * C')) * K ^ (-(88 + 512 * C'))
    0 < γ' ∧ γ' ≤ δ ^ 2 * ((K ^ 8)⁻¹ / 2) ∧
      (2 : ℝ) ^ (-(48 + 280 * C')) * K ^ (-(220 + 1280 * C')) =
        (1 / 8 : ℝ) * γ' ^ ((5 : ℝ) / 2) := by
  intro K₂ δ γ'
  have hK_pos : 0 < K := by linarith
  have hγ'_pos : 0 < γ' :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hK_pos _)
  have hK₂_pow : K₂ ^ C' = (2 : ℝ) ^ (56 * C') * K ^ (256 * C') := by
    dsimp [K₂]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 56,
      ← Real.rpow_natCast K 256, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hK_pos.le]
    norm_num
  have hdenom : 256 * K ^ 40 * K₂ ^ C' = (2 : ℝ) ^ (8 + 56 * C') * K ^ (40 + 256 * C') := by
    have hfront : (256 : ℝ) * K ^ 40 = (2 : ℝ) ^ (8 : ℝ) * K ^ (40 : ℝ) := by
      rw [← Real.rpow_natCast K 40]; norm_num
    rw [hfront, hK₂_pow]
    calc
      (2 : ℝ) ^ (8 : ℝ) * K ^ (40 : ℝ) * ((2 : ℝ) ^ (56 * C') * K ^ (256 * C'))
        = ((2 : ℝ) ^ (8 : ℝ) * (2 : ℝ) ^ (56 * C')) * (K ^ (40 : ℝ) * K ^ (256 * C')) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num), ← Real.rpow_add hK_pos]
  have hδ_eq : δ = (2 : ℝ) ^ (-(8 + 56 * C')) * K ^ (-(40 + 256 * C')) := by
    dsimp [δ]; rw [hdenom, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hK_pos.le]
  have hrhs_eq : δ ^ 2 * ((K ^ 8)⁻¹ / 2) =
      (2 : ℝ) ^ (-(17 + 112 * C')) * K ^ (-(88 + 512 * C')) := by
    have hK8 : (K ^ 8)⁻¹ = K ^ (-8 : ℝ) := by
      rw [← Real.rpow_natCast K 8, ← Real.rpow_neg hK_pos.le]; norm_num
    have hhalf : ((2 : ℝ)⁻¹) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hδ_eq, sq, div_eq_mul_inv, hK8, hhalf]
    calc
      ((2 : ℝ) ^ (-(8 + 56 * C')) * K ^ (-(40 + 256 * C'))) *
          ((2 : ℝ) ^ (-(8 + 56 * C')) * K ^ (-(40 + 256 * C'))) *
          (K ^ (-8 : ℝ) * (2 : ℝ) ^ (-1 : ℝ))
        = ((2 : ℝ) ^ (-(8 + 56 * C')) * (2 : ℝ) ^ (-(8 + 56 * C')) * (2 : ℝ) ^ (-1 : ℝ)) *
            (K ^ (-(40 + 256 * C')) * K ^ (-(40 + 256 * C')) * K ^ (-8 : ℝ)) := by ring
      _ = _ := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
          congr 1 <;> congr 1 <;> ring
  refine ⟨hγ'_pos, ?_, ?_⟩
  · rw [hrhs_eq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK_pos.le _)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · dsimp [γ']
    have h18 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
    rw [h18, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK_pos.le _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hK_pos.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num)]
    congr 1 <;> congr 1 <;> ring

/-- **Green–Tao–Lovett–Samorodnitsky Polynomial $U^3(\mathbb{F}_2^n)$ Inverse Theorem from
Marton's PFR** (Green–Tao, *Math. Proc. Cambridge Philos. Soc.* **149** (2010), 1–19; Lovett,
*Combinatorica* **32** (2012), 607–618; Samorodnitsky, *Proc. 39th ACM STOC* (2007), 506–515): if
`C : ℝ` is a Marton polynomial Freiman–Ruzsa exponent (`ZMod.IsMartonPFRExponent C`), then there
exist constants `c > 0` and `C₅ > 0` forming a polynomial $U^3(\mathbb{F}_2^n)$ inverse exponent
pair (`AddCommGroup.IsGowersU3InverseExponent c C₅`), proved under standard Lean axioms. -/
theorem green_tao_lovett_samorodnitsky_u3_inverse_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ c C₅ : ℝ, 0 < c ∧ 0 < C₅ ∧ AddCommGroup.IsGowersU3InverseExponent c C₅ := by
  classical
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hPFR' : ZMod.IsMartonPFRExponent C' := ZMod.IsMartonPFRExponent.mono (le_max_left C 1) hPFR
  let c : ℝ := (2 : ℝ) ^ (-(48 + 280 * C'))
  let C₅ : ℝ := 220 + 1280 * C'
  refine ⟨c, C₅, Real.rpow_pos_of_pos (by norm_num) _, by dsimp [C₅]; linarith, ?_⟩
  intro n f hf K hK hnorm
  have hK1 : 1 ≤ K :=
    one_le_of_norm_le_one_of_one_div_le_gowersNorm (by decide : 1 ≤ 3) hf hK hnorm
  obtain ⟨φ, A, hA_card, hA_mem, hA_exp⟩ := exists_popular_derivative_graph hf hK hnorm
  have hE_raw := addEnergy_derivative_graph_ge hf φ A (by positivity) hA_exp
  have hE_Γ : (#(A.image (fun h ↦ (h, φ h))) : ℝ) ^ 3 / (16 * K ^ 32) ≤
      (E[A.image (fun h ↦ (h, φ h))] : ℝ) := by
    have hcard_le : (#(A.image (fun h ↦ (h, φ h))) : ℝ) ≤
        (Fintype.card (Fin n → ZMod 2) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_le_univ A))
    have hcube_le : (#(A.image (fun h ↦ (h, φ h))) : ℝ) ^ 3 ≤
        (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 3
    calc
      (#(A.image (fun h ↦ (h, φ h))) : ℝ) ^ 3 / (16 * K ^ 32)
        = (((K ^ 8)⁻¹ / 2) ^ 4) * (#(A.image (fun h ↦ (h, φ h))) : ℝ) ^ 3 := by ring
      _ ≤ (((K ^ 8)⁻¹ / 2) ^ 4) * (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube_le (by positivity)
      _ ≤ _ := hE_raw
  have hK₁_ge : (1 : ℝ) ≤ 16 * K ^ 32 := by
    have hpow : (1 : ℝ) ≤ K ^ 32 := one_le_pow₀ hK1
    linarith
  have hA_card' : (2 * K ^ 8)⁻¹ * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A : ℝ) := by
    rwa [inv_mul_eq_div]
  obtain ⟨L, c₀, A₁, hA₁_sub, hA₁_card, hA₁_eq⟩ :=
    hPFR'.exists_affine_agreement_of_graph_addEnergy φ A (by positivity) hK₁_ge hA_card' hE_Γ
  let K₂ : ℝ := (2 : ℝ) ^ 56 * K ^ 256
  let δ : ℝ := (256 * K ^ 40 * K₂ ^ C')⁻¹
  have hδ_eq : (2 * K ^ 8)⁻¹ / (8 * (16 * K ^ 32) * ((4096 * (16 * K ^ 32) ^ 4) ^ 2) ^ C') = δ := by
    have hK₂_eq : (4096 * (16 * K ^ 32) ^ 4) ^ 2 = K₂ := by dsimp [K₂]; ring
    rw [hK₂_eq]
    dsimp [δ]; field_simp; ring
  rw [hδ_eq] at hA₁_card
  have hcorr_aff : δ ^ 2 * ((K ^ 8)⁻¹ / 2) ≤
      𝔼 h : Fin n → ZMod 2, derivFreqCorr f h (L h + c₀) := by
    have hpt : ∀ h : Fin n → ZMod 2,
        (if h ∈ A₁ then (K ^ 8)⁻¹ / 2 else 0) ≤ derivFreqCorr f h (L h + c₀) := fun h ↦ by
      by_cases hh : h ∈ A₁
      · simp only [hh, ↓reduceIte, ← hA₁_eq h hh]
        exact hA_mem h (hA₁_sub hh)
      · simp only [hh, ↓reduceIte]; exact sq_nonneg _
    have hexp_A₁ : (𝔼 h : Fin n → ZMod 2, if h ∈ A₁ then (K ^ 8)⁻¹ / 2 else 0) =
        ((#A₁ : ℝ) / (Fintype.card (Fin n → ZMod 2) : ℝ)) * ((K ^ 8)⁻¹ / 2) := by
      have hfilt : Finset.univ.filter (fun h ↦ h ∈ A₁) = A₁ := by ext h; simp
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hfilt, mul_div_right_comm]
    have hratio : δ ^ 2 ≤ (#A₁ : ℝ) / (Fintype.card (Fin n → ZMod 2) : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hA₁_card
    exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans
      (hexp_A₁.symm.trans_le (Finset.expect_le_expect fun h _ ↦ hpt h))
  obtain ⟨hγ'_pos, hγ'_le, hc_eq⟩ := rpow_bound_u3_inverse (C' := C') hK1
  have hcorr_γ' : (2 : ℝ) ^ (-(18 + 112 * C')) * K ^ (-(88 + 512 * C')) ≤
      𝔼 h : Fin n → ZMod 2,
        ‖𝔼 x : Fin n → ZMod 2, mulDeriv h f x *
          (-1 : ℂ) ^ (∑ i : Fin n, x i * (L h i + c₀ i)).val‖ ^ 2 :=
    hγ'_le.trans hcorr_aff
  obtain ⟨P, hP_deg, hP_corr⟩ :=
    exists_quadratic_mvPolynomial_of_expect_mulDeriv_affine hf L c₀ hγ'_pos hcorr_γ'
  refine ⟨P, hP_deg, ?_⟩
  have hgoal_eq : c * K ^ (-C₅) =
      (1 / 8 : ℝ) * ((2 : ℝ) ^ (-(18 + 112 * C')) * K ^ (-(88 + 512 * C'))) ^ ((5 : ℝ) / 2) := by
    dsimp [c, C₅]; exact hc_eq
  rw [hgoal_eq]
  refine hP_corr.trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card, card_pi_zmod2_complex, div_eq_inv_mul]

/-- Normalized-sum form of the polynomial $U^3(\mathbb{F}_2^n)$ inverse theorem under
`ZMod.IsMartonPFRExponent C`:
`c * K ^ (-C₅) ≤ ‖((2 : ℂ) ^ n)⁻¹ * ∑ x, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖`
for some `P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, proved under standard Lean
axioms. -/
theorem exists_quadratic_mvPolynomial_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ c C₅ : ℝ, 0 < c ∧ 0 < C₅ ∧
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ AddCommGroup.gowersNorm 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * K ^ (-C₅) ≤
              ‖((2 : ℂ) ^ n)⁻¹ *
                ∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖ := by
  exact green_tao_lovett_samorodnitsky_u3_inverse_of_marton_pfr hPFR

/-- Expectation form of the polynomial $U^3(\mathbb{F}_2^n)$ inverse theorem under
`ZMod.IsMartonPFRExponent C`:
`c * K ^ (-C₅) ≤ ‖𝔼 x, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖` for some
`P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, proved under standard Lean axioms. -/
theorem exists_quadratic_mvPolynomial_expect_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ c C₅ : ℝ, 0 < c ∧ 0 < C₅ ∧
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ AddCommGroup.gowersNorm 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * K ^ (-C₅) ≤
              ‖𝔼 x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖ := by
  obtain ⟨c, C₅, hc, hC₅, hinv⟩ := green_tao_lovett_samorodnitsky_u3_inverse_of_marton_pfr hPFR
  refine ⟨c, C₅, hc, hC₅, fun {n} f hf {K} hK hnorm ↦ ?_⟩
  obtain ⟨P, hP_deg, hP_corr⟩ := hinv f hf hK hnorm
  refine ⟨P, hP_deg, hP_corr.trans_eq ?_⟩
  rw [Fintype.expect_eq_sum_div_card, card_pi_zmod2_complex, div_eq_inv_mul]

/-- Unnormalized-sum form of the polynomial $U^3(\mathbb{F}_2^n)$ inverse theorem under
`ZMod.IsMartonPFRExponent C`:
`c * (2 : ℝ) ^ n * K ^ (-C₅) ≤ ‖∑ x, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖` for some
`P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2`, proved under standard Lean axioms. -/
theorem exists_quadratic_mvPolynomial_sum_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ c C₅ : ℝ, 0 < c ∧ 0 < C₅ ∧
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ ⦃K : ℝ⦄, 0 < K → 1 / K ≤ AddCommGroup.gowersNorm 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * (2 : ℝ) ^ n * K ^ (-C₅) ≤
              ‖∑ x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ ZMod.val (MvPolynomial.eval x P)‖ := by
  obtain ⟨c, C₅, hc, hC₅, hinv⟩ := green_tao_lovett_samorodnitsky_u3_inverse_of_marton_pfr hPFR
  refine ⟨c, C₅, hc, hC₅, fun {n} f hf {K} hK hnorm ↦ ?_⟩
  obtain ⟨P, hP_deg, hP_corr⟩ := hinv f hf hK hnorm
  refine ⟨P, hP_deg, ?_⟩
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat] at hP_corr
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hmul := mul_le_mul_of_nonneg_left hP_corr hpos.le
  rw [mul_inv_cancel_left₀ hpos.ne'] at hmul
  linarith

end InverseFromMarton

end AddCommGroup
