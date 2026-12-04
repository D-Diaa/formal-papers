module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift

/-!
# Generalized Jacobi Polynomials

Defines the generalized Jacobi polynomials $J_n^{\alpha,\beta}(X) \in K[X]$ (Guo–Shen–Wang) over
any characteristic-zero field `K`, resolving the degenerate `(-1, -1, 1)` case of
`Polynomial.jacobiPoly` to `X`. Establishes functoriality, degree bounds, reflection symmetry,
leading-coefficient positivity and exact degree `n` for `-1 ≤ α` and `-1 ≤ β`, boundary shifts, and
endpoint factorizations by `X - 1` and `X + 1`.

## Main declarations

* `PaperLib.Polynomial.genJacobiPoly`, `PaperLib.Polynomial.genJacobiPoly_def`,
  `PaperLib.Polynomial.genJacobiPoly_zero`, `PaperLib.Polynomial.genJacobiPoly_one_neg_one`,
  `PaperLib.Polynomial.genJacobiPoly_of_ne`, `PaperLib.Polynomial.genJacobiPoly_one_of_ne`,
  `PaperLib.Polynomial.map_genJacobiPoly`, `PaperLib.Polynomial.degree_genJacobiPoly_le`,
  `PaperLib.Polynomial.natDegree_genJacobiPoly_le`,
  `PaperLib.Polynomial.genJacobiPoly_comp_neg_X`, `PaperLib.Polynomial.genJacobiPoly_eval_neg`.
* `PaperLib.Polynomial.coeff_genJacobiPoly_self_pos`,
  `PaperLib.Polynomial.coeff_genJacobiPoly_self_ne_zero`,
  `PaperLib.Polynomial.natDegree_genJacobiPoly`, `PaperLib.Polynomial.genJacobiPoly_ne_zero`.
* `PaperLib.Polynomial.genJacobiPoly_neg_one_succ`,
  `PaperLib.Polynomial.genJacobiPoly_neg_one_neg_one_shift`,
  `PaperLib.Polynomial.eval_one_genJacobiPoly_neg_one`,
  `PaperLib.Polynomial.eval_neg_one_genJacobiPoly_right_neg_one`,
  `PaperLib.Polynomial.X_sub_one_dvd_genJacobiPoly_neg_one`,
  `PaperLib.Polynomial.X_add_one_dvd_genJacobiPoly_right_neg_one`,
  `PaperLib.Polynomial.X_sub_one_mul_X_add_one_dvd_genJacobiPoly_neg_one`.
* `PaperLib.Polynomial.genJacobiPoly_neg_one_neg_one_two`,
  `PaperLib.Polynomial.jacobiPoly_neg_one_neg_one_one_eq_zero_and_genJacobiPoly_eq_X`.

## References

* Ben-yu Guo, Jie Shen, and Li-Lian Wang, *Optimal Spectral-Galerkin Methods Using Generalized
  Jacobi Polynomials*, Journal of Scientific Computing 27 (2006), 305–322,
  `doi:10.1007/s10915-005-9055-7`.
* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, `doi:10.1007/978-3-540-71041-7`.
-/

public section

noncomputable section

open Polynomial
open scoped Nat

namespace PaperLib.Polynomial

section Definition

variable (K : Type*) [Field K] [CharZero K]

/-- The generalized Jacobi polynomial $J_n^{\alpha,\beta}(X) \in K[X]$ (Guo–Shen–Wang) over a
characteristic-zero field `K`, resolving the degenerate `(-1, -1, 1)` case of
`Polynomial.jacobiPoly` to `X`. -/
@[expose] def genJacobiPoly (α β : K) (n : ℕ) : K[X] :=
  @ite K[X] (α = -1 ∧ β = -1 ∧ n = 1) (Classical.propDecidable _) X (jacobiPoly K α β n)

/-- Definitional expansion of `PaperLib.Polynomial.genJacobiPoly`. -/
theorem genJacobiPoly_def (α β : K) (n : ℕ) :
    genJacobiPoly K α β n =
      @ite K[X] (α = -1 ∧ β = -1 ∧ n = 1) (Classical.propDecidable _) X (jacobiPoly K α β n) := by
  rfl

@[simp, grind =]
theorem genJacobiPoly_zero (α β : K) : genJacobiPoly K α β 0 = 1 := by
  rw [genJacobiPoly_def, ite_eq_right (by simp), jacobiPoly_zero]

@[simp, grind =]
theorem genJacobiPoly_one_neg_one : genJacobiPoly K (-1) (-1) 1 = X := by
  rw [genJacobiPoly_def, ite_eq_left ⟨rfl, rfl, rfl⟩]

/-- Outside the exceptional triple `(-1, -1, 1)`, `genJacobiPoly` coincides with `jacobiPoly`. -/
theorem genJacobiPoly_of_ne {α β : K} {n : ℕ} (h : ¬ (α = -1 ∧ β = -1 ∧ n = 1)) :
    genJacobiPoly K α β n = jacobiPoly K α β n := by
  rw [genJacobiPoly_def, ite_eq_right h]

/-- Degree-one generalized Jacobi polynomial away from `(-1, -1)`:
`J_1^{(α, β)}(X) = ((α + β + 2) / 2) * X + (α - β) / 2`. -/
theorem genJacobiPoly_one_of_ne {α β : K} (h : ¬ (α = -1 ∧ β = -1)) :
    genJacobiPoly K α β 1 = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
  rw [genJacobiPoly_of_ne K (fun ⟨hα, hβ, _⟩ ↦ h ⟨hα, hβ⟩), jacobiPoly_one]

/-- Degree bound `degree (genJacobiPoly K α β n) ≤ n`. -/
theorem degree_genJacobiPoly_le (α β : K) (n : ℕ) :
    (genJacobiPoly K α β n).degree ≤ (n : WithBot ℕ) := by
  by_cases h : α = -1 ∧ β = -1 ∧ n = 1
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [genJacobiPoly_one_neg_one, degree_X, Nat.cast_one]
  · rw [genJacobiPoly_of_ne K h]
    exact degree_jacobiPoly_le K α β n

/-- Natural degree bound `natDegree (genJacobiPoly K α β n) ≤ n`. -/
theorem natDegree_genJacobiPoly_le (α β : K) (n : ℕ) :
    (genJacobiPoly K α β n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_genJacobiPoly_le K α β n)

/-- Reflection symmetry `J_n^{(α, β)}(-X) = (-1)^n J_n^{(β, α)}(X)`. -/
theorem genJacobiPoly_comp_neg_X (α β : K) (n : ℕ) :
    (genJacobiPoly K α β n).comp (-X) = C ((-1 : K) ^ n) * genJacobiPoly K β α n := by
  by_cases h : α = -1 ∧ β = -1 ∧ n = 1
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [genJacobiPoly_one_neg_one, X_comp, pow_one, map_neg, map_one, neg_mul, one_mul]
  · have h' : ¬ (β = -1 ∧ α = -1 ∧ n = 1) := fun ⟨hβ, hα, hn⟩ ↦ h ⟨hα, hβ, hn⟩
    rw [genJacobiPoly_of_ne K h, genJacobiPoly_of_ne K h', jacobiPoly_comp_neg_X]

/-- Pointwise reflection symmetry `J_n^{(α, β)}(-x) = (-1)^n J_n^{(β, α)}(x)`. -/
theorem genJacobiPoly_eval_neg (α β : K) (n : ℕ) (x : K) :
    (genJacobiPoly K α β n).eval (-x) = (-1 : K) ^ n * (genJacobiPoly K β α n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (genJacobiPoly_comp_neg_X K α β n)

end Definition

/-- Functoriality of `genJacobiPoly` under ring homomorphisms between characteristic-zero
fields. -/
@[simp]
theorem map_genJacobiPoly {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α β : K) (n : ℕ) :
    (genJacobiPoly K α β n).map f = genJacobiPoly L (f α) (f β) n := by
  by_cases h : α = -1 ∧ β = -1 ∧ n = 1
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp [genJacobiPoly_one_neg_one]
  · have h' : ¬ (f α = -1 ∧ f β = -1 ∧ n = 1) := by
      rintro ⟨hα, hβ, rfl⟩
      refine h ⟨f.injective ?_, f.injective ?_, rfl⟩
      · simpa [map_neg, map_one] using hα
      · simpa [map_neg, map_one] using hβ
    rw [genJacobiPoly_of_ne K h, genJacobiPoly_of_ne L h', map_jacobiPoly]

section Nondegeneracy

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : K} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer K n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k))

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Strict positivity of the `X^n` coefficient of `genJacobiPoly K α β n` for `-1 ≤ α` and
`-1 ≤ β`. -/
theorem coeff_genJacobiPoly_self_pos {α β : K} (hα : -1 ≤ α) (hβ : -1 ≤ β) (n : ℕ) :
    0 < (genJacobiPoly K α β n).coeff n := by
  rcases n with _ | _ | m
  · simp
  · by_cases h : α = -1 ∧ β = -1
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [Nat.zero_add, genJacobiPoly_one_of_ne K h, coeff_add, coeff_C_mul, coeff_X_one,
        coeff_C_succ, mul_one, add_zero]
      have hpos : 0 < α + β + 2 := by
        rcases lt_or_eq_of_le hα with hlt | rfl
        · linarith
        · have hlt : -1 < β := lt_of_le_of_ne hβ fun hbe ↦ h ⟨rfl, hbe.symm⟩
          linarith
      exact div_pos hpos two_pos
  · rw [genJacobiPoly_of_ne K (by omega), coeff_jacobiPoly_self]
    set n := m + 2
    have hr : (0 : K) < α + β + n + 1 := by
      have hn : (2 : K) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have hmul := factorial_mul_choose_eq_ascPochhammer (α + β + n + 1) n
    rw [show α + β + (n : K) + 1 + n - 1 = α + β + 2 * n by ring] at hmul
    have hpoch : 0 < (ascPochhammer K n).eval (α + β + n + 1) :=
      ascPochhammer_eval_pos_of_pos hr n
    have hfac : (0 : K) < (n ! : K) := Nat.cast_pos.mpr n.factorial_pos
    have hch : 0 < Ring.choose (α + β + 2 * n) n :=
      pos_of_mul_pos_right (hmul.symm ▸ hpoch) hfac.le
    exact div_pos hch (pow_pos two_pos n)

/-- Nonvanishing of the `X^n` coefficient of `genJacobiPoly K α β n` for `-1 ≤ α` and
`-1 ≤ β`. -/
theorem coeff_genJacobiPoly_self_ne_zero {α β : K} (hα : -1 ≤ α) (hβ : -1 ≤ β) (n : ℕ) :
    (genJacobiPoly K α β n).coeff n ≠ 0 :=
  (coeff_genJacobiPoly_self_pos hα hβ n).ne'

/-- Exact natural degree `natDegree (genJacobiPoly K α β n) = n` for `-1 ≤ α` and `-1 ≤ β`. -/
theorem natDegree_genJacobiPoly {α β : K} (hα : -1 ≤ α) (hβ : -1 ≤ β) (n : ℕ) :
    (genJacobiPoly K α β n).natDegree = n :=
  le_antisymm (natDegree_genJacobiPoly_le K α β n)
    (le_natDegree_of_ne_zero (coeff_genJacobiPoly_self_ne_zero hα hβ n))

/-- Nonvanishing of `genJacobiPoly K α β n` for `-1 ≤ α` and `-1 ≤ β`. -/
theorem genJacobiPoly_ne_zero {α β : K} (hα : -1 ≤ α) (hβ : -1 ≤ β) (n : ℕ) :
    genJacobiPoly K α β n ≠ 0 := by
  intro hz
  have hc := coeff_genJacobiPoly_self_ne_zero hα hβ n
  rw [hz, coeff_zero] at hc
  exact hc rfl

end Nondegeneracy

section EndpointFactorizations

variable (K : Type*) [Field K] [CharZero K]

private lemma one_ne_neg_one_of_charZero : (1 : K) ≠ -1 := by
  intro h
  have h2 : (2 : K) = 0 := by linear_combination h
  exact two_ne_zero h2

/-- Boundary `α = -1` factorization of generalized Jacobi polynomials: for `1 ≤ n` or `β ≠ -1`,
`J_{n+1}^{(-1, β)}(X) = ((n + 1 + β) / (2 * (n + 1))) * (X - 1) * J_n^{(1, β)}(X)`. -/
theorem genJacobiPoly_neg_one_succ (β : K) (n : ℕ) (h : 1 ≤ n ∨ β ≠ -1) :
    genJacobiPoly K (-1) β (n + 1) =
      C (((n : K) + 1 + β) / (2 * ((n : K) + 1))) * (X - 1) * genJacobiPoly K 1 β n := by
  have h1 : ¬ ((-1 : K) = -1 ∧ β = -1 ∧ n + 1 = 1) := by
    rintro ⟨_, hβ, hn⟩
    rcases h with hn1 | hne
    · omega
    · exact hne hβ
  have h2 : ¬ ((1 : K) = -1 ∧ β = -1 ∧ n = 1) :=
    fun ⟨h1ne, _⟩ ↦ one_ne_neg_one_of_charZero K h1ne
  rw [genJacobiPoly_of_ne K h1, genJacobiPoly_of_ne K h2, jacobiPoly_neg_one_succ]

/-- Boundary `(α, β) = (-1, -1)` shift for `2 ≤ j`:
`J_j^{(-1, -1)}(X) = ((j - 1) / (2 * j)) * (X - 1) * J_{j-1}^{(1, -1)}(X)`. -/
theorem genJacobiPoly_neg_one_neg_one_shift {j : ℕ} (hj : 2 ≤ j) :
    genJacobiPoly K (-1) (-1) j =
      C (((j : K) - 1) / (2 * (j : K))) * (X - 1) * genJacobiPoly K 1 (-1) (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hshift := genJacobiPoly_neg_one_succ K (-1) m (Or.inl hm)
  rw [Nat.add_sub_cancel]
  rw [show ((m + 1 : ℕ) : K) - 1 = (m : K) + 1 + (-1) by push_cast; ring,
    show ((m + 1 : ℕ) : K) = (m : K) + 1 by push_cast; ring]
  exact hshift

/-- Left-parameter boundary vanishing at `X = 1`: `(genJacobiPoly K (-1) β n).eval 1 = 0`
whenever `2 ≤ n` or `n = 1 ∧ β ≠ -1`. -/
theorem eval_one_genJacobiPoly_neg_one (β : K) {n : ℕ} (hn : 2 ≤ n ∨ (n = 1 ∧ β ≠ -1)) :
    (genJacobiPoly K (-1) β n).eval 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    rcases hn with h2 | ⟨rfl, _⟩ <;> omega⟩
  have hm : 1 ≤ m ∨ β ≠ -1 := by
    rcases hn with h2 | ⟨_, hβ⟩
    · exact Or.inl (by omega)
    · exact Or.inr hβ
  rw [genJacobiPoly_neg_one_succ K β m hm, eval_mul, eval_mul, eval_sub, eval_X, eval_one,
    sub_self, mul_zero, zero_mul]

/-- Right-parameter boundary vanishing at `X = -1`: `(genJacobiPoly K α (-1) n).eval (-1) = 0`
whenever `2 ≤ n` or `n = 1 ∧ α ≠ -1`. -/
theorem eval_neg_one_genJacobiPoly_right_neg_one (α : K) {n : ℕ}
    (hn : 2 ≤ n ∨ (n = 1 ∧ α ≠ -1)) :
    (genJacobiPoly K α (-1) n).eval (-1) = 0 := by
  have hev := genJacobiPoly_eval_neg K α (-1) n 1
  rw [eval_one_genJacobiPoly_neg_one K α hn, mul_zero] at hev
  exact hev

/-- Divisibility by `X - 1` at `α = -1` whenever `2 ≤ n` or `n = 1 ∧ β ≠ -1`. -/
theorem X_sub_one_dvd_genJacobiPoly_neg_one (β : K) {n : ℕ} (hn : 2 ≤ n ∨ (n = 1 ∧ β ≠ -1)) :
    X - 1 ∣ genJacobiPoly K (-1) β n := by
  rw [← map_one C, dvd_iff_isRoot]
  exact eval_one_genJacobiPoly_neg_one K β hn

/-- Divisibility by `X + 1` at `β = -1` whenever `2 ≤ n` or `n = 1 ∧ α ≠ -1`. -/
theorem X_add_one_dvd_genJacobiPoly_right_neg_one (α : K) {n : ℕ}
    (hn : 2 ≤ n ∨ (n = 1 ∧ α ≠ -1)) :
    X + 1 ∣ genJacobiPoly K α (-1) n := by
  rw [show (X + 1 : K[X]) = X - C (-1) by simp [sub_eq_add_neg], dvd_iff_isRoot]
  exact eval_neg_one_genJacobiPoly_right_neg_one K α hn

/-- Joint divisibility by `(X - 1) * (X + 1)` at `(α, β) = (-1, -1)` for `2 ≤ n`. -/
theorem X_sub_one_mul_X_add_one_dvd_genJacobiPoly_neg_one {n : ℕ} (hn : 2 ≤ n) :
    (X - 1) * (X + 1) ∣ genJacobiPoly K (-1) (-1) n := by
  obtain ⟨Q, hQ⟩ := X_sub_one_dvd_genJacobiPoly_neg_one K (-1) (Or.inl hn)
  have hev : (genJacobiPoly K (-1) (-1) n).eval (-1) = 0 :=
    eval_neg_one_genJacobiPoly_right_neg_one K (-1) (Or.inl hn)
  rw [hQ, eval_mul, eval_sub, eval_X, eval_one] at hev
  have hne : ((-1 : K) - 1) ≠ 0 := by
    intro h0
    have h2 : (2 : K) = 0 := by linear_combination -h0
    exact two_ne_zero h2
  have hQroot : Q.eval (-1) = 0 := (mul_eq_zero.mp hev).resolve_left hne
  have hQdvd : X + 1 ∣ Q := by
    rw [show (X + 1 : K[X]) = X - C (-1) by simp [sub_eq_add_neg], dvd_iff_isRoot]
    exact hQroot
  obtain ⟨R, rfl⟩ := hQdvd
  exact ⟨R, by rw [hQ, mul_assoc]⟩

end EndpointFactorizations

section Witnesses

/-- Degree-two generalized Jacobi polynomial at `(α, β) = (-1, -1)`:
`J_2^{(-1, -1)}(X) = (1 / 4) * (X^2 - 1)`. -/
theorem genJacobiPoly_neg_one_neg_one_two (K : Type*) [Field K] [CharZero K] :
    genJacobiPoly K (-1) (-1) 2 = C (1 / 4 : K) * (X ^ 2 - 1) := by
  rw [genJacobiPoly_neg_one_neg_one_shift K (by omega : 2 ≤ 2), show 2 - 1 = 1 by rfl,
    genJacobiPoly_of_ne K (fun ⟨h1, _⟩ ↦ one_ne_neg_one_of_charZero K h1), jacobiPoly_one]
  push_cast
  have hc1 : (((2 : K) - 1) / (2 * 2)) = 1 / 4 := by norm_num
  have hc2 : ((1 : K) + (-1) + 2) / 2 = 1 := by norm_num
  have hc3 : ((1 : K) - (-1)) / 2 = 1 := by norm_num
  rw [hc1, hc2, hc3, map_one, one_mul]
  ring

/-- Sharpness witness for the degree-one specialization at `(α, β) = (-1, -1)`:
classical `jacobiPoly ℚ (-1) (-1) 1` collapses to `0`, whereas `genJacobiPoly ℚ (-1) (-1) 1 = X`. -/
theorem jacobiPoly_neg_one_neg_one_one_eq_zero_and_genJacobiPoly_eq_X :
    jacobiPoly ℚ (-1) (-1) 1 = 0 ∧ genJacobiPoly ℚ (-1) (-1) 1 = X := by
  refine ⟨?_, genJacobiPoly_one_neg_one ℚ⟩
  rw [jacobiPoly_one]
  norm_num

end Witnesses

end PaperLib.Polynomial
