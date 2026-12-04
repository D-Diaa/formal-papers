module

public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Algebraic One-Dimensional Dunkl Intertwining Operator

Constructs the algebraic Dunkl intertwining operator `PaperLib.Polynomial.dunklIntertwiner K μ`
over any field `K` (`V_μ(X^k) = c_μ(k) * X^k` with
`c_μ(k) = (1/2)_{(k+1)/2} / (μ + 1/2)_{(k+1)/2}`), establishes its monomial, degree, parity,
normalization, and base-change properties, proves the characteristic-zero intertwining identity
`T_μ ∘ V_μ = V_μ ∘ d/dX` (`PaperLib.Polynomial.dunklOp_dunklIntertwiner` and
`PaperLib.Polynomial.dunklOp_comp_dunklIntertwiner`), proves uniqueness
(`PaperLib.Polynomial.eq_dunklIntertwiner_of_intertwines`), and supplies a concrete pole-sharpness
witness over `ℚ` under standard Lean axioms.

## Main declarations

* Multiplier sequence `PaperLib.Polynomial.dunklIntertwinerCoeff`:
  `PaperLib.Polynomial.dunklIntertwinerCoeff_def`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_zero`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_one`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_two_mul`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_two_mul_add_one`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_two_mul_add`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_zero_param`,
  `PaperLib.Polynomial.dunklIntertwinerCoeff_ne_zero`,
  `PaperLib.Polynomial.map_dunklIntertwinerCoeff`.
* Algebraic intertwiner `PaperLib.Polynomial.dunklIntertwiner`:
  `PaperLib.Polynomial.dunklIntertwiner_def`, `PaperLib.Polynomial.coeff_dunklIntertwiner`,
  `PaperLib.Polynomial.dunklIntertwiner_X_pow`,
  `PaperLib.Polynomial.dunklIntertwiner_X_pow_two_mul`,
  `PaperLib.Polynomial.dunklIntertwiner_X_pow_two_mul_add_one`,
  `PaperLib.Polynomial.dunklIntertwiner_X_pow_two_mul_add`,
  `PaperLib.Polynomial.dunklIntertwiner_C`,
  `PaperLib.Polynomial.dunklIntertwiner_one`, `PaperLib.Polynomial.dunklIntertwiner_X`,
  `PaperLib.Polynomial.dunklIntertwiner_zero_param`,
  `PaperLib.Polynomial.natDegree_dunklIntertwiner_le`,
  `PaperLib.Polynomial.degree_dunklIntertwiner_le`,
  `PaperLib.Polynomial.degree_dunklIntertwiner`,
  `PaperLib.Polynomial.dunklIntertwiner_comp_neg_X`,
  `PaperLib.Polynomial.IsEven.dunklIntertwiner`, `PaperLib.Polynomial.IsOdd.dunklIntertwiner`,
  `PaperLib.Polynomial.evenPart_dunklIntertwiner`,
  `PaperLib.Polynomial.oddPart_dunklIntertwiner`, `PaperLib.Polynomial.dunklIntertwiner_map`,
  `PaperLib.Polynomial.eval_zero_dunklIntertwiner`.
* Intertwining and uniqueness:
  `PaperLib.Polynomial.dunklOp_dunklIntertwiner`,
  `PaperLib.Polynomial.dunklOp_comp_dunklIntertwiner`,
  `PaperLib.Polynomial.eq_dunklIntertwiner_of_intertwines`.
* Sharpness witness:
  `PaperLib.Polynomial.dunklOp_dunklIntertwiner_pole_sharpness`.

## References

* C. F. Dunkl, *Integral Kernels with Reflection Group Invariance*, Canadian Journal of
  Mathematics 43 (1991), 1213–1227, DOI: 10.4153/cjm-1991-069-8.
* M. Rösler, *Positivity of Dunkl's intertwining operator*, Duke Mathematical Journal 98 (1999),
  445–463, DOI: 10.1215/s0012-7094-99-09813-7.
* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, Cambridge University
  Press, 2014, DOI: 10.1017/cbo9781107786134.
-/

public section
noncomputable section

open Finset _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### Section 1: Private Helpers -/

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {a : K} {m : ℕ}
    (ha : ∀ j < m, a + (j : K) ≠ 0) : (ascPochhammer K m).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hja⟩
  exact ha j hj (by linear_combination hja)

private lemma half_add_nat_ne_zero {K : Type*} [Field K] [CharZero K] (j : ℕ) :
    (2⁻¹ : K) + (j : K) ≠ 0 := fun h ↦
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * j))
    (show ((2 * j + 1 : ℕ) : K) = 0 by push_cast; linear_combination 2 * h)

/-! ### Section 2: Dunkl Intertwiner Multiplier Sequence -/

section Coeff

variable (K : Type*) [Field K]

/-- Dunkl intertwiner multiplier `c_μ(k) = (1/2)_{(k + 1) / 2} / (μ + 1/2)_{(k + 1) / 2}` over a
field `K`. -/
def dunklIntertwinerCoeff (μ : K) (k : ℕ) : K :=
  (ascPochhammer K ((k + 1) / 2)).eval (2⁻¹ : K) /
    (ascPochhammer K ((k + 1) / 2)).eval (μ + 2⁻¹)

/-- Definitional expansion of `PaperLib.Polynomial.dunklIntertwinerCoeff`. -/
theorem dunklIntertwinerCoeff_def (μ : K) (k : ℕ) :
    dunklIntertwinerCoeff K μ k =
      (ascPochhammer K ((k + 1) / 2)).eval (2⁻¹ : K) /
        (ascPochhammer K ((k + 1) / 2)).eval (μ + 2⁻¹) := by rfl

/-- At `k = 0`, `dunklIntertwinerCoeff K μ 0 = 1`. -/
@[simp, grind =] theorem dunklIntertwinerCoeff_zero (μ : K) :
    dunklIntertwinerCoeff K μ 0 = 1 := by
  simp [dunklIntertwinerCoeff_def]

/-- At `k = 1`, `dunklIntertwinerCoeff K μ 1 = 2⁻¹ / (μ + 2⁻¹)`. -/
theorem dunklIntertwinerCoeff_one (μ : K) :
    dunklIntertwinerCoeff K μ 1 = (2⁻¹ : K) / (μ + 2⁻¹) := by
  simp [dunklIntertwinerCoeff_def]

/-- Even-index formula `c_μ(2 * m) = (1/2)_m / (μ + 1/2)_m`. -/
theorem dunklIntertwinerCoeff_two_mul (μ : K) (m : ℕ) :
    dunklIntertwinerCoeff K μ (2 * m) =
      (ascPochhammer K m).eval (2⁻¹ : K) / (ascPochhammer K m).eval (μ + 2⁻¹) := by
  rw [dunklIntertwinerCoeff_def, show (2 * m + 1) / 2 = m by omega]

/-- Odd-index formula `c_μ(2 * m + 1) = (1/2)_{m + 1} / (μ + 1/2)_{m + 1}`. -/
theorem dunklIntertwinerCoeff_two_mul_add_one (μ : K) (m : ℕ) :
    dunklIntertwinerCoeff K μ (2 * m + 1) =
      (ascPochhammer K (m + 1)).eval (2⁻¹ : K) / (ascPochhammer K (m + 1)).eval (μ + 2⁻¹) := by
  rw [dunklIntertwinerCoeff_def, show (2 * m + 1 + 1) / 2 = m + 1 by omega]

/-- Unified parity formula `c_μ(2 * m + ε) = (1/2)_{m + ε} / (μ + 1/2)_{m + ε}` for
`ε ∈ {0, 1}`. -/
theorem dunklIntertwinerCoeff_two_mul_add (μ : K) (m : ℕ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) :
    dunklIntertwinerCoeff K μ (2 * m + ε) =
      (ascPochhammer K (m + ε)).eval (2⁻¹ : K) / (ascPochhammer K (m + ε)).eval (μ + 2⁻¹) := by
  rcases hε with rfl | rfl
  · simp [dunklIntertwinerCoeff_two_mul]
  · exact dunklIntertwinerCoeff_two_mul_add_one K μ m

/-- At parameter `μ = 0` over a characteristic-zero field, `dunklIntertwinerCoeff K 0 k = 1`. -/
@[simp, grind =] theorem dunklIntertwinerCoeff_zero_param [CharZero K] (k : ℕ) :
    dunklIntertwinerCoeff K 0 k = 1 := by
  rw [dunklIntertwinerCoeff_def, zero_add]
  exact div_self (ascPochhammer_eval_ne_zero fun j _ ↦ half_add_nat_ne_zero j)

/-- Over a characteristic-zero field, `dunklIntertwinerCoeff K μ k ≠ 0` away from the poles
`μ + 2⁻¹ + j = 0` (`j < (k + 1) / 2`). -/
theorem dunklIntertwinerCoeff_ne_zero [CharZero K] {μ : K} {k : ℕ}
    (hμ : ∀ j < (k + 1) / 2, μ + (2⁻¹ : K) + (j : K) ≠ 0) :
    dunklIntertwinerCoeff K μ k ≠ 0 := by
  rw [dunklIntertwinerCoeff_def]
  exact div_ne_zero
    (ascPochhammer_eval_ne_zero fun j _ ↦ half_add_nat_ne_zero j)
    (ascPochhammer_eval_ne_zero hμ)

end Coeff

/-- Base-change compatibility of `dunklIntertwinerCoeff` along any field homomorphism. -/
theorem map_dunklIntertwinerCoeff {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (μ : K) (k : ℕ) :
    f (dunklIntertwinerCoeff K μ k) = dunklIntertwinerCoeff L (f μ) k := by
  have hmap : (ascPochhammer K ((k + 1) / 2)).map f = ascPochhammer L ((k + 1) / 2) := by
    rw [ascPochhammer_map]
  simp only [dunklIntertwinerCoeff_def, map_div₀]
  congr 1
  · rw [← eval_map_apply, hmap, map_inv₀, map_ofNat]
  · rw [← eval_map_apply, hmap, map_add, map_inv₀, map_ofNat]

/-! ### Section 3: Algebraic Dunkl Intertwiner `PaperLib.Polynomial.dunklIntertwiner` -/

section Intertwiner

variable (K : Type*) [Field K]

/-- The algebraic one-dimensional Dunkl intertwining operator `V_μ : K[X] →ₗ[K] K[X]`, scaling
each monomial `X ^ k` by `dunklIntertwinerCoeff K μ k`. -/
def dunklIntertwiner (μ : K) : K[X] →ₗ[K] K[X] where
  toFun p := p.sum fun k a ↦ C (a * dunklIntertwinerCoeff K μ k) * X ^ k
  map_add' p q := by
    rw [sum_add_index]
    · intro i; simp
    · intro a b₁ b₂; rw [add_mul, map_add, add_mul]
  map_smul' c p := by
    rw [RingHom.id_apply, _root_.Polynomial.sum_eq_of_subset _ (fun i ↦ by simp) (support_smul c p)]
    simp only [sum_def, smul_eq_C_mul, Finset.mul_sum, coeff_C_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, map_mul, mul_assoc]

/-- Definitional expansion of `PaperLib.Polynomial.dunklIntertwiner`. -/
theorem dunklIntertwiner_def (μ : K) (p : K[X]) :
    dunklIntertwiner K μ p = p.sum fun k a ↦ C (a * dunklIntertwinerCoeff K μ k) * X ^ k := by rfl

/-- Coefficient formula: `(dunklIntertwiner K μ p).coeff k = dunklIntertwinerCoeff K μ k *
p.coeff k`. -/
@[simp, grind =] theorem coeff_dunklIntertwiner (μ : K) (p : K[X]) (k : ℕ) :
    (dunklIntertwiner K μ p).coeff k = dunklIntertwinerCoeff K μ k * p.coeff k := by
  rw [dunklIntertwiner_def, coeff_sum, sum_def]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hmem : k ∈ p.support
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ ite_eq_right fun h ↦ hb h.symm)
      (fun h ↦ absurd hmem h), ite_eq_left rfl, mul_comm]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ by subst h; exact hmem hb,
      notMem_support_iff.mp hmem, mul_zero]

/-- Action of `dunklIntertwiner K μ` on a monomial `X ^ k`. -/
@[simp, grind =] theorem dunklIntertwiner_X_pow (μ : K) (k : ℕ) :
    dunklIntertwiner K μ (X ^ k) = C (dunklIntertwinerCoeff K μ k) * X ^ k := by
  ext n; rw [coeff_dunklIntertwiner, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

/-- Action of `dunklIntertwiner K μ` on an even monomial `X ^ (2 * m)`. -/
theorem dunklIntertwiner_X_pow_two_mul (μ : K) (m : ℕ) :
    dunklIntertwiner K μ (X ^ (2 * m)) =
      C ((ascPochhammer K m).eval (2⁻¹ : K) / (ascPochhammer K m).eval (μ + 2⁻¹)) *
        X ^ (2 * m) := by
  rw [dunklIntertwiner_X_pow, dunklIntertwinerCoeff_two_mul]

/-- Action of `dunklIntertwiner K μ` on an odd monomial `X ^ (2 * m + 1)`. -/
theorem dunklIntertwiner_X_pow_two_mul_add_one (μ : K) (m : ℕ) :
    dunklIntertwiner K μ (X ^ (2 * m + 1)) =
      C ((ascPochhammer K (m + 1)).eval (2⁻¹ : K) /
          (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) * X ^ (2 * m + 1) := by
  rw [dunklIntertwiner_X_pow, dunklIntertwinerCoeff_two_mul_add_one]

/-- Unified monomial action `V_μ(X ^ (2 * m + ε))` for `ε ∈ {0, 1}`. -/
theorem dunklIntertwiner_X_pow_two_mul_add (μ : K) (m : ℕ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) :
    dunklIntertwiner K μ (X ^ (2 * m + ε)) =
      C ((ascPochhammer K (m + ε)).eval (2⁻¹ : K) /
          (ascPochhammer K (m + ε)).eval (μ + 2⁻¹)) * X ^ (2 * m + ε) := by
  rw [dunklIntertwiner_X_pow, dunklIntertwinerCoeff_two_mul_add K μ m hε]

/-- `dunklIntertwiner K μ` fixes every constant polynomial `C c`. -/
@[simp, grind =] theorem dunklIntertwiner_C (μ c : K) :
    dunklIntertwiner K μ (C c) = C c := by
  ext k; cases k with
  | zero => simp
  | succ m => simp

/-- `dunklIntertwiner K μ` fixes `1`. -/
@[simp, grind =] theorem dunklIntertwiner_one (μ : K) :
    dunklIntertwiner K μ 1 = 1 := by
  simpa only [C_1] using dunklIntertwiner_C K μ 1

/-- Action of `dunklIntertwiner K μ` on `X`. -/
theorem dunklIntertwiner_X (μ : K) :
    dunklIntertwiner K μ X = C ((2⁻¹ : K) / (μ + 2⁻¹)) * X := by
  have h := dunklIntertwiner_X_pow_two_mul_add_one K μ 0
  simpa only [mul_zero, zero_add, pow_one, ascPochhammer_one, eval_X] using h

/-- Evaluation at `0` is preserved: `(dunklIntertwiner K μ p).eval 0 = p.eval 0`. -/
@[simp, grind =] theorem eval_zero_dunklIntertwiner (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).eval 0 = p.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_dunklIntertwiner,
    dunklIntertwinerCoeff_zero, one_mul]

/-- At parameter `μ = 0` over a characteristic-zero field, `dunklIntertwiner K 0 p = p`. -/
@[simp, grind =] theorem dunklIntertwiner_zero_param [CharZero K] (p : K[X]) :
    dunklIntertwiner K 0 p = p := by
  ext k; simp

/-- `natDegree` bound: `(dunklIntertwiner K μ p).natDegree ≤ p.natDegree`. -/
theorem natDegree_dunklIntertwiner_le (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_dunklIntertwiner, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-- `degree` bound: `(dunklIntertwiner K μ p).degree ≤ p.degree`. -/
theorem degree_dunklIntertwiner_le (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).degree ≤ p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      (natDegree_dunklIntertwiner_le K μ p))).trans (degree_eq_natDegree hp).ge

/-- Exact degree preservation over a characteristic-zero field away from the poles
`μ + 2⁻¹ + j = 0` (`j < (p.natDegree + 1) / 2`). -/
theorem degree_dunklIntertwiner [CharZero K] {μ : K} {p : K[X]}
    (hμ : ∀ j < (p.natDegree + 1) / 2, μ + (2⁻¹ : K) + (j : K) ≠ 0) :
    (dunklIntertwiner K μ p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · refine le_antisymm (degree_dunklIntertwiner_le K μ p) ?_
    rw [degree_eq_natDegree hp]
    refine le_degree_of_ne_zero ?_
    rw [coeff_dunklIntertwiner]
    exact mul_ne_zero (dunklIntertwinerCoeff_ne_zero K hμ) (leadingCoeff_ne_zero.mpr hp)

/-- Reflection commutation: `(dunklIntertwiner K μ p).comp (-X) = dunklIntertwiner K μ
(p.comp (-X))`. -/
theorem dunklIntertwiner_comp_neg_X (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).comp (-X) = dunklIntertwiner K μ (p.comp (-X)) := by
  ext k; rw [comp_neg_X_coeff, coeff_dunklIntertwiner, coeff_dunklIntertwiner, comp_neg_X_coeff]
  ring

/-- `dunklIntertwiner K μ` preserves even polynomials. -/
theorem IsEven.dunklIntertwiner (μ : K) {p : K[X]} (hp : p.IsEven) :
    (dunklIntertwiner K μ p).IsEven := fun k hk ↦ by
  rw [coeff_dunklIntertwiner, hp k hk, mul_zero]

/-- `dunklIntertwiner K μ` preserves odd polynomials. -/
theorem IsOdd.dunklIntertwiner (μ : K) {p : K[X]} (hp : p.IsOdd) :
    (dunklIntertwiner K μ p).IsOdd := fun k hk ↦ by
  rw [coeff_dunklIntertwiner, hp k hk, mul_zero]

/-- `evenPart` commutes with `dunklIntertwiner K μ`. -/
@[simp, grind =] theorem evenPart_dunklIntertwiner (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).evenPart = dunklIntertwiner K μ p.evenPart := by
  ext k; rw [coeff_evenPart, coeff_dunklIntertwiner, coeff_dunklIntertwiner, coeff_evenPart]
  split_ifs <;> simp

/-- `oddPart` commutes with `dunklIntertwiner K μ`. -/
@[simp, grind =] theorem oddPart_dunklIntertwiner (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).oddPart = dunklIntertwiner K μ p.oddPart := by
  ext k; rw [coeff_oddPart, coeff_dunklIntertwiner, coeff_dunklIntertwiner, coeff_oddPart]
  split_ifs <;> simp

end Intertwiner

/-- Coefficientwise mapping along a field homomorphism commutes with `dunklIntertwiner`. -/
theorem dunklIntertwiner_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (μ : K) (p : K[X]) :
    (dunklIntertwiner K μ p).map f = dunklIntertwiner L (f μ) (p.map f) := by
  ext k
  rw [coeff_map, coeff_dunklIntertwiner, coeff_dunklIntertwiner, coeff_map, map_mul,
    map_dunklIntertwinerCoeff]

/-! ### Section 4: Dunkl Intertwining Identity and Uniqueness -/

section Intertwining

variable (K : Type*) [Field K] [CharZero K]

private lemma dunklGamma_succ_mul_dunklIntertwinerCoeff {μ : K} {k : ℕ}
    (hμ : ∀ j < (k + 2) / 2, μ + (2⁻¹ : K) + (j : K) ≠ 0) :
    dunklGamma μ (k + 1) * dunklIntertwinerCoeff K μ (k + 1) =
      ((k : K) + 1) * dunklIntertwinerCoeff K μ k := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, dunklGamma_two_mul_add_one, dunklIntertwinerCoeff_two_mul_add_one,
      dunklIntertwinerCoeff_two_mul, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hμm : μ + (2⁻¹ : K) + (m : K) ≠ 0 := hμ m (by omega)
    have hpoch : (ascPochhammer K m).eval (μ + 2⁻¹) ≠ 0 :=
      ascPochhammer_eval_ne_zero fun j hj ↦ hμ j (by omega)
    have hγ : 2 * (m : K) + 1 + 2 * μ = 2 * (μ + (2⁻¹ : K) + (m : K)) := by
      field_simp [h2]; ring
    have hnum : (2⁻¹ : K) + (m : K) = (2 * (m : K) + 1) * (2⁻¹ : K) := by
      field_simp [h2]; ring
    rw [hγ, hnum, show ((2 * m : ℕ) : K) = 2 * (m : K) by push_cast; ring]
    field_simp [h2, hμm, hpoch]
    have h2μm : 2 * μ + 1 + 2 * (m : K) ≠ 0 := by
      have : 2 * μ + 1 + 2 * (m : K) = 2 * (μ + (2⁻¹ : K) + (m : K)) := by
        field_simp [h2]
      rw [this]; exact mul_ne_zero h2 hμm
    rw [mul_assoc (2 * μ + 1 + 2 * (m : K)), mul_div_mul_left _ _ h2μm]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, dunklGamma_two_mul,
      dunklIntertwinerCoeff_two_mul, dunklIntertwinerCoeff_two_mul_add_one]
    push_cast; ring

/-- **Polynomial Dunkl intertwining identity** (local non-pole guard): for a characteristic-zero
field `K`, `p : K[X]`, and `μ : K` avoiding `μ + 2⁻¹ + j = 0` for `j < (p.natDegree + 1) / 2`,
`dunklOp μ (dunklIntertwiner K μ p) = dunklIntertwiner K μ p.derivative`. -/
theorem dunklOp_dunklIntertwiner {μ : K} {p : K[X]}
    (hμ : ∀ j < (p.natDegree + 1) / 2, μ + (2⁻¹ : K) + (j : K) ≠ 0) :
    dunklOp μ (dunklIntertwiner K μ p) = dunklIntertwiner K μ p.derivative := by
  ext k
  rw [coeff_dunklOp_eq_dunklGamma, coeff_dunklIntertwiner, coeff_dunklIntertwiner, coeff_derivative]
  by_cases hk : k + 1 ≤ p.natDegree
  · have hstep := dunklGamma_succ_mul_dunklIntertwinerCoeff K (μ := μ) (k := k)
      fun j hj ↦ hμ j (lt_of_lt_of_le hj (by omega))
    linear_combination p.coeff (k + 1) * hstep
  · have hzero : p.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp hk)
    simp [hzero]

/-- **Linear-operator Dunkl intertwining identity** (global non-pole guard): whenever
`μ + 2⁻¹ + j ≠ 0` for all `j : ℕ`, `(dunklOpLM μ).comp (dunklIntertwiner K μ) =
(dunklIntertwiner K μ).comp _root_.Polynomial.derivative`. -/
theorem dunklOp_comp_dunklIntertwiner {μ : K}
    (hμ : ∀ j : ℕ, μ + (2⁻¹ : K) + (j : K) ≠ 0) :
    (dunklOpLM μ).comp (dunklIntertwiner K μ) =
      (dunklIntertwiner K μ).comp (_root_.Polynomial.derivative : K[X] →ₗ[K] K[X]) := by
  ext p k
  simp only [LinearMap.comp_apply, dunklOpLM_apply]
  rw [dunklOp_dunklIntertwiner K fun j _ ↦ hμ j]

/-- **Uniqueness of the algebraic Dunkl intertwiner**: over a characteristic-zero field `K` and
away from all poles `μ + 2⁻¹ + j = 0` (`j : ℕ`), any `K`-linear map `V : K[X] →ₗ[K] K[X]` that
never increases `natDegree`, preserves evaluation at `0`, and intertwines `dunklOp μ` with
`_root_.Polynomial.derivative` equals `dunklIntertwiner K μ`. -/
theorem eq_dunklIntertwiner_of_intertwines {μ : K} (V : K[X] →ₗ[K] K[X])
    (hdeg : ∀ p : K[X], (V p).natDegree ≤ p.natDegree)
    (heval : ∀ p : K[X], (V p).eval 0 = p.eval 0)
    (hinter : ∀ p : K[X], dunklOp μ (V p) = V p.derivative)
    (hμ : ∀ j : ℕ, μ + (2⁻¹ : K) + (j : K) ≠ 0) :
    V = dunklIntertwiner K μ := by
  have hmono : ∀ n : ℕ, V (X ^ n) = dunklIntertwiner K μ (X ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, dunklIntertwiner_one]
      have h0 : (V 1).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using hdeg 1)
      rw [eq_C_of_natDegree_eq_zero h0]
      have hc : (V 1).coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using heval 1
      rw [hc, C_1]
    | succ n ih =>
      set q : K[X] := V (X ^ (n + 1)) - dunklIntertwiner K μ (X ^ (n + 1))
      have hq0 : q.coeff 0 = 0 := by
        rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, heval,
          eval_zero_dunklIntertwiner, sub_self]
      have hTq : dunklOp μ q = 0 := by
        rw [dunklOp_sub, hinter, dunklOp_dunklIntertwiner K fun j _ ↦ hμ j, derivative_X_pow_succ,
          ← smul_eq_C_mul, map_smul, map_smul, ih, sub_self]
      have hqk : ∀ k : ℕ, q.coeff (k + 1) = 0 := fun k ↦ by
        have hk : dunklGamma μ (k + 1) * q.coeff (k + 1) = 0 := by
          rw [← coeff_dunklOp_eq_dunklGamma, hTq, coeff_zero]
        refine (mul_eq_zero.mp hk).resolve_left ?_
        rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, ← two_mul, dunklGamma_two_mul]
          have hm0 : m ≠ 0 := by omega
          exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm0)
        · rw [hm, dunklGamma_two_mul_add_one]
          have h2 : (2 : K) ≠ 0 := two_ne_zero
          rw [show 2 * (m : K) + 1 + 2 * μ = 2 * (μ + (2⁻¹ : K) + (m : K)) by
            field_simp [h2]; ring]
          exact mul_ne_zero h2 (hμ m)
      have hqzero : q = 0 := by
        ext k; cases k with
        | zero => exact hq0
        | succ k => exact hqk k
      exact sub_eq_zero.mp hqzero
  refine LinearMap.ext fun p ↦ ?_
  calc
    V p = V (p.sum fun k a ↦ C a * X ^ k) := by rw [sum_C_mul_X_pow_eq]
    _ = p.sum fun k a ↦ a • V (X ^ k) := by
      simp only [sum_def, map_sum, ← smul_eq_C_mul, map_smul]
    _ = p.sum fun k a ↦ a • dunklIntertwiner K μ (X ^ k) := by
      simp only [sum_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hmono k]
    _ = dunklIntertwiner K μ (p.sum fun k a ↦ C a * X ^ k) := by
      simp only [sum_def, map_sum, ← smul_eq_C_mul, map_smul]
    _ = dunklIntertwiner K μ p := by rw [sum_C_mul_X_pow_eq]

end Intertwining

/-! ### Section 5: Non-Vacuity and Pole Sharpness Witnesses -/

section Witnesses

/-- Concrete rational witness at `μ = 1` for `p = X ^ 3 - 2 * X ^ 2 + 1`:
`V_1(p) = (1 / 5) * X ^ 3 - (2 / 3) * X ^ 2 + 1` and `T_1(V_1 p) = V_1(p')`. -/
private theorem dunklIntertwiner_rat_witness :
    let p : ℚ[X] := X ^ 3 - 2 * X ^ 2 + 1
    dunklIntertwiner ℚ 1 p = C (1 / 5 : ℚ) * X ^ 3 - C (2 / 3 : ℚ) * X ^ 2 + 1 ∧
      dunklOp (1 : ℚ) (dunklIntertwiner ℚ 1 p) = dunklIntertwiner ℚ 1 p.derivative := by
  intro p
  have h1 : (ascPochhammer ℚ 1).eval (2⁻¹ : ℚ) / (ascPochhammer ℚ 1).eval (1 + 2⁻¹) = 1 / 3 := by
    norm_num
  have h2 : (ascPochhammer ℚ 2).eval (2⁻¹ : ℚ) / (ascPochhammer ℚ 2).eval (1 + 2⁻¹) = 1 / 5 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_zero, eval_one]
    norm_num
  have hV : dunklIntertwiner ℚ 1 p = C (1 / 5 : ℚ) * X ^ 3 - C (2 / 3 : ℚ) * X ^ 2 + 1 := by
    have h2p : (2 : ℚ[X]) * X ^ 2 = (2 : ℚ) • X ^ 2 := by rw [smul_eq_C_mul, C_ofNat]
    dsimp only [p]
    rw [map_add, map_sub, h2p, map_smul, dunklIntertwiner_one,
      show (3 : ℕ) = 2 * 1 + 1 by rfl, dunklIntertwiner_X_pow_two_mul_add_one, h2,
      show (2 : ℕ) = 2 * 1 by rfl, dunklIntertwiner_X_pow_two_mul, h1, smul_eq_C_mul,
      ← mul_assoc, ← C_mul]
    norm_num
  refine ⟨hV, dunklOp_dunklIntertwiner ℚ fun j _ ↦ ?_⟩
  linarith [Nat.cast_nonneg (α := ℚ) j]

/-- Pole sharpness witness at `μ = -1 / 2`: `T_{-1/2}(V_{-1/2}(X)) ≠ V_{-1/2}(X')`, proving
that the non-pole guard in `PaperLib.Polynomial.dunklOp_dunklIntertwiner` is sharp. -/
theorem dunklOp_dunklIntertwiner_pole_sharpness :
    dunklOp (-2⁻¹ : ℚ) (dunklIntertwiner ℚ (-2⁻¹) X) ≠
      dunklIntertwiner ℚ (-2⁻¹) (X : ℚ[X]).derivative := by
  rw [dunklIntertwiner_X, neg_add_cancel, div_zero, C_0, zero_mul, dunklOp_zero,
    derivative_X, dunklIntertwiner_one]
  exact zero_ne_one

end Witnesses

end PaperLib.Polynomial
