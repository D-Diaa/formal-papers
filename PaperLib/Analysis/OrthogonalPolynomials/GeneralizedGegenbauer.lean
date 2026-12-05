module

public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Generalized Gegenbauer Polynomials

Defines the generalized Gegenbauer polynomials $S_n^{(\alpha,\mu-1/2)}(X) \in K[X]$ over any
field `K` (Belmehdi 2001; Ben Cheikh–Gaied 2007), establishes bridges to
`Polynomial.jacobiPoly` and `Polynomial.gegenbauerPoly`, proves the three-term recurrence, Dunkl
differential-difference ladder identity, and Dunkl second-order eigenrelation, and develops real
`L²([-1, 1], |x|^{2\mu}(1 - x^2)^\alpha dx)` orthogonality and the orthonormal system.

## Main declarations

* `Polynomial.genGegenbauerEigenval`,
  `Polynomial.genGegenbauerNormC` and their `_def`/`_zero`/`_two_mul`/`_two_mul_add_one`/
  `_succ`/`_zero_param` lemmas.
* `Polynomial.genGegenbauer`, `Polynomial.genGegenbauer_def`, `Polynomial.genGegenbauer_zero`,
  `Polynomial.genGegenbauer_one`, `Polynomial.coeff_genGegenbauer`,
  `Polynomial.natDegree_genGegenbauer_le`, `Polynomial.coeff_genGegenbauer_self`,
  `Polynomial.natDegree_genGegenbauer`, `Polynomial.genGegenbauer_comp_neg_X`,
  `Polynomial.isEven_genGegenbauer_two_mul`, `Polynomial.isOdd_genGegenbauer_two_mul_add_one`,
  `Polynomial.map_genGegenbauer`.
* `Polynomial.genGegenbauer_two_mul_eq_jacobiPoly`,
  `Polynomial.genGegenbauer_two_mul_add_one_eq_jacobiPoly`, `Polynomial.genGegenbauer_zero_param`,
  `Polynomial.two_mul_add_X_mul_genGegenbauer`, `Polynomial.X_mul_genGegenbauer`,
  `Polynomial.one_sub_X_sq_mul_dunklOp_genGegenbauer`,
  `Polynomial.dunkl_eigenrelation_genGegenbauer`.
* `Polynomial.genGegenbauerWeight`, `Polynomial.genGegenbauerNormSq`,
  `Polynomial.intervalIntegrable_genGegenbauerWeight_mul`, `Polynomial.integral_genGegenbauer_mul`,
  `Polynomial.orthonormalGenGegenbauer`, `Polynomial.genGegenbauerRecA`,
  `Polynomial.integral_orthonormalGenGegenbauer_mul`, `Polynomial.X_mul_orthonormalGenGegenbauer`,
  `Polynomial.one_sub_X_sq_mul_dunklOp_orthonormalGenGegenbauer`,
  `Polynomial.dunkl_eigenrelation_orthonormalGenGegenbauer`.
* `Polynomial.genGegenbauer_rat_witness`,
  `Polynomial.genGegenbauer_deg_collapse_of_add_eq_neg_half`,
  `Polynomial.orthonormalGenGegenbauer_sign_flip_witness`.
-/

public section
noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

/-! ### Section 1: Generalized factorials, Dunkl eigenvalues, and normalization constants -/

section Parameters
variable (K : Type*) [Field K]

/-- Second-order Dunkl eigenvalue `Λ_n^{(α, μ)} = -γ_μ(n)(γ_μ(n - 1) + 2α + 2)` (`0` at `n = 0`). -/
def genGegenbauerEigenval (α μ : K) (n : ℕ) : K :=
  if n = 0 then 0 else -dunklGamma μ n * (dunklGamma μ (n - 1) + 2 * α + 2)

/-- Definitional expansion of `Polynomial.genGegenbauerEigenval`. -/
theorem genGegenbauerEigenval_def (α μ : K) (n : ℕ) :
    genGegenbauerEigenval K α μ n =
      if n = 0 then 0
      else -dunklGamma μ n * (dunklGamma μ (n - 1) + 2 * α + 2) := by rfl

@[simp, grind =] theorem genGegenbauerEigenval_zero (α μ : K) :
    genGegenbauerEigenval K α μ 0 = 0 := by rfl

/-- Even-degree Dunkl eigenvalue `Λ_{2m}^{(α, μ)} = -2m(2m + 2α + 2μ + 1)`. -/
theorem genGegenbauerEigenval_two_mul (α μ : K) (m : ℕ) :
    genGegenbauerEigenval K α μ (2 * m) = -2 * (m : K) * (2 * m + 2 * α + 2 * μ + 1) := by
  cases m with
  | zero => simp [genGegenbauerEigenval_def]
  | succ m =>
    rw [genGegenbauerEigenval_def, ite_eq_right (by omega), dunklGamma_two_mul,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, dunklGamma_two_mul_add_one]
    push_cast; ring

/-- Odd-degree Dunkl eigenvalue `Λ_{2m+1}^{(α, μ)} = -(2m + 2μ + 1)(2m + 2α + 2)`. -/
theorem genGegenbauerEigenval_two_mul_add_one (α μ : K) (m : ℕ) :
    genGegenbauerEigenval K α μ (2 * m + 1) =
      -(2 * (m : K) + 2 * μ + 1) * (2 * m + 2 * α + 2) := by
  rw [genGegenbauerEigenval_def, ite_eq_right (by omega), dunklGamma_two_mul_add_one,
    show 2 * m + 1 - 1 = 2 * m by omega, dunklGamma_two_mul]; ring

/-- Generalized factorial `c_μ(r) = 2 ^ r * (r / 2)! * (μ + 1/2)_{r / 2 + r % 2}`. -/
def genGegenbauerNormC (μ : K) (r : ℕ) : K :=
  2 ^ r * ((r / 2)! : K) * (ascPochhammer K (r / 2 + r % 2)).eval (μ + 2⁻¹)

/-- Definitional expansion of `Polynomial.genGegenbauerNormC`. -/
theorem genGegenbauerNormC_def (μ : K) (r : ℕ) :
    genGegenbauerNormC K μ r =
      2 ^ r * ((r / 2)! : K) * (ascPochhammer K (r / 2 + r % 2)).eval (μ + 2⁻¹) := by rfl

@[simp, grind =] theorem genGegenbauerNormC_zero (μ : K) : genGegenbauerNormC K μ 0 = 1 := by
  simp [genGegenbauerNormC_def]

@[simp, grind =] theorem genGegenbauerNormC_two_mul (μ : K) (m : ℕ) :
    genGegenbauerNormC K μ (2 * m) =
      2 ^ (2 * m) * (m ! : K) * (ascPochhammer K m).eval (μ + 2⁻¹) := by
  simp [genGegenbauerNormC_def]

@[simp, grind =] theorem genGegenbauerNormC_two_mul_add_one (μ : K) (m : ℕ) :
    genGegenbauerNormC K μ (2 * m + 1) =
      2 ^ (2 * m + 1) * (m ! : K) * (ascPochhammer K (m + 1)).eval (μ + 2⁻¹) := by
  rw [genGegenbauerNormC_def, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 1) % 2 = 1 by omega]

/-- Recurrence `c_μ(r + 1) = γ_μ(r + 1) * c_μ(r)`. -/
theorem genGegenbauerNormC_succ [CharZero K] (μ : K) (r : ℕ) :
    genGegenbauerNormC K μ (r + 1) = dunklGamma μ (r + 1) * genGegenbauerNormC K μ r := by
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, genGegenbauerNormC_two_mul_add_one, genGegenbauerNormC_two_mul,
      dunklGamma_two_mul_add_one, ascPochhammer_succ_eval, pow_succ]
    linear_combination 2 ^ (2 * m) * (m ! : K) * (ascPochhammer K m).eval (μ + 2⁻¹) *
      mul_inv_cancel₀ (two_ne_zero (α := K))
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, genGegenbauerNormC_two_mul,
      genGegenbauerNormC_two_mul_add_one, dunklGamma_two_mul, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]; push_cast; ring

@[simp, grind =] theorem genGegenbauerNormC_zero_param [CharZero K] (r : ℕ) :
    genGegenbauerNormC K 0 r = (r ! : K) := by
  induction r with
  | zero => simp
  | succ r ih => rw [genGegenbauerNormC_succ, dunklGamma_zero_param, ih,
      Nat.factorial_succ, Nat.cast_mul]

end Parameters

/-! ### Section 2: Definition and basic algebraic properties of `Polynomial.genGegenbauer` -/

section Definition
variable (K : Type*) [Field K]

/-- The generalized Gegenbauer polynomial $S_n^{(\alpha, \mu - 1/2)}(X) \in K[X]$. -/
def genGegenbauer (α μ : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n / 2 + 1),
    C ((-1 : K) ^ k * (ascPochhammer K (n - k)).eval (α + μ + 2⁻¹) /
      ((k ! : K) * genGegenbauerNormC K μ (n - 2 * k)) * (2 : K) ^ (n - 2 * k)) *
      X ^ (n - 2 * k)

/-- Definitional expansion of `Polynomial.genGegenbauer`. -/
theorem genGegenbauer_def (α μ : K) (n : ℕ) :
    genGegenbauer K α μ n = ∑ k ∈ range (n / 2 + 1),
      C ((-1 : K) ^ k * (ascPochhammer K (n - k)).eval (α + μ + 2⁻¹) /
        ((k ! : K) * genGegenbauerNormC K μ (n - 2 * k)) * (2 : K) ^ (n - 2 * k)) *
        X ^ (n - 2 * k) := by rfl

@[simp, grind =] theorem genGegenbauer_zero (α μ : K) : genGegenbauer K α μ 0 = 1 := by
  simp [genGegenbauer_def]

/-- Degree-one formula `S_1^{(α, μ - 1/2)}(X) = ((α + μ + 1/2) / (μ + 1/2)) * X`. -/
theorem genGegenbauer_one [CharZero K] (α μ : K) :
    genGegenbauer K α μ 1 = C ((α + μ + 2⁻¹) / (μ + 2⁻¹)) * X := by
  have hc1 : genGegenbauerNormC K μ 1 = 2 * (μ + 2⁻¹) := by rw [genGegenbauerNormC_def]; simp
  rw [genGegenbauer_def]
  simp only [Nat.reduceDiv, zero_add, range_one, sum_singleton, pow_zero, one_mul, Nat.sub_zero,
    ascPochhammer_one, eval_X, Nat.factorial_zero, Nat.cast_one, mul_zero, pow_one, hc1]
  congr 1; field_simp

/-- Explicit coefficient formula for `Polynomial.genGegenbauer`. -/
theorem coeff_genGegenbauer (α μ : K) (n r : ℕ) :
    (genGegenbauer K α μ n).coeff r =
      if r ≤ n ∧ r % 2 = n % 2 then
        (-1 : K) ^ ((n - r) / 2) * (ascPochhammer K (n - (n - r) / 2)).eval (α + μ + 2⁻¹) /
          ((((n - r) / 2)! : K) * genGegenbauerNormC K μ r) * (2 : K) ^ r
      else 0 := by
  rw [genGegenbauer_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ((n - r) / 2)]
    · have hr : r = n - 2 * ((n - r) / 2) := by omega
      rw [ite_eq_left hr, ← hr]
    · intro k hk _
      exact ite_eq_right (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega)

/-- Degree bound `natDegree (genGegenbauer K α μ n) ≤ n`. -/
theorem natDegree_genGegenbauer_le (α μ : K) (n : ℕ) : (genGegenbauer K α μ n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by rw [coeff_genGegenbauer, ite_eq_right (by omega)]

/-- Top (`X ^ n`) coefficient of `Polynomial.genGegenbauer`. -/
theorem coeff_genGegenbauer_self (α μ : K) (n : ℕ) :
    (genGegenbauer K α μ n).coeff n =
      (ascPochhammer K n).eval (α + μ + 2⁻¹) / genGegenbauerNormC K μ n * (2 : K) ^ n := by
  rw [coeff_genGegenbauer, ite_eq_left ⟨le_rfl, rfl⟩]; simp

/-- Exact natural degree `n` when the leading Pochhammer factor and `c_μ(n)` are nonzero. -/
theorem natDegree_genGegenbauer [CharZero K] (α μ : K) (n : ℕ)
    (hpoch : (ascPochhammer K n).eval (α + μ + 2⁻¹) ≠ 0) (hc : genGegenbauerNormC K μ n ≠ 0) :
    (genGegenbauer K α μ n).natDegree = n :=
  le_antisymm (natDegree_genGegenbauer_le K α μ n) <| le_natDegree_of_ne_zero <| by
    rw [coeff_genGegenbauer_self]
    exact mul_ne_zero (div_ne_zero hpoch hc) (pow_ne_zero n two_ne_zero)

/-- Parity symmetry `S_n^{(α, μ - 1/2)}(-X) = (-1)^n * S_n^{(α, μ - 1/2)}(X)`. -/
theorem genGegenbauer_comp_neg_X (α μ : K) (n : ℕ) :
    (genGegenbauer K α μ n).comp (-X) = C ((-1 : K) ^ n) * genGegenbauer K α μ n := by
  ext r; rw [comp_neg_X_coeff, coeff_C_mul, coeff_genGegenbauer]
  split_ifs with h
  · have : (-1 : K) ^ r = (-1 : K) ^ n := by
      have hev : Even (n - r) := Nat.even_iff.mpr (by omega)
      rw [← Nat.add_sub_of_le h.1, pow_add, hev.neg_one_pow, mul_one]
    rw [this]
  · ring

/-- Even-degree generalized Gegenbauer polynomials are even. -/
theorem isEven_genGegenbauer_two_mul (α μ : K) (m : ℕ) :
    (genGegenbauer K α μ (2 * m)).IsEven := fun r hr ↦ by
  rw [coeff_genGegenbauer, ite_eq_right]; intro ⟨_, hmod⟩; rw [Nat.odd_iff] at hr; omega

/-- Odd-degree generalized Gegenbauer polynomials are odd. -/
theorem isOdd_genGegenbauer_two_mul_add_one (α μ : K) (m : ℕ) :
    (genGegenbauer K α μ (2 * m + 1)).IsOdd := fun r hr ↦ by
  rw [coeff_genGegenbauer, ite_eq_right]; intro ⟨_, hmod⟩; rw [Nat.even_iff] at hr; omega

/-- Functoriality of `Polynomial.genGegenbauer` under field homomorphisms. -/
@[simp] theorem map_genGegenbauer {L : Type*} [Field L] (f : K →+* L) (α μ : K) (n : ℕ) :
    (genGegenbauer K α μ n).map f = genGegenbauer L (f α) (f μ) n := by
  have hpoch : ∀ (m : ℕ) (a : K), f ((ascPochhammer K m).eval a) =
      (ascPochhammer L m).eval (f a) := fun m a ↦ by
    induction m with
    | zero => simp
    | succ m ih => simp only [ascPochhammer_succ_eval, map_mul, map_add, map_natCast, ih]
  have hnorm : ∀ r : ℕ, f (genGegenbauerNormC K μ r) = genGegenbauerNormC L (f μ) r := fun r ↦ by
    simp only [genGegenbauerNormC_def, map_mul, map_pow, map_ofNat, map_natCast, hpoch, map_add,
      map_inv₀]
  rw [genGegenbauer_def, genGegenbauer_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]; congr 2
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast, hpoch, hnorm,
    map_add, map_inv₀]

end Definition

/-! ### Section 3: Jacobi bridges, three-term recurrence, and Dunkl identities -/

section FieldHelpers
variable {K : Type*} [Field K]

private lemma ascPochhammer_eval_add_eq (a : K) (p q : ℕ) :
    (ascPochhammer K (p + q)).eval a =
      (ascPochhammer K p).eval a * (ascPochhammer K q).eval (a + p) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]; ring

private lemma dunklGamma_pred_mul (μ : K) (j : ℕ) :
    dunklGamma μ (2 * j - 1) * (2 * (j : K)) =
      (2 * (j : K) - 1 + 2 * μ) * (2 * (j : K)) := by
  cases j with
  | zero => simp
  | succ j' =>
    rw [show 2 * (j' + 1) - 1 = 2 * j' + 1 by omega, dunklGamma_two_mul_add_one]
    push_cast; ring

private lemma coeff_X_mul_dunklOp_eq (μ : K) (p : K[X]) (r : ℕ) :
    (X * dunklOp μ p).coeff r = dunklGamma μ r * p.coeff r := by
  cases r with | zero => simp | succ r => rw [coeff_X_mul, coeff_dunklOp_eq_dunklGamma]

private lemma coeff_X_sq_mul_dunklOp_sq_eq (μ : K) (p : K[X]) (r : ℕ) :
    (X ^ 2 * dunklOp μ (dunklOp μ p)).coeff r =
      dunklGamma μ (r - 1) * dunklGamma μ r * p.coeff r := by
  rcases r with _ | _ | r
  · simp
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul, coeff_dunklOp_eq_dunklGamma, coeff_dunklOp_eq_dunklGamma]
    simp only [Nat.add_sub_cancel]; ring

private lemma coeff_one_sub_X_sq_mul_dunklOp_eq (μ : K) (p : K[X]) (r : ℕ) :
    ((1 - X ^ 2) * dunklOp μ p).coeff r =
      dunklGamma μ (r + 1) * p.coeff (r + 1) -
        dunklGamma μ (r - 1) * p.coeff (r - 1) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_dunklOp_eq_dunklGamma]
  rcases r with _ | _ | r
  · simp
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul, coeff_dunklOp_eq_dunklGamma, show r + 2 - 1 = r + 1 by omega]

private def baseTerm (α μ : K) (n k r : ℕ) : K :=
  (-1 : K) ^ k * (ascPochhammer K (n - k)).eval (α + μ + 2⁻¹) /
    ((k ! : K) * genGegenbauerNormC K μ r) * (2 : K) ^ r

private lemma coeff_genGegenbauer_base (α μ : K) {n r k : ℕ} (hkr : r + 2 * k = n) :
    (genGegenbauer K α μ n).coeff r = baseTerm α μ n k r := by
  rw [coeff_genGegenbauer, ite_eq_left (by omega), show (n - r) / 2 = k by omega]; rfl

private lemma coeff_succ_eq_base (α μ : K) {n r k : ℕ} (hkr : r + 2 * k = n + 1) :
    (genGegenbauer K α μ (n + 1)).coeff r =
      (α + μ + 2⁻¹ + ((n - k : ℕ) : K)) * baseTerm α μ n k r := by
  rw [coeff_genGegenbauer_base α μ hkr, baseTerm, baseTerm,
    show n + 1 - k = (n - k) + 1 by omega, ascPochhammer_succ_eval]; ring

end FieldHelpers

section CharZeroHelpers
variable {K : Type*} [Field K] [CharZero K]

private lemma genGegenbauerNormC_ne_zero_of_le {μ : K} {r n : ℕ} (hrn : r ≤ n)
    (hn : genGegenbauerNormC K μ n ≠ 0) : genGegenbauerNormC K μ r ≠ 0 := by
  induction n with
  | zero => exact Nat.le_zero.mp hrn ▸ hn
  | succ n ih =>
    rcases eq_or_lt_of_le hrn with rfl | hlt
    · exact hn
    · rw [genGegenbauerNormC_succ] at hn
      exact ih (Nat.lt_succ_iff.mp hlt) (right_ne_zero_of_mul hn)

private lemma dunklGamma_ne_zero_of_le {μ : K} {r n : ℕ} (hr0 : 1 ≤ r) (hrn : r ≤ n)
    (hn : genGegenbauerNormC K μ n ≠ 0) : dunklGamma μ r ≠ 0 := by
  cases r with
  | zero => omega
  | succ r' =>
    have hne := genGegenbauerNormC_ne_zero_of_le hrn hn
    rw [genGegenbauerNormC_succ] at hne; exact left_ne_zero_of_mul hne

private lemma factorial_mul_choose_eq_ascPochhammer_aux (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma coeff_pred_eq_base (α μ : K) {n r k : ℕ} (hkr : r + 2 * k = n + 1) :
    (genGegenbauer K α μ (n - 1)).coeff r = -(k : K) * baseTerm α μ n k r := by
  cases k with
  | zero => rw [coeff_genGegenbauer, ite_eq_right (by omega)]; simp
  | succ k' =>
    have hk'f : (k' ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k'.factorial_ne_zero
    have hk1 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
    rw [coeff_genGegenbauer_base α μ (k := k') (by omega), baseTerm, baseTerm,
      show n - 1 - k' = n - (k' + 1) by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast at hk1 ⊢; field_simp [hk'f, hk1]

private lemma coeff_X_mul_eq_base (α μ : K) {n r k : ℕ} (hkr : r + 2 * k = n + 1)
    (hc : genGegenbauerNormC K μ (n + 1) ≠ 0) :
    (X * genGegenbauer K α μ n).coeff r = (dunklGamma μ r / 2) * baseTerm α μ n k r := by
  cases r with
  | zero => simp
  | succ r' =>
    have hcr' := genGegenbauerNormC_ne_zero_of_le (r := r') (by omega) hc
    have hgr := dunklGamma_ne_zero_of_le (r := r' + 1) (by omega) (by omega) hc
    rw [coeff_X_mul, coeff_genGegenbauer_base α μ (r := r') (k := k) (by omega), baseTerm,
      baseTerm, genGegenbauerNormC_succ K μ r', pow_succ]; field_simp [hcr', hgr]

private lemma coeff_dunkl_up_eq_base (α μ : K) {n r k : ℕ} (hkr : r + 2 * k = n + 1)
    (hc : genGegenbauerNormC K μ (n + 1) ≠ 0) :
    dunklGamma μ (r + 1) * (genGegenbauer K α μ n).coeff (r + 1) =
      -(2 * (k : K) * (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) * baseTerm α μ n k r := by
  cases k with
  | zero => rw [coeff_genGegenbauer, ite_eq_right (by omega)]; simp
  | succ k' =>
    have hcr := genGegenbauerNormC_ne_zero_of_le (r := r) (by omega) hc
    have hgr1 := dunklGamma_ne_zero_of_le (r := r + 1) (by omega) (by omega) hc
    have hk'f : (k' ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k'.factorial_ne_zero
    have hk1 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
    rw [coeff_genGegenbauer_base α μ (r := r + 1) (k := k') (by omega), baseTerm, baseTerm,
      show n - k' = (n - (k' + 1)) + 1 by omega, ascPochhammer_succ_eval,
      genGegenbauerNormC_succ K μ r, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast at hk1 ⊢; field_simp [hcr, hgr1, hk'f, hk1]

private lemma ascPochhammer_eval_pos_real {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma dunklGamma_add_two_alpha_pos_real {α μ : ℝ} (hα : -1 < α)
    (hαμ : -1 / 2 < α + μ) {n : ℕ} (hn : 1 ≤ n) : 0 < dunklGamma μ n + 2 * α := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, dunklGamma_two_mul]
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  · rw [dunklGamma_two_mul_add_one]; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma genGegenbauerNormC_pos_real {μ : ℝ} (hμ : -1 / 2 < μ) (r : ℕ) :
    0 < genGegenbauerNormC ℝ μ r := by
  rw [genGegenbauerNormC_def]
  exact mul_pos (mul_pos (pow_pos two_pos r) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (ascPochhammer_eval_pos_real (by linarith) _)

private lemma ascPochhammer_eval_real_eq_gamma {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a :=
  (Real.Gamma_add_nat_div_Gamma_eq a (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).symm

end CharZeroHelpers

section AlgebraicIdentities
variable {K : Type*} [Field K] [CharZero K]

private lemma jacobiPoly_comp_two_X_sq_sub_one (α β : K) (m : ℕ) :
    (jacobiPoly K α β m).comp (2 * X ^ 2 - 1) =
      ∑ k ∈ range (m + 1),
        C ((-1 : K) ^ k * Ring.choose (β + m) k *
          Ring.choose (2 * m - k + α + β) (m - k)) * X ^ (2 * m - 2 * k) := by
  have hsym : jacobiPoly K α β m = C ((-1 : K) ^ m) * (jacobiPoly K β α m).comp (-X) := by
    have h := congrArg (fun p : K[X] ↦ p.comp (-X)) (jacobiPoly_comp_neg_X K α β m)
    simpa only [comp_assoc, neg_comp, X_comp, neg_neg, comp_X, mul_comp, C_comp] using h
  have hhalf : (C (2 : K)⁻¹ * (X - 1)).comp (1 - 2 * X ^ 2) = -(X ^ 2) := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
    have h2 : (C (2 : K)⁻¹ * C (2 : K) : K[X]) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    calc C (2 : K)⁻¹ * (1 - 2 * X ^ 2 - 1) = -(C (2 : K)⁻¹ * C (2 : K)) * X ^ 2 := by
          rw [C_ofNat]; ring
      _ = -(X ^ 2) := by rw [h2]; ring
  rw [hsym, mul_comp, C_comp, comp_assoc, neg_comp, X_comp,
    show -(2 * X ^ 2 - (1 : K[X])) = 1 - 2 * X ^ 2 by ring,
    jacobiPoly_eq_sum_sub_one, sum_comp, mul_sum, ← sum_range_reflect _ (m + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [mul_comp, C_comp, pow_comp, hhalf]
  rw [neg_pow ((X : K[X]) ^ 2), show m + 1 - 1 - k = m - k by omega,
    show m - (m - k) = k by omega, ← pow_mul, show 2 * (m - k) = 2 * m - 2 * k by omega,
    show (-1 : K[X]) ^ (m - k) = C ((-1 : K) ^ (m - k)) by rw [map_pow, map_neg, map_one]]
  have hpow : (-1 : K) ^ m * (-1 : K) ^ (m - k) = (-1 : K) ^ k := by
    rw [← pow_add, show m + (m - k) = k + 2 * (m - k) by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc, ← mul_assoc, mul_right_comm (C ((-1 : K) ^ m)), ← map_mul, ← map_mul,
    show (m : K) + β + α + ((m - k : ℕ) : K) = 2 * (m : K) - k + α + β by
      rw [Nat.cast_sub hkm]; ring]
  congr 2; linear_combination Ring.choose (β + m) k *
    Ring.choose (2 * (m : K) - k + α + β) (m - k) * hpow

private lemma genGegenbauer_jacobi_coeff (α μ : K) {m k θ : ℕ} (hkm : k ≤ m)
    (hμ : (ascPochhammer K (m + θ)).eval (μ + 2⁻¹) ≠ 0) :
    (-1 : K) ^ k * (ascPochhammer K (2 * m + θ - k)).eval (α + μ + 2⁻¹) /
        ((k ! : K) * (2 ^ (2 * (m - k) + θ) * ((m - k)! : K) *
          (ascPochhammer K (m - k + θ)).eval (μ + 2⁻¹))) * (2 : K) ^ (2 * (m - k) + θ) =
      (ascPochhammer K (m + θ)).eval (α + μ + 2⁻¹) / (ascPochhammer K (m + θ)).eval (μ + 2⁻¹) *
        ((-1 : K) ^ k * Ring.choose (μ - 2⁻¹ + (θ : K) + m) k *
          Ring.choose (2 * m - k + α + (μ - 2⁻¹ + (θ : K))) (m - k)) := by
  have h2i : (2 : K)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  have hpoch_μ := ascPochhammer_eval_add_eq (μ + 2⁻¹) (m - k + θ) k
  rw [show m - k + θ + k = m + θ by omega] at hpoch_μ
  have hpoch_α := ascPochhammer_eval_add_eq (α + μ + 2⁻¹) (m + θ) (m - k)
  rw [show m + θ + (m - k) = 2 * m + θ - k by omega] at hpoch_α
  have hch1 := factorial_mul_choose_eq_ascPochhammer_aux (μ + 2⁻¹ + ((m - k + θ : ℕ) : K)) k
  have hch2 := factorial_mul_choose_eq_ascPochhammer_aux
    (α + μ + 2⁻¹ + ((m + θ : ℕ) : K)) (m - k)
  rw [show μ + 2⁻¹ + ((m - k + θ : ℕ) : K) + (k : K) - 1 = μ - 2⁻¹ + (θ : K) + m by
    push_cast; rw [Nat.cast_sub hkm]; linear_combination h2i] at hch1
  rw [show α + μ + 2⁻¹ + ((m + θ : ℕ) : K) + ((m - k : ℕ) : K) - 1 =
      2 * (m : K) - k + α + (μ - 2⁻¹ + (θ : K)) by
    push_cast; rw [Nat.cast_sub hkm]; linear_combination h2i] at hch2
  have hden1 : (k ! : K) * (2 ^ (2 * (m - k) + θ) * ((m - k)! : K) *
      (ascPochhammer K (m - k + θ)).eval (μ + 2⁻¹)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero)) (left_ne_zero_of_mul (hpoch_μ ▸ hμ)))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hden1 hμ, hpoch_α, hpoch_μ,
    ← hch1, ← hch2]; ring

/-- Even-degree Jacobi bridge:
`S_{2m}^{(α, μ - 1/2)}(X) = ((α + μ + 1/2)_m / (μ + 1/2)_m) * P_m^{(α, μ - 1/2)}(2X^2 - 1)`. -/
theorem genGegenbauer_two_mul_eq_jacobiPoly (α μ : K) (m : ℕ)
    (hμ : (ascPochhammer K m).eval (μ + 2⁻¹) ≠ 0) :
    genGegenbauer K α μ (2 * m) =
      C ((ascPochhammer K m).eval (α + μ + 2⁻¹) / (ascPochhammer K m).eval (μ + 2⁻¹)) *
        (jacobiPoly K α (μ - 2⁻¹) m).comp (2 * X ^ 2 - 1) := by
  rw [genGegenbauer_def, jacobiPoly_comp_two_X_sq_sub_one, mul_sum, show 2 * m / 2 = m by omega]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← mul_assoc, ← map_mul, show 2 * m - 2 * k = 2 * (m - k) by omega,
    genGegenbauerNormC_two_mul]
  congr 2; simpa using genGegenbauer_jacobi_coeff α μ (θ := 0)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hμ

/-- Odd-degree Jacobi bridge:
`S_{2m+1}^{(α, μ - 1/2)}(X) = ((α + μ + 1/2)_{m+1} / (μ + 1/2)_{m+1}) * X *
P_m^{(α, μ + 1/2)}(2X^2 - 1)`. -/
theorem genGegenbauer_two_mul_add_one_eq_jacobiPoly (α μ : K) (m : ℕ)
    (hμ : (ascPochhammer K (m + 1)).eval (μ + 2⁻¹) ≠ 0) :
    genGegenbauer K α μ (2 * m + 1) =
      C ((ascPochhammer K (m + 1)).eval (α + μ + 2⁻¹) /
          (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) *
        X * (jacobiPoly K α (μ + 2⁻¹) m).comp (2 * X ^ 2 - 1) := by
  have h2i : (2 : K)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  rw [genGegenbauer_def, jacobiPoly_comp_two_X_sq_sub_one, mul_sum,
    show (2 * m + 1) / 2 = m by omega]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hx : X * (X : K[X]) ^ (2 * m - 2 * k) = X ^ (2 * (m - k) + 1) := by
    rw [← pow_succ', show 2 * m - 2 * k + 1 = 2 * (m - k) + 1 by omega]
  have hcoef := genGegenbauer_jacobi_coeff α μ (θ := 1) hkm hμ
  rw [show μ - 2⁻¹ + ((1 : ℕ) : K) = μ + 2⁻¹ by push_cast; linear_combination h2i] at hcoef
  rw [show 2 * m + 1 - 2 * k = 2 * (m - k) + 1 by omega, genGegenbauerNormC_two_mul_add_one,
    hcoef, map_mul, ← hx]; ring

/-- Denominator-free three-term recurrence for `Polynomial.genGegenbauer`. -/
theorem two_mul_add_X_mul_genGegenbauer (α μ : K) (n : ℕ)
    (hc : genGegenbauerNormC K μ (n + 1) ≠ 0) :
    C (2 * ((n : K) + α + μ + 2⁻¹)) * X * genGegenbauer K α μ n =
      C (dunklGamma μ (n + 1)) * genGegenbauer K α μ (n + 1) +
        if n = 0 then 0 else C (dunklGamma μ n + 2 * α) *
          genGegenbauer K α μ (n - 1) := by
  have hsum_gamma : dunklGamma μ (n + 1) + dunklGamma μ n =
      2 * (n : K) + 1 + 2 * μ := by
    rw [add_comm, dunklGamma_add_succ]; ring
  ext r; rw [mul_assoc, coeff_C_mul, coeff_add, coeff_C_mul]
  by_cases hpar : r ≤ n + 1 ∧ r % 2 = (n + 1) % 2
  · set k := (n + 1 - r) / 2
    have hkr : r + 2 * k = n + 1 := by omega
    have hgamma_shift : dunklGamma μ (n + 1) - 2 * (k : K) =
        dunklGamma μ r := by
      have hiff : Even (n + 1) ↔ Even r := by simp only [Nat.even_iff]; omega
      simp only [dunklGamma_def, hiff]; split_ifs <;> (rw [← hkr]; push_cast; ring)
    have hprev : (if n = 0 then (0 : K[X]) else
          C (dunklGamma μ n + 2 * α) * genGegenbauer K α μ (n - 1)).coeff r =
        (dunklGamma μ n + 2 * α) * (-(k : K) * baseTerm α μ n k r) := by
      split_ifs with hn0
      · simp [show k = 0 by omega]
      · rw [coeff_C_mul, coeff_pred_eq_base α μ hkr]
    rw [coeff_X_mul_eq_base α μ hkr hc, coeff_succ_eq_base α μ hkr, hprev]
    have hscal : 2 * ((n : K) + α + μ + 2⁻¹) * (dunklGamma μ r / 2) =
        dunklGamma μ (n + 1) * (α + μ + 2⁻¹ + ((n - k : ℕ) : K)) +
          (dunklGamma μ n + 2 * α) * -(k : K) := by
      rw [Nat.cast_sub (by omega : k ≤ n), ← hgamma_shift,
        show (2 : K) * ((n : K) + α + μ + 2⁻¹) *
          ((dunklGamma μ (n + 1) - 2 * (k : K)) / 2) =
          ((n : K) + α + μ + 2⁻¹) * (dunklGamma μ (n + 1) - 2 * (k : K)) by ring]
      linear_combination (k : K) * hsum_gamma - (k : K) * mul_inv_cancel₀ (two_ne_zero (α := K))
    linear_combination baseTerm α μ n k r * hscal
  · have hL : (X * genGegenbauer K α μ n).coeff r = 0 := by
      cases r with
      | zero => simp
      | succ r' => rw [coeff_X_mul, coeff_genGegenbauer, ite_eq_right (by omega)]
    have hR2 : (if n = 0 then (0 : K[X]) else
        C (dunklGamma μ n + 2 * α) * genGegenbauer K α μ (n - 1)).coeff r = 0 := by
      split_ifs with hn0
      · simp
      · rw [coeff_C_mul, coeff_genGegenbauer, ite_eq_right (by omega), mul_zero]
    rw [hL, coeff_genGegenbauer, ite_eq_right hpar, hR2]; ring

/-- Three-term recurrence for `Polynomial.genGegenbauer`. -/
theorem X_mul_genGegenbauer (α μ : K) (n : ℕ) (hc : genGegenbauerNormC K μ (n + 1) ≠ 0)
    (hden : (n : K) + α + μ + 2⁻¹ ≠ 0) :
    X * genGegenbauer K α μ n =
      C (dunklGamma μ (n + 1) / (2 * ((n : K) + α + μ + 2⁻¹))) *
          genGegenbauer K α μ (n + 1) +
        C (if n = 0 then 0 else
            (dunklGamma μ n + 2 * α) / (2 * ((n : K) + α + μ + 2⁻¹))) *
          genGegenbauer K α μ (n - 1) := by
  have h2d : 2 * ((n : K) + α + μ + 2⁻¹) ≠ 0 := mul_ne_zero two_ne_zero hden
  have h := congrArg (C (2 * ((n : K) + α + μ + 2⁻¹))⁻¹ * ·)
    (two_mul_add_X_mul_genGegenbauer α μ n hc)
  rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2d, map_one, one_mul, mul_add,
    ← mul_assoc, ← map_mul, inv_mul_eq_div] at h
  rw [h]; congr 1
  split_ifs
  · simp
  · rw [← mul_assoc, ← map_mul, inv_mul_eq_div]

/-- Classical Gegenbauer specialization at `μ = 0`:
`genGegenbauer K α 0 n = gegenbauerPoly K (α + 2⁻¹) n`. -/
theorem genGegenbauer_zero_param (α : K) (n : ℕ) :
    genGegenbauer K α 0 n = gegenbauerPoly K (α + 2⁻¹) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [genGegenbauer_one, gegenbauerPoly_one, zero_add, add_zero, div_inv_eq_mul,
        mul_comm (α + 2⁻¹) 2]
    | k + 2 =>
      have hc : genGegenbauerNormC K 0 (k + 1 + 1) ≠ 0 := by
        rw [genGegenbauerNormC_zero_param]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrec := two_mul_add_X_mul_genGegenbauer α (0 : K) (k + 1) hc
      rw [ite_eq_right (Nat.succ_ne_zero k), dunklGamma_zero_param,
        dunklGamma_zero_param, add_zero, Nat.add_sub_cancel,
        ih (k + 1) (by omega), ih k (by omega),
        show ((k + 1 : ℕ) : K) + α + 2⁻¹ = (k : K) + 1 + (α + 2⁻¹) by push_cast; ring,
        show ((k + 1 + 1 : ℕ) : K) = (k : K) + 2 by push_cast; ring,
        show ((k + 1 : ℕ) : K) + 2 * α = (k : K) + 2 * (α + 2⁻¹) by
          push_cast; linear_combination -(mul_inv_cancel₀ (two_ne_zero (α := K)))] at hrec
      have hk2 : ((k : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hS : C ((k : K) + 2) * genGegenbauer K α 0 (k + 2) =
          C ((k : K) + 2) * gegenbauerPoly K (α + 2⁻¹) (k + 2) := by
        have hg := gegenbauerPoly_recurrence K (α + 2⁻¹) k
        rw [smul_eq_C_mul] at hg; rw [hg]; linear_combination -hrec
      have hmul := congrArg (C ((k : K) + 2)⁻¹ * ·) hS
      rwa [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk2, map_one, one_mul, one_mul]
        at hmul

/-- Dunkl differential-difference ladder identity for `Polynomial.genGegenbauer`. -/
theorem one_sub_X_sq_mul_dunklOp_genGegenbauer (α μ : K) (n : ℕ)
    (hc : genGegenbauerNormC K μ (n + 1) ≠ 0) (hden : (n : K) + α + μ + 2⁻¹ ≠ 0) :
    (1 - X ^ 2) * dunklOp μ (genGegenbauer K α μ n) =
      -C (dunklGamma μ n *
            (dunklGamma μ (n + 1) / (2 * ((n : K) + α + μ + 2⁻¹)))) *
          genGegenbauer K α μ (n + 1) +
        C (if n = 0 then 0 else
            (dunklGamma μ (n - 1) + 2 * α + 2) *
              ((dunklGamma μ n + 2 * α) / (2 * ((n : K) + α + μ + 2⁻¹)))) *
          genGegenbauer K α μ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have h2d : 2 * ((n : K) + α + μ + 2⁻¹) ≠ 0 := mul_ne_zero two_ne_zero hden
  rw [ite_eq_right hn0]; ext r
  rw [coeff_one_sub_X_sq_mul_dunklOp_eq, coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_C_mul]
  by_cases hpar : r ≤ n + 1 ∧ r % 2 = (n + 1) % 2
  · set k := (n + 1 - r) / 2
    have hkr : r + 2 * k = n + 1 := by omega
    have hdn : dunklGamma μ (r - 1) * (genGegenbauer K α μ n).coeff (r - 1) =
        (dunklGamma μ (r - 1) * dunklGamma μ r / 2) * baseTerm α μ n k r := by
      cases r with
      | zero => simp
      | succ r' =>
        have h := coeff_X_mul_eq_base α μ (n := n) (r := r' + 1) (k := k) hkr hc
        rw [coeff_X_mul] at h; rw [Nat.add_sub_cancel, h]; ring
    rw [coeff_dunkl_up_eq_base α μ hkr hc, hdn, coeff_succ_eq_base α μ hkr,
      coeff_pred_eq_base α μ hkr]
    have hscal :
        -(2 * (k : K) * (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) -
            dunklGamma μ (r - 1) * dunklGamma μ r / 2 =
          -(dunklGamma μ n *
              (dunklGamma μ (n + 1) / (2 * ((n : K) + α + μ + 2⁻¹))) *
              (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) +
            (dunklGamma μ (n - 1) + 2 * α + 2) *
              ((dunklGamma μ n + 2 * α) / (2 * ((n : K) + α + μ + 2⁻¹))) * -(k : K) := by
      set D : K := 2 * ((n : K) + α + μ + 2⁻¹)
      have hclear : D * (-(dunklGamma μ n * (dunklGamma μ (n + 1) / D) *
              (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) +
            (dunklGamma μ (n - 1) + 2 * α + 2) *
              ((dunklGamma μ n + 2 * α) / D) * -(k : K)) =
          -(dunklGamma μ n * dunklGamma μ (n + 1) *
              (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) -
            (dunklGamma μ (n - 1) + 2 * α + 2) *
              (dunklGamma μ n + 2 * α) * (k : K) := by field_simp [h2d]; ring
      apply mul_left_cancel₀ h2d; rw [hclear, Nat.cast_sub (by omega : k ≤ n)]; dsimp only [D]
      have h2i : (2 : K)⁻¹ = 1 / 2 := (one_div 2).symm
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · cases m with
        | zero => omega
        | succ m' =>
          obtain ⟨j, hj⟩ : Odd r := Nat.odd_iff.mpr (by omega)
          have hjk : (j : K) = (m' : K) + 1 - k := by
            have : ((j + k : ℕ) : K) = ((m' + 1 : ℕ) : K) := by
              exact_mod_cast (by omega : j + k = m' + 1)
            push_cast at this; linear_combination this
          rw [← two_mul, dunklGamma_two_mul, dunklGamma_two_mul_add_one,
            show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, dunklGamma_two_mul_add_one,
            hj, dunklGamma_two_mul_add_one, Nat.add_sub_cancel,
            dunklGamma_two_mul, hjk, h2i]; push_cast; ring
      · obtain ⟨j, hj⟩ : Even r := Nat.even_iff.mpr (by omega)
        have hjk : (j : K) = (m : K) + 1 - k := by
          have : ((j + k : ℕ) : K) = ((m + 1 : ℕ) : K) := by
            exact_mod_cast (by omega : j + k = m + 1)
          push_cast at this; linear_combination this
        rw [dunklGamma_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          dunklGamma_two_mul, Nat.add_sub_cancel, dunklGamma_two_mul,
          hj, ← two_mul, dunklGamma_two_mul, dunklGamma_pred_mul, hjk, h2i]
        push_cast; ring
    linear_combination baseTerm α μ n k r * hscal
  · have hL2 : dunklGamma μ (r - 1) * (genGegenbauer K α μ n).coeff (r - 1) = 0 := by
      cases r with
      | zero => simp
      | succ r' => rw [Nat.add_sub_cancel, coeff_genGegenbauer, ite_eq_right (by omega), mul_zero]
    rw [coeff_genGegenbauer, ite_eq_right (by omega), hL2, coeff_genGegenbauer, ite_eq_right hpar,
      coeff_genGegenbauer, ite_eq_right (by omega)]; ring

/-- **Dunkl second-order eigenrelation** for `Polynomial.genGegenbauer`:
`(1 - X^2) * T_μ^2 S_n - 2(α + 1) X * T_μ S_n = Λ_n^{(α, μ)} * S_n`. -/
theorem dunkl_eigenrelation_genGegenbauer (α μ : K) (n : ℕ)
    (hc : genGegenbauerNormC K μ n ≠ 0) :
    (1 - X ^ 2) * dunklOp μ (dunklOp μ (genGegenbauer K α μ n)) -
        C (2 * (α + 1)) * X * dunklOp μ (genGegenbauer K α μ n) =
      C (genGegenbauerEigenval K α μ n) * genGegenbauer K α μ n := by
  ext r
  rw [sub_mul, one_mul, mul_assoc (C (2 * (α + 1))), coeff_sub, coeff_sub,
    coeff_dunklOp_eq_dunklGamma, coeff_dunklOp_eq_dunklGamma, coeff_X_sq_mul_dunklOp_sq_eq,
    coeff_C_mul, coeff_X_mul_dunklOp_eq, coeff_C_mul]
  by_cases hpar : r ≤ n ∧ r % 2 = n % 2
  · set k := (n - r) / 2
    have hkr : r + 2 * k = n := by omega
    have hT2 : dunklGamma μ (r + 1) *
        (dunklGamma μ (r + 1 + 1) * (genGegenbauer K α μ n).coeff (r + 1 + 1)) =
        -(4 * (k : K) * (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) *
          (genGegenbauer K α μ n).coeff r := by
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, coeff_genGegenbauer, ite_eq_right (by omega)]; simp
      · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
        rw [hk'] at hkr ⊢
        have hcr := genGegenbauerNormC_ne_zero_of_le (r := r) (by omega) hc
        have hgr1 := dunklGamma_ne_zero_of_le (r := r + 1) (by omega) (by omega) hc
        have hgr2 := dunklGamma_ne_zero_of_le (r := r + 2) (by omega) (by omega) hc
        have hk'f : (k' ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k'.factorial_ne_zero
        have hk1 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
        rw [coeff_genGegenbauer_base α μ (r := r + 1 + 1) (k := k') (by omega),
          coeff_genGegenbauer_base α μ (r := r) (k := k' + 1) hkr, baseTerm, baseTerm,
          show n - k' = (n - (k' + 1)) + 1 by omega, ascPochhammer_succ_eval,
          genGegenbauerNormC_succ K μ (r + 1), genGegenbauerNormC_succ K μ r,
          pow_succ, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        push_cast at hk1 ⊢; field_simp [hcr, hgr1, hgr2, hk'f, hk1]; ring
    have heig : -(4 * (k : K) * (α + μ + 2⁻¹ + ((n - k : ℕ) : K))) -
          dunklGamma μ (r - 1) * dunklGamma μ r -
          2 * (α + 1) * dunklGamma μ r = genGegenbauerEigenval K α μ n := by
      have h2i : (2 : K)⁻¹ = 1 / 2 := (one_div 2).symm
      rw [Nat.cast_sub (by omega : k ≤ n)]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨j, hj⟩ : Even r := Nat.even_iff.mpr (by omega)
        have hjk : (j : K) = (m : K) - k := by
          have : ((j + k : ℕ) : K) = (m : K) := by exact_mod_cast (by omega : j + k = m)
          push_cast at this; linear_combination this
        rw [← two_mul, genGegenbauerEigenval_two_mul, hj, ← two_mul, dunklGamma_two_mul,
          dunklGamma_pred_mul, hjk, h2i]; push_cast; ring
      · obtain ⟨j, hj⟩ : Odd r := Nat.odd_iff.mpr (by omega)
        have hjk : (j : K) = (m : K) - k := by
          have : ((j + k : ℕ) : K) = (m : K) := by exact_mod_cast (by omega : j + k = m)
          push_cast at this; linear_combination this
        rw [genGegenbauerEigenval_two_mul_add_one, hj, dunklGamma_two_mul_add_one,
          Nat.add_sub_cancel, dunklGamma_two_mul, hjk, h2i]; push_cast; ring
    rw [hT2]; linear_combination (genGegenbauer K α μ n).coeff r * heig
  · have h0 : (genGegenbauer K α μ n).coeff r = 0 := by rw [coeff_genGegenbauer, ite_eq_right hpar]
    have h2 : (genGegenbauer K α μ n).coeff (r + 1 + 1) = 0 := by
      rw [coeff_genGegenbauer, ite_eq_right (by omega)]
    rw [h0, h2]; ring

end AlgebraicIdentities

/-! ### Section 4: Real weight, squared norms, and orthogonality on `[-1, 1]` -/

section RealOrthogonality

/-- The generalized Gegenbauer weight `w_{α, μ}(x) = |x| ^ (2 * μ) * (1 - x ^ 2) ^ α`. -/
def genGegenbauerWeight (α μ x : ℝ) : ℝ := |x| ^ (2 * μ) * (1 - x ^ 2) ^ α

/-- Definitional expansion of `Polynomial.genGegenbauerWeight`. -/
theorem genGegenbauerWeight_def (α μ x : ℝ) :
    genGegenbauerWeight α μ x = |x| ^ (2 * μ) * (1 - x ^ 2) ^ α := by rfl

@[simp, grind =] theorem genGegenbauerWeight_neg (α μ x : ℝ) :
    genGegenbauerWeight α μ (-x) = genGegenbauerWeight α μ x := by simp [genGegenbauerWeight_def]

/-- Nonnegativity of `Polynomial.genGegenbauerWeight` on `[-1, 1]`. -/
theorem genGegenbauerWeight_nonneg {α μ x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ genGegenbauerWeight α μ x := by
  rw [genGegenbauerWeight_def]
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
    (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)

/-- Exact `L²` squared norm `h_n^{(α, μ)}` of `genGegenbauer ℝ α μ n` on `[-1, 1]`. -/
def genGegenbauerNormSq (α μ : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (μ + 1 / 2) ^ 2 * Real.Gamma (((n / 2 : ℕ) : ℝ) + α + μ + 1 / 2 + (n % 2 : ℕ)) *
      Real.Gamma (((n / 2 : ℕ) : ℝ) + α + 1) /
    (Real.Gamma (α + μ + 1 / 2) ^ 2 *
      Real.Gamma (((n / 2 : ℕ) : ℝ) + μ + 1 / 2 + (n % 2 : ℕ)) *
      ((n / 2)! : ℝ) * (2 * ((n / 2 : ℕ) : ℝ) + α + μ + 1 / 2 + (n % 2 : ℕ)))

/-- Definitional expansion of `Polynomial.genGegenbauerNormSq`. -/
theorem genGegenbauerNormSq_def (α μ : ℝ) (n : ℕ) :
    genGegenbauerNormSq α μ n =
      Real.Gamma (μ + 1 / 2) ^ 2 * Real.Gamma (((n / 2 : ℕ) : ℝ) + α + μ + 1 / 2 + (n % 2 : ℕ)) *
          Real.Gamma (((n / 2 : ℕ) : ℝ) + α + 1) /
        (Real.Gamma (α + μ + 1 / 2) ^ 2 *
          Real.Gamma (((n / 2 : ℕ) : ℝ) + μ + 1 / 2 + (n % 2 : ℕ)) *
          ((n / 2)! : ℝ) * (2 * ((n / 2 : ℕ) : ℝ) + α + μ + 1 / 2 + (n % 2 : ℕ))) := by rfl

/-- Even-degree squared norm formula. -/
theorem genGegenbauerNormSq_two_mul (α μ : ℝ) (m : ℕ) :
    genGegenbauerNormSq α μ (2 * m) =
      Real.Gamma (μ + 1 / 2) ^ 2 * Real.Gamma ((m : ℝ) + α + μ + 1 / 2) *
          Real.Gamma ((m : ℝ) + α + 1) /
        (Real.Gamma (α + μ + 1 / 2) ^ 2 * Real.Gamma ((m : ℝ) + μ + 1 / 2) *
          (m ! : ℝ) * (2 * (m : ℝ) + α + μ + 1 / 2)) := by simp [genGegenbauerNormSq_def]

/-- Odd-degree squared norm formula. -/
theorem genGegenbauerNormSq_two_mul_add_one (α μ : ℝ) (m : ℕ) :
    genGegenbauerNormSq α μ (2 * m + 1) =
      Real.Gamma (μ + 1 / 2) ^ 2 * Real.Gamma ((m : ℝ) + α + μ + 3 / 2) *
          Real.Gamma ((m : ℝ) + α + 1) /
        (Real.Gamma (α + μ + 1 / 2) ^ 2 * Real.Gamma ((m : ℝ) + μ + 3 / 2) *
          (m ! : ℝ) * (2 * (m : ℝ) + α + μ + 3 / 2)) := by
  rw [genGegenbauerNormSq_def, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 1) % 2 = 1 by omega,
    show (m : ℝ) + α + μ + 1 / 2 + ((1 : ℕ) : ℝ) = (m : ℝ) + α + μ + 3 / 2 by push_cast; ring,
    show (m : ℝ) + μ + 1 / 2 + ((1 : ℕ) : ℝ) = (m : ℝ) + μ + 3 / 2 by push_cast; ring,
    show 2 * (m : ℝ) + α + μ + 1 / 2 + ((1 : ℕ) : ℝ) = 2 * (m : ℝ) + α + μ + 3 / 2 by
      push_cast; ring]

/-- Degree-zero squared norm `h_0^{(α, μ)} = B(μ + 1/2, α + 1)`. -/
theorem genGegenbauerNormSq_zero {α μ : ℝ} (hμ : -1 / 2 < μ) (hαμ : -1 / 2 < α + μ) :
    genGegenbauerNormSq α μ 0 = ProbabilityTheory.beta (μ + 1 / 2) (α + 1) := by
  rw [genGegenbauerNormSq_def, ProbabilityTheory.beta]
  simp only [Nat.zero_div, Nat.cast_zero, zero_add, Nat.zero_mod, add_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, mul_zero]
  have h1 : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (α + μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : α + μ + 1 / 2 ≠ 0 := by linarith
  rw [show μ + 1 / 2 + (α + 1) = (α + μ + 1 / 2) + 1 by ring, Real.Gamma_add_one h3,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h1) h3) (mul_ne_zero h3 h2)]; ring

/-- Positivity of `genGegenbauerNormSq α μ n` for `-1 < α`, `-1 / 2 < μ`, `-1 / 2 < α + μ`. -/
theorem genGegenbauerNormSq_pos {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (n : ℕ) : 0 < genGegenbauerNormSq α μ n := by
  rw [genGegenbauerNormSq_def]
  have hm : (0 : ℝ) ≤ (n / 2 : ℕ) := Nat.cast_nonneg _
  have hθ : (0 : ℝ) ≤ (n % 2 : ℕ) := Nat.cast_nonneg _
  exact div_pos
    (mul_pos (mul_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (mul_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
      (Real.Gamma_pos_of_pos (by linarith))) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (by linarith))

/-- Rational step ratio `h_{n+1} / h_n` of consecutive squared norms. -/
theorem genGegenbauerNormSq_succ_div {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (n : ℕ) :
    genGegenbauerNormSq α μ (n + 1) / genGegenbauerNormSq α μ n =
      (dunklGamma μ (n + 1) + 2 * α) * (2 * (n : ℝ) + 2 * α + 2 * μ + 1) /
        (dunklGamma μ (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 2 * α + 2 * μ + 1)) := by
  have hΓμ : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓαμ : 0 < Real.Gamma (α + μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [← two_mul, genGegenbauerNormSq_two_mul_add_one, genGegenbauerNormSq_two_mul,
      dunklGamma_two_mul_add_one, div_div_div_eq,
      show Real.Gamma ((m : ℝ) + α + μ + 3 / 2) =
        ((m : ℝ) + α + μ + 1 / 2) * Real.Gamma ((m : ℝ) + α + μ + 1 / 2) by
        rw [show (m : ℝ) + α + μ + 3 / 2 = ((m : ℝ) + α + μ + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by linarith)],
      show Real.Gamma ((m : ℝ) + μ + 3 / 2) =
        ((m : ℝ) + μ + 1 / 2) * Real.Gamma ((m : ℝ) + μ + 1 / 2) by
        rw [show (m : ℝ) + μ + 3 / 2 = ((m : ℝ) + μ + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by linarith)], div_eq_div_iff]
    · push_cast; ring
    · exact ne_of_gt <| mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hΓαμ 2)
        (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))))
        (Nat.cast_pos.mpr m.factorial_pos)) (by linarith))
        (mul_pos (mul_pos (pow_pos hΓμ 2) (Real.Gamma_pos_of_pos (by linarith)))
          (Real.Gamma_pos_of_pos (by linarith)))
    · exact ne_of_gt <| mul_pos (by linarith) (by push_cast; linarith)
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, genGegenbauerNormSq_two_mul,
      genGegenbauerNormSq_two_mul_add_one, dunklGamma_two_mul, Nat.factorial_succ,
      Nat.cast_mul, div_div_div_eq,
      show Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) =
        ((m : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + α + 1) by
        rw [show ((m + 1 : ℕ) : ℝ) + α + 1 = ((m : ℝ) + α + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith)],
      show ((m + 1 : ℕ) : ℝ) + α + μ + 1 / 2 = (m : ℝ) + α + μ + 3 / 2 by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) + μ + 1 / 2 = (m : ℝ) + μ + 3 / 2 by push_cast; ring, div_eq_div_iff]
    · push_cast; ring
    · exact ne_of_gt <| mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hΓαμ 2)
        (Real.Gamma_pos_of_pos (by linarith))) (mul_pos (by positivity)
          (Nat.cast_pos.mpr m.factorial_pos))) (by push_cast; linarith))
        (mul_pos (mul_pos (pow_pos hΓμ 2) (Real.Gamma_pos_of_pos (by linarith)))
          (Real.Gamma_pos_of_pos (by linarith)))
    · exact ne_of_gt <| mul_pos (by positivity) (by push_cast; linarith)

/-- Interval integrability on `[-1, 1]` against `genGegenbauerWeight α μ` for `-1 < α`,
`-1 / 2 < μ`. -/
theorem intervalIntegrable_genGegenbauerWeight_mul {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    IntervalIntegrable (fun x ↦ genGegenbauerWeight α μ x * f x) volume (-1) 1 := by
  have hw01 : IntervalIntegrable (genGegenbauerWeight α μ) volume 0 1 := by
    have hbase := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := (0 : ℝ)) (q := 1)
      (by linarith : -1 < 2 * μ) hα
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ α) (Set.uIcc 0 1) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦ Or.inl <| by
        rw [Set.uIcc_of_le zero_le_one] at hx; dsimp only [Pi.add_apply, id_eq]
        exact ne_of_gt (by linarith [hx.1])
    refine (hbase.mul_continuousOn hcont).congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [genGegenbauerWeight_def, sub_zero, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub,
      show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]; ring
  have hwm10 : IntervalIntegrable (genGegenbauerWeight α μ) volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_neg, neg_zero]
    exact hw01.symm.congr fun x _ ↦ (genGegenbauerWeight_neg α μ x).symm
  exact (hwm10.trans hw01).mul_continuousOn
    (by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hf)

private lemma integral_rpow_mul_comp_two_sq_sub_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ∫ x in (-1 : ℝ)..1, |x| ^ (2 * β + 1) * (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1) =
      2 ^ (-(α + β + 1)) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ β * g t := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ |x| ^ (2 * β + 1) * (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1)) volume (-1) 1 := by
    have hcomp : ContinuousOn (fun x : ℝ ↦ g (2 * x ^ 2 - 1)) (Set.Icc (-1) 1) :=
      hg.comp ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn
        fun x hx ↦ ⟨by nlinarith [sq_nonneg x], by nlinarith [hx.1, hx.2]⟩
    simpa only [genGegenbauerWeight_def, show 2 * (β + 1 / 2) = 2 * β + 1 by ring] using
      intervalIntegrable_genGegenbauerWeight_mul hα (by linarith : -1 / 2 < β + 1 / 2) hcomp
  have h0in : (0 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0in))
    (hint.mono_set (Set.uIcc_subset_uIcc h0in Set.right_mem_uIcc))).symm
  have hneg : ∫ x in (-1 : ℝ)..0,
        |x| ^ (2 * β + 1) * (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1) =
      ∫ x in (0 : ℝ)..1, |x| ^ (2 * β + 1) * (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
      (fun x : ℝ ↦ |x| ^ (2 * β + 1) * (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1))
    simp only [neg_neg, neg_zero, abs_neg, neg_sq] at h; exact h
  rw [hsplit, hneg, ← two_mul]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ ↦ 2 * x ^ 2 - 1) (f' := fun x : ℝ ↦ 4 * x)
    (g := fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * g t)
    ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn
    (fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).congr_deriv (by ring))
    (fun x hx ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx; linarith [hx.1])
  norm_num at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp] with x hx1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [lt_of_le_of_ne hx.2 hx1]
  have hxb : (x ^ 2) ^ β = x ^ (2 * β) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; push_cast; rfl
  have hxpow : x ^ (2 * β) * x = x ^ (2 * β + 1) := by rw [Real.rpow_add hx0, Real.rpow_one]
  have h2pow : (2 : ℝ) ^ (-(α + β + 1)) * 2 ^ α * 2 ^ β * 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos, show -(α + β + 1) + α + β + 2 = (1 : ℝ) by ring, Real.rpow_one]
  rw [abs_of_pos hx0, show 1 - (2 * x ^ 2 - 1) = 2 * (1 - x ^ 2) by ring,
    Real.mul_rpow two_pos.le h1x.le, Real.mul_rpow two_pos.le (sq_nonneg x), hxb]
  calc 2 * (x ^ (2 * β + 1) * (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1))
      = ((2 : ℝ) ^ (-(α + β + 1)) * 2 ^ α * 2 ^ β * 4) * (x ^ (2 * β) * x) *
          (1 - x ^ 2) ^ α * g (2 * x ^ 2 - 1) := by rw [h2pow, hxpow]; ring
    _ = _ := by ring

private lemma integral_genGegenbauer_same_parity {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (m₁ m₂ θ : ℕ) (hθ : θ ≤ 1) :
    ∫ x in (-1 : ℝ)..1,
        (genGegenbauer ℝ α μ (2 * m₁ + θ)).eval x * (genGegenbauer ℝ α μ (2 * m₂ + θ)).eval x *
          genGegenbauerWeight α μ x =
      if m₁ = m₂ then genGegenbauerNormSq α μ (2 * m₁ + θ) else 0 := by
  have hpoch_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (μ + 2⁻¹) := fun k ↦
    ascPochhammer_eval_pos_real (by linarith) k
  have h2i : (2 : ℝ)⁻¹ = 1 / 2 := (one_div 2).symm
  let β : ℝ := μ - 1 / 2 + (θ : ℝ)
  have hβ : -1 < β := by dsimp only [β]; linarith [Nat.cast_nonneg (α := ℝ) θ]
  let c : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ (m + θ)).eval (α + μ + 2⁻¹) /
    (ascPochhammer ℝ (m + θ)).eval (μ + 2⁻¹)
  have hbridge : ∀ m : ℕ, genGegenbauer ℝ α μ (2 * m + θ) =
      C (c m) * X ^ θ * (jacobiPoly ℝ α β m).comp (2 * X ^ 2 - 1) := fun m ↦ by
    rcases (by omega : θ = 0 ∨ θ = 1) with rfl | rfl
    · rw [add_zero, pow_zero, mul_one, genGegenbauer_two_mul_eq_jacobiPoly α μ m (hpoch_pos m).ne']
      rw [show β = μ - 2⁻¹ by dsimp only [β]; rw [h2i]; simp]; rfl
    · rw [pow_one, show β = μ + 2⁻¹ by dsimp only [β]; rw [h2i]; push_cast; ring,
        genGegenbauer_two_mul_add_one_eq_jacobiPoly α μ m (hpoch_pos (m + 1)).ne']
  have hae : (fun x : ℝ ↦ (genGegenbauer ℝ α μ (2 * m₁ + θ)).eval x *
        (genGegenbauer ℝ α μ (2 * m₂ + θ)).eval x * genGegenbauerWeight α μ x) =ᵐ[volume]
      fun x : ℝ ↦ |x| ^ (2 * β + 1) * (1 - x ^ 2) ^ α *
        (c m₁ * c m₂ * ((jacobiPoly ℝ α β m₁).eval (2 * x ^ 2 - 1) *
          (jacobiPoly ℝ α β m₂).eval (2 * x ^ 2 - 1))) := by
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ (0 : ℝ) by rw [ae_iff]; simp] with x hx0
    rw [hbridge m₁, hbridge m₂, genGegenbauerWeight_def]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one]
    have hxpow : |x| ^ (2 * β + 1) = |x| ^ (2 * μ) * x ^ θ * x ^ θ := by
      have habs : |x| ^ (2 * θ) = x ^ θ * x ^ θ := by
        rw [pow_mul, sq_abs, ← pow_mul, two_mul, pow_add]
      rw [show 2 * β + 1 = 2 * μ + ((2 * θ : ℕ) : ℝ) by dsimp only [β]; push_cast; ring,
        Real.rpow_add (abs_pos.mpr hx0), Real.rpow_natCast, habs, mul_assoc]
    rw [hxpow]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ c m₁ * c m₂ *
      ((jacobiPoly ℝ α β m₁).eval t * (jacobiPoly ℝ α β m₂).eval t)) (Set.Icc (-1) 1) :=
    (continuous_const.mul ((jacobiPoly ℝ α β m₁).continuous.mul
      (jacobiPoly ℝ α β m₂).continuous)).continuousOn
  rw [intervalIntegral.integral_congr_ae (hae.mono fun x hx _ ↦ hx),
    integral_rpow_mul_comp_two_sq_sub_one hα hβ hcont,
    show (∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ β * (c m₁ * c m₂ *
          ((jacobiPoly ℝ α β m₁).eval t * (jacobiPoly ℝ α β m₂).eval t))) =
        c m₁ * c m₂ * ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ β *
          (jacobiPoly ℝ α β m₁).eval t * (jacobiPoly ℝ α β m₂).eval t by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [ite_eq_left rfl, genGegenbauerNormSq_def, show (2 * m₁ + θ) / 2 = m₁ by omega,
      show (2 * m₁ + θ) % 2 = θ by omega,
      show (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (jacobiPoly ℝ α β m₁).eval t *
          (jacobiPoly ℝ α β m₁).eval t) =
        fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * ((jacobiPoly ℝ α β m₁).eval t) ^ 2 by ext; ring,
      integral_jacobiPoly_sq hα hβ m₁
        (Or.inr (by dsimp only [β]; linarith [Nat.cast_nonneg (α := ℝ) θ]))]
    have h2c : (2 : ℝ) ^ (-(α + β + 1)) * 2 ^ (α + β + 1) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hc1 : c m₁ = (Real.Gamma ((m₁ : ℝ) + α + μ + 1 / 2 + θ) / Real.Gamma (α + μ + 1 / 2)) /
        (Real.Gamma ((m₁ : ℝ) + μ + 1 / 2 + θ) / Real.Gamma (μ + 1 / 2)) := by
      dsimp only [c]
      rw [ascPochhammer_eval_real_eq_gamma (by linarith),
        ascPochhammer_eval_real_eq_gamma (by linarith), h2i, Nat.cast_add,
        show α + μ + 1 / 2 + ((m₁ : ℝ) + θ) = (m₁ : ℝ) + α + μ + 1 / 2 + θ by ring,
        show μ + 1 / 2 + ((m₁ : ℝ) + θ) = (m₁ : ℝ) + μ + 1 / 2 + θ by ring]
    have hm_nn : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
    have hθ_nn : (0 : ℝ) ≤ θ := Nat.cast_nonneg θ
    rw [hc1,
      show 2 * (m₁ : ℝ) + α + β + 1 = 2 * (m₁ : ℝ) + α + μ + 1 / 2 + θ by dsimp only [β]; ring,
      show (m₁ : ℝ) + β + 1 = (m₁ : ℝ) + μ + 1 / 2 + θ by dsimp only [β]; ring,
      show (m₁ : ℝ) + α + β + 1 = (m₁ : ℝ) + α + μ + 1 / 2 + θ by dsimp only [β]; ring]
    have halg : ∀ (p q G1 G2 G3 G4 G5 F D : ℝ), G1 ≠ 0 → G2 ≠ 0 → G3 ≠ 0 → G4 ≠ 0 → F ≠ 0 →
        D ≠ 0 →
        p * ((G3 / G2 / (G4 / G1)) * (G3 / G2 / (G4 / G1)) * (q / D * (G5 * G4 / (G3 * F)))) =
        (p * q) * (G1 ^ 2 * G3 * G5 / (G2 ^ 2 * G4 * F * D)) :=
      fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 ↦ by field_simp [h1, h2, h3, h4, h5, h6]
    rw [halg _ _ _ _ _ _ _ _ _ (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne' (Nat.cast_ne_zero.mpr m₁.factorial_ne_zero)
      (by linarith), h2c, one_mul]
  · rw [ite_eq_right hm, integral_jacobiPoly_mul_eq_zero hα hβ hm, mul_zero, mul_zero]

/-- **Real `L²` orthogonality and squared norms** of `Polynomial.genGegenbauer` on `[-1, 1]`
against `genGegenbauerWeight α μ` for `-1 < α`, `-1 / 2 < μ`, and `-1 / 2 < α + μ`. -/
theorem integral_genGegenbauer_mul {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (j n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (genGegenbauer ℝ α μ j).eval x * (genGegenbauer ℝ α μ n).eval x *
          genGegenbauerWeight α μ x =
      if j = n then genGegenbauerNormSq α μ n else 0 := by
  by_cases hpar : j % 2 ≠ n % 2
  · rw [ite_eq_right (fun h ↦ hpar (by rw [h]))]
    refine intervalIntegral.integral_eq_zero_of_odd (fun x ↦ ?_) 1
    have hj := congrArg (eval x) (genGegenbauer_comp_neg_X ℝ α μ j)
    have hn := congrArg (eval x) (genGegenbauer_comp_neg_X ℝ α μ n)
    simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] at hj hn
    rw [hj, hn, genGegenbauerWeight_neg]
    have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ n = -1 := by
      rw [← pow_add, (Nat.odd_iff.mpr (by omega : (j + n) % 2 = 1)).neg_one_pow]
    linear_combination (genGegenbauer ℝ α μ j).eval x * (genGegenbauer ℝ α μ n).eval x *
      genGegenbauerWeight α μ x * hpow
  · push Not at hpar
    rw [show j = 2 * (j / 2) + j % 2 by omega, show n = 2 * (n / 2) + j % 2 by omega,
      integral_genGegenbauer_same_parity hα hμ hαμ (j / 2) (n / 2) (j % 2) (by omega)]
    by_cases hdiv : j / 2 = n / 2
    · rw [ite_eq_left hdiv, ite_eq_left (by omega), hdiv]
    · rw [ite_eq_right hdiv, ite_eq_right (by omega)]

end RealOrthogonality

/-! ### Section 5: Orthonormal generalized Gegenbauer system -/

section OrthonormalSystem

/-- Orthonormal generalized Gegenbauer polynomial `s_n = h_n^{-1/2} * S_n`. -/
def orthonormalGenGegenbauer (α μ : ℝ) (n : ℕ) : ℝ[X] :=
  C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) * genGegenbauer ℝ α μ n

/-- Definitional expansion of `Polynomial.orthonormalGenGegenbauer`. -/
theorem orthonormalGenGegenbauer_def (α μ : ℝ) (n : ℕ) :
    orthonormalGenGegenbauer α μ n =
      C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) * genGegenbauer ℝ α μ n := by rfl

@[simp, grind =] theorem orthonormalGenGegenbauer_zero (α μ : ℝ) :
    orthonormalGenGegenbauer α μ 0 = C (1 / Real.sqrt (genGegenbauerNormSq α μ 0)) := by
  simp [orthonormalGenGegenbauer_def]

/-- Exact natural degree of `orthonormalGenGegenbauer α μ n`. -/
theorem natDegree_orthonormalGenGegenbauer {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (n : ℕ) : (orthonormalGenGegenbauer α μ n).natDegree = n := by
  rw [orthonormalGenGegenbauer_def,
    natDegree_C_mul (one_div_ne_zero (Real.sqrt_pos.mpr (genGegenbauerNormSq_pos hα hμ hαμ n)).ne')]
  exact natDegree_genGegenbauer ℝ α μ n (ascPochhammer_eval_pos_real (by linarith) n).ne'
    (genGegenbauerNormC_pos_real hμ n).ne'

/-- Nonvanishing of `orthonormalGenGegenbauer α μ n`. -/
theorem orthonormalGenGegenbauer_ne_zero {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (n : ℕ) : orthonormalGenGegenbauer α μ n ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff n) h
  rw [orthonormalGenGegenbauer_def, coeff_C_mul, coeff_genGegenbauer_self, coeff_zero] at hc
  exact mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr (genGegenbauerNormSq_pos hα hμ hαμ n)).ne')
    (mul_ne_zero (div_ne_zero (ascPochhammer_eval_pos_real (by linarith) n).ne'
      (genGegenbauerNormC_pos_real hμ n).ne') (pow_ne_zero n two_ne_zero)) hc

/-- Parity symmetry of `Polynomial.orthonormalGenGegenbauer`. -/
theorem orthonormalGenGegenbauer_comp_neg_X (α μ : ℝ) (n : ℕ) :
    (orthonormalGenGegenbauer α μ n).comp (-X) =
      C ((-1 : ℝ) ^ n) * orthonormalGenGegenbauer α μ n := by
  rw [orthonormalGenGegenbauer_def, mul_comp, C_comp, genGegenbauer_comp_neg_X]; ring

/-- Positive recurrence coefficient `a_n^{(α, μ)}` (`a_0 = 0`). -/
def genGegenbauerRecA (α μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else Real.sqrt (dunklGamma μ n * (dunklGamma μ n + 2 * α) /
    ((2 * (n : ℝ) + 2 * α + 2 * μ - 1) * (2 * (n : ℝ) + 2 * α + 2 * μ + 1)))

/-- Definitional expansion of `Polynomial.genGegenbauerRecA`. -/
theorem genGegenbauerRecA_def (α μ : ℝ) (n : ℕ) :
    genGegenbauerRecA α μ n =
      if n = 0 then 0
      else Real.sqrt (dunklGamma μ n * (dunklGamma μ n + 2 * α) /
        ((2 * (n : ℝ) + 2 * α + 2 * μ - 1) * (2 * (n : ℝ) + 2 * α + 2 * μ + 1))) := by rfl

@[simp, grind =] theorem genGegenbauerRecA_zero (α μ : ℝ) : genGegenbauerRecA α μ 0 = 0 := by rfl

/-- Positivity of `genGegenbauerRecA α μ n` for `1 ≤ n`. -/
theorem genGegenbauerRecA_pos {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) {n : ℕ} (hn : 1 ≤ n) : 0 < genGegenbauerRecA α μ n := by
  rw [genGegenbauerRecA_def, ite_eq_right (by omega)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.sqrt_pos.mpr <| div_pos
    (mul_pos (dunklGamma_pos hμ hn)
      (dunklGamma_add_two_alpha_pos_real hα hαμ hn))
    (mul_pos (by linarith) (by linarith))

/-- Square of `genGegenbauerRecA α μ n` for `1 ≤ n`. -/
theorem genGegenbauerRecA_sq {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) {n : ℕ} (hn : 1 ≤ n) :
    genGegenbauerRecA α μ n ^ 2 =
      dunklGamma μ n * (dunklGamma μ n + 2 * α) /
        ((2 * (n : ℝ) + 2 * α + 2 * μ - 1) * (2 * (n : ℝ) + 2 * α + 2 * μ + 1)) := by
  rw [genGegenbauerRecA_def, ite_eq_right (by omega)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.sq_sqrt (div_nonneg
    (mul_nonneg (dunklGamma_pos hμ hn).le
      (dunklGamma_add_two_alpha_pos_real hα hαμ hn).le)
    (mul_nonneg (by linarith) (by linarith)))

/-- Orthonormality of `Polynomial.orthonormalGenGegenbauer` on `[-1, 1]`. -/
theorem integral_orthonormalGenGegenbauer_mul {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (j n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (orthonormalGenGegenbauer α μ j).eval x * (orthonormalGenGegenbauer α μ n).eval x *
          genGegenbauerWeight α μ x =
      if j = n then 1 else 0 := by
  rw [show (fun x : ℝ ↦ (orthonormalGenGegenbauer α μ j).eval x *
        (orthonormalGenGegenbauer α μ n).eval x * genGegenbauerWeight α μ x) =
      fun x : ℝ ↦ (1 / Real.sqrt (genGegenbauerNormSq α μ j) *
          (1 / Real.sqrt (genGegenbauerNormSq α μ n))) *
        ((genGegenbauer ℝ α μ j).eval x * (genGegenbauer ℝ α μ n).eval x *
          genGegenbauerWeight α μ x) by
      ext x; simp only [orthonormalGenGegenbauer_def, eval_mul, eval_C]; ring,
    intervalIntegral.integral_const_mul, integral_genGegenbauer_mul hα hμ hαμ j n]
  split_ifs with h
  · subst h; have hpos := genGegenbauerNormSq_pos hα hμ hαμ j
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hpos.le, one_div_mul_cancel hpos.ne']
  · rw [mul_zero]

private lemma rec_up_scale {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (n : ℕ) :
    (dunklGamma μ (n + 1) / (2 * ((n : ℝ) + α + μ + 2⁻¹))) *
        (Real.sqrt (genGegenbauerNormSq α μ (n + 1)) / Real.sqrt (genGegenbauerNormSq α μ n)) =
      genGegenbauerRecA α μ (n + 1) := by
  have hhn := genGegenbauerNormSq_pos hα hμ hαμ n
  have hhn1 := genGegenbauerNormSq_pos hα hμ hαμ (n + 1)
  have hden : 0 < 2 * ((n : ℝ) + α + μ + 2⁻¹) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (sq_eq_sq₀ (mul_pos (div_pos (dunklGamma_pos hμ (by omega)) hden)
    (div_pos (Real.sqrt_pos.mpr hhn1) (Real.sqrt_pos.mpr hhn))).le
    (genGegenbauerRecA_pos hα hμ hαμ (by omega)).le).mp ?_
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hhn1.le, Real.sq_sqrt hhn.le,
    genGegenbauerNormSq_succ_div hα hμ hαμ n, genGegenbauerRecA_sq hα hμ hαμ (by omega)]
  have hγ := (dunklGamma_pos hμ (n := n + 1) (by omega)).ne'
  have hd2 : 2 * ((n + 1 : ℕ) : ℝ) + 2 * α + 2 * μ - 1 ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd3 : 2 * ((n + 1 : ℕ) : ℝ) + 2 * α + 2 * μ + 1 ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  field_simp [hγ, hden.ne', hd2, hd3]; push_cast; ring

private lemma rec_down_scale {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) {n : ℕ} (hn : 1 ≤ n) :
    ((dunklGamma μ n + 2 * α) / (2 * ((n : ℝ) + α + μ + 2⁻¹))) *
        (Real.sqrt (genGegenbauerNormSq α μ (n - 1)) / Real.sqrt (genGegenbauerNormSq α μ n)) =
      genGegenbauerRecA α μ n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hhk := genGegenbauerNormSq_pos hα hμ hαμ k
    have hhk1 := genGegenbauerNormSq_pos hα hμ hαμ (k + 1)
    have hden : 0 < 2 * (((k + 1 : ℕ) : ℝ) + α + μ + 2⁻¹) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (sq_eq_sq₀ (mul_pos (div_pos (dunklGamma_add_two_alpha_pos_real hα hαμ
      (by omega)) hden) (div_pos (Real.sqrt_pos.mpr hhk) (Real.sqrt_pos.mpr hhk1))).le
      (genGegenbauerRecA_pos hα hμ hαμ (by omega)).le).mp ?_
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hhk.le, Real.sq_sqrt hhk1.le,
      ← inv_div (genGegenbauerNormSq α μ (k + 1)), genGegenbauerNormSq_succ_div hα hμ hαμ k,
      inv_div, genGegenbauerRecA_sq hα hμ hαμ (by omega)]
    have hγa := (dunklGamma_add_two_alpha_pos_real hα hαμ (n := k + 1) (by omega)).ne'
    have hd2 : 2 * (k : ℝ) + 2 * α + 2 * μ + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd3 : 2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 2 * μ - 1 ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd4 : 2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 2 * μ + 1 ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hγa, hden.ne', hd2, hd3, hd4]; push_cast; ring

/-- Symmetric three-term recurrence `a_n s_{n-1} + a_{n+1} s_{n+1} = X * s_n`. -/
theorem X_mul_orthonormalGenGegenbauer {α μ : ℝ} (hα : -1 < α) (hμ : -1 / 2 < μ)
    (hαμ : -1 / 2 < α + μ) (n : ℕ) :
    C (genGegenbauerRecA α μ n) * orthonormalGenGegenbauer α μ (n - 1) +
        C (genGegenbauerRecA α μ (n + 1)) * orthonormalGenGegenbauer α μ (n + 1) =
      X * orthonormalGenGegenbauer α μ n := by
  have hrec := X_mul_genGegenbauer α μ n (genGegenbauerNormC_pos_real hμ (n + 1)).ne'
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hhn1 := (Real.sqrt_pos.mpr (genGegenbauerNormSq_pos hα hμ hαμ (n + 1))).ne'
  have hup : C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) *
        C (dunklGamma μ (n + 1) / (2 * ((n : ℝ) + α + μ + 2⁻¹))) *
        genGegenbauer ℝ α μ (n + 1) =
      C (genGegenbauerRecA α μ (n + 1)) * orthonormalGenGegenbauer α μ (n + 1) := by
    rw [orthonormalGenGegenbauer_def, ← mul_assoc, ← map_mul, ← map_mul, ← rec_up_scale hα hμ hαμ n]
    congr 2; field_simp [hhn1]
  have hdn : C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) *
        C (if n = 0 then 0 else
          (dunklGamma μ n + 2 * α) / (2 * ((n : ℝ) + α + μ + 2⁻¹))) *
        genGegenbauer ℝ α μ (n - 1) =
      C (genGegenbauerRecA α μ n) * orthonormalGenGegenbauer α μ (n - 1) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hhn' := (Real.sqrt_pos.mpr (genGegenbauerNormSq_pos hα hμ hαμ (n - 1))).ne'
      rw [ite_eq_right hn0, orthonormalGenGegenbauer_def, ← mul_assoc, ← map_mul, ← map_mul,
        ← rec_down_scale hα hμ hαμ (Nat.pos_of_ne_zero hn0)]; congr 2; field_simp [hhn']
  calc C (genGegenbauerRecA α μ n) * orthonormalGenGegenbauer α μ (n - 1) +
        C (genGegenbauerRecA α μ (n + 1)) * orthonormalGenGegenbauer α μ (n + 1)
      = C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) * (X * genGegenbauer ℝ α μ n) := by
        rw [hrec, mul_add, ← mul_assoc, ← mul_assoc, hup, hdn, add_comm]
    _ = X * orthonormalGenGegenbauer α μ n := by rw [orthonormalGenGegenbauer_def]; ring

/-- Dunkl ladder identity for `Polynomial.orthonormalGenGegenbauer`. -/
theorem one_sub_X_sq_mul_dunklOp_orthonormalGenGegenbauer {α μ : ℝ} (hα : -1 < α)
    (hμ : -1 / 2 < μ) (hαμ : -1 / 2 < α + μ) (n : ℕ) :
    (1 - X ^ 2) * dunklOp μ (orthonormalGenGegenbauer α μ n) =
      -C (dunklGamma μ n * genGegenbauerRecA α μ (n + 1)) *
          orthonormalGenGegenbauer α μ (n + 1) +
        C (if n = 0 then 0 else
            (dunklGamma μ (n - 1) + 2 * α + 2) * genGegenbauerRecA α μ n) *
          orthonormalGenGegenbauer α μ (n - 1) := by
  have hlad := one_sub_X_sq_mul_dunklOp_genGegenbauer α μ n
    (genGegenbauerNormC_pos_real hμ (n + 1)).ne' (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hhn1 := (Real.sqrt_pos.mpr (genGegenbauerNormSq_pos hα hμ hαμ (n + 1))).ne'
  rw [orthonormalGenGegenbauer_def, dunklOp_C_mul,
    show (1 - X ^ 2) * (C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) *
        dunklOp μ (genGegenbauer ℝ α μ n)) =
      C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) *
        ((1 - X ^ 2) * dunklOp μ (genGegenbauer ℝ α μ n)) by ring, hlad, mul_add]
  congr 1
  · rw [orthonormalGenGegenbauer_def, neg_mul, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← rec_up_scale hα hμ hαμ n]; congr 3; field_simp [hhn1]
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hhn' := (Real.sqrt_pos.mpr (genGegenbauerNormSq_pos hα hμ hαμ (n - 1))).ne'
      rw [ite_eq_right hn0, ite_eq_right hn0, orthonormalGenGegenbauer_def, ← mul_assoc,
        ← mul_assoc, ← map_mul, ← map_mul, ← rec_down_scale hα hμ hαμ (Nat.pos_of_ne_zero hn0)]
      congr 2; field_simp [hhn']

/-- Second-order Dunkl eigenrelation for `Polynomial.orthonormalGenGegenbauer`. -/
theorem dunkl_eigenrelation_orthonormalGenGegenbauer {α μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    (1 - X ^ 2) * dunklOp μ (dunklOp μ (orthonormalGenGegenbauer α μ n)) -
        C (2 * (α + 1)) * X * dunklOp μ (orthonormalGenGegenbauer α μ n) =
      C (genGegenbauerEigenval ℝ α μ n) * orthonormalGenGegenbauer α μ n := by
  have heig := dunkl_eigenrelation_genGegenbauer α μ n (genGegenbauerNormC_pos_real hμ n).ne'
  have h := congrArg (C (1 / Real.sqrt (genGegenbauerNormSq α μ n)) * ·) heig
  rw [orthonormalGenGegenbauer_def, dunklOp_C_mul, dunklOp_C_mul]; linear_combination h

end OrthonormalSystem

/-! ### Section 6: Concrete non-vacuity and erratum-sharpness witnesses -/

section Witnesses

/-- Concrete rational evaluation: `S_2^{(1, 1/2)}(X) = (35 / 6) X^2 - 5 / 2`. -/
theorem genGegenbauer_rat_witness :
    genGegenbauer ℚ 1 1 2 = C (35 / 6 : ℚ) * X ^ 2 - C (5 / 2 : ℚ) := by
  have hc2 : genGegenbauerNormC ℚ 1 2 = 6 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, genGegenbauerNormC_two_mul]; norm_num
  rw [genGegenbauer_def, show (2 : ℕ) / 2 + 1 = 2 by rfl, sum_range_succ, range_one, sum_singleton]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_zero,
    pow_one, show (2 : ℕ) - 1 = 1 by rfl, Nat.factorial_one, mul_one, show (2 : ℕ) - 2 = 0 by rfl,
    ascPochhammer_one, ascPochhammer_succ_eval, eval_X, genGegenbauerNormC_zero, hc2]
  norm_num [sub_eq_add_neg]

/-- Boundary sharpness witness: when `α + μ = -1 / 2`, every positive-degree generalized Gegenbauer
polynomial collapses to `0`. -/
theorem genGegenbauer_deg_collapse_of_add_eq_neg_half {K : Type*} [Field K] (μ : K) (n : ℕ) :
    genGegenbauer K (-2⁻¹ - μ) μ (n + 1) = 0 := by
  rw [genGegenbauer_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hnk : 1 ≤ n + 1 - k := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + 1 - k ≠ 0)
  rw [hm, show (-2⁻¹ - μ) + μ + 2⁻¹ = (0 : K) by ring, ascPochhammer_succ_left, eval_mul, eval_X,
    zero_mul, mul_zero, zero_div, zero_mul, map_zero, zero_mul]

/-- Sign-flip sharpness witness: at `α = -3 / 4`, `μ = -1 / 4` (`-1 < α`, `-1 / 2 < μ`,
`α + μ = -1 < -1 / 2`), the positive-root orthonormal recurrence fails at `n = 0`, `x = 1 / 3`. -/
theorem orthonormalGenGegenbauer_sign_flip_witness :
    (X * orthonormalGenGegenbauer (-3 / 4) (-1 / 4) 0).eval (1 / 3) ≠
      (C (genGegenbauerRecA (-3 / 4) (-1 / 4) 1) *
        orthonormalGenGegenbauer (-3 / 4) (-1 / 4) 1).eval (1 / 3) := by
  have hΓq : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓh : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ5 : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓnh : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.Gamma (1 / 2 : ℝ) := by
    have h := Real.Gamma_add_one (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h; linarith
  have hh0 : 0 < genGegenbauerNormSq (-3 / 4) (-1 / 4) 0 := by
    rw [genGegenbauerNormSq_def]
    simp only [Nat.zero_div, Nat.cast_zero, Nat.zero_mod, Nat.factorial_zero, Nat.cast_one,
      mul_one, mul_zero]
    rw [show (0 : ℝ) + -1 / 4 + 1 / 2 + 0 = 1 / 4 by norm_num,
      show (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num,
      show (-3 / 4 : ℝ) + -1 / 4 + 1 / 2 = -1 / 2 by norm_num,
      show (0 : ℝ) + -3 / 4 + 1 = 1 / 4 by norm_num,
      show (0 : ℝ) + -3 / 4 + -1 / 4 + 1 / 2 + 0 = -1 / 2 by norm_num, hΓnh,
      show Real.Gamma (1 / 4) ^ 2 * (-2 * Real.Gamma (1 / 2)) * Real.Gamma (1 / 4) /
        ((-2 * Real.Gamma (1 / 2)) ^ 2 * Real.Gamma (1 / 4) * (-1 / 2)) =
        Real.Gamma (1 / 4) ^ 2 / Real.Gamma (1 / 2) by field_simp [hΓq.ne', hΓh.ne']]
    positivity
  have hh1 : 0 < genGegenbauerNormSq (-3 / 4) (-1 / 4) 1 := by
    rw [genGegenbauerNormSq_def]
    simp only [Nat.reduceDiv, Nat.cast_zero, Nat.reduceMod, Nat.cast_one, Nat.factorial_zero,
      mul_one, mul_zero]
    rw [show (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num,
      show (0 : ℝ) + -3 / 4 + -1 / 4 + 1 / 2 + 1 = 1 / 2 by norm_num,
      show (0 : ℝ) + -3 / 4 + 1 = 1 / 4 by norm_num,
      show (-3 / 4 : ℝ) + -1 / 4 + 1 / 2 = -1 / 2 by norm_num,
      show (0 : ℝ) + -1 / 4 + 1 / 2 + 1 = 5 / 4 by norm_num, hΓnh]
    have hsq : 0 < (-2 * Real.Gamma (1 / 2)) ^ 2 := by nlinarith [hΓh]
    positivity
  have ha1 : 0 < genGegenbauerRecA (-3 / 4) (-1 / 4) 1 := by
    rw [genGegenbauerRecA_def, ite_eq_right Nat.one_ne_zero,
      show dunklGamma (-1 / 4 : ℝ) 1 = 1 / 2 by
        rw [dunklGamma_def, ite_eq_right (by decide)]; norm_num]
    norm_num
  have hS1 : (genGegenbauer ℝ (-3 / 4) (-1 / 4) 1).eval (1 / 3) = -(2 / 3 : ℝ) := by
    rw [genGegenbauer_one]; norm_num
  have hlhs : 0 < (X * orthonormalGenGegenbauer (-3 / 4) (-1 / 4) 0).eval (1 / 3) := by
    rw [orthonormalGenGegenbauer_zero, eval_mul, eval_X, eval_C]
    exact mul_pos (by norm_num) (one_div_pos.mpr (Real.sqrt_pos.mpr hh0))
  have hrhs : (C (genGegenbauerRecA (-3 / 4) (-1 / 4) 1) *
      orthonormalGenGegenbauer (-3 / 4) (-1 / 4) 1).eval (1 / 3) < 0 := by
    rw [orthonormalGenGegenbauer_def, eval_mul, eval_C, eval_mul, eval_C, hS1]
    have hpos : 0 < genGegenbauerRecA (-3 / 4) (-1 / 4) 1 *
        (1 / Real.sqrt (genGegenbauerNormSq (-3 / 4) (-1 / 4) 1)) :=
      mul_pos ha1 (one_div_pos.mpr (Real.sqrt_pos.mpr hh1))
    linarith
  linarith

end Witnesses

end Polynomial
