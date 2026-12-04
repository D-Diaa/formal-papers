module

public import PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensor
public import PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensorTopology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases

/-!
# Tensor Exponential, Truncated Exponential, and Discrete Signature Product Expansions

This module develops the diagonal tensor powers, truncated and full formal tensor exponentials,
linear degree-$1$ lifts, discrete simplex combinatorics, and exact degree-$m$ expansions of
non-commutative products in `ExtendedTensorAlgebra R M`:

1. **Diagonal tensor powers and formal exponentials**: `tensorPowerDiag`, `invFactScalar`,
   `truncatedTensorExp`, `tensorExp`, and `oneAddOfVector`, together with the one-parameter
   subgroup law `tensorExp_smul_mul_tensorExp_smul`, multiplicative invertibility
   (`isUnit_truncatedTensorExp`, `isUnit_tensorExp`, `isUnit_oneAddOfVector`), and the
   identification `truncatedTensorExp_one_eq_oneAddOfVector`.
2. **Discrete simplices and multi-index factorials**: the strict simplex `strictSimplex`, the weak
   simplex `weakSimplex`, index multiplicities `multiIndexCount`, multi-index factorials
   `multiIndexFactorial`, maximum multiplicity `multiIndexMaxMult`, and the order-$p$ weight
   `orderPCoeff`.
3. **Non-commutative product expansions and multinomial identity**: ordered products
   `orderPSignatureProd`, `orderOneSignatureProd`, and `expSignatureProd`, their Chen
   snoc/concatenation recursions, closed-form degree-$m$ simplex expansions
   (`coeff_orderPSignatureProd`, `coeff_orderOneSignatureProd`, `coeff_expSignatureProd`), rank-$1$
   multilinear dual pairings (`multilinearMapToDual_coeff_orderOneSignatureProd`,
   `multilinearMapToDual_coeff_orderPSignatureProd`), the weak-simplex multinomial identity
   `sum_weakSimplex_inv_factorial_prod`, and a concrete non-commutativity witness
   `exists_tensorExp_noncomm_euclidean_two`.

All results are proved under standard Lean axioms.

## Main declarations

- `ExtendedTensorAlgebra.tensorPowerDiag`, `ExtendedTensorAlgebra.invFactScalar`,
  `ExtendedTensorAlgebra.truncatedTensorExp`, `ExtendedTensorAlgebra.tensorExp`,
  `ExtendedTensorAlgebra.oneAddOfVector`.
- `ExtendedTensorAlgebra.tensorExp_smul_mul_tensorExp_smul`,
  `ExtendedTensorAlgebra.tensorExp_mul_tensorExp_neg`,
  `ExtendedTensorAlgebra.tensorExp_neg_mul_tensorExp`,
  `ExtendedTensorAlgebra.isUnit_tensorExp`, `ExtendedTensorAlgebra.isUnit_truncatedTensorExp`,
  `ExtendedTensorAlgebra.isUnit_oneAddOfVector`,
  `ExtendedTensorAlgebra.truncatedTensorExp_one_eq_oneAddOfVector`.
- `ExtendedTensorAlgebra.strictSimplex`, `ExtendedTensorAlgebra.weakSimplex`,
  `ExtendedTensorAlgebra.multiIndexCount`, `ExtendedTensorAlgebra.multiIndexFactorial`,
  `ExtendedTensorAlgebra.multiIndexMaxMult`, `ExtendedTensorAlgebra.orderPCoeff`.
- `ExtendedTensorAlgebra.orderPSignatureProd`, `ExtendedTensorAlgebra.orderOneSignatureProd`,
  `ExtendedTensorAlgebra.expSignatureProd`, `ExtendedTensorAlgebra.coeff_orderPSignatureProd`,
  `ExtendedTensorAlgebra.coeff_orderOneSignatureProd`,
  `ExtendedTensorAlgebra.coeff_expSignatureProd`,
  `ExtendedTensorAlgebra.multilinearMapToDual_coeff_orderOneSignatureProd`,
  `ExtendedTensorAlgebra.multilinearMapToDual_coeff_orderPSignatureProd`,
  `ExtendedTensorAlgebra.sum_weakSimplex_inv_factorial_prod`,
  `ExtendedTensorAlgebra.exists_tensorExp_noncomm_euclidean_two`.
-/

public section

open scoped TensorProduct

namespace ExtendedTensorAlgebra

/-! ### 1. Diagonal Tensor Powers, Truncated Exponential, Tensor Exponential, and Linear Lift -/

section TensorPowers

/-- Diagonal `m`-fold pure tensor $v^{\otimes m} \in M^{\otimes m}$. -/
noncomputable def tensorPowerDiag (R : Type*) [CommSemiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (v : M) (m : ℕ) : ⨂[R]^m M :=
  PiTensorProduct.tprod R (fun _ : Fin m ↦ v)

/-- Linear degree-`1` algebraic lift $1 + v \in T((M))$. -/
noncomputable def oneAddOfVector (R : Type*) [CommSemiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (v : M) : ExtendedTensorAlgebra R M :=
  1 + ofVector (R := R) v

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `tensorPowerDiag`. -/
lemma tensorPowerDiag_def (v : M) (m : ℕ) :
    tensorPowerDiag R v m = PiTensorProduct.tprod R (fun _ : Fin m ↦ v) := by rfl

/-- The `0`-th diagonal tensor power equals the graded unit `1 ∈ M^{\otimes 0}`. -/
@[simp, grind =] lemma tensorPowerDiag_zero (v : M) :
    tensorPowerDiag R v 0 = (TensorPower.gOne (R := R) (M := M)).one := by
  rw [tensorPowerDiag_def, TensorPower.gOne_def]
  congr 1
  funext i
  exact Fin.elim0 i

/-- The `1`-st diagonal tensor power identifies with `v` via `TauCeti.TensorPower.oneEquiv`. -/
@[simp, grind =] lemma tensorPowerDiag_one (v : M) :
    tensorPowerDiag R v 1 = (TauCeti.TensorPower.oneEquiv R M).symm v := by
  rw [tensorPowerDiag_def, TauCeti.TensorPower.oneEquiv_symm_apply]

/-- Homogeneous scaling of diagonal tensor powers: `(a • v)^{\otimes m} = a^m • v^{\otimes m}`. -/
@[simp, grind =] lemma tensorPowerDiag_smul (a : R) (v : M) (m : ℕ) :
    tensorPowerDiag R (a • v) m = a ^ m • tensorPowerDiag R v m := by
  rw [tensorPowerDiag_def, tensorPowerDiag_def]
  have h := (PiTensorProduct.tprod R (s := fun _ : Fin m ↦ M)).map_smul_univ
    (fun _ : Fin m ↦ a) (fun _ : Fin m ↦ v)
  simpa only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Positive diagonal tensor powers of the zero vector vanish. -/
@[simp, grind =] lemma tensorPowerDiag_zero_vec_succ (m : ℕ) :
    tensorPowerDiag R (0 : M) (m + 1) = 0 := by
  rw [tensorPowerDiag_def]
  exact (PiTensorProduct.tprod R).map_coord_zero (0 : Fin (m + 1)) rfl

/-- Graded multiplication of diagonal tensor powers adds exponents. -/
@[simp, grind =] lemma gMul_tensorPowerDiag (v : M) (k m : ℕ) :
    (TensorPower.gMul (R := R) (M := M)).mul (tensorPowerDiag R v k) (tensorPowerDiag R v m) =
      tensorPowerDiag R v (k + m) := by
  rw [tensorPowerDiag_def, tensorPowerDiag_def, tensorPowerDiag_def, TensorPower.tprod_mul_tprod]
  congr 1
  funext i
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

private lemma cast_tensorPowerDiag {k m : ℕ} (h : k = m) (v : M) :
    TensorPower.cast R M h (tensorPowerDiag R v k) = tensorPowerDiag R v m := by
  rw [tensorPowerDiag_def, tensorPowerDiag_def, TensorPower.cast_tprod]
  rfl

private lemma gMul_smul_left {k m : ℕ} (r : R) (x : ⨂[R]^k M) (y : ⨂[R]^m M) :
    (TensorPower.gMul (R := R) (M := M)).mul (r • x) y =
      r • (TensorPower.gMul (R := R) (M := M)).mul x y := by
  rw [TensorPower.gMul_eq_coe_linearMap, TensorPower.gMul_eq_coe_linearMap, LinearMap.map_smul,
    LinearMap.smul_apply]

private lemma gMul_smul_right {k m : ℕ} (r : R) (x : ⨂[R]^k M) (y : ⨂[R]^m M) :
    (TensorPower.gMul (R := R) (M := M)).mul x (r • y) =
      r • (TensorPower.gMul (R := R) (M := M)).mul x y := by
  rw [TensorPower.gMul_eq_coe_linearMap, TensorPower.gMul_eq_coe_linearMap, LinearMap.map_smul]

private lemma gMul_sum_left {ι : Type*} (s : Finset ι) {k m : ℕ} (f : ι → ⨂[R]^k M)
    (y : ⨂[R]^m M) :
    (TensorPower.gMul (R := R) (M := M)).mul (∑ i ∈ s, f i) y =
      ∑ i ∈ s, (TensorPower.gMul (R := R) (M := M)).mul (f i) y := by
  rw [TensorPower.gMul_eq_coe_linearMap, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorPower.gMul_eq_coe_linearMap]

/-- Definitional unfolding of `oneAddOfVector`. -/
lemma oneAddOfVector_def (v : M) :
    oneAddOfVector R v = 1 + ofVector (R := R) v := by rfl

/-- Degree-`0` component of `oneAddOfVector R v`. -/
@[simp, grind =] lemma coeff_oneAddOfVector_zero (v : M) :
    (oneAddOfVector R v).coeff 0 = (TensorPower.gOne (R := R) (M := M)).one := by
  simp [oneAddOfVector_def]

/-- Degree-`1` component of `oneAddOfVector R v`. -/
@[simp, grind =] lemma coeff_oneAddOfVector_one (v : M) :
    (oneAddOfVector R v).coeff 1 = (TauCeti.TensorPower.oneEquiv R M).symm v := by
  simp [oneAddOfVector_def]

private lemma coeff_ofVector_of_two_le (v : M) {n : ℕ} (hn : 2 ≤ n) :
    (ofVector (R := R) v).coeff n = 0 := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 => rfl

/-- Higher-degree components (`n ≥ 2`) of `oneAddOfVector R v` vanish. -/
@[simp, grind =] lemma coeff_oneAddOfVector_of_two_le (v : M) {n : ℕ} (hn : 2 ≤ n) :
    (oneAddOfVector R v).coeff n = 0 := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    rw [oneAddOfVector_def, coeff_add, coeff_one_succ, coeff_ofVector_of_two_le v hn, add_zero]

/-- Counit of `oneAddOfVector R v` equals `1`. -/
@[grind =] lemma counitAlgHom_oneAddOfVector (v : M) :
    (oneAddOfVector R v).counitAlgHom = 1 := by
  rw [counitAlgHom_apply, coeff_oneAddOfVector_zero, ← TensorPower.algebraMap₀_one,
    LinearEquiv.symm_apply_apply]

/-- Level-`1` projection of `oneAddOfVector R v` recovers `v`. -/
@[grind =] lemma levelOneLinearMap_oneAddOfVector (v : M) :
    (oneAddOfVector R v).levelOneLinearMap = v := by
  simp [levelOneLinearMap_apply]

end TensorPowers

section OneAddUnit

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- Over a commutative ring, `oneAddOfVector R v` is a unit in `ExtendedTensorAlgebra R M`. -/
theorem isUnit_oneAddOfVector (v : M) : IsUnit (oneAddOfVector R v) := by
  rw [isUnit_iff_isUnit_counit, counitAlgHom_oneAddOfVector]
  exact isUnit_one

end OneAddUnit

section TensorExponentials

/-- Inverse factorial scalar `(m!)⁻¹` inside a `ℚ`-algebra `R`. -/
noncomputable def invFactScalar (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) : R :=
  algebraMap ℚ R ((m.factorial : ℚ)⁻¹)

/-- Degree-`p` truncated formal tensor exponential
$\exp_{\le p}(v) = \sum_{n=0}^p \frac{1}{n!} v^{\otimes n} \in T((M))$. -/
noncomputable def truncatedTensorExp (R : Type*) [CommRing R] [Algebra ℚ R]
    {M : Type*} [AddCommGroup M] [Module R M] (p : ℕ) (v : M) :
    ExtendedTensorAlgebra R M where
  coeff n := if n ≤ p then invFactScalar R n • tensorPowerDiag R v n else 0

/-- Formal tensor exponential $\exp_{\otimes}(v) = \sum_{n=0}^\infty \frac{1}{n!} v^{\otimes n}$
in `ExtendedTensorAlgebra R M`. -/
noncomputable def tensorExp (R : Type*) [CommRing R] [Algebra ℚ R]
    {M : Type*} [AddCommGroup M] [Module R M] (v : M) :
    ExtendedTensorAlgebra R M where
  coeff n := invFactScalar R n • tensorPowerDiag R v n

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- Definitional unfolding of `invFactScalar`. -/
lemma invFactScalar_def (m : ℕ) :
    invFactScalar R m = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by rfl

/-- `invFactScalar R 0 = 1`. -/
@[simp, grind =] lemma invFactScalar_zero : invFactScalar R 0 = 1 := by
  simp [invFactScalar_def]

/-- `invFactScalar R 1 = 1`. -/
@[simp, grind =] lemma invFactScalar_one : invFactScalar R 1 = 1 := by
  simp [invFactScalar_def]

private lemma invFactScalar_mul_invFactScalar {k n : ℕ} (hk : k ≤ n) :
    invFactScalar R k * invFactScalar R (n - k) = invFactScalar R n * (n.choose k : R) := by
  simp only [invFactScalar_def, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have h3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch :
      ((n.choose k : ℚ) * (k.factorial : ℚ)) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [h1, h2, h3]
  linarith

/-- Degree-`n` coefficient formula for `truncatedTensorExp R p v`. -/
lemma coeff_truncatedTensorExp (p : ℕ) (v : M) (n : ℕ) :
    (truncatedTensorExp R p v).coeff n =
      if n ≤ p then invFactScalar R n • tensorPowerDiag R v n else 0 := by rfl

/-- Coefficient of `truncatedTensorExp R p v` in degree `n ≤ p`. -/
@[simp, grind =] lemma coeff_truncatedTensorExp_of_le (p : ℕ) (v : M) {n : ℕ} (hn : n ≤ p) :
    (truncatedTensorExp R p v).coeff n = invFactScalar R n • tensorPowerDiag R v n := by
  simp [coeff_truncatedTensorExp, hn]

/-- Coefficient of `truncatedTensorExp R p v` vanishes in degree `n > p`. -/
@[simp, grind =] lemma coeff_truncatedTensorExp_of_gt (p : ℕ) (v : M) {n : ℕ} (hn : p < n) :
    (truncatedTensorExp R p v).coeff n = 0 := by
  simp [coeff_truncatedTensorExp, Nat.not_le.mpr hn]

/-- Counit of `truncatedTensorExp R p v` equals `1`. -/
@[grind =] lemma counitAlgHom_truncatedTensorExp (p : ℕ) (v : M) :
    (truncatedTensorExp R p v).counitAlgHom = 1 := by
  rw [counitAlgHom_apply, coeff_truncatedTensorExp_of_le p v (Nat.zero_le p), invFactScalar_zero,
    one_smul, tensorPowerDiag_zero, ← TensorPower.algebraMap₀_one, LinearEquiv.symm_apply_apply]

/-- Every truncated tensor exponential is a unit in `ExtendedTensorAlgebra R M`. -/
theorem isUnit_truncatedTensorExp (p : ℕ) (v : M) : IsUnit (truncatedTensorExp R p v) := by
  rw [isUnit_iff_isUnit_counit, counitAlgHom_truncatedTensorExp]
  exact isUnit_one

/-- The truncated tensor exponential of the zero vector equals `1`. -/
@[simp, grind =] theorem truncatedTensorExp_zero_vec (p : ℕ) :
    truncatedTensorExp R p (0 : M) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_truncatedTensorExp_of_le p 0 (Nat.zero_le p), invFactScalar_zero, one_smul,
      tensorPowerDiag_zero, coeff_one_zero]
  | succ k =>
    rw [coeff_truncatedTensorExp, coeff_one_succ, tensorPowerDiag_zero_vec_succ, smul_zero,
      ite_self]

/-- The order-`0` truncated tensor exponential equals `1`. -/
@[simp, grind =] theorem truncatedTensorExp_zero_order (v : M) :
    truncatedTensorExp R 0 v = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_truncatedTensorExp_of_le 0 v le_rfl, invFactScalar_zero, one_smul,
      tensorPowerDiag_zero, coeff_one_zero]
  | succ k =>
    rw [coeff_truncatedTensorExp_of_gt 0 v (Nat.succ_pos k), coeff_one_succ]

/-- The order-`1` truncated tensor exponential coincides with the linear lift `oneAddOfVector`. -/
@[simp, grind =] theorem truncatedTensorExp_one_eq_oneAddOfVector (v : M) :
    truncatedTensorExp R 1 v = oneAddOfVector R v := by
  ext n
  match n with
  | 0 =>
    rw [coeff_truncatedTensorExp_of_le 1 v (by omega), invFactScalar_zero, one_smul,
      tensorPowerDiag_zero, coeff_oneAddOfVector_zero]
  | 1 =>
    rw [coeff_truncatedTensorExp_of_le 1 v le_rfl, invFactScalar_one, one_smul,
      tensorPowerDiag_one, coeff_oneAddOfVector_one]
  | k + 2 =>
    rw [coeff_truncatedTensorExp_of_gt 1 v (by omega), coeff_oneAddOfVector_of_two_le v (by omega)]

/-- Degree-`n` coefficient of `tensorExp R v`. -/
@[simp, grind =] lemma coeff_tensorExp (v : M) (n : ℕ) :
    (tensorExp R v).coeff n = invFactScalar R n • tensorPowerDiag R v n := by rfl

/-- Counit of `tensorExp R v` equals `1`. -/
@[grind =] lemma counitAlgHom_tensorExp (v : M) :
    (tensorExp R v).counitAlgHom = 1 := by
  rw [counitAlgHom_apply, coeff_tensorExp, invFactScalar_zero, one_smul, tensorPowerDiag_zero,
    ← TensorPower.algebraMap₀_one, LinearEquiv.symm_apply_apply]

/-- Level-`1` projection of `tensorExp R v` recovers `v`. -/
@[grind =] lemma levelOneLinearMap_tensorExp (v : M) :
    (tensorExp R v).levelOneLinearMap = v := by
  rw [levelOneLinearMap_apply, coeff_tensorExp, invFactScalar_one, one_smul, tensorPowerDiag_one,
    LinearEquiv.apply_symm_apply]

/-- The formal tensor exponential of the zero vector equals `1`. -/
@[simp, grind =] theorem tensorExp_zero :
    tensorExp R (0 : M) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_tensorExp, invFactScalar_zero, one_smul, tensorPowerDiag_zero, coeff_one_zero]
  | succ k =>
    rw [coeff_tensorExp, tensorPowerDiag_zero_vec_succ, smul_zero, coeff_one_succ]

/-- One-parameter subgroup law for the formal tensor exponential:
$\exp_\otimes(a v) \cdot \exp_\otimes(b v) = \exp_\otimes((a + b) v)$. -/
theorem tensorExp_smul_mul_tensorExp_smul (a b : R) (v : M) :
    tensorExp R (a • v) * tensorExp R (b • v) = tensorExp R ((a + b) • v) := by
  ext n
  rw [coeff_mul, coeff_tensorExp, tensorPowerDiag_smul, smul_smul]
  have hterm : ∀ k : Fin (n + 1),
      TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        ((TensorPower.gMul (R := R) (M := M)).mul
          ((tensorExp R (a • v)).coeff k.val)
          ((tensorExp R (b • v)).coeff (n - k.val))) =
      ((invFactScalar R k.val * a ^ k.val) *
        (invFactScalar R (n - k.val) * b ^ (n - k.val))) • tensorPowerDiag R v n := by
    intro k
    rw [coeff_tensorExp, coeff_tensorExp, tensorPowerDiag_smul, tensorPowerDiag_smul,
      smul_smul, smul_smul, gMul_smul_left, gMul_smul_right, gMul_tensorPowerDiag,
      map_smul, map_smul, cast_tensorPowerDiag, smul_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (invFactScalar R k * a ^ k) * (invFactScalar R (n - k) * b ^ (n - k))) (n + 1)]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (invFactScalar R k * a ^ k) * (invFactScalar R (n - k) * b ^ (n - k)) =
      invFactScalar R n *
        ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc
      (invFactScalar R k * a ^ k) * (invFactScalar R (n - k) * b ^ (n - k))
          = (invFactScalar R k * invFactScalar R (n - k)) * (a ^ k * b ^ (n - k)) := by ring
      _ = (invFactScalar R n * (n.choose k : R)) * (a ^ k * b ^ (n - k)) := by
          rw [invFactScalar_mul_invFactScalar hkn]
      _ = invFactScalar R n * (a ^ k * b ^ (n - k) * (n.choose k : R)) := by ring
  rw [hsum, ← add_pow]

/-- Right inverse identity $\exp_\otimes(v) \cdot \exp_\otimes(-v) = 1$. -/
@[simp, grind =] theorem tensorExp_mul_tensorExp_neg (v : M) :
    tensorExp R v * tensorExp R (-v) = 1 := by
  have h := tensorExp_smul_mul_tensorExp_smul (R := R) (1 : R) (-1 : R) v
  simpa only [one_smul, neg_one_smul, add_neg_cancel, zero_smul, tensorExp_zero] using h

/-- Left inverse identity $\exp_\otimes(-v) \cdot \exp_\otimes(v) = 1$. -/
@[simp, grind =] theorem tensorExp_neg_mul_tensorExp (v : M) :
    tensorExp R (-v) * tensorExp R v = 1 := by
  have h := tensorExp_smul_mul_tensorExp_smul (R := R) (-1 : R) (1 : R) v
  simpa only [one_smul, neg_one_smul, neg_add_cancel, zero_smul, tensorExp_zero] using h

/-- Every formal tensor exponential is a unit in `ExtendedTensorAlgebra R M`. -/
theorem isUnit_tensorExp (v : M) : IsUnit (tensorExp R v) :=
  ⟨⟨tensorExp R v, tensorExp R (-v),
    tensorExp_mul_tensorExp_neg v, tensorExp_neg_mul_tensorExp v⟩, rfl⟩

end TensorExponentials

/-! ### 2. Discrete Simplices, Multi-Index Factorials, and Order-`p` Weights -/

section DiscreteSimplices

/-- The finite set of strictly increasing `m`-tuples in `Fin L`. -/
def strictSimplex (m L : ℕ) : Finset (Fin m → Fin L) :=
  Finset.univ.filter StrictMono

/-- Definitional unfolding of `strictSimplex`. -/
lemma strictSimplex_def (m L : ℕ) :
    strictSimplex m L = Finset.univ.filter StrictMono := by rfl

/-- Membership characterization for `strictSimplex`. -/
@[simp, grind =] lemma mem_strictSimplex_iff {m L : ℕ} {i : Fin m → Fin L} :
    i ∈ strictSimplex m L ↔ StrictMono i := by
  simp [strictSimplex_def]

/-- The finite set of weakly increasing (`Monotone`) `m`-tuples in `Fin L`. -/
def weakSimplex (m L : ℕ) : Finset (Fin m → Fin L) :=
  Finset.univ.filter Monotone

/-- Definitional unfolding of `weakSimplex`. -/
lemma weakSimplex_def (m L : ℕ) :
    weakSimplex m L = Finset.univ.filter Monotone := by rfl

/-- Membership characterization for `weakSimplex`. -/
@[simp, grind =] lemma mem_weakSimplex_iff {m L : ℕ} {i : Fin m → Fin L} :
    i ∈ weakSimplex m L ↔ Monotone i := by
  simp [weakSimplex_def]

/-- Every strictly increasing tuple is weakly increasing. -/
theorem strictSimplex_subset_weakSimplex (m L : ℕ) :
    strictSimplex m L ⊆ weakSimplex m L := fun _ hi ↦
  mem_weakSimplex_iff.mpr (mem_strictSimplex_iff.mp hi).monotone

/-- Multiplicity of index `k : Fin L` in a tuple `i : Fin m → Fin L`. -/
def multiIndexCount {m L : ℕ} (i : Fin m → Fin L) (k : Fin L) : ℕ :=
  (Finset.univ.filter fun r : Fin m ↦ i r = k).card

/-- Definitional unfolding of `multiIndexCount`. -/
lemma multiIndexCount_def {m L : ℕ} (i : Fin m → Fin L) (k : Fin L) :
    multiIndexCount i k = (Finset.univ.filter fun r : Fin m ↦ i r = k).card := by rfl

/-- Product of factorials of all index multiplicities of `i : Fin m → Fin L`. -/
def multiIndexFactorial {m L : ℕ} (i : Fin m → Fin L) : ℕ :=
  ∏ k : Fin L, (multiIndexCount i k).factorial

/-- Definitional unfolding of `multiIndexFactorial`. -/
lemma multiIndexFactorial_def {m L : ℕ} (i : Fin m → Fin L) :
    multiIndexFactorial i = ∏ k : Fin L, (multiIndexCount i k).factorial := by rfl

/-- The multi-index factorial is strictly positive. -/
theorem multiIndexFactorial_pos {m L : ℕ} (i : Fin m → Fin L) :
    0 < multiIndexFactorial i :=
  Finset.prod_pos fun k _ ↦ Nat.factorial_pos (multiIndexCount i k)

/-- Every index appears at most once in a strictly increasing tuple. -/
theorem multiIndexCount_le_one_of_strictMono {m L : ℕ} {i : Fin m → Fin L} (hi : StrictMono i)
    (k : Fin L) : multiIndexCount i k ≤ 1 := by
  rw [multiIndexCount_def, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hi.injective (ha.trans hb.symm)

/-- The multi-index factorial of a strictly increasing tuple equals `1`. -/
@[simp, grind =] theorem multiIndexFactorial_of_strictMono {m L : ℕ} {i : Fin m → Fin L}
    (hi : StrictMono i) : multiIndexFactorial i = 1 := by
  rw [multiIndexFactorial_def]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have h := multiIndexCount_le_one_of_strictMono hi k
  interval_cases multiIndexCount i k <;> rfl

/-- Maximum index multiplicity occurring in `i : Fin m → Fin L`. -/
def multiIndexMaxMult {m L : ℕ} (i : Fin m → Fin L) : ℕ :=
  Finset.univ.sup (multiIndexCount i)

/-- Definitional unfolding of `multiIndexMaxMult`. -/
lemma multiIndexMaxMult_def {m L : ℕ} (i : Fin m → Fin L) :
    multiIndexMaxMult i = Finset.univ.sup (multiIndexCount i) := by rfl

/-- Upper bound characterization for `multiIndexMaxMult`. -/
@[simp, grind =] theorem multiIndexMaxMult_le_iff {m L : ℕ} (i : Fin m → Fin L) (p : ℕ) :
    multiIndexMaxMult i ≤ p ↔ ∀ k : Fin L, multiIndexCount i k ≤ p := by
  simp [multiIndexMaxMult_def, Finset.sup_le_iff]

/-- A weakly increasing tuple has maximum multiplicity at most `1` if and only if it is strictly
increasing. -/
theorem multiIndexMaxMult_le_one_iff_strictMono {m L : ℕ} {i : Fin m → Fin L} (hi : Monotone i) :
    multiIndexMaxMult i ≤ 1 ↔ StrictMono i := by
  constructor
  · intro h a b hab
    have hle : i a ≤ i b := hi hab.le
    refine lt_of_le_of_ne hle fun heq ↦ hab.ne ?_
    have hcard : multiIndexCount i (i b) ≤ 1 := (multiIndexMaxMult_le_iff i 1).mp h (i b)
    rw [multiIndexCount_def, Finset.card_le_one] at hcard
    exact hcard a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩)
  · intro h
    rw [multiIndexMaxMult_le_iff]
    exact multiIndexCount_le_one_of_strictMono h

/-- Order-`p` truncated exponential weight associated to a multi-index `i : Fin m → Fin L`. -/
noncomputable def orderPCoeff (R : Type*) [CommRing R] [Algebra ℚ R] (p : ℕ) {m L : ℕ}
    (i : Fin m → Fin L) : R :=
  if multiIndexMaxMult i ≤ p then algebraMap ℚ R ((multiIndexFactorial i : ℚ)⁻¹) else 0

/-- Definitional unfolding of `orderPCoeff`. -/
lemma orderPCoeff_def {R : Type*} [CommRing R] [Algebra ℚ R] (p : ℕ) {m L : ℕ}
    (i : Fin m → Fin L) :
    orderPCoeff R p i =
      if multiIndexMaxMult i ≤ p then algebraMap ℚ R ((multiIndexFactorial i : ℚ)⁻¹)
      else 0 := by rfl

/-- On strictly increasing tuples, the order-`1` weight equals `1`. -/
@[simp, grind =] theorem orderPCoeff_one_of_strictMono {R : Type*} [CommRing R] [Algebra ℚ R]
    {m L : ℕ} {i : Fin m → Fin L} (hi : StrictMono i) : orderPCoeff R 1 i = 1 := by
  have hle : multiIndexMaxMult i ≤ 1 :=
    (multiIndexMaxMult_le_one_iff_strictMono hi.monotone).mpr hi
  simp [orderPCoeff_def, hle, multiIndexFactorial_of_strictMono hi]

/-- On weakly increasing tuples that are not strictly increasing, the order-`1` weight vanishes. -/
theorem orderPCoeff_one_eq_zero_of_not_strictMono {R : Type*} [CommRing R] [Algebra ℚ R]
    {m L : ℕ} {i : Fin m → Fin L} (hm : Monotone i) (hs : ¬ StrictMono i) :
    orderPCoeff R 1 i = 0 := by
  have hnot : ¬ multiIndexMaxMult i ≤ 1 := by
    rwa [multiIndexMaxMult_le_one_iff_strictMono hm]
  simp [orderPCoeff_def, hnot]

/-- Whenever `m ≤ p`, the truncation cutoff is inactive and `orderPCoeff R p i` equals the inverse
multi-index factorial. -/
theorem orderPCoeff_of_le {R : Type*} [CommRing R] [Algebra ℚ R] {p m L : ℕ} (hmp : m ≤ p)
    (i : Fin m → Fin L) :
    orderPCoeff R p i = algebraMap ℚ R ((multiIndexFactorial i : ℚ)⁻¹) := by
  have hle : multiIndexMaxMult i ≤ p := by
    rw [multiIndexMaxMult_le_iff]
    intro k
    calc
      multiIndexCount i k ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := Fintype.card_fin m
      _ ≤ p := hmp
  simp [orderPCoeff_def, hle]

end DiscreteSimplices

/-! ### 3. Non-Commutative Products, Chen Recursions, and Simplex Expansions -/

section ProductCombinatorics

private lemma list_ofFn_snoc {α : Type*} {L : ℕ} (f : Fin (L + 1) → α) :
    List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last L)] := by
  refine List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ ?_
  simp only [List.length_ofFn] at hn₁
  by_cases h : n < L
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    rfl
  · have hEq : n = L := by omega
    subst hEq
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simp [Fin.last]

private lemma list_ofFn_append {α : Type*} {L₁ L₂ : ℕ} (f : Fin L₁ → α) (g : Fin L₂ → α) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  refine List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ ?_
  simp only [List.length_ofFn] at hn₁
  by_cases h : n < L₁
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    have hidx : (⟨n, hn₁⟩ : Fin (L₁ + L₂)) = Fin.castAdd L₂ ⟨n, h⟩ := rfl
    rw [hidx, Fin.append_left]
  · have h2 : n - L₁ < L₂ := by omega
    rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    have hidx : (⟨n, hn₁⟩ : Fin (L₁ + L₂)) = Fin.natAdd L₁ ⟨n - L₁, h2⟩ := by
      ext
      simp only [Fin.natAdd_mk]
      omega
    rw [hidx, Fin.append_right]
    congr 1
    ext
    simp

private lemma card_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun s : Fin m ↦ s.val < k).card = k := by
  have hbij : (Finset.univ.filter fun s : Fin m ↦ s.val < k) =
      Finset.image (fun x : Fin k ↦ (⟨x.val, by omega⟩ : Fin m)) Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hs ↦ ⟨⟨s.val, hs⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Fin.ext (by simpa using congrArg Fin.val hxy)

private lemma mem_downward_closed_iff_lt_card {m : ℕ} {S : Finset (Fin m)}
    (hS : ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → r₂ ∈ S → r₁ ∈ S) (r : Fin m) :
    r ∈ S ↔ r.val < S.card := by
  constructor
  · intro hr
    have hsub : (Finset.univ.filter fun s : Fin m ↦ s.val < r.val + 1) ⊆ S := fun s hs ↦
      hS s r (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hs).2)) hr
    have hcard := card_filter_lt (m := m) (k := r.val + 1) (by omega)
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnr
    have hsub : S ⊆ Finset.univ.filter fun s : Fin m ↦ s.val < r.val := by
      intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
      by_contra hge
      exact hnr (hS r s (Fin.le_def.mpr (Nat.not_lt.mp hge)) hs)
    have hcard := card_filter_lt (m := m) (Nat.le_of_lt r.isLt)
    have hle := Finset.card_le_card hsub
    omega

private def extendWeakTuple {m L : ℕ} (a : Fin (m + 1)) (j : Fin a.val → Fin L) :
    Fin m → Fin (L + 1) :=
  (Fin.append (fun r : Fin a.val ↦ Fin.castSucc (j r))
    (fun _ : Fin (m - a.val) ↦ Fin.last L)) ∘
    Fin.cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)).symm

private lemma extendWeakTuple_apply_of_lt {m L : ℕ} (a : Fin (m + 1)) (j : Fin a.val → Fin L)
    {r : Fin m} (hr : r.val < a.val) :
    extendWeakTuple a j r = Fin.castSucc (j ⟨r.val, hr⟩) := by
  have hcast : Fin.cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)).symm r =
      Fin.castAdd (m - a.val) ⟨r.val, hr⟩ := rfl
  rw [extendWeakTuple, Function.comp_apply, hcast, Fin.append_left]

private lemma extendWeakTuple_apply_of_le {m L : ℕ} (a : Fin (m + 1)) (j : Fin a.val → Fin L)
    {r : Fin m} (hr : a.val ≤ r.val) :
    extendWeakTuple a j r = Fin.last L := by
  have hcast : Fin.cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)).symm r =
      Fin.natAdd a.val ⟨r.val - a.val, by omega⟩ := by
    ext
    simp only [Fin.val_cast, Fin.natAdd_mk]
    omega
  rw [extendWeakTuple, Function.comp_apply, hcast, Fin.append_right]

private lemma monotone_extendWeakTuple {m L : ℕ} (a : Fin (m + 1)) {j : Fin a.val → Fin L}
    (hj : Monotone j) : Monotone (extendWeakTuple a j) := by
  intro r₁ r₂ hle
  by_cases h₂ : r₂.val < a.val
  · have h₁ : r₁.val < a.val := lt_of_le_of_lt (Fin.le_def.mp hle) h₂
    rw [extendWeakTuple_apply_of_lt a j h₁, extendWeakTuple_apply_of_lt a j h₂]
    exact Fin.castSucc_le_castSucc_iff.mpr (hj (Fin.le_def.mp hle))
  · rw [extendWeakTuple_apply_of_le a j (Nat.not_lt.mp h₂)]
    exact Fin.le_last _

private lemma multiIndexCount_extendWeakTuple_castSucc {m L : ℕ} (a : Fin (m + 1))
    (j : Fin a.val → Fin L) (k : Fin L) :
    multiIndexCount (extendWeakTuple a j) (Fin.castSucc k) = multiIndexCount j k := by
  rw [multiIndexCount_def, multiIndexCount_def]
  refine Finset.card_bij (fun r hr ↦ ⟨r.val, by
      have h := (Finset.mem_filter.mp hr).2
      by_contra hge
      rw [extendWeakTuple_apply_of_le a j (Nat.not_lt.mp hge)] at h
      exact (Fin.castSucc_lt_last k).ne' h⟩) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hlt : r.val < a.val := by
      by_contra hge
      rw [extendWeakTuple_apply_of_le a j (Nat.not_lt.mp hge)] at hr
      exact (Fin.castSucc_lt_last k).ne' hr
    rw [extendWeakTuple_apply_of_lt a j hlt] at hr
    exact Fin.castSucc_injective L hr
  · intro r₁ _ r₂ _ hEq
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨⟨s.val, by omega⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [extendWeakTuple_apply_of_lt a j s.isLt, hs]

private lemma multiIndexCount_extendWeakTuple_last {m L : ℕ} (a : Fin (m + 1))
    (j : Fin a.val → Fin L) :
    multiIndexCount (extendWeakTuple a j) (Fin.last L) = m - a.val := by
  rw [multiIndexCount_def]
  have hEq : (Finset.univ.filter fun r : Fin m ↦ extendWeakTuple a j r = Fin.last L) =
      Finset.image (fun x : Fin (m - a.val) ↦ (⟨a.val + x.val, by omega⟩ : Fin m))
        Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      have hge : a.val ≤ r.val := by
        by_contra hlt
        rw [extendWeakTuple_apply_of_lt a j (Nat.not_le.mp hlt)] at hr
        exact (Fin.castSucc_lt_last _).ne hr
      refine ⟨⟨r.val - a.val, by omega⟩, ?_⟩
      ext
      dsimp
      omega
    · rintro ⟨x, rfl⟩
      exact extendWeakTuple_apply_of_le a j (Nat.le_add_right a.val x.val)
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have hval : a.val + x.val = a.val + y.val := by simpa using congrArg Fin.val hxy
    exact Fin.ext (by omega)

private noncomputable def weightedLift {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (w : ℕ → R) (v : M) : ExtendedTensorAlgebra R M where
  coeff n := w n • tensorPowerDiag R v n

private noncomputable def weightedProd {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (w : ℕ → R) {L : ℕ} (v : Fin L → M) : ExtendedTensorAlgebra R M :=
  (List.ofFn (fun k : Fin L ↦ weightedLift w (v k))).prod

private lemma coeff_weightedProd {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (w : ℕ → R) (hw0 : w 0 = 1) :
    ∀ {L : ℕ} (v : Fin L → M) (m : ℕ),
      (weightedProd w v).coeff m =
        ∑ i ∈ weakSimplex m L,
          (∏ k : Fin L, w (multiIndexCount i k)) •
            PiTensorProduct.tprod R (fun r : Fin m ↦ v (i r))
  | 0, v, m => by
    have hprod : weightedProd w v = 1 := by simp [weightedProd]
    rw [hprod]
    cases m with
    | zero =>
      have hw : weakSimplex 0 0 = {Fin.elim0} := by
        ext i
        simp only [mem_weakSimplex_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun r ↦ Fin.elim0 r, fun _ a _ _ ↦ Fin.elim0 a⟩
      rw [hw, Finset.sum_singleton, Fin.prod_univ_zero, one_smul, coeff_one_zero,
        TensorPower.gOne_def]
      congr 1
      funext r
      exact Fin.elim0 r
    | succ m' =>
      have hw : weakSimplex (m' + 1) 0 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ Fin.elim0 (i 0)
      rw [hw, Finset.sum_empty, coeff_one_succ]
  | L + 1, v, m => by
    have hsucc : weightedProd w v =
        weightedProd w (Fin.init v) * weightedLift w (v (Fin.last L)) := by
      rw [weightedProd, list_ofFn_snoc, List.prod_append, List.prod_singleton, weightedProd]
      rfl
    rw [hsucc, coeff_mul]
    have ih := fun a : Fin (m + 1) ↦ coeff_weightedProd w hw0 (Fin.init v) a.val
    have hstep :
        ∑ a : Fin (m + 1),
          TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt))
            ((TensorPower.gMul (R := R) (M := M)).mul
              ((weightedProd w (Fin.init v)).coeff a.val)
              ((weightedLift w (v (Fin.last L))).coeff (m - a.val))) =
        ∑ a : Fin (m + 1), ∑ j ∈ weakSimplex a.val L,
          ((∏ k : Fin L, w (multiIndexCount j k)) * w (m - a.val)) •
            PiTensorProduct.tprod R (fun r : Fin m ↦ v (extendWeakTuple a j r)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ih a]
      change TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt))
        ((TensorPower.gMul (R := R) (M := M)).mul
          (∑ j ∈ weakSimplex a.val L,
            (∏ k : Fin L, w (multiIndexCount j k)) •
              PiTensorProduct.tprod R (fun r : Fin a.val ↦ Fin.init v (j r)))
          (w (m - a.val) • tensorPowerDiag R (v (Fin.last L)) (m - a.val))) = _
      rw [gMul_sum_left, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gMul_smul_left, gMul_smul_right, map_smul, map_smul, smul_smul,
        tensorPowerDiag_def, TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]
      congr 2
      funext r
      by_cases hr : r.val < a.val
      · have hcast : Fin.cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)).symm r =
            Fin.castAdd (m - a.val) ⟨r.val, hr⟩ := rfl
        rw [Function.comp_apply, hcast, Fin.append_left, extendWeakTuple_apply_of_lt a j hr]
        rfl
      · have hge : a.val ≤ r.val := Nat.not_lt.mp hr
        have hcast : Fin.cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)).symm r =
            Fin.natAdd a.val ⟨r.val - a.val, by omega⟩ := by
          ext; simp only [Fin.val_cast, Fin.natAdd_mk]; omega
        rw [Function.comp_apply, hcast, Fin.append_right, extendWeakTuple_apply_of_le a j hge]
    rw [hstep]
    trans ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).sigma (fun a ↦ weakSimplex a.val L),
      ((∏ k : Fin L, w (multiIndexCount p.2 k)) * w (m - p.1.val)) •
        PiTensorProduct.tprod R (fun r : Fin m ↦ v (extendWeakTuple p.1 p.2 r))
    · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ extendWeakTuple p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact mem_weakSimplex_iff.mpr (monotone_extendWeakTuple p.1 (mem_weakSimplex_iff.mp hp.2))
    · intro p₁ _ p₂ _ hEq
      have hcount := congrArg (fun f ↦ multiIndexCount f (Fin.last L)) hEq
      rw [multiIndexCount_extendWeakTuple_last, multiIndexCount_extendWeakTuple_last] at hcount
      have ha : p₁.1 = p₂.1 := by
        ext
        have h1 := Nat.le_of_lt_succ p₁.1.isLt
        have h2 := Nat.le_of_lt_succ p₂.1.isLt
        omega
      cases p₁ with
      | mk a₁ j₁ =>
        cases p₂ with
        | mk a₂ j₂ =>
          dsimp at ha hEq
          subst ha
          congr 1
          funext r
          have hr := congrFun hEq ⟨r.val, by omega⟩
          rw [extendWeakTuple_apply_of_lt a₁ j₁ r.isLt,
            extendWeakTuple_apply_of_lt a₁ j₂ r.isLt] at hr
          exact Fin.castSucc_injective L hr
    · intro i hi
      have hmono : Monotone i := mem_weakSimplex_iff.mp hi
      let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ i r < Fin.last L
      have hSdown : ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → r₂ ∈ S → r₁ ∈ S := by
        intro r₁ r₂ hle hr₂
        rw [Finset.mem_filter] at hr₂ ⊢
        exact ⟨Finset.mem_univ r₁, lt_of_le_of_lt (hmono hle) hr₂.2⟩
      have hScard_le : S.card ≤ m :=
        (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      let a : Fin (m + 1) := ⟨S.card, Nat.lt_succ_of_le hScard_le⟩
      have hlt_iff : ∀ r : Fin m, i r < Fin.last L ↔ r.val < a.val := fun r ↦ by
        have := mem_downward_closed_iff_lt_card hSdown r
        simpa only [S, a, Finset.mem_filter, Finset.mem_univ, true_and] using this
      let j : Fin a.val → Fin L := fun r ↦
        ⟨(i ⟨r.val, by omega⟩).val, (hlt_iff ⟨r.val, by omega⟩).mpr r.isLt⟩
      have hj : Monotone j := fun r₁ r₂ hle ↦ Fin.le_def.mp (hmono (Fin.le_def.mpr hle))
      refine ⟨⟨a, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, mem_weakSimplex_iff.mpr hj⟩, ?_⟩
      funext r
      by_cases hr : r.val < a.val
      · rw [extendWeakTuple_apply_of_lt a j hr]
        ext
        rfl
      · rw [extendWeakTuple_apply_of_le a j (Nat.not_lt.mp hr)]
        have hnotlt : ¬ i r < Fin.last L := mt (hlt_iff r).mp hr
        exact (le_antisymm (Fin.le_last (i r)) (not_lt.mp hnotlt)).symm
    · intro p _
      congr 1
      rw [Fin.prod_univ_castSucc, multiIndexCount_extendWeakTuple_last]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [multiIndexCount_extendWeakTuple_castSucc]

end ProductCombinatorics

section SignatureProducts

private lemma comp_fin_append {α β : Type*} {L₁ L₂ : ℕ} (f : α → β) (u : Fin L₁ → α)
    (w : Fin L₂ → α) :
    (fun k : Fin (L₁ + L₂) ↦ f (Fin.append u w k)) =
      Fin.append (fun k ↦ f (u k)) (fun k ↦ f (w k)) := by
  funext k
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

/-- Ordered product $\prod_{k=0}^{L-1} \exp_{\le p}(v_k)$ of order-`p` truncated exponentials. -/
noncomputable def orderPSignatureProd (R : Type*) [CommRing R] [Algebra ℚ R]
    {M : Type*} [AddCommGroup M] [Module R M] (p : ℕ) {L : ℕ} (v : Fin L → M) :
    ExtendedTensorAlgebra R M :=
  (List.ofFn (fun k : Fin L ↦ truncatedTensorExp R p (v k))).prod

/-- Definitional unfolding of `orderPSignatureProd`. -/
lemma orderPSignatureProd_def {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (p : ℕ) {L : ℕ} (v : Fin L → M) :
    orderPSignatureProd R p v =
      (List.ofFn (fun k : Fin L ↦ truncatedTensorExp R p (v k))).prod := by rfl

/-- Ordered product $\prod_{k=0}^{L-1} (1 + v_k)$ of linear degree-`1` lifts. -/
noncomputable def orderOneSignatureProd (R : Type*) [CommSemiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] {L : ℕ} (v : Fin L → M) :
    ExtendedTensorAlgebra R M :=
  (List.ofFn (fun k : Fin L ↦ oneAddOfVector R (v k))).prod

/-- Definitional unfolding of `orderOneSignatureProd`. -/
lemma orderOneSignatureProd_def {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {L : ℕ} (v : Fin L → M) :
    orderOneSignatureProd R v =
      (List.ofFn (fun k : Fin L ↦ oneAddOfVector R (v k))).prod := by rfl

/-- Ordered product $\prod_{k=0}^{L-1} \exp_\otimes(v_k)$ of full formal tensor exponentials. -/
noncomputable def expSignatureProd (R : Type*) [CommRing R] [Algebra ℚ R]
    {M : Type*} [AddCommGroup M] [Module R M] {L : ℕ} (v : Fin L → M) :
    ExtendedTensorAlgebra R M :=
  (List.ofFn (fun k : Fin L ↦ tensorExp R (v k))).prod

/-- Definitional unfolding of `expSignatureProd`. -/
lemma expSignatureProd_def {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {L : ℕ} (v : Fin L → M) :
    expSignatureProd R v =
      (List.ofFn (fun k : Fin L ↦ tensorExp R (v k))).prod := by rfl

/-- Empty order-`p` signature product equals `1`. -/
@[simp, grind =] lemma orderPSignatureProd_zero {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (p : ℕ) (v : Fin 0 → M) :
    orderPSignatureProd R p v = 1 := by
  simp [orderPSignatureProd_def]

/-- Chen snoc recursion for `orderPSignatureProd`. -/
theorem orderPSignatureProd_succ {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (p : ℕ) {L : ℕ} (v : Fin (L + 1) → M) :
    orderPSignatureProd R p v =
      orderPSignatureProd R p (Fin.init v) * truncatedTensorExp R p (v (Fin.last L)) := by
  rw [orderPSignatureProd_def, list_ofFn_snoc, List.prod_append, List.prod_singleton,
    orderPSignatureProd_def]
  rfl

/-- Concatenation (Chen's identity) for `orderPSignatureProd`. -/
theorem orderPSignatureProd_append {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (p : ℕ) {L₁ L₂ : ℕ} (u : Fin L₁ → M) (w : Fin L₂ → M) :
    orderPSignatureProd R p (Fin.append u w) =
      orderPSignatureProd R p u * orderPSignatureProd R p w := by
  rw [orderPSignatureProd_def, orderPSignatureProd_def, orderPSignatureProd_def,
    comp_fin_append (truncatedTensorExp R p) u w, list_ofFn_append, List.prod_append]

/-- Empty order-`1` signature product equals `1`. -/
@[simp, grind =] lemma orderOneSignatureProd_zero {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (v : Fin 0 → M) :
    orderOneSignatureProd R v = 1 := by
  simp [orderOneSignatureProd_def]

/-- Chen snoc recursion for `orderOneSignatureProd`. -/
theorem orderOneSignatureProd_succ {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {L : ℕ} (v : Fin (L + 1) → M) :
    orderOneSignatureProd R v =
      orderOneSignatureProd R (Fin.init v) * oneAddOfVector R (v (Fin.last L)) := by
  rw [orderOneSignatureProd_def, list_ofFn_snoc, List.prod_append, List.prod_singleton,
    orderOneSignatureProd_def]
  rfl

/-- Concatenation (Chen's identity) for `orderOneSignatureProd`. -/
theorem orderOneSignatureProd_append {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {L₁ L₂ : ℕ} (u : Fin L₁ → M) (w : Fin L₂ → M) :
    orderOneSignatureProd R (Fin.append u w) =
      orderOneSignatureProd R u * orderOneSignatureProd R w := by
  rw [orderOneSignatureProd_def, orderOneSignatureProd_def, orderOneSignatureProd_def,
    comp_fin_append (oneAddOfVector R) u w, list_ofFn_append, List.prod_append]

/-- Empty full exponential signature product equals `1`. -/
@[simp, grind =] lemma expSignatureProd_zero {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (v : Fin 0 → M) :
    expSignatureProd R v = 1 := by
  simp [expSignatureProd_def]

/-- Chen snoc recursion for `expSignatureProd`. -/
theorem expSignatureProd_succ {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {L : ℕ} (v : Fin (L + 1) → M) :
    expSignatureProd R v =
      expSignatureProd R (Fin.init v) * tensorExp R (v (Fin.last L)) := by
  rw [expSignatureProd_def, list_ofFn_snoc, List.prod_append, List.prod_singleton,
    expSignatureProd_def]
  rfl

/-- Concatenation (Chen's identity) for `expSignatureProd`. -/
theorem expSignatureProd_append {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {L₁ L₂ : ℕ} (u : Fin L₁ → M) (w : Fin L₂ → M) :
    expSignatureProd R (Fin.append u w) =
      expSignatureProd R u * expSignatureProd R w := by
  rw [expSignatureProd_def, expSignatureProd_def, expSignatureProd_def,
    comp_fin_append (tensorExp R) u w, list_ofFn_append, List.prod_append]

/-- Order-`1` truncated exponential product coincides with `orderOneSignatureProd`. -/
@[simp, grind =] theorem orderPSignatureProd_one_eq_orderOneSignatureProd {R M : Type*}
    [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {L : ℕ} (v : Fin L → M) :
    orderPSignatureProd R 1 v = orderOneSignatureProd R v := by
  simp [orderPSignatureProd_def, orderOneSignatureProd_def]

/-- Closed-form degree-`m` expansion of `orderPSignatureProd R p v` over the weak simplex. -/
theorem coeff_orderPSignatureProd {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (p : ℕ) {L : ℕ} (v : Fin L → M) (m : ℕ) :
    (orderPSignatureProd R p v).coeff m =
      ∑ i ∈ weakSimplex m L,
        orderPCoeff R p i • PiTensorProduct.tprod R (fun r : Fin m ↦ v (i r)) := by
  let w : ℕ → R := fun n ↦ if n ≤ p then invFactScalar R n else 0
  have hEq : orderPSignatureProd R p v = weightedProd w v := by
    rw [orderPSignatureProd_def, weightedProd]
    congr 2
    funext k
    ext n
    change (truncatedTensorExp R p (v k)).coeff n = w n • tensorPowerDiag R (v k) n
    by_cases hn : n ≤ p
    · simp [w, hn]
    · simp [w, hn, Nat.lt_of_not_le hn]
  rw [hEq, coeff_weightedProd w (by simp [w])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  by_cases hmax : multiIndexMaxMult i ≤ p
  · have hall : ∀ k : Fin L, multiIndexCount i k ≤ p := (multiIndexMaxMult_le_iff i p).mp hmax
    have hprod : ∏ k : Fin L, w (multiIndexCount i k) =
        ∏ k : Fin L, invFactScalar R (multiIndexCount i k) :=
      Finset.prod_congr rfl fun k _ ↦ by simp [w, hall k]
    rw [hprod, orderPCoeff_def, ite_eq_left_iff.mpr fun h ↦ (h hmax).elim, multiIndexFactorial_def]
    simp only [invFactScalar_def, ← map_prod, Nat.cast_prod, ← Finset.prod_inv_distrib]
  · rw [orderPCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hmax h).elim]
    rw [multiIndexMaxMult_le_iff] at hmax
    push Not at hmax
    rcases hmax with ⟨k₀, hk₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [w, Nat.not_le.mpr hk₀])

/-- Closed-form degree-`m` expansion of `orderOneSignatureProd R v` over the strict simplex. -/
theorem coeff_orderOneSignatureProd {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {L : ℕ} (v : Fin L → M) (m : ℕ) :
    (orderOneSignatureProd R v).coeff m =
      ∑ i ∈ strictSimplex m L, PiTensorProduct.tprod R (fun r : Fin m ↦ v (i r)) := by
  let w : ℕ → R := fun n ↦ if n ≤ 1 then 1 else 0
  have hEq : orderOneSignatureProd R v = weightedProd w v := by
    rw [orderOneSignatureProd_def, weightedProd]
    congr 2
    funext k
    ext n
    change (oneAddOfVector R (v k)).coeff n = w n • tensorPowerDiag R (v k) n
    match n with
    | 0 => simp [w]
    | 1 => simp [w]
    | n' + 2 =>
      rw [coeff_oneAddOfVector_of_two_le (v k) (by omega)]
      simp [w]
  rw [hEq, coeff_weightedProd w (by simp [w])]
  rw [← Finset.sum_subset (strictSimplex_subset_weakSimplex m L)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hstr : StrictMono i := mem_strictSimplex_iff.mp hi
    have hprod : ∏ k : Fin L, w (multiIndexCount i k) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        simp [w, multiIndexCount_le_one_of_strictMono hstr k]
    rw [hprod, one_smul]
  · intro i hi hni
    have hmono : Monotone i := mem_weakSimplex_iff.mp hi
    have hnotstr : ¬ StrictMono i := by rwa [mem_strictSimplex_iff] at hni
    have hnotmax : ¬ multiIndexMaxMult i ≤ 1 := by
      rwa [multiIndexMaxMult_le_one_iff_strictMono hmono]
    rw [multiIndexMaxMult_le_iff] at hnotmax
    push Not at hnotmax
    rcases hnotmax with ⟨k₀, hk₀⟩
    have hprod : ∏ k : Fin L, w (multiIndexCount i k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [w, Nat.not_le.mpr hk₀])
    rw [hprod, zero_smul]

/-- Closed-form degree-`m` expansion of `expSignatureProd R v` over the weak simplex. -/
theorem coeff_expSignatureProd {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {L : ℕ} (v : Fin L → M) (m : ℕ) :
    (expSignatureProd R v).coeff m =
      ∑ i ∈ weakSimplex m L,
        algebraMap ℚ R ((multiIndexFactorial i : ℚ)⁻¹) •
          PiTensorProduct.tprod R (fun r : Fin m ↦ v (i r)) := by
  have hEq : expSignatureProd R v = weightedProd (invFactScalar R) v := rfl
  rw [hEq, coeff_weightedProd (invFactScalar R) invFactScalar_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [multiIndexFactorial_def]
  simp only [invFactScalar_def, ← map_prod, Nat.cast_prod, ← Finset.prod_inv_distrib]

/-- Rank-`1` multilinear dual pairing of `(orderOneSignatureProd R v).coeff m`. -/
theorem multilinearMapToDual_coeff_orderOneSignatureProd {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {L : ℕ} (v : Fin L → M) (m : ℕ)
    (f : Fin m → Module.Dual R M) :
    TensorPower.multilinearMapToDual R M m f ((orderOneSignatureProd R v).coeff m) =
      ∑ i ∈ strictSimplex m L, ∏ r : Fin m, f r (v (i r)) := by
  rw [coeff_orderOneSignatureProd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact TensorPower.multilinearMapToDual_apply_tprod f (fun r ↦ v (i r))

/-- Rank-`1` multilinear dual pairing of `(orderPSignatureProd R p v).coeff m`. -/
theorem multilinearMapToDual_coeff_orderPSignatureProd {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (p : ℕ) {L : ℕ} (v : Fin L → M) (m : ℕ)
    (f : Fin m → Module.Dual R M) :
    TensorPower.multilinearMapToDual R M m f ((orderPSignatureProd R p v).coeff m) =
      ∑ i ∈ weakSimplex m L, orderPCoeff R p i * ∏ r : Fin m, f r (v (i r)) := by
  rw [coeff_orderPSignatureProd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, TensorPower.multilinearMapToDual_apply_tprod, smul_eq_mul]

/-- Rank-`1` multilinear dual pairing of `(expSignatureProd R v).coeff m`. -/
theorem multilinearMapToDual_coeff_expSignatureProd {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {L : ℕ} (v : Fin L → M) (m : ℕ)
    (f : Fin m → Module.Dual R M) :
    TensorPower.multilinearMapToDual R M m f ((expSignatureProd R v).coeff m) =
      ∑ i ∈ weakSimplex m L,
        algebraMap ℚ R ((multiIndexFactorial i : ℚ)⁻¹) * ∏ r : Fin m, f r (v (i r)) := by
  rw [coeff_expSignatureProd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, TensorPower.multilinearMapToDual_apply_tprod, smul_eq_mul]

/-- Ordered exponential product of collinear vectors `a k • v` collapses to a single exponential. -/
theorem expSignatureProd_smul {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] :
    ∀ {L : ℕ} (a : Fin L → R) (v : M),
      expSignatureProd R (fun k ↦ a k • v) = tensorExp R ((∑ k : Fin L, a k) • v)
  | 0, a, v => by
    simp [expSignatureProd_zero, tensorExp_zero]
  | L + 1, a, v => by
    rw [expSignatureProd_succ]
    have hinit : Fin.init (fun k : Fin (L + 1) ↦ a k • v) =
        fun k : Fin L ↦ Fin.init a k • v := rfl
    rw [hinit, expSignatureProd_smul (Fin.init a) v, tensorExp_smul_mul_tensorExp_smul,
      Fin.sum_univ_castSucc]
    rfl

/-- Multinomial sum identity over the discrete weak simplex:
$\sum_{0 \le i_1 \le \dots \le i_m < L} \frac{1}{\mathbf{i}!} \prod_{r=1}^m a_{i_r}
  = \frac{1}{m!} \left(\sum_{k=0}^{L-1} a_k\right)^m$. -/
theorem sum_weakSimplex_inv_factorial_prod {R : Type*} [CommRing R] [Algebra ℚ R]
    (m L : ℕ) (a : Fin L → R) :
    ∑ i ∈ weakSimplex m L,
        algebraMap ℚ R ((multiIndexFactorial i : ℚ)⁻¹) * (∏ r : Fin m, a (i r)) =
      invFactScalar R m * (∑ k : Fin L, a k) ^ m := by
  have hexp : expSignatureProd R a = tensorExp R (∑ k : Fin L, a k) := by
    simpa only [smul_eq_mul, mul_one] using expSignatureProd_smul (R := R) (M := R) a (1 : R)
  have hpair := congrArg
    (fun x : ExtendedTensorAlgebra R R ↦
      TensorPower.multilinearMapToDual R R m (fun _ ↦ LinearMap.id) (x.coeff m)) hexp
  rw [multilinearMapToDual_coeff_expSignatureProd, coeff_tensorExp, map_smul,
    tensorPowerDiag_def, TensorPower.multilinearMapToDual_apply_tprod, smul_eq_mul] at hpair
  simpa only [LinearMap.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hpair

/-! ### 4. Concrete Non-Commutativity Witness -/

/-- The formal tensor exponential does not satisfy the commutative exponential law in dimension
`2`: there exist `u, v : EuclideanSpace ℝ (Fin 2)` such that
`tensorExp ℝ u * tensorExp ℝ v ≠ tensorExp ℝ v * tensorExp ℝ u`. -/
theorem exists_tensorExp_noncomm_euclidean_two :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      tensorExp ℝ u * tensorExp ℝ v ≠ tensorExp ℝ v * tensorExp ℝ u := by
  let b := EuclideanSpace.stdBasis 2
  refine ⟨b 0, b 1, fun h ↦ ?_⟩
  have hw := congrArg (wordCoordLinearMap b [0, 1]) h
  have h0_nil : wordCoordLinearMap b [] (tensorExp ℝ (b 0)) = 1 := by
    rw [wordCoordLinearMap_nil, counitAlgHom_tensorExp]
  have h1_nil : wordCoordLinearMap b [] (tensorExp ℝ (b 1)) = 1 := by
    rw [wordCoordLinearMap_nil, counitAlgHom_tensorExp]
  have h0_0 : wordCoordLinearMap b [0] (tensorExp ℝ (b 0)) = 1 := by
    rw [wordCoordLinearMap_singleton, levelOneLinearMap_tensorExp, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  have h1_1 : wordCoordLinearMap b [1] (tensorExp ℝ (b 1)) = 1 := by
    rw [wordCoordLinearMap_singleton, levelOneLinearMap_tensorExp, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  have h1_0 : wordCoordLinearMap b [0] (tensorExp ℝ (b 1)) = 0 := by
    rw [wordCoordLinearMap_singleton, levelOneLinearMap_tensorExp, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have h0_1 : wordCoordLinearMap b [1] (tensorExp ℝ (b 0)) = 0 := by
    rw [wordCoordLinearMap_singleton, levelOneLinearMap_tensorExp, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have h0_01 : wordCoordLinearMap b [0, 1] (tensorExp ℝ (b 0)) = 0 := by
    rw [wordCoordLinearMap_apply, coeff_tensorExp, map_smul, tensorPowerDiag_def,
      TensorPower.multilinearMapToDual_apply_tprod, smul_eq_mul]
    simp [Fin.prod_univ_two]
  have h1_01 : wordCoordLinearMap b [0, 1] (tensorExp ℝ (b 1)) = 0 := by
    rw [wordCoordLinearMap_apply, coeff_tensorExp, map_smul, tensorPowerDiag_def,
      TensorPower.multilinearMapToDual_apply_tprod, smul_eq_mul]
    simp [Fin.prod_univ_two]
  rw [wordCoordLinearMap_mul, wordCoordLinearMap_mul] at hw
  simp only [List.wordConv_cons, List.wordConv_nil, h0_nil, h1_nil, h0_0, h1_1, h1_0, h0_1,
    h0_01, h1_01, mul_zero, mul_one, zero_add, add_zero] at hw
  norm_num at hw

end SignatureProducts

end ExtendedTensorAlgebra
