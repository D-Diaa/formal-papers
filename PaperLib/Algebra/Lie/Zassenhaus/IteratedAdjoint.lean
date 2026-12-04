module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Iterated Adjoint Action in Lie Rings and Associative Rings

This module develops the iterated adjoint operator `LieRing.adIter x k y = (fun w ↦ ⁅x, w⁆)^[k] y`
in an arbitrary Lie ring `L`, its linearity and equivariance properties over Lie rings and Lie
algebras, and its commutator recurrence and binomial expansion in associative rings equipped with
the commutator Lie bracket `⁅a, b⁆ = a * b - b * a`.

## Main declarations

* `LieRing.adIter`, `LieRing.adIter_def`, `LieRing.adIter_zero`, `LieRing.adIter_succ`,
  `LieRing.adIter_succ'`, `LieRing.adIter_one`, `LieRing.adIter_zero_left`,
  `LieRing.adIter_zero_right`, `LieRing.adIter_self_right`, `LieRing.adIter_add`,
  `LieRing.adIter_comm`, `LieRing.adIter_neg_left`, `LieRing.adIter_neg_right`,
  `LieRing.adIter_add_right`, `LieRing.adIter_sub_right`, `LieRing.adIter_nsmul_right`,
  `LieRing.adIter_zsmul_right`, `LieRing.adIter_sum_right`: definition and elementary API for the
  iterated adjoint action in any Lie ring.
* `LieRing.adIter_eq_ad_pow`, `LieRing.adIter_smul_left`, `LieRing.adIter_smul_right`,
  `LieRing.map_adIter`: identification with `(LieAlgebra.ad R L x ^ k) y`, scalar homogeneity, and
  equivariance under Lie algebra homomorphisms.
* `LieRing.adIter_associative_one`, `LieRing.adIter_associative_succ`,
  `LieRing.adIter_binomial_of_associative`: commutator formulas and binomial expansion in
  associative rings.
-/

public section

namespace LieRing

/-! ### Iterated Adjoint Action in Lie Rings -/

/-- The `k`-fold iterated adjoint action `(fun w ↦ ⁅x, w⁆)^[k] y` in a Lie ring `L`. -/
@[expose]
def adIter {L : Type*} [LieRing L] (x : L) (k : ℕ) (y : L) : L :=
  (fun w ↦ ⁅x, w⁆)^[k] y

section IteratedAdjoint

variable {L : Type*} [LieRing L]

/-- Definitional expansion of `LieRing.adIter`. -/
theorem adIter_def (x : L) (k : ℕ) (y : L) : adIter x k y = (fun w ↦ ⁅x, w⁆)^[k] y := rfl

/-- Zero-fold iterated adjoint action is the identity. -/
@[simp, grind =]
theorem adIter_zero (x y : L) : adIter x 0 y = y := rfl

/-- One-step outer expansion of `adIter`: `adIter x (k + 1) y = ⁅x, adIter x k y⁆`. -/
@[simp, grind =]
theorem adIter_succ (x : L) (k : ℕ) (y : L) : adIter x (k + 1) y = ⁅x, adIter x k y⁆ :=
  Function.iterate_succ_apply' _ _ _

/-- One-step inner expansion of `adIter`: `adIter x (k + 1) y = adIter x k ⁅x, y⁆`. -/
theorem adIter_succ' (x : L) (k : ℕ) (y : L) : adIter x (k + 1) y = adIter x k ⁅x, y⁆ :=
  Function.iterate_succ_apply _ _ _

/-- One-fold iterated adjoint action is the Lie bracket. -/
@[simp, grind =]
theorem adIter_one (x y : L) : adIter x 1 y = ⁅x, y⁆ := rfl

/-- Any positive iterated adjoint action of `0` vanishes. -/
theorem adIter_zero_left (k : ℕ) (y : L) : adIter (0 : L) (k + 1) y = 0 := by
  rw [adIter_succ, zero_lie]

/-- Iterated adjoint action on `0` vanishes. -/
@[simp]
theorem adIter_zero_right (x : L) (k : ℕ) : adIter x k (0 : L) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, lie_zero]

/-- Any positive iterated adjoint action of `x` on itself vanishes. -/
theorem adIter_self_right (x : L) {k : ℕ} (hk : 1 ≤ k) : adIter x k x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, adIter_succ', lie_self, adIter_zero_right]

/-- Composition law for iterated adjoint actions. -/
theorem adIter_add (x : L) (m n : ℕ) (y : L) :
    adIter x (m + n) y = adIter x m (adIter x n y) :=
  Function.iterate_add_apply _ _ _ _

/-- Iterated adjoint powers of the same element commute. -/
theorem adIter_comm (x : L) (m n : ℕ) (y : L) :
    adIter x m (adIter x n y) = adIter x n (adIter x m y) := by
  rw [← adIter_add, add_comm, adIter_add]

/-- Negating the acting element multiplies `adIter x k y` by `(-1 : ℤ) ^ k`. -/
theorem adIter_neg_left (x : L) (k : ℕ) (y : L) :
    adIter (-x) k y = (-1 : ℤ) ^ k • adIter x k y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adIter_succ, ih, neg_lie, lie_zsmul, ← neg_one_smul ℤ, smul_smul, ← pow_succ', adIter_succ]

/-- Iterated adjoint action preserves negation in the right argument. -/
theorem adIter_neg_right (x : L) (k : ℕ) (y : L) : adIter x k (-y) = -adIter x k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, lie_neg, adIter_succ]

/-- Iterated adjoint action is additive in the right argument. -/
theorem adIter_add_right (x : L) (k : ℕ) (y z : L) :
    adIter x k (y + z) = adIter x k y + adIter x k z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, lie_add, adIter_succ, adIter_succ]

/-- Iterated adjoint action preserves subtraction in the right argument. -/
theorem adIter_sub_right (x : L) (k : ℕ) (y z : L) :
    adIter x k (y - z) = adIter x k y - adIter x k z := by
  rw [sub_eq_add_neg, adIter_add_right, adIter_neg_right, ← sub_eq_add_neg]

/-- Iterated adjoint action commutes with natural scalar multiplication on the right. -/
theorem adIter_nsmul_right (x : L) (k n : ℕ) (y : L) :
    adIter x k (n • y) = n • adIter x k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, lie_nsmul, adIter_succ]

/-- Iterated adjoint action commutes with integer scalar multiplication on the right. -/
theorem adIter_zsmul_right (x : L) (k : ℕ) (a : ℤ) (y : L) :
    adIter x k (a • y) = a • adIter x k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, lie_zsmul, adIter_succ]

/-- Iterated adjoint action commutes with finite sums in the right argument. -/
theorem adIter_sum_right {ι : Type*} (x : L) (k : ℕ) (s : Finset ι) (f : ι → L) :
    adIter x k (∑ i ∈ s, f i) = ∑ i ∈ s, adIter x k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, adIter_add_right, ih]

end IteratedAdjoint

/-! ### Lie Algebra Structure and Equivariance -/

/-- In any Lie algebra over `R`, `adIter x k y` agrees with `(LieAlgebra.ad R L x ^ k) y`. -/
theorem adIter_eq_ad_pow (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) (k : ℕ) (y : L) : adIter x k y = (LieAlgebra.ad R L x ^ k) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adIter_succ, ih, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]

section LieAlgebra

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Scaling the acting element by `r : R` scales `adIter x k y` by `r ^ k`. -/
theorem adIter_smul_left (r : R) (x : L) (k : ℕ) (y : L) :
    adIter (r • x) k y = r ^ k • adIter x k y := by
  induction k with
  | zero => simp
  | succ k ih => rw [adIter_succ, ih, smul_lie, lie_smul, smul_smul, ← pow_succ', adIter_succ]

/-- Scaling the right argument by `r : R` scales `adIter x k y` by `r`. -/
theorem adIter_smul_right (r : R) (x : L) (k : ℕ) (y : L) :
    adIter x k (r • y) = r • adIter x k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, lie_smul, adIter_succ]

/-- Lie algebra homomorphisms intertwine `adIter`. -/
@[simp]
theorem map_adIter [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (x : L) (k : ℕ) (y : L) :
    f (adIter x k y) = adIter (f x) k (f y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, f.map_lie, ih, adIter_succ]

end LieAlgebra

/-! ### Commutator Formulas and Binomial Expansion in Associative Rings -/

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In an associative ring with the commutator Lie bracket, `adIter a 1 b = a * b - b * a`. -/
theorem adIter_associative_one {A : Type*} [Ring A] (a b : A) :
    adIter a 1 b = a * b - b * a :=
  LieRing.of_associative_ring_bracket a b

/-- In an associative ring with the commutator Lie bracket,
`adIter a (k + 1) b = a * adIter a k b - adIter a k b * a`. -/
theorem adIter_associative_succ {A : Type*} [Ring A] (a : A) (k : ℕ) (b : A) :
    adIter a (k + 1) b = a * adIter a k b - adIter a k b * a := by
  rw [adIter_succ, LieRing.of_associative_ring_bracket]

/-- Binomial expansion of `adIter` in an associative ring with the commutator Lie bracket. -/
theorem adIter_binomial_of_associative {A : Type*} [Ring A] (a : A) (k : ℕ) (b : A) :
    adIter a k b = ∑ m ∈ Finset.range (k + 1), k.choose m • (a ^ m * b * (-a) ^ (k - m)) := by
  have hneg : LinearMap.mulRight ℤ (-a) = -LinearMap.mulRight ℤ a := by
    ext z
    simp
  have hop : ∀ n : ℕ, adIter a n b =
      ((LinearMap.mulLeft ℤ a + LinearMap.mulRight ℤ (-a)) ^ n) b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [adIter_associative_succ, ih, pow_succ', mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.mulLeft_apply, hneg, LinearMap.neg_apply,
        LinearMap.mulRight_apply, sub_eq_add_neg]
  have hcomm : Commute (LinearMap.mulLeft ℤ a) (LinearMap.mulRight ℤ (-a)) :=
    LinearMap.commute_mulLeft_right a (-a)
  have hsum : (LinearMap.mulLeft ℤ a + LinearMap.mulRight ℤ (-a)) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        k.choose m • (LinearMap.mulLeft ℤ (a ^ m) * LinearMap.mulRight ℤ ((-a) ^ (k - m))) := by
    rw [hcomm.add_pow k]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, nsmul_eq_mul]
    exact (Nat.cast_commute (k.choose m) _).eq.symm
  rw [hop k, hsum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_assoc]

end Associative

end LieRing
