module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Ring.LadderValley

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Ring.Associator
import TauCeti.Algebra.Ring.Commutator
import TauCeti.Algebra.Ring.Commute
import TauCeti.RingTheory.Derivation.Quotient

/-!
# Pincherle–Weyl Commutators, Associator Defects, and Quiver Word Normal Forms

This module extends `TauCeti.Algebra.Ring.Commutator`, `TauCeti.Algebra.Ring.Commute`,
`TauCeti.Algebra.Ring.Associator`, `TauCeti.Algebra.Ring.LadderValley`, and
`TauCeti.Algebra.Ring.ThreeArmVanishing` across associative and non-associative rings:

1. **Pincherle–Weyl commutation, Kleinecke–Shirokov nilpotency, and unipotent commutators**:
   Pincherle's polynomial commutation identity, iterated adjoint Weyl power formulas,
   Kleinecke–Shirokov nilpotency for additive and bundled derivations together with its mod-`p`
   truncated-polynomial obstruction, and the exact quartic group commutator of square-zero units.
2. **Lambe–Stasheff homotopy normalization and Kleinfeld's commutator–associator defect**:
   one-step square-zero normalization `Ring.normalizeHomotopy d h = h * d * h`, projector
   idempotence, the bundled `R`-trilinear associator `LinearMap.associator`, and Kleinfeld's
   identity (`associator_kleinfeld`).
3. **Peak-to-valley ladder conversion, star duality, and sharp star-quiver vanishing**:
   peak words `TauCeti.ladderPeak`, peak-to-valley sign conversion and negative-bottom vanishing,
   `StarMul` dualities, `|L| ≤ 1, 2` star-quiver vanishing, and explicit `Fin 3` (`6 × 6`) and
   `Fin 4` (`3 × 3`) integer matrix sharpness witnesses.

## Main declarations

* `Polynomial.mul_aeval_eq_aeval_mul_add`, `Polynomial.aeval_commutator_eq`,
  `Ring.iterate_commutator_pow_eq_descFactorial_nsmul`: Pincherle–Weyl commutation formulas.
* `AddMonoidHom.iterate_pow_self_eq_factorial_nsmul`,
  `AddMonoidHom.pow_apply_eq_zero_of_iterate_eq_zero`, `Derivation.iterate_pow_eq_zero_of_lt`,
  `Polynomial.truncPolyPrimeDeriv`: Kleinecke–Shirokov nilpotency and its mod-`p` obstruction.
* `Units.val_commutatorElement_eq_one_add_lie_sub_add_add`: quartic unipotent group commutator.
* `Ring.normalizeHomotopy`, `LinearMap.associator`, `associator_kleinfeld`: square-zero homotopy
  normalization, trilinear associator, and Kleinfeld's identity.
* `TauCeti.ladderPeak`, `TauCeti.ladderPeak_eq_neg_one_pow_mul_ladderValley`,
  `TauCeti.star_ladderValley`, `TauCeti.mul_mul_eq_zero_of_card_le_two`,
  `TauCeti.threeArmSharpU`, `TauCeti.fourArmSharpU`: ladder peak conversion, star duality, and
  sharp star-quiver vanishing.
-/

public section

/-! ### Pincherle–Weyl polynomial and iterated adjoint commutation -/

namespace Polynomial

/-- **Pincherle's polynomial commutation identity**: in any unital associative `R`-algebra `A` over
a commutative semiring `R`, if `x * y = y * x + z` with `Commute y z`, then moving `x` past
`aeval y P` releases `aeval y (derivative P) * z` for every `P : Polynomial R`. -/
theorem mul_aeval_eq_aeval_mul_add {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {x y z : A} (hxy : x * y = y * x + z) (hyz : Commute y z) (P : Polynomial R) :
    x * aeval y P = aeval y P * x + aeval y (derivative P) * z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | monomial n r =>
    simp only [aeval_monomial, derivative_monomial, map_mul, map_natCast]
    have hpow := TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hxy hyz n
    have hr : Commute (algebraMap R A r) x := Algebra.commute_algebraMap_left r x
    calc
      x * (algebraMap R A r * y ^ n)
          = (algebraMap R A r * x) * y ^ n := by rw [← mul_assoc, hr.symm.eq]
      _ = algebraMap R A r * (y ^ n * x + n • (y ^ (n - 1) * z)) := by rw [mul_assoc, hpow]
      _ = algebraMap R A r * y ^ n * x +
          (algebraMap R A r * (n : A)) * y ^ (n - 1) * z := by
            rw [mul_add, nsmul_eq_mul]
            simp only [mul_assoc]

/-- Ring-commutator form of Pincherle's identity: if `⁅x, y⁆ = z` and `Commute y z` in an
`R`-algebra `A`, then `⁅x, aeval y P⁆ = aeval y (derivative P) * z`. -/
theorem aeval_commutator_eq {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {x y z : A} (hxy : ⁅x, y⁆ = z) (hyz : Commute y z) (P : Polynomial R) :
    ⁅x, aeval y P⁆ = aeval y (derivative P) * z := by
  have hxy' : x * y = y * x + z := by rw [← hxy, Ring.lie_def, add_sub_cancel]
  rw [Ring.lie_def, mul_aeval_eq_aeval_mul_add hxy' hyz P, add_sub_cancel_left]

end Polynomial

namespace Ring

section WeylAdjoint

variable {A : Type*} [Ring A]

/-- **Iterated adjoint Weyl power formula**: if `x * y = y * x + z` with `Commute x z` and
`Commute y z`, then for all `k n : ℕ` the `k`-fold left commutator `w ↦ ⁅x, w⁆` sends `y ^ n` to
`n.descFactorial k • (y ^ (n - k) * z ^ k)`. -/
theorem iterate_commutator_pow_eq_descFactorial_nsmul {x y z : A}
    (hxy : x * y = y * x + z) (hxz : Commute x z) (hyz : Commute y z) (k n : ℕ) :
    (fun w ↦ ⁅x, w⁆)^[k] (y ^ n) = n.descFactorial k • (y ^ (n - k) * z ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hpow :=
      TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hxy hyz (n - k)
    have hcomm : ⁅x, y ^ (n - k)⁆ = (n - k) • (y ^ (n - k - 1) * z) := by
      rw [Ring.lie_def, hpow, add_sub_cancel_left]
    have hstep : ⁅x, y ^ (n - k) * z ^ k⁆ = (n - k) • (y ^ (n - (k + 1)) * z ^ (k + 1)) := by
      calc
        ⁅x, y ^ (n - k) * z ^ k⁆
            = (x * y ^ (n - k) - y ^ (n - k) * x) * z ^ k := by
              rw [Ring.lie_def, ← mul_assoc, mul_assoc (y ^ (n - k)) (z ^ k) x,
                (hxz.pow_right k).symm.eq, ← mul_assoc, sub_mul]
        _ = ((n - k) • (y ^ (n - k - 1) * z)) * z ^ k := by rw [← Ring.lie_def, hcomm]
        _ = (n - k) • (y ^ (n - (k + 1)) * z ^ (k + 1)) := by
              rw [smul_mul_assoc, mul_assoc, ← pow_succ', Nat.sub_sub]
    have hsmul : ⁅x, n.descFactorial k • (y ^ (n - k) * z ^ k)⁆ =
        n.descFactorial k • ⁅x, y ^ (n - k) * z ^ k⁆ := by
      simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [hsmul, hstep, smul_smul, mul_comm (n.descFactorial k), ← Nat.descFactorial_succ]

/-- When `n < k`, the `k`-fold left commutator `w ↦ ⁅x, w⁆` annihilates `y ^ n`. -/
theorem iterate_commutator_pow_eq_zero_of_lt {x y z : A}
    (hxy : x * y = y * x + z) (hxz : Commute x z) (hyz : Commute y z) {k n : ℕ} (hnk : n < k) :
    (fun w ↦ ⁅x, w⁆)^[k] (y ^ n) = 0 := by
  rw [iterate_commutator_pow_eq_descFactorial_nsmul hxy hxz hyz k n,
    Nat.descFactorial_of_lt hnk, zero_smul]

/-- At `k = n`, the `n`-fold left commutator `w ↦ ⁅x, w⁆` sends `y ^ n` to `n.factorial • z ^ n`. -/
theorem iterate_commutator_pow_self_eq_factorial_nsmul {x y z : A}
    (hxy : x * y = y * x + z) (hxz : Commute x z) (hyz : Commute y z) (n : ℕ) :
    (fun w ↦ ⁅x, w⁆)^[n] (y ^ n) = n.factorial • z ^ n := by
  rw [iterate_commutator_pow_eq_descFactorial_nsmul hxy hxz hyz n n,
    Nat.descFactorial_self, Nat.sub_self, pow_zero, one_mul]

end WeylAdjoint

end Ring

/-! ### Kleinecke–Shirokov theorem for derivations and prime-characteristic obstruction -/

namespace AddMonoidHom

private theorem iterate_apply_mul_of_leibniz {A : Type*} [NonUnitalNonAssocSemiring A]
    (δ : A →+ A) (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) (m : ℕ) (a b : A) :
    (δ : A → A)^[m] (a * b) =
      ∑ ij ∈ Finset.antidiagonal m,
        m.choose ij.1 • ((δ : A → A)^[ij.1] a * (δ : A → A)^[ij.2] b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A)
      (fun i j ↦ (δ : A → A)^[i] a * (δ : A → A)^[j] b) m]
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, hLeib, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Function.iterate_succ_apply']
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [m.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm,
        Function.iterate_succ_apply']

private theorem iterate_one_eq_zero_of_pos {A : Type*} [Ring A] (δ : A →+ A)
    (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) :
    ∀ m : ℕ, (δ : A → A)^[m + 1] 1 = 0
  | 0 => by simpa using hLeib 1 1
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_one_eq_zero_of_pos δ hLeib m, map_zero]

private theorem iterate_eq_zero_of_ge_two {A : Type*} [NonUnitalNonAssocSemiring A]
    (δ : A →+ A) {y : A} (hδy : δ (δ y) = 0) {j : ℕ} (hj : 2 ≤ j) :
    (δ : A → A)^[j] y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => simpa [Function.iterate_succ_apply'] using hδy
  | succ k ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, map_zero]

section KleineckeShirokov

variable {A : Type*} [Ring A]

/-- **Kleinecke–Shirokov vanishing above the degree**: for an additive derivation `δ : A →+ A` of
a unital associative ring `A`, if `δ (δ y) = 0`, then `δ^[m] (y ^ r) = 0` whenever `r < m`. -/
theorem iterate_pow_eq_zero_of_lt (δ : A →+ A)
    (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) {y : A} (hδy : δ (δ y) = 0) :
    ∀ {r m : ℕ}, r < m → (δ : A → A)^[m] (y ^ r) = 0
  | 0, 0, hrm => absurd hrm (lt_irrefl 0)
  | 0, m + 1, _ => by rw [pow_zero]; exact iterate_one_eq_zero_of_pos δ hLeib m
  | r + 1, m, hrm => by
    rw [pow_succ', iterate_apply_mul_of_leibniz δ hLeib m y (y ^ r)]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge ij.1 2 with hij1 | hij1
    · rw [iterate_pow_eq_zero_of_lt δ hLeib hδy (by omega), mul_zero, smul_zero]
    · rw [iterate_eq_zero_of_ge_two δ hδy hij1, zero_mul, smul_zero]

/-- **Kleinecke–Shirokov diagonal factorial formula**: for an additive derivation `δ : A →+ A` of
a unital associative ring `A`, if `δ (δ y) = 0`, then `δ^[n] (y ^ n) = n.factorial • (δ y) ^ n`
for every `n : ℕ`. -/
theorem iterate_pow_self_eq_factorial_nsmul (δ : A →+ A)
    (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) {y : A} (hδy : δ (δ y) = 0) (n : ℕ) :
    (δ : A → A)^[n] (y ^ n) = n.factorial • (δ y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', iterate_apply_mul_of_leibniz δ hLeib (n + 1) y (y ^ n)]
    have hmem : ((1, n) : ℕ × ℕ) ∈ Finset.antidiagonal (n + 1) := by simp [Nat.add_comm]
    rw [Finset.sum_eq_single (1, n)]
    · simp only [Nat.choose_one_right, Function.iterate_one, ih, mul_smul_comm, smul_smul,
        ← pow_succ', Nat.factorial_succ]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = n + 1 := Finset.mem_antidiagonal.mp hij
      rcases eq_or_ne ij.1 0 with h0 | h0
      · rw [iterate_pow_eq_zero_of_lt δ hLeib hδy (by omega), mul_zero, smul_zero]
      · have hne1 : ij.1 ≠ 1 := fun h1 ↦ hne (by ext <;> omega)
        rw [iterate_eq_zero_of_ge_two δ hδy (by omega), zero_mul, smul_zero]
    · exact fun hnot ↦ absurd hmem hnot

/-- **Kleinecke–Shirokov nilpotency step**: if an additive derivation `δ : A →+ A` satisfies
`δ (δ y) = 0` and `(δ : A → A)^[N] = 0`, and `N.factorial`-torsion on `(δ y) ^ N` is trivial,
then `(δ y) ^ N = 0`. -/
theorem pow_apply_eq_zero_of_iterate_eq_zero (δ : A →+ A)
    (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) {y : A} (hδy : δ (δ y) = 0) {N : ℕ}
    (hN : (δ : A → A)^[N] = 0) (htors : N.factorial • (δ y) ^ N = 0 → (δ y) ^ N = 0) :
    (δ y) ^ N = 0 := by
  apply htors
  rw [← iterate_pow_self_eq_factorial_nsmul δ hLeib hδy N, hN, Pi.zero_apply]

/-- Nilpotency form of `AddMonoidHom.pow_apply_eq_zero_of_iterate_eq_zero`. -/
theorem isNilpotent_apply_of_iterate_eq_zero (δ : A →+ A)
    (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) {y : A} (hδy : δ (δ y) = 0) {N : ℕ}
    (hN : (δ : A → A)^[N] = 0) (htors : N.factorial • (δ y) ^ N = 0 → (δ y) ^ N = 0) :
    IsNilpotent (δ y) :=
  ⟨N, pow_apply_eq_zero_of_iterate_eq_zero δ hLeib hδy hN htors⟩

/-- In an additively torsion-free ring `A`, any nilpotent additive derivation `δ` (`δ^[N] = 0`)
sends every element `y` with `δ (δ y) = 0` to a nilpotent element `δ y`. -/
theorem isNilpotent_apply_of_iterate_eq_zero_of_isAddTorsionFree [IsAddTorsionFree A]
    (δ : A →+ A) (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) {y : A}
    (hδy : δ (δ y) = 0) {N : ℕ} (hN : (δ : A → A)^[N] = 0) :
    IsNilpotent (δ y) :=
  isNilpotent_apply_of_iterate_eq_zero δ hLeib hδy hN fun h ↦
    (AddCommute.all ((δ y) ^ N) 0).eq_of_nsmul_eq_nsmul (Nat.factorial_ne_zero N)
      (h.trans (nsmul_zero N.factorial).symm)

/-- Over a `ℚ`-module ring `A`, any nilpotent additive derivation `δ` (`δ^[N] = 0`) sends every
element `y` with `δ (δ y) = 0` to a nilpotent element `δ y`. -/
theorem isNilpotent_apply_of_iterate_eq_zero_of_module_rat [Module ℚ A]
    (δ : A →+ A) (hLeib : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) {y : A}
    (hδy : δ (δ y) = 0) {N : ℕ} (hN : (δ : A → A)^[N] = 0) :
    IsNilpotent (δ y) := by
  let _ : HasUniqueDiv A := HasUniqueDiv.of_module_rat A
  exact isNilpotent_apply_of_iterate_eq_zero_of_isAddTorsionFree δ hLeib hδy hN

end KleineckeShirokov

end AddMonoidHom

namespace Derivation

section KleineckeShirokov

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

private theorem leibniz_mul (D : Derivation R A A) (a b : A) :
    D.toAddMonoidHom (a * b) = D.toAddMonoidHom a * b + a * D.toAddMonoidHom b := by
  change D (a * b) = D a * b + a * D b
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a), add_comm]

/-- Bundled `Derivation` Kleinecke–Shirokov vanishing: `D (D y) = 0 → r < m → D^[m] (y ^ r) = 0`. -/
theorem iterate_pow_eq_zero_of_lt (D : Derivation R A A) {y : A} (hDy : D (D y) = 0)
    {r m : ℕ} (hrm : r < m) : (D : A → A)^[m] (y ^ r) = 0 :=
  AddMonoidHom.iterate_pow_eq_zero_of_lt D.toAddMonoidHom (leibniz_mul D) hDy hrm

/-- Bundled `Derivation` Kleinecke–Shirokov diagonal identity `D^[n] (y ^ n) = n! • (D y) ^ n`. -/
theorem iterate_pow_self_eq_factorial_nsmul (D : Derivation R A A) {y : A}
    (hDy : D (D y) = 0) (n : ℕ) : (D : A → A)^[n] (y ^ n) = n.factorial • (D y) ^ n :=
  AddMonoidHom.iterate_pow_self_eq_factorial_nsmul D.toAddMonoidHom (leibniz_mul D) hDy n

/-- Bundled `Derivation` specialization of Kleinecke–Shirokov nilpotency under factorial
torsion-freeness on `(D y) ^ N`. -/
theorem pow_apply_eq_zero_of_iterate_eq_zero (D : Derivation R A A) {y : A}
    (hDy : D (D y) = 0) {N : ℕ} (hN : (D : A → A)^[N] = 0)
    (htors : N.factorial • (D y) ^ N = 0 → (D y) ^ N = 0) :
    (D y) ^ N = 0 :=
  AddMonoidHom.pow_apply_eq_zero_of_iterate_eq_zero D.toAddMonoidHom (leibniz_mul D) hDy hN htors

/-- Bundled `Derivation` Kleinecke–Shirokov nilpotency in an additively torsion-free algebra. -/
theorem isNilpotent_apply_of_iterate_eq_zero_of_isAddTorsionFree [IsAddTorsionFree A]
    (D : Derivation R A A) {y : A} (hDy : D (D y) = 0) {N : ℕ} (hN : (D : A → A)^[N] = 0) :
    IsNilpotent (D y) :=
  AddMonoidHom.isNilpotent_apply_of_iterate_eq_zero_of_isAddTorsionFree
    D.toAddMonoidHom (leibniz_mul D) hDy hN

/-- Bundled `Derivation` Kleinecke–Shirokov nilpotency in a commutative `ℚ`-algebra. -/
theorem isNilpotent_apply_of_iterate_eq_zero_of_module_rat [Module ℚ A]
    (D : Derivation R A A) {y : A} (hDy : D (D y) = 0) {N : ℕ} (hN : (D : A → A)^[N] = 0) :
    IsNilpotent (D y) :=
  AddMonoidHom.isNilpotent_apply_of_iterate_eq_zero_of_module_rat
    D.toAddMonoidHom (leibniz_mul D) hDy hN

end KleineckeShirokov

end Derivation

namespace Polynomial

section PrimeCounterexample

/-- The truncated polynomial algebra `(ZMod p)[X] ⧸ Ideal.span {X ^ p}` over `ZMod p`. -/
abbrev TruncPolyPrime (p : ℕ) : Type :=
  Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}

/-- The residue class `t = X mod (X ^ p)` in `Polynomial.TruncPolyPrime p`. -/
noncomputable def truncPolyPrimeGen (p : ℕ) : TruncPolyPrime p :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) Polynomial.X

/-- Explicit quotient formula for `Polynomial.truncPolyPrimeGen`. -/
theorem truncPolyPrimeGen_def (p : ℕ) :
    truncPolyPrimeGen p =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) Polynomial.X :=
  (rfl)

private theorem mkQ_compDer_derivative'_eq_zero_of_mem_span (p : ℕ) [Fact p.Prime] :
    ∀ f ∈ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p},
      ((Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}).mkQ.compDer
        Polynomial.derivative') f = 0 := by
  intro f hf
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨g, rfl⟩ := hf
  have hXp : Polynomial.derivative ((Polynomial.X : Polynomial (ZMod p)) ^ p) = 0 := by
    rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero (ZMod p) p, Polynomial.C_0, zero_mul]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})
      (Polynomial.derivative (Polynomial.X ^ p * g)) = 0
  rw [Polynomial.derivative_mul, hXp, zero_mul, zero_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]

/-- The formal derivative `∂ = d/dX` descended to a `ZMod p`-derivation on
`Polynomial.TruncPolyPrime p = (ZMod p)[X] ⧸ Ideal.span {X ^ p}` for a prime `p`. -/
noncomputable def truncPolyPrimeDeriv (p : ℕ) [Fact p.Prime] :
    Derivation (ZMod p) (TruncPolyPrime p) (TruncPolyPrime p) :=
  ((Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}).mkQ.compDer
    Polynomial.derivative').liftQuotient
    (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})
    (mkQ_compDer_derivative'_eq_zero_of_mem_span p)

/-- Evaluating `Polynomial.truncPolyPrimeDeriv p` on the residue class of `f` computes the residue
class of `Polynomial.derivative f`. -/
@[simp, grind =]
theorem truncPolyPrimeDeriv_mk (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) :
    truncPolyPrimeDeriv p
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) f) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})
        (Polynomial.derivative f) := by
  rw [truncPolyPrimeDeriv, Derivation.liftQuotient_mk]
  rfl

/-- For every prime `p`, the truncated polynomial ring `(ZMod p)[X] ⧸ (X ^ p)` is nontrivial. -/
instance instNontrivialTruncPolyPrime (p : ℕ) [Fact p.Prime] :
    Nontrivial (TruncPolyPrime p) := by
  rw [TruncPolyPrime, Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
  intro hunit
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [Polynomial.natDegree_X_pow] at hdeg
  exact (Fact.out : p.Prime).ne_zero hdeg

/-- The descended formal derivative `∂` maps the generator `t = X mod (X ^ p)` to `1`. -/
@[simp, grind =] theorem truncPolyPrimeDeriv_gen (p : ℕ) [Fact p.Prime] :
    truncPolyPrimeDeriv p (truncPolyPrimeGen p) = 1 := by simp [truncPolyPrimeGen_def]

/-- In `(ZMod p)[X] ⧸ (X ^ p)`, the generator `t` satisfies `∂ (∂ t) = 0`. -/
theorem truncPolyPrimeDeriv_apply_deriv_gen (p : ℕ) [Fact p.Prime] :
    truncPolyPrimeDeriv p (truncPolyPrimeDeriv p (truncPolyPrimeGen p)) = 0 := by
  rw [truncPolyPrimeDeriv_gen, Derivation.map_one_eq_zero]

/-- On `(ZMod p)[X] ⧸ (X ^ p)` (`p` prime), the `p`-th iterate of `∂` vanishes identically. -/
theorem iterate_truncPolyPrimeDeriv_eq_zero (p : ℕ) [Fact p.Prime] :
    (truncPolyPrimeDeriv p : TruncPolyPrime p → TruncPolyPrime p)^[p] = 0 := by
  funext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hit : ∀ m (g : Polynomial (ZMod p)),
      (truncPolyPrimeDeriv p : TruncPolyPrime p → TruncPolyPrime p)^[m]
          (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) g) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})
          ((Polynomial.derivative : Polynomial (ZMod p) → Polynomial (ZMod p))^[m] g) := by
    intro m g
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, truncPolyPrimeDeriv_mk, Function.iterate_succ_apply']
  rw [hit, Pi.zero_apply, Polynomial.iterate_derivative_eq_factorial_smul_sum]
  have hp : (p.factorial : Polynomial (ZMod p)) = 0 :=
    (CharP.cast_eq_zero_iff (Polynomial (ZMod p)) p p.factorial).mpr
      (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
  rw [← Nat.cast_smul_eq_nsmul (Polynomial (ZMod p)), hp, zero_smul, map_zero]

/-- Prime-characteristic obstruction to Kleinecke–Shirokov: `∂ t = 1` is a unit in
`Polynomial.TruncPolyPrime p`. -/
theorem isUnit_truncPolyPrimeDeriv_gen (p : ℕ) [Fact p.Prime] :
    IsUnit (truncPolyPrimeDeriv p (truncPolyPrimeGen p)) :=
  truncPolyPrimeDeriv_gen p ▸ isUnit_one

/-- Prime-characteristic obstruction to Kleinecke–Shirokov: although `∂^[p] = 0` and
`∂ (∂ t) = 0`, `∂ t` is not nilpotent in `Polynomial.TruncPolyPrime p`. -/
theorem not_isNilpotent_truncPolyPrimeDeriv_gen (p : ℕ) [Fact p.Prime] :
    ¬ IsNilpotent (truncPolyPrimeDeriv p (truncPolyPrimeGen p)) :=
  truncPolyPrimeDeriv_gen p ▸ not_isNilpotent_one

end PrimeCounterexample

section CharZeroWitness

/-- Non-vacuity witness in characteristic zero: on `Matrix (Fin 3) (Fin 3) ℚ`, the inner
derivation `ad (E_{0,1})` satisfies `ad^3 = 0` and maps `y = E_{1,2}` twice to `0` while sending `y`
to the nonzero nilpotent matrix `E_{0,2}`. -/
theorem exists_nontrivial_kleinecke_shirokov_matrix_rat :
    ∃ (δ : Matrix (Fin 3) (Fin 3) ℚ →+ Matrix (Fin 3) (Fin 3) ℚ)
      (y : Matrix (Fin 3) (Fin 3) ℚ),
      (∀ a b, δ (a * b) = δ a * b + a * δ b) ∧
      (δ : Matrix (Fin 3) (Fin 3) ℚ → Matrix (Fin 3) (Fin 3) ℚ)^[3] = 0 ∧
      δ (δ y) = 0 ∧ δ y ≠ 0 ∧ IsNilpotent (δ y) := by
  let x : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 0 1 1
  let y : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 1 2 1
  let δ : Matrix (Fin 3) (Fin 3) ℚ →+ Matrix (Fin 3) (Fin 3) ℚ :=
    { toFun := fun w ↦ x * w - w * x, map_zero' := by simp,
      map_add' := fun a b ↦ by simp only [mul_add, add_mul]; abel }
  have hLeib : ∀ a b, δ (a * b) = δ a * b + a * δ b := fun a b ↦ by
    change x * (a * b) - a * b * x = (x * a - a * x) * b + a * (x * b - b * x)
    noncomm_ring
  have hx2 : x * x = 0 := by simp [x]
  have hit3 : (δ : Matrix (Fin 3) (Fin 3) ℚ → Matrix (Fin 3) (Fin 3) ℚ)^[3] = 0 := by
    funext w
    change x * (x * (x * w - w * x) - (x * w - w * x) * x) -
        (x * (x * w - w * x) - (x * w - w * x) * x) * x = 0
    have hcalc : x * (x * (x * w - w * x) - (x * w - w * x) * x) -
        (x * (x * w - w * x) - (x * w - w * x) * x) * x =
        (x * x) * x * w - 3 • ((x * x) * w * x) + 3 • (x * w * (x * x)) -
          w * x * (x * x) := by noncomm_ring
    simp [hcalc, hx2]
  have hδy : δ y = Matrix.single 0 2 1 := by change x * y - y * x = _; simp [x, y]
  have hδ2y : δ (δ y) = 0 := by rw [hδy]; change x * _ - _ * x = 0; simp [x]
  have hne : δ y ≠ 0 := by rw [hδy]; intro h; have h02 := congrFun (congrFun h 0) 2; simp at h02
  exact ⟨δ, y, hLeib, hit3, hδ2y, hne,
    AddMonoidHom.isNilpotent_apply_of_iterate_eq_zero_of_module_rat δ hLeib hδ2y hit3⟩

end CharZeroWitness

end Polynomial

/-! ### Exact general quartic group commutator of square-zero unipotent units -/

namespace Units

open scoped commutatorElement

/-- **Exact quartic group commutator of square-zero unipotent units**: in any unital associative
ring `S`, if `u = 1 + a` and `v = 1 + b` in `Sˣ` satisfy `a * a = 0` and `b * b = 0` (with no
triple-product vanishing assumption), then
`u * v * u⁻¹ * v⁻¹ = 1 + ⁅a, b⁆ - a * b * a + b * a * b + a * b * a * b`. -/
theorem val_commutatorElement_eq_one_add_lie_sub_add_add {S : Type*} [Ring S] (u v : Sˣ)
    {a b : S} (hu : (u : S) = 1 + a) (hv : (v : S) = 1 + b) (ha : a * a = 0) (hb : b * b = 0) :
    (↑⁅u, v⁆ : S) = 1 + ⁅a, b⁆ - a * b * a + b * a * b + a * b * a * b := by
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_inv_eq_one_sub u a hu ha, Units.val_inv_eq_one_sub v b hv hb, hu, hv, Ring.lie_def]
  calc
    (1 + a) * (1 + b) * (1 - a) * (1 - b)
        = 1 + (a * b - b * a) - a * a - b * b - a * (b * b) + (a * a) * b
            - a * b * a + b * a * b + a * b * a * b := by noncomm_ring
    _ = 1 + (a * b - b * a) - a * b * a + b * a * b + a * b * a * b := by
          rw [ha, hb, mul_zero, zero_mul]
          abel

end Units

/-! ### Lambe–Stasheff square-zero homotopy normalization and Kleinfeld's identity -/

namespace Ring

section Homotopy

variable {A : Type*} [Ring A]

/-- **Lambe–Stasheff homotopy normalization**: for ring elements `d, h : A`, the normalized
contracting homotopy `h * d * h` upgrades a homotopy for a square-zero differential `d` to a
square-zero generalized inverse without altering `d * h + h * d`. -/
def normalizeHomotopy (d h : A) : A := h * d * h

/-- Explicit formula `Ring.normalizeHomotopy d h = h * d * h`. -/
theorem normalizeHomotopy_def (d h : A) : normalizeHomotopy d h = h * d * h := (rfl)

/-- Normalizing against the zero differential yields `0`. -/
@[simp, grind =] theorem normalizeHomotopy_zero_left (h : A) : normalizeHomotopy 0 h = 0 := by
  simp [normalizeHomotopy]

/-- Normalizing the zero homotopy yields `0`. -/
@[simp, grind =] theorem normalizeHomotopy_zero_right (d : A) : normalizeHomotopy d 0 = 0 := by
  simp [normalizeHomotopy]

/-- Normalizing the unit homotopy `1` returns the differential `d`. -/
@[simp, grind =] theorem normalizeHomotopy_one_right (d : A) : normalizeHomotopy d 1 = d := by
  simp [normalizeHomotopy]

/-- If `d * d = 0`, `d * h + h * d = 1 - e`, and `d * e = 0`, then `d * h * d = d`. -/
theorem mul_homotopy_mul_eq_self {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) :
    d * h * d = d := by
  have h1 := congrArg (d * ·) hdh
  simpa only [mul_add, ← mul_assoc, hd, zero_mul, zero_add, mul_sub, mul_one, hde,
    sub_zero] using h1

/-- Normalization preserves the homotopy relation:
`d * normalizeHomotopy d h + normalizeHomotopy d h * d = 1 - e`. -/
theorem mul_normalizeHomotopy_add_normalizeHomotopy_mul {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) :
    d * normalizeHomotopy d h + normalizeHomotopy d h * d = 1 - e := by
  have hdhd := mul_homotopy_mul_eq_self hd hdh hde
  rw [normalizeHomotopy_def]
  calc
    d * (h * d * h) + h * d * h * d
        = (d * h * d) * h + h * (d * h * d) := by noncomm_ring
    _ = d * h + h * d := by rw [hdhd]
    _ = 1 - e := hdh

/-- Under `d * d = 0`, `d * h + h * d = 1 - e`, `d * e = 0`, and `h * e = 0`, the normalized
homotopy `Ring.normalizeHomotopy d h` is square-zero. -/
theorem normalizeHomotopy_mul_self {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) (hhe : h * e = 0) :
    normalizeHomotopy d h * normalizeHomotopy d h = 0 := by
  have hdhd := mul_homotopy_mul_eq_self hd hdh hde
  have hdhhd : (d * h) * (h * d) = 0 := by
    have hhd : h * d = 1 - e - d * h := eq_sub_of_add_eq' hdh
    calc
      (d * h) * (h * d) = d * h * (1 - e - d * h) := by rw [hhd]
      _ = d * h - d * (h * e) - (d * h * d) * h := by noncomm_ring
      _ = 0 := by rw [hhe, mul_zero, hdhd, sub_zero, sub_self]
  rw [normalizeHomotopy_def]
  calc
    (h * d * h) * (h * d * h) = h * ((d * h) * (h * d)) * h := by noncomm_ring
    _ = 0 := by rw [hdhhd, mul_zero, zero_mul]

/-- Right annihilation `h * e = 0` passes to `Ring.normalizeHomotopy d h * e = 0`. -/
theorem normalizeHomotopy_mul_eq_zero {d h e : A} (hhe : h * e = 0) :
    normalizeHomotopy d h * e = 0 := by
  rw [normalizeHomotopy_def, mul_assoc, hhe, mul_zero]

/-- First generalized-inverse identity: `d * normalizeHomotopy d h * d = d`. -/
theorem mul_normalizeHomotopy_mul_eq_self {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) :
    d * normalizeHomotopy d h * d = d := by
  have hdhd := mul_homotopy_mul_eq_self hd hdh hde
  rw [normalizeHomotopy_def]
  calc
    d * (h * d * h) * d = (d * h * d) * h * d := by noncomm_ring
    _ = d := by rw [hdhd, hdhd]

/-- Second generalized-inverse identity:
`normalizeHomotopy d h * d * normalizeHomotopy d h = normalizeHomotopy d h`. -/
theorem normalizeHomotopy_mul_mul_normalizeHomotopy {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) :
    normalizeHomotopy d h * d * normalizeHomotopy d h = normalizeHomotopy d h := by
  have hdhd := mul_homotopy_mul_eq_self hd hdh hde
  rw [normalizeHomotopy_def]
  calc
    (h * d * h) * d * (h * d * h) = h * ((d * h * d) * h * d) * h := by noncomm_ring
    _ = h * d * h := by rw [hdhd, hdhd]

/-- Under `d * h + h * d = 1 - e`, `d * e = 0`, and `h * e = 0`, `1 - e` is idempotent. -/
theorem isIdempotentElem_one_sub_of_homotopy {d h e : A}
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) (hhe : h * e = 0) :
    IsIdempotentElem (1 - e) := by
  have h1 : (1 - e) * e = 0 := by
    rw [← hdh, add_mul, mul_assoc, hhe, mul_zero, zero_add, mul_assoc, hde, mul_zero]
  exact (isIdempotentElem_iff_one_sub_mul_self.mpr h1).one_sub

/-- Under `d * h + h * d = 1 - e`, `d * e = 0`, and `h * e = 0`, `e` is idempotent. -/
theorem isIdempotentElem_of_homotopy {d h e : A}
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) (hhe : h * e = 0) :
    IsIdempotentElem e :=
  IsIdempotentElem.one_sub_iff.mp (isIdempotentElem_one_sub_of_homotopy hdh hde hhe)

/-- Dual left-annihilation idempotence: if `d * d = 0`, `d * h + h * d = 1 - e`, `d * e = 0`, and
`e * h = 0`, then `1 - e` is idempotent. -/
theorem isIdempotentElem_one_sub_of_homotopy_of_mul_eq_zero {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) (heh : e * h = 0) :
    IsIdempotentElem (1 - e) := by
  have hed : e * d = 0 := (TauCeti.commute_of_sq_zero_of_homotopy hd hdh).symm.eq.trans hde
  have he1 : e * (1 - e) = 0 := by
    rw [← hdh, mul_add, ← mul_assoc, hed, zero_mul, zero_add, ← mul_assoc, heh, zero_mul]
  exact (isIdempotentElem_iff_mul_one_sub_self.mpr he1).one_sub

/-- Dual left-annihilation idempotence of `e`: if `d * d = 0`, `d * h + h * d = 1 - e`,
`d * e = 0`, and `e * h = 0`, then `e` is idempotent. -/
theorem isIdempotentElem_of_homotopy_of_mul_eq_zero {d h e : A} (hd : d * d = 0)
    (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) (heh : e * h = 0) :
    IsIdempotentElem e :=
  IsIdempotentElem.one_sub_iff.mp
    (isIdempotentElem_one_sub_of_homotopy_of_mul_eq_zero hd hdh hde heh)

/-- Square-zero homotopy idempotence: if `d * d = 0`, `h * h = 0`, `d * h + h * d = 1 - e`, and
`d * e = 0` (without assuming `h * e = 0` or `e * h = 0`), then `1 - e` is idempotent. -/
theorem isIdempotentElem_one_sub_of_homotopy_of_sq_eq_zero {d h e : A} (hd : d * d = 0)
    (hh : h * h = 0) (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) :
    IsIdempotentElem (1 - e) := by
  have hdhd := mul_homotopy_mul_eq_self hd hdh hde
  rw [IsIdempotentElem, ← hdh]
  calc
    (d * h + h * d) * (d * h + h * d)
        = (d * h * d) * h + d * (h * h) * d + h * (d * d) * h + h * (d * h * d) := by
          noncomm_ring
    _ = d * h + h * d := by
          rw [hdhd, hh, hd, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, add_zero]

/-- Square-zero homotopy idempotence of `e`: if `d * d = 0`, `h * h = 0`,
`d * h + h * d = 1 - e`, and `d * e = 0`, then `e` is idempotent. -/
theorem isIdempotentElem_of_homotopy_of_sq_eq_zero {d h e : A} (hd : d * d = 0)
    (hh : h * h = 0) (hdh : d * h + h * d = 1 - e) (hde : d * e = 0) :
    IsIdempotentElem e :=
  IsIdempotentElem.one_sub_iff.mp
    (isIdempotentElem_one_sub_of_homotopy_of_sq_eq_zero hd hh hdh hde)

end Homotopy

end Ring

section AssociatorAndKleinfeld

/-- **Bundled `R`-trilinear associator** `(a, b, c) ↦ (a * b) * c - a * (b * c)` on a possibly
non-unital, non-associative `R`-algebra `B` over a commutative semiring `R`. -/
def LinearMap.associator (R B : Type*) [CommSemiring R] [NonUnitalNonAssocRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] :
    B →ₗ[R] B →ₗ[R] B →ₗ[R] B where
  toFun a :=
    { toFun b :=
        { toFun c := _root_.associator a b c
          map_add' := TauCeti.associator_add_right a b
          map_smul' r c := TauCeti.associator_smul_right r a b c }
      map_add' b b' := LinearMap.ext fun c ↦ TauCeti.associator_add_middle a b b' c
      map_smul' r b := LinearMap.ext fun c ↦ TauCeti.associator_smul_middle r a b c }
  map_add' a a' := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦
    TauCeti.associator_add_left a a' b c
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦
    TauCeti.associator_smul_left r a b c

/-- Underlying ternary function of `LinearMap.associator`. -/
theorem LinearMap.associator_def (R B : Type*) [CommSemiring R] [NonUnitalNonAssocRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (a b c : B) :
    LinearMap.associator R B a b c = (a * b) * c - a * (b * c) := (rfl)

/-- Evaluating `LinearMap.associator R B` on `a, b, c` returns `_root_.associator a b c`. -/
@[simp, grind =] theorem LinearMap.associator_apply (R B : Type*) [CommSemiring R]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (a b c : B) :
    LinearMap.associator R B a b c = _root_.associator a b c := (rfl)

/-- **Kleinfeld's commutator–associator identity**: in any non-unital, non-associative ring `B`,
the failure of `w ↦ w * z - z * w` to act as a derivation on `x * y` equals
`associator x y z - associator x z y + associator z x y`. -/
theorem associator_kleinfeld {B : Type*} [NonUnitalNonAssocRing B] (x y z : B) :
    (x * y) * z - z * (x * y) - x * (y * z - z * y) - (x * z - z * x) * y =
      _root_.associator x y z - _root_.associator x z y + _root_.associator z x y := by
  simp only [associator_apply, mul_sub, sub_mul]
  abel

/-- Bracket form of Kleinfeld's identity in a unital non-associative ring:
`⁅x * y, z⁆ - x * ⁅y, z⁆ - ⁅x, z⁆ * y = associator x y z - associator x z y + associator z x y`. -/
theorem commutator_mul_sub_kleinfeld {B : Type*} [NonAssocRing B] (x y z : B) :
    ⁅x * y, z⁆ - x * ⁅y, z⁆ - ⁅x, z⁆ * y =
      _root_.associator x y z - _root_.associator x z y + _root_.associator z x y := by
  simpa only [Ring.lie_def] using associator_kleinfeld x y z

end AssociatorAndKleinfeld

/-! ### Peak-to-valley ladder conversion, star duality, and sharp star-quiver vanishing -/

namespace TauCeti

section LadderPeak

/-- The **peak word** `d (M - s) ⋯ d (M - 1) · u (M - 1) ⋯ u (M - r)` on a ladder, read from right
to left in operator composition order: starting from rung `M - r`, it climbs `r` rungs to the peak
rung `M` (when `r ≤ M`) and then descends `s` rungs to rung `M - s` (when `s ≤ M`). -/
def ladderPeak {A : Type*} [Monoid A] (u d : ℕ → A) (M r s : ℕ) : A :=
  ladderValley u d (M - s) s 0 * ladderValley u d (M - r) 0 r

/-- Explicit decomposition of `TauCeti.ladderPeak` as a pure descent after a pure climb. -/
theorem ladderPeak_def {A : Type*} [Monoid A] (u d : ℕ → A) (M r s : ℕ) :
    ladderPeak u d M r s = ladderValley u d (M - s) s 0 * ladderValley u d (M - r) 0 r := (rfl)

/-- The empty peak word with zero climb and zero descent equals `1`. -/
@[grind =] theorem ladderPeak_zero_zero {A : Type*} [Monoid A] (u d : ℕ → A) (M : ℕ) :
    ladderPeak u d M 0 0 = 1 := by simp [ladderPeak]

/-- A peak word with zero descent reduces to a pure climb `ladderValley u d (M - r) 0 r`. -/
@[simp, grind =] theorem ladderPeak_zero_right {A : Type*} [Monoid A] (u d : ℕ → A) (M r : ℕ) :
    ladderPeak u d M r 0 = ladderValley u d (M - r) 0 r := by simp [ladderPeak]

/-- A peak word with zero climb reduces to a pure descent `ladderValley u d (M - s) s 0`. -/
@[simp, grind =] theorem ladderPeak_zero_left {A : Type*} [Monoid A] (u d : ℕ → A) (M s : ℕ) :
    ladderPeak u d M 0 s = ladderValley u d (M - s) s 0 := by simp [ladderPeak]

/-- If the turn `u 0 * d 0` at rung `0` vanishes, then every valley word touching rung `0` with at
least one descent and at least one climb vanishes at its midpoint. -/
theorem ladderValley_zero_succ_succ_eq_zero {A : Type*} [Semiring A] {u d : ℕ → A}
    (hud₀ : u 0 * d 0 = 0) (s r : ℕ) :
    ladderValley u d 0 (s + 1) (r + 1) = 0 := by
  have h1 : ladderValley u d 0 0 (r + 1) = ladderValley u d 1 0 r * u 0 :=
    (ladderValley_succ_zero_mul_u u d 0 r).symm
  have h2 : ladderValley u d 0 (s + 1) 0 = d 0 * ladderValley u d 1 s 0 :=
    (d_mul_ladderValley_succ_zero u d 0 s).symm
  rw [← ladderValley_zero_mul_ladderValley, h1, h2, mul_assoc, ← mul_assoc (u 0), hud₀,
    zero_mul, mul_zero]

/-- Under `d 0 * u 0 = 0` and the preprojective ladder relation
`d (w + 1) * u (w + 1) + u w * d w = 0`, descending from rung `r + 1` after a valley word touching
rung `0` vanishes (`d r * ladderValley u d 0 s (r + 1) = 0`). -/
theorem d_mul_ladderValley_zero_succ_eq_zero {A : Type*} [Ring A] {u d : ℕ → A}
    (hud₀ : d 0 * u 0 = 0) (hud : ∀ w, d (w + 1) * u (w + 1) + u w * d w = 0) (s r : ℕ) :
    d r * ladderValley u d 0 s (r + 1) = 0 :=
  d_mul_ladderValley_zero_eq_zero hud₀ hud s r

/-- **Peak-to-valley conversion**: under `d (w + 1) * u (w + 1) + u w * d w = 0`, whenever
`r + s ≤ M`, the peak word at `M` converts to the valley word at `M - (r + s)` with exact crossing
sign `(-1) ^ (r * s)`. -/
theorem ladderPeak_eq_neg_one_pow_mul_ladderValley {A : Type*} [Ring A] {u d : ℕ → A}
    (hud : ∀ w, d (w + 1) * u (w + 1) + u w * d w = 0) {M r s : ℕ} (hrs : r + s ≤ M) :
    ladderPeak u d M r s = (-1 : A) ^ (r * s) * ladderValley u d (M - (r + s)) s r := by
  rw [ladderPeak_def, ladderValley_mul_ladderValley hud (by omega) (by omega),
    Nat.sub_sub M r s, zero_add, add_zero, Nat.mul_comm s r]

/-- **Peak vanishing below `r + s`**: under `d 0 * u 0 = 0` and
`d (w + 1) * u (w + 1) + u w * d w = 0`, if `r ≤ M`, `s ≤ M`, and `M < r + s`, then the formal
valley bottom would be negative and `ladderPeak u d M r s = 0`. -/
theorem ladderPeak_eq_zero_of_lt_add {A : Type*} [Ring A] {u d : ℕ → A}
    (hud₀ : d 0 * u 0 = 0) (hud : ∀ w, d (w + 1) * u (w + 1) + u w * d w = 0)
    {M r s : ℕ} (hr : r ≤ M) (hs : s ≤ M) (hM : M < r + s) :
    ladderPeak u d M r s = 0 := by
  rw [ladderPeak_def, ladderValley_mul_ladderValley_eq_zero hud₀ hud (by omega) (by omega)]

/-- **Star duality for valley words**: in any monoid with an anti-multiplicative involution
`[StarMul A]`, starring `ladderValley u d m s r` interchanges `u` and `d` (composed with `star`)
and swaps `s` and `r`. -/
@[simp, grind =]
theorem star_ladderValley {A : Type*} [Monoid A] [StarMul A] (u d : ℕ → A) (m s r : ℕ) :
    star (ladderValley u d m s r) = ladderValley (star ∘ d) (star ∘ u) m r s := by
  induction r with
  | zero =>
    induction s with
    | zero => simp
    | succ s ihs =>
      rw [← ladderValley_mul_d, star_mul, ihs, ← Function.comp_apply (f := star),
        u_mul_ladderValley]
  | succ r ihr =>
    rw [← u_mul_ladderValley, star_mul, ihr, ← Function.comp_apply (f := star),
      ladderValley_mul_d]

/-- **Star duality for peak words**: starring `ladderPeak u d M r s` swaps `(u, r)` and `(d, s)`. -/
@[simp, grind =] theorem star_ladderPeak {A : Type*} [Monoid A] [StarMul A] (u d : ℕ → A)
    (M r s : ℕ) : star (ladderPeak u d M r s) = ladderPeak (star ∘ d) (star ∘ u) M s r := by
  rw [ladderPeak_def, star_mul, star_ladderValley, star_ladderValley, ladderPeak_def]

end LadderPeak

section StarQuiverSharpness

/-- **One-arm star-quiver vanishing**: in a non-unital semiring `A`, if `Fintype.card L ≤ 1` and
`∑ a, u a * d a = 0`, then `u a * d a = 0` for every `a : L`. -/
theorem mul_eq_zero_of_card_le_one {A L : Type*} [NonUnitalSemiring A] [Fintype L]
    (hL : Fintype.card L ≤ 1) (u d : L → A) (hsum : ∑ a, u a * d a = 0) (a : L) :
    u a * d a = 0 := by
  have hsub : Subsingleton L := Fintype.card_le_one_iff_subsingleton.mp hL
  refine (Fintype.sum_eq_single a fun b hb ↦ ?_).symm.trans hsum
  exact absurd (Subsingleton.elim b a) hb

/-- **Two-arm star-quiver vanishing**: in a non-unital associative ring `A`, if
`Fintype.card L ≤ 2`, `u a * d a * u a = 0` for all `a`, and `∑ a, u a * d a = 0`, then every
length-`3` word `u a * d a * u b` vanishes. -/
theorem mul_mul_eq_zero_of_card_le_two {A L : Type*} [NonUnitalRing A] [Fintype L]
    (hL : Fintype.card L ≤ 2) (u d : L → A) (hudu : ∀ a, u a * d a * u a = 0)
    (hsum : ∑ a, u a * d a = 0) (a b : L) :
    u a * d a * u b = 0 := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · exact hudu a
  · have hpair : ∑ l, u l * d l = u a * d a + u b * d b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      refine Finset.sum_eq_single b (fun c hc hcb ↦ ?_)
        (fun hb' ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb')
      have hca : c ≠ a := Finset.ne_of_mem_erase hc
      have hcard := Finset.card_le_univ ({a, b, c} : Finset L)
      grind
    rw [eq_neg_of_add_eq_zero_left (hpair.symm.trans hsum), neg_mul, hudu b, neg_zero]

/-- Upward `6 × 6` integer matrix arms on `Fin 3` witnessing sharpness of two-arm vs. three-arm
star-quiver vanishing (`(u 0 * d 0) * (u 1 * d 1) ≠ 0`). -/
def threeArmSharpU : Fin 3 → Matrix (Fin 6) (Fin 6) ℤ
  | 0 => Matrix.single 0 4 1 - Matrix.single 2 5 1
  | 1 => Matrix.single 1 4 1 + Matrix.single 0 5 1
  | 2 => Matrix.single 0 4 1 + Matrix.single 1 5 1 - Matrix.single 2 5 1

/-- Downward `6 × 6` integer matrix arms on `Fin 3` paired with `TauCeti.threeArmSharpU`. -/
def threeArmSharpD : Fin 3 → Matrix (Fin 6) (Fin 6) ℤ
  | 0 => Matrix.single 4 1 1 + Matrix.single 5 3 1
  | 1 => Matrix.single 4 3 1 + Matrix.single 5 2 1
  | 2 => -Matrix.single 4 1 1 - Matrix.single 4 2 1 - Matrix.single 5 3 1

/-- Explicit matrix formula for `TauCeti.threeArmSharpU 0`. -/
@[simp, grind =] theorem threeArmSharpU_zero :
    threeArmSharpU 0 = Matrix.single 0 4 1 - Matrix.single 2 5 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.threeArmSharpU 1`. -/
@[simp, grind =] theorem threeArmSharpU_one :
    threeArmSharpU 1 = Matrix.single 1 4 1 + Matrix.single 0 5 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.threeArmSharpU 2`. -/
@[simp, grind =] theorem threeArmSharpU_two :
    threeArmSharpU 2 = Matrix.single 0 4 1 + Matrix.single 1 5 1 - Matrix.single 2 5 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.threeArmSharpD 0`. -/
@[simp, grind =] theorem threeArmSharpD_zero :
    threeArmSharpD 0 = Matrix.single 4 1 1 + Matrix.single 5 3 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.threeArmSharpD 1`. -/
@[simp, grind =] theorem threeArmSharpD_one :
    threeArmSharpD 1 = Matrix.single 4 3 1 + Matrix.single 5 2 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.threeArmSharpD 2`. -/
@[simp, grind =] theorem threeArmSharpD_two :
    threeArmSharpD 2 = -Matrix.single 4 1 1 - Matrix.single 4 2 1 - Matrix.single 5 3 1 := (rfl)

private theorem single_mul_single_fin6 {i j k l : Fin 6} (hjk : j ≠ k) (c d : ℤ) :
    (Matrix.single i j c : Matrix (Fin 6) (Fin 6) ℤ) * Matrix.single k l d = 0 :=
  Matrix.single_mul_single_of_ne c i j k hjk d

/-- Every arm of the `3`-arm `6 × 6` witness satisfies `d a * u a = 0`. -/
theorem threeArmSharp_d_mul_u (a : Fin 3) : threeArmSharpD a * threeArmSharpU a = 0 := by
  fin_cases a <;> simp [sub_eq_add_neg, mul_add, add_mul]

/-- Every arm of the `3`-arm `6 × 6` witness satisfies `u a * d a * u a = 0`. -/
theorem threeArmSharp_u_mul_d_mul_u (a : Fin 3) :
    threeArmSharpU a * threeArmSharpD a * threeArmSharpU a = 0 := by
  rw [mul_assoc, threeArmSharp_d_mul_u, mul_zero]

/-- Every arm of the `3`-arm `6 × 6` witness satisfies `d a * u a * d a = 0`. -/
theorem threeArmSharp_d_mul_u_mul_d (a : Fin 3) :
    threeArmSharpD a * threeArmSharpU a * threeArmSharpD a = 0 := by
  rw [threeArmSharp_d_mul_u, zero_mul]

private theorem threeArmSharp_u_mul_d_zero :
    threeArmSharpU 0 * threeArmSharpD 0 = Matrix.single 0 1 1 - Matrix.single 2 3 1 := by
  simp [sub_eq_add_neg, mul_add, add_mul]

private theorem threeArmSharp_u_mul_d_one :
    threeArmSharpU 1 * threeArmSharpD 1 = Matrix.single 1 3 1 + Matrix.single 0 2 1 := by
  simp [mul_add, add_mul]

private theorem threeArmSharp_u_mul_d_two :
    threeArmSharpU 2 * threeArmSharpD 2 =
      -Matrix.single 0 1 1 - Matrix.single 0 2 1 - Matrix.single 1 3 1 +
        Matrix.single 2 3 1 := by
  simp only [threeArmSharpU_two, threeArmSharpD_two, sub_eq_add_neg, add_mul, mul_add,
    neg_mul, mul_neg]
  simp only [Matrix.single_mul_single_same, mul_one,
    single_mul_single_fin6 (by decide : (4 : Fin 6) ≠ 5),
    single_mul_single_fin6 (by decide : (5 : Fin 6) ≠ 4), neg_zero, add_zero, zero_add]
  abel

/-- The `3`-arm `6 × 6` witness satisfies the star-quiver relation `∑ a, u a * d a = 0`. -/
theorem threeArmSharp_sum_u_mul_d :
    ∑ a : Fin 3, threeArmSharpU a * threeArmSharpD a = 0 := by
  rw [Fin.sum_univ_three, threeArmSharp_u_mul_d_zero, threeArmSharp_u_mul_d_one,
    threeArmSharp_u_mul_d_two]
  abel

/-- Sharpness at `|L| = 3`: although all length-`5` words `(u a * d a) * (u b * d b) * u c` vanish
by `TauCeti.mul_mul_eq_zero_of_card_le_three`, the length-`4` product
`(u 0 * d 0) * (u 1 * d 1) = E_{0,3}` is nonzero. -/
theorem threeArmSharp_mul_ne_zero :
    (threeArmSharpU 0 * threeArmSharpD 0) * (threeArmSharpU 1 * threeArmSharpD 1) ≠ 0 := by
  have hprod : (threeArmSharpU 0 * threeArmSharpD 0) * (threeArmSharpU 1 * threeArmSharpD 1) =
      Matrix.single 0 3 1 := by
    rw [threeArmSharp_u_mul_d_zero, threeArmSharp_u_mul_d_one]
    simp [sub_eq_add_neg, add_mul, mul_add]
  rw [hprod]
  intro h
  have h03 := congrFun (congrFun h 0) 3
  simp at h03

/-- Upward `3 × 3` integer matrix arms on `Fin 4` witnessing unbounded non-vanishing alternating
words at `|L| = 4`. -/
def fourArmSharpU : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.single 0 2 1
  | 1 => Matrix.single 1 2 1
  | 2 => Matrix.single 0 2 1
  | 3 => Matrix.single 1 2 1

/-- Downward `3 × 3` integer matrix arms on `Fin 4` paired with `TauCeti.fourArmSharpU`. -/
def fourArmSharpD : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.single 2 1 1
  | 1 => Matrix.single 2 0 1
  | 2 => -Matrix.single 2 1 1
  | 3 => -Matrix.single 2 0 1

/-- Explicit matrix formula for `TauCeti.fourArmSharpU 0`. -/
@[simp, grind =] theorem fourArmSharpU_zero : fourArmSharpU 0 = Matrix.single 0 2 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpU 1`. -/
@[simp, grind =] theorem fourArmSharpU_one : fourArmSharpU 1 = Matrix.single 1 2 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpU 2`. -/
@[simp, grind =] theorem fourArmSharpU_two : fourArmSharpU 2 = Matrix.single 0 2 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpU 3`. -/
@[simp, grind =] theorem fourArmSharpU_three : fourArmSharpU 3 = Matrix.single 1 2 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpD 0`. -/
@[simp, grind =] theorem fourArmSharpD_zero : fourArmSharpD 0 = Matrix.single 2 1 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpD 1`. -/
@[simp, grind =] theorem fourArmSharpD_one : fourArmSharpD 1 = Matrix.single 2 0 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpD 2`. -/
@[simp, grind =] theorem fourArmSharpD_two : fourArmSharpD 2 = -Matrix.single 2 1 1 := (rfl)

/-- Explicit matrix formula for `TauCeti.fourArmSharpD 3`. -/
@[simp, grind =] theorem fourArmSharpD_three : fourArmSharpD 3 = -Matrix.single 2 0 1 := (rfl)

/-- Every arm of the `4`-arm `3 × 3` witness satisfies `d a * u a = 0`. -/
theorem fourArmSharp_d_mul_u (a : Fin 4) : fourArmSharpD a * fourArmSharpU a = 0 := by
  fin_cases a <;> simp

/-- Every arm of the `4`-arm `3 × 3` witness satisfies `u a * d a * u a = 0`. -/
theorem fourArmSharp_u_mul_d_mul_u (a : Fin 4) :
    fourArmSharpU a * fourArmSharpD a * fourArmSharpU a = 0 := by
  rw [mul_assoc, fourArmSharp_d_mul_u, mul_zero]

/-- Every arm of the `4`-arm `3 × 3` witness satisfies `d a * u a * d a = 0`. -/
theorem fourArmSharp_d_mul_u_mul_d (a : Fin 4) :
    fourArmSharpD a * fourArmSharpU a * fourArmSharpD a = 0 := by
  rw [fourArmSharp_d_mul_u, zero_mul]

/-- The `4`-arm `3 × 3` witness satisfies the star-quiver relation `∑ a, u a * d a = 0`. -/
theorem fourArmSharp_sum_u_mul_d :
    ∑ a : Fin 4, fourArmSharpU a * fourArmSharpD a = 0 := by
  rw [Fin.sum_univ_four]
  simp only [fourArmSharpU_zero, fourArmSharpD_zero, fourArmSharpU_one, fourArmSharpD_one,
    fourArmSharpU_two, fourArmSharpD_two, fourArmSharpU_three, fourArmSharpD_three,
    mul_neg, Matrix.single_mul_single_same, mul_one]
  abel

private theorem fourArmSharp_base_eq :
    fourArmSharpU 0 * fourArmSharpD 0 * (fourArmSharpU 1 * fourArmSharpD 1) =
      Matrix.single 0 0 1 := by simp

private theorem fourArmSharp_pow_eq {k : ℕ} (hk : 1 ≤ k) :
    (fourArmSharpU 0 * fourArmSharpD 0 * (fourArmSharpU 1 * fourArmSharpD 1)) ^ k =
      Matrix.single 0 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rw [add_zero, pow_one]; exact fourArmSharp_base_eq
  | succ m ih =>
    rw [Nat.add_succ, pow_succ, ih, fourArmSharp_base_eq,
      Matrix.single_mul_single_same, mul_one]

/-- Sharpness at `|L| = 4` (`\widetilde{D}_4` threshold): for every `k ≥ 1`, the alternating arm
word `(u 0 * d 0 * (u 1 * d 1)) ^ k * u 0 = E_{0,2}` is nonzero, so `TauCeti`'s three-arm
vanishing theorem fails at four arms for arbitrarily long words. -/
theorem fourArmSharp_pow_mul_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (fourArmSharpU 0 * fourArmSharpD 0 * (fourArmSharpU 1 * fourArmSharpD 1)) ^ k *
      fourArmSharpU 0 ≠ 0 := by
  rw [fourArmSharp_pow_eq hk]
  have hprod : (Matrix.single 0 0 1 : Matrix (Fin 3) (Fin 3) ℤ) * fourArmSharpU 0 =
      Matrix.single 0 2 1 := by simp
  rw [hprod]
  intro h
  have h02 := congrFun (congrFun h 0) 2
  simp at h02

end StarQuiverSharpness

end TauCeti
