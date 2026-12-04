module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Lie.Derivation.Basic

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Lie.AdjointAction.Frobenius
import TauCeti.RingTheory.Derivation.Basic

/-!
# Restricted `p`-th Power Derivations, Logarithmic Shifts, and Frobenius Annihilation

In exponential characteristic `p`, every intermediate binomial coefficient `(p ^ n).choose k`
(`0 < k < p ^ n`) vanishes. Following Jacobson and Cartier, this module establishes three
foundational principles of positive-characteristic differential algebra across non-associative
algebras (`TauCeti.derivationLieAlgebra`) and commutative algebras (`Derivation`):

1. **Closure of derivations under `p ^ n`-th powers and restricted Lie adjoint law**:
   - In any (not necessarily associative, commutative, or unital) algebra `A` over a commutative
     ring `R`, powers of `D ∈ TauCeti.derivationLieAlgebra R A` satisfy the non-associative
     iterated Leibniz rule (`TauCeti.derivationLieAlgebra.pow_apply_mul`), so `D ^ p ^ n` remains
     a derivation when `[ExpChar R p]` (`TauCeti.pow_expChar_pow_mem_derivationLieAlgebra`).
   - For any commutative `R`-algebra `A` of exponential characteristic `p` over a commutative
     semiring `R`, the `p ^ n`-th iterate of `D : Derivation R A A` is a bundled `R`-derivation
     `D.powExpCharPow p n` (`D.powExpChar p` at `n = 1`), satisfying the restricted Lie adjoint
     law `LieAlgebra.ad R (Derivation R A A) (D.powExpCharPow p n) =
     (LieAlgebra.ad R (Derivation R A A) D) ^ p ^ n` (`Derivation.ad_powExpCharPow`) and
     intertwining with `TauCeti.derivationEquivDerivationLieAlgebra`.
2. **Shifted derivation power identity and Cartier's logarithmic shift formula**:
   - In `Module.End R A`, shifting `D : Derivation R A A` by left multiplication
     `LinearMap.mulLeft R b` satisfies `((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n =
     (D.powExpCharPow p n : Module.End R A) +
     LinearMap.mulLeft R ((((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n) 1)`
     (`Derivation.toLinearMap_add_mulLeft_pow_expChar_pow`).
   - Conjugating `D ^ m` by a unit `u : Aˣ` yields `(D + LinearMap.mulLeft R (↑u⁻¹ * D u)) ^ m`
     (`Derivation.mulLeft_inv_comp_pow_comp_mulLeft`), evaluating at `1` to
     `↑u⁻¹ * D.powExpCharPow p n u` (`Derivation.add_mulLeft_logDeriv_pow_expChar_pow_one`).
3. **Frobenius annihilation, perfect vanishing, and polynomial witnesses**:
   - Every `D : Derivation R A M` vanishes on `a ^ p ^ n` when `1 < p ^ n`
     (`Derivation.map_pow_expChar_pow_eq_zero`), is `A ^ (p ^ n)`-linear on products
     (`Derivation.map_pow_expChar_pow_mul`), and vanishes identically when `A` is perfect with
     `1 < p` (`Derivation.eq_zero_of_perfectRing`, `Derivation.subsingleton_of_perfectRing`).
   - On `Polynomial (ZMod p)` (`p` prime), `Polynomial.derivative'` has `p`-th power `0` whereas
     the Euler derivation `Polynomial.eulerDerivation (ZMod p)` satisfies `E.powExpChar p = E ≠ 0`;
     on `Polynomial ℚ`, `(Polynomial.derivative' : Module.End ℚ (Polynomial ℚ)) ^ 2` is not a
     derivation (`Polynomial.derivative'_sq_notMem_derivationLieAlgebra_rat`).

## Main declarations

* `TauCeti.derivationLieAlgebra.pow_apply_mul`: non-associative iterated Leibniz formula on
  `TauCeti.derivationLieAlgebra R A`.
* `TauCeti.pow_expChar_pow_mem_derivationLieAlgebra`,
  `TauCeti.pow_expChar_mem_derivationLieAlgebra`: closure of `TauCeti.derivationLieAlgebra R A`
  under `D ^ p ^ n` and `D ^ p` when `[ExpChar R p]`.
* `Derivation.powExpCharPow`, `Derivation.powExpChar`: bundled `p ^ n`-th and `p`-th power
  derivations on a commutative `R`-algebra `A` with `[ExpChar A p]`.
* `Derivation.ad_powExpCharPow`, `Derivation.ad_powExpChar`,
  `Derivation.coe_derivationEquivDerivationLieAlgebra_powExpCharPow`: restricted Lie adjoint law
  and compatibility with `TauCeti.derivationEquivDerivationLieAlgebra`.
* `Derivation.toLinearMap_add_mulLeft_pow_expChar_pow`,
  `Derivation.toLinearMap_add_mulLeft_pow_expChar_pow_apply`: Jacobson--Cartier power formula for
  `D + LinearMap.mulLeft R b`.
* `Derivation.mulLeft_inv_comp_pow_comp_mulLeft`,
  `Derivation.add_mulLeft_logDeriv_pow_expChar_pow_one`,
  `Derivation.add_mulLeft_logDeriv_pow_expChar_pow_eq_zero_iff`,
  `Derivation.add_mulLeft_logDeriv_pow_expChar_pow_eq_zero_of_powExpCharPow_eq_zero`: unit
  logarithmic conjugation and Cartier's logarithmic shift vanishing.
* `Derivation.map_pow_expChar_pow_eq_zero`, `Derivation.map_iterateFrobenius_eq_zero`,
  `Derivation.map_pow_expChar_eq_zero`, `Derivation.map_pow_expChar_pow_mul`: Frobenius
  annihilation and `p ^ n`-th power linearity of derivations.
* `Derivation.eq_zero_of_perfectRing`, `Derivation.subsingleton_of_perfectRing`: vanishing of all
  derivations on a perfect commutative algebra of exponential characteristic `p > 1`.
* `Polynomial.eulerDerivation`, `Polynomial.derivative'_zmod_ne_zero`,
  `Polynomial.derivative'_X_pow_prime`, `Polynomial.powExpChar_derivative'_zmod`,
  `Polynomial.eulerDerivation_zmod_ne_zero`, `Polynomial.powExpChar_eulerDerivation_zmod`,
  `Polynomial.derivative'_sq_notMem_derivationLieAlgebra_rat`: positive-characteristic and
  characteristic-zero polynomial derivation witnesses.
-/

public section

private theorem choose_expChar_pow_nsmul_eq_zero (S : Type*) {M : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] (p n : ℕ) [ExpChar S p] {k : ℕ} (hk0 : k ≠ 0)
    (hkq : k ≠ p ^ n) (hle : k ≤ p ^ n) (m : M) :
    ((p ^ n).choose k) • m = 0 := by
  rcases ‹ExpChar S p› with _ | hp
  · simp only [one_pow] at hkq hle
    omega
  · have hcast : (((p ^ n).choose k : ℕ) : S) = 0 :=
      (CharP.cast_eq_zero_iff S p _).mpr (hp.dvd_choose_pow hk0 hkq)
    rw [← Nat.cast_smul_eq_nsmul S, hcast, zero_smul]

private theorem sum_antidiagonal_expChar_pow_nsmul (S : Type*) {M : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] (p n : ℕ) [ExpChar S p] (f : ℕ → ℕ → M) :
    (∑ ij ∈ Finset.antidiagonal (p ^ n), (p ^ n).choose ij.1 • f ij.1 ij.2) =
      f (p ^ n) 0 + f 0 (p ^ n) := by
  have hq : p ^ n ≠ 0 := (expChar_pow_pos S p n).ne'
  have hne : ((p ^ n, 0) : ℕ × ℕ) ≠ (0, p ^ n) := fun h ↦ hq (Prod.ext_iff.mp h).1
  have hsub : ({(p ^ n, 0), (0, p ^ n)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (p ^ n) := by
    intro ij hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl <;> simp
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, Nat.choose_self, Nat.choose_zero_right, one_smul, one_smul]
  · intro ij hij hnot
    have hij_sum : ij.1 + ij.2 = p ^ n := Finset.mem_antidiagonal.mp hij
    have hk0 : ij.1 ≠ 0 := by
      intro h0
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      ext <;> omega
    have hkq : ij.1 ≠ p ^ n := by
      intro h1
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      ext <;> omega
    exact choose_expChar_pow_nsmul_eq_zero S p n hk0 hkq (by omega) _

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section NonAssoc

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **Non-associative iterated Leibniz rule**: for any derivation
`D : TauCeti.derivationLieAlgebra R A` of a non-unital non-associative `R`-algebra `A`, the `m`-th
endomorphism power `(D : Module.End R A) ^ m` expands on `x * y` along `Finset.antidiagonal m`
while preserving left-to-right factor order. -/
theorem derivationLieAlgebra.pow_apply_mul (D : derivationLieAlgebra R A) (m : ℕ) (x y : A) :
    ((D : Module.End R A) ^ m) (x * y) =
      ∑ ij ∈ Finset.antidiagonal m,
        m.choose ij.1 • (((D : Module.End R A) ^ ij.1) x * ((D : Module.End R A) ^ ij.2) y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A)
      (fun i j ↦ ((D : Module.End R A) ^ i) x * ((D : Module.End R A) ^ j) y) m]
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, map_sum]
    simp only [map_nsmul, derivationLieAlgebra.leibniz, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [pow_succ', _root_.mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [m.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm, pow_succ',
        _root_.mul_apply_eq_comp]

/-- In exponential characteristic `p` on the base ring `R`, the `p ^ n`-th endomorphism power of a
derivation of a non-unital non-associative `R`-algebra is again a derivation. -/
theorem pow_expChar_pow_mem_derivationLieAlgebra (p n : ℕ) [ExpChar R p] {D : Module.End R A}
    (hD : D ∈ derivationLieAlgebra R A) :
    D ^ p ^ n ∈ derivationLieAlgebra R A := by
  refine mem_derivationLieAlgebra.mpr fun x y ↦ ?_
  have hleib := derivationLieAlgebra.pow_apply_mul ⟨D, hD⟩ (p ^ n) x y
  dsimp only at hleib
  rw [hleib, sum_antidiagonal_expChar_pow_nsmul R p n (fun i j ↦ (D ^ i) x * (D ^ j) y)]
  simp

/-- In exponential characteristic `p` on the base ring `R`, the `p`-th endomorphism power of a
derivation of a non-unital non-associative `R`-algebra is again a derivation. -/
theorem pow_expChar_mem_derivationLieAlgebra (p : ℕ) [ExpChar R p] {D : Module.End R A}
    (hD : D ∈ derivationLieAlgebra R A) :
    D ^ p ∈ derivationLieAlgebra R A := by
  simpa only [pow_one] using pow_expChar_pow_mem_derivationLieAlgebra p 1 hD

end NonAssoc

end TauCeti

namespace Derivation

section PowExpChar

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- For a derivation `D : Derivation R A A` of a commutative `R`-algebra `A` of exponential
characteristic `p`, `D.powExpCharPow p n` is the `p ^ n`-th iterate of `D` as a bundled
`R`-derivation of `A`. -/
def powExpCharPow (D : Derivation R A A) (p n : ℕ) [ExpChar A p] : Derivation R A A where
  toLinearMap := (D : A →ₗ[R] A) ^ p ^ n
  map_one_eq_zero' := by
    have hq : 1 ≤ p ^ n := expChar_pow_pos A p n
    rw [← Nat.sub_add_cancel hq, pow_succ, _root_.mul_apply_eq_comp, coeFn_coe, D.map_one_eq_zero,
      map_zero]
  leibniz' a b := by
    rw [_root_.pow_apply_eq_iterate, coeFn_coe, D.iterate_apply_mul (p ^ n) a b,
      sum_antidiagonal_expChar_pow_nsmul A p n (fun i j ↦ D^[i] a * D^[j] b)]
    simp only [Function.iterate_zero_apply, smul_eq_mul, _root_.pow_apply_eq_iterate, coeFn_coe]
    rw [mul_comm (D^[p ^ n] a) b, add_comm]

/-- For a derivation `D : Derivation R A A` of a commutative `R`-algebra `A` of exponential
characteristic `p`, `D.powExpChar p` is the `p`-th iterate of `D` as a bundled `R`-derivation of
`A`. -/
def powExpChar (D : Derivation R A A) (p : ℕ) [ExpChar A p] : Derivation R A A :=
  D.powExpCharPow p 1

/-- Underlying function of `Derivation.powExpCharPow` as an iterate. -/
theorem powExpCharPow_def (D : Derivation R A A) (p n : ℕ) [ExpChar A p] :
    (D.powExpCharPow p n : A → A) = (D : A → A)^[p ^ n] := by
  ext a
  exact _root_.pow_apply_eq_iterate (D : A →ₗ[R] A) (p ^ n) a

/-- Explicit definition of `Derivation.powExpChar` as `D.powExpCharPow p 1`. -/
theorem powExpChar_def (D : Derivation R A A) (p : ℕ) [ExpChar A p] :
    D.powExpChar p = D.powExpCharPow p 1 := by
  rfl

/-- Pointwise evaluation of `Derivation.powExpCharPow` as the `p ^ n`-th iterate of `D`. -/
@[simp, grind =]
theorem powExpCharPow_apply (D : Derivation R A A) (p n : ℕ) [ExpChar A p] (a : A) :
    D.powExpCharPow p n a = (D : A → A)^[p ^ n] a :=
  _root_.pow_apply_eq_iterate (D : A →ₗ[R] A) (p ^ n) a

/-- Pointwise evaluation of `Derivation.powExpChar` as the `p`-th iterate of `D`. -/
@[simp, grind =]
theorem powExpChar_apply (D : Derivation R A A) (p : ℕ) [ExpChar A p] (a : A) :
    D.powExpChar p a = (D : A → A)^[p] a := by
  rw [powExpChar_def, powExpCharPow_apply, pow_one]

/-- Underlying `R`-linear endomorphism of `D.powExpCharPow p n` as `(D : A →ₗ[R] A) ^ p ^ n`. -/
@[simp]
theorem toLinearMap_powExpCharPow (D : Derivation R A A) (p n : ℕ) [ExpChar A p] :
    (D.powExpCharPow p n : A →ₗ[R] A) = (D : A →ₗ[R] A) ^ p ^ n := by
  rfl

/-- Underlying `R`-linear endomorphism of `D.powExpChar p` as `(D : A →ₗ[R] A) ^ p`. -/
@[simp]
theorem toLinearMap_powExpChar (D : Derivation R A A) (p : ℕ) [ExpChar A p] :
    (D.powExpChar p : A →ₗ[R] A) = (D : A →ₗ[R] A) ^ p := by
  rw [powExpChar_def, toLinearMap_powExpCharPow, pow_one]

/-- At `n = 0`, `D.powExpCharPow p 0` equals `D`. -/
@[simp]
theorem powExpCharPow_zero (D : Derivation R A A) (p : ℕ) [ExpChar A p] :
    D.powExpCharPow p 0 = D := by
  ext a
  simp

/-- At `n = 1`, `D.powExpCharPow p 1` coincides with `D.powExpChar p`. -/
theorem powExpCharPow_one (D : Derivation R A A) (p : ℕ) [ExpChar A p] :
    D.powExpCharPow p 1 = D.powExpChar p := by
  rfl

/-- Iterating `Derivation.powExpCharPow` adds exponents:
`D.powExpCharPow p (m + n) = (D.powExpCharPow p n).powExpCharPow p m`. -/
theorem powExpCharPow_add (D : Derivation R A A) (p m n : ℕ) [ExpChar A p] :
    D.powExpCharPow p (m + n) = (D.powExpCharPow p n).powExpCharPow p m := by
  ext a
  have hlin : ((D.powExpCharPow p (m + n) : A →ₗ[R] A)) =
      (((D.powExpCharPow p n).powExpCharPow p m : A →ₗ[R] A)) := by
    rw [toLinearMap_powExpCharPow, toLinearMap_powExpCharPow, toLinearMap_powExpCharPow,
      ← pow_mul, ← pow_add, add_comm]
  exact LinearMap.congr_fun hlin a

/-- The `p ^ n`-th power derivation of the zero derivation is zero. -/
@[simp]
theorem zero_powExpCharPow (p n : ℕ) [ExpChar A p] :
    (0 : Derivation R A A).powExpCharPow p n = 0 := by
  ext a
  have hlin : (((0 : Derivation R A A).powExpCharPow p n : A →ₗ[R] A)) = 0 := by
    rw [toLinearMap_powExpCharPow, coe_zero_linearMap, zero_pow (expChar_pow_pos A p n).ne']
  exact LinearMap.congr_fun hlin a

/-- The `p`-th power derivation of the zero derivation is zero. -/
@[simp]
theorem zero_powExpChar (p : ℕ) [ExpChar A p] :
    (0 : Derivation R A A).powExpChar p = 0 := by
  rw [powExpChar_def, zero_powExpCharPow]

end PowExpChar

section LieAndLogShift

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem expChar_end (p : ℕ) [ExpChar A p] : ExpChar (Module.End R A) p :=
  expChar_of_injective_ringHom
    (f := (Algebra.lmul R A : A →ₐ[R] Module.End R A).toRingHom) Algebra.lmul_injective p

private theorem coe_ad_pow_apply (D E : Derivation R A A) (k : ℕ) :
    (((LieAlgebra.ad R (Derivation R A A) D) ^ k) E : Module.End R A) =
      ((LieAlgebra.ad R (Module.End R A) (D : Module.End R A)) ^ k) (E : Module.End R A) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, LieAlgebra.ad_apply, commutator_coe_linear_map, ih,
      pow_succ', _root_.mul_apply_eq_comp, LieAlgebra.ad_apply]

/-- **Restricted Lie adjoint law for derivations**: in exponential characteristic `p`, the adjoint
action of `D.powExpCharPow p n` on `Derivation R A A` equals the `p ^ n`-th power of the adjoint
action of `D`. -/
theorem ad_powExpCharPow (D : Derivation R A A) (p n : ℕ) [ExpChar A p] :
    LieAlgebra.ad R (Derivation R A A) (D.powExpCharPow p n) =
      (LieAlgebra.ad R (Derivation R A A) D) ^ p ^ n := by
  have : ExpChar (Module.End R A) p := expChar_end p
  ext E a
  have hcoe :
      (LieAlgebra.ad R (Derivation R A A) (D.powExpCharPow p n) E : Module.End R A) =
        (((LieAlgebra.ad R (Derivation R A A) D) ^ p ^ n) E : Module.End R A) := by
    rw [coe_ad_pow_apply, ← TauCeti.LieAlgebra.ad_pow_expChar_pow p (D : Module.End R A) n,
      LieAlgebra.ad_apply, commutator_coe_linear_map, toLinearMap_powExpCharPow,
      LieAlgebra.ad_apply]
  exact LinearMap.congr_fun hcoe a

/-- **Restricted Lie adjoint law at `n = 1`**: the adjoint action of `D.powExpChar p` on
`Derivation R A A` equals `(LieAlgebra.ad R (Derivation R A A) D) ^ p`. -/
theorem ad_powExpChar (D : Derivation R A A) (p : ℕ) [ExpChar A p] :
    LieAlgebra.ad R (Derivation R A A) (D.powExpChar p) =
      (LieAlgebra.ad R (Derivation R A A) D) ^ p := by
  simpa only [powExpChar_def, pow_one] using D.ad_powExpCharPow p 1

/-- The canonical Lie equivalence `TauCeti.derivationEquivDerivationLieAlgebra` intertwines
`Derivation.powExpCharPow` with the `p ^ n`-th power in `Module.End R A`. -/
@[simp]
theorem coe_derivationEquivDerivationLieAlgebra_powExpCharPow
    (D : Derivation R A A) (p n : ℕ) [ExpChar A p] :
    (TauCeti.derivationEquivDerivationLieAlgebra (D.powExpCharPow p n) : Module.End R A) =
      (TauCeti.derivationEquivDerivationLieAlgebra D : Module.End R A) ^ p ^ n := by
  have hD : (TauCeti.derivationEquivDerivationLieAlgebra D : Module.End R A) =
      (D : Module.End R A) := by
    ext a
    exact TauCeti.derivationEquivDerivationLieAlgebra_apply D a
  ext a
  rw [TauCeti.derivationEquivDerivationLieAlgebra_apply, hD, ← toLinearMap_powExpCharPow,
    coeFn_coe]

private theorem ad_add_mulLeft_apply_mulLeft (D : Derivation R A A) (b x : A) :
    LieAlgebra.ad R (Module.End R A) ((D : Module.End R A) + LinearMap.mulLeft R b)
      (LinearMap.mulLeft R x) = LinearMap.mulLeft R (D x) := by
  ext y
  simp only [LieAlgebra.ad_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.mulLeft_apply, coeFn_coe, D.leibniz, smul_eq_mul]
  ring

private theorem ad_add_mulLeft_pow_apply_mulLeft (D : Derivation R A A) (b : A) (k : ℕ) (x : A) :
    ((LieAlgebra.ad R (Module.End R A) ((D : Module.End R A) + LinearMap.mulLeft R b)) ^ k)
      (LinearMap.mulLeft R x) = LinearMap.mulLeft R (((D : Module.End R A) ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, ad_add_mulLeft_apply_mulLeft, pow_succ',
      _root_.mul_apply_eq_comp, coeFn_coe]

/-- **Jacobson--Cartier shifted derivation power identity**: for any `D : Derivation R A A` on a
commutative `R`-algebra `A` of exponential characteristic `p` and any `b : A`,
`((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n` decomposes as `D.powExpCharPow p n` plus
left multiplication by `(((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n) 1`. -/
theorem toLinearMap_add_mulLeft_pow_expChar_pow (D : Derivation R A A) (p n : ℕ) [ExpChar A p]
    (b : A) :
    ((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n =
      (D.powExpCharPow p n : Module.End R A) +
        LinearMap.mulLeft R ((((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n) 1) := by
  have : ExpChar (Module.End R A) p := expChar_end p
  set U : Module.End R A := (D : Module.End R A) + LinearMap.mulLeft R b
  have hcomm : ∀ x : A,
      LieAlgebra.ad R (Module.End R A) (U ^ p ^ n) (LinearMap.mulLeft R x) =
        LieAlgebra.ad R (Module.End R A) ((D : Module.End R A) ^ p ^ n)
          (LinearMap.mulLeft R x) := by
    intro x
    rw [TauCeti.LieAlgebra.ad_pow_expChar_pow p U n,
      TauCeti.LieAlgebra.ad_pow_expChar_pow p (D : Module.End R A) n,
      ad_add_mulLeft_pow_apply_mulLeft D b (p ^ n) x]
    simpa using (ad_add_mulLeft_pow_apply_mulLeft D 0 (p ^ n) x).symm
  have hD1 : ((D : Module.End R A) ^ p ^ n) 1 = 0 := by
    rw [← toLinearMap_powExpCharPow, coeFn_coe, map_one_eq_zero]
  ext x
  have hx := LinearMap.congr_fun (hcomm x) 1
  simp only [LieAlgebra.ad_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, mul_one, hD1, mul_zero, sub_zero] at hx
  rw [toLinearMap_powExpCharPow, LinearMap.add_apply, LinearMap.mulLeft_apply]
  linear_combination hx

/-- Evaluated form of `Derivation.toLinearMap_add_mulLeft_pow_expChar_pow` at `x : A`. -/
theorem toLinearMap_add_mulLeft_pow_expChar_pow_apply (D : Derivation R A A) (p n : ℕ)
    [ExpChar A p] (b x : A) :
    (((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n) x =
      D.powExpCharPow p n x + (((D : Module.End R A) + LinearMap.mulLeft R b) ^ p ^ n) 1 * x := by
  simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, coeFn_coe] using
    LinearMap.congr_fun (D.toLinearMap_add_mulLeft_pow_expChar_pow p n b) x

/-- Conjugating `(D : Module.End R A) ^ m` by left multiplication by a unit `u : Aˣ` shifts `D` by
left multiplication by the logarithmic derivative `↑u⁻¹ * D u`. -/
theorem mulLeft_inv_comp_pow_comp_mulLeft (D : Derivation R A A) (u : Aˣ) (m : ℕ) :
    LinearMap.mulLeft R (↑u⁻¹ : A) * (D : Module.End R A) ^ m * LinearMap.mulLeft R (u : A) =
      ((D : Module.End R A) + LinearMap.mulLeft R ((↑u⁻¹ : A) * D u)) ^ m := by
  have h1 : LinearMap.mulLeft R (↑u⁻¹ : A) * (D : Module.End R A) * LinearMap.mulLeft R (u : A) =
      (D : Module.End R A) + LinearMap.mulLeft R ((↑u⁻¹ : A) * D u) := by
    ext x
    simp only [_root_.mul_apply_eq_comp, LinearMap.add_apply, LinearMap.mulLeft_apply, coeFn_coe,
      D.leibniz, smul_eq_mul]
    calc
      (↑u⁻¹ : A) * ((u : A) * D x + x * D u)
          = ((↑u⁻¹ : A) * (u : A)) * D x + ((↑u⁻¹ : A) * D u) * x := by ring
      _ = D x + (↑u⁻¹ : A) * D u * x := by rw [u.inv_mul, one_mul]
  have hmul : LinearMap.mulLeft R (u : A) * LinearMap.mulLeft R (↑u⁻¹ : A) = 1 := by
    ext x
    simp [← mul_assoc]
  induction m with
  | zero =>
    ext x
    simp [← mul_assoc]
  | succ m ih =>
    calc
      LinearMap.mulLeft R (↑u⁻¹ : A) * (D : Module.End R A) ^ (m + 1) * LinearMap.mulLeft R (u : A)
          = LinearMap.mulLeft R (↑u⁻¹ : A) * (D : Module.End R A) ^ m *
              (LinearMap.mulLeft R (u : A) * LinearMap.mulLeft R (↑u⁻¹ : A)) *
              (D : Module.End R A) * LinearMap.mulLeft R (u : A) := by
            rw [hmul, mul_one, pow_succ]
            simp only [mul_assoc]
      _ = (LinearMap.mulLeft R (↑u⁻¹ : A) * (D : Module.End R A) ^ m *
              LinearMap.mulLeft R (u : A)) *
            (LinearMap.mulLeft R (↑u⁻¹ : A) * (D : Module.End R A) *
              LinearMap.mulLeft R (u : A)) := by
            simp only [mul_assoc]
      _ = ((D : Module.End R A) + LinearMap.mulLeft R ((↑u⁻¹ : A) * D u)) ^ (m + 1) := by
            rw [ih, h1, ← pow_succ]

/-- **Cartier's logarithmic shift evaluation**: for any unit `u : Aˣ`, evaluating the `p ^ n`-th
power of `D + LinearMap.mulLeft R (↑u⁻¹ * D u)` at `1` yields `↑u⁻¹ * D.powExpCharPow p n u`. -/
theorem add_mulLeft_logDeriv_pow_expChar_pow_one (D : Derivation R A A) (p n : ℕ) [ExpChar A p]
    (u : Aˣ) :
    (((D : Module.End R A) + LinearMap.mulLeft R ((↑u⁻¹ : A) * D u)) ^ p ^ n) 1 =
      (↑u⁻¹ : A) * D.powExpCharPow p n u := by
  rw [← D.mulLeft_inv_comp_pow_comp_mulLeft u (p ^ n), _root_.mul_apply_eq_comp,
    _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_one,
    ← toLinearMap_powExpCharPow, coeFn_coe]

/-- For a unit `u : Aˣ`, the `p ^ n`-th power of `D + LinearMap.mulLeft R (↑u⁻¹ * D u)` vanishes if
and only if `D.powExpCharPow p n = 0`. -/
theorem add_mulLeft_logDeriv_pow_expChar_pow_eq_zero_iff (D : Derivation R A A) (p n : ℕ)
    [ExpChar A p] (u : Aˣ) :
    ((D : Module.End R A) + LinearMap.mulLeft R ((↑u⁻¹ : A) * D u)) ^ p ^ n = 0 ↔
      D.powExpCharPow p n = 0 := by
  constructor
  · intro h
    rw [← D.mulLeft_inv_comp_pow_comp_mulLeft u (p ^ n)] at h
    ext a
    have ha := LinearMap.congr_fun h ((↑u⁻¹ : A) * a)
    simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      ← mul_assoc, u.mul_inv, one_mul, ← toLinearMap_powExpCharPow, coeFn_coe,
      _root_.zero_apply] at ha ⊢
    have hu := congrArg ((u : A) * ·) ha
    simpa only [← mul_assoc, u.mul_inv, one_mul, mul_zero] using hu
  · intro hD
    rw [D.toLinearMap_add_mulLeft_pow_expChar_pow p n ((↑u⁻¹ : A) * D u),
      D.add_mulLeft_logDeriv_pow_expChar_pow_one p n u, hD]
    simp

/-- Whenever `D.powExpCharPow p n = 0`, shifting `D` by the logarithmic derivative `↑u⁻¹ * D u` of
any unit `u : Aˣ` yields an operator whose `p ^ n`-th power vanishes identically. -/
theorem add_mulLeft_logDeriv_pow_expChar_pow_eq_zero_of_powExpCharPow_eq_zero
    (D : Derivation R A A) (p n : ℕ) [ExpChar A p] (hD : D.powExpCharPow p n = 0) (u : Aˣ) :
    ((D : Module.End R A) + LinearMap.mulLeft R ((↑u⁻¹ : A) * D u)) ^ p ^ n = 0 :=
  (D.add_mulLeft_logDeriv_pow_expChar_pow_eq_zero_iff p n u).mpr hD

end LieAndLogShift

section FrobeniusAndPerfect

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
  [Module A M] [Module R M]

/-- Every derivation `D : Derivation R A M` vanishes on `a ^ p ^ n` when `[ExpChar A p]` and
`1 < p ^ n`. -/
theorem map_pow_expChar_pow_eq_zero (D : Derivation R A M) (p n : ℕ) [ExpChar A p]
    (hq : 1 < p ^ n) (a : A) :
    D (a ^ p ^ n) = 0 := by
  rw [D.leibniz_pow a (p ^ n), ← Nat.cast_smul_eq_nsmul A,
    TauCeti.natCast_pow_expChar_eq_zero hq, zero_smul]

/-- Every derivation `D : Derivation R A M` vanishes on `iterateFrobenius A p n a` when
`[ExpChar A p]` and `1 < p ^ n`. -/
theorem map_iterateFrobenius_eq_zero (D : Derivation R A M) (p n : ℕ) [ExpChar A p]
    (hq : 1 < p ^ n) (a : A) :
    D (iterateFrobenius A p n a) = 0 :=
  D.map_pow_expChar_pow_eq_zero p n hq a

/-- Every derivation `D : Derivation R A M` vanishes on `p`-th powers `a ^ p` when `[ExpChar A p]`
and `1 < p`. -/
theorem map_pow_expChar_eq_zero (D : Derivation R A M) (p : ℕ) [ExpChar A p] (hp : 1 < p)
    (a : A) :
    D (a ^ p) = 0 := by
  simpa only [pow_one] using D.map_pow_expChar_pow_eq_zero p 1 (by simpa only [pow_one] using hp) a

/-- Every derivation `D : Derivation R A M` is linear over `p ^ n`-th powers `a ^ p ^ n` when
`[ExpChar A p]` and `1 < p ^ n`. -/
theorem map_pow_expChar_pow_mul (D : Derivation R A M) (p n : ℕ) [ExpChar A p] (hq : 1 < p ^ n)
    (a b : A) :
    D (a ^ p ^ n * b) = a ^ p ^ n • D b := by
  rw [D.leibniz, D.map_pow_expChar_pow_eq_zero p n hq a, smul_zero, add_zero]

/-- On a perfect commutative `R`-algebra `A` of exponential characteristic `p > 1`, every
derivation `D : Derivation R A M` vanishes identically. -/
theorem eq_zero_of_perfectRing (D : Derivation R A M) (p : ℕ) [ExpChar A p] [PerfectRing A p]
    (hp : 1 < p) :
    D = 0 := by
  ext a
  obtain ⟨c, rfl⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).2 a
  exact D.map_pow_expChar_eq_zero p hp c

/-- On a perfect commutative `R`-algebra `A` of exponential characteristic `p > 1`, the space of
derivations `Derivation R A M` is a subsingleton. -/
theorem subsingleton_of_perfectRing (p : ℕ) [ExpChar A p] [PerfectRing A p] (hp : 1 < p) :
    Subsingleton (Derivation R A M) :=
  subsingleton_of_forall_eq 0 fun D ↦ D.eq_zero_of_perfectRing p hp

end FrobeniusAndPerfect

end Derivation

namespace Polynomial

section Witnesses

/-- The **Euler derivation** `X • Polynomial.derivative'` on `Polynomial R`, sending each
polynomial `f` to `X * f.derivative` and acting on monomials `X ^ k` by multiplication by `k`. -/
noncomputable def eulerDerivation (R : Type*) [CommSemiring R] :
    Derivation R (Polynomial R) (Polynomial R) :=
  (Polynomial.X : Polynomial R) • Polynomial.derivative'

/-- Explicit definition of `Polynomial.eulerDerivation` as `X • Polynomial.derivative'`. -/
theorem eulerDerivation_def (R : Type*) [CommSemiring R] :
    eulerDerivation R = (Polynomial.X : Polynomial R) • Polynomial.derivative' := by
  rfl

/-- Pointwise evaluation of `Polynomial.eulerDerivation` as `X * f.derivative`. -/
@[simp, grind =]
theorem eulerDerivation_apply {R : Type*} [CommSemiring R] (f : Polynomial R) :
    eulerDerivation R f = Polynomial.X * Polynomial.derivative f := by
  rfl

/-- The Euler derivation fixes the indeterminate `X`. -/
theorem eulerDerivation_X (R : Type*) [CommSemiring R] :
    eulerDerivation R Polynomial.X = Polynomial.X := by
  simp [eulerDerivation_apply]

private theorem iterate_eulerDerivation_X (R : Type*) [CommSemiring R] (m : ℕ) :
    (eulerDerivation R : Polynomial R → Polynomial R)^[m] Polynomial.X = Polynomial.X := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, eulerDerivation_X]

/-- Over `ZMod p` (`p` prime), the formal derivative `Polynomial.derivative'` on
`Polynomial (ZMod p)` is nonzero. -/
theorem derivative'_zmod_ne_zero (p : ℕ) [Fact p.Prime] :
    (Polynomial.derivative' :
      Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) ≠ 0 := by
  intro h
  have hX := Derivation.congr_fun h Polynomial.X
  simp at hX

/-- Over `ZMod p` (`p` prime), `Polynomial.derivative'` annihilates `X ^ p`. -/
theorem derivative'_X_pow_prime (p : ℕ) [Fact p.Prime] :
    (Polynomial.derivative' :
      Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) (Polynomial.X ^ p) = 0 :=
  (Polynomial.derivative' : Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))
    |>.map_pow_expChar_eq_zero p (Fact.out : p.Prime).one_lt Polynomial.X

/-- Over `ZMod p` (`p` prime), the `p`-th power derivation `derivative'.powExpChar p` on
`Polynomial (ZMod p)` vanishes identically. -/
theorem powExpChar_derivative'_zmod (p : ℕ) [Fact p.Prime] :
    (Polynomial.derivative' :
      Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))).powExpChar p = 0 := by
  apply Polynomial.derivation_ext
  rw [Derivation.powExpChar_apply, _root_.zero_apply]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← Nat.sub_add_cancel hp2, Function.iterate_add_apply]
  simp [Function.iterate_succ_apply']

/-- Over `ZMod p` (`p` prime), the Euler derivation `Polynomial.eulerDerivation (ZMod p)` is
nonzero. -/
theorem eulerDerivation_zmod_ne_zero (p : ℕ) [Fact p.Prime] :
    Polynomial.eulerDerivation (ZMod p) ≠ 0 := by
  intro h
  have hX := Derivation.congr_fun h Polynomial.X
  simp [Polynomial.X_ne_zero] at hX

/-- Over `ZMod p` (`p` prime), the Euler derivation `Polynomial.eulerDerivation (ZMod p)` is
idempotent under the `p`-th power operation: `(eulerDerivation (ZMod p)).powExpChar p =
eulerDerivation (ZMod p)`. -/
theorem powExpChar_eulerDerivation_zmod (p : ℕ) [Fact p.Prime] :
    (Polynomial.eulerDerivation (ZMod p)).powExpChar p = Polynomial.eulerDerivation (ZMod p) := by
  apply Polynomial.derivation_ext
  rw [Derivation.powExpChar_apply, iterate_eulerDerivation_X, eulerDerivation_X]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In characteristic zero on `Polynomial ℚ`, the square of the formal derivative
`Polynomial.derivative'` is not a derivation (`∉ TauCeti.derivationLieAlgebra ℚ (Polynomial ℚ)`). -/
theorem derivative'_sq_notMem_derivationLieAlgebra_rat :
    ((Polynomial.derivative' (R := ℚ) : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ) ^ 2) ∉
      TauCeti.derivationLieAlgebra ℚ (Polynomial ℚ) := by
  intro h
  have hXX := (TauCeti.mem_derivationLieAlgebra.mp h) Polynomial.X Polynomial.X
  simp only [sq, _root_.mul_apply_eq_comp, Derivation.coeFn_coe, derivative'_apply,
    derivative_mul, derivative_X, derivative_one, derivative_add, mul_zero, zero_mul, add_zero,
    one_mul, mul_one] at hXX
  have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hXX
  simp only [coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_zero] at hcoeff
  exact (two_ne_zero (α := ℚ)) (by simpa only [one_add_one_eq_two] using hcoeff)

end Witnesses

end Polynomial
