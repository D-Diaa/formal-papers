module

public import PaperLib.RingTheory.LaurentSeries.Units
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative

import PaperLib.Algebra.CharP.Derivation
import Mathlib.Algebra.CharP.Invertible
import Mathlib.NumberTheory.Wilson
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Positive-Characteristic Differential Calculus and Cartier's Logarithmic Derivative Theorem

In prime characteristic `p`, formal integration on `R⸨X⸩` acquires obstructions at every exponent
congruent to `-1` modulo `p`, organized by Cartier's differential operator `diffCartier R p`
(`Λ_{p, p - 1}`). Over arbitrary commutative `𝔽_p`-algebras `R`, this module establishes:

1. **Frobenius coefficient map, differential Cartier operator, and characteristic-`p` primitive**:
   `LaurentSeries.frobeniusMap R p`, `LaurentSeries.diffCartier R p`, and
   `LaurentSeries.charPPrimitive R p` (via modular inverses in `ZMod p`).
2. **Frobenius power law, exact kernel and image of `D`, and Wilson--Cartier identity**:
   `f ^ p = expand R ⟨p, _⟩ (frobeniusMap R p f)`, `𝒞_p(f ^ p * g) = Φ(f) * 𝒞_p(g)`,
   `ker(D) = im(E_p)` with explicit `R`-algebra isomorphism `expandKerDerivativeAlgEquiv`,
   homotopy identities for `charPPrimitive`, `im(D) = ker(𝒞_p)`, `R⸨X⸩ = im(D) ⊕ X^{p - 1} im(E_p)`,
   and Wilson's identity `D^[p - 1] f = -E_p(𝒞_p(f))`, `D ^ p = 0`.
3. **Hochschild's shifted-derivation formula and Cartier's logarithmic derivative theorem**:
   `(δ + L_b) ^ p = δ ^ p + L_{δ^[p - 1] b + b ^ p}`, the universal identities
   `𝒞_p(dlog u) = Φ(dlog u)` and `D^[p - 1](dlog u) + (dlog u) ^ p = 0`, Cartier's three-way
   equivalence (`List.TFAE`) over fields, and concrete `ZMod 3` separating witnesses.

## Main declarations

* `LaurentSeries.frobeniusMap`, `LaurentSeries.diffCartier`, `LaurentSeries.charPPrimitive`:
  coefficientwise Frobenius endomorphism, differential Cartier operator, and normalized
  characteristic-`p` primitive on `R⸨X⸩`.
* `LaurentSeries.expandLinearMap`, `LaurentSeries.kerDerivativeSubalgebra`,
  `LaurentSeries.expandKerDerivativeAlgEquiv`: `R`-linear expansion, kernel subalgebra of
  `derivative R`, and explicit `R`-algebra isomorphism `R⸨X⸩ ≃ₐ[R] kerDerivativeSubalgebra R`.
* `LaurentSeries.pow_char_eq_expand_frobeniusMap`, `LaurentSeries.diffCartier_pow_char_mul`:
  universal Frobenius-expansion power formula and `p`-th power linearity of `diffCartier`.
* `LaurentSeries.ker_derivative_eq_range_expandLinearMap`,
  `LaurentSeries.derivative_charPPrimitive`, `LaurentSeries.charPPrimitive_derivative`,
  `LaurentSeries.range_derivative_eq_ker_diffCartier`,
  `LaurentSeries.isCompl_range_derivative_mulLeft_single_expand`: exact kernel, image, and
  direct-sum decomposition of `derivative R` in prime characteristic.
* `LaurentSeries.iterate_pred_derivative_eq_neg_expand_diffCartier`,
  `LaurentSeries.iterate_derivative_char_eq_zero`, `LaurentSeries.derivative_pow_char`:
  Wilson--Cartier `(p - 1)`-fold derivative identity and `p`-nilpotency of `derivative R`.
* `TauCeti.derivationLieAlgebra.add_mulLeft_pow_char`,
  `Derivation.toLinearMap_add_mulLeft_pow_char`,
  `Derivation.toIntLinearMap_add_mulLeft_pow_char`: Hochschild's shifted-derivation formula.
* `LaurentSeries.diffCartier_dlog`, `LaurentSeries.iterate_pred_derivative_dlog_add_pow`,
  `LaurentSeries.tfae_mem_range_dlog`,
  `LaurentSeries.exists_dlog_eq_iff_diffCartier_eq_frobeniusMap`,
  `LaurentSeries.exists_dlog_eq_iff_iterate_pred_derivative_add_pow_eq_zero`: Cartier's fixed-point
  law and logarithmic derivative characterization.
-/

public section

open HahnSeries Finset
open scoped LaurentSeries PowerSeries

namespace HahnSeries

/-- A Hahn series ring `R⟦Γ⟧` over an ordered cancellative additive monoid `Γ` inherits the ring
characteristic `p` of its coefficient semiring `R` via `HahnSeries.C`. -/
instance instCharP {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Semiring R] {p : ℕ} [CharP R p] : CharP (HahnSeries Γ R) p :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := Γ) (R := R)) p

end HahnSeries

/-! ### Hochschild's Shifted-Derivation Identity in Characteristic `p` -/

section HochschildHelpers
open scoped Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
private theorem derivative_pow_noncomm {E : Type*} [Ring E] (P : E[X]) (m : ℕ) :
    Polynomial.derivative (P ^ m) =
      ∑ k ∈ range m, P ^ k * Polynomial.derivative P * P ^ (m - 1 - k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.pow_succ, Polynomial.derivative_mul, ih, sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, _root_.pow_zero, mul_one, sum_mul]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
    rw [mul_assoc (P ^ k * Polynomial.derivative P), ← _root_.pow_succ,
      show m - 1 - k + 1 = m - k by omega]

private theorem choose_pred_prime_zmod (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ p - 1) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  have hp : Nat.Prime p := Fact.out
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k + 1 < p := by omega
    have hchoose : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.pos]
      exact Nat.choose_succ_succ (p - 1) k
    have hdvd : p ∣ p.choose (k + 1) := by
      simpa only [pow_one] using hp.dvd_choose_pow (n := 1) (by omega) (by simpa using hk_lt.ne)
    have hsum : ((p - 1).choose k : ZMod p) + ((p - 1).choose (k + 1) : ZMod p) = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hchoose
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, Nat.cast_add] at hc; exact hc.symm
    rw [_root_.pow_succ, mul_neg, mul_one, ← ih (by omega)]
    exact eq_neg_of_add_eq_zero_right hsum

private theorem ad_pow_pred_prime_eq_sum {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (U Y : E) :
    (LieAlgebra.ad R E U ^ (p - 1)) Y = ∑ k ∈ range p, U ^ k * Y * U ^ (p - 1 - k) := by
  have hp : Nat.Prime p := Fact.out
  rw [TauCeti.LieAlgebra.ad_pow_apply, Nat.sub_add_cancel hp.pos]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  have hcomm_sign : Commute ((-1 : E) ^ (p - 1 - k)) (U ^ k * Y) :=
    (Commute.neg_one_left _).pow_left _
  rw [neg_pow U (p - 1 - k), ← mul_assoc (U ^ k * Y), ← hcomm_sign.eq,
    mul_assoc ((-1 : E) ^ (p - 1 - k)), ← Nat.cast_smul_eq_nsmul E, smul_eq_mul, ← mul_assoc]
  suffices (((p - 1).choose k : E) * (-1 : E) ^ (p - 1 - k)) = 1 by rw [this, one_mul]
  have hz : (((p - 1).choose k : ZMod p) * (-1 : ZMod p) ^ (p - 1 - k)) = 1 := by
    rw [choose_pred_prime_zmod p (by omega), ← _root_.pow_add,
      show k + (p - 1 - k) = p - 1 by omega]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · simp
    · exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one] using
    congrArg (ZMod.castHom (dvd_refl p) E) hz

private theorem eval_one_pow_noncomm {E : Type*} [Ring E] (P : E[X]) (m : ℕ) :
    (P ^ m).eval 1 = (P.eval 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.pow_succ, _root_.pow_succ, ← ih]
    exact Polynomial.eval₂_mul_noncomm (RingHom.id E) 1 fun _ ↦ Commute.one_right _

private theorem coeff_zero_pow_noncomm {E : Type*} [Ring E] (P : E[X]) (m : ℕ) :
    (P ^ m).coeff 0 = (P.coeff 0) ^ m := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.pow_succ, _root_.pow_succ, ← ih]
    exact Polynomial.eval₂_mul_noncomm (RingHom.id E) 0 fun _ ↦ Commute.zero_right _
end HochschildHelpers

namespace TauCeti
section Hochschild
open scoped Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type*} [CommRing R] [CommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]
/-- **Hochschild's shifted-derivation identity (`p`-curvature formula)** for linear derivations:
for any commutative ring `A` of prime characteristic `p`, any `R`-linear derivation
`D ∈ TauCeti.derivationLieAlgebra R A`, and any `b : A`,
`(D + LinearMap.mulLeft R b) ^ p = D ^ p + LinearMap.mulLeft R (D^[p - 1] b + b ^ p)`. -/
theorem derivationLieAlgebra.add_mulLeft_pow_char (p : ℕ) [Fact p.Prime] [CharP A p]
    {D : Module.End R A} (hD : D ∈ TauCeti.derivationLieAlgebra R A) (b : A) :
    (D + LinearMap.mulLeft R b) ^ p =
      D ^ p + LinearMap.mulLeft R ((D : A → A)^[p - 1] b + b ^ p) := by
  have hp : Nat.Prime p := Fact.out
  have _ : SMulCommClass A R A := SMulCommClass.symm R A A
  have _ : CharP (Module.End R A) p :=
    charP_of_injective_ringHom (f := Module.toModuleEnd (S := A) R A)
      (fun a b h ↦ by simpa using LinearMap.congr_fun h 1) p
  let E := Module.End R A
  let P : E[X] := Polynomial.C D + Polynomial.C (LinearMap.mulLeft R b) * Polynomial.X
  let Q : E[X] := P ^ p
  have hQ_eval1 : Q.eval 1 = (D + LinearMap.mulLeft R b) ^ p := by
    rw [eval_one_pow_noncomm P p]; simp [P, Polynomial.eval_add]
  have hP_deg : P.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hQ_deg : Q.natDegree ≤ p :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left p hP_deg).trans_eq (mul_one p))
  have hleib : ∀ x y : A, D (x * y) = D x * y + x * D y := TauCeti.mem_derivationLieAlgebra.mp hD
  have hadP : ∀ m : ℕ, (LieAlgebra.ad R E[X] P ^ m) (Polynomial.C (LinearMap.mulLeft R b)) =
      Polynomial.C (LinearMap.mulLeft R ((D ^ m) b)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [_root_.pow_succ', _root_.mul_apply_eq_comp, ih, LieAlgebra.ad_apply, Ring.lie_def]
      have hcommX : Polynomial.X * Polynomial.C (LinearMap.mulLeft R ((D ^ m) b)) =
          Polynomial.C (LinearMap.mulLeft R ((D ^ m) b)) * Polynomial.X :=
        (Polynomial.commute_X _).eq
      have hcommb : LinearMap.mulLeft R b * LinearMap.mulLeft R ((D ^ m) b) =
          LinearMap.mulLeft R ((D ^ m) b) * LinearMap.mulLeft R b := by ext y; simp [mul_left_comm]
      have hsubD : D * LinearMap.mulLeft R ((D ^ m) b) - LinearMap.mulLeft R ((D ^ m) b) * D =
          LinearMap.mulLeft R ((D ^ (m + 1)) b) := by
        ext y
        simp only [LinearMap.sub_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, hleib,
          _root_.pow_succ']
        ring
      dsimp only [P]
      rw [add_mul, mul_add, ← Polynomial.C_mul, ← Polynomial.C_mul,
        mul_assoc (Polynomial.C (LinearMap.mulLeft R b)), hcommX, ← mul_assoc,
        ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul, hcommb, ← hsubD, Polynomial.C_sub]
      abel
  have _ : CharP E[X] p := Polynomial.charP
  have hQ_deriv : Polynomial.derivative Q =
      Polynomial.C (LinearMap.mulLeft R ((D ^ (p - 1)) b)) := by
    dsimp only [Q]
    rw [derivative_pow_noncomm P p, show Polynomial.derivative P =
        Polynomial.C (LinearMap.mulLeft R b) by simp [P],
      ← ad_pow_pred_prime_eq_sum (R := R) p P (Polynomial.C (LinearMap.mulLeft R b)), hadP (p - 1)]
  have hQ0 : Q.coeff 0 = D ^ p := by rw [coeff_zero_pow_noncomm P p]; simp [P]
  have hQ1 : Q.coeff 1 = LinearMap.mulLeft R ((D ^ (p - 1)) b) := by
    simpa [Polynomial.coeff_derivative] using congrArg (fun f : E[X] ↦ f.coeff 0) hQ_deriv
  have hQj : ∀ j : ℕ, 2 ≤ j → j < p → Q.coeff j = 0 := by
    intro j hj2 hjp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
    have hc := congrArg (fun f : E[X] ↦ f.coeff m) hQ_deriv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C, ite_eq_right (by omega)] at hc
    exact ((CharP.isUnit_natCast_iff hp).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hjp)).mul_left_eq_zero.mp
      (by simpa [Nat.cast_add, Nat.cast_one] using hc)
  have hQp : Q.coeff p = LinearMap.mulLeft R (b ^ p) := by
    have hlead : ∀ k : ℕ,
        (P ^ k).natDegree ≤ k ∧ (P ^ k).coeff k = (LinearMap.mulLeft R b) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        refine ⟨?_, ?_⟩
        · rw [_root_.pow_succ]
          exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hP_deg)
        · rw [_root_.pow_succ, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsub : ∑ i ∈ range (k + 2), (P ^ k).coeff i * P.coeff (k + 1 - i) =
              (P ^ k).coeff k * P.coeff 1 := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro i hi hik; rw [mem_range] at hi
              by_cases hik' : k < i
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt hik'), zero_mul]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt (by omega)), mul_zero]
            · exact fun hk_not ↦ (hk_not (mem_range.mpr (by omega))).elim
          rw [hsub, ih.2, show P.coeff 1 = LinearMap.mulLeft R b by simp [P], _root_.pow_succ]
    rw [(hlead p).2, LinearMap.pow_mulLeft]
  rw [← hQ_eval1, Polynomial.eval_eq_sum_range' (hQ_deg.trans_lt (lt_add_one p))]
  simp only [one_pow, mul_one]
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : ∑ j ∈ range (p + 1), Q.coeff j = Q.coeff 0 + Q.coeff 1 + Q.coeff p := by
    have hsub : ({0, 1, p} : Finset ℕ) ⊆ range (p + 1) := fun j hj ↦ by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, add_assoc]
    · intro j hj hnot; rw [mem_range] at hj
      simp only [mem_insert, mem_singleton, not_or] at hnot; exact hQj j (by omega) (by omega)
  have hadd_mul : LinearMap.mulLeft R ((D : A → A)^[p - 1] b) + LinearMap.mulLeft R (b ^ p) =
      LinearMap.mulLeft R ((D : A → A)^[p - 1] b + b ^ p) := by ext y; simp [add_mul]
  rw [hsum, hQ0, hQ1, hQp, _root_.pow_apply_eq_iterate, add_assoc, hadd_mul]

/-- Evaluating `(D + LinearMap.mulLeft R b) ^ p` at `1` for `D ∈ TauCeti.derivationLieAlgebra R A`
gives `D^[p - 1] b + b ^ p`. -/
theorem derivationLieAlgebra.add_mulLeft_pow_char_one (p : ℕ) [Fact p.Prime] [CharP A p]
    {D : Module.End R A} (hD : D ∈ TauCeti.derivationLieAlgebra R A) (b : A) :
    ((D + LinearMap.mulLeft R b) ^ p) 1 = (D : A → A)^[p - 1] b + b ^ p := by
  have h1 : D 1 = 0 := by
    simpa only [mul_one, one_mul, left_eq_add] using (TauCeti.mem_derivationLieAlgebra.mp hD) 1 1
  have hDp1 : (D ^ p) 1 = 0 := by
    rw [← Nat.sub_add_cancel (Fact.out : Nat.Prime p).pos, _root_.pow_succ,
      _root_.mul_apply_eq_comp, h1, map_zero]
  rw [derivationLieAlgebra.add_mulLeft_pow_char p hD b, LinearMap.add_apply, hDp1, zero_add,
    LinearMap.mulLeft_apply, mul_one]
end Hochschild
end TauCeti

namespace Derivation
section HochschildAlgebra
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- **Hochschild's shifted-derivation identity** in `Module.End R A`: for any commutative
`R`-algebra `A` of prime characteristic `p`, any derivation `δ : Derivation R A A`, and `b : A`,
`((δ : Module.End R A) + LinearMap.mulLeft R b) ^ p =
  (δ : Module.End R A) ^ p + LinearMap.mulLeft R (δ^[p - 1] b + b ^ p)`. -/
theorem toLinearMap_add_mulLeft_pow_char (δ : Derivation R A A) (p : ℕ) [Fact p.Prime] [CharP A p]
    (b : A) :
    ((δ : Module.End R A) + LinearMap.mulLeft R b) ^ p =
      (δ : Module.End R A) ^ p + LinearMap.mulLeft R ((δ : A → A)^[p - 1] b + b ^ p) := by
  refine TauCeti.derivationLieAlgebra.add_mulLeft_pow_char p ?_ b
  rw [TauCeti.mem_derivationLieAlgebra]; intro x y
  simp only [coeFn_coe, δ.leibniz, smul_eq_mul]; ring

/-- Evaluating `((δ : Module.End R A) + LinearMap.mulLeft R b) ^ p` at `1` yields
`δ^[p - 1] b + b ^ p`. -/
theorem toLinearMap_add_mulLeft_pow_char_one (δ : Derivation R A A) (p : ℕ) [Fact p.Prime]
    [CharP A p] (b : A) :
    (((δ : Module.End R A) + LinearMap.mulLeft R b) ^ p) 1 = (δ : A → A)^[p - 1] b + b ^ p := by
  have hDp1 : ((δ : Module.End R A) ^ p) 1 = 0 := by
    rw [← toLinearMap_powExpChar δ p, coeFn_coe, map_one_eq_zero]
  rw [δ.toLinearMap_add_mulLeft_pow_char p b, LinearMap.add_apply, hDp1, zero_add,
    LinearMap.mulLeft_apply, mul_one]
end HochschildAlgebra

section HochschildInt
/-- **Hochschild's shifted-derivation identity** in `Module.End ℤ A`: for any commutative ring `A`
of prime characteristic `p`, any derivation `δ : Derivation ℤ A A`, and any `b : A`,
`((δ : Module.End ℤ A) + LinearMap.mulLeft ℤ b) ^ p =
  (δ : Module.End ℤ A) ^ p + LinearMap.mulLeft ℤ (δ^[p - 1] b + b ^ p)`. -/
theorem toIntLinearMap_add_mulLeft_pow_char {A : Type*} [CommRing A] (δ : Derivation ℤ A A)
    (p : ℕ) [Fact p.Prime] [CharP A p] (b : A) :
    ((δ : Module.End ℤ A) + LinearMap.mulLeft ℤ b) ^ p =
      (δ : Module.End ℤ A) ^ p + LinearMap.mulLeft ℤ ((δ : A → A)^[p - 1] b + b ^ p) :=
  δ.toLinearMap_add_mulLeft_pow_char p b

/-- Evaluating `((δ : Module.End ℤ A) + LinearMap.mulLeft ℤ b) ^ p` at `1` for
`δ : Derivation ℤ A A` yields `δ^[p - 1] b + b ^ p`. -/
theorem toIntLinearMap_add_mulLeft_pow_char_one {A : Type*} [CommRing A] (δ : Derivation ℤ A A)
    (p : ℕ) [Fact p.Prime] [CharP A p] (b : A) :
    (((δ : Module.End ℤ A) + LinearMap.mulLeft ℤ b) ^ p) 1 = (δ : A → A)^[p - 1] b + b ^ p :=
  δ.toLinearMap_add_mulLeft_pow_char_one p b
end HochschildInt
end Derivation

namespace LaurentSeries

/-! ### Frobenius Map, Differential Cartier Operator, and Characteristic-`p` Primitive -/
section Defs
variable (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime]
/-- Coefficientwise Frobenius ring endomorphism `Φ_{R⸨X⸩} : R⸨X⸩ →+* R⸨X⸩` on formal Laurent
series in prime characteristic `p`, sending `∑ aₙ Xⁿ` to `∑ aₙ ^ p Xⁿ`. -/
noncomputable def frobeniusMap [CharP R p] : R⸨X⸩ →+* R⸨X⸩ :=
  HahnSeries.mapRingHom (frobenius R p)

/-- Explicit unfolding of `frobeniusMap` via `HahnSeries.mapRingHom (frobenius R p)`. -/
theorem frobeniusMap_def [CharP R p] :
    frobeniusMap R p = HahnSeries.mapRingHom (frobenius R p) := by rfl

/-- Coefficientwise formula `[X^n](Φ f) = ([X^n] f) ^ p` for `frobeniusMap`. -/
@[simp, grind =] theorem coeff_frobeniusMap [CharP R p] (f : R⸨X⸩) (n : ℤ) :
    (frobeniusMap R p f).coeff n = f.coeff n ^ p := by
  rw [frobeniusMap_def, HahnSeries.coeff_mapRingHom, frobenius_def]

/-- `frobeniusMap R p` maps `r X^n` to `(r ^ p) X^n`. -/
@[simp, grind =] theorem frobeniusMap_single [CharP R p] (n : ℤ) (r : R) :
    frobeniusMap R p (single n r) = single n (r ^ p) := by
  ext m; by_cases hm : m = n
  · subst hm; simp
  · simp [coeff_single_of_ne hm, zero_pow (Fact.out : Nat.Prime p).ne_zero]

/-- `frobeniusMap R p` extends `PowerSeries.map (frobenius R p)` along `R⟦X⟧ → R⸨X⸩`. -/
@[simp, grind =] theorem frobeniusMap_coe [CharP R p] (g : R⟦X⟧) :
    frobeniusMap R p (g : R⸨X⸩) = (PowerSeries.map (frobenius R p) g : R⸨X⸩) := by
  rw [frobeniusMap_def, HahnSeries.mapRingHom_apply]
  exact HahnSeries.map_ofPowerSeries (frobenius R p) g

/-- `frobeniusMap R p` commutes with exponent expansion `expand R d`. -/
theorem frobeniusMap_expand [CharP R p] (d : ℕ+) (g : R⸨X⸩) :
    frobeniusMap R p (expand R d g) = expand R d (frobeniusMap R p g) := by
  ext n; by_cases hd : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd; simp
  · simp [coeff_expand_of_not_dvd d _ hd, zero_pow (Fact.out : Nat.Prime p).ne_zero]

/-- The **differential Cartier operator** `𝒞_p = Λ_{p, p - 1} : R⸨X⸩ →ₗ[R] R⸨X⸩` on formal Laurent
series at a prime `p`, extracting coefficients at exponents `p * k + (p - 1)`. -/
noncomputable def diffCartier : R⸨X⸩ →ₗ[R] R⸨X⸩ where
  toFun f := contract (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f
    ⟨p - 1, Nat.sub_lt (Fact.out : Nat.Prime p).pos zero_lt_one⟩
  map_add' f g := contract_add _ f g _
  map_smul' r f := contract_smul _ r f _

/-- Explicit unfolding of `diffCartier` as `contract` at congruence class `p - 1`. -/
theorem diffCartier_def (f : R⸨X⸩) :
    diffCartier R p f = contract (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f
      ⟨p - 1, Nat.sub_lt (Fact.out : Nat.Prime p).pos zero_lt_one⟩ := by rfl

/-- Coefficient formula `[X^k](𝒞_p f) = [X^{p k + p - 1}] f` for `diffCartier`. -/
@[simp, grind =] theorem coeff_diffCartier (f : R⸨X⸩) (k : ℤ) :
    (diffCartier R p f).coeff k = f.coeff ((p : ℤ) * k + (p - 1 : ℕ)) :=
  coeff_contract (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f
    ⟨p - 1, Nat.sub_lt (Fact.out : Nat.Prime p).pos zero_lt_one⟩ k

/-- Shifted-exponent form `[X^k](𝒞_p f) = [X^{p(k + 1) - 1}] f` of `coeff_diffCartier`. -/
theorem coeff_diffCartier_eq_mul_add_one_sub_one (f : R⸨X⸩) (k : ℤ) :
    (diffCartier R p f).coeff k = f.coeff ((p : ℤ) * (k + 1) - 1) := by
  rw [coeff_diffCartier]; congr 1
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    simpa using Int.ofNat_sub (Fact.out : Nat.Prime p).pos
  rw [hcast]; ring

/-- Action of `diffCartier R p` on a Laurent monomial `single m a`. -/
@[simp] theorem diffCartier_single (m : ℤ) (a : R) :
    diffCartier R p (single m a) =
      if (p : ℤ) ∣ m + 1 then single ((m - (p - 1 : ℕ)) / (p : ℤ)) a else 0 := by
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    simpa using Int.ofNat_sub (Fact.out : Nat.Prime p).pos
  set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
  let r : Fin dp := ⟨p - 1, Nat.sub_lt (Fact.out : Nat.Prime p).pos zero_lt_one⟩
  change contract dp (single m a) r = _
  rw [contract_single]
  have hdvd : ((dp : ℤ) ∣ m - (r : ℤ)) ↔ (p : ℤ) ∣ m + 1 := by
    change (p : ℤ) ∣ m - (p - 1 : ℕ) ↔ (p : ℤ) ∣ m + 1; rw [hcast]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by linear_combination hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k - 1, by linear_combination hk⟩⟩
  by_cases h : (p : ℤ) ∣ m + 1
  · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (hdvd.not.mpr h), ite_eq_right h]

/-- The differential Cartier operator vanishes on `1`. -/
@[simp] theorem diffCartier_one : diffCartier R p 1 = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hndvd : ¬ (p : ℤ) ∣ (0 : ℤ) + 1 := by
    rw [zero_add]; exact fun h ↦ absurd (Int.le_of_dvd zero_lt_one h) (by omega)
  rw [← single_zero_one, diffCartier_single, ite_eq_right hndvd]

/-- The formal residue `[X⁻¹] (𝒞_p f)` of `diffCartier R p f` equals `[X⁻¹] f`. -/
theorem coeff_neg_one_diffCartier (f : R⸨X⸩) :
    (diffCartier R p f).coeff (-1) = f.coeff (-1) := by
  rw [coeff_diffCartier_eq_mul_add_one_sub_one, neg_add_cancel, mul_zero, zero_sub]

/-- Exponent expansion `expand R d` bundled as an `R`-linear map for the canonical coefficientwise
`R`-module structure on `R⸨X⸩`. -/
noncomputable def expandLinearMap (d : ℕ+) : R⸨X⸩ →ₗ[R] R⸨X⸩ where
  toFun := expand R d
  map_add' := map_add (expand R d)
  map_smul' r f := by
    ext k; by_cases hd : (d : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hd; simp
    · simp [coeff_expand_of_not_dvd d _ hd]

/-- Applying `expandLinearMap R d` evaluates the exponent expansion `expand R d`. -/
@[simp, grind =]
theorem expandLinearMap_apply (d : ℕ+) (f : R⸨X⸩) : expandLinearMap R d f = expand R d f := by rfl

/-- The differential Cartier operator vanishes on `p`-expanded series `E_p(f)`. -/
@[simp] theorem diffCartier_expand (f : R⸨X⸩) :
    diffCartier R p (expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f) = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
  let r : Fin dp := ⟨p - 1, Nat.sub_lt (Fact.out : Nat.Prime p).pos zero_lt_one⟩
  change contract dp (expand R dp f) r = 0
  rw [contract_expand, ite_eq_right]
  intro h; have hval := congrArg Fin.val h; dsimp only [r, Fin.val_zero] at hval; omega

/-- Projection formula `𝒞_p(E_p(f) * g) = f * 𝒞_p(g)` for the differential Cartier operator. -/
@[simp] theorem diffCartier_expand_mul (f g : R⸨X⸩) :
    diffCartier R p (expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f * g) =
      f * diffCartier R p g := contract_expand_mul _ f g _

/-- `diffCartier R p` is left inverse to `f ↦ X^{p - 1} * E_p(f)`. -/
@[simp] theorem diffCartier_single_pred_mul_expand (f : R⸨X⸩) :
    diffCartier R p
      (single ((p - 1 : ℕ) : ℤ) 1 *
        expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f) = f := by
  set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
  let r : Fin dp := ⟨p - 1, Nat.sub_lt (Fact.out : Nat.Prime p).pos zero_lt_one⟩
  have h0 : (⟨0, dp.pos⟩ : Fin dp) = 0 := rfl
  change contract dp (single (r : ℤ) 1 * expand R dp f) r = f
  rw [contract_single_mul_self, contract_expand, ← h0, ite_eq_left rfl]
end Defs

section CharPPrimitive
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
/-- Over a reduced commutative ring of characteristic `p`, `frobeniusMap R p` is injective. -/
theorem frobeniusMap_injective [CharP R p] [IsReduced R] :
    Function.Injective (frobeniusMap R p) :=
  HahnSeries.mapRingHom_injective (frobenius_inj R p)

/-- The **characteristic-`p` normalized primitive** `ℐ_p : R⸨X⸩ →ₗ[R] R⸨X⸩`, defined
coefficientwise by `[X^n](ℐ_p f) = ι_p(n) * [X^{n - 1}] f` where `ι_p(n) ∈ R` is the natural cast
of the modular inverse `(n : ZMod p)⁻¹.val` (`0` when `p ∣ n`). -/
noncomputable def charPPrimitive : R⸨X⸩ →ₗ[R] R⸨X⸩ where
  toFun f := ofSuppBddBelow (fun n : ℤ ↦ ((n : ZMod p)⁻¹.val : R) * f.coeff (n - 1)) <| by
    refine ⟨f.order + 1, fun n hn ↦ ?_⟩
    rw [Function.mem_support] at hn; by_contra hlt
    exact hn (by rw [coeff_eq_zero_of_lt_order (by omega), mul_zero])
  map_add' f g := by ext n; simp [mul_add]
  map_smul' r f := by ext n; simp [mul_left_comm]

/-- Explicit unfolding of `charPPrimitive` via `ofSuppBddBelow` and `ZMod` modular inverses. -/
theorem charPPrimitive_def (f : R⸨X⸩) :
    charPPrimitive R p f =
      ofSuppBddBelow (fun n : ℤ ↦ ((n : ZMod p)⁻¹.val : R) * f.coeff (n - 1))
        ⟨f.order + 1, fun n hn ↦ by
          rw [Function.mem_support] at hn; by_contra hlt
          exact hn (by rw [coeff_eq_zero_of_lt_order (by omega), mul_zero])⟩ := by rfl

/-- Coefficient formula `[X^n](ℐ_p f) = ι_p(n) * [X^{n - 1}] f` for `charPPrimitive`. -/
@[simp, grind =] theorem coeff_charPPrimitive (f : R⸨X⸩) (n : ℤ) :
    (charPPrimitive R p f).coeff n = ((n : ZMod p)⁻¹.val : R) * f.coeff (n - 1) := by
  rw [charPPrimitive_def]; exact congrFun coeff_ofSuppBddBelow n

/-- At exponents divisible by `p`, the coefficient of `charPPrimitive R p f` vanishes. -/
theorem coeff_charPPrimitive_of_dvd (f : R⸨X⸩) {n : ℤ} (hn : (p : ℤ) ∣ n) :
    (charPPrimitive R p f).coeff n = 0 := by
  have hz : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn; simp [hz]

/-- Action of `charPPrimitive R p` on a single monomial `a X^m`. -/
@[simp] theorem charPPrimitive_single (m : ℤ) (a : R) :
    charPPrimitive R p (single m a) = single (m + 1) ((((m + 1 : ℤ) : ZMod p)⁻¹.val : R) * a) := by
  ext n; rw [coeff_charPPrimitive]
  by_cases hn : n = m + 1
  · subst hn; simp
  · rw [coeff_single_of_ne (by omega : n - 1 ≠ m), mul_zero, coeff_single_of_ne hn]
end CharPPrimitive

/-! ### Frobenius Power Law, Exact Kernel and Image of `D`, and Wilson--Cartier Identity -/
section KerSubalgebra
variable (R : Type*) [CommRing R]
/-- The kernel `{f : R⸨X⸩ | derivative R f = 0}` of formal differentiation bundled as an
`R`-subalgebra of `R⸨X⸩`. -/
noncomputable def kerDerivativeSubalgebra : Subalgebra R R⸨X⸩ where
  carrier := {f | derivative R f = 0}
  mul_mem' {f g} hf hg := by
    change derivative R (f * g) = 0; rw [derivative_mul, hf, hg, zero_mul, mul_zero, add_zero]
  one_mem' := by
    simpa only [Set.mem_ofPred_eq, TauCeti.laurentSeriesDerivation_apply] using
      (TauCeti.laurentSeriesDerivation R).map_one_eq_zero
  add_mem' {f g} hf hg := by
    change derivative R (f + g) = 0; rw [map_add, hf, hg, add_zero]
  zero_mem' := map_zero (derivative R)
  algebraMap_mem' r := by
    simpa only [Set.mem_ofPred_eq, TauCeti.laurentSeriesDerivation_apply] using
      (TauCeti.laurentSeriesDerivation R).map_algebraMap r

variable {R} in
/-- Membership in `kerDerivativeSubalgebra R` holds iff `derivative R f = 0`. -/
@[simp, grind =] theorem mem_kerDerivativeSubalgebra_iff {f : R⸨X⸩} :
    f ∈ kerDerivativeSubalgebra R ↔ derivative R f = 0 := Iff.rfl
end KerSubalgebra

section KerImWilson
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
private theorem intCast_mul_zmod_inv_val (n : ℤ) :
    (n : R) * ((n : ZMod p)⁻¹.val : R) = if (p : ℤ) ∣ n then 0 else 1 := by
  by_cases hdvd : (p : ℤ) ∣ n
  · rw [ite_eq_left hdvd]
    have hz : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd; simp [hz]
  · rw [ite_eq_right hdvd]
    have hne : (n : ZMod p) ≠ 0 := fun h ↦ hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h)
    have hz : (n : ZMod p) * ((n : ZMod p)⁻¹.val : ZMod p) = 1 := by
      rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hne]
    simpa only [map_mul, map_intCast, map_natCast, map_one] using
      congrArg (ZMod.castHom (dvd_refl p) R) hz

/-- **Universal Frobenius-expansion power formula**: over any commutative ring `R` of prime
characteristic `p`, every Laurent series `f : R⸨X⸩` satisfies
`f ^ p = expand R ⟨p, hp.pos⟩ (frobeniusMap R p f)`. -/
theorem pow_char_eq_expand_frobeniusMap (f : R⸨X⸩) :
    f ^ p = expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) (frobeniusMap R p f) := by
  have hp : Nat.Prime p := Fact.out
  set dp : ℕ+ := ⟨p, hp.pos⟩
  set fp := f.powerSeriesPart
  have hf : single f.order (1 : R) * (fp : R⸨X⸩) = f := single_order_mul_powerSeriesPart f
  conv_lhs => rw [← hf]
  conv_rhs => rw [← hf]
  rw [mul_pow, single_pow, one_pow, map_mul, map_mul, ← PowerSeries.coe_pow,
    ← PowerSeries.map_frobenius_expand p hp.ne_zero]
  have hcoe :
      ((PowerSeries.map (frobenius R p) (PowerSeries.expand dp dp.ne_zero fp) : R⟦X⟧) : R⸨X⸩) =
        expand R dp (frobeniusMap R p (fp : R⸨X⸩)) := by
    rw [← frobeniusMap_expand, expand_coe dp fp, frobeniusMap_coe]
  change single (p • f.order) 1 *
      ((PowerSeries.map (frobenius R p) (PowerSeries.expand dp dp.ne_zero fp) : R⟦X⟧) : R⸨X⸩) = _
  rw [hcoe, frobeniusMap_single, one_pow, expand_single, nsmul_eq_mul]; rfl

/-- **Frobenius linearity of the differential Cartier operator**: over any commutative ring `R` of
prime characteristic `p`, `𝒞_p(f ^ p * g) = Φ_{R⸨X⸩}(f) * 𝒞_p(g)`. -/
theorem diffCartier_pow_char_mul (f g : R⸨X⸩) :
    diffCartier R p (f ^ p * g) = frobeniusMap R p f * diffCartier R p g := by
  rw [pow_char_eq_expand_frobeniusMap R p f, diffCartier_expand_mul]

/-- The differential Cartier operator vanishes on `p`-th powers `f ^ p` in characteristic `p`. -/
@[simp] theorem diffCartier_pow_char (f : R⸨X⸩) : diffCartier R p (f ^ p) = 0 := by
  rw [pow_char_eq_expand_frobeniusMap R p f, diffCartier_expand]

variable {R} in
/-- Over any commutative ring `R` of prime characteristic `p`, `derivative R f = 0` if and only if
`f.coeff n = 0` whenever `¬ (p : ℤ) ∣ n`. -/
theorem derivative_eq_zero_iff_forall_not_dvd_coeff_eq_zero {f : R⸨X⸩} :
    derivative R f = 0 ↔ ∀ n : ℤ, ¬ (p : ℤ) ∣ n → f.coeff n = 0 := by
  rw [derivative_eq_zero_iff]
  refine ⟨fun h n hndvd ↦ ?_, fun h n ↦ ?_⟩
  · have hmul : (n : R) * f.coeff n = 0 := by simpa only [zsmul_eq_mul] using h n
    have hinv := congrArg (((n : ZMod p)⁻¹.val : R) * ·) hmul
    rw [mul_zero, ← mul_assoc, mul_comm ((n : ZMod p)⁻¹.val : R) (n : R),
      intCast_mul_zmod_inv_val R p n, ite_eq_right hndvd, one_mul] at hinv
    exact hinv
  · by_cases hdvd : (p : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, zero_mul]
    · rw [h n hdvd, smul_zero]

variable {R} in
/-- Over any commutative ring `R` of prime characteristic `p`, `derivative R f = 0` if and only if
`f` lies in `(expand R ⟨p, hp.pos⟩).range`. -/
theorem derivative_eq_zero_iff_mem_range_expand {f : R⸨X⸩} :
    derivative R f = 0 ↔ f ∈ (expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+)).range := by
  set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
  rw [derivative_eq_zero_iff_forall_not_dvd_coeff_eq_zero p, mem_range_expand_iff dp]
  exact ⟨fun h n hn ↦ by_contra fun hndvd ↦ (mem_support _ _).mp hn (h n hndvd),
    fun h n hndvd ↦ by_contra fun hne ↦ hndvd (h n ((mem_support _ _).mpr hne))⟩

/-- As `R`-submodules of `R⸨X⸩`, `ker (derivative R) = range (expandLinearMap R ⟨p, hp.pos⟩)`. -/
theorem ker_derivative_eq_range_expandLinearMap :
    LinearMap.ker (derivative R : R⸨X⸩ →ₗ[R] R⸨X⸩) =
      LinearMap.range (expandLinearMap R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+)) := by
  set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
  ext f
  rw [LinearMap.mem_ker, derivative_eq_zero_iff_mem_range_expand p, LinearMap.mem_range,
    AlgHom.mem_range]
  exact exists_congr fun g ↦ by rw [expandLinearMap_apply R dp g]

/-- As `R`-subalgebras of `R⸨X⸩`, `kerDerivativeSubalgebra R = (expand R ⟨p, hp.pos⟩).range`. -/
theorem kerDerivativeSubalgebra_eq_range_expand :
    kerDerivativeSubalgebra R = (expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+)).range := by
  ext f; exact derivative_eq_zero_iff_mem_range_expand p

/-- Explicit `R`-algebra isomorphism `E_p : R⸨X⸩ ≃ₐ[R] kerDerivativeSubalgebra R` with inverse
`Λ_{p, 0} = contract ⟨p, hp.pos⟩ · ⟨0, hp.pos⟩`. -/
noncomputable def expandKerDerivativeAlgEquiv :
    R⸨X⸩ ≃ₐ[R] kerDerivativeSubalgebra R where
  toFun f := ⟨expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f,
    (derivative_eq_zero_iff_mem_range_expand p).mpr ⟨f, rfl⟩⟩
  invFun g := contract (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) g.1
    ⟨0, (Fact.out : Nat.Prime p).pos⟩
  left_inv f := by
    set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
    have h0 : (⟨0, (Fact.out : Nat.Prime p).pos⟩ : Fin dp) = 0 := rfl
    change contract dp (expand R dp f) ⟨0, (Fact.out : Nat.Prime p).pos⟩ = f
    rw [h0, contract_expand, ite_eq_left rfl]
  right_inv g := by
    set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
    have h0 : (⟨0, (Fact.out : Nat.Prime p).pos⟩ : Fin dp) = 0 := rfl
    obtain ⟨f, hf⟩ := (derivative_eq_zero_iff_mem_range_expand p).mp g.2
    ext1
    change expand R dp (contract dp g.1 ⟨0, (Fact.out : Nat.Prime p).pos⟩) = g.1
    change expand R dp f = g.1 at hf
    rw [← hf, h0, contract_expand, ite_eq_left rfl]
  map_mul' _ _ := by ext1; exact map_mul _ _ _
  map_add' _ _ := by ext1; exact map_add _ _ _
  commutes' r := by ext1; exact AlgHom.commutes _ r

/-- The underlying Laurent series of `expandKerDerivativeAlgEquiv R p f` is `E_p(f)`. -/
@[simp, grind =] theorem coe_expandKerDerivativeAlgEquiv (f : R⸨X⸩) :
    (expandKerDerivativeAlgEquiv R p f : R⸨X⸩) =
      expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f := by rfl

/-- The inverse of `expandKerDerivativeAlgEquiv R p` applies the `0`-th congruence contraction
`Λ_{p, 0}`. -/
@[simp, grind =] theorem expandKerDerivativeAlgEquiv_symm_apply (g : kerDerivativeSubalgebra R) :
    (expandKerDerivativeAlgEquiv R p).symm g =
      contract (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) g.1 ⟨0, (Fact.out : Nat.Prime p).pos⟩ := by
  rfl

/-- **Right homotopy identity for `charPPrimitive`**:
`D(ℐ_p f) = f - X^{p - 1} E_p(𝒞_p f)` for every `f : R⸨X⸩`. -/
theorem derivative_charPPrimitive (f : R⸨X⸩) :
    derivative R (charPPrimitive R p f) =
      f - single ((p - 1 : ℕ) : ℤ) (1 : R) *
        expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) (diffCartier R p f) := by
  have hp : Nat.Prime p := Fact.out
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by simpa using Int.ofNat_sub hp.pos
  set dp : ℕ+ := ⟨p, hp.pos⟩
  ext m
  have hcast : ((m + 1 : ℤ) : R) = (m : R) + 1 := by push_cast; rfl
  rw [coeff_derivative, coeff_charPPrimitive, add_sub_cancel_right, zsmul_eq_mul, ← mul_assoc,
    Int.cast_add, Int.cast_one, ← hcast, intCast_mul_zmod_inv_val R p (m + 1),
    HahnSeries.coeff_sub, coeff_single_mul, one_mul]
  by_cases hdvd : (p : ℤ) ∣ m + 1
  · obtain ⟨k, hk⟩ := hdvd
    have hm : m - ((p - 1 : ℕ) : ℤ) = (dp : ℤ) * (k - 1) := by
      change m - ((p - 1 : ℕ) : ℤ) = (p : ℤ) * (k - 1); rw [hsub]; linear_combination hk
    have hmk : (p : ℤ) * (k - 1) + (p - 1 : ℕ) = m := by rw [hsub]; linear_combination -hk
    rw [ite_eq_left ⟨k, hk⟩, zero_mul, hm, coeff_expand_mul, coeff_diffCartier, hmk, sub_self]
  · have hndvd : ¬ (dp : ℤ) ∣ m - ((p - 1 : ℕ) : ℤ) := fun ⟨k, hk⟩ ↦ hdvd <| by
      refine ⟨k + 1, ?_⟩
      change m - ((p - 1 : ℕ) : ℤ) = (p : ℤ) * k at hk; rw [hsub] at hk; linear_combination hk
    rw [ite_eq_right hdvd, one_mul, coeff_expand_of_not_dvd dp _ hndvd, sub_zero]

/-- **Left homotopy identity for `charPPrimitive`**:
`ℐ_p(D f) = f - E_p(Λ_{p, 0} f)` for every `f : R⸨X⸩`. -/
theorem charPPrimitive_derivative (f : R⸨X⸩) :
    charPPrimitive R p (derivative R f) =
      f - expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+)
        (contract (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) f
          ⟨0, (Fact.out : Nat.Prime p).pos⟩) := by
  have hp : Nat.Prime p := Fact.out
  set dp : ℕ+ := ⟨p, hp.pos⟩
  ext n
  rw [coeff_charPPrimitive, coeff_derivative_sub_one, zsmul_eq_mul, ← mul_assoc,
    mul_comm ((n : ZMod p)⁻¹.val : R) (n : R), intCast_mul_zmod_inv_val R p n,
    HahnSeries.coeff_sub]
  by_cases hdvd : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [ite_eq_left ⟨k, rfl⟩, zero_mul]
    change 0 = f.coeff ((p : ℤ) * k) -
      (expand R dp (contract dp f ⟨0, hp.pos⟩)).coeff ((dp : ℤ) * k)
    rw [coeff_expand_mul, coeff_contract]; simp [dp]
  · have hndvd : ¬ (dp : ℤ) ∣ n := hdvd
    rw [ite_eq_right hdvd, one_mul, coeff_expand_of_not_dvd dp _ hndvd, sub_zero]

/-- `diffCartier R p` vanishes identically on formal derivatives. -/
theorem diffCartier_derivative (f : R⸨X⸩) : diffCartier R p (derivative R f) = 0 := by
  ext k
  rw [coeff_diffCartier_eq_mul_add_one_sub_one, coeff_derivative_sub_one, HahnSeries.coeff_zero,
    zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, zero_mul]

/-- `diffCartier R p` vanishes on the first Hasse derivative `hasseDeriv R 1 f`. -/
@[simp] theorem diffCartier_hasseDeriv_one (f : R⸨X⸩) :
    diffCartier R p (hasseDeriv R 1 f) = 0 :=
  diffCartier_derivative R p f

variable {R} in
/-- **Exactness of `R⸨X⸩ →[D] R⸨X⸩ →[𝒞_p] R⸨X⸩`**: over any commutative ring `R` of prime
characteristic `p`, `f` lies in `LinearMap.range (derivative R)` iff `diffCartier R p f = 0`. -/
theorem mem_range_derivative_iff_diffCartier_eq_zero {f : R⸨X⸩} :
    f ∈ LinearMap.range (derivative R : R⸨X⸩ →ₗ[R] R⸨X⸩) ↔ diffCartier R p f = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ diffCartier_derivative R p g, fun hf ↦ ⟨charPPrimitive R p f, ?_⟩⟩
  rw [derivative_charPPrimitive R p f, hf, map_zero, mul_zero, sub_zero]

/-- Over any commutative ring `R` of prime characteristic `p`,
`LinearMap.range (derivative R) = LinearMap.ker (diffCartier R p)`. -/
theorem range_derivative_eq_ker_diffCartier :
    LinearMap.range (derivative R : R⸨X⸩ →ₗ[R] R⸨X⸩) = LinearMap.ker (diffCartier R p) := by
  ext f; exact mem_range_derivative_iff_diffCartier_eq_zero p

variable {R} in
/-- Coefficientwise characterization of `LinearMap.range (derivative R)` in prime characteristic
`p`: `f` is a formal derivative iff `f.coeff ((p : ℤ) * k - 1) = 0` for every `k : ℤ`. -/
theorem mem_range_derivative_iff_forall_coeff_mul_sub_one_eq_zero {f : R⸨X⸩} :
    f ∈ LinearMap.range (derivative R : R⸨X⸩ →ₗ[R] R⸨X⸩) ↔
      ∀ k : ℤ, f.coeff ((p : ℤ) * k - 1) = 0 := by
  rw [mem_range_derivative_iff_diffCartier_eq_zero p, HahnSeries.ext_iff, funext_iff]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (k - 1)
    rwa [coeff_diffCartier_eq_mul_add_one_sub_one, sub_add_cancel, HahnSeries.coeff_zero] at hk
  · rw [coeff_diffCartier_eq_mul_add_one_sub_one, HahnSeries.coeff_zero]
    exact h (k + 1)

/-- **Internal direct-sum decomposition `R⸨X⸩ = im(D) ⊕ X^{p - 1} im(E_p)`**: over any
commutative ring `R` of prime characteristic `p`, `LinearMap.range (derivative R)` and
`LinearMap.range (mulLeft (X^{p - 1}) ∘ₗ expandLinearMap R ⟨p, hp.pos⟩)` are complementary
`R`-submodules of `R⸨X⸩`. -/
theorem isCompl_range_derivative_mulLeft_single_expand :
    IsCompl (LinearMap.range (derivative R : R⸨X⸩ →ₗ[R] R⸨X⸩))
      (LinearMap.range
        (LinearMap.mulLeft R (single ((p - 1 : ℕ) : ℤ) (1 : R)) ∘ₗ
          expandLinearMap R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+))) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro f ⟨hf_der, ⟨g, rfl⟩⟩
    have hc : diffCartier R p
        (single ((p - 1 : ℕ) : ℤ) (1 : R) *
          expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) g) = 0 :=
      (mem_range_derivative_iff_diffCartier_eq_zero p).mp hf_der
    rw [diffCartier_single_pred_mul_expand] at hc; simp [hc]
  · rw [eq_top_iff]; intro f _
    have hsplit : f = derivative R (charPPrimitive R p f) +
        single ((p - 1 : ℕ) : ℤ) (1 : R) *
          expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) (diffCartier R p f) := by
      rw [derivative_charPPrimitive R p f, sub_add_cancel]
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨charPPrimitive R p f, rfl⟩ ⟨diffCartier R p f, rfl⟩

private theorem coeff_iterate_derivative_prod (k : ℕ) (f : R⸨X⸩) (m : ℤ) :
    ((derivative R)^[k] f).coeff m =
      ((∏ j ∈ range k, (m + 1 + (j : ℤ))) : ℤ) • f.coeff (m + k) := by
  induction k generalizing f m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (derivative R f) m, coeff_derivative,
      prod_range_succ, smul_smul, show m + (k : ℤ) + 1 = m + 1 + (k : ℤ) by ring,
      show m + ((k + 1 : ℕ) : ℤ) = m + 1 + (k : ℤ) by push_cast; ring]

private theorem prod_range_pred_prime_charP (m : ℤ) :
    (((∏ j ∈ range (p - 1), (m + 1 + (j : ℤ))) : ℤ) : R) =
      if (p : ℤ) ∣ m then -1 else 0 := by
  have hp : Nat.Prime p := Fact.out
  have hp1 : 1 ≤ p := hp.pos
  split_ifs with hdvd
  · have hm0 : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd
    have hprod : (((∏ j ∈ range (p - 1), (m + 1 + (j : ℤ))) : ℤ) : ZMod p) = -1 := by
      push_cast; simp only [hm0, zero_add]
      have heq : (∏ x ∈ range (p - 1), (1 + (x : ZMod p))) =
          ∏ x ∈ Ico 1 p, (x : ZMod p) := by
        refine prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro i _ j _ hij; omega
        · intro b hb; rw [mem_Ico] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
        · intro j _; push_cast; ring
      rw [heq, ZMod.prod_Ico_one_prime]
    simpa only [map_intCast, map_neg, map_one] using congrArg (ZMod.castHom (dvd_refl p) R) hprod
  · have hm0 : (m : ZMod p) ≠ 0 := fun h ↦ hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h)
    have hprod : (((∏ j ∈ range (p - 1), (m + 1 + (j : ℤ))) : ℤ) : ZMod p) = 0 := by
      push_cast; refine prod_eq_zero_iff.mpr ?_
      let z : ZMod p := -(m : ZMod p)
      have hz0 : z ≠ 0 := neg_ne_zero.mpr hm0
      have hzv : 1 ≤ z.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz0 ((ZMod.val_eq_zero z).mp h)
      have hzv_lt : z.val < p := z.val_lt
      refine ⟨z.val - 1, mem_range.mpr (by omega), ?_⟩
      have hcast : (1 : ZMod p) + ((z.val - 1 : ℕ) : ZMod p) = z := by
        calc (1 : ZMod p) + ((z.val - 1 : ℕ) : ZMod p)
            = ((1 + (z.val - 1) : ℕ) : ZMod p) := by push_cast; rfl
          _ = (z.val : ZMod p) := by rw [show 1 + (z.val - 1) = z.val by omega]
          _ = z := ZMod.natCast_zmod_val z
      rw [add_assoc, hcast]; simp [z]
    simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom (dvd_refl p) R) hprod

/-- **Wilson--Cartier `(p - 1)`-fold derivative identity**: over any commutative ring `R` of prime
characteristic `p`, `(derivative R)^[p - 1] f = -expand R ⟨p, hp.pos⟩ (diffCartier R p f)`. -/
theorem iterate_pred_derivative_eq_neg_expand_diffCartier (f : R⸨X⸩) :
    (derivative R)^[p - 1] f =
      -expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) (diffCartier R p f) := by
  have hp : Nat.Prime p := Fact.out
  set dp : ℕ+ := ⟨p, hp.pos⟩
  ext m
  rw [coeff_iterate_derivative_prod, zsmul_eq_mul, prod_range_pred_prime_charP R p m,
    HahnSeries.coeff_neg]
  by_cases hdvd : (p : ℤ) ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    rw [ite_eq_left ⟨k, rfl⟩, neg_one_mul]
    change -f.coeff ((p : ℤ) * k + (p - 1 : ℕ)) =
      -(expand R dp (diffCartier R p f)).coeff ((dp : ℤ) * k)
    rw [coeff_expand_mul, coeff_diffCartier]
  · have hndvd : ¬ (dp : ℤ) ∣ m := hdvd
    rw [ite_eq_right hdvd, zero_mul, coeff_expand_of_not_dvd dp _ hndvd, neg_zero]

/-- Over any commutative ring `R` of prime characteristic `p`, the `p`-th iterate of `derivative R`
vanishes on every Laurent series. -/
@[simp] theorem iterate_derivative_char_eq_zero (f : R⸨X⸩) : (derivative R)^[p] f = 0 := by
  have hp : 1 ≤ p := (Fact.out : Nat.Prime p).pos
  have hexp : derivative R
      (expand R (⟨p, (Fact.out : Nat.Prime p).pos⟩ : ℕ+) (diffCartier R p f)) = 0 :=
    (derivative_eq_zero_iff_mem_range_expand p).mpr ⟨diffCartier R p f, rfl⟩
  rw [← Nat.sub_add_cancel hp, Function.iterate_succ_apply',
    iterate_pred_derivative_eq_neg_expand_diffCartier R p f, map_neg, hexp, neg_zero]

/-- In `Module.End R R⸨X⸩`, `(derivative R) ^ p = 0` when `R` has prime characteristic `p`. -/
@[simp] theorem derivative_pow_char : (derivative R : Module.End R R⸨X⸩) ^ p = 0 := by
  ext1 f
  rw [_root_.pow_apply_eq_iterate, iterate_derivative_char_eq_zero R p f, LinearMap.zero_apply]
end KerImWilson

/-!
### Cartier's Logarithmic Derivative Theorem

Over any commutative ring `R` of prime characteristic `p`, we prove the equivalence
`diffCartier_eq_frobeniusMap_iff_iterate_pred_derivative_add_pow_eq_zero` and the forward Cartier
laws for logarithmic derivatives of Laurent units. Over a field `K` of prime characteristic `p`,
we establish the converse and the full three-way equivalence `tfae_mem_range_dlog`.
-/
section CartierDlog
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
private theorem derivative_mem_derivationLieAlgebra :
    (derivative R : Module.End R R⸨X⸩) ∈ TauCeti.derivationLieAlgebra R R⸨X⸩ := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro x y; rw [derivative_mul]

variable {R} in
/-- Over any commutative ring `R` of prime characteristic `p`, `𝒞_p g = Φ_{R⸨X⸩} g` if and only if
`D^[p - 1] g + g ^ p = 0`. -/
theorem diffCartier_eq_frobeniusMap_iff_iterate_pred_derivative_add_pow_eq_zero (g : R⸨X⸩) :
    diffCartier R p g = frobeniusMap R p g ↔ (derivative R)^[p - 1] g + g ^ p = 0 := by
  set dp : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩
  rw [iterate_pred_derivative_eq_neg_expand_diffCartier R p g,
    pow_char_eq_expand_frobeniusMap R p g, neg_add_eq_zero,
    (expand_injective (R := R) dp).eq_iff]

/-- **Cartier's Differential Equation for Logarithmic Derivatives**: over any commutative ring `R`
of prime characteristic `p`, every Laurent unit `u : R⸨X⸩ˣ` satisfies
`(derivative R)^[p - 1] (dlog u) + (dlog u) ^ p = 0`. -/
@[simp] theorem iterate_pred_derivative_dlog_add_pow (u : R⸨X⸩ˣ) :
    (derivative R)^[p - 1] (dlog u) + dlog u ^ p = 0 := by
  have haux : ∀ (m : Module R R⸨X⸩), m = (inferInstance : Algebra R R⸨X⸩).toModule →
      ∀ (δ : @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m),
        (δ : R⸨X⸩ → R⸨X⸩)^[p] (u : R⸨X⸩) = 0 →
        (δ : R⸨X⸩ → R⸨X⸩)^[p - 1] ((↑u⁻¹ : R⸨X⸩) * δ u) + ((↑u⁻¹ : R⸨X⸩) * δ u) ^ p = 0 := by
    rintro _ rfl δ hδp
    have h1 := δ.add_mulLeft_logDeriv_pow_expChar_pow_one p 1 u
    rw [pow_one, Derivation.powExpCharPow_apply, pow_one, hδp, mul_zero] at h1
    rw [← δ.toLinearMap_add_mulLeft_pow_char_one p ((↑u⁻¹ : R⸨X⸩) * δ u), h1]
  have hmod : (inferInstance : Module R R⸨X⸩) = (inferInstance : Algebra R R⸨X⸩).toModule :=
    Module.ext <| funext fun r ↦ funext fun f ↦
      (TauCeti.laurentSeries_algebraMap_mul_eq_smul r f).symm
  have hfn : (TauCeti.laurentSeriesDerivation R : R⸨X⸩ → R⸨X⸩) = derivative R :=
    funext (TauCeti.laurentSeriesDerivation_apply R)
  have hdlog : dlog u = (↑u⁻¹ : R⸨X⸩) * TauCeti.laurentSeriesDerivation R u := by
    rw [dlog_def, mul_comm, TauCeti.laurentSeriesDerivation_apply]
  rw [hdlog, ← hfn]
  exact haux _ hmod (TauCeti.laurentSeriesDerivation R)
    (by rw [hfn]; exact iterate_derivative_char_eq_zero R p (u : R⸨X⸩))

/-- **Cartier Fixed-Point Law for Logarithmic Derivatives**: over any commutative ring `R` of prime
characteristic `p`, every Laurent unit `u : R⸨X⸩ˣ` satisfies
`diffCartier R p (dlog u) = frobeniusMap R p (dlog u)`. -/
@[simp] theorem diffCartier_dlog (u : R⸨X⸩ˣ) :
    diffCartier R p (dlog u) = frobeniusMap R p (dlog u) :=
  (diffCartier_eq_frobeniusMap_iff_iterate_pred_derivative_add_pow_eq_zero p (dlog u)).mpr
    (iterate_pred_derivative_dlog_add_pow R p u)
end CartierDlog

section CartierField
variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
private theorem exists_dlog_of_iterate_pred_derivative_add_pow_eq_zero {g : K⸨X⸩}
    (hg : (derivative K)^[p - 1] g + g ^ p = 0) : ∃ u : K⸨X⸩ˣ, dlog u = g := by
  have hp : Nat.Prime p := Fact.out
  let L : Module.End K K⸨X⸩ := (derivative K : Module.End K K⸨X⸩) + LinearMap.mulLeft K g
  have hLp1 : (L ^ p) 1 = 0 := by
    rw [TauCeti.derivationLieAlgebra.add_mulLeft_pow_char_one p
      (derivative_mem_derivationLieAlgebra K) g, hg]
  have hex : ∃ k < p, (L ^ k) 1 ≠ 0 ∧ (L ^ (k + 1)) 1 = 0 := by
    suffices ∀ m : ℕ, (L ^ m) 1 = 0 → 1 ≤ m →
        ∃ k < m, (L ^ k) 1 ≠ 0 ∧ (L ^ (k + 1)) 1 = 0 from this p hLp1 hp.pos
    intro m hm0 hm1; induction m with
    | zero => omega
    | succ m ih =>
      by_cases hLm : (L ^ m) 1 = 0
      · rcases eq_or_ne m 0 with rfl | hm_ne
        · simp at hLm
        · obtain ⟨k, hkm, hkne, hks⟩ := ih hLm (by omega)
          exact ⟨k, by omega, hkne, hks⟩
      · exact ⟨m, lt_add_one m, hLm, hm0⟩
  obtain ⟨k, -, hw_ne, hLw⟩ := hex
  set w : K⸨X⸩ := (L ^ k) 1
  have hLw_eq : derivative K w + g * w = 0 := by
    have h0 : L w = 0 := by rw [← _root_.mul_apply_eq_comp, ← _root_.pow_succ']; exact hLw
    simpa only [L, LinearMap.add_apply, LinearMap.mulLeft_apply] using h0
  have hdw : derivative K w = -(g * w) := eq_neg_of_add_eq_zero_left hLw_eq
  let u : K⸨X⸩ˣ := (Units.mk0 w hw_ne)⁻¹
  refine ⟨u, ?_⟩
  have hu_val : (u : K⸨X⸩) = w⁻¹ := rfl
  have hu_inv : ((u⁻¹ : K⸨X⸩ˣ) : K⸨X⸩) = w := rfl
  rw [dlog_def, hu_val, hu_inv, derivative_inv, hdw]
  field_simp [hw_ne]

/-- **Cartier's Logarithmic Derivative Theorem**: over a field `K` of prime characteristic `p`,
for any Laurent series `g : K⸨X⸩`, the following three conditions are equivalent:
1. `∃ u : K⸨X⸩ˣ, dlog u = g`;
2. `diffCartier K p g = frobeniusMap K p g`;
3. `(derivative K)^[p - 1] g + g ^ p = 0`. -/
theorem tfae_mem_range_dlog (g : K⸨X⸩) :
    List.TFAE
      [∃ u : K⸨X⸩ˣ, dlog u = g,
       diffCartier K p g = frobeniusMap K p g,
       (derivative K)^[p - 1] g + g ^ p = 0] := by
  tfae_have 1 → 2 := fun ⟨u, hu⟩ ↦ hu ▸ diffCartier_dlog K p u
  tfae_have 2 ↔ 3 := diffCartier_eq_frobeniusMap_iff_iterate_pred_derivative_add_pow_eq_zero p g
  tfae_have 3 → 1 := exists_dlog_of_iterate_pred_derivative_add_pow_eq_zero p
  tfae_finish

/-- Over a field `K` of prime characteristic `p`, `g : K⸨X⸩` is the logarithmic derivative of a
unit if and only if `diffCartier K p g = frobeniusMap K p g`. -/
theorem exists_dlog_eq_iff_diffCartier_eq_frobeniusMap (g : K⸨X⸩) :
    (∃ u : K⸨X⸩ˣ, dlog u = g) ↔ diffCartier K p g = frobeniusMap K p g :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ diffCartier_dlog K p u,
   fun h ↦ exists_dlog_of_iterate_pred_derivative_add_pow_eq_zero p
     ((diffCartier_eq_frobeniusMap_iff_iterate_pred_derivative_add_pow_eq_zero p g).mp h)⟩

/-- Over a field `K` of prime characteristic `p`, `g : K⸨X⸩` is the logarithmic derivative of a
unit if and only if `(derivative K)^[p - 1] g + g ^ p = 0`. -/
theorem exists_dlog_eq_iff_iterate_pred_derivative_add_pow_eq_zero (g : K⸨X⸩) :
    (∃ u : K⸨X⸩ˣ, dlog u = g) ↔ (derivative K)^[p - 1] g + g ^ p = 0 :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ iterate_pred_derivative_dlog_add_pow K p u,
   exists_dlog_of_iterate_pred_derivative_add_pow_eq_zero p⟩
end CartierField

/-! ### Non-Vacuity and Separating Witnesses over `ZMod 3` -/
section Witnesses
/-- Over `ZMod 3`, the simple pole `X⁻¹ = single (-1) 1` is a logarithmic derivative
(`dlog (singleUnit (ZMod 3) 1) = single (-1) 1`) and is fixed by `diffCartier (ZMod 3) 3`. -/
theorem exists_dlog_eq_single_neg_one_zmod_three :
    (∃ u : (ZMod 3)⸨X⸩ˣ, dlog u = single (-1) 1) ∧
      diffCartier (ZMod 3) 3 (single (-1) 1) = frobeniusMap (ZMod 3) 3 (single (-1) 1) := by
  have hd : dlog (singleUnit (ZMod 3) 1) = single (-1) 1 := by simp
  exact ⟨⟨singleUnit (ZMod 3) 1, hd⟩, hd ▸ diffCartier_dlog (ZMod 3) 3 (singleUnit (ZMod 3) 1)⟩

/-- Over `ZMod 3`, the double pole `X⁻² = single (-2) 1` has `diffCartier = 0` while
`frobeniusMap = single (-2) 1 ≠ 0`, so it is **not** in the range of `dlog`. -/
theorem not_exists_dlog_eq_single_neg_two_zmod_three :
    diffCartier (ZMod 3) 3 (single (-2) 1) = 0 ∧
      frobeniusMap (ZMod 3) 3 (single (-2) 1) = single (-2) 1 ∧
      ¬ ∃ u : (ZMod 3)⸨X⸩ˣ, dlog u = single (-2) 1 := by
  have hC : diffCartier (ZMod 3) 3 (single (-2) 1) = 0 := by
    rw [diffCartier_single, ite_eq_right]; intro ⟨k, hk⟩; omega
  have hF : frobeniusMap (ZMod 3) 3 (single (-2) 1) = single (-2) 1 := by simp
  refine ⟨hC, hF, ?_⟩
  rw [exists_dlog_eq_iff_diffCartier_eq_frobeniusMap (K := ZMod 3) 3, hC, hF]
  intro h0
  have hc := congrArg (fun f : (ZMod 3)⸨X⸩ ↦ f.coeff (-2)) h0
  simp at hc
end Witnesses

end LaurentSeries
