module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dilated, Sign-Changed, and Parity-Signed Chebyshev Polynomials

Develops classical Chebyshev identities (`T_sq_sub_X_sq_sub_one_mul_U_sq_eq_one`, `T_comp_comm`,
`U_mul_sub_one`), dilated Chebyshev polynomials (`dilatedT`, `dilatedU`, i.e. Vieta–Lucas and
Vieta–Fibonacci polynomials), sign-changed Chebyshev polynomials (`signChangedT`, `signChangedU`,
`signChangedDilatedT`, `signChangedDilatedU`), parity-signed Chebyshev polynomials (`signedT`,
`signedU`, `signedDilatedT`, `signedDilatedU`), matrix power trace identities, and half-argument
composition identities over commutative rings.
-/

public section

open Polynomial

namespace Polynomial.Chebyshev

/-! ### 1. Classical and Dilated Chebyshev Identities -/

section ClassicalAndDilated

variable (R : Type*) [CommRing R]

/-- Pell identity `T_k(X)^2 - (X^2 - 1) * U_{k - 1}(X)^2 = 1`. -/
theorem T_sq_sub_X_sq_sub_one_mul_U_sq_eq_one (k : ℤ) :
    T R k ^ 2 - (X ^ 2 - 1) * U R (k - 1) ^ 2 = 1 := by
  have hcomp := congr_arg (fun p : R[X] ↦ p.comp (2 * X)) (S_sq_add_S_sq R (k - 1))
  simp only [sub_comp, add_comp, pow_comp, mul_comp, one_comp, X_comp, S_comp_two_mul_X] at hcomp
  rw [show k - 1 + 1 = k by ring] at hcomp
  linear_combination hcomp + (T R k + U R k - X * U R (k - 1)) * T_eq_U_sub_X_mul_U R k

/-- Composition commutativity `T_a ∘ T_b = T_b ∘ T_a`. -/
theorem T_comp_comm (a b : ℤ) : (T R a).comp (T R b) = (T R b).comp (T R a) := by
  rw [← T_mul, mul_comm, T_mul]

/-- Dilated first-kind Chebyshev (Vieta–Lucas) polynomial `\mathcal{T}_k(X)`. -/
@[expose] noncomputable def dilatedT (k : ℤ) : R[X] := Polynomial.Chebyshev.C R k

/-- Definitional unfolding of `dilatedT`. -/
theorem dilatedT_def (k : ℤ) : dilatedT R k = Polynomial.Chebyshev.C R k := rfl

/-- Dilated second-kind Chebyshev (Vieta–Fibonacci) polynomial `\mathcal{U}_k(X)`. -/
@[expose] noncomputable def dilatedU (k : ℤ) : R[X] := Polynomial.Chebyshev.S R k

/-- Definitional unfolding of `dilatedU`. -/
theorem dilatedU_def (k : ℤ) : dilatedU R k = Polynomial.Chebyshev.S R k := rfl

@[simp, grind =] theorem dilatedT_zero : dilatedT R 0 = 2 := C_zero R

@[simp, grind =] theorem dilatedT_one : dilatedT R 1 = X := C_one R

@[simp, grind =] theorem dilatedT_neg_one : dilatedT R (-1) = X := C_neg_one R

@[simp, grind =] theorem dilatedT_two : dilatedT R 2 = X ^ 2 - 2 := C_two R

/-- Three-term recurrence for `dilatedT`. -/
theorem dilatedT_add_two (k : ℤ) :
    dilatedT R (k + 2) = X * dilatedT R (k + 1) - dilatedT R k := C_add_two R k

@[simp, grind =] theorem dilatedU_zero : dilatedU R 0 = 1 := S_zero R

@[simp, grind =] theorem dilatedU_one : dilatedU R 1 = X := S_one R

@[simp, grind =] theorem dilatedU_neg_one : dilatedU R (-1) = 0 := S_neg_one R

@[simp, grind =] theorem dilatedU_two : dilatedU R 2 = X ^ 2 - 1 := S_two R

/-- Three-term recurrence for `dilatedU`. -/
theorem dilatedU_add_two (k : ℤ) :
    dilatedU R (k + 2) = X * dilatedU R (k + 1) - dilatedU R k := S_add_two R k

@[simp] theorem map_dilatedT {R' : Type*} [CommRing R'] (f : R →+* R') (k : ℤ) :
    Polynomial.map f (dilatedT R k) = dilatedT R' k := by rw [dilatedT_def, dilatedT_def, map_C]

@[simp] theorem map_dilatedU {R' : Type*} [CommRing R'] (f : R →+* R') (k : ℤ) :
    Polynomial.map f (dilatedU R k) = dilatedU R' k := by rw [dilatedU_def, dilatedU_def, map_S]

/-- Scaling relation `(dilatedT R k).eval (2 * x) = 2 * (T R k).eval x`. -/
theorem dilatedT_eval_two_mul (k : ℤ) (x : R) :
    (dilatedT R k).eval (2 * x) = 2 * (T R k).eval x := by
  simpa [dilatedT_def, eval_comp] using congr_arg (fun p : R[X] ↦ p.eval x) (C_comp_two_mul_X R k)

/-- Scaling relation `(dilatedU R k).eval (2 * x) = (U R k).eval x`. -/
theorem dilatedU_eval_two_mul (k : ℤ) (x : R) :
    (dilatedU R k).eval (2 * x) = (U R k).eval x := by
  simpa [dilatedU_def, eval_comp] using congr_arg (fun p : R[X] ↦ p.eval x) (S_comp_two_mul_X R k)

/-- Scaling relation `\mathcal{T}_k(x) = 2 T_k(x / 2)` over characteristic-zero fields. -/
theorem dilatedT_eval_eq_two_mul_T_half {K : Type*} [Field K] [CharZero K] (k : ℤ) (x : K) :
    (dilatedT K k).eval x = 2 * (T K k).eval (x / 2) := by
  have h := dilatedT_eval_two_mul K k (x / 2); rwa [mul_div_cancel₀ x two_ne_zero] at h

/-- Scaling relation `\mathcal{U}_k(x) = U_k(x / 2)` over characteristic-zero fields. -/
theorem dilatedU_eval_eq_U_half {K : Type*} [Field K] [CharZero K] (k : ℤ) (x : K) :
    (dilatedU K k).eval x = (U K k).eval (x / 2) := by
  have h := dilatedU_eval_two_mul K k (x / 2); rwa [mul_div_cancel₀ x two_ne_zero] at h

/-- Dilated first-kind nesting `\mathcal{T}_{km} = \mathcal{T}_k \circ \mathcal{T}_m`. -/
theorem dilatedT_mul (k m : ℤ) :
    dilatedT R (k * m) = (dilatedT R k).comp (dilatedT R m) := C_mul R k m

private lemma dilatedT_mul_dilatedU (m j : ℤ) :
    dilatedT R m * dilatedU R j = dilatedU R (j + m) + dilatedU R (j - m) := by
  simp only [dilatedT_def, dilatedU_def]
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one => rw [C_one, S_add_one]; ring
  | add_two m ih1 ih2 =>
    linear_combination (norm := ring_nf)
      S R j * C_add_two R m - S_sub_two R (j - m) - S_add_two R (j + m) - ih2 + (X : R[X]) * ih1
  | neg_add_one m ih1 ih2 =>
    linear_combination (norm := ring_nf)
      S R j * C_add_two R (-m - 1) - S_sub_two R (j - (-m - 1)) -
        S_add_two R (j + (-m - 1)) - ih2 + (X : R[X]) * ih1

/-- Dilated second-kind nesting
`\mathcal{U}_{km - 1}(X) = \mathcal{U}_{k - 1}(\mathcal{T}_m(X)) \mathcal{U}_{m - 1}(X)` for
all `k, m : ℕ`. -/
theorem dilatedU_mul_sub_one_nat (k m : ℕ) :
    dilatedU R ((k * m : ℕ) - 1) =
      (dilatedU R ((k : ℤ) - 1)).comp (dilatedT R m) * dilatedU R ((m : ℤ) - 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    have hrec : dilatedU R (((k + 2 : ℕ) : ℤ) - 1) =
        X * dilatedU R (((k + 1 : ℕ) : ℤ) - 1) - dilatedU R ((k : ℤ) - 1) := by
      have h := dilatedU_add_two R ((k : ℤ) - 1)
      rwa [show (k : ℤ) - 1 + 2 = ((k + 2 : ℕ) : ℤ) - 1 by push_cast; ring,
        show (k : ℤ) - 1 + 1 = ((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at h
    have hprod := dilatedT_mul_dilatedU R m (((k + 1) * m : ℕ) - 1)
    rw [show (((k + 1) * m : ℕ) : ℤ) - 1 + (m : ℤ) = (((k + 2) * m : ℕ) : ℤ) - 1 by
        push_cast; ring,
      show (((k + 1) * m : ℕ) : ℤ) - 1 - (m : ℤ) = ((k * m : ℕ) : ℤ) - 1 by
        push_cast; ring] at hprod
    rw [hrec, sub_comp, mul_comp, X_comp, sub_mul, mul_assoc, ← ih2, ← ih1]
    linear_combination -hprod

/-- Dilated second-kind nesting
`\mathcal{U}_{km - 1}(X) = \mathcal{U}_{k - 1}(\mathcal{T}_m(X)) \mathcal{U}_{m - 1}(X)` for
`k, m ≥ 1`. -/
theorem dilatedU_mul_sub_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    dilatedU R ((k * m : ℕ) - 1) =
      (dilatedU R ((k : ℤ) - 1)).comp (dilatedT R m) * dilatedU R ((m : ℤ) - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  exact dilatedU_mul_sub_one_nat R (k' + 1) (m' + 1)

/-- Second-kind Chebyshev nesting `U_{km - 1}(X) = U_{k - 1}(T_m(X)) * U_{m - 1}(X)` for all
`k, m : ℕ`. -/
theorem U_mul_sub_one_nat (k m : ℕ) :
    U R ((k * m : ℕ) - 1) = (U R ((k : ℤ) - 1)).comp (T R m) * U R ((m : ℤ) - 1) := by
  have h := congr_arg (fun p : R[X] ↦ p.comp (2 * X)) (dilatedU_mul_sub_one_nat R k m)
  simp only [dilatedU_def, dilatedT_def, mul_comp, S_comp_two_mul_X] at h
  have hc : (S R ((k : ℤ) - 1)).comp ((C R m).comp (2 * X)) =
      (U R ((k : ℤ) - 1)).comp (T R m) := by
    have h2x : (2 * X : R[X]).comp (T R m) = 2 * T R m := by
      rw [mul_comp, ofNat_comp, X_comp]; norm_num
    rw [C_comp_two_mul_X, ← h2x, ← comp_assoc, S_comp_two_mul_X]
  rwa [comp_assoc, hc] at h

/-- Second-kind Chebyshev nesting `U_{km - 1}(X) = U_{k - 1}(T_m(X)) * U_{m - 1}(X)` for
`k, m ≥ 1`. -/
theorem U_mul_sub_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    U R ((k * m : ℕ) - 1) = (U R ((k : ℤ) - 1)).comp (T R m) * U R ((m : ℤ) - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  exact U_mul_sub_one_nat R (k' + 1) (m' + 1)

end ClassicalAndDilated

/-! ### 2. Sign-Changed and Parity-Signed Chebyshev Families -/

section SignedFamilies

variable (R : Type*) [CommRing R]

private lemma two_step_lin_eq (F G : ℕ → R[X]) (A B : R[X])
    (h0 : F 0 = G 0) (h1 : F 1 = G 1)
    (hF : ∀ k, F (k + 2) = A * F (k + 1) + B * F k)
    (hG : ∀ k, G (k + 2) = A * G (k + 1) + B * G k) (k : ℕ) : F k = G k := by
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih1 ih2 => rw [hF, hG, ih1, ih2]

private lemma map_two_step {R' : Type*} [CommRing R'] (f : R →+* R')
    (F : ℕ → R[X]) (G : ℕ → R'[X]) (A : R[X]) (A' : R'[X])
    (h0 : Polynomial.map f (F 0) = G 0) (h1 : Polynomial.map f (F 1) = G 1)
    (hA : Polynomial.map f A = A')
    (hF : ∀ k, F (k + 2) = A * F (k + 1) + F k)
    (hG : ∀ k, G (k + 2) = A' * G (k + 1) + G k) (k : ℕ) :
    Polynomial.map f (F k) = G k := by
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih1 ih2 => rw [hF, hG, Polynomial.map_add, Polynomial.map_mul, hA, ih1, ih2]

/-- Sign-changed dilated first-kind Chebyshev (Lucas) polynomial `\widebar{\mathcal{T}}_k(X)`. -/
@[expose] noncomputable def signChangedDilatedT : ℕ → R[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * signChangedDilatedT (n + 1) + signChangedDilatedT n

@[simp, grind =] theorem signChangedDilatedT_zero : signChangedDilatedT R 0 = 2 := rfl

@[simp, grind =] theorem signChangedDilatedT_one : signChangedDilatedT R 1 = X := rfl

/-- Three-term recurrence for `signChangedDilatedT`. -/
theorem signChangedDilatedT_add_two (n : ℕ) :
    signChangedDilatedT R (n + 2) =
      X * signChangedDilatedT R (n + 1) + signChangedDilatedT R n := rfl

@[simp, grind =] theorem signChangedDilatedT_two : signChangedDilatedT R 2 = X ^ 2 + 2 := by
  rw [signChangedDilatedT_add_two, signChangedDilatedT_one, signChangedDilatedT_zero]; ring

@[simp] theorem map_signChangedDilatedT {R' : Type*} [CommRing R'] (f : R →+* R') (k : ℕ) :
    Polynomial.map f (signChangedDilatedT R k) = signChangedDilatedT R' k :=
  map_two_step R f (signChangedDilatedT R) (signChangedDilatedT R') X X (by simp) (by simp)
    (by simp) (signChangedDilatedT_add_two R) (signChangedDilatedT_add_two R') k

/-- Sign-changed dilated second-kind Chebyshev (Fibonacci) polynomial
`\widebar{\mathcal{U}}_k(X)`. -/
@[expose] noncomputable def signChangedDilatedU : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * signChangedDilatedU (n + 1) + signChangedDilatedU n

@[simp, grind =] theorem signChangedDilatedU_zero : signChangedDilatedU R 0 = 1 := rfl

@[simp, grind =] theorem signChangedDilatedU_one : signChangedDilatedU R 1 = X := rfl

/-- Three-term recurrence for `signChangedDilatedU`. -/
theorem signChangedDilatedU_add_two (n : ℕ) :
    signChangedDilatedU R (n + 2) =
      X * signChangedDilatedU R (n + 1) + signChangedDilatedU R n := rfl

@[simp, grind =] theorem signChangedDilatedU_two : signChangedDilatedU R 2 = X ^ 2 + 1 := by
  rw [signChangedDilatedU_add_two, signChangedDilatedU_one, signChangedDilatedU_zero]; ring

@[simp] theorem map_signChangedDilatedU {R' : Type*} [CommRing R'] (f : R →+* R') (k : ℕ) :
    Polynomial.map f (signChangedDilatedU R k) = signChangedDilatedU R' k :=
  map_two_step R f (signChangedDilatedU R) (signChangedDilatedU R') X X (by simp) (by simp)
    (by simp) (signChangedDilatedU_add_two R) (signChangedDilatedU_add_two R') k

/-- Sign-changed first-kind Chebyshev polynomial `\widebar{T}_k(X)`. -/
@[expose] noncomputable def signChangedT : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * signChangedT (n + 1) + signChangedT n

@[simp, grind =] theorem signChangedT_zero : signChangedT R 0 = 1 := rfl

@[simp, grind =] theorem signChangedT_one : signChangedT R 1 = X := rfl

/-- Three-term recurrence for `signChangedT`. -/
theorem signChangedT_add_two (n : ℕ) :
    signChangedT R (n + 2) = 2 * X * signChangedT R (n + 1) + signChangedT R n := rfl

@[simp, grind =] theorem signChangedT_two : signChangedT R 2 = 2 * X ^ 2 + 1 := by
  rw [signChangedT_add_two, signChangedT_one, signChangedT_zero]; ring

@[simp] theorem map_signChangedT {R' : Type*} [CommRing R'] (f : R →+* R') (k : ℕ) :
    Polynomial.map f (signChangedT R k) = signChangedT R' k :=
  map_two_step R f (signChangedT R) (signChangedT R') (2 * X) (2 * X) (by simp) (by simp)
    (by simp) (signChangedT_add_two R) (signChangedT_add_two R') k

/-- Sign-changed second-kind Chebyshev polynomial `\widebar{U}_k(X)`. -/
@[expose] noncomputable def signChangedU : ℕ → R[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * signChangedU (n + 1) + signChangedU n

@[simp, grind =] theorem signChangedU_zero : signChangedU R 0 = 1 := rfl

@[simp, grind =] theorem signChangedU_one : signChangedU R 1 = 2 * X := rfl

/-- Three-term recurrence for `signChangedU`. -/
theorem signChangedU_add_two (n : ℕ) :
    signChangedU R (n + 2) = 2 * X * signChangedU R (n + 1) + signChangedU R n := rfl

@[simp, grind =] theorem signChangedU_two : signChangedU R 2 = 4 * X ^ 2 + 1 := by
  rw [signChangedU_add_two, signChangedU_one, signChangedU_zero]; ring

@[simp] theorem map_signChangedU {R' : Type*} [CommRing R'] (f : R →+* R') (k : ℕ) :
    Polynomial.map f (signChangedU R k) = signChangedU R' k :=
  map_two_step R f (signChangedU R) (signChangedU R') (2 * X) (2 * X) (by simp) (by simp)
    (by simp) (signChangedU_add_two R) (signChangedU_add_two R') k

private lemma imag_scale_rec {i : R} (hi : i ^ 2 = -1) (f g : ℕ → R[X]) (c : R[X])
    (h0 : f 0 = (g 0).comp (Polynomial.C (-i) * X))
    (h1 : f 1 = Polynomial.C i * (g 1).comp (Polynomial.C (-i) * X))
    (hf : ∀ n, f (n + 2) = c * f (n + 1) + f n)
    (hg : ∀ n, (g (n + 2)).comp (Polynomial.C (-i) * X) =
      Polynomial.C (-i) * c * (g (n + 1)).comp (Polynomial.C (-i) * X) -
        (g n).comp (Polynomial.C (-i) * X)) (k : ℕ) :
    f k = Polynomial.C (i ^ k) * (g k).comp (Polynomial.C (-i) * X) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simpa using h1
  | more k ih1 ih2 =>
    have hp1 : i ^ (k + 2) * (-i) = i ^ (k + 1) := by
      calc i ^ (k + 2) * (-i) = i ^ k * i ^ 2 * (-i) := by ring
        _ = i ^ k * (-1) * (-i) := by rw [hi]
        _ = i ^ (k + 1) := by ring
    have hp2 : i ^ (k + 2) = -(i ^ k) := by
      calc i ^ (k + 2) = i ^ k * i ^ 2 := by ring
        _ = i ^ k * (-1) := by rw [hi]
        _ = -(i ^ k) := by ring
    rw [hf, ih1, ih2, hg, mul_sub]
    have ha : Polynomial.C (i ^ (k + 2)) * (Polynomial.C (-i) * c *
        (g (k + 1)).comp (Polynomial.C (-i) * X)) =
        c * (Polynomial.C (i ^ (k + 1)) * (g (k + 1)).comp (Polynomial.C (-i) * X)) := by
      calc Polynomial.C (i ^ (k + 2)) * (Polynomial.C (-i) * c *
            (g (k + 1)).comp (Polynomial.C (-i) * X))
          = c * ((Polynomial.C (i ^ (k + 2)) * Polynomial.C (-i)) *
              (g (k + 1)).comp (Polynomial.C (-i) * X)) := by ring
        _ = c * (Polynomial.C (i ^ (k + 1)) *
              (g (k + 1)).comp (Polynomial.C (-i) * X)) := by rw [← map_mul, hp1]
    have hb : Polynomial.C (i ^ (k + 2)) * (g k).comp (Polynomial.C (-i) * X) =
        -(Polynomial.C (i ^ k) * (g k).comp (Polynomial.C (-i) * X)) := by
      rw [hp2, map_neg, neg_mul]
    rw [ha, hb, sub_neg_eq_add]

private lemma C_i_mul_X_comp {i : R} (hi : i ^ 2 = -1) :
    Polynomial.C i * (X : R[X]).comp (Polynomial.C (-i) * X) = X := by
  rw [X_comp, ← mul_assoc, ← map_mul, mul_neg, ← sq, hi, neg_neg, map_one, one_mul]

/-- Algebraic complex scaling `\widebar{\mathcal{T}}_k(X) = i^k \mathcal{T}_k(-i X)` when
`i ^ 2 = -1`. -/
theorem signChangedDilatedT_eq_pow_mul_comp {i : R} (hi : i ^ 2 = -1) (k : ℕ) :
    signChangedDilatedT R k =
      Polynomial.C (i ^ k) * (dilatedT R (k : ℤ)).comp (Polynomial.C (-i) * X) := by
  refine imag_scale_rec R hi (signChangedDilatedT R) (fun n ↦ dilatedT R (n : ℤ)) X
    (by simp) (by simpa using (C_i_mul_X_comp R hi).symm) (signChangedDilatedT_add_two R) ?_ k
  intro n
  have hrec : dilatedT R ((n + 2 : ℕ) : ℤ) =
      X * dilatedT R ((n + 1 : ℕ) : ℤ) - dilatedT R (n : ℤ) := by
    simpa [Nat.cast_add] using dilatedT_add_two R (n : ℤ)
  rw [hrec, sub_comp, mul_comp, X_comp]

/-- Algebraic complex scaling `\widebar{\mathcal{U}}_k(X) = i^k \mathcal{U}_k(-i X)` when
`i ^ 2 = -1`. -/
theorem signChangedDilatedU_eq_pow_mul_comp {i : R} (hi : i ^ 2 = -1) (k : ℕ) :
    signChangedDilatedU R k =
      Polynomial.C (i ^ k) * (dilatedU R (k : ℤ)).comp (Polynomial.C (-i) * X) := by
  refine imag_scale_rec R hi (signChangedDilatedU R) (fun n ↦ dilatedU R (n : ℤ)) X
    (by simp) (by simpa using (C_i_mul_X_comp R hi).symm) (signChangedDilatedU_add_two R) ?_ k
  intro n
  have hrec : dilatedU R ((n + 2 : ℕ) : ℤ) =
      X * dilatedU R ((n + 1 : ℕ) : ℤ) - dilatedU R (n : ℤ) := by
    simpa [Nat.cast_add] using dilatedU_add_two R (n : ℤ)
  rw [hrec, sub_comp, mul_comp, X_comp]

/-- Algebraic complex scaling `\widebar{T}_k(X) = i^k T_k(-i X)` when `i ^ 2 = -1`. -/
theorem signChangedT_eq_pow_mul_comp {i : R} (hi : i ^ 2 = -1) (k : ℕ) :
    signChangedT R k =
      Polynomial.C (i ^ k) * (T R (k : ℤ)).comp (Polynomial.C (-i) * X) := by
  refine imag_scale_rec R hi (signChangedT R) (fun n ↦ T R (n : ℤ)) (2 * X)
    (by simp) (by simpa using (C_i_mul_X_comp R hi).symm) (signChangedT_add_two R) ?_ k
  intro n
  have hrec : T R ((n + 2 : ℕ) : ℤ) = 2 * X * T R ((n + 1 : ℕ) : ℤ) - T R (n : ℤ) := by
    simp [Nat.cast_add]
  rw [hrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]; ring_nf

/-- Algebraic complex scaling `\widebar{U}_k(X) = i^k U_k(-i X)` when `i ^ 2 = -1`. -/
theorem signChangedU_eq_pow_mul_comp {i : R} (hi : i ^ 2 = -1) (k : ℕ) :
    signChangedU R k =
      Polynomial.C (i ^ k) * (U R (k : ℤ)).comp (Polynomial.C (-i) * X) := by
  refine imag_scale_rec R hi (signChangedU R) (fun n ↦ U R (n : ℤ)) (2 * X)
    (by simp) ?_ (signChangedU_add_two R) ?_ k
  · rw [signChangedU_one, Nat.cast_one, U_one, mul_comp, ofNat_comp, X_comp]
    calc 2 * X = 2 * (1 * X) := by ring
      _ = 2 * (Polynomial.C (i * (-i)) * X) := by rw [mul_neg, ← sq, hi, neg_neg, map_one]
      _ = Polynomial.C i * (2 * (Polynomial.C (-i) * X)) := by rw [map_mul]; ring
  · intro n
    have hrec : U R ((n + 2 : ℕ) : ℤ) = 2 * X * U R ((n + 1 : ℕ) : ℤ) - U R (n : ℤ) := by
      simp [Nat.cast_add]
    rw [hrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]; ring_nf

/-- Polynomial complex scaling over `ℂ[X]`:
`\widebar{\mathcal{T}}_k(X) = i^k \mathcal{T}_k(i⁻¹ X)`. -/
theorem signChangedDilatedT_eq_I_pow_mul_comp (k : ℕ) :
    Polynomial.map (algebraMap ℝ ℂ) (signChangedDilatedT ℝ k) =
      Polynomial.C (Complex.I ^ k) *
        (dilatedT ℂ (k : ℤ)).comp (Polynomial.C (Complex.I⁻¹) * X) := by
  rw [map_signChangedDilatedT, signChangedDilatedT_eq_pow_mul_comp ℂ Complex.I_sq k, Complex.inv_I]

/-- Polynomial complex scaling over `ℂ[X]`:
`\widebar{\mathcal{U}}_k(X) = i^k \mathcal{U}_k(i⁻¹ X)`. -/
theorem signChangedDilatedU_eq_I_pow_mul_comp (k : ℕ) :
    Polynomial.map (algebraMap ℝ ℂ) (signChangedDilatedU ℝ k) =
      Polynomial.C (Complex.I ^ k) *
        (dilatedU ℂ (k : ℤ)).comp (Polynomial.C (Complex.I⁻¹) * X) := by
  rw [map_signChangedDilatedU, signChangedDilatedU_eq_pow_mul_comp ℂ Complex.I_sq k, Complex.inv_I]

/-- Polynomial complex scaling over `ℂ[X]`: `\widebar{T}_k(X) = i^k T_k(i⁻¹ X)`. -/
theorem signChangedT_eq_I_pow_mul_comp (k : ℕ) :
    Polynomial.map (algebraMap ℝ ℂ) (signChangedT ℝ k) =
      Polynomial.C (Complex.I ^ k) * (T ℂ (k : ℤ)).comp (Polynomial.C (Complex.I⁻¹) * X) := by
  rw [map_signChangedT, signChangedT_eq_pow_mul_comp ℂ Complex.I_sq k, Complex.inv_I]

/-- Polynomial complex scaling over `ℂ[X]`: `\widebar{U}_k(X) = i^k U_k(i⁻¹ X)`. -/
theorem signChangedU_eq_I_pow_mul_comp (k : ℕ) :
    Polynomial.map (algebraMap ℝ ℂ) (signChangedU ℝ k) =
      Polynomial.C (Complex.I ^ k) * (U ℂ (k : ℤ)).comp (Polynomial.C (Complex.I⁻¹) * X) := by
  rw [map_signChangedU, signChangedU_eq_pow_mul_comp ℂ Complex.I_sq k, Complex.inv_I]

/-- Complex scaling `\widebar{\mathcal{T}}_k(x) = i^k \mathcal{T}_k(x / i)`. -/
theorem signChangedDilatedT_complex_eval (k : ℕ) (x : ℂ) :
    (signChangedDilatedT ℂ k).eval x = Complex.I ^ k * (dilatedT ℂ k).eval (x / Complex.I) := by
  simpa [eval_mul, eval_C, eval_comp, eval_X, div_eq_inv_mul, Complex.inv_I] using
    congr_arg (fun p : ℂ[X] ↦ p.eval x) (signChangedDilatedT_eq_pow_mul_comp ℂ Complex.I_sq k)

/-- Complex scaling `\widebar{\mathcal{U}}_k(x) = i^k \mathcal{U}_k(x / i)`. -/
theorem signChangedDilatedU_complex_eval (k : ℕ) (x : ℂ) :
    (signChangedDilatedU ℂ k).eval x = Complex.I ^ k * (dilatedU ℂ k).eval (x / Complex.I) := by
  simpa [eval_mul, eval_C, eval_comp, eval_X, div_eq_inv_mul, Complex.inv_I] using
    congr_arg (fun p : ℂ[X] ↦ p.eval x) (signChangedDilatedU_eq_pow_mul_comp ℂ Complex.I_sq k)

/-- Complex scaling `\widebar{T}_k(x) = i^k T_k(x / i)`. -/
theorem signChangedT_complex_eval (k : ℕ) (x : ℂ) :
    (signChangedT ℂ k).eval x = Complex.I ^ k * (T ℂ k).eval (x / Complex.I) := by
  simpa [eval_mul, eval_C, eval_comp, eval_X, div_eq_inv_mul, Complex.inv_I] using
    congr_arg (fun p : ℂ[X] ↦ p.eval x) (signChangedT_eq_pow_mul_comp ℂ Complex.I_sq k)

/-- Complex scaling `\widebar{U}_k(x) = i^k U_k(x / i)`. -/
theorem signChangedU_complex_eval (k : ℕ) (x : ℂ) :
    (signChangedU ℂ k).eval x = Complex.I ^ k * (U ℂ k).eval (x / Complex.I) := by
  simpa [eval_mul, eval_C, eval_comp, eval_X, div_eq_inv_mul, Complex.inv_I] using
    congr_arg (fun p : ℂ[X] ↦ p.eval x) (signChangedU_eq_pow_mul_comp ℂ Complex.I_sq k)

/-- Complex scaling `\widebar{\mathcal{T}}_k(x i) = i^k \mathcal{T}_k(x)`. -/
theorem signChangedDilatedT_complex_eval_mul_I (k : ℕ) (x : ℂ) :
    (signChangedDilatedT ℂ k).eval (x * Complex.I) = Complex.I ^ k * (dilatedT ℂ k).eval x := by
  rw [signChangedDilatedT_complex_eval, mul_div_cancel_right₀ x Complex.I_ne_zero]

/-- Complex scaling `\widebar{\mathcal{U}}_k(x i) = i^k \mathcal{U}_k(x)`. -/
theorem signChangedDilatedU_complex_eval_mul_I (k : ℕ) (x : ℂ) :
    (signChangedDilatedU ℂ k).eval (x * Complex.I) = Complex.I ^ k * (dilatedU ℂ k).eval x := by
  rw [signChangedDilatedU_complex_eval, mul_div_cancel_right₀ x Complex.I_ne_zero]

/-- Complex scaling `\widebar{T}_k(x i) = i^k T_k(x)`. -/
theorem signChangedT_complex_eval_mul_I (k : ℕ) (x : ℂ) :
    (signChangedT ℂ k).eval (x * Complex.I) = Complex.I ^ k * (T ℂ k).eval x := by
  rw [signChangedT_complex_eval, mul_div_cancel_right₀ x Complex.I_ne_zero]

/-- Complex scaling `\widebar{U}_k(x i) = i^k U_k(x)`. -/
theorem signChangedU_complex_eval_mul_I (k : ℕ) (x : ℂ) :
    (signChangedU ℂ k).eval (x * Complex.I) = Complex.I ^ k * (U ℂ k).eval x := by
  rw [signChangedU_complex_eval, mul_div_cancel_right₀ x Complex.I_ne_zero]

private lemma neg_one_pow_self_mul (l : ℕ) : (-1 : R[X]) ^ l * (-1 : R[X]) ^ l = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_rec_step (f : ℤ → R[X]) (l n : ℕ)
    (h : f (-(↑(n + 1) : ℤ)) = (-1 : R[X]) ^ l * (2 * X * f (-n) - f (-n + 1))) :
    f (-(↑(n + 1) : ℤ) + 2) =
      2 * X * f (-(↑(n + 1) : ℤ) + 1) - (-1 : R[X]) ^ l * f (-(↑(n + 1) : ℤ)) := by
  rw [show -(↑(n + 1) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring,
    show -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) by push_cast; ring,
    h, ← mul_assoc, neg_one_pow_self_mul]
  ring

private lemma signed_rec_sub_one {S : Type*} [CommRing S] (l : ℕ) (H : ℤ → S[X]) (m : ℤ)
    (hm : H (m + 1) = 2 * X * H m - (-1 : S[X]) ^ l * H (m - 1)) :
    H (m - 1) = (-1 : S[X]) ^ l * (2 * X * H m - H (m + 1)) := by
  have hs : (-1 : S[X]) ^ l * H (m - 1) = 2 * X * H m - H (m + 1) :=
    eq_sub_of_add_eq' (eq_add_of_sub_eq hm.symm).symm
  rw [← hs, ← mul_assoc, neg_one_pow_self_mul, one_mul]

private lemma map_signed_rec {R' : Type*} [CommRing R'] (f : R →+* R')
    (F : ℤ → R[X]) (G : ℤ → R'[X]) (l : ℕ)
    (h0 : Polynomial.map f (F 0) = G 0) (h1 : Polynomial.map f (F 1) = G 1)
    (hF : ∀ k, F (k + 2) = 2 * X * F (k + 1) - (-1 : R[X]) ^ l * F k)
    (hG : ∀ k, G (k + 2) = 2 * X * G (k + 1) - (-1 : R'[X]) ^ l * G k) (k : ℤ) :
    Polynomial.map f (F k) = G k := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => exact h0
  | one => exact h1
  | add_two n ih1 ih2 =>
    rw [hF, hG]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_ofNat, map_X, ih1, ih2]
  | neg_add_one n ih1 ih2 =>
    have h1' := hF (-n - 1)
    have h2' := hG (-n - 1)
    rw [show (-n : ℤ) - 1 + 2 = -n + 1 by ring, show (-n : ℤ) - 1 + 1 = -n by ring] at h1' h2'
    rw [signed_rec_sub_one l F (-n) h1', signed_rec_sub_one l G (-n) h2']
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_ofNat, map_X, ih1, ih2]

/-- Parity-signed first-kind Chebyshev polynomial `T_k^l(X)`. -/
@[expose] noncomputable def signedT (l : ℕ) : ℤ → R[X]
  | 0 => 1
  | 1 => X
  | (n : ℕ) + 2 => 2 * X * signedT l (n + 1) - (-1 : R[X]) ^ l * signedT l n
  | -((n : ℕ) + 1) => (-1 : R[X]) ^ l * (2 * X * signedT l (-n) - signedT l (-n + 1))
  termination_by k => Int.natAbs k + Int.natAbs (k - 1)

@[simp, grind =] theorem signedT_zero (l : ℕ) : signedT R l 0 = 1 := by simp [signedT]

@[simp, grind =] theorem signedT_one (l : ℕ) : signedT R l 1 = X := by simp [signedT]

@[simp, grind =] theorem signedT_neg_one (l : ℕ) : signedT R l (-1) = (-1 : R[X]) ^ l * X := by
  change signedT R l (Int.negSucc 0) = (-1 : R[X]) ^ l * X
  rw [signedT]; simp only [Nat.cast_zero, neg_zero, signedT_zero, mul_one, zero_add, signedT_one]
  ring

/-- Three-term recurrence for `signedT`. -/
theorem signedT_add_two (l : ℕ) :
    ∀ k : ℤ, signedT R l (k + 2) = 2 * X * signedT R l (k + 1) - (-1 : R[X]) ^ l * signedT R l k
  | (n : ℕ) => signedT.eq_3 R l n
  | -(n + 1 : ℕ) => neg_rec_step R (signedT R l) l n
      (by simpa [Int.negSucc_eq] using signedT.eq_4 R l n)

@[simp, grind =] theorem signedT_two (l : ℕ) : signedT R l 2 = 2 * X ^ 2 - (-1 : R[X]) ^ l := by
  have h := signedT_add_two R l 0; simp only [zero_add, signedT_one, signedT_zero] at h
  linear_combination h

@[simp] theorem map_signedT {R' : Type*} [CommRing R'] (f : R →+* R') (l : ℕ) (k : ℤ) :
    Polynomial.map f (signedT R l k) = signedT R' l k :=
  map_signed_rec R f (signedT R l) (signedT R' l) l (by simp) (by simp)
    (signedT_add_two R l) (signedT_add_two R' l) k

/-- Agreement `signedT R l n = T R n` for even `l`. -/
theorem signedT_of_even {l : ℕ} (hl : Even l) (n : ℕ) : signedT R l n = T R n := by
  refine two_step_lin_eq R (fun k ↦ signedT R l k) (fun k ↦ T R k) (2 * X) (-1)
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · push_cast; rw [signedT_add_two, hl.neg_one_pow]; ring
  · push_cast; rw [T_add_two]; ring

/-- Agreement `signedT R l n = signChangedT R n` for odd `l`. -/
theorem signedT_of_odd {l : ℕ} (hl : Odd l) (n : ℕ) : signedT R l n = signChangedT R n := by
  refine two_step_lin_eq R (fun k ↦ signedT R l k) (signChangedT R) (2 * X) 1
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · push_cast; rw [signedT_add_two, hl.neg_one_pow]; ring
  · rw [signChangedT_add_two]; ring

/-- Parity-signed second-kind Chebyshev polynomial `U_k^l(X)`. -/
@[expose] noncomputable def signedU (l : ℕ) : ℤ → R[X]
  | 0 => 1
  | 1 => 2 * X
  | (n : ℕ) + 2 => 2 * X * signedU l (n + 1) - (-1 : R[X]) ^ l * signedU l n
  | -((n : ℕ) + 1) => (-1 : R[X]) ^ l * (2 * X * signedU l (-n) - signedU l (-n + 1))
  termination_by k => Int.natAbs k + Int.natAbs (k - 1)

@[simp, grind =] theorem signedU_zero (l : ℕ) : signedU R l 0 = 1 := by simp [signedU]

@[simp, grind =] theorem signedU_one (l : ℕ) : signedU R l 1 = 2 * X := by simp [signedU]

@[simp, grind =] theorem signedU_neg_one (l : ℕ) : signedU R l (-1) = 0 := by
  change signedU R l (Int.negSucc 0) = 0; rw [signedU]; simp

/-- Three-term recurrence for `signedU`. -/
theorem signedU_add_two (l : ℕ) :
    ∀ k : ℤ, signedU R l (k + 2) = 2 * X * signedU R l (k + 1) - (-1 : R[X]) ^ l * signedU R l k
  | (n : ℕ) => signedU.eq_3 R l n
  | -(n + 1 : ℕ) => neg_rec_step R (signedU R l) l n
      (by simpa [Int.negSucc_eq] using signedU.eq_4 R l n)

@[simp, grind =] theorem signedU_two (l : ℕ) : signedU R l 2 = 4 * X ^ 2 - (-1 : R[X]) ^ l := by
  have h := signedU_add_two R l 0; simp only [zero_add, signedU_one, signedU_zero] at h
  linear_combination h

@[simp] theorem map_signedU {R' : Type*} [CommRing R'] (f : R →+* R') (l : ℕ) (k : ℤ) :
    Polynomial.map f (signedU R l k) = signedU R' l k :=
  map_signed_rec R f (signedU R l) (signedU R' l) l (by simp) (by simp)
    (signedU_add_two R l) (signedU_add_two R' l) k

/-- Agreement `signedU R l n = U R n` for even `l`. -/
theorem signedU_of_even {l : ℕ} (hl : Even l) (n : ℕ) : signedU R l n = U R n := by
  refine two_step_lin_eq R (fun k ↦ signedU R l k) (fun k ↦ U R k) (2 * X) (-1)
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · push_cast; rw [signedU_add_two, hl.neg_one_pow]; ring
  · push_cast; rw [U_add_two]; ring

/-- Agreement `signedU R l n = signChangedU R n` for odd `l`. -/
theorem signedU_of_odd {l : ℕ} (hl : Odd l) (n : ℕ) : signedU R l n = signChangedU R n := by
  refine two_step_lin_eq R (fun k ↦ signedU R l k) (signChangedU R) (2 * X) 1
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · push_cast; rw [signedU_add_two, hl.neg_one_pow]; ring
  · rw [signChangedU_add_two]; ring

/-- Parity-signed dilated first-kind Chebyshev polynomial `\mathcal{T}_k^l(X)`. -/
@[expose] noncomputable def signedDilatedT (l : ℕ) : ℕ → R[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * signedDilatedT l (n + 1) - (-1 : R[X]) ^ l * signedDilatedT l n

@[simp, grind =] theorem signedDilatedT_zero (l : ℕ) : signedDilatedT R l 0 = 2 := rfl

@[simp, grind =] theorem signedDilatedT_one (l : ℕ) : signedDilatedT R l 1 = X := rfl

/-- Three-term recurrence for `signedDilatedT`. -/
theorem signedDilatedT_add_two (l n : ℕ) :
    signedDilatedT R l (n + 2) =
      X * signedDilatedT R l (n + 1) - (-1 : R[X]) ^ l * signedDilatedT R l n := rfl

@[simp, grind =] theorem signedDilatedT_two (l : ℕ) :
    signedDilatedT R l 2 = X ^ 2 - 2 * (-1 : R[X]) ^ l := by
  rw [signedDilatedT_add_two, signedDilatedT_one, signedDilatedT_zero]; ring

@[simp] theorem map_signedDilatedT {R' : Type*} [CommRing R'] (f : R →+* R') (l n : ℕ) :
    Polynomial.map f (signedDilatedT R l n) = signedDilatedT R' l n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    simp only [signedDilatedT_add_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_one, map_X, ih1, ih2]

/-- Agreement `signedDilatedT R l n = dilatedT R n` for even `l`. -/
theorem signedDilatedT_of_even {l : ℕ} (hl : Even l) (n : ℕ) :
    signedDilatedT R l n = dilatedT R n := by
  refine two_step_lin_eq R (signedDilatedT R l) (fun k ↦ dilatedT R k) X (-1)
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · rw [signedDilatedT_add_two, hl.neg_one_pow]; ring
  · push_cast; rw [dilatedT_add_two]; ring

/-- Agreement `signedDilatedT R l n = signChangedDilatedT R n` for odd `l`. -/
theorem signedDilatedT_of_odd {l : ℕ} (hl : Odd l) (n : ℕ) :
    signedDilatedT R l n = signChangedDilatedT R n := by
  refine two_step_lin_eq R (signedDilatedT R l) (signChangedDilatedT R) X 1
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · rw [signedDilatedT_add_two, hl.neg_one_pow]; ring
  · rw [signChangedDilatedT_add_two]; ring

private lemma signedDilatedT_comp_two_mul_X (l k : ℕ) :
    (signedDilatedT R l k).comp (2 * X) = 2 * signedT R l k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    push_cast at ih1 ih2 ⊢
    rw [signedDilatedT_add_two, sub_comp, mul_comp, mul_comp, X_comp, ih2, ih1, signedT_add_two]
    have hpow : (((-1 : R[X]) ^ l).comp (2 * X)) = (-1 : R[X]) ^ l := by simp
    rw [hpow]; ring

/-- Scaling bridge `(signedDilatedT R l k).eval (2 * x) = 2 * (signedT R l k).eval x`. -/
theorem signedDilatedT_eval_two_mul (l k : ℕ) (x : R) :
    (signedDilatedT R l k).eval (2 * x) = 2 * (signedT R l k).eval x := by
  simpa [eval_comp] using
    congr_arg (fun p : R[X] ↦ p.eval x) (signedDilatedT_comp_two_mul_X R l k)

private lemma signedDilatedT_mul_self (l m j : ℕ) (hmj : m ≤ j) :
    signedDilatedT R l m * signedDilatedT R l j =
      signedDilatedT R l (j + m) + ((-1 : R[X]) ^ l) ^ m * signedDilatedT R l (j - m) := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero => simp [two_mul]
  | one =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmj
    rw [signedDilatedT_one, pow_one, show d + 1 - 1 = d by omega,
      show d + 1 + 1 = d + 2 by omega, signedDilatedT_add_two]; ring
  | more m ih1 ih2 =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmj
    have h1 := ih1 (d + (m + 2)) (by omega)
    have h2 := ih2 (d + (m + 2)) (by omega)
    rw [show d + (m + 2) + m = d + 2 * m + 2 by omega,
      show d + (m + 2) - m = d + 2 by omega] at h1
    rw [show d + (m + 2) + (m + 1) = d + 2 * m + 3 by omega,
      show d + (m + 2) - (m + 1) = d + 1 by omega] at h2
    rw [show d + (m + 2) + (m + 2) = d + 2 * m + 4 by omega,
      show d + (m + 2) - (m + 2) = d by omega]
    have hL1 := signedDilatedT_add_two R l (d + 2 * m + 2)
    rw [show d + 2 * m + 2 + 2 = d + 2 * m + 4 by omega,
      show d + 2 * m + 2 + 1 = d + 2 * m + 3 by omega] at hL1
    rw [pow_succ _ (m + 1), pow_succ _ m]
    linear_combination (norm := ring_nf)
      signedDilatedT R l (d + (m + 2)) * signedDilatedT_add_two R l m + (X : R[X]) * h2 -
        (-1 : R[X]) ^ l * h1 - hL1 - ((-1 : R[X]) ^ l) ^ (m + 1) * signedDilatedT_add_two R l d

/-- Parity-signed dilated nesting
`\mathcal{T}_{km}^l = \mathcal{T}_k^{lm} \circ \mathcal{T}_m^l`. -/
theorem signedDilatedT_mul (l k m : ℕ) :
    signedDilatedT R l (k * m) = (signedDilatedT R (l * m) k).comp (signedDilatedT R l m) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    have hprod := signedDilatedT_mul_self R l m ((k + 1) * m) (Nat.le_mul_of_pos_left m (by omega))
    rw [show (k + 1) * m + m = (k + 2) * m by ring,
      show (k + 1) * m - m = k * m by rw [add_mul, one_mul, Nat.add_sub_cancel], ← pow_mul] at hprod
    rw [signedDilatedT_add_two, sub_comp, mul_comp, mul_comp, X_comp, ← ih2, ← ih1]
    have hpow : (((-1 : R[X]) ^ (l * m)).comp (signedDilatedT R l m)) = (-1 : R[X]) ^ (l * m) := by
      simp
    rw [hpow]; linear_combination -hprod

private lemma signedT_mul_int (l k m : ℕ) :
    signedT ℤ l ((k * m : ℕ) : ℤ) = (signedT ℤ (l * m) (k : ℤ)).comp (signedT ℤ l (m : ℤ)) := by
  have h1 := signedDilatedT_comp_two_mul_X ℤ l (k * m)
  have h2 := congr_arg (fun p : ℤ[X] ↦ p.comp (2 * X)) (signedDilatedT_mul ℤ l k m)
  have h2x : (2 * X : ℤ[X]).comp (signedT ℤ l (m : ℤ)) = 2 * signedT ℤ l (m : ℤ) := by
    rw [mul_comp, ofNat_comp, X_comp]; norm_num
  have h3 : ((signedDilatedT ℤ (l * m) k).comp (signedDilatedT ℤ l m)).comp (2 * X) =
      2 * (signedT ℤ (l * m) (k : ℤ)).comp (signedT ℤ l (m : ℤ)) := by
    calc ((signedDilatedT ℤ (l * m) k).comp (signedDilatedT ℤ l m)).comp (2 * X)
        = (signedDilatedT ℤ (l * m) k).comp ((signedDilatedT ℤ l m).comp (2 * X)) :=
          comp_assoc _ _ _
      _ = (signedDilatedT ℤ (l * m) k).comp ((2 * X).comp (signedT ℤ l (m : ℤ))) := by
          rw [signedDilatedT_comp_two_mul_X, h2x]
      _ = (2 * signedT ℤ (l * m) k).comp (signedT ℤ l (m : ℤ)) := by
          rw [← comp_assoc, signedDilatedT_comp_two_mul_X]
      _ = 2 * (signedT ℤ (l * m) (k : ℤ)).comp (signedT ℤ l (m : ℤ)) := by
          rw [mul_comp, ofNat_comp]; norm_num
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) (by rw [← h1, h2, h3])

/-- Parity-signed first-kind nesting `T_{km}^l = T_k^{lm} \circ T_m^l`. -/
theorem signedT_mul (l k m : ℕ) :
    signedT R l ((k * m : ℕ) : ℤ) = (signedT R (l * m) (k : ℤ)).comp (signedT R l (m : ℤ)) := by
  simpa only [Polynomial.map_comp, map_signedT] using
    congr_arg (Polynomial.map (Int.castRingHom R)) (signedT_mul_int l k m)

/-- Parity-signed dilated second-kind Chebyshev polynomial `\mathcal{U}_k^l(X)`. -/
@[expose] noncomputable def signedDilatedU (l : ℕ) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * signedDilatedU l (n + 1) - (-1 : R[X]) ^ l * signedDilatedU l n

@[simp, grind =] theorem signedDilatedU_zero (l : ℕ) : signedDilatedU R l 0 = 1 := rfl

@[simp, grind =] theorem signedDilatedU_one (l : ℕ) : signedDilatedU R l 1 = X := rfl

/-- Three-term recurrence for `signedDilatedU`. -/
theorem signedDilatedU_add_two (l n : ℕ) :
    signedDilatedU R l (n + 2) =
      X * signedDilatedU R l (n + 1) - (-1 : R[X]) ^ l * signedDilatedU R l n := rfl

@[simp, grind =] theorem signedDilatedU_two (l : ℕ) :
    signedDilatedU R l 2 = X ^ 2 - (-1 : R[X]) ^ l := by
  rw [signedDilatedU_add_two, signedDilatedU_one, signedDilatedU_zero]; ring

@[simp] theorem map_signedDilatedU {R' : Type*} [CommRing R'] (f : R →+* R') (l n : ℕ) :
    Polynomial.map f (signedDilatedU R l n) = signedDilatedU R' l n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    simp only [signedDilatedU_add_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_one, map_X, ih1, ih2]

/-- Agreement `signedDilatedU R l n = dilatedU R n` for even `l`. -/
theorem signedDilatedU_of_even {l : ℕ} (hl : Even l) (n : ℕ) :
    signedDilatedU R l n = dilatedU R n := by
  refine two_step_lin_eq R (signedDilatedU R l) (fun k ↦ dilatedU R k) X (-1)
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · rw [signedDilatedU_add_two, hl.neg_one_pow]; ring
  · push_cast; rw [dilatedU_add_two]; ring

/-- Agreement `signedDilatedU R l n = signChangedDilatedU R n` for odd `l`. -/
theorem signedDilatedU_of_odd {l : ℕ} (hl : Odd l) (n : ℕ) :
    signedDilatedU R l n = signChangedDilatedU R n := by
  refine two_step_lin_eq R (signedDilatedU R l) (signChangedDilatedU R) X 1
    (by simp) (by simp) (fun k ↦ ?_) (fun k ↦ ?_) n
  · rw [signedDilatedU_add_two, hl.neg_one_pow]; ring
  · rw [signChangedDilatedU_add_two]; ring

/-- Scaling bridge `(signedDilatedU R l k).eval (2 * x) = (signedU R l k).eval x`. -/
theorem signedDilatedU_eval_two_mul (l k : ℕ) (x : R) :
    (signedDilatedU R l k).eval (2 * x) = (signedU R l k).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    push_cast at ih1 ih2 ⊢
    simp only [signedDilatedU_add_two, signedU_add_two, eval_sub, eval_mul, eval_pow, eval_neg,
      eval_one, eval_ofNat, eval_X, ih1, ih2]

end SignedFamilies

/-! ### 3. Traces of Powers of 2×2 Matrices -/

section MatrixTrace

variable {R : Type*} [CommRing R]

/-- Two-by-two Cayley–Hamilton identity `M^2 - Tr(M) • M + det(M) • I = 0`. -/
theorem matrix_fin_two_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 - M.trace • M + M.det • 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two,
      smul_eq_mul] <;> ring

/-- Unified trace identity `Tr(M^k) = \mathcal{T}_k^l(Tr(M))` when `det(M) = (-1)^l`. -/
theorem trace_pow_eq_signedDilatedT {M : Matrix (Fin 2) (Fin 2) R} {l : ℕ}
    (hdet : M.det = (-1 : R) ^ l) (k : ℕ) :
    (M ^ k).trace = (signedDilatedT R l k).eval M.trace := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Matrix.trace]
  | one => simp
  | more k ih1 ih2 =>
    have hM2 : M ^ 2 = M.trace • M - (-1 : R) ^ l • 1 := by
      calc M ^ 2 = (M ^ 2 - M.trace • M + M.det • 1) + M.trace • M - M.det • 1 := by abel
        _ = M.trace • M - (-1 : R) ^ l • 1 := by
          rw [matrix_fin_two_cayley_hamilton, hdet, zero_add]
    have hpow : M ^ (k + 2) = M.trace • M ^ (k + 1) - (-1 : R) ^ l • M ^ k := by
      calc M ^ (k + 2) = M ^ k * M ^ 2 := by rw [pow_add]
        _ = M ^ k * (M.trace • M - (-1 : R) ^ l • 1) := by rw [hM2]
        _ = M.trace • (M ^ k * M) - (-1 : R) ^ l • (M ^ k * 1) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
        _ = M.trace • M ^ (k + 1) - (-1 : R) ^ l • M ^ k := by rw [← pow_succ, mul_one]
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ih1, ih2, signedDilatedT_add_two]
    simp

/-- Unit-determinant trace identity `Tr(M^k) = \mathcal{T}_k(Tr(M))` when `det(M) = 1`. -/
theorem trace_pow_eq_dilatedT {M : Matrix (Fin 2) (Fin 2) R} (hdet : M.det = 1) (k : ℕ) :
    (M ^ k).trace = (dilatedT R k).eval M.trace := by
  have h := trace_pow_eq_signedDilatedT (l := 0) (by simpa using hdet) k
  rwa [signedDilatedT_of_even R (by decide : Even 0)] at h

/-- Negative-unit-determinant trace identity `Tr(M^k) = \widebar{\mathcal{T}}_k(Tr(M))` when
`det(M) = -1`. -/
theorem trace_pow_eq_signChangedDilatedT {M : Matrix (Fin 2) (Fin 2) R} (hdet : M.det = -1)
    (k : ℕ) : (M ^ k).trace = (signChangedDilatedT R k).eval M.trace := by
  have h := trace_pow_eq_signedDilatedT (l := 1) (by simpa using hdet) k
  rwa [signedDilatedT_of_odd R (by decide : Odd 1)] at h

end MatrixTrace

/-! ### 4. Half-Argument and Sign-Changed Composition Identities -/

section CompositionIdentities

variable (R : Type*) [CommRing R]

private lemma T_four_step (m : ℤ) :
    T R (m + 4) = (4 * X ^ 2 - 2) * T R (m + 2) - T R m := by
  have h1 := T_add_two R (m + 2); have h2 := T_add_two R (m + 1)
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at h1
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at h2
  linear_combination h1 + 2 * X * h2 + T_add_two R m

private lemma U_four_step (m : ℤ) :
    U R (m + 4) = (4 * X ^ 2 - 2) * U R (m + 2) - U R m := by
  have h1 := U_add_two R (m + 2); have h2 := U_add_two R (m + 1)
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at h1
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at h2
  linear_combination h1 + 2 * X * h2 + U_add_two R m

private lemma signChangedT_four_step (m : ℕ) :
    signChangedT R (m + 4) = (4 * X ^ 2 + 2) * signChangedT R (m + 2) - signChangedT R m := by
  linear_combination signChangedT_add_two R (m + 2) + 2 * X * signChangedT_add_two R (m + 1) -
    signChangedT_add_two R m

private lemma signChangedU_four_step (m : ℕ) :
    signChangedU R (m + 4) = (4 * X ^ 2 + 2) * signChangedU R (m + 2) - signChangedU R m := by
  linear_combination signChangedU_add_two R (m + 2) + 2 * X * signChangedU_add_two R (m + 1) -
    signChangedU_add_two R m

private lemma comp_neg_T_two_rec (c : R[X]) (P : ℕ → R[X])
    (hP : ∀ k, P (k + 2) = 2 * X * P (k + 1) - P k) (k : ℕ) :
    c * (P (k + 2)).comp (-T R 2) =
      -(4 * X ^ 2 - 2) * (c * (P (k + 1)).comp (-T R 2)) + (-1) * (c * (P k).comp (-T R 2)) := by
  rw [hP, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, T_two]; ring

private lemma comp_signChangedT_two_rec (c : R[X]) (P : ℕ → R[X])
    (hP : ∀ k, P (k + 2) = 2 * X * P (k + 1) - P k) (k : ℕ) :
    c * (P (k + 2)).comp (signChangedT R 2) =
      (4 * X ^ 2 + 2) * (c * (P (k + 1)).comp (signChangedT R 2)) +
        (-1) * (c * (P k).comp (signChangedT R 2)) := by
  rw [hP, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, signChangedT_two]; ring

private lemma alt_even_step (Q : ℤ → R[X])
    (hQ : ∀ m : ℤ, Q (m + 4) = (4 * X ^ 2 - 2) * Q (m + 2) - Q m) (r : ℤ) (k : ℕ) :
    (-1 : R[X]) ^ (k + 2) * Q (2 * ((k + 2 : ℕ) : ℤ) + r) =
      -(4 * X ^ 2 - 2) * ((-1 : R[X]) ^ (k + 1) * Q (2 * ((k + 1 : ℕ) : ℤ) + r)) +
        (-1) * ((-1 : R[X]) ^ k * Q (2 * (k : ℤ) + r)) := by
  have h := hQ (2 * (k : ℤ) + r)
  rw [show 2 * (k : ℤ) + r + 4 = 2 * ((k + 2 : ℕ) : ℤ) + r by push_cast; ring,
    show 2 * (k : ℤ) + r + 2 = 2 * ((k + 1 : ℕ) : ℤ) + r by push_cast; ring] at h
  rw [h]; ring

private lemma nat_even_step (Q : ℕ → R[X])
    (hQ : ∀ m : ℕ, Q (m + 4) = (4 * X ^ 2 + 2) * Q (m + 2) - Q m) (r k : ℕ) :
    Q (2 * (k + 2) + r) = (4 * X ^ 2 + 2) * Q (2 * (k + 1) + r) + (-1) * Q (2 * k + r) := by
  have h := hQ (2 * k + r)
  rw [show 2 * k + r + 4 = 2 * (k + 2) + r by omega,
    show 2 * k + r + 2 = 2 * (k + 1) + r by omega] at h
  rw [h]; ring

/-- Composition identity `T_k(-T_2(X)) = (-1)^k T_{2k}(X)`. -/
theorem T_comp_neg_T_two (k : ℕ) :
    (T R k).comp (-T R 2) = (-1 : R[X]) ^ k * T R (2 * k) := by
  have h := two_step_lin_eq R (fun n ↦ 1 * (T R n).comp (-T R 2))
    (fun n ↦ (-1 : R[X]) ^ n * T R (2 * (n : ℤ) + 0)) (-(4 * X ^ 2 - 2)) (-1)
    (by simp) (by simp [T_two])
    (comp_neg_T_two_rec R 1 (fun n ↦ T R n) (fun n ↦ by simp [Nat.cast_add]))
    (alt_even_step R (T R) (T_four_step R) 0) k
  simpa only [one_mul, add_zero] using h

/-- Composition identity `2 X U_k(-T_2(X)) = (-1)^k U_{2k+1}(X)`. -/
theorem two_mul_X_mul_U_comp_neg_T_two (k : ℕ) :
    2 * X * (U R k).comp (-T R 2) = (-1 : R[X]) ^ k * U R (2 * k + 1) := by
  refine two_step_lin_eq R (fun n ↦ 2 * X * (U R n).comp (-T R 2))
    (fun n ↦ (-1 : R[X]) ^ n * U R (2 * (n : ℤ) + 1)) (-(4 * X ^ 2 - 2)) (-1) (by simp) ?_
    (comp_neg_T_two_rec R (2 * X) (fun n ↦ U R n) (fun n ↦ by simp [Nat.cast_add]))
    (alt_even_step R (U R) (U_four_step R) 1) k
  simp only [Nat.cast_one, U_one, mul_comp, ofNat_comp, X_comp, T_two]
  have h1 := U_add_two R 1; have h2 := U_add_two R 0; simp only [zero_add, U_zero] at h2
  rw [show (1 + 2 : ℤ) = 3 by norm_num, show (1 + 1 : ℤ) = 2 by norm_num] at h1
  have hU3 : U R 3 = 8 * X ^ 3 - 4 * X := by
    linear_combination h1 + 2 * X * h2 + (4 * X ^ 2 - 1) * U_one R
  rw [show (2 * (1 : ℤ) + 1) = 3 by norm_num, hU3]; ring

/-- Composition identity `T_k(\widebar{T}_2(X)) = \widebar{T}_{2k}(X)`. -/
theorem T_comp_signChangedT_two (k : ℕ) :
    (T R k).comp (signChangedT R 2) = signChangedT R (2 * k) := by
  have h := two_step_lin_eq R (fun n ↦ 1 * (T R n).comp (signChangedT R 2))
    (fun n ↦ signChangedT R (2 * n + 0)) (4 * X ^ 2 + 2) (-1)
    (by simp) (by simp [signChangedT_two])
    (comp_signChangedT_two_rec R 1 (fun n ↦ T R n) (fun n ↦ by simp [Nat.cast_add]))
    (nat_even_step R (signChangedT R) (signChangedT_four_step R) 0) k
  simpa only [one_mul, add_zero] using h

/-- Composition identity `2 X U_k(\widebar{T}_2(X)) = \widebar{U}_{2k+1}(X)`. -/
theorem two_mul_X_mul_U_comp_signChangedT_two (k : ℕ) :
    2 * X * (U R k).comp (signChangedT R 2) = signChangedU R (2 * k + 1) := by
  refine two_step_lin_eq R (fun n ↦ 2 * X * (U R n).comp (signChangedT R 2))
    (fun n ↦ signChangedU R (2 * n + 1)) (4 * X ^ 2 + 2) (-1) (by simp) ?_
    (comp_signChangedT_two_rec R (2 * X) (fun n ↦ U R n) (fun n ↦ by simp [Nat.cast_add]))
    (nat_even_step R (signChangedU R) (signChangedU_four_step R) 1) k
  simp only [Nat.cast_one, U_one, mul_comp, ofNat_comp, X_comp, signChangedT_two]
  have hU3 : signChangedU R 3 = 8 * X ^ 3 + 4 * X := by
    rw [signChangedU_add_two, signChangedU_two, signChangedU_one]; ring
  rw [show 2 * 1 + 1 = 3 by norm_num, hU3]; ring

/-- Composition identity `V_k(-T_2(X)) = (-1)^k U_{2k}(X)`. -/
theorem V_comp_neg_T_two (k : ℕ) :
    (V R k).comp (-T R 2) = (-1 : R[X]) ^ k * U R (2 * k) := by
  have h := two_step_lin_eq R (fun n ↦ 1 * (V R n).comp (-T R 2))
    (fun n ↦ (-1 : R[X]) ^ n * U R (2 * (n : ℤ) + 0)) (-(4 * X ^ 2 - 2)) (-1) (by simp) (by
      simp only [one_mul, V_one, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp, T_two,
        Nat.cast_one, Nat.cast_ofNat]
      rw [show (2 * (1 : ℤ) + 0) = 2 by norm_num, U_two]; ring)
    (comp_neg_T_two_rec R 1 (V R) (V_add_two R))
    (alt_even_step R (U R) (U_four_step R) 0) k
  simpa only [one_mul, add_zero] using h

/-- Composition identity `X W_k(-T_2(X)) = (-1)^k T_{2k+1}(X)`. -/
theorem X_mul_W_comp_neg_T_two (k : ℕ) :
    X * (W R k).comp (-T R 2) = (-1 : R[X]) ^ k * T R (2 * k + 1) := by
  refine two_step_lin_eq R (fun n ↦ X * (W R n).comp (-T R 2))
    (fun n ↦ (-1 : R[X]) ^ n * T R (2 * (n : ℤ) + 1)) (-(4 * X ^ 2 - 2)) (-1) (by simp) ?_
    (comp_neg_T_two_rec R X (W R) (W_add_two R))
    (alt_even_step R (T R) (T_four_step R) 1) k
  simp only [W_one, add_comp, mul_comp, ofNat_comp, X_comp, one_comp, T_two, Nat.cast_one]
  have h1 := T_add_two R 1; have h2 := T_add_two R 0; simp only [zero_add, T_zero] at h2
  rw [show (1 + 2 : ℤ) = 3 by norm_num, show (1 + 1 : ℤ) = 2 by norm_num] at h1
  have hT3 : T R 3 = 4 * X ^ 3 - 3 * X := by
    linear_combination h1 + 2 * X * h2 + (4 * X ^ 2 - 1) * T_one R
  rw [show (2 * (1 : ℤ) + 1) = 3 by norm_num, hT3]; ring

/-- General composition identity `T_l(X) W_k(-T_{2l}(X)) = (-1)^k T_{(1 + 2k)l}(X)`. -/
theorem T_mul_W_comp_neg_T_two_mul (k l : ℕ) :
    T R l * (W R k).comp (-T R (2 * l)) = (-1 : R[X]) ^ k * T R ((1 + 2 * k) * l) := by
  have h2l : -T R (2 * l) = (-T R 2).comp (T R l) := by rw [neg_comp, ← T_mul]
  have hcomp : T R l * (W R k).comp (-T R (2 * l)) =
      (X * (W R k).comp (-T R 2)).comp (T R l) := by
    rw [mul_comp, X_comp, comp_assoc, h2l]
  have hp : ((-1 : R[X]) ^ k).comp (T R l) = (-1 : R[X]) ^ k := by simp
  rw [hcomp, X_mul_W_comp_neg_T_two, mul_comp, ← T_mul, hp]; congr 2; ring

/-- Composition identity `V_k(\widebar{T}_2(X)) = \widebar{U}_{2k}(X)`. -/
theorem V_comp_signChangedT_two (k : ℕ) :
    (V R k).comp (signChangedT R 2) = signChangedU R (2 * k) := by
  have h := two_step_lin_eq R (fun n ↦ 1 * (V R n).comp (signChangedT R 2))
    (fun n ↦ signChangedU R (2 * n + 0)) (4 * X ^ 2 + 2) (-1) (by simp) (by
      rw [one_mul, show 2 * 1 + 0 = 2 by norm_num, signChangedU_two]
      simp only [V_one, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp, signChangedT_two]
      ring)
    (comp_signChangedT_two_rec R 1 (V R) (V_add_two R))
    (nat_even_step R (signChangedU R) (signChangedU_four_step R) 0) k
  simpa only [one_mul, add_zero] using h

/-- Composition identity `X W_k(\widebar{T}_2(X)) = \widebar{T}_{2k+1}(X)`. -/
theorem X_mul_W_comp_signChangedT_two (k : ℕ) :
    X * (W R k).comp (signChangedT R 2) = signChangedT R (2 * k + 1) := by
  refine two_step_lin_eq R (fun n ↦ X * (W R n).comp (signChangedT R 2))
    (fun n ↦ signChangedT R (2 * n + 1)) (4 * X ^ 2 + 2) (-1) (by simp) ?_
    (comp_signChangedT_two_rec R X (W R) (W_add_two R))
    (nat_even_step R (signChangedT R) (signChangedT_four_step R) 1) k
  simp only [W_one, add_comp, mul_comp, ofNat_comp, X_comp, one_comp, signChangedT_two]
  have hT3 : signChangedT R 3 = 4 * X ^ 3 + 3 * X := by
    rw [signChangedT_add_two, signChangedT_two, signChangedT_one]; ring
  rw [show 2 * 1 + 1 = 3 by norm_num, hT3]; ring

end CompositionIdentities

end Polynomial.Chebyshev
