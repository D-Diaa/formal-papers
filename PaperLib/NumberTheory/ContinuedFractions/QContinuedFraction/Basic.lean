module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $q$-Continued Fractions, Integer Continuants, and Regular–Negative Conversion

Foundational theory of Morier-Genoud--Ovsienko $q$-deformed regular and negative continued
fractions, integer continuant polynomials, and regular-to-negative conversion.

## Main declarations

- `PaperLib.QAnalogue.qInt_inv_mul`,
  `PaperLib.QAnalogue.qInt_inv_eq_zpow_mul`: $q$-integer inversion identities
  $q^n [n]_{q^{-1}} = q [n]_q$ and $[n]_{q^{-1}} = q^{1 - n} [n]_q$.
- `PaperLib.GenContFract.qRegCFValAux`, `PaperLib.GenContFract.qRegCFVal`,
  `PaperLib.GenContFract.qNegCFVal`,
  `PaperLib.GenContFract.regCFVal`,
  `PaperLib.GenContFract.negCFVal`: regular and negative $q$-continued fraction
  evaluations, field-homomorphism compatibility, and specializations at $q = 0$ and $q = 1$.
- `PaperLib.GenContFract.qNegCFPair`, `PaperLib.GenContFract.qNegCFNum`,
  `PaperLib.GenContFract.qNegCFDen`,
  `PaperLib.GenContFract.qNegCFNum_coeff_zero`, `PaperLib.GenContFract.qNegCFDen_coeff_zero`,
  `PaperLib.GenContFract.isCoprime_qNegCFNum_qNegCFDen`,
  `PaperLib.GenContFract.isCoprime_qNegCFNum_qNegCFDen_rat`,
  `PaperLib.GenContFract.not_aeval_qNegCFNum_and_qNegCFDen_eq_zero`,
  `PaperLib.GenContFract.qNegCFVal_eq_aeval_div`,
  `PaperLib.GenContFract.qNegCFVal_ratFunc_X`: exact integer continuant polynomials in `ℤ[X]`,
  constant-term
  unity, universal Bézout coprimality, and quotient agreement.
- `PaperLib.GenContFract.normalizeEven`, `PaperLib.GenContFract.incHead`,
  `PaperLib.GenContFract.toNegEven`,
  `PaperLib.GenContFract.regToNeg`, `PaperLib.GenContFract.qRegCFVal_eq_qNegCFVal_regToNeg`,
  `PaperLib.GenContFract.qRegCFVal_ratFunc_X_eq_qNegCFVal`,
  `PaperLib.GenContFract.qRegCFVal_real_nonneg_eq_qNegCFVal`,
  `PaperLib.GenContFract.exists_finite_bad_set_qRegCFVal_eq_qNegCFVal`,
  `PaperLib.GenContFract.negCFVal_injective`,
  `PaperLib.GenContFract.eq_regToNeg_of_regCFVal_eq_negCFVal`,
  `PaperLib.GenContFract.qRegCFVal_ratFunc_X_eq_qNegCFVal_of_eq`: regular-to-negative conversion,
  Morier-Genoud--Ovsienko Theorem 2.1, and uniqueness of negative continued fractions.
-/

public section

open QAnalogue GenContFract

namespace PaperLib.QAnalogue

section QIntInv

variable {K : Type*} [Field K]

/-- Inversion identity $q^n [n]_{q^{-1}} = q [n]_q$ for a nonzero element `q` of a field `K`. -/
lemma qInt_inv_mul {q : K} (hq : q ≠ 0) (n : ℕ) : q ^ n * qInt q⁻¹ n = q * qInt q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      q ^ (n + 1) * qInt q⁻¹ (n + 1) = q ^ (n + 1) * (1 + q⁻¹ * qInt q⁻¹ n) := by
        rw [qInt_succ']
      _ = q ^ (n + 1) + (q ^ n * q) * (q⁻¹ * qInt q⁻¹ n) := by
        rw [mul_add, mul_one, pow_succ]
      _ = q ^ (n + 1) + q ^ n * qInt q⁻¹ n := by
        rw [mul_assoc (q ^ n), ← mul_assoc q, mul_inv_cancel₀ hq, one_mul]
      _ = q ^ (n + 1) + q * qInt q n := by rw [ih]
      _ = q * (qInt q n + q ^ n) := by rw [mul_add, pow_succ', add_comm]
      _ = q * qInt q (n + 1) := by rw [qInt_succ]

/-- Signed-power inversion identity $[n]_{q^{-1}} = q^{1 - n} [n]_q$ for a nonzero element `q`
of a field `K`. -/
lemma qInt_inv_eq_zpow_mul {q : K} (hq : q ≠ 0) (n : ℕ) :
    qInt q⁻¹ n = q ^ (1 - (n : ℤ)) * qInt q n := by
  have hpow : q ^ n ≠ 0 := pow_ne_zero n hq
  calc
    qInt q⁻¹ n = (q ^ n)⁻¹ * (q ^ n * qInt q⁻¹ n) := by rw [inv_mul_cancel_left₀ hpow]
    _ = (q ^ n)⁻¹ * (q * qInt q n) := by rw [qInt_inv_mul hq n]
    _ = (q ^ (-(n : ℤ)) * q ^ (1 : ℤ)) * qInt q n := by
      rw [zpow_neg, zpow_natCast, zpow_one, mul_assoc]
    _ = q ^ (1 - (n : ℤ)) * qInt q n := by
      rw [← zpow_add₀ hq, neg_add_eq_sub]

end QIntInv

end PaperLib.QAnalogue

namespace PaperLib.GenContFract

/-! ### 1. Regular and negative $q$-continued fraction evaluation -/

section CFVal

variable {K L : Type*} [Field K] [Field L]

/-- Auxiliary alternating-base evaluation of a regular $q$-continued fraction with alternating
parameters `(q₁, q₂)` over a field `K`. -/
@[expose] def qRegCFValAux (q₁ q₂ : K) : List ℕ → K
  | [] => 0
  | [a] => qInt q₁ a
  | a :: b :: rest => qInt q₁ a + q₁ ^ a / qRegCFValAux q₂ q₁ (b :: rest)

/-- Defining equation for `PaperLib.GenContFract.qRegCFValAux`. -/
lemma qRegCFValAux_def (q₁ q₂ : K) (l : List ℕ) :
    qRegCFValAux q₁ q₂ l =
      match l with
      | [] => 0
      | [a] => qInt q₁ a
      | a :: b :: rest => qInt q₁ a + q₁ ^ a / qRegCFValAux q₂ q₁ (b :: rest) := by
  cases l with | nil => rfl | cons _ r => cases r <;> rfl

@[simp, grind =] lemma qRegCFValAux_nil (q₁ q₂ : K) : qRegCFValAux q₁ q₂ [] = 0 := rfl

@[simp, grind =] lemma qRegCFValAux_singleton (q₁ q₂ : K) (a : ℕ) :
    qRegCFValAux q₁ q₂ [a] = qInt q₁ a := rfl

@[simp, grind =] lemma qRegCFValAux_cons_cons (q₁ q₂ : K) (a b : ℕ) (rest : List ℕ) :
    qRegCFValAux q₁ q₂ (a :: b :: rest) =
      qInt q₁ a + q₁ ^ a / qRegCFValAux q₂ q₁ (b :: rest) := rfl

/-- Regular $q$-continued fraction evaluation `[a₁, ..., aₖ]_q` over a field `K`. -/
@[expose] def qRegCFVal (q : K) (a : List ℕ) : K := qRegCFValAux q q⁻¹ a

/-- Defining equation for `PaperLib.GenContFract.qRegCFVal`. -/
lemma qRegCFVal_def (q : K) (a : List ℕ) : qRegCFVal q a = qRegCFValAux q q⁻¹ a := rfl

@[simp, grind =] lemma qRegCFVal_nil (q : K) : qRegCFVal q [] = 0 := rfl

@[simp, grind =] lemma qRegCFVal_singleton (q : K) (a : ℕ) :
    qRegCFVal q [a] = qInt q a := rfl

/-- Negative $q$-continued fraction evaluation `[[c₁, ..., cₖ]]_q` over a field `K`. -/
@[expose] def qNegCFVal (q : K) : List ℕ → K
  | [] => 0
  | [c] => qInt q c
  | c :: b :: rest => qInt q c - q ^ (c - 1) / qNegCFVal q (b :: rest)

/-- Defining equation for `PaperLib.GenContFract.qNegCFVal`. -/
lemma qNegCFVal_def (q : K) (l : List ℕ) :
    qNegCFVal q l =
      match l with
      | [] => 0
      | [c] => qInt q c
      | c :: b :: rest => qInt q c - q ^ (c - 1) / qNegCFVal q (b :: rest) := by
  cases l with | nil => rfl | cons _ r => cases r <;> rfl

@[simp, grind =] lemma qNegCFVal_nil (q : K) : qNegCFVal q [] = 0 := rfl

@[simp, grind =] lemma qNegCFVal_singleton (q : K) (c : ℕ) :
    qNegCFVal q [c] = qInt q c := rfl

@[simp, grind =] lemma qNegCFVal_cons_cons (q : K) (c b : ℕ) (rest : List ℕ) :
    qNegCFVal q (c :: b :: rest) = qInt q c - q ^ (c - 1) / qNegCFVal q (b :: rest) :=
  rfl

/-- Cons step for `PaperLib.GenContFract.qNegCFVal` on a nonempty tail. -/
lemma qNegCFVal_cons_of_ne_nil (q : K) (c : ℕ) {rest : List ℕ} (h : rest ≠ []) :
    qNegCFVal q (c :: rest) = qInt q c - q ^ (c - 1) / qNegCFVal q rest := by
  cases rest with
  | nil => exact absurd rfl h
  | cons b tl => rfl

/-- Head-increment identity `[[c + 1, ...]]_q = 1 + q [[c, ...]]_q` for `c ≥ 1`. -/
lemma qNegCFVal_succ_cons (q : K) {c : ℕ} (hc : 1 ≤ c) (rest : List ℕ) :
    qNegCFVal q ((c + 1) :: rest) = 1 + q * qNegCFVal q (c :: rest) := by
  cases rest with
  | nil => simp [qInt_succ']
  | cons b tl =>
    simp only [qNegCFVal_cons_cons, qInt_succ', Nat.add_sub_cancel]
    rw [show q ^ c = q * q ^ (c - 1) by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
      simp [pow_succ']]
    rw [mul_sub, mul_div_assoc']
    ring

/-- Field homomorphisms preserve `PaperLib.GenContFract.qRegCFValAux`. -/
lemma map_qRegCFValAux (f : K →+* L) (q₁ q₂ : K) (a : List ℕ) :
    f (qRegCFValAux q₁ q₂ a) = qRegCFValAux (f q₁) (f q₂) a := by
  match a with
  | [] => simp
  | [x] => simp [map_qInt]
  | x :: y :: rest =>
    rw [qRegCFValAux_cons_cons, map_add, map_qInt, map_div₀, map_pow,
      map_qRegCFValAux f q₂ q₁ (y :: rest), qRegCFValAux_cons_cons]

/-- Field homomorphisms preserve `PaperLib.GenContFract.qRegCFVal`. -/
lemma map_qRegCFVal (f : K →+* L) (q : K) (a : List ℕ) :
    f (qRegCFVal q a) = qRegCFVal (f q) a := by
  rw [qRegCFVal_def, map_qRegCFValAux, map_inv₀, qRegCFVal_def]

/-- Field homomorphisms preserve `PaperLib.GenContFract.qNegCFVal`. -/
lemma map_qNegCFVal (f : K →+* L) (q : K) (c : List ℕ) :
    f (qNegCFVal q c) = qNegCFVal (f q) c := by
  match c with
  | [] => simp
  | [x] => simp [map_qInt]
  | x :: y :: rest =>
    rw [qNegCFVal_cons_cons, map_sub, map_qInt, map_div₀, map_pow,
      map_qNegCFVal f q (y :: rest), qNegCFVal_cons_cons]

/-- Regular `0`-evaluation `qRegCFVal 0 a = 1` for nonempty positive lists. -/
lemma qRegCFVal_zero_of_pos {a : List ℕ} (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x) :
    qRegCFVal (0 : K) a = 1 := by
  match a with
  | [] => exact absurd rfl ha
  | [x] =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hpos x List.mem_cons_self)
    simp [qInt_succ']
  | x :: y :: rest =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hpos x List.mem_cons_self)
    simp [qRegCFVal_def, qInt_succ', zero_pow (Nat.succ_ne_zero m)]

/-- Negative `0`-evaluation `qNegCFVal 0 c = 1` when `c = [1]` or `∀ x ∈ c, 2 ≤ x`. -/
lemma qNegCFVal_zero_of_two_le {c : List ℕ} (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) :
    qNegCFVal (0 : K) c = 1 := by
  rcases hc with rfl | ⟨hne, hge⟩
  · simp
  · match c with
    | [] => exact absurd rfl hne
    | [x] =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by have := hge x List.mem_cons_self; omega :
        1 ≤ x)
      simp [qInt_succ']
    | x :: y :: rest =>
      have hx : 2 ≤ x := hge x List.mem_cons_self
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ x - 1)
      have hx1 : x = m + 2 := by omega
      subst hx1
      simp [qInt_succ', zero_pow (Nat.succ_ne_zero m)]

end CFVal

section ClassicalVal

/-- Classical regular continued-fraction evaluation `[a₁; a₂, ..., aₖ] ∈ ℚ`. -/
@[expose] def regCFVal : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: rest => (a : ℚ) + (regCFVal (b :: rest))⁻¹

/-- Defining equation for `PaperLib.GenContFract.regCFVal`. -/
lemma regCFVal_def (l : List ℕ) :
    regCFVal l =
      match l with
      | [] => 0
      | [a] => (a : ℚ)
      | a :: b :: rest => (a : ℚ) + (regCFVal (b :: rest))⁻¹ := by
  cases l with | nil => rfl | cons _ r => cases r <;> rfl

@[simp, grind =] lemma regCFVal_nil : regCFVal [] = 0 := rfl

@[simp, grind =] lemma regCFVal_singleton (a : ℕ) : regCFVal [a] = (a : ℚ) := rfl

@[simp, grind =] lemma regCFVal_cons_cons (a b : ℕ) (rest : List ℕ) :
    regCFVal (a :: b :: rest) = (a : ℚ) + (regCFVal (b :: rest))⁻¹ := rfl

/-- Classical negative continued-fraction evaluation `[[c₁, ..., cₖ]] ∈ ℚ`. -/
@[expose] def negCFVal : List ℕ → ℚ
  | [] => 0
  | [c] => (c : ℚ)
  | c :: b :: rest => (c : ℚ) - (negCFVal (b :: rest))⁻¹

/-- Defining equation for `PaperLib.GenContFract.negCFVal`. -/
lemma negCFVal_def (l : List ℕ) :
    negCFVal l =
      match l with
      | [] => 0
      | [c] => (c : ℚ)
      | c :: b :: rest => (c : ℚ) - (negCFVal (b :: rest))⁻¹ := by
  cases l with | nil => rfl | cons _ r => cases r <;> rfl

@[simp, grind =] lemma negCFVal_nil : negCFVal [] = 0 := rfl

@[simp, grind =] lemma negCFVal_singleton (c : ℕ) : negCFVal [c] = (c : ℚ) := rfl

@[simp, grind =] lemma negCFVal_cons_cons (c b : ℕ) (rest : List ℕ) :
    negCFVal (c :: b :: rest) = (c : ℚ) - (negCFVal (b :: rest))⁻¹ := rfl

/-- Cons step for `PaperLib.GenContFract.negCFVal` on a nonempty tail. -/
lemma negCFVal_cons_of_ne_nil (c : ℕ) {rest : List ℕ} (h : rest ≠ []) :
    negCFVal (c :: rest) = (c : ℚ) - (negCFVal rest)⁻¹ := by
  cases rest with
  | nil => exact absurd rfl h
  | cons b tl => rfl

/-- `PaperLib.GenContFract.regCFVal` agrees with `PaperLib.GenContFract.evalCF` over `ℚ`. -/
lemma regCFVal_eq_evalCF (a : List ℕ) : regCFVal a = evalCF (a.map (Nat.cast : ℕ → ℚ)) := by
  match a with
  | [] => simp
  | [x] => simp
  | x :: y :: rest => simp [regCFVal_cons_cons, regCFVal_eq_evalCF (y :: rest)]

/-- Cast to `ℝ` of `PaperLib.GenContFract.regCFVal (a₀ :: rest)` equals
`PaperLib.GenContFract.finEvalList a₀ rest`. -/
lemma regCFVal_cast_real_eq_finEvalList (a₀ : ℕ) (rest : List ℕ) :
    (regCFVal (a₀ :: rest) : ℝ) = finEvalList (a₀ : ℤ) rest := by
  induction rest generalizing a₀ with
  | nil => simp
  | cons b tl ih =>
    rw [regCFVal_cons_cons, Rat.cast_add, Rat.cast_natCast, Rat.cast_inv, ih b, finEvalList_cons]
    simp

/-- Specialization of `PaperLib.GenContFract.qRegCFVal` at `q = 1` over `ℚ`. -/
@[simp, grind =] lemma qRegCFVal_one_rat (a : List ℕ) : qRegCFVal (1 : ℚ) a = regCFVal a := by
  match a with
  | [] => simp
  | [x] => simp
  | x :: y :: rest =>
    have ih := qRegCFVal_one_rat (y :: rest)
    rw [qRegCFVal_def, qRegCFValAux_cons_cons, qInt_one_left, one_pow, one_div]
    rw [show (1 : ℚ)⁻¹ = 1 by simp]
    have hq : qRegCFValAux (1 : ℚ) 1 (y :: rest) = qRegCFVal (1 : ℚ) (y :: rest) := by
      simp [qRegCFVal_def]
    rw [hq, ih, regCFVal_cons_cons]

/-- Specialization of `PaperLib.GenContFract.qRegCFVal` at `q = 1` in any characteristic-zero field
`K`. -/
lemma qRegCFVal_one {K : Type*} [Field K] [CharZero K] (a : List ℕ) :
    qRegCFVal (1 : K) a = (regCFVal a : K) := by
  simpa using (map_qRegCFVal (Rat.castHom K) (1 : ℚ) a).symm

/-- Specialization of `PaperLib.GenContFract.qNegCFVal` at `q = 1` over `ℚ`. -/
@[simp, grind =] lemma qNegCFVal_one_rat (c : List ℕ) : qNegCFVal (1 : ℚ) c = negCFVal c := by
  match c with
  | [] => simp
  | [x] => simp
  | x :: y :: rest =>
    rw [qNegCFVal_cons_cons, qInt_one_left, one_pow, one_div, qNegCFVal_one_rat,
      negCFVal_cons_cons]

/-- Specialization of `PaperLib.GenContFract.qNegCFVal` at `q = 1` in any characteristic-zero field
`K`. -/
lemma qNegCFVal_one {K : Type*} [Field K] [CharZero K] (c : List ℕ) :
    qNegCFVal (1 : K) c = (negCFVal c : K) := by
  simpa using (map_qNegCFVal (Rat.castHom K) (1 : ℚ) c).symm

end ClassicalVal

/-! ### 2. Exact integer continuant polynomials for negative $q$-continued fractions -/

section PolyContinuant

open scoped Polynomial

/-- Recursive pair `(N, D)` of integer continuant polynomials in `ℤ[X]` for a negative
$q$-continued fraction. -/
@[expose] noncomputable def qNegCFPair : List ℕ → ℤ[X] × ℤ[X]
  | [] => (0, 1)
  | [c] => (polyQInt ℤ c, 1)
  | c :: b :: rest =>
    let p := qNegCFPair (b :: rest)
    (polyQInt ℤ c * p.1 - Polynomial.X ^ (c - 1) * p.2, p.1)

/-- Defining equation for `PaperLib.GenContFract.qNegCFPair`. -/
lemma qNegCFPair_def (l : List ℕ) :
    qNegCFPair l =
      match l with
      | [] => (0, 1)
      | [c] => (polyQInt ℤ c, 1)
      | c :: b :: rest =>
        let p := qNegCFPair (b :: rest)
        (polyQInt ℤ c * p.1 - Polynomial.X ^ (c - 1) * p.2, p.1) := by
  cases l with | nil => rfl | cons _ r => cases r <;> rfl

/-- Integer continuant numerator polynomial of a negative $q$-continued fraction. -/
@[expose] noncomputable def qNegCFNum (c : List ℕ) : ℤ[X] := (qNegCFPair c).1

/-- Integer continuant denominator polynomial of a negative $q$-continued fraction. -/
@[expose] noncomputable def qNegCFDen (c : List ℕ) : ℤ[X] := (qNegCFPair c).2

/-- Defining equation for `PaperLib.GenContFract.qNegCFNum`. -/
lemma qNegCFNum_def (c : List ℕ) : qNegCFNum c = (qNegCFPair c).1 := rfl

/-- Defining equation for `PaperLib.GenContFract.qNegCFDen`. -/
lemma qNegCFDen_def (c : List ℕ) : qNegCFDen c = (qNegCFPair c).2 := rfl

@[simp, grind =] lemma qNegCFNum_nil : qNegCFNum [] = 0 := rfl

@[simp, grind =] lemma qNegCFDen_nil : qNegCFDen [] = 1 := rfl

@[simp, grind =] lemma qNegCFNum_singleton (c : ℕ) :
    qNegCFNum [c] = polyQInt ℤ c := rfl

@[simp, grind =] lemma qNegCFDen_singleton (c : ℕ) : qNegCFDen [c] = 1 := rfl

@[simp, grind =] lemma qNegCFNum_cons_cons (c b : ℕ) (rest : List ℕ) :
    qNegCFNum (c :: b :: rest) =
      polyQInt ℤ c * qNegCFNum (b :: rest) -
        Polynomial.X ^ (c - 1) * qNegCFDen (b :: rest) := rfl

@[simp, grind =] lemma qNegCFDen_cons_cons (c b : ℕ) (rest : List ℕ) :
    qNegCFDen (c :: b :: rest) = qNegCFNum (b :: rest) := rfl

/-- Denominator shift `qNegCFDen (c :: rest) = qNegCFNum rest` for nonempty `rest`. -/
lemma qNegCFDen_cons_of_ne_nil (c : ℕ) {rest : List ℕ} (h : rest ≠ []) :
    qNegCFDen (c :: rest) = qNegCFNum rest := by
  cases rest with | nil => exact absurd rfl h | cons _ _ => rfl

/-- Numerator recurrence for `qNegCFNum (c :: rest)` on nonempty `rest`. -/
lemma qNegCFNum_cons_of_ne_nil (c : ℕ) {rest : List ℕ} (h : rest ≠ []) :
    qNegCFNum (c :: rest) =
      polyQInt ℤ c * qNegCFNum rest - Polynomial.X ^ (c - 1) * qNegCFDen rest := by
  cases rest with | nil => exact absurd rfl h | cons _ _ => rfl

private lemma coeff_zero_polyQInt {c : ℕ} (hc : 1 ≤ c) :
    (polyQInt ℤ c).coeff 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [polyQInt_succ, Polynomial.coeff_add, ihm (by omega), Polynomial.coeff_X_pow,
      ite_eq_right (Nat.succ_ne_zero m).symm, add_zero]

private lemma qNegCFNum_coeff_zero_aux :
    ∀ {c : List ℕ}, (c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) → (qNegCFNum c).coeff 0 = 1
  | [], h => by
    rcases h with h1 | ⟨hne, _⟩
    · exact absurd h1 (by simp)
    · exact absurd rfl hne
  | [c₀], h => by
    have hc : 1 ≤ c₀ := by
      rcases h with h1 | ⟨_, hge⟩
      · have h0 : c₀ = 1 := (List.cons.inj h1).1
        omega
      · exact Nat.le_of_lt (hge c₀ List.mem_cons_self)
    simpa [qNegCFNum_singleton] using coeff_zero_polyQInt hc
  | c₀ :: b :: rest, h => by
    have hge : ∀ x ∈ c₀ :: b :: rest, 2 ≤ x := by
      rcases h with h1 | ⟨_, hge⟩
      · simp at h1
      · exact hge
    have hc₀ : 2 ≤ c₀ := hge c₀ List.mem_cons_self
    have hrest : (b :: rest = [1] ∨ (b :: rest ≠ [] ∧ ∀ x ∈ b :: rest, 2 ≤ x)) :=
      Or.inr ⟨List.cons_ne_nil b rest, fun x hx ↦ hge x (List.mem_cons_of_mem c₀ hx)⟩
    have ih := qNegCFNum_coeff_zero_aux hrest
    rw [qNegCFNum_cons_cons, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
      Polynomial.mul_coeff_zero, coeff_zero_polyQInt (by omega), ih, one_mul,
      Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_mul, sub_zero]

/-- Constant coefficient `(qNegCFNum c).coeff 0 = 1` when `c = [1]` or every entry is `≥ 2`. -/
lemma qNegCFNum_coeff_zero {c : List ℕ} (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) :
    (qNegCFNum c).coeff 0 = 1 :=
  qNegCFNum_coeff_zero_aux hc

/-- Constant coefficient `(qNegCFDen c).coeff 0 = 1` when `c = [1]` or every entry is `≥ 2`. -/
lemma qNegCFDen_coeff_zero {c : List ℕ} (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) :
    (qNegCFDen c).coeff 0 = 1 := by
  cases c with
  | nil =>
    rcases hc with h1 | ⟨hne, _⟩
    · exact absurd h1 (by simp)
    · exact absurd rfl hne
  | cons c₀ rest =>
    cases rest with
    | nil => simp
    | cons b tl =>
      have hge : ∀ x ∈ c₀ :: b :: tl, 2 ≤ x := by
        rcases hc with h1 | ⟨_, hge⟩
        · simp at h1
        · exact hge
      rw [qNegCFDen_cons_cons]
      exact qNegCFNum_coeff_zero (Or.inr ⟨List.cons_ne_nil b tl,
        fun x hx ↦ hge x (List.mem_cons_of_mem c₀ hx)⟩)

private lemma isCoprime_X_of_coeff_zero_eq_one {p : ℤ[X]} (hp : p.coeff 0 = 1) :
    IsCoprime p Polynomial.X := by
  have hdvd : Polynomial.X ∣ p - 1 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, hp, (AddMonoidAlgebra.coeff_one_zero (M :=
      ℕ)), sub_self]
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨1, -q, ?_⟩
  rw [one_mul, neg_mul, mul_comm q Polynomial.X, ← hq]
  ring

/-- Universal Bézout coprimality of `qNegCFNum c` and `qNegCFDen c` in `ℤ[X]` whenever `c = [1]` or
every entry of `c` is at least `2`. -/
theorem isCoprime_qNegCFNum_qNegCFDen :
    ∀ {c : List ℕ}, (c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) →
      IsCoprime (qNegCFNum c) (qNegCFDen c)
  | [], h => by
    rcases h with h1 | ⟨hne, _⟩
    · exact absurd h1 (by simp)
    · exact absurd rfl hne
  | [_], _ => by simpa using isCoprime_one_right
  | c₀ :: b :: rest, h => by
    have hge : ∀ x ∈ c₀ :: b :: rest, 2 ≤ x := by
      rcases h with h1 | ⟨_, hge⟩
      · simp at h1
      · exact hge
    have hrest : (b :: rest = [1] ∨ (b :: rest ≠ [] ∧ ∀ x ∈ b :: rest, 2 ≤ x)) :=
      Or.inr ⟨List.cons_ne_nil b rest, fun x hx ↦ hge x (List.mem_cons_of_mem c₀ hx)⟩
    have ih := isCoprime_qNegCFNum_qNegCFDen hrest
    have hX : IsCoprime (qNegCFNum (b :: rest)) Polynomial.X :=
      isCoprime_X_of_coeff_zero_eq_one (qNegCFNum_coeff_zero hrest)
    have hXD :
        IsCoprime (qNegCFNum (b :: rest)) (Polynomial.X ^ (c₀ - 1) * qNegCFDen (b :: rest)) :=
      (hX.pow_right).mul_right ih
    rw [qNegCFNum_cons_cons, qNegCFDen_cons_cons]
    obtain ⟨u, v, huv⟩ := hXD
    refine ⟨-v, u + v * polyQInt ℤ c₀, ?_⟩
    linear_combination huv

/-- Bézout coprimality of `qNegCFNum c` and `qNegCFDen c` after casting coefficients to `ℚ[X]`. -/
theorem isCoprime_qNegCFNum_qNegCFDen_rat {c : List ℕ}
    (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) :
    IsCoprime ((qNegCFNum c).map (Int.castRingHom ℚ))
      ((qNegCFDen c).map (Int.castRingHom ℚ)) :=
  (isCoprime_qNegCFNum_qNegCFDen hc).map (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- `qNegCFNum c` and `qNegCFDen c` have no common roots in `ℂ` (or any nontrivial commutative
ring) whenever `c = [1]` or every entry of `c` is at least `2`. -/
theorem not_aeval_qNegCFNum_and_qNegCFDen_eq_zero {c : List ℕ}
    (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) (z : ℂ)
    (hN : Polynomial.aeval z (qNegCFNum c) = 0)
    (hD : Polynomial.aeval z (qNegCFDen c) = 0) : False := by
  have hcop := (isCoprime_qNegCFNum_qNegCFDen hc).map (Polynomial.aeval z).toRingHom
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hN, hD] at hcop
  exact not_isCoprime_zero_zero hcop

private lemma eval₂_intCast_eq_aeval {K : Type*} [CommRing K] [Algebra ℤ K]
    (q : K) (p : ℤ[X]) : Polynomial.eval₂ (Int.castRingHom K) q p = Polynomial.aeval q p := by
  rw [Polynomial.aeval_def, RingHom.eq_intCast' (algebraMap ℤ K)]

private lemma qNegCFVal_eq_eval₂_div {K : Type*} [Field K] (q : K) :
    ∀ {c : List ℕ}, c ≠ [] →
      (∀ t : List ℕ, t ≠ [] → t <:+ c →
        Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen t) ≠ 0) →
      qNegCFVal q c =
        Polynomial.eval₂ (Int.castRingHom K) q (qNegCFNum c) /
          Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen c)
  | [], hne, _ => absurd rfl hne
  | [c₀], _, _ => by simp [eval₂_intCast_eq_aeval]
  | c₀ :: b :: rest, _, hden => by
    have hbr : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := qNegCFVal_eq_eval₂_div q hbr fun t ht hsuff ↦
      hden t ht (hsuff.trans (List.suffix_cons c₀ (b :: rest)))
    have hN : Polynomial.eval₂ (Int.castRingHom K) q (qNegCFNum (b :: rest)) ≠ 0 := by
      simpa [qNegCFDen_cons_cons] using
        hden (c₀ :: b :: rest) (List.cons_ne_nil _ _) List.suffix_rfl
    have hD : Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen (b :: rest)) ≠ 0 :=
      hden (b :: rest) hbr (List.suffix_cons c₀ (b :: rest))
    rw [qNegCFVal_cons_cons, ih, qNegCFNum_cons_cons, qNegCFDen_cons_cons]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      eval₂_intCast_eq_aeval, aeval_polyQInt] at hN hD ⊢
    field_simp [hN, hD]

/-- Evaluation of `PaperLib.GenContFract.qNegCFVal` as a polynomial quotient `N(q) / D(q)` in any
field `K`
at which every nonempty suffix of `c` has nonzero continuant denominator. -/
theorem qNegCFVal_eq_aeval_div {K : Type*} [Field K] (q : K) {c : List ℕ} (hc : c ≠ [])
    (hden : ∀ t : List ℕ, t ≠ [] → t <:+ c → Polynomial.aeval q (qNegCFDen t) ≠ 0) :
    qNegCFVal q c =
      Polynomial.aeval q (qNegCFNum c) / Polynomial.aeval q (qNegCFDen c) := by
  simpa only [eval₂_intCast_eq_aeval] using
    qNegCFVal_eq_eval₂_div q hc fun t ht hsuff ↦ by
      simpa only [eval₂_intCast_eq_aeval] using hden t ht hsuff

private lemma eval₂_ratFunc_X_eq_algebraMap (p : ℤ[X]) :
    Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ) p =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [← RatFunc.algebraMap_X]

/-- Unconditional evaluation of `PaperLib.GenContFract.qNegCFVal RatFunc.X c` in `RatFunc ℚ`. -/
theorem qNegCFVal_ratFunc_X {c : List ℕ} (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) :
    qNegCFVal (RatFunc.X : RatFunc ℚ) c =
      Polynomial.aeval (RatFunc.X : RatFunc ℚ) (qNegCFNum c) /
        Polynomial.aeval (RatFunc.X : RatFunc ℚ) (qNegCFDen c) := by
  have hne : c ≠ [] := by
    rcases hc with rfl | ⟨hne, _⟩
    · simp
    · exact hne
  have hval := qNegCFVal_eq_eval₂_div (RatFunc.X : RatFunc ℚ) hne fun t ht hsuff ↦ ?_
  · simpa only [eval₂_intCast_eq_aeval] using hval
  · have ht_cond : t = [1] ∨ (t ≠ [] ∧ ∀ x ∈ t, 2 ≤ x) := by
      rcases hc with rfl | ⟨_, hge⟩
      · rcases hsuff with ⟨p, hp⟩
        cases p with
        | nil => left; simpa using hp
        | cons _ _ =>
          have hlen := congrArg List.length hp
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact absurd this ht
      · exact Or.inr ⟨ht, fun x hx ↦ hge x (hsuff.mem hx)⟩
    have hcoeff : ((qNegCFDen t).map (Int.castRingHom ℚ)).coeff 0 = 1 := by
      rw [Polynomial.coeff_map, qNegCFDen_coeff_zero ht_cond, map_one]
    have hpoly_ne : (qNegCFDen t).map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact zero_ne_one hcoeff
    rw [eval₂_ratFunc_X_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero hpoly_ne

private lemma real_qInt_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qInt_succ']; exact add_nonneg zero_le_one (mul_nonneg hq ih)

private lemma real_qInt_ge_one {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ qInt q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qInt_succ']
  linarith [mul_nonneg hq (real_qInt_nonneg hq m)]

/-- Over `ℝ`, for `q ≥ 0` and `c ≠ []` with all entries `≥ 2`, the integer continuant
polynomials satisfy `0 < aeval q (qNegCFDen c) ≤ aeval q (qNegCFNum c)` (and strict inequality for
`q > 0`). -/
lemma real_nonneg_aeval_qNegCFDen_le_qNegCFNum {q : ℝ} (hq : 0 ≤ q) :
    ∀ {c : List ℕ}, c ≠ [] → (∀ x ∈ c, 2 ≤ x) →
      0 < Polynomial.aeval q (qNegCFDen c) ∧
        Polynomial.aeval q (qNegCFDen c) ≤ Polynomial.aeval q (qNegCFNum c) ∧
        (0 < q → Polynomial.aeval q (qNegCFDen c) < Polynomial.aeval q (qNegCFNum c))
  | [], hne, _ => absurd rfl hne
  | [c₀], _, hge => by
    have hc₀ : 2 ≤ c₀ := hge c₀ List.mem_cons_self
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ c₀ - 1)
    have hc1 : c₀ = m + 2 := by omega
    subst hc1
    simp only [qNegCFDen_singleton, map_one, qNegCFNum_singleton, aeval_polyQInt]
    refine ⟨zero_lt_one, real_qInt_ge_one hq (by omega), fun hqpos ↦ ?_⟩
    rw [qInt_succ']
    have hge1 : 1 ≤ qInt q (m + 1) := real_qInt_ge_one hq (by omega)
    nlinarith
  | c₀ :: b :: rest, _, hge => by
    have ih := real_nonneg_aeval_qNegCFDen_le_qNegCFNum hq (List.cons_ne_nil b rest)
      fun x hx ↦ hge x (List.mem_cons_of_mem c₀ hx)
    obtain ⟨hDpos, hDN, hDN_strict⟩ := ih
    have hc₀ : 2 ≤ c₀ := hge c₀ List.mem_cons_self
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ c₀ - 1)
    have hc1 : c₀ = m + 2 := by omega
    subst hc1
    rw [qNegCFDen_cons_cons, qNegCFNum_cons_cons, map_sub, map_mul, map_mul, map_pow,
      Polynomial.aeval_X, aeval_polyQInt, qInt_succ (q := q) (m + 1),
      show m + 2 - 1 = m + 1 from rfl]
    have hqm : 1 ≤ qInt q (m + 1) := real_qInt_ge_one hq (by omega)
    set N := Polynomial.aeval q (qNegCFNum (b :: rest))
    set D := Polynomial.aeval q (qNegCFDen (b :: rest))
    have hNpos : 0 < N := hDpos.trans_le hDN
    refine ⟨hNpos, ?_, fun hqpos ↦ ?_⟩
    · nlinarith [pow_nonneg hq (m + 1)]
    · have hpow_pos : 0 < q ^ (m + 1) := pow_pos hqpos (m + 1)
      have hstrict := hDN_strict hqpos
      nlinarith

end PolyContinuant

/-! ### 3. Regular-to-negative conversion, Theorem 2.1, and uniqueness -/

section RegToNeg

open scoped Polynomial

/-- Normalizes a nonempty list of positive integers to even length (preserving `[1]`) via the
trailing regular-CF identity `[..., a, 1] = [..., a + 1]` and `[..., a] = [..., a - 1, 1]`. -/
@[expose] def normalizeEven : List ℕ → List ℕ
  | [] => []
  | [a] => if a = 1 then [1] else [a - 1, 1]
  | [a, b] => [a, b]
  | [a, b, c] => if c = 1 then [a, b + 1] else [a, b, c - 1, 1]
  | a :: b :: c :: d :: rest => a :: b :: normalizeEven (c :: d :: rest)

/-- Defining equation for `PaperLib.GenContFract.normalizeEven`. -/
lemma normalizeEven_def (l : List ℕ) :
    normalizeEven l =
      match l with
      | [] => []
      | [a] => if a = 1 then [1] else [a - 1, 1]
      | [a, b] => [a, b]
      | [a, b, c] => if c = 1 then [a, b + 1] else [a, b, c - 1, 1]
      | a :: b :: c :: d :: rest => a :: b :: normalizeEven (c :: d :: rest) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl

@[simp, grind =] lemma normalizeEven_nil : normalizeEven [] = [] := rfl

@[simp, grind =] lemma normalizeEven_singleton_one : normalizeEven [1] = [1] := by
  simp [normalizeEven]

@[simp, grind =] lemma normalizeEven_pair (a b : ℕ) : normalizeEven [a, b] = [a, b] := rfl

@[simp, grind =] lemma normalizeEven_triple_one (a b : ℕ) :
    normalizeEven [a, b, 1] = [a, b + 1] := by simp [normalizeEven]

private lemma normalizeEven_singleton_ne_one {a : ℕ} (ha : a ≠ 1) :
    normalizeEven [a] = [a - 1, 1] := by
  change (if a = 1 then [1] else [a - 1, 1]) = [a - 1, 1]
  exact ite_eq_right ha

private lemma normalizeEven_cons_cons_of_ne (a b : ℕ) {rest : List ℕ} (h : rest ≠ [1]) :
    normalizeEven (a :: b :: rest) = a :: b :: normalizeEven rest := by
  rcases rest with _ | ⟨c, _ | ⟨d, tl⟩⟩
  · rfl
  · have hc : c ≠ 1 := fun h1 ↦ h (h1 ▸ rfl)
    change (if c = 1 then [a, b + 1] else [a, b, c - 1, 1]) =
      a :: b :: (if c = 1 then [1] else [c - 1, 1])
    rw [ite_eq_right hc, ite_eq_right hc]
  · rfl

/-- On even-length lists, `PaperLib.GenContFract.normalizeEven` is the identity. -/
lemma normalizeEven_eq_self_of_even : ∀ {a : List ℕ}, Even a.length → normalizeEven a = a
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hrest : Even rest.length := by simpa [Nat.even_add] using h
    have hne1 : rest ≠ [1] := fun h1 ↦ by simp [h1] at hrest
    rw [normalizeEven_cons_cons_of_ne a b hne1, normalizeEven_eq_self_of_even hrest]

/-- `PaperLib.GenContFract.normalizeEven a` is nonempty whenever `a` is nonempty. -/
lemma normalizeEven_ne_nil : ∀ {a : List ℕ}, a ≠ [] → normalizeEven a ≠ []
  | [], h => absurd rfl h
  | [a], _ => by
    by_cases h1 : a = 1
    · subst h1; simp
    · simp [normalizeEven_singleton_ne_one h1]
  | a :: b :: rest, _ => by
    by_cases h1 : rest = [1]
    · subst h1; simp
    · simp [normalizeEven_cons_cons_of_ne a b h1]

/-- `PaperLib.GenContFract.normalizeEven` preserves positivity (`1 ≤ x`) of entries. -/
lemma one_le_of_mem_normalizeEven :
    ∀ {a : List ℕ}, (∀ x ∈ a, 1 ≤ x) → ∀ x ∈ normalizeEven a, 1 ≤ x
  | [], _, x, hx => by simp at hx
  | [a], h, x, hx => by
    have ha := h a List.mem_cons_self
    by_cases h1 : a = 1
    · subst h1; simp only [normalizeEven_singleton_one, List.mem_singleton] at hx; omega
    · rw [normalizeEven_singleton_ne_one h1] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  | a :: b :: rest, h, x, hx => by
    have ha := h a List.mem_cons_self
    have hb := h b (by simp)
    by_cases h1 : rest = [1]
    · subst h1
      rw [normalizeEven_triple_one] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · rw [normalizeEven_cons_cons_of_ne a b h1] at hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hb
        · exact one_le_of_mem_normalizeEven
            (fun y hy ↦ h y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy))) x hx2

/-- `PaperLib.GenContFract.normalizeEven a` has even length whenever `a ≠ []` and `a ≠ [1]`. -/
lemma even_length_normalizeEven :
    ∀ {a : List ℕ}, a ≠ [] → a ≠ [1] → Even (normalizeEven a).length
  | [], hne, _ => absurd rfl hne
  | [a], _, hne1 => by
    rw [normalizeEven_singleton_ne_one (fun h ↦ hne1 (h ▸ rfl))]
    simp
  | a :: b :: rest, _, _ => by
    by_cases h1 : rest = [1]
    · subst h1; simp
    · rw [normalizeEven_cons_cons_of_ne a b h1]
      cases rest with
      | nil => simp
      | cons c tl =>
        have ih := even_length_normalizeEven (List.cons_ne_nil c tl) h1
        simpa [Nat.even_add] using ih

/-- Unconditional preservation of `PaperLib.GenContFract.qRegCFValAux` under `normalizeEven` for
positive
lists. -/
lemma qRegCFValAux_normalizeEven {K : Type*} [Field K] (q₁ q₂ : K) :
    ∀ {a : List ℕ}, (∀ x ∈ a, 1 ≤ x) →
      qRegCFValAux q₁ q₂ (normalizeEven a) = qRegCFValAux q₁ q₂ a
  | [], _ => rfl
  | [a], h => by
    have ha := h a List.mem_cons_self
    by_cases h1 : a = 1
    · subst h1; rfl
    · rw [normalizeEven_singleton_ne_one h1]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ a)
      have ha2 : a = m + 2 := by omega
      subst ha2
      simp [qInt_succ]
  | a :: b :: rest, h => by
    by_cases h1 : rest = [1]
    · subst h1; simp [qInt_succ]
    · have ih := qRegCFValAux_normalizeEven q₁ q₂ (a := rest)
        fun y hy ↦ h y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy))
      rw [normalizeEven_cons_cons_of_ne a b h1]
      cases rest with
      | nil => rfl
      | cons c tl =>
        have hne : normalizeEven (c :: tl) ≠ [] := normalizeEven_ne_nil (List.cons_ne_nil c tl)
        rcases List.exists_cons_of_ne_nil hne with ⟨z, zs, hz⟩
        rw [hz] at ih ⊢
        simp only [qRegCFValAux_cons_cons] at ih ⊢
        rw [ih]

/-- Increments the head element of a nonempty list by `1`. -/
@[expose] def incHead : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + 1) :: xs

/-- Defining equation for `PaperLib.GenContFract.incHead`. -/
lemma incHead_def (l : List ℕ) :
    incHead l = match l with | [] => [] | x :: xs => (x + 1) :: xs := by
  cases l <;> rfl

@[simp, grind =] lemma incHead_nil : incHead [] = [] := rfl

@[simp, grind =] lemma incHead_cons (x : ℕ) (xs : List ℕ) : incHead (x :: xs) = (x + 1) :: xs :=
  rfl

/-- Converts an even-length positive regular continued fraction to a negative continued fraction
list. -/
@[expose] def toNegEven : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | [a, b] => (a + 1) :: List.replicate (b - 1) 2
  | a :: b :: c :: rest =>
    (a + 1) :: List.replicate (b - 1) 2 ++ incHead (toNegEven (c :: rest))

/-- Defining equation for `PaperLib.GenContFract.toNegEven`. -/
lemma toNegEven_def (l : List ℕ) :
    toNegEven l =
      match l with
      | [] => []
      | [a] => [a]
      | [a, b] => (a + 1) :: List.replicate (b - 1) 2
      | a :: b :: c :: rest =>
        (a + 1) :: List.replicate (b - 1) 2 ++ incHead (toNegEven (c :: rest)) := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl

@[simp, grind =] lemma toNegEven_nil : toNegEven [] = [] := rfl

@[simp, grind =] lemma toNegEven_singleton (a : ℕ) : toNegEven [a] = [a] := rfl

@[simp, grind =] lemma toNegEven_pair (a b : ℕ) :
    toNegEven [a, b] = (a + 1) :: List.replicate (b - 1) 2 := rfl

/-- Two-element recursive step for `PaperLib.GenContFract.toNegEven` on a nonempty tail. -/
lemma toNegEven_cons_cons_of_ne_nil (a b : ℕ) {rest : List ℕ} (h : rest ≠ []) :
    toNegEven (a :: b :: rest) =
      (a + 1) :: List.replicate (b - 1) 2 ++ incHead (toNegEven rest) := by
  cases rest with | nil => exact absurd rfl h | cons _ _ => rfl

/-- Canonical conversion from a regular continued fraction list to a negative continued fraction
list (mapping `[1] ↦ [1]` and normalizing all other positive lists to even length). -/
@[expose] def regToNeg (a : List ℕ) : List ℕ := toNegEven (normalizeEven a)

/-- Defining equation for `PaperLib.GenContFract.regToNeg`. -/
lemma regToNeg_def (a : List ℕ) : regToNeg a = toNegEven (normalizeEven a) := rfl

@[simp, grind =] lemma regToNeg_nil : regToNeg [] = [] := rfl

@[simp, grind =] lemma regToNeg_singleton_one : regToNeg [1] = [1] := rfl

/-- `PaperLib.GenContFract.toNegEven a` is nonempty for any nonempty even-length list `a`. -/
lemma toNegEven_ne_nil : ∀ {a : List ℕ}, a ≠ [] → Even a.length → toNegEven a ≠ []
  | [], hne, _ => absurd rfl hne
  | [_], _, hev => by simp at hev
  | [_, _], _, _ => by simp
  | _ :: _ :: _ :: _, _, _ => by simp [toNegEven]

/-- Every entry of `PaperLib.GenContFract.toNegEven a` is at least `2` for even-length positive
lists `a`. -/
lemma two_le_of_mem_toNegEven :
    ∀ {a : List ℕ}, Even a.length → (∀ x ∈ a, 1 ≤ x) → ∀ c ∈ toNegEven a, 2 ≤ c
  | [], _, _, _, hc => by simp at hc
  | [_], hev, _, _, _ => by simp at hev
  | [a, b], _, hpos, c, hc => by
    simp only [toNegEven_pair, List.mem_cons, List.mem_replicate] at hc
    rcases hc with rfl | ⟨_, rfl⟩
    · have := hpos a List.mem_cons_self; omega
    · exact le_rfl
  | a :: b :: c :: rest, hev, hpos, x, hx => by
    have hrest_ev : Even (c :: rest).length := by simpa [Nat.even_add] using hev
    have hrest_pos : ∀ y ∈ c :: rest, 1 ≤ y :=
      fun y hy ↦ hpos y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy))
    have ih := two_le_of_mem_toNegEven hrest_ev hrest_pos
    rcases List.exists_cons_of_ne_nil (toNegEven_ne_nil (by simp) hrest_ev) with ⟨z, zs, hz⟩
    rw [toNegEven_cons_cons_of_ne_nil a b (List.cons_ne_nil c rest), hz, List.cons_append] at hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · have := hpos a List.mem_cons_self; omega
    · rcases List.mem_append.mp hrest with hrep | hmem
      · rw [(List.mem_replicate.mp hrep).2]
      · rcases List.mem_cons.mp hmem with rfl | hzs
        · have := ih z (by rw [hz]; exact List.mem_cons_self); omega
        · exact ih x (by rw [hz]; exact List.mem_cons_of_mem z hzs)

/-- `PaperLib.GenContFract.regToNeg a` is nonempty whenever `a` is nonempty. -/
lemma regToNeg_ne_nil {a : List ℕ} (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x) :
    regToNeg a ≠ [] := by
  by_cases h1 : a = [1]
  · subst h1; simp
  · rw [regToNeg_def]
    exact toNegEven_ne_nil (normalizeEven_ne_nil ha) (even_length_normalizeEven ha h1)

/-- Every entry of `PaperLib.GenContFract.regToNeg a` is at least `2` when `a ≠ []`, `a ≠ [1]`,
and all
entries of `a` are at least `1`. -/
lemma two_le_of_mem_regToNeg {a : List ℕ} (ha : a ≠ []) (h1 : a ≠ [1]) (hpos : ∀ x ∈ a, 1 ≤ x) :
    ∀ c ∈ regToNeg a, 2 ≤ c := by
  rw [regToNeg_def]
  exact two_le_of_mem_toNegEven (even_length_normalizeEven ha h1) (one_le_of_mem_normalizeEven hpos)

private lemma one_add_mul_qInt_sub {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (1 + q) * qInt q (k + 1) - q * qInt q k = qInt q (k + 2) := by
  rw [qInt_succ (q := q) (k + 1), qInt_succ (q := q) k]
  ring

private lemma qNegCFPair_replicate_two :
    ∀ k : ℕ, 1 ≤ k →
      qNegCFNum (List.replicate k 2) = polyQInt ℤ (k + 1) ∧
        qNegCFDen (List.replicate k 2) = polyQInt ℤ k
  | 0, hk => by omega
  | 1, _ => by simp [polyQInt_succ]
  | k + 2, _ => by
    have ih := qNegCFPair_replicate_two (k + 1) (by omega)
    rw [List.replicate_succ, show List.replicate (k + 1) 2 = 2 :: List.replicate k 2 by rfl]
    refine ⟨?_, ?_⟩
    · rw [qNegCFNum_cons_cons, ← List.replicate_succ, ih.1, ih.2,
        show (2 : ℕ) - 1 = 1 from rfl, pow_one, polyQInt_succ ℤ 1,
        polyQInt_one]
      simpa [polyQInt_def] using
        one_add_mul_qInt_sub (Polynomial.X : ℤ[X]) (k + 1)
    · rw [qNegCFDen_cons_cons, ← List.replicate_succ, ih.1]

private lemma qNegCFVal_replicate_two {K : Type*} [Field K] (q : K) :
    ∀ k : ℕ, 1 ≤ k → (∀ j, 1 ≤ j → j ≤ k → qInt q j ≠ 0) →
      qNegCFVal q (List.replicate k 2) = qInt q (k + 1) / qInt q k
  | 0, hk, _ => by omega
  | 1, _, _ => by simp
  | k + 2, _, hqi => by
    have ih := qNegCFVal_replicate_two q (k + 1) (by omega) fun j hj1 hjk ↦ hqi j hj1 (by omega)
    have hq1 : qInt q (k + 1) ≠ 0 := hqi (k + 1) (by omega) (by omega)
    have hq2 : qInt q (k + 2) ≠ 0 := hqi (k + 2) (by omega) (le_refl _)
    rw [List.replicate_succ, qNegCFVal_cons_of_ne_nil _ _ (by simp [List.replicate_succ]),
      ih, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      qInt_succ' q 1, qInt_one_right, mul_one]
    have hid := one_add_mul_qInt_sub q (k + 1)
    field_simp [hq1, hq2]
    exact hid

private lemma qNegCFPair_incHead :
    ∀ {c : List ℕ}, c ≠ [] → (∀ x ∈ c, 2 ≤ x) →
      qNegCFNum (incHead c) = qNegCFDen c + Polynomial.X * qNegCFNum c ∧
        qNegCFDen (incHead c) = qNegCFDen c
  | [], hne, _ => absurd rfl hne
  | [c₀], _, _ => by simp [polyQInt_def, qInt_succ']
  | c₀ :: b :: rest, _, hge => by
    have hc₀ : 2 ≤ c₀ := hge c₀ List.mem_cons_self
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ c₀ - 1)
    have hc1 : c₀ = m + 2 := by omega
    subst hc1
    simp only [incHead_cons, qNegCFNum_cons_cons, qNegCFDen_cons_cons,
      show m + 2 + 1 - 1 = m + 2 from rfl, show m + 2 - 1 = m + 1 from rfl,
      polyQInt_def, qInt_succ' (Polynomial.X : ℤ[X]) (m + 2), pow_succ']
    refine ⟨?_, trivial⟩
    ring

private lemma qNegCFPair_replicate_append_incHead {c : List ℕ} (hc : c ≠ [])
    (hge : ∀ x ∈ c, 2 ≤ x) :
    ∀ i : ℕ,
      qNegCFNum (List.replicate i 2 ++ incHead c) =
        qNegCFDen c + Polynomial.X * polyQInt ℤ (i + 1) * qNegCFNum c ∧
      qNegCFDen (List.replicate i 2 ++ incHead c) =
        if i = 0 then qNegCFDen c
        else qNegCFDen c + Polynomial.X * polyQInt ℤ i * qNegCFNum c
  | 0 => by simpa [polyQInt_one] using qNegCFPair_incHead hc hge
  | i + 1 => by
    have ih := qNegCFPair_replicate_append_incHead hc hge i
    have hne : List.replicate i 2 ++ incHead c ≠ [] := by
      cases c with | nil => exact absurd rfl hc | cons _ _ => simp
    rw [List.replicate_succ, List.cons_append, qNegCFNum_cons_of_ne_nil _ hne,
      qNegCFDen_cons_of_ne_nil _ hne, ih.1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine ⟨?_, trivial⟩
    rw [ih.2]
    have hpoly : polyQInt ℤ 2 = 1 + Polynomial.X := by
      simp [polyQInt_def, qInt_succ']
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hpoly]
    by_cases hi : i = 0
    · subst hi; simp [polyQInt_def, qInt_succ']; ring
    · rw [ite_eq_right hi]
      have hid := one_add_mul_qInt_sub (Polynomial.X : ℤ[X]) i
      simp only [polyQInt_def] at hid ⊢
      linear_combination (Polynomial.X * qNegCFNum c) * hid

private lemma qNegCFVal_replicate_append_incHead {K : Type*} [Field K] (q : K)
    {c : List ℕ} (hc : c ≠ []) (hge : ∀ x ∈ c, 2 ≤ x) :
    ∀ i : ℕ,
      (∀ j, 1 ≤ j → j ≤ i + 1 → 1 + q * qInt q j * qNegCFVal q c ≠ 0) →
      qNegCFVal q (List.replicate i 2 ++ incHead c) =
        (1 + q * qInt q (i + 1) * qNegCFVal q c) /
          (1 + q * qInt q i * qNegCFVal q c)
  | 0, _ => by
    rcases List.exists_cons_of_ne_nil hc with ⟨c₀, tl, rfl⟩
    have hc₀ : 1 ≤ c₀ := Nat.le_of_lt (hge c₀ List.mem_cons_self)
    simp [qNegCFVal_succ_cons q hc₀ tl]
  | i + 1, hnz => by
    have ih := qNegCFVal_replicate_append_incHead q hc hge i fun j hj1 hji ↦ hnz j hj1 (by omega)
    have hne : List.replicate i 2 ++ incHead c ≠ [] := by
      cases c with | nil => exact absurd rfl hc | cons _ _ => simp
    have hden_ne : 1 + q * qInt q (i + 1) * qNegCFVal q c ≠ 0 :=
      hnz (i + 1) (by omega) (by omega)
    have hden_i : 1 + q * qInt q i * qNegCFVal q c ≠ 0 := by
      cases i with | zero => simp | succ k => exact hnz (k + 1) (by omega) (by omega)
    rw [List.replicate_succ, List.cons_append, qNegCFVal_cons_of_ne_nil _ _ hne, ih,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, qInt_succ' q 1, qInt_one_right,
      mul_one]
    have hid := one_add_mul_qInt_sub q i
    field_simp [hden_ne, hden_i]
    linear_combination (q * qNegCFVal q c) * hid

private lemma qRegCF_step_eq_qNegCF_step {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (a b : ℕ) {u : K} (hb : 1 ≤ b) (hu : u ≠ 0)
    (h1 : 1 + q * qInt q b * u ≠ 0) (h2 : 1 + q * qInt q (b - 1) * u ≠ 0) :
    qInt q a + q ^ a / (qInt q⁻¹ b + (q⁻¹) ^ b / u) =
      qInt q (a + 1) -
        q ^ a / ((1 + q * qInt q b * u) / (1 + q * qInt q (b - 1) * u)) := by
  have hinv_div : qInt q⁻¹ b = q * qInt q b / q ^ b :=
    eq_div_of_mul_eq (pow_ne_zero b hq) (by rw [mul_comm, PaperLib.QAnalogue.qInt_inv_mul hq b])
  have hsub : qInt q (b - 1) = qInt q b - q ^ (b - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hb
    rw [show b - 1 = m by omega, show b = m + 1 by omega, qInt_succ]; ring
  set B := qInt q b
  have h1' : 1 + q * B * u ≠ 0 := h1
  have hqinv : qInt q⁻¹ b + (q⁻¹) ^ b / u ≠ 0 := fun h0 ↦ h1' <| by
    rw [hinv_div, inv_pow] at h0
    have hmul : (q * B / q ^ b + (q ^ b)⁻¹ / u) * (q ^ b * u) = 0 := by rw [h0, zero_mul]
    field_simp [hq, hu] at hmul; linear_combination hmul
  have hLHS : q ^ a / (qInt q⁻¹ b + (q⁻¹) ^ b / u) =
      (q ^ a * q ^ b * u) / (1 + q * B * u) := by
    rw [div_eq_div_iff hqinv h1', hinv_div, inv_pow]
    field_simp [hq, hu]; ring
  have hRHS : q ^ a / ((1 + q * B * u) / (1 + q * qInt q (b - 1) * u)) =
      (q ^ a * (1 + q * (B - q ^ (b - 1)) * u)) / (1 + q * B * u) := by
    rw [div_div_eq_mul_div, hsub]
  rw [hLHS, hRHS, qInt_succ q a]
  rw [eq_sub_iff_add_eq, add_assoc, add_right_inj, ← add_div, div_eq_iff h1']
  have hpow : q ^ b = q * q ^ (b - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
    simp [pow_succ']
  rw [hpow]; ring

private lemma qRegCFVal_toNegEven {K : Type*} [Field K] (q : K) :
    ∀ {a : List ℕ}, Even a.length → a ≠ [] → (∀ x ∈ a, 1 ≤ x) →
      (∀ t : List ℕ, t ≠ [] → t <:+ toNegEven a →
        Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen t) ≠ 0) →
      (∀ e : List ℕ, Even e.length → e ≠ [] → e <:+ a →
        Polynomial.eval₂ (Int.castRingHom K) q (qNegCFNum (toNegEven e)) ≠ 0) →
      qRegCFVal q a = qNegCFVal q (toNegEven a)
  | [], _, hne, _, _, _ => absurd rfl hne
  | [_], hev, _, _, _, _ => by simp at hev
  | [_, _, _], hev, _, _, _, _ => by
    obtain ⟨m, hm⟩ := hev; simp only [List.length_cons, List.length_nil] at hm; omega
  | [a₀, b₀], _, _, hpos, hden, _ => by
    by_cases hq0 : q = 0
    · subst hq0
      rw [qRegCFVal_zero_of_pos (by simp) hpos,
        qNegCFVal_zero_of_two_le (Or.inr ⟨toNegEven_ne_nil (by simp) (by simp),
          two_le_of_mem_toNegEven (by simp) hpos⟩)]
    · have hb₀ : 1 ≤ b₀ := hpos b₀ (by simp)
      rcases eq_or_lt_of_le hb₀ with h1 | hb2
      · rw [← h1]; simp [qRegCFVal_def, qInt_succ]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b₀ - 1)
        have hb_eq : b₀ = k + 2 := by omega
        subst hb_eq
        have hqi : ∀ j, 1 ≤ j → j ≤ k + 1 → qInt q j ≠ 0 := fun j hj1 hjk ↦ by
          have hre : List.replicate (k + 1) 2 =
              List.replicate (k + 1 - j) 2 ++ List.replicate j 2 := by
            rw [← List.replicate_add, show k + 1 - j + j = k + 1 by omega]
          have hsuff : List.replicate j 2 <:+ toNegEven [a₀, k + 2] := by
            rw [toNegEven_pair, show k + 2 - 1 = k + 1 from rfl, hre]
            exact (List.suffix_append _ _).trans (List.suffix_cons _ _)
          have hd := hden (List.replicate j 2) (by
            rcases Nat.exists_eq_add_of_le' hj1 with ⟨m, rfl⟩; simp [List.replicate_succ]) hsuff
          rwa [(qNegCFPair_replicate_two j hj1).2, eval₂_intCast_eq_aeval,
            aeval_polyQInt] at hd
        have htop := hden _ (toNegEven_ne_nil (by simp) (by simp)) List.suffix_rfl
        rw [toNegEven_pair, show k + 2 - 1 = k + 1 from rfl, List.replicate_succ,
          qNegCFDen_cons_cons, ← List.replicate_succ,
          (qNegCFPair_replicate_two (k + 1) (by omega)).1, eval₂_intCast_eq_aeval,
          aeval_polyQInt] at htop
        have hinv_div : qInt q⁻¹ (k + 2) =
            q * qInt q (k + 2) / q ^ (k + 2) :=
          eq_div_of_mul_eq (pow_ne_zero _ hq0) (by rw [mul_comm,
  PaperLib.QAnalogue.qInt_inv_mul hq0])
        have hqk1 : qInt q (k + 1) ≠ 0 := hqi (k + 1) (by omega) (le_refl _)
        have hsub : qInt q (k + 1) = qInt q (k + 2) - q ^ (k + 1) := by
          rw [show k + 2 = k + 1 + 1 from rfl, qInt_succ q (k + 1)]; ring
        rw [toNegEven_pair, show k + 2 - 1 = k + 1 from rfl,
          qNegCFVal_cons_of_ne_nil _ _ (by simp [List.replicate_succ]),
          qNegCFVal_replicate_two q (k + 1) (by omega) hqi, qRegCFVal_def,
          qRegCFValAux_cons_cons, qRegCFValAux_singleton, qInt_succ q a₀,
          show a₀ + 1 - 1 = a₀ from rfl, hinv_div]
        rw [hsub] at hqk1 ⊢
        simp only [show k + 2 = k + 1 + 1 from rfl, qInt_succ, pow_succ']
          at htop hqk1 ⊢
        field_simp [hq0, htop, hqk1]; ring
  | a₀ :: b₀ :: c₀ :: d₀ :: rest, hev, _, hpos, hden, heven => by
    by_cases hq0 : q = 0
    · subst hq0
      rw [qRegCFVal_zero_of_pos (by simp) hpos,
        qNegCFVal_zero_of_two_le (Or.inr ⟨toNegEven_ne_nil (by simp) hev,
          two_le_of_mem_toNegEven hev hpos⟩)]
    · set r := c₀ :: d₀ :: rest
      have hr_ev : Even r.length := by simpa [Nat.even_add] using hev
      have hr_pos : ∀ x ∈ r, 1 ≤ x :=
        fun x hx ↦ hpos x (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem b₀ hx))
      set c' := toNegEven r
      have hc'_ne : c' ≠ [] := toNegEven_ne_nil (by simp) hr_ev
      have hc'_ge : ∀ x ∈ c', 2 ≤ x := two_le_of_mem_toNegEven hr_ev hr_pos
      have hto : toNegEven (a₀ :: b₀ :: r) =
          (a₀ + 1) :: List.replicate (b₀ - 1) 2 ++ incHead c' :=
        toNegEven_cons_cons_of_ne_nil a₀ b₀ (by simp)
      have hden_r : ∀ t : List ℕ, t ≠ [] → t <:+ c' →
          Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen t) ≠ 0 := fun t ht hsuff ↦ by
        rcases List.exists_cons_of_ne_nil hc'_ne with ⟨z, zs, hz⟩
        by_cases hfull : t = c'
        · subst hfull
          have hinc : incHead c' <:+ toNegEven (a₀ :: b₀ :: r) := by
            rw [hto, List.cons_append]; exact (List.suffix_append _ _).trans (List.suffix_cons _ _)
          have hnz := hden (incHead c') (by rw [hz]; simp) hinc
          rwa [(qNegCFPair_incHead hc'_ne hc'_ge).2] at hnz
        · have hzs : t <:+ zs := by
            rcases hsuff with ⟨p, hp⟩
            cases p with
            | nil => exact absurd (by simpa using hp) hfull
            | cons _ ps => rw [hz] at hp; exact ⟨ps, (List.cons.inj hp).2⟩
          have ht_suff : t <:+ toNegEven (a₀ :: b₀ :: r) := by
            rw [hto, List.cons_append]
            have h1 : incHead c' <:+ List.replicate (b₀ - 1) 2 ++ incHead c' :=
              List.suffix_append _ _
            have h2 : zs <:+ (z + 1) :: zs := List.suffix_cons _ _
            rw [← incHead_cons, ← hz] at h2
            exact hzs.trans (h2.trans (h1.trans (List.suffix_cons _ _)))
          exact hden t ht ht_suff
      have ih := qRegCFVal_toNegEven q hr_ev (by simp) hr_pos hden_r fun e he hne' hsuff ↦
        heven e he hne' (hsuff.trans ((List.suffix_cons b₀ r).trans (List.suffix_cons a₀ _)))
      set u := qNegCFVal q c'
      have hu_div := qNegCFVal_eq_eval₂_div q hc'_ne hden_r
      have hN₀ : Polynomial.eval₂ (Int.castRingHom K) q (qNegCFNum c') ≠ 0 :=
        heven r hr_ev (by simp) ((List.suffix_cons b₀ r).trans (List.suffix_cons a₀ _))
      have hD₀ : Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen c') ≠ 0 :=
        hden_r c' hc'_ne List.suffix_rfl
      have hu_ne : u ≠ 0 := by dsimp only [u]; rw [hu_div]; exact div_ne_zero hN₀ hD₀
      have hlin_ne : ∀ j, 1 ≤ j → j ≤ b₀ → 1 + q * qInt q j * u ≠ 0 :=
        fun j hj1 hjb ↦ by
        set i := j - 1
        set ti := List.replicate i 2 ++ incHead c'
        have hti_ne : ti ≠ [] := by
          rcases List.exists_cons_of_ne_nil hc'_ne with ⟨z, zs, hz⟩; simp [ti, hz]
        have hti_suff : ∃ x : ℕ, (x :: ti) <:+ toNegEven (a₀ :: b₀ :: r) := by
          by_cases hil : i = b₀ - 1
          · refine ⟨a₀ + 1, ?_⟩; rw [hto, ← hil]; exact List.suffix_rfl
          · refine ⟨2, ?_⟩
            have hre2 : List.replicate (b₀ - 1) 2 =
                List.replicate (b₀ - 1 - (i + 1)) 2 ++ 2 :: List.replicate i 2 := by
              rw [← List.replicate_succ, ← List.replicate_add,
                show b₀ - 1 - (i + 1) + (i + 1) = b₀ - 1 by omega]
            rw [hto, List.cons_append, hre2, List.append_assoc, List.cons_append]
            exact (List.suffix_append _ _).trans (List.suffix_cons _ _)
        obtain ⟨x, hx⟩ := hti_suff
        have hden_x := hden (x :: ti) (List.cons_ne_nil x ti) hx
        rw [qNegCFDen_cons_of_ne_nil x hti_ne,
          (qNegCFPair_replicate_append_incHead hc'_ne hc'_ge i).1,
          show i + 1 = j by omega] at hden_x
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
          eval₂_intCast_eq_aeval, aeval_polyQInt] at hden_x
        dsimp only [u]; rw [hu_div]; intro h0; apply hden_x
        simp only [eval₂_intCast_eq_aeval] at h0
        have hmul := congrArg (· * Polynomial.aeval q (qNegCFDen c')) h0
        rw [zero_mul, add_mul, mul_assoc (q * qInt q j), div_mul_cancel₀ _
          (by simpa [eval₂_intCast_eq_aeval] using hD₀)] at hmul
        simpa [add_comm, mul_comm] using hmul
      have hb₀ : 1 ≤ b₀ := hpos b₀ (by simp)
      have hval_tail := qNegCFVal_replicate_append_incHead q hc'_ne hc'_ge (b₀ - 1)
        fun j hj1 hjb ↦ hlin_ne j hj1 (by omega)
      rw [Nat.sub_add_cancel hb₀] at hval_tail
      have hne_tail : List.replicate (b₀ - 1) 2 ++ incHead c' ≠ [] := by
        rcases List.exists_cons_of_ne_nil hc'_ne with ⟨z, zs, hz⟩; simp [hz]
      have h1_b₀ : 1 + q * qInt q b₀ * u ≠ 0 := hlin_ne b₀ hb₀ (le_refl _)
      have h1_b₀1 : 1 + q * qInt q (b₀ - 1) * u ≠ 0 := by
        rcases eq_or_lt_of_le hb₀ with h1 | hb2
        · rw [← h1]; simp
        · exact hlin_ne (b₀ - 1) (by omega) (by omega)
      rw [hto, List.cons_append, qNegCFVal_cons_of_ne_nil _ _ hne_tail, hval_tail,
        qRegCFVal_def, qRegCFValAux_cons_cons, qRegCFValAux_cons_cons, ← qRegCFVal_def, ih,
        show a₀ + 1 - 1 = a₀ from rfl]
      exact qRegCF_step_eq_qNegCF_step hq0 a₀ b₀ hb₀ hu_ne h1_b₀ h1_b₀1

/-- **Morier-Genoud--Ovsienko Theorem 2.1 (`thm-1.1`)** over any field `K` away from the
intermediate continuant roots. -/
theorem qRegCFVal_eq_qNegCFVal_regToNeg {K : Type*} [Field K] (q : K) {a : List ℕ}
    (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x)
    (hden : ∀ t : List ℕ, t ≠ [] → t <:+ regToNeg a →
      Polynomial.eval₂ (Int.castRingHom K) q (qNegCFDen t) ≠ 0)
    (heven : ∀ e : List ℕ, Even e.length → e ≠ [] → e <:+ normalizeEven a →
      Polynomial.eval₂ (Int.castRingHom K) q (qNegCFNum (toNegEven e)) ≠ 0) :
    qRegCFVal q a = qNegCFVal q (regToNeg a) := by
  by_cases h1 : a = [1]
  · subst h1; simp
  · rw [qRegCFVal_def, ← qRegCFValAux_normalizeEven q q⁻¹ hpos, ← qRegCFVal_def, regToNeg_def]
    exact qRegCFVal_toNegEven q (even_length_normalizeEven ha h1) (normalizeEven_ne_nil ha)
      (one_le_of_mem_normalizeEven hpos) hden heven

/-- **Theorem 2.1 in `RatFunc ℚ`**: unconditional equality of regular and negative $q$-continued
fractions in `ℚ(X)` for any nonempty list of positive integers. -/
theorem qRegCFVal_ratFunc_X_eq_qNegCFVal {a : List ℕ} (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x) :
    qRegCFVal (RatFunc.X : RatFunc ℚ) a = qNegCFVal (RatFunc.X : RatFunc ℚ) (regToNeg a) := by
  by_cases h1 : a = [1]
  · subst h1; simp
  · refine qRegCFVal_eq_qNegCFVal_regToNeg (RatFunc.X : RatFunc ℚ) ha hpos ?_ ?_
    · intro t ht hsuff
      have hge := two_le_of_mem_regToNeg ha h1 hpos
      have hcoeff : ((qNegCFDen t).map (Int.castRingHom ℚ)).coeff 0 = 1 := by
        rw [Polynomial.coeff_map,
          qNegCFDen_coeff_zero (Or.inr ⟨ht, fun x hx ↦ hge x (hsuff.mem hx)⟩), map_one]
      have hne : (qNegCFDen t).map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
      rw [eval₂_ratFunc_X_eq_algebraMap]
      exact RatFunc.algebraMap_ne_zero hne
    · intro e he hne hsuff
      have he_pos : ∀ x ∈ e, 1 ≤ x :=
        fun x hx ↦ one_le_of_mem_normalizeEven hpos x (hsuff.mem hx)
      have hge := two_le_of_mem_toNegEven he he_pos
      have hcoeff : ((qNegCFNum (toNegEven e)).map (Int.castRingHom ℚ)).coeff 0 = 1 := by
        rw [Polynomial.coeff_map,
          qNegCFNum_coeff_zero (Or.inr ⟨toNegEven_ne_nil hne he, hge⟩), map_one]
      have hne0 : (qNegCFNum (toNegEven e)).map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
      rw [eval₂_ratFunc_X_eq_algebraMap]
      exact RatFunc.algebraMap_ne_zero hne0

/-- Unconditional **Theorem 2.1 over `ℝ` for `0 ≤ q`**. -/
theorem qRegCFVal_real_nonneg_eq_qNegCFVal {q : ℝ} (hq : 0 ≤ q) {a : List ℕ}
    (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x) :
    qRegCFVal q a = qNegCFVal q (regToNeg a) := by
  by_cases h1 : a = [1]
  · subst h1; simp
  · refine qRegCFVal_eq_qNegCFVal_regToNeg q ha hpos ?_ ?_
    · intro t ht hsuff
      rw [eval₂_intCast_eq_aeval]
      exact (real_nonneg_aeval_qNegCFDen_le_qNegCFNum hq ht
        fun x hx ↦ two_le_of_mem_regToNeg ha h1 hpos x (hsuff.mem hx)).1.ne'
    · intro e he hne hsuff
      rw [eval₂_intCast_eq_aeval]
      have he_pos : ∀ x ∈ e, 1 ≤ x :=
        fun x hx ↦ one_le_of_mem_normalizeEven hpos x (hsuff.mem hx)
      have h := real_nonneg_aeval_qNegCFDen_le_qNegCFNum hq (toNegEven_ne_nil hne he)
        (two_le_of_mem_toNegEven he he_pos)
      exact (h.1.trans_le h.2.1).ne'

private lemma finite_suffixes (L : List ℕ) : {t : List ℕ | t <:+ L}.Finite := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    refine (ih.insert (x :: xs)).subset fun t ht ↦ ?_
    rcases List.suffix_cons_iff.mp ht with rfl | h'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ h'

private lemma finite_aeval_complex_eq_zero {p : ℤ[X]} (hp : p.coeff 0 = 1) :
    {q : ℂ | Polynomial.aeval q p = 0}.Finite := by
  have hcoeff : (p.map (Int.castRingHom ℂ)).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, hp, map_one]
  have hne0 : p.map (Int.castRingHom ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  refine (p.map (Int.castRingHom ℂ)).roots.toFinset.finite_toSet.subset fun q hq ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots hne0, Polynomial.IsRoot.def, Polynomial.eval_map] at hq ⊢
  simpa [Polynomial.aeval_def] using hq

/-- **Theorem 2.1 over `ℂ`** outside a finite pole locus. -/
theorem exists_finite_bad_set_qRegCFVal_eq_qNegCFVal {a : List ℕ} (ha : a ≠ [])
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ q : ℂ, q ∉ S → qRegCFVal q a = qNegCFVal q (regToNeg a) := by
  by_cases h1 : a = [1]
  · exact ⟨∅, Set.finite_empty, fun q _ ↦ by subst h1; simp⟩
  · set S₁ : Set ℂ := ⋃ (t : List ℕ) (_ : t ∈ {t | t <:+ regToNeg a} ∩ {t | t ≠ []}),
      {q : ℂ | Polynomial.aeval q (qNegCFDen t) = 0}
    set S₂ : Set ℂ := ⋃ (e : List ℕ)
      (_ : e ∈ {e | e <:+ normalizeEven a} ∩ {e | Even e.length ∧ e ≠ []}),
      {q : ℂ | Polynomial.aeval q (qNegCFNum (toNegEven e)) = 0}
    refine ⟨S₁ ∪ S₂, Set.Finite.union ?_ ?_, fun q hq ↦ ?_⟩
    · refine ((finite_suffixes (regToNeg a)).inter_of_left _).biUnion fun t ht ↦ ?_
      exact finite_aeval_complex_eq_zero (qNegCFDen_coeff_zero (Or.inr ⟨ht.2,
        fun x hx ↦ two_le_of_mem_regToNeg ha h1 hpos x (ht.1.mem hx)⟩))
    · refine ((finite_suffixes (normalizeEven a)).inter_of_left _).biUnion fun e he ↦ ?_
      have he_pos : ∀ x ∈ e, 1 ≤ x :=
        fun x hx ↦ one_le_of_mem_normalizeEven hpos x (he.1.mem hx)
      exact finite_aeval_complex_eq_zero (qNegCFNum_coeff_zero (Or.inr
        ⟨toNegEven_ne_nil he.2.2 he.2.1, two_le_of_mem_toNegEven he.2.1 he_pos⟩))
    · refine qRegCFVal_eq_qNegCFVal_regToNeg q ha hpos ?_ ?_
      · intro t ht hsuff h0
        apply hq
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, ⟨hsuff, ht⟩,
          by simpa [eval₂_intCast_eq_aeval] using h0⟩)
      · intro e he hne hsuff h0
        apply hq
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, ⟨hsuff, he, hne⟩,
          by simpa [eval₂_intCast_eq_aeval] using h0⟩)

/-- Classical evaluation identity `negCFVal (regToNeg a) = regCFVal a` for positive `a`. -/
lemma negCFVal_regToNeg {a : List ℕ} (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x) :
    negCFVal (regToNeg a) = regCFVal a := by
  have hreal := qRegCFVal_real_nonneg_eq_qNegCFVal (q := (1 : ℝ)) zero_le_one ha hpos
  rw [qRegCFVal_one, qNegCFVal_one] at hreal
  exact_mod_cast hreal.symm

private lemma negCFVal_bounds_of_two_le :
    ∀ {c : List ℕ}, c ≠ [] → (∀ x ∈ c, 2 ≤ x) →
      1 < negCFVal c ∧
        (∀ c₀ rest, c = c₀ :: rest →
          (c₀ : ℚ) - 1 < negCFVal c ∧ negCFVal c ≤ c₀ ∧ (negCFVal c = c₀ ↔ rest = []))
  | [], hne, _ => absurd rfl hne
  | [c₀], _, hge => by
    have hc₀ : 2 ≤ c₀ := hge c₀ List.mem_cons_self
    refine ⟨by simp; omega, fun x rest hx ↦ ?_⟩
    rcases List.cons.inj hx with ⟨rfl, rfl⟩
    simp
  | c₀ :: b :: tl, _, hge => by
    have ih := negCFVal_bounds_of_two_le (List.cons_ne_nil b tl)
      fun x hx ↦ hge x (List.mem_cons_of_mem c₀ hx)
    have hinv_pos : 0 < (negCFVal (b :: tl))⁻¹ := inv_pos.mpr (by linarith [ih.1])
    have hinv_lt : (negCFVal (b :: tl))⁻¹ < 1 := (inv_lt_one₀ (by linarith [ih.1])).mpr ih.1
    have hc₀ : (2 : ℚ) ≤ c₀ := by exact_mod_cast hge c₀ List.mem_cons_self
    refine ⟨by rw [negCFVal_cons_cons]; linarith, fun x rest hx ↦ ?_⟩
    rcases List.cons.inj hx with ⟨rfl, rfl⟩
    rw [negCFVal_cons_cons]
    refine ⟨by linarith, by linarith, ⟨fun h ↦ by linarith, fun h ↦ by simp at h⟩⟩

/-- Uniqueness of negative continued fraction expansions with entries `≥ 2`. -/
theorem negCFVal_injective :
    ∀ {c₁ c₂ : List ℕ}, c₁ ≠ [] → c₂ ≠ [] → (∀ x ∈ c₁, 2 ≤ x) → (∀ x ∈ c₂, 2 ≤ x) →
      negCFVal c₁ = negCFVal c₂ → c₁ = c₂
  | [], _, h1, _, _, _, _ => absurd rfl h1
  | _, [], _, h2, _, _, _ => absurd rfl h2
  | a₁ :: r₁, a₂ :: r₂, _, _, h1, h2, heq => by
    have hb1 := (negCFVal_bounds_of_two_le (List.cons_ne_nil a₁ r₁) h1).2 a₁ r₁ rfl
    have hb2 := (negCFVal_bounds_of_two_le (List.cons_ne_nil a₂ r₂) h2).2 a₂ r₂ rfl
    have ha : a₁ = a₂ := by
      have h1' : (a₁ : ℤ) - 1 < a₂ := by exact_mod_cast (by linarith [hb1.1, hb2.2.1, heq] :
        (a₁ : ℚ) - 1 < a₂)
      have h2' : (a₂ : ℤ) - 1 < a₁ := by exact_mod_cast (by linarith [hb2.1, hb1.2.1, heq] :
        (a₂ : ℚ) - 1 < a₁)
      exact_mod_cast (by omega : (a₁ : ℤ) = a₂)
    subst ha
    cases r₁ with
    | nil =>
      cases r₂ with
      | nil => rfl
      | cons b₂ tl₂ =>
        have : negCFVal (a₁ :: b₂ :: tl₂) = a₁ := by rw [← heq]; simp
        exact absurd ((hb2.2.2).mp this) (by simp)
    | cons b₁ tl₁ =>
      cases r₂ with
      | nil =>
        have : negCFVal (a₁ :: b₁ :: tl₁) = a₁ := by rw [heq]; simp
        exact absurd ((hb1.2.2).mp this) (by simp)
      | cons b₂ tl₂ =>
        rw [negCFVal_cons_cons, negCFVal_cons_cons] at heq
        rw [negCFVal_injective (List.cons_ne_nil b₁ tl₁) (List.cons_ne_nil b₂ tl₂)
          (fun x hx ↦ h1 x (List.mem_cons_of_mem a₁ hx))
          (fun x hx ↦ h2 x (List.mem_cons_of_mem a₁ hx)) (inv_injective (by linarith))]

/-- For any nonempty even-length positive regular continued fraction list `a`, `1 < regCFVal a`. -/
lemma one_lt_regCFVal_of_even_pos :
    ∀ {a : List ℕ}, Even a.length → a ≠ [] → (∀ x ∈ a, 1 ≤ x) → 1 < regCFVal a
  | [], _, hne, _ => absurd rfl hne
  | [_], hev, _, _ => by simp at hev
  | [a₀, b₀], _, _, hpos => by
    have ha₀ : (1 : ℚ) ≤ a₀ := by exact_mod_cast hpos a₀ List.mem_cons_self
    have hb₀ : (0 : ℚ) < b₀ := by exact_mod_cast hpos b₀ (by simp)
    rw [regCFVal_cons_cons, regCFVal_singleton]
    linarith [inv_pos.mpr hb₀]
  | [_, _, _], hev, _, _ => by
    obtain ⟨m, hm⟩ := hev; simp only [List.length_cons, List.length_nil] at hm; omega
  | a₀ :: b₀ :: c₀ :: d₀ :: rest, hev, _, hpos => by
    have ih := one_lt_regCFVal_of_even_pos (by simpa [Nat.even_add] using hev) (by simp)
      fun x hx ↦ hpos x (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem b₀ hx))
    have hb₀ : (1 : ℚ) ≤ b₀ := by exact_mod_cast hpos b₀ (by simp)
    have hbc : 1 < regCFVal (b₀ :: c₀ :: d₀ :: rest) := by
      rw [regCFVal_cons_cons]
      linarith [inv_pos.mpr (by linarith : (0 : ℚ) < regCFVal (c₀ :: d₀ :: rest))]
    have ha₀ : (1 : ℚ) ≤ a₀ := by exact_mod_cast hpos a₀ List.mem_cons_self
    rw [regCFVal_cons_cons]
    linarith [inv_pos.mpr (by linarith : (0 : ℚ) < regCFVal (b₀ :: c₀ :: d₀ :: rest))]

/-- **Uniqueness of conversion**: if `a` has even length with entries `≥ 1` and `c` has entries
`≥ 2` with `regCFVal a = negCFVal c`, then `c = regToNeg a`. -/
theorem eq_regToNeg_of_regCFVal_eq_negCFVal {a c : List ℕ} (ha_ev : Even a.length)
    (ha_pos : ∀ x ∈ a, 1 ≤ x) (hc_ge : ∀ x ∈ c, 2 ≤ x) (heq : regCFVal a = negCFVal c) :
    c = regToNeg a := by
  by_cases ha_nil : a = []
  · subst ha_nil
    cases c with
    | nil => rfl
    | cons c₀ tl =>
      have := (negCFVal_bounds_of_two_le (List.cons_ne_nil c₀ tl) hc_ge).1
      simp only [regCFVal_nil] at heq; linarith
  · have h1 : a ≠ [1] := fun h ↦ by simp [h] at ha_ev
    have hc_ne : c ≠ [] := fun hc0 ↦ by
      subst hc0
      have := one_lt_regCFVal_of_even_pos ha_ev ha_nil ha_pos
      simp only [negCFVal_nil] at heq; linarith
    exact negCFVal_injective hc_ne (regToNeg_ne_nil ha_nil ha_pos) hc_ge
      (two_le_of_mem_regToNeg ha_nil h1 ha_pos)
      (heq.symm.trans (negCFVal_regToNeg ha_nil ha_pos).symm)

/-- **Theorem 2.1 for any matching negative expansion**: if `a` has even length with entries `≥ 1`
and `c` has entries `≥ 2` with `regCFVal a = negCFVal c`, then
`qRegCFVal RatFunc.X a = qNegCFVal RatFunc.X c`. -/
theorem qRegCFVal_ratFunc_X_eq_qNegCFVal_of_eq {a c : List ℕ} (ha_ev : Even a.length)
    (ha_pos : ∀ x ∈ a, 1 ≤ x) (hc_ge : ∀ x ∈ c, 2 ≤ x) (heq : regCFVal a = negCFVal c) :
    qRegCFVal (RatFunc.X : RatFunc ℚ) a = qNegCFVal (RatFunc.X : RatFunc ℚ) c := by
  rw [eq_regToNeg_of_regCFVal_eq_negCFVal ha_ev ha_pos hc_ge heq]
  by_cases ha_nil : a = []
  · subst ha_nil; simp
  · exact qRegCFVal_ratFunc_X_eq_qNegCFVal ha_nil ha_pos

end RegToNeg

/-! ### 4. Domain-authentic witnesses -/

section Witnesses

open scoped Polynomial

/-- Concrete conversion and Morier-Genoud--Ovsienko witness on `5 / 3 = [1, 1, 2] = [[2, 3]]`:
`normalizeEven [1, 1, 2] = [1, 1, 1, 1]`, `regToNeg [1, 1, 2] = [2, 3]`, and
`qRegCFVal RatFunc.X [1, 1, 2] = qNegCFVal RatFunc.X [2, 3]`. -/
private theorem qRegCFVal_five_thirds_witness :
    normalizeEven [1, 1, 2] = [1, 1, 1, 1] ∧
      regToNeg [1, 1, 2] = [2, 3] ∧
      regCFVal [1, 1, 2] = 5 / 3 ∧
      negCFVal [2, 3] = 5 / 3 ∧
      qRegCFVal (RatFunc.X : RatFunc ℚ) [1, 1, 2] =
        qNegCFVal (RatFunc.X : RatFunc ℚ) [2, 3] :=
  ⟨rfl, rfl, by norm_num, by norm_num,
    qRegCFVal_ratFunc_X_eq_qNegCFVal (by simp) (by decide)⟩

/-- Continuant polynomial witness on `7 / 5 = [1, 2, 1, 1] = [[2, 2, 3]]`:
`qNegCFNum [2, 2, 3] = 1 + X + 2 X^2 + 2 X^3 + X^4` and
`qNegCFDen [2, 2, 3] = 1 + X + 2 X^2 + X^3`. -/
private theorem qNegCFPair_seven_fifths_witness :
    regToNeg [1, 2, 1, 1] = [2, 2, 3] ∧
      qNegCFNum [2, 2, 3] =
        1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      qNegCFDen [2, 2, 3] = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [qNegCFNum_cons_cons, qNegCFDen_cons_cons, qNegCFNum_singleton, qNegCFDen_singleton,
      polyQInt_def, qInt_succ', qInt_zero]
    ring
  · simp only [qNegCFDen_cons_cons, qNegCFNum_cons_cons, qNegCFNum_singleton, qNegCFDen_singleton,
      polyQInt_def, qInt_succ', qInt_zero]
    ring

end Witnesses

end PaperLib.GenContFract
