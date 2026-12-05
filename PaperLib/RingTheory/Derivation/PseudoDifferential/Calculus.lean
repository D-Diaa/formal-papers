module

public import PaperLib.RingTheory.Derivation.PseudoDifferential.Basic
public import PaperLib.RingTheory.Derivation.Wronskian

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formal Pseudo-Differential Operators: Truncation, Action, and Coefficient Derivations

Develops the differential and negative-order projections `posPart` and `negPart`, order predicates
`IsDiffOp`, `IsPurelyNeg`, and `IsOrderLe`, leading-term product identities, the faithful
differential-operator action `diffApply` on the base ring (including the Wronskian differential
operator `wronskianDiffOp` and Wronskian uniqueness), homomorphism functoriality `mapHom`, and
coefficientwise commuting derivations `derivCoeff` on `Derivation.PseudoDifferentialOp D`.

## Main declarations

* `Derivation.PseudoDifferentialOp.posPart`, `Derivation.PseudoDifferentialOp.negPart`:
  decomposition $P = P_+ + P_-$ into differential and purely negative parts.
* `Derivation.PseudoDifferentialOp.IsDiffOp`, `Derivation.PseudoDifferentialOp.IsPurelyNeg`,
  `Derivation.PseudoDifferentialOp.IsOrderLe`: subring of differential operators, two-sided
  nonunital subring of negative-order operators, and integer order bounds.
* `Derivation.PseudoDifferentialOp.coeff_mul_of_isOrderLe`,
  `Derivation.PseudoDifferentialOp.coeff_mul_of_isOrderLe_sub_one`: leading and subleading product
  coefficient formulas.
* `Derivation.PseudoDifferentialOp.diffApply`, `Derivation.PseudoDifferentialOp.diffApply_mul`,
  `Derivation.PseudoDifferentialOp.eq_zero_of_isDiffOp_of_isOrderLe_of_diffApply_eq_zero`,
  `Derivation.PseudoDifferentialOp.wronskianDiffOp`: action of differential operators, Wronskian
  uniqueness, and the Darboux--Sato Wronskian differential operator.
* `Derivation.PseudoDifferentialOp.mapHom`, `Derivation.PseudoDifferentialOp.derivCoeff`,
  `Derivation.PseudoDifferentialOp.derivCoeff_mul`,
  `Derivation.PseudoDifferentialOp.derivCoeff_unit_inv`: intertwining ring homomorphisms and
  coefficientwise Leibniz derivations.
-/

@[expose] public section

noncomputable section

namespace Derivation

namespace PseudoDifferentialOp

section SplitAndOrder

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

/-- Purely differential part $P_+ = \sum_{n \ge 0} p_n \mathrm{D}^n$ of `P`. -/
def posPart (P : PseudoDifferentialOp D) : PseudoDifferentialOp D :=
  ofCoeff D (fun n ↦ if 0 ≤ n then P.coeff n else 0)
    (max 0 (Classical.choose P.bddAbove_support))
    fun n hn ↦ by
      have hp : P.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec P.bddAbove_support hne)
          (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hn))
      simp [hp]

/-- Definitional formula for `PseudoDifferentialOp.posPart`. -/
theorem posPart_def (P : PseudoDifferentialOp D) :
    posPart P = ofCoeff D (fun n ↦ if 0 ≤ n then P.coeff n else 0)
      (max 0 (Classical.choose P.bddAbove_support))
      (fun n hn ↦ by
        have hp : P.coeff n = 0 := by
          by_contra hne
          exact absurd (Classical.choose_spec P.bddAbove_support hne)
            (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hn))
        simp [hp]) := rfl

@[simp, grind =]
theorem coeff_posPart (P : PseudoDifferentialOp D) (n : ℤ) :
    (posPart P).coeff n = if 0 ≤ n then P.coeff n else 0 := rfl

/-- Purely negative-order part $P_- = \sum_{n < 0} p_n \mathrm{D}^n$ of `P`. -/
def negPart (P : PseudoDifferentialOp D) : PseudoDifferentialOp D :=
  ofCoeff D (fun n ↦ if n < 0 then P.coeff n else 0) (-1) fun n hn ↦ by
    have hnot : ¬ n < 0 := by omega
    rw [ite_eq_right hnot]

/-- Definitional formula for `PseudoDifferentialOp.negPart`. -/
theorem negPart_def (P : PseudoDifferentialOp D) :
    negPart P = ofCoeff D (fun n ↦ if n < 0 then P.coeff n else 0) (-1)
      (fun n hn ↦ by
        have hnot : ¬ n < 0 := by omega
        rw [ite_eq_right hnot]) := rfl

@[simp, grind =]
theorem coeff_negPart (P : PseudoDifferentialOp D) (n : ℤ) :
    (negPart P).coeff n = if n < 0 then P.coeff n else 0 := rfl

/-- Direct-sum decomposition `posPart P + negPart P = P`. -/
@[simp]
theorem posPart_add_negPart (P : PseudoDifferentialOp D) : posPart P + negPart P = P := by
  ext n; rw [coeff_add, coeff_posPart, coeff_negPart]
  by_cases hn : 0 ≤ n
  · simp [hn, show ¬ n < 0 by omega]
  · simp [hn, show n < 0 by omega]

/-- Symmetric decomposition `P = posPart P + negPart P`. -/
theorem eq_posPart_add_negPart (P : PseudoDifferentialOp D) : P = posPart P + negPart P :=
  (posPart_add_negPart P).symm

@[simp] theorem posPart_zero : posPart (0 : PseudoDifferentialOp D) = 0 := by
  ext n; simp

@[simp] theorem negPart_zero : negPart (0 : PseudoDifferentialOp D) = 0 := by
  ext n; simp

@[simp] theorem posPart_one : posPart (1 : PseudoDifferentialOp D) = 1 := by
  ext n; rw [coeff_posPart, coeff_one]; split_ifs <;> first | rfl | omega

@[simp] theorem negPart_one : negPart (1 : PseudoDifferentialOp D) = 0 := by
  ext n; rw [coeff_negPart, coeff_one, coeff_zero]; split_ifs <;> first | rfl | omega

@[simp] theorem posPart_add (P Q : PseudoDifferentialOp D) :
    posPart (P + Q) = posPart P + posPart Q := by
  ext n; simp only [coeff_posPart, coeff_add]; split_ifs <;> simp

@[simp] theorem negPart_add (P Q : PseudoDifferentialOp D) :
    negPart (P + Q) = negPart P + negPart Q := by
  ext n; simp only [coeff_negPart, coeff_add]; split_ifs <;> simp

@[simp] theorem posPart_neg (P : PseudoDifferentialOp D) : posPart (-P) = -posPart P := by
  ext n; simp only [coeff_posPart, coeff_neg]; split_ifs <;> simp

@[simp] theorem negPart_neg (P : PseudoDifferentialOp D) : negPart (-P) = -negPart P := by
  ext n; simp only [coeff_negPart, coeff_neg]; split_ifs <;> simp

@[simp] theorem posPart_sub (P Q : PseudoDifferentialOp D) :
    posPart (P - Q) = posPart P - posPart Q := by
  ext n; simp only [coeff_posPart, coeff_sub]; split_ifs <;> simp

@[simp] theorem negPart_sub (P Q : PseudoDifferentialOp D) :
    negPart (P - Q) = negPart P - negPart Q := by
  ext n; simp only [coeff_negPart, coeff_sub]; split_ifs <;> simp

@[simp] theorem posPart_smul {R : Type*} [SMulZeroClass R A] (r : R)
    (P : PseudoDifferentialOp D) : posPart (r • P) = r • posPart P := by
  ext n; simp only [coeff_posPart, coeff_smul]; split_ifs <;> simp

@[simp] theorem negPart_smul {R : Type*} [SMulZeroClass R A] (r : R)
    (P : PseudoDifferentialOp D) : negPart (r • P) = r • negPart P := by
  ext n; simp only [coeff_negPart, coeff_smul]; split_ifs <;> simp

@[simp] theorem posPart_C (a : A) : posPart (C a : PseudoDifferentialOp D) = C a := by
  ext n; rw [coeff_posPart, coeff_C]; split_ifs <;> first | rfl | omega

@[simp] theorem negPart_C (a : A) : negPart (C a : PseudoDifferentialOp D) = 0 := by
  ext n; rw [coeff_negPart, coeff_C, coeff_zero]; split_ifs <;> first | rfl | omega

@[simp] theorem posPart_derivOp : posPart (derivOp D) = derivOp D := by
  ext n; rw [coeff_posPart, coeff_derivOp]; split_ifs <;> first | rfl | omega

@[simp] theorem negPart_derivOp : negPart (derivOp D) = 0 := by
  ext n; rw [coeff_negPart, coeff_derivOp, coeff_zero]; split_ifs <;> first | rfl | omega

@[simp] theorem posPart_posPart (P : PseudoDifferentialOp D) : posPart (posPart P) = posPart P := by
  ext n; by_cases hn : 0 ≤ n <;> simp [hn]

@[simp] theorem negPart_negPart (P : PseudoDifferentialOp D) : negPart (negPart P) = negPart P := by
  ext n; by_cases hn : n < 0 <;> simp [hn]

@[simp] theorem posPart_negPart (P : PseudoDifferentialOp D) : posPart (negPart P) = 0 := by
  ext n; rw [coeff_posPart, coeff_negPart, coeff_zero]
  by_cases hn : 0 ≤ n
  · simp [show ¬ n < 0 by omega]
  · simp [hn]

@[simp] theorem negPart_posPart (P : PseudoDifferentialOp D) : negPart (posPart P) = 0 := by
  ext n; rw [coeff_negPart, coeff_posPart, coeff_zero]
  by_cases hn : 0 ≤ n
  · simp [show ¬ n < 0 by omega]
  · simp [hn]

/-- Predicate expressing that `P` is a purely differential operator ($p_n = 0$ for $n < 0$). -/
def IsDiffOp (P : PseudoDifferentialOp D) : Prop := ∀ n : ℤ, n < 0 → P.coeff n = 0

theorem isDiffOp_iff (P : PseudoDifferentialOp D) :
    P.IsDiffOp ↔ ∀ n : ℤ, n < 0 → P.coeff n = 0 := Iff.rfl

/-- Predicate expressing that `P` is purely negative-order ($p_n = 0$ for $n \ge 0$). -/
def IsPurelyNeg (P : PseudoDifferentialOp D) : Prop := ∀ n : ℤ, 0 ≤ n → P.coeff n = 0

theorem isPurelyNeg_iff (P : PseudoDifferentialOp D) :
    P.IsPurelyNeg ↔ ∀ n : ℤ, 0 ≤ n → P.coeff n = 0 := Iff.rfl

/-- Predicate expressing that `P` has order at most `M` ($p_n = 0$ for $n > M$). -/
def IsOrderLe (P : PseudoDifferentialOp D) (M : ℤ) : Prop := ∀ n : ℤ, M < n → P.coeff n = 0

theorem isOrderLe_iff (P : PseudoDifferentialOp D) (M : ℤ) :
    P.IsOrderLe M ↔ ∀ n : ℤ, M < n → P.coeff n = 0 := Iff.rfl

@[simp] theorem isDiffOp_posPart (P : PseudoDifferentialOp D) : (posPart P).IsDiffOp :=
  fun n hn ↦ by simp [not_le_of_gt hn]

@[simp] theorem isPurelyNeg_negPart (P : PseudoDifferentialOp D) : (negPart P).IsPurelyNeg :=
  fun n hn ↦ by simp [not_lt_of_ge hn]

@[simp] theorem isOrderLe_negPart (P : PseudoDifferentialOp D) : (negPart P).IsOrderLe (-1) :=
  fun n hn ↦ by simp [show ¬ n < 0 by omega]

/-- Any purely differential operator satisfies `posPart P = P`. -/
theorem IsDiffOp.posPart_eq_self {P : PseudoDifferentialOp D} (hP : P.IsDiffOp) :
    posPart P = P := by
  ext n; rw [coeff_posPart]; split_ifs with hn
  · rfl
  · exact (hP n (not_le.mp hn)).symm

/-- Any purely differential operator has `negPart P = 0`. -/
theorem IsDiffOp.negPart_eq_zero {P : PseudoDifferentialOp D} (hP : P.IsDiffOp) :
    negPart P = 0 := by
  ext n; rw [coeff_negPart, coeff_zero]; split_ifs with hn
  · exact hP n hn
  · rfl

/-- `posPart P = P` if and only if `P.IsDiffOp`. -/
theorem posPart_eq_self_iff_isDiffOp (P : PseudoDifferentialOp D) :
    posPart P = P ↔ P.IsDiffOp :=
  ⟨fun h ↦ h ▸ isDiffOp_posPart P, IsDiffOp.posPart_eq_self⟩

/-- `negPart P = 0` if and only if `P.IsDiffOp`. -/
theorem negPart_eq_zero_iff_isDiffOp (P : PseudoDifferentialOp D) :
    negPart P = 0 ↔ P.IsDiffOp :=
  ⟨fun h n hn ↦ by
    have := congrArg (fun X : PseudoDifferentialOp D ↦ X.coeff n) h
    simpa [hn] using this, IsDiffOp.negPart_eq_zero⟩

/-- Any purely negative-order operator satisfies `negPart P = P`. -/
theorem IsPurelyNeg.negPart_eq_self {P : PseudoDifferentialOp D} (hP : P.IsPurelyNeg) :
    negPart P = P := by
  ext n; rw [coeff_negPart]; split_ifs with hn
  · rfl
  · exact (hP n (not_lt.mp hn)).symm

/-- Any purely negative-order operator has `posPart P = 0`. -/
theorem IsPurelyNeg.posPart_eq_zero {P : PseudoDifferentialOp D} (hP : P.IsPurelyNeg) :
    posPart P = 0 := by
  ext n; rw [coeff_posPart, coeff_zero]; split_ifs with hn
  · exact hP n hn
  · rfl

/-- `negPart P = P` if and only if `P.IsPurelyNeg`. -/
theorem negPart_eq_self_iff_isPurelyNeg (P : PseudoDifferentialOp D) :
    negPart P = P ↔ P.IsPurelyNeg :=
  ⟨fun h ↦ h ▸ isPurelyNeg_negPart P, IsPurelyNeg.negPart_eq_self⟩

/-- `posPart P = 0` if and only if `P.IsPurelyNeg`. -/
theorem posPart_eq_zero_iff_isPurelyNeg (P : PseudoDifferentialOp D) :
    posPart P = 0 ↔ P.IsPurelyNeg :=
  ⟨fun h n hn ↦ by
    have := congrArg (fun X : PseudoDifferentialOp D ↦ X.coeff n) h
    simpa [hn] using this, IsPurelyNeg.posPart_eq_zero⟩

/-- Any purely negative-order operator has order at most `-1`. -/
theorem IsPurelyNeg.isOrderLe {P : PseudoDifferentialOp D} (hP : P.IsPurelyNeg) :
    P.IsOrderLe (-1) :=
  fun n hn ↦ hP n (by omega)

/-- Any operator of order at most `-1` is purely negative-order. -/
theorem isPurelyNeg_of_isOrderLe {P : PseudoDifferentialOp D} (hP : P.IsOrderLe (-1)) :
    P.IsPurelyNeg :=
  fun n hn ↦ hP n (by omega)

/-- An operator that is both purely differential and negative-order equals `0`. -/
theorem eq_zero_of_isDiffOp_of_isPurelyNeg {P : PseudoDifferentialOp D}
    (h1 : P.IsDiffOp) (h2 : P.IsPurelyNeg) : P = 0 := by
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · exact h1 n hn
  · exact h2 n hn

/-- Differential parts agree iff the difference is purely negative-order. -/
theorem posPart_eq_posPart_iff {P Q : PseudoDifferentialOp D} :
    posPart P = posPart Q ↔ (P - Q).IsPurelyNeg := by
  rw [← posPart_eq_zero_iff_isPurelyNeg, posPart_sub, sub_eq_zero]

/-- Negative parts agree iff the difference is purely differential. -/
theorem negPart_eq_negPart_iff {P Q : PseudoDifferentialOp D} :
    negPart P = negPart Q ↔ (P - Q).IsDiffOp := by
  rw [← negPart_eq_zero_iff_isDiffOp, negPart_sub, sub_eq_zero]

/-- The zero operator is purely differential. -/
theorem isDiffOp_zero : (0 : PseudoDifferentialOp D).IsDiffOp := fun _ _ ↦ rfl

/-- The identity operator `1` is purely differential. -/
theorem isDiffOp_one : (1 : PseudoDifferentialOp D).IsDiffOp := fun n hn ↦ by
  simp [ne_of_lt hn]

/-- Every scalar operator `C a` is purely differential. -/
theorem isDiffOp_C (a : A) : (C a : PseudoDifferentialOp D).IsDiffOp := fun n hn ↦ by
  simp [ne_of_lt hn]

/-- The derivation operator `derivOp D` is purely differential. -/
theorem isDiffOp_derivOp : (derivOp D).IsDiffOp := fun n hn ↦ by
  simp [show n ≠ 1 by omega]

/-- Every nonnegative power `derivPow D (m : ℤ)` is purely differential. -/
theorem isDiffOp_derivPow_natCast (m : ℕ) : (derivPow D (m : ℤ)).IsDiffOp := fun n hn ↦ by
  rw [coeff_derivPow, ite_eq_right (by omega)]

/-- A monomial `single m a` with `0 ≤ m` is purely differential. -/
theorem isDiffOp_single {m : ℤ} (hm : 0 ≤ m) (a : A) :
    (single m a : PseudoDifferentialOp D).IsDiffOp := fun n hn ↦ by
  rw [coeff_single, ite_eq_right (by omega)]

/-- Purely differential operators are closed under addition. -/
theorem IsDiffOp.add {P Q : PseudoDifferentialOp D} (hP : P.IsDiffOp) (hQ : Q.IsDiffOp) :
    (P + Q).IsDiffOp := fun n hn ↦ by simp [hP n hn, hQ n hn]

/-- Purely differential operators are closed under negation. -/
theorem IsDiffOp.neg {P : PseudoDifferentialOp D} (hP : P.IsDiffOp) :
    (-P).IsDiffOp := fun n hn ↦ by simp [hP n hn]

/-- Purely differential operators are closed under subtraction. -/
theorem IsDiffOp.sub {P Q : PseudoDifferentialOp D} (hP : P.IsDiffOp) (hQ : Q.IsDiffOp) :
    (P - Q).IsDiffOp := fun n hn ↦ by simp [hP n hn, hQ n hn]

/-- Purely differential operators are closed under scalar multiplication. -/
theorem IsDiffOp.smul {R : Type*} [SMulZeroClass R A] (r : R) {P : PseudoDifferentialOp D}
    (hP : P.IsDiffOp) : (r • P).IsDiffOp := fun n hn ↦ by simp [hP n hn]

/-- Finite sums of purely differential operators are purely differential. -/
theorem IsDiffOp.sum {ι : Type*} (s : Finset ι) (f : ι → PseudoDifferentialOp D)
    (hf : ∀ i ∈ s, (f i).IsDiffOp) : (∑ i ∈ s, f i).IsDiffOp := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiffOp_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Purely differential operators are closed under multiplication. -/
theorem IsDiffOp.mul {P Q : PseudoDifferentialOp D} (hP : P.IsDiffOp) (hQ : Q.IsDiffOp) :
    (P * Q).IsDiffOp := fun n hn ↦ by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  obtain ⟨Mq, hMq⟩ := Q.exists_upperBound
  have h0 : ∀ t : ℕ, (D : A → A)^[t] 0 = 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, D.map_zero]
  rw [coeff_mul_eq_sum_of_bounds hMp hMq n]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hm : m < 0
  · rw [hP m hm, zero_mul, mul_zero]
  · have hm0 : 0 ≤ m := not_lt.mp hm
    by_cases hq : n - m + (j : ℤ) < 0
    · rw [hQ _ hq, h0 j, mul_zero, mul_zero]
    · have hgt : m.toNat < j := by omega
      have hch : Ring.choose m j = 0 := by
        rw [show m = (m.toNat : ℤ) by omega, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
      rw [hch, Int.cast_zero, zero_mul]

/-- Natural-number powers of a purely differential operator are purely differential. -/
theorem IsDiffOp.pow {P : PseudoDifferentialOp D} (hP : P.IsDiffOp) (n : ℕ) :
    (P ^ n).IsDiffOp := by
  induction n with
  | zero => simpa using isDiffOp_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- The zero operator is purely negative-order. -/
theorem isPurelyNeg_zero : (0 : PseudoDifferentialOp D).IsPurelyNeg := fun _ _ ↦ rfl

/-- A monomial `single m a` with `m < 0` is purely negative-order. -/
theorem isPurelyNeg_single {m : ℤ} (hm : m < 0) (a : A) :
    (single m a : PseudoDifferentialOp D).IsPurelyNeg := fun n hn ↦ by
  simp [show n ≠ m by omega]

/-- Purely negative-order operators are closed under addition. -/
theorem IsPurelyNeg.add {P Q : PseudoDifferentialOp D} (hP : P.IsPurelyNeg)
    (hQ : Q.IsPurelyNeg) : (P + Q).IsPurelyNeg := fun n hn ↦ by simp [hP n hn, hQ n hn]

/-- Purely negative-order operators are closed under negation. -/
theorem IsPurelyNeg.neg {P : PseudoDifferentialOp D} (hP : P.IsPurelyNeg) :
    (-P).IsPurelyNeg := fun n hn ↦ by simp [hP n hn]

/-- Purely negative-order operators are closed under subtraction. -/
theorem IsPurelyNeg.sub {P Q : PseudoDifferentialOp D} (hP : P.IsPurelyNeg)
    (hQ : Q.IsPurelyNeg) : (P - Q).IsPurelyNeg := fun n hn ↦ by simp [hP n hn, hQ n hn]

/-- Purely negative-order operators are closed under scalar multiplication. -/
theorem IsPurelyNeg.smul {R : Type*} [SMulZeroClass R A] (r : R) {P : PseudoDifferentialOp D}
    (hP : P.IsPurelyNeg) : (r • P).IsPurelyNeg := fun n hn ↦ by simp [hP n hn]

/-- Monotonicity of `IsOrderLe` in the order bound. -/
theorem IsOrderLe.mono {P : PseudoDifferentialOp D} {M N : ℤ} (hM : P.IsOrderLe M) (hMN : M ≤ N) :
    P.IsOrderLe N := fun n hn ↦ hM n (lt_of_le_of_lt hMN hn)

/-- The zero operator has order at most `0`. -/
theorem isOrderLe_zero_zero : (0 : PseudoDifferentialOp D).IsOrderLe 0 := fun _ _ ↦ rfl

/-- The zero operator has order at most any `M : ℤ`. -/
theorem IsOrderLe.zero (M : ℤ) : (0 : PseudoDifferentialOp D).IsOrderLe M := fun _ _ ↦ rfl

/-- The identity operator `1` has order at most `0`. -/
theorem isOrderLe_one : (1 : PseudoDifferentialOp D).IsOrderLe 0 := fun n hn ↦ by
  simp [ne_of_gt hn]

/-- Every scalar operator `C a` has order at most `0`. -/
theorem isOrderLe_C (a : A) : (C a : PseudoDifferentialOp D).IsOrderLe 0 := fun n hn ↦ by
  simp [ne_of_gt hn]

/-- A monomial `single m a` has order at most `m`. -/
theorem isOrderLe_single (m : ℤ) (a : A) :
    (single m a : PseudoDifferentialOp D).IsOrderLe m := fun n hn ↦ by simp [ne_of_gt hn]

/-- The derivation operator `derivOp D` has order at most `1`. -/
theorem isOrderLe_derivOp : (derivOp D).IsOrderLe 1 := isOrderLe_single 1 1

/-- The power `derivPow D m` has order at most `m`. -/
theorem isOrderLe_derivPow (m : ℤ) : (derivPow D m).IsOrderLe m := isOrderLe_single m 1

/-- Order bound for a sum `P + Q` via `max M N`. -/
theorem IsOrderLe.add {P Q : PseudoDifferentialOp D} {M N : ℤ} (hP : P.IsOrderLe M)
    (hQ : Q.IsOrderLe N) : (P + Q).IsOrderLe (max M N) := fun n hn ↦ by
  simp [hP n (lt_of_le_of_lt (le_max_left _ _) hn),
    hQ n (lt_of_le_of_lt (le_max_right _ _) hn)]

/-- Order bound for a sum `P + Q` when both have order at most `M`. -/
theorem IsOrderLe.add_same {P Q : PseudoDifferentialOp D} {M : ℤ} (hP : P.IsOrderLe M)
    (hQ : Q.IsOrderLe M) : (P + Q).IsOrderLe M := by
  simpa only [max_self] using hP.add hQ

/-- Negation preserves order bounds. -/
theorem IsOrderLe.neg {P : PseudoDifferentialOp D} {M : ℤ} (hP : P.IsOrderLe M) :
    (-P).IsOrderLe M := fun n hn ↦ by simp [hP n hn]

/-- Order bound for a difference `P - Q` via `max M N`. -/
theorem IsOrderLe.sub {P Q : PseudoDifferentialOp D} {M N : ℤ} (hP : P.IsOrderLe M)
    (hQ : Q.IsOrderLe N) : (P - Q).IsOrderLe (max M N) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

/-- Order bound for a difference `P - Q` when both have order at most `M`. -/
theorem IsOrderLe.sub_same {P Q : PseudoDifferentialOp D} {M : ℤ} (hP : P.IsOrderLe M)
    (hQ : Q.IsOrderLe M) : (P - Q).IsOrderLe M := by
  simpa only [max_self] using hP.sub hQ

/-- Scalar multiplication preserves order bounds. -/
theorem IsOrderLe.smul {R : Type*} [SMulZeroClass R A] (r : R) {P : PseudoDifferentialOp D}
    {M : ℤ} (hP : P.IsOrderLe M) : (r • P).IsOrderLe M := fun n hn ↦ by simp [hP n hn]

/-- Multiplicative additivity of order bounds: `(P * Q).IsOrderLe (M + R)`. -/
theorem IsOrderLe.mul {P Q : PseudoDifferentialOp D} {M R : ℤ} (hP : P.IsOrderLe M)
    (hQ : Q.IsOrderLe R) : (P * Q).IsOrderLe (M + R) := fun _ hn ↦
  coeff_mul_eq_zero_of_bounds_lt hP hQ hn

/-- Power order bound: `(P ^ n).IsOrderLe (n * M)`. -/
theorem IsOrderLe.pow {P : PseudoDifferentialOp D} {M : ℤ} (hP : P.IsOrderLe M) (n : ℕ) :
    (P ^ n).IsOrderLe ((n : ℤ) * M) := by
  induction n with
  | zero => simpa using isOrderLe_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hP

/-- Taking `posPart` preserves any order bound `M`. -/
theorem IsOrderLe.posPart {P : PseudoDifferentialOp D} {M : ℤ} (hP : P.IsOrderLe M) :
    (posPart P).IsOrderLe M := fun n hn ↦ by
  rw [coeff_posPart, hP n hn, ite_self]

/-- Taking `negPart` preserves any order bound `M`. -/
theorem IsOrderLe.negPart {P : PseudoDifferentialOp D} {M : ℤ} (hP : P.IsOrderLe M) :
    (negPart P).IsOrderLe M := fun n hn ↦ by
  rw [coeff_negPart, hP n hn, ite_self]

/-- Purely negative-order operators are closed under multiplication. -/
theorem IsPurelyNeg.mul {P Q : PseudoDifferentialOp D} (hP : P.IsPurelyNeg)
    (hQ : Q.IsPurelyNeg) : (P * Q).IsPurelyNeg :=
  isPurelyNeg_of_isOrderLe ((hP.isOrderLe.mul hQ.isOrderLe).mono (by omega))

/-- Product of a negative-order operator with an order-`≤ 0` operator is negative-order. -/
theorem IsPurelyNeg.mul_isOrderLe_zero {P Q : PseudoDifferentialOp D} (hP : P.IsPurelyNeg)
    (hQ : Q.IsOrderLe 0) : (P * Q).IsPurelyNeg :=
  isPurelyNeg_of_isOrderLe (hP.isOrderLe.mul hQ)

/-- Product of an order-`≤ 0` operator with a negative-order operator is negative-order. -/
theorem IsOrderLe.mul_isPurelyNeg {P Q : PseudoDifferentialOp D} (hP : P.IsOrderLe 0)
    (hQ : Q.IsPurelyNeg) : (P * Q).IsPurelyNeg :=
  isPurelyNeg_of_isOrderLe (by simpa using hP.mul hQ.isOrderLe)

/-- Leading-order product formula: if `P` has order `≤ M` and `Q` has order `≤ R`, then the
coefficient of `D^(M + R)` in `P * Q` is `P.coeff M * Q.coeff R`. -/
theorem coeff_mul_of_isOrderLe {P Q : PseudoDifferentialOp D} {M R : ℤ}
    (hP : P.IsOrderLe M) (hQ : Q.IsOrderLe R) :
    (P * Q).coeff (M + R) = P.coeff M * Q.coeff R := by
  rw [coeff_mul_eq_sum_of_bounds hP hQ (M + R)]
  have hmem : M ∈ Finset.Icc (M + R - R) M := Finset.mem_Icc.mpr ⟨by omega, le_refl M⟩
  rw [Finset.sum_eq_single M]
  · have hj0 : 0 ∈ Finset.range ((R - (M + R) + M).toNat + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hjne; rw [Finset.mem_range] at hj; omega
    · intro hnot; exact absurd hj0 hnot
  · intro m hm hmne
    have h1 := (Finset.mem_Icc.mp hm).1
    have h2 := (Finset.mem_Icc.mp hm).2
    omega
  · intro hnot; exact absurd hmem hnot

/-- Leading coefficient of `P ^ n` when `P` has order `≤ M`. -/
theorem coeff_pow_of_isOrderLe {P : PseudoDifferentialOp D} {M : ℤ}
    (hP : P.IsOrderLe M) (n : ℕ) :
    (P ^ n).coeff ((n : ℤ) * M) = P.coeff M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul,
      coeff_mul_of_isOrderLe (hP.pow n) hP, ih]

/-- Subleading-order product formula at degree `M + R - 1` when `P.IsOrderLe M` and
`Q.IsOrderLe R`. -/
theorem coeff_mul_of_isOrderLe_sub_one {P Q : PseudoDifferentialOp D} {M R : ℤ}
    (hP : P.IsOrderLe M) (hQ : Q.IsOrderLe R) :
    (P * Q).coeff (M + R - 1) =
      P.coeff M * Q.coeff (R - 1) + ((M : ℤ) : A) * (P.coeff M * D (Q.coeff R)) +
        P.coeff (M - 1) * Q.coeff R := by
  rw [coeff_mul_eq_sum_of_bounds hP hQ (M + R - 1)]
  have hset : Finset.Icc (M + R - 1 - R) M = {M - 1, M} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne : M - 1 ≠ M := by omega
  rw [hset, Finset.sum_pair hne]
  have h0 : (R - (M + R - 1) + (M - 1)).toNat + 1 = 1 := by omega
  have h1 : (R - (M + R - 1) + M).toNat + 1 = 2 := by omega
  rw [h0, h1, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Ring.choose_zero_right, Int.cast_one, one_mul, Ring.choose_one_right,
    Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero, Nat.cast_one]
  have hidx1 : M + R - 1 - (M - 1) + 0 = R := by omega
  have hidx2 : M + R - 1 - M + 0 = R - 1 := by omega
  have hidx3 : M + R - 1 - M + 1 = R := by omega
  rw [hidx1, hidx2, hidx3]
  ring

end SplitAndOrder

/-! ### Differential-operator action and Darboux--Sato Wronskian operators -/

section Action

open scoped Matrix

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

private lemma iterate_map_zero_act (m : ℕ) : (D : A → A)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, D.map_zero]

private lemma iterate_map_add_act (m : ℕ) (a b : A) :
    (D : A → A)^[m] (a + b) = (D : A → A)^[m] a + (D : A → A)^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, D.map_add]

private lemma iterate_map_neg_act (m : ℕ) (a : A) :
    (D : A → A)^[m] (-a) = -(D : A → A)^[m] a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]

private lemma iterate_map_sub_act (m : ℕ) (a b : A) :
    (D : A → A)^[m] (a - b) = (D : A → A)^[m] a - (D : A → A)^[m] b := by
  rw [sub_eq_add_neg, iterate_map_add_act, iterate_map_neg_act, ← sub_eq_add_neg]

/-- Action of the differential part $P_+ = \sum_{n \ge 0} p_n \mathrm{D}^n$ on `f : A`,
returning $\sum_{n \ge 0} p_n D^n(f)$. -/
def diffApply (P : PseudoDifferentialOp D) (f : A) : A :=
  ∑ j ∈ Finset.range ((max 0 (Classical.choose P.bddAbove_support)).toNat + 1),
    P.coeff (j : ℤ) * (D : A → A)^[j] f

/-- Evaluate `P.diffApply f` using any natural-number upper bound `N` on `P`. -/
theorem diffApply_eq_sum_of_isOrderLe {P : PseudoDifferentialOp D} {N : ℕ}
    (hP : P.IsOrderLe (N : ℤ)) (f : A) :
    P.diffApply f = ∑ j ∈ Finset.range (N + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f := by
  unfold diffApply
  set M := (max 0 (Classical.choose P.bddAbove_support)).toNat
  have hM : ∀ j : ℕ, M < j → P.coeff (j : ℤ) = 0 := fun j hj ↦ by
    by_contra hne
    exact absurd (Classical.choose_spec P.bddAbove_support hne) (by omega)
  set K := max M N
  have h1 : (∑ j ∈ Finset.range (M + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f) =
      ∑ j ∈ Finset.range (K + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [hM j (by omega), zero_mul]
  have h2 : (∑ j ∈ Finset.range (N + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f) =
      ∑ j ∈ Finset.range (K + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [hP (j : ℤ) (by omega), zero_mul]
  exact h1.trans h2.symm

@[simp] theorem diffApply_posPart (P : PseudoDifferentialOp D) (f : A) :
    (posPart P).diffApply f = P.diffApply f := by
  obtain ⟨M, hM⟩ := P.exists_upperBound
  have hN : P.IsOrderLe (M.toNat : ℤ) := fun n hn ↦ hM n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe hN.posPart, diffApply_eq_sum_of_isOrderLe hN]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

@[simp] theorem diffApply_negPart (P : PseudoDifferentialOp D) (f : A) :
    (negPart P).diffApply f = 0 := by
  have hN : (negPart P).IsOrderLe (0 : ℤ) := (isOrderLe_negPart P).mono (by omega)
  rw [diffApply_eq_sum_of_isOrderLe hN]
  simp

@[simp] theorem diffApply_zero (f : A) : (0 : PseudoDifferentialOp D).diffApply f = 0 := by
  rw [diffApply_eq_sum_of_isOrderLe (IsOrderLe.zero 0)]; simp

@[simp] theorem diffApply_one (f : A) : (1 : PseudoDifferentialOp D).diffApply f = f := by
  rw [diffApply_eq_sum_of_isOrderLe isOrderLe_one]; simp

@[simp] theorem diffApply_C (a f : A) : (C a : PseudoDifferentialOp D).diffApply f = a * f := by
  rw [diffApply_eq_sum_of_isOrderLe (isOrderLe_C a)]; simp

@[simp] theorem diffApply_derivOp (f : A) : (derivOp D).diffApply f = D f := by
  rw [diffApply_eq_sum_of_isOrderLe isOrderLe_derivOp, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

@[simp] theorem diffApply_single_natCast (m : ℕ) (a f : A) :
    (single (m : ℤ) a : PseudoDifferentialOp D).diffApply f = a * (D : A → A)^[m] f := by
  rw [diffApply_eq_sum_of_isOrderLe (isOrderLe_single (m : ℤ) a), Finset.sum_eq_single m]
  · rw [coeff_single, ite_eq_left rfl]
  · intro j _ hj; rw [coeff_single, ite_eq_right (by omega), zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

@[simp] theorem diffApply_derivPow_natCast (m : ℕ) (f : A) :
    (derivPow D (m : ℤ)).diffApply f = (D : A → A)^[m] f := by
  rw [derivPow_def, diffApply_single_natCast, one_mul]

@[simp] theorem diffApply_add (P Q : PseudoDifferentialOp D) (f : A) :
    (P + Q).diffApply f = P.diffApply f + Q.diffApply f := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  obtain ⟨Mq, hMq⟩ := Q.exists_upperBound
  set N : ℕ := (max 0 (max Mp Mq)).toNat
  have hP' : P.IsOrderLe (N : ℤ) := fun n hn ↦ hMp n (by omega)
  have hQ' : Q.IsOrderLe (N : ℤ) := fun n hn ↦ hMq n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe (hP'.add_same hQ'), diffApply_eq_sum_of_isOrderLe hP',
    diffApply_eq_sum_of_isOrderLe hQ', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [add_mul]

@[simp] theorem diffApply_neg (P : PseudoDifferentialOp D) (f : A) :
    (-P).diffApply f = -P.diffApply f := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  have hP' : P.IsOrderLe (Mp.toNat : ℤ) := fun n hn ↦ hMp n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe hP'.neg, diffApply_eq_sum_of_isOrderLe hP']
  simp_rw [coeff_neg, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem diffApply_sub (P Q : PseudoDifferentialOp D) (f : A) :
    (P - Q).diffApply f = P.diffApply f - Q.diffApply f := by
  rw [sub_eq_add_neg, diffApply_add, diffApply_neg, ← sub_eq_add_neg]

@[simp] theorem diffApply_smul {R : Type*} [SMulZeroClass R A] [IsScalarTower R A A]
    (r : R) (P : PseudoDifferentialOp D) (f : A) :
    (r • P).diffApply f = r • P.diffApply f := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  have hP' : P.IsOrderLe (Mp.toNat : ℤ) := fun n hn ↦ hMp n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe (hP'.smul r), diffApply_eq_sum_of_isOrderLe hP']
  have hsmul : ∀ x : A, r • x = (r • (1 : A)) * x := fun x ↦ by rw [smul_mul_assoc, one_mul]
  calc
    (∑ j ∈ Finset.range (Mp.toNat + 1), (r • P.coeff (j : ℤ)) * (D : A → A)^[j] f)
        = ∑ j ∈ Finset.range (Mp.toNat + 1),
            (r • (1 : A)) * (P.coeff (j : ℤ) * (D : A → A)^[j] f) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsmul (P.coeff (j : ℤ)), mul_assoc]
    _ = (r • (1 : A)) *
          ∑ j ∈ Finset.range (Mp.toNat + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f :=
        (Finset.mul_sum _ _ _).symm
    _ = r • ∑ j ∈ Finset.range (Mp.toNat + 1), P.coeff (j : ℤ) * (D : A → A)^[j] f :=
        (hsmul _).symm

@[simp] theorem diffApply_sum {ι : Type*} (s : Finset ι) (g : ι → PseudoDifferentialOp D)
    (f : A) : (∑ i ∈ s, g i).diffApply f = ∑ i ∈ s, (g i).diffApply f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem diffApply_map_zero (P : PseudoDifferentialOp D) : P.diffApply 0 = 0 := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  have hP' : P.IsOrderLe (Mp.toNat : ℤ) := fun n hn ↦ hMp n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe hP']
  simp only [iterate_map_zero_act, mul_zero, Finset.sum_const_zero]

@[simp] theorem diffApply_map_add (P : PseudoDifferentialOp D) (f g : A) :
    P.diffApply (f + g) = P.diffApply f + P.diffApply g := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  have hP' : P.IsOrderLe (Mp.toNat : ℤ) := fun n hn ↦ hMp n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe hP', diffApply_eq_sum_of_isOrderLe hP',
    diffApply_eq_sum_of_isOrderLe hP', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_map_add_act, mul_add]

@[simp] theorem diffApply_map_neg (P : PseudoDifferentialOp D) (f : A) :
    P.diffApply (-f) = -P.diffApply f := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  have hP' : P.IsOrderLe (Mp.toNat : ℤ) := fun n hn ↦ hMp n (by omega)
  rw [diffApply_eq_sum_of_isOrderLe hP', diffApply_eq_sum_of_isOrderLe hP']
  simp_rw [iterate_map_neg_act, mul_neg, Finset.sum_neg_distrib]

@[simp] theorem diffApply_map_sub (P : PseudoDifferentialOp D) (f g : A) :
    P.diffApply (f - g) = P.diffApply f - P.diffApply g := by
  rw [sub_eq_add_neg, diffApply_map_add, diffApply_map_neg, ← sub_eq_add_neg]

/-- The action `diffApply` turns multiplication of purely differential operators into function
composition: `(P * Q).diffApply f = P.diffApply (Q.diffApply f)`. -/
theorem diffApply_mul {P Q : PseudoDifferentialOp D} (hP : P.IsDiffOp) (hQ : Q.IsDiffOp)
    (f : A) : (P * Q).diffApply f = P.diffApply (Q.diffApply f) := by
  have single_mul_act : ∀ (m r : ℕ) (a b : A),
      ((single (m : ℤ) a : PseudoDifferentialOp D) * single (r : ℤ) b).diffApply f =
        (single (m : ℤ) a : PseudoDifferentialOp D).diffApply
          ((single (r : ℤ) b : PseudoDifferentialOp D).diffApply f) := by
    intro m r a b
    have hmul : ((single (m : ℤ) a : PseudoDifferentialOp D) * single (r : ℤ) b).IsOrderLe
        ((m + r : ℕ) : ℤ) := by
      simpa [Nat.cast_add] using (isOrderLe_single (m : ℤ) a).mul (isOrderLe_single (r : ℤ) b)
    rw [diffApply_eq_sum_of_isOrderLe hmul, diffApply_single_natCast, diffApply_single_natCast,
      D.iterate_apply_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q ↦ m.choose p • ((D : A → A)^[p] b * (D : A → A)^[q] ((D : A → A)^[r] f))),
      Finset.mul_sum]
    have hsplit : (∑ j ∈ Finset.range (m + r + 1),
        ((single (m : ℤ) a : PseudoDifferentialOp D) * single (r : ℤ) b).coeff (j : ℤ) *
          (D : A → A)^[j] f) =
        ∑ j ∈ Finset.Icc r (m + r),
          ((single (m : ℤ) a : PseudoDifferentialOp D) * single (r : ℤ) b).coeff (j : ℤ) *
            (D : A → A)^[j] f := by
      symm
      refine Finset.sum_subset (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)) ?_
      intro j hj hnot
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hjlt : j < r := hnot.resolve_right (by omega)
      rw [coeff_single_mul_single, ite_eq_left (by omega)]
      have hgt : m < ((m : ℤ) + (r : ℤ) - (j : ℤ)).toNat := by omega
      have hch : Ring.choose (m : ℤ) ((m : ℤ) + (r : ℤ) - (j : ℤ)).toNat = 0 := by
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
      rw [hch, Int.cast_zero, zero_mul, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ ↦ m + r - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro q hq
      have hqle : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      exact ⟨m + r - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [coeff_single_mul_single, ite_eq_left (by omega)]
      have hq : ((m : ℤ) + (r : ℤ) - (j : ℤ)).toNat = m + r - j := by omega
      have hp : m - (m + r - j) + r = j := by omega
      rw [hq, Ring.choose_natCast, ← Function.iterate_add_apply, hp, nsmul_eq_mul,
        Int.cast_natCast]
      ring
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  obtain ⟨Mq, hMq⟩ := Q.exists_upperBound
  set Np : ℕ := (max 0 Mp).toNat
  set Nq : ℕ := (max 0 Mq).toNat
  have hPeq : P = ∑ m ∈ Finset.range (Np + 1), single (m : ℤ) (P.coeff (m : ℤ)) := by
    ext n
    rw [coeff_sum]
    by_cases hn0 : n < 0
    · rw [hP n hn0]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [coeff_single, ite_eq_right (by omega)]
    · by_cases hn : n ≤ (Np : ℤ)
      · have hmem : n.toNat ∈ Finset.range (Np + 1) := Finset.mem_range.mpr (by omega)
        symm
        rw [Finset.sum_eq_single n.toNat]
        · rw [coeff_single, ite_eq_left (by omega), show (n.toNat : ℤ) = n by omega]
        · intro m _ hmne; rw [coeff_single, ite_eq_right (by omega)]
        · intro hnot; exact absurd hmem hnot
      · rw [hMp n (by omega)]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [coeff_single, ite_eq_right (by omega)]
  have hQeq : Q = ∑ r ∈ Finset.range (Nq + 1), single (r : ℤ) (Q.coeff (r : ℤ)) := by
    ext n
    rw [coeff_sum]
    by_cases hn0 : n < 0
    · rw [hQ n hn0]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeff_single, ite_eq_right (by omega)]
    · by_cases hn : n ≤ (Nq : ℤ)
      · have hmem : n.toNat ∈ Finset.range (Nq + 1) := Finset.mem_range.mpr (by omega)
        symm
        rw [Finset.sum_eq_single n.toNat]
        · rw [coeff_single, ite_eq_left (by omega), show (n.toNat : ℤ) = n by omega]
        · intro r _ hrne; rw [coeff_single, ite_eq_right (by omega)]
        · intro hnot; exact absurd hmem hnot
      · rw [hMq n (by omega)]
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [coeff_single, ite_eq_right (by omega)]
  rw [hPeq, hQeq, Finset.sum_mul]
  simp only [diffApply_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, diffApply_sum, diffApply_single_natCast]
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → A),
      (D : A → A)^[m] (∑ r ∈ s, g r) = ∑ r ∈ s, (D : A → A)^[m] (g r) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, iterate_map_zero_act]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_map_add_act, ih]
  rw [hlin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simpa only [diffApply_single_natCast] using single_mul_act m r (P.coeff (m : ℤ)) (Q.coeff (r : ℤ))

/-- If a differential operator `R` of order strictly less than `n` annihilates `n` elements whose
Wronskian is a unit, then `R = 0`. -/
theorem eq_zero_of_isDiffOp_of_isOrderLe_of_diffApply_eq_zero {R : PseudoDifferentialOp D}
    {n : ℕ} (hDiff : R.IsDiffOp) (hOrd : R.IsOrderLe ((n : ℤ) - 1))
    {φ : Fin n → A} (hW : IsUnit (D.wronskian φ)) (hAnn : ∀ j : Fin n, R.diffApply (φ j) = 0) :
    R = 0 := by
  cases n with
  | zero =>
    exact eq_zero_of_isDiffOp_of_isPurelyNeg hDiff (isPurelyNeg_of_isOrderLe (by simpa using hOrd))
  | succ m =>
    have hOrd' : R.IsOrderLe (m : ℤ) := by simpa using hOrd
    let v : Fin (m + 1) → A := fun i ↦ R.coeff (i.val : ℤ)
    have hmul : (D.wronskianMatrix φ)ᵀ *ᵥ v = 0 := by
      ext j
      rw [Matrix.mulVec, Pi.zero_apply]
      calc
        (∑ i : Fin (m + 1), (D.wronskianMatrix φ)ᵀ j i * v i)
            = ∑ i : Fin (m + 1), R.coeff (i.val : ℤ) * (D : A → A)^[i.val] (φ j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [v, mul_comm]
        _ = ∑ i ∈ Finset.range (m + 1), R.coeff (i : ℤ) * (D : A → A)^[i] (φ j) :=
              Fin.sum_univ_eq_sum_range
                (fun i : ℕ ↦ R.coeff (i : ℤ) * (D : A → A)^[i] (φ j)) (m + 1)
        _ = R.diffApply (φ j) := (diffApply_eq_sum_of_isOrderLe hOrd' (φ j)).symm
        _ = 0 := hAnn j
    have hdet : IsUnit (Matrix.det (D.wronskianMatrix φ)ᵀ) := by
      rw [Matrix.det_transpose, det_wronskianMatrix]
      exact hW
    have hv : v = 0 := by
      have hadj := congrArg ((D.wronskianMatrix φ)ᵀ.adjugate *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at hadj
      ext i
      have hi := congrFun hadj i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i] at hi
      · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
          Pi.zero_apply] at hi
        exact hdet.mul_right_eq_zero.mp hi
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    ext r
    rw [coeff_zero]
    rcases lt_or_ge r 0 with hr | hr
    · exact hDiff r hr
    · rcases le_or_gt r (m : ℤ) with hrm | hrm
      · have hlt : r.toNat < m + 1 := by omega
        have hi := congrFun hv ⟨r.toNat, hlt⟩
        simpa [v, show (r.toNat : ℤ) = r by omega] using hi
      · exact hOrd' r hrm

/-- The Darboux--Sato Wronskian differential operator
$\Delta(\chi) = \mathrm{Wr}(\chi, f_0, \dots, f_{n-1})$ of order $\le n$. -/
def wronskianDiffOp (D : Derivation k A A) {n : ℕ} (f : Fin n → A) : PseudoDifferentialOp D :=
  ∑ i : Fin (n + 1), single (i.val : ℤ)
    (((-1 : ℤ) ^ i.val : A) *
      ((D.wronskianMatrix (Fin.cons 0 f)).submatrix i.succAbove Fin.succ).det)

/-- Definitional formula for `PseudoDifferentialOp.wronskianDiffOp`. -/
theorem wronskianDiffOp_def (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    wronskianDiffOp D f =
      ∑ i : Fin (n + 1), single (i.val : ℤ)
        (((-1 : ℤ) ^ i.val : A) *
          ((D.wronskianMatrix (Fin.cons 0 f)).submatrix i.succAbove Fin.succ).det) := rfl

/-- The Wronskian differential operator `wronskianDiffOp D f` is purely differential. -/
theorem isDiffOp_wronskianDiffOp (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    (wronskianDiffOp D f).IsDiffOp :=
  IsDiffOp.sum Finset.univ _ fun i _ ↦ isDiffOp_single (Int.natCast_nonneg i.val) _

/-- The Wronskian differential operator `wronskianDiffOp D f` has order at most `n`. -/
theorem isOrderLe_wronskianDiffOp (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    (wronskianDiffOp D f).IsOrderLe (n : ℤ) := fun r hr ↦ by
  rw [wronskianDiffOp_def, coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_single, ite_eq_right (by have := i.isLt; omega)]

@[simp]
theorem coeff_wronskianDiffOp_top (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    (wronskianDiffOp D f).coeff (n : ℤ) = (-1 : A) ^ n * D.wronskian f := by
  rw [wronskianDiffOp_def, coeff_sum, Finset.sum_eq_single (Fin.last n)]
  · have hsub :
        (D.wronskianMatrix (Fin.cons 0 f)).submatrix (Fin.last n).succAbove Fin.succ =
          D.wronskianMatrix f := by
      ext i j
      simp [wronskianMatrix_apply, Fin.succAbove_last]
    rw [coeff_single, ite_eq_left (by simp), Fin.val_last, hsub, det_wronskianMatrix,
      Int.cast_neg, Int.cast_one]
  · intro i _ hi
    rw [coeff_single, ite_eq_right]
    intro heq
    exact hi (Fin.ext (Int.ofNat.inj heq).symm)
  · intro hnot; exact absurd (Finset.mem_univ (Fin.last n)) hnot

/-- Action of `wronskianDiffOp D f` on `χ` yields `D.wronskian (Fin.cons χ f)`. -/
theorem wronskianDiffOp_diffApply (D : Derivation k A A) {n : ℕ} (f : Fin n → A) (χ : A) :
    (wronskianDiffOp D f).diffApply χ = D.wronskian (Fin.cons χ f) := by
  rw [wronskianDiffOp_def, diffApply_sum, ← det_wronskianMatrix, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffApply_single_natCast]
  have hsub :
      (D.wronskianMatrix (Fin.cons χ f)).submatrix i.succAbove Fin.succ =
        (D.wronskianMatrix (Fin.cons 0 f)).submatrix i.succAbove Fin.succ := by
    ext r c
    simp [wronskianMatrix_apply]
  rw [hsub, wronskianMatrix_apply, Fin.cons_zero, Int.cast_neg, Int.cast_one]
  ring

/-- `wronskianDiffOp D f` annihilates every generator `f j`. -/
@[simp]
theorem wronskianDiffOp_diffApply_mem (D : Derivation k A A) {n : ℕ} (f : Fin n → A) (j : Fin n) :
    (wronskianDiffOp D f).diffApply (f j) = 0 := by
  rw [wronskianDiffOp_diffApply]
  exact D.wronskian_eq_zero_of_eq (Fin.succ_ne_zero j).symm rfl

end Action

/-! ### Functoriality under intertwining ring homomorphisms and coefficient derivations -/

section Functorial

variable {k₁ k₂ A B F : Type*} [CommSemiring k₁] [CommSemiring k₂]
  [CommRing A] [CommRing B] [Algebra k₁ A] [Algebra k₂ B]
  [FunLike F A B] [RingHomClass F A B]

/-- Ring homomorphism `PseudoDifferentialOp D₁ →+* PseudoDifferentialOp D₂` induced by an
intertwining ring homomorphism `φ : A →+* B` satisfying `φ ∘ D₁ = D₂ ∘ φ`. -/
def mapHom (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) :
    PseudoDifferentialOp D₁ →+* PseudoDifferentialOp D₂ where
  toFun P := ofCoeff D₂ (fun n ↦ φ (P.coeff n)) (Classical.choose P.bddAbove_support)
    fun n hn ↦ by
      have hp : P.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec P.bddAbove_support hne) (not_le_of_gt hn)
      rw [hp, map_zero]
  map_one' := by
    ext n; rw [coeff_ofCoeff, coeff_one, coeff_one]; split_ifs <;> simp
  map_mul' P Q := by
    obtain ⟨Mp, hMp⟩ := P.exists_upperBound
    obtain ⟨Mq, hMq⟩ := Q.exists_upperBound
    have hMp' : ∀ m, Mp < m → φ (P.coeff m) = 0 := fun m hm ↦ by rw [hMp m hm, map_zero]
    have hMq' : ∀ r, Mq < r → φ (Q.coeff r) = 0 := fun r hr ↦ by rw [hMq r hr, map_zero]
    ext n
    rw [coeff_ofCoeff, coeff_mul_eq_sum_of_bounds hMp hMq n,
      coeff_mul_eq_sum_of_bounds hMp' hMq' n, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_ofCoeff, coeff_ofCoeff, map_mul, map_mul,
      _root_.map_intCast φ,
      D₁.map_iterate_of_intertwine D₂ φ hφ j (Q.coeff (n - m + j))]
  map_zero' := by ext n; simp
  map_add' P Q := by ext n; simp

@[simp, grind =]
theorem coeff_mapHom (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (P : PseudoDifferentialOp D₁) (n : ℤ) :
    (mapHom D₁ D₂ φ hφ P).coeff n = φ (P.coeff n) := rfl

@[simp]
theorem mapHom_single (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (m : ℤ) (a : A) :
    mapHom D₁ D₂ φ hφ (single m a) = single m (φ a) := by
  ext n; rw [coeff_mapHom, coeff_single, coeff_single]; split_ifs <;> simp

@[simp]
theorem mapHom_C (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (a : A) :
    mapHom D₁ D₂ φ hφ (C a) = C (φ a) :=
  mapHom_single D₁ D₂ φ hφ 0 a

@[simp]
theorem mapHom_derivOp (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) :
    mapHom D₁ D₂ φ hφ (derivOp D₁) = derivOp D₂ := by
  rw [derivOp_def, mapHom_single, map_one, derivOp_def]

@[simp]
theorem mapHom_derivPow (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (m : ℤ) :
    mapHom D₁ D₂ φ hφ (derivPow D₁ m) = derivPow D₂ m := by
  rw [derivPow_def, mapHom_single, map_one, derivPow_def]

@[simp]
theorem mapHom_posPart (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (P : PseudoDifferentialOp D₁) :
    mapHom D₁ D₂ φ hφ (posPart P) = posPart (mapHom D₁ D₂ φ hφ P) := by
  ext n; simp only [coeff_mapHom, coeff_posPart]; split_ifs <;> simp

@[simp]
theorem mapHom_negPart (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (P : PseudoDifferentialOp D₁) :
    mapHom D₁ D₂ φ hφ (negPart P) = negPart (mapHom D₁ D₂ φ hφ P) := by
  ext n; simp only [coeff_mapHom, coeff_negPart]; split_ifs <;> simp

/-- Functoriality `mapHom` preserves injectivity of intertwining homomorphisms. -/
theorem mapHom_injective (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D₁ a) = D₂ (φ a)) (hinj : Function.Injective φ) :
    Function.Injective (mapHom D₁ D₂ φ hφ) := fun P Q h ↦ by
  ext n
  exact hinj (congrArg (fun X : PseudoDifferentialOp D₂ ↦ X.coeff n) h)

end Functorial

section CoeffDeriv

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

private lemma commute_iterate_coeffDeriv (δ : Derivation k A A) (hcomm : ∀ a, δ (D a) = D (δ a))
    (j : ℕ) (a : A) : δ ((D : A → A)^[j] a) = (D : A → A)^[j] (δ a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hcomm, Function.iterate_succ_apply', ih]

/-- Coefficientwise derivation on `PseudoDifferentialOp D` induced by a `k`-derivation
`δ : Derivation k A A` commuting with `D`. -/
def derivCoeff (δ : Derivation k A A) :
    PseudoDifferentialOp D →ₗ[k] PseudoDifferentialOp D where
  toFun P := ofCoeff D (fun n ↦ δ (P.coeff n)) (Classical.choose P.bddAbove_support)
    fun n hn ↦ by
      have hp : P.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec P.bddAbove_support hne) (not_le_of_gt hn)
      rw [hp, δ.map_zero]
  map_add' P Q := by ext n; simp
  map_smul' c P := by ext n; simp

@[simp, grind =]
theorem coeff_derivCoeff (δ : Derivation k A A) (P : PseudoDifferentialOp D) (n : ℤ) :
    (derivCoeff δ P).coeff n = δ (P.coeff n) := rfl

@[simp]
theorem derivCoeff_single (δ : Derivation k A A) (m : ℤ) (a : A) :
    derivCoeff δ (single m a : PseudoDifferentialOp D) = single m (δ a) := by
  ext n; rw [coeff_derivCoeff, coeff_single, coeff_single]; split_ifs <;> simp

@[simp]
theorem derivCoeff_C (δ : Derivation k A A) (a : A) :
    derivCoeff δ (C a : PseudoDifferentialOp D) = C (δ a) :=
  derivCoeff_single δ 0 a

@[simp]
theorem derivCoeff_one (δ : Derivation k A A) :
    derivCoeff δ (1 : PseudoDifferentialOp D) = 0 := by
  ext n; rw [coeff_derivCoeff, coeff_one, coeff_zero]; split_ifs <;> simp

@[simp]
theorem derivCoeff_derivOp (δ : Derivation k A A) :
    derivCoeff δ (derivOp D) = 0 := by
  ext n; rw [coeff_derivCoeff, coeff_derivOp, coeff_zero]; split_ifs <;> simp

@[simp]
theorem derivCoeff_derivPow (δ : Derivation k A A) (m : ℤ) :
    derivCoeff δ (derivPow D m) = 0 := by
  ext n; rw [coeff_derivCoeff, coeff_derivPow, coeff_zero]; split_ifs <;> simp

@[simp]
theorem derivCoeff_posPart (δ : Derivation k A A) (P : PseudoDifferentialOp D) :
    derivCoeff δ (posPart P) = posPart (derivCoeff δ P) := by
  ext n; simp only [coeff_derivCoeff, coeff_posPart]; split_ifs <;> simp

@[simp]
theorem derivCoeff_negPart (δ : Derivation k A A) (P : PseudoDifferentialOp D) :
    derivCoeff δ (negPart P) = negPart (derivCoeff δ P) := by
  ext n; simp only [coeff_derivCoeff, coeff_negPart]; split_ifs <;> simp

/-- Coefficientwise derivation `derivCoeff δ` preserves any order bound `M`. -/
theorem IsOrderLe.derivCoeff {δ : Derivation k A A} {P : PseudoDifferentialOp D} {M : ℤ}
    (hP : P.IsOrderLe M) : (PseudoDifferentialOp.derivCoeff δ P).IsOrderLe M := fun n hn ↦ by
  rw [coeff_derivCoeff, hP n hn, δ.map_zero]

/-- Leibniz product rule for `derivCoeff δ` whenever `δ` commutes with `D`. -/
theorem derivCoeff_mul (δ : Derivation k A A) (hcomm : ∀ a, δ (D a) = D (δ a))
    (P Q : PseudoDifferentialOp D) :
    derivCoeff δ (P * Q) = derivCoeff δ P * Q + P * derivCoeff δ Q := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  obtain ⟨Mq, hMq⟩ := Q.exists_upperBound
  have hMp' : ∀ m, Mp < m → (derivCoeff δ P).coeff m = 0 := fun m hm ↦ by
    rw [coeff_derivCoeff, hMp m hm, δ.map_zero]
  have hMq' : ∀ r, Mq < r → (derivCoeff δ Q).coeff r = 0 := fun r hr ↦ by
    rw [coeff_derivCoeff, hMq r hr, δ.map_zero]
  ext n
  rw [coeff_derivCoeff, coeff_add, coeff_mul_eq_sum_of_bounds hMp hMq n,
    coeff_mul_eq_sum_of_bounds hMp' hMq n, coeff_mul_eq_sum_of_bounds hMp hMq' n,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzm : ∀ x : A, ((Ring.choose m j : ℤ) : A) * x = Ring.choose m j • x :=
    fun x ↦ (zsmul_eq_mul _ _).symm
  simp_rw [hzm, map_zsmul, δ.leibniz, smul_eq_mul,
    commute_iterate_coeffDeriv δ hcomm j (Q.coeff (n - m + j)), coeff_derivCoeff]
  ring

/-- Power rule for `derivCoeff δ` whenever `δ` commutes with `D`. -/
theorem derivCoeff_pow (δ : Derivation k A A) (hcomm : ∀ a, δ (D a) = D (δ a))
    (P : PseudoDifferentialOp D) (n : ℕ) :
    derivCoeff δ (P ^ n) = ∑ i ∈ Finset.range n, P ^ i * derivCoeff δ P * P ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivCoeff_mul δ hcomm, ih, Finset.sum_mul, Finset.sum_range_succ,
      Nat.add_sub_cancel, tsub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [mul_assoc, ← pow_succ, show n - 1 - i + 1 = n - i by omega, mul_assoc]

/-- Quotient/inverse rule `δ(U⁻¹) = -U⁻¹ * δ(U) * U⁻¹` for any unit `U` when `δ` commutes
with `D`. -/
theorem derivCoeff_unit_inv (δ : Derivation k A A) (hcomm : ∀ a, δ (D a) = D (δ a))
    (U : (PseudoDifferentialOp D)ˣ) :
    derivCoeff δ ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D) =
      -((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D) *
        derivCoeff δ (U : PseudoDifferentialOp D) *
        ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D) := by
  have h1 : derivCoeff δ ((U : PseudoDifferentialOp D) *
      ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D)) = 0 := by
    rw [Units.mul_inv, derivCoeff_one]
  rw [derivCoeff_mul δ hcomm] at h1
  have h2 := congrArg (fun X ↦ ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D) * X) h1
  simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h2
  exact eq_neg_of_add_eq_zero_right h2 |>.trans (by simp [neg_mul])

end CoeffDeriv

end PseudoDifferentialOp

end Derivation

end
