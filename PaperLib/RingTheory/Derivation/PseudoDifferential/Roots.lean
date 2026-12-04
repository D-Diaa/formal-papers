module

public import PaperLib.RingTheory.Derivation.PseudoDifferential.Calculus

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring

/-!
# Formal Pseudo-Differential Operators: Inversion and Fractional Roots

Develops multiplicative inversion of operators with invertible leading coefficient via the Neumann
geometric series `geomSeries` for purely negative-order perturbations, and constructs unique
monic $m$-th roots `nthRoot` and square roots `sqrt` for monic operators of positive order over
a commutative $\mathbb{Q}$-algebra `(A, D)`, together with polynomial-derivation witnesses.

## Main declarations

* `Derivation.PseudoDifferentialOp.geomSeries`, `Derivation.PseudoDifferentialOp.oneSubUnit`,
  `Derivation.PseudoDifferentialOp.isUnit_one_sub`: Neumann inverse $(1 - N)^{-1}$ for
  purely negative-order `N`.
* `Derivation.PseudoDifferentialOp.unitOfLeadingCoeffIsUnit`,
  `Derivation.PseudoDifferentialOp.isUnit_of_leadingCoeff_isUnit`,
  `Derivation.PseudoDifferentialOp.isUnit_monic`: invertibility of any pseudo-differential
  operator whose top coefficient is a unit in `A`.
* `Derivation.PseudoDifferentialOp.nthRoot`, `Derivation.PseudoDifferentialOp.nthRoot_pow`,
  `Derivation.PseudoDifferentialOp.nthRoot_unique`, `Derivation.PseudoDifferentialOp.sqrt`,
  `Derivation.PseudoDifferentialOp.sqrt_sq`, `Derivation.PseudoDifferentialOp.sqrt_unique`:
  existence, uniqueness, commutativity, and functoriality of formal $m$-th roots and square roots.
* `Derivation.PseudoDifferentialOp.posPart_commutator_eq_neg_negPart_commutator`: commutator
  splitting identity for Lax equations.
-/

public section

noncomputable section

namespace Derivation

namespace PseudoDifferentialOp

section Units

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

/-- Formal Neumann geometric series $\sum_{j=0}^\infty N^j$, whose degree-$n$ coefficient is the
finite truncation $\sum_{j=0}^{(-n)_+} (N^j)_n$ for $n \le 0$ and $0$ for $n > 0$. -/
def geomSeries (N : PseudoDifferentialOp D) : PseudoDifferentialOp D :=
  ofCoeff D (fun n ↦ if n ≤ 0 then ∑ j ∈ Finset.range ((-n).toNat + 1), (N ^ j).coeff n else 0)
    0 fun n hn ↦ by rw [ite_eq_right (not_le.mpr hn)]

/-- Definitional formula for `PseudoDifferentialOp.geomSeries`. -/
theorem geomSeries_def (N : PseudoDifferentialOp D) :
    geomSeries N = ofCoeff D
      (fun n ↦ if n ≤ 0 then ∑ j ∈ Finset.range ((-n).toNat + 1), (N ^ j).coeff n else 0)
      0 (fun _ hn ↦ by rw [ite_eq_right (not_le.mpr hn)]) := by rw [geomSeries]

@[simp, grind =]
theorem coeff_geomSeries (N : PseudoDifferentialOp D) (n : ℤ) :
    (geomSeries N).coeff n =
      if n ≤ 0 then ∑ j ∈ Finset.range ((-n).toNat + 1), (N ^ j).coeff n else 0 := by
  rw [geomSeries, coeff_ofCoeff]

/-- The formal Neumann series `geomSeries N` has order at most `0`. -/
theorem isOrderLe_geomSeries (N : PseudoDifferentialOp D) : (geomSeries N).IsOrderLe 0 :=
  fun n hn ↦ by rw [coeff_geomSeries, ite_eq_right (not_le.mpr hn)]

private lemma isOrderLe_pow_neg_of_isPurelyNeg {N : PseudoDifferentialOp D} (hN : N.IsPurelyNeg)
    (j : ℕ) : (N ^ j).IsOrderLe (-(j : ℤ)) := by
  simpa using hN.isOrderLe.pow j

private lemma geomSeries_sub_sum_isOrderLe {N : PseudoDifferentialOp D} (hN : N.IsPurelyNeg)
    (K : ℕ) :
    (geomSeries N - ∑ j ∈ Finset.range (K + 1), N ^ j).IsOrderLe (-((K : ℤ) + 1)) := by
  intro n hn
  rw [coeff_sub, coeff_geomSeries, coeff_sum]
  by_cases hn0 : n ≤ 0
  · rw [ite_eq_left hn0]
    have hle : (-n).toNat ≤ K := by omega
    have hsub : Finset.range ((-n).toNat + 1) ⊆ Finset.range (K + 1) :=
      Finset.range_mono (by omega)
    have heq : (∑ j ∈ Finset.range ((-n).toNat + 1), (N ^ j).coeff n) =
        ∑ j ∈ Finset.range (K + 1), (N ^ j).coeff n := by
      refine Finset.sum_subset hsub fun j _ hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      exact isOrderLe_pow_neg_of_isPurelyNeg hN j n (by omega)
    rw [heq, sub_self]
  · rw [ite_eq_right hn0, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact isOrderLe_pow_neg_of_isPurelyNeg hN j n (by omega)

/-- Left Neumann inverse `(1 - N) * geomSeries N = 1` for purely negative-order `N`. -/
theorem one_sub_mul_geomSeries {N : PseudoDifferentialOp D} (hN : N.IsPurelyNeg) :
    (1 - N) * geomSeries N = 1 := by
  ext n
  set K : ℕ := (-n).toNat
  have h1N : (1 - N).IsOrderLe 0 := isOrderLe_one.sub_same (hN.isOrderLe.mono (by omega))
  have hdiff : ((1 - N) * (geomSeries N - ∑ j ∈ Finset.range (K + 1), N ^ j)).IsOrderLe
      (-((K : ℤ) + 1)) := by
    simpa using h1N.mul (geomSeries_sub_sum_isOrderLe hN K)
  have herr : ((1 - N) * (geomSeries N - ∑ j ∈ Finset.range (K + 1), N ^ j)).coeff n = 0 :=
    hdiff n (by omega)
  rw [mul_sub, coeff_sub, sub_eq_zero] at herr
  have hgeom : (1 - N) * ∑ j ∈ Finset.range (K + 1), N ^ j = 1 - N ^ (K + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [← pow_succ']
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j ↦ N ^ j) (K + 1), pow_zero]
  rw [herr, hgeom, coeff_sub, (isOrderLe_pow_neg_of_isPurelyNeg hN (K + 1)) n (by omega), sub_zero]

/-- Right Neumann inverse `geomSeries N * (1 - N) = 1` for purely negative-order `N`. -/
theorem geomSeries_mul_one_sub {N : PseudoDifferentialOp D} (hN : N.IsPurelyNeg) :
    geomSeries N * (1 - N) = 1 := by
  ext n
  set K : ℕ := (-n).toNat
  have h1N : (1 - N).IsOrderLe 0 := isOrderLe_one.sub_same (hN.isOrderLe.mono (by omega))
  have hdiff : ((geomSeries N - ∑ j ∈ Finset.range (K + 1), N ^ j) * (1 - N)).IsOrderLe
      (-((K : ℤ) + 1)) := by
    simpa using (geomSeries_sub_sum_isOrderLe hN K).mul h1N
  have herr : ((geomSeries N - ∑ j ∈ Finset.range (K + 1), N ^ j) * (1 - N)).coeff n = 0 :=
    hdiff n (by omega)
  rw [sub_mul, coeff_sub, sub_eq_zero] at herr
  have hgeom : (∑ j ∈ Finset.range (K + 1), N ^ j) * (1 - N) = 1 - N ^ (K + 1) := by
    rw [mul_sub, mul_one, Finset.sum_mul]
    simp_rw [← pow_succ]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j ↦ N ^ j) (K + 1), pow_zero]
  rw [herr, hgeom, coeff_sub, (isOrderLe_pow_neg_of_isPurelyNeg hN (K + 1)) n (by omega), sub_zero]

/-- Unit witness for `1 - N` whenever `N` is purely of negative order. -/
def oneSubUnit {N : PseudoDifferentialOp D} (hN : N.IsPurelyNeg) : (PseudoDifferentialOp D)ˣ where
  val := 1 - N
  inv := geomSeries N
  val_inv := one_sub_mul_geomSeries hN
  inv_val := geomSeries_mul_one_sub hN

/-- `1 - N` is a unit whenever `N` is purely negative-order. -/
theorem isUnit_one_sub {N : PseudoDifferentialOp D} (hN : N.IsPurelyNeg) : IsUnit (1 - N) :=
  ⟨oneSubUnit hN, rfl⟩

/-- Constructive unit witness for `P` given an order bound `M` with invertible top coefficient
`IsUnit (P.coeff M)`. -/
def unitOfLeadingCoeffIsUnit {P : PseudoDifferentialOp D} {M : ℤ}
    (hM : P.IsOrderLe M) (hu : IsUnit (P.coeff M)) : (PseudoDifferentialOp D)ˣ :=
  let u : Aˣ := hu.unit
  let uInv : A := ((u⁻¹ : Aˣ) : A)
  let Q : PseudoDifferentialOp D := (C uInv * P) * derivPow D (-M)
  have hQ0 : Q.IsOrderLe 0 := fun n hn ↦ by
    simp only [Q, coeff_mul_derivPow, coeff_C_mul]
    rw [hM _ (by omega), mul_zero]
  have hQc0 : Q.coeff 0 = 1 := by
    simp only [Q, coeff_mul_derivPow, coeff_C_mul, sub_neg_eq_add, zero_add]
    rw [← hu.unit_spec]
    exact Units.inv_mul u
  have hN : (1 - Q).IsPurelyNeg := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp [hQc0]
    · simp [hQ0 n hlt, ne_of_gt hlt]
  let uQ : (PseudoDifferentialOp D)ˣ := oneSubUnit hN
  let uQInv : PseudoDifferentialOp D :=
    ((uQ⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D)
  have huQ_val : (uQ : PseudoDifferentialOp D) = Q := by simp [uQ, oneSubUnit]
  have hPQ : P = C (u : A) * Q * derivPow D M := by
    calc
      P = 1 * P * 1 := by simp
      _ = C ((u : A) * uInv) * P * (derivPow D (-M) * derivPow D M) := by
            rw [Units.mul_inv, map_one, derivPow_neg_mul]
      _ = C (u : A) * (C uInv * P * derivPow D (-M)) * derivPow D M := by
            rw [map_mul]; simp only [mul_assoc]
  { val := P
    inv := (derivPow D (-M) * uQInv) * C uInv
    val_inv := by
      rw [hPQ, ← huQ_val]
      calc
        C (u : A) * (uQ : PseudoDifferentialOp D) * derivPow D M *
            (derivPow D (-M) * uQInv * C uInv)
            = C (u : A) * (uQ : PseudoDifferentialOp D) *
                ((derivPow D M * derivPow D (-M)) * uQInv) * C uInv := by simp only [mul_assoc]
        _ = C (u : A) * ((uQ : PseudoDifferentialOp D) * uQInv) * C uInv := by
              rw [derivPow_mul_neg, one_mul]; simp only [mul_assoc]
        _ = C ((u : A) * uInv) := by rw [Units.mul_inv, mul_one, ← map_mul]
        _ = 1 := by rw [Units.mul_inv, map_one]
    inv_val := by
      rw [hPQ, ← huQ_val]
      calc
        derivPow D (-M) * uQInv * C uInv *
            (C (u : A) * (uQ : PseudoDifferentialOp D) * derivPow D M)
            = derivPow D (-M) * uQInv *
                ((C uInv * C (u : A)) * (uQ : PseudoDifferentialOp D)) *
                derivPow D M := by simp only [mul_assoc]
        _ = derivPow D (-M) * (uQInv * (uQ : PseudoDifferentialOp D)) * derivPow D M := by
              rw [← map_mul, Units.inv_mul, map_one, one_mul]; simp only [mul_assoc]
        _ = derivPow D (-M) * derivPow D M := by rw [Units.inv_mul, mul_one]
        _ = 1 := derivPow_neg_mul M }

/-- Any operator of order `≤ M` with invertible `M`-th coefficient is a unit. -/
theorem isUnit_of_leadingCoeff_isUnit {P : PseudoDifferentialOp D} {M : ℤ}
    (hM : P.IsOrderLe M) (hu : IsUnit (P.coeff M)) : IsUnit P :=
  ⟨unitOfLeadingCoeffIsUnit hM hu, rfl⟩

/-- Any monic operator of order `≤ M` (`P.coeff M = 1`) is a unit. -/
theorem isUnit_monic {P : PseudoDifferentialOp D} {M : ℤ}
    (hM : P.IsOrderLe M) (h1 : P.coeff M = 1) : IsUnit P :=
  isUnit_of_leadingCoeff_isUnit hM (h1 ▸ isUnit_one)

/-- Inverse of an operator of order `≤ M` with unit leading coeff has order `≤ -M`. -/
theorem isOrderLe_unitOfLeadingCoeffIsUnit_inv {P : PseudoDifferentialOp D} {M : ℤ}
    (hM : P.IsOrderLe M) (hu : IsUnit (P.coeff M)) :
    ((unitOfLeadingCoeffIsUnit hM hu)⁻¹ : (PseudoDifferentialOp D)ˣ).val.IsOrderLe (-M) := by
  set U := unitOfLeadingCoeffIsUnit hM hu
  let uInv : A := ((hu.unit⁻¹ : Aˣ) : A)
  have hinv : ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D) =
      derivPow D (-M) * geomSeries (1 - (C uInv * P) * derivPow D (-M)) * C uInv := rfl
  change ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D).IsOrderLe (-M)
  rw [hinv]
  have hgs := isOrderLe_geomSeries (1 - (C uInv * P) * derivPow D (-M))
  have h1 := (isOrderLe_derivPow (-M)).mul hgs
  simpa using h1.mul (isOrderLe_C uInv)

/-- Top coefficient of `(unitOfLeadingCoeffIsUnit hM hu)⁻¹` inverts `P.coeff M`. -/
theorem coeff_unitOfLeadingCoeffIsUnit_inv {P : PseudoDifferentialOp D} {M : ℤ}
    (hM : P.IsOrderLe M) (hu : IsUnit (P.coeff M)) :
    ((unitOfLeadingCoeffIsUnit hM hu)⁻¹ : (PseudoDifferentialOp D)ˣ).val.coeff (-M) *
      P.coeff M = 1 := by
  set U := unitOfLeadingCoeffIsUnit hM hu
  have hmul : ((U⁻¹ : (PseudoDifferentialOp D)ˣ) : PseudoDifferentialOp D) * P = 1 :=
    Units.inv_mul U
  have hle := coeff_mul_of_isOrderLe (isOrderLe_unitOfLeadingCoeffIsUnit_inv hM hu) hM
  rw [neg_add_cancel, hmul, coeff_one, ite_eq_left rfl] at hle
  exact hle.symm

/-- Commutator splitting `[posPart P, Q] = -[negPart P, Q]` whenever `P` commutes with `Q`. -/
theorem posPart_commutator_eq_neg_negPart_commutator {P Q : PseudoDifferentialOp D}
    (hcomm : P * Q = Q * P) :
    posPart P * Q - Q * posPart P = -(negPart P * Q - Q * negPart P) := by
  have h0 : P * Q - Q * P = 0 := sub_eq_zero.mpr hcomm
  have hP := posPart_add_negPart P
  have hsplit : P * Q - Q * P =
      (posPart P * Q - Q * posPart P) + (negPart P * Q - Q * negPart P) := by
    calc
      P * Q - Q * P = (posPart P + negPart P) * Q - Q * (posPart P + negPart P) :=
        congrArg₂ (· - ·) (congrArg (· * Q) hP.symm) (congrArg (Q * ·) hP.symm)
      _ = (posPart P * Q + negPart P * Q) - (Q * posPart P + Q * negPart P) := by
        rw [add_mul, mul_add]
      _ = (posPart P * Q - Q * posPart P) + (negPart P * Q - Q * negPart P) := by abel
  rw [hsplit] at h0
  exact eq_neg_of_add_eq_zero_left h0

end Units

/-! ### Formal $m$-th roots and square roots over $\mathbb{Q}$-algebras -/

section Roots

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] [Algebra ℚ A]
  {D : Derivation k A A}

omit [Algebra ℚ A] in
private lemma pow_add_perturbation_order_and_coeff {Q R : PseudoDifferentialOp D}
    (hQ1 : Q.IsOrderLe 1) (hQc1 : Q.coeff 1 = 1) (k0 : ℕ) (hR : R.IsOrderLe (-(k0 : ℤ))) :
    ∀ r : ℕ, ((Q + R) ^ r - Q ^ r).IsOrderLe ((r : ℤ) - 1 - k0) ∧
      ((Q + R) ^ r - Q ^ r).coeff ((r : ℤ) - 1 - k0) = (r : A) * R.coeff (-(k0 : ℤ)) := by
  have hQR1 : (Q + R).IsOrderLe 1 := hQ1.add_same (hR.mono (by omega))
  have hQRc1 : (Q + R).coeff 1 = 1 := by
    rw [coeff_add, hQc1, hR 1 (by omega), add_zero]
  intro r
  induction r with
  | zero =>
    refine ⟨fun _ _ ↦ by simp, by simp⟩
  | succ r ih =>
    have hdecomp : (Q + R) ^ (r + 1) - Q ^ (r + 1) =
        ((Q + R) ^ r - Q ^ r) * Q + (Q + R) ^ r * R := by
      rw [pow_succ, pow_succ, mul_add, sub_mul, add_sub_right_comm]
    rw [hdecomp]
    have hT1 : (((Q + R) ^ r - Q ^ r) * Q).IsOrderLe (((r + 1 : ℕ) : ℤ) - 1 - k0) := by
      have h := ih.1.mul hQ1
      simpa [Nat.cast_add, add_sub_assoc] using h.mono (by omega)
    have hT2 : ((Q + R) ^ r * R).IsOrderLe (((r + 1 : ℕ) : ℤ) - 1 - k0) := by
      have h := (hQR1.pow r).mul hR
      simpa [Nat.cast_add, mul_one] using h.mono (by omega)
    refine ⟨hT1.add_same hT2, ?_⟩
    rw [coeff_add]
    have hc1 : (((Q + R) ^ r - Q ^ r) * Q).coeff (((r + 1 : ℕ) : ℤ) - 1 - k0) =
        (r : A) * R.coeff (-(k0 : ℤ)) := by
      have h := coeff_mul_of_isOrderLe ih.1 hQ1
      rw [show (r : ℤ) - 1 - k0 + 1 = ((r + 1 : ℕ) : ℤ) - 1 - k0 by push_cast; ring] at h
      rw [h, ih.2, hQc1, mul_one]
    have hc2 : ((Q + R) ^ r * R).coeff (((r + 1 : ℕ) : ℤ) - 1 - k0) = R.coeff (-(k0 : ℤ)) := by
      have h := coeff_mul_of_isOrderLe (hQR1.pow r) hR
      rw [mul_one, show (r : ℤ) + -(k0 : ℤ) = ((r + 1 : ℕ) : ℤ) - 1 - k0 by push_cast; ring] at h
      have hpow := coeff_pow_of_isOrderLe hQR1 r
      rw [mul_one] at hpow
      rw [h, hpow, hQRc1, one_pow, one_mul]
    rw [hc1, hc2, Nat.cast_succ, add_mul, one_mul]

private def nthRootSeq (L : PseudoDifferentialOp D) (m : ℕ) : ℕ → PseudoDifferentialOp D
  | 0 => derivOp D
  | k + 1 =>
    nthRootSeq L m k + single (-(k : ℤ))
      (algebraMap ℚ A (1 / (m : ℚ)) *
        (L.coeff ((m : ℤ) - 1 - k) - ((nthRootSeq L m k) ^ m).coeff ((m : ℤ) - 1 - k)))

private lemma nthRootSeq_order_one (L : PseudoDifferentialOp D) (m k : ℕ) :
    (nthRootSeq L m k).IsOrderLe 1 ∧ (nthRootSeq L m k).coeff 1 = 1 := by
  induction k with
  | zero => exact ⟨isOrderLe_derivOp, by simp [nthRootSeq]⟩
  | succ k ih =>
    rw [nthRootSeq]
    refine ⟨ih.1.add_same ((isOrderLe_single _ _).mono (by omega)), ?_⟩
    rw [coeff_add, ih.2, coeff_single, ite_eq_right (by omega), add_zero]

private lemma nthRootSeq_coeff_le_neg (L : PseudoDifferentialOp D) (m k : ℕ) {n : ℤ}
    (hn : n ≤ -(k : ℤ)) : (nthRootSeq L m k).coeff n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [nthRootSeq, coeff_derivOp, ite_eq_right (by omega)]
  | succ k ih =>
    rw [nthRootSeq, coeff_add, ih (by omega), coeff_single, ite_eq_right (by omega), add_zero]

private lemma nthRootSeq_stable (L : PseudoDifferentialOp D) (m : ℕ) :
    ∀ {k k' : ℕ} {n : ℤ}, k ≤ k' → -(k : ℤ) < n →
      (nthRootSeq L m k').coeff n = (nthRootSeq L m k).coeff n := by
  intro k k' n hk hn
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ k' ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [nthRootSeq, coeff_add, ih (by omega), coeff_single, ite_eq_right (by omega), add_zero]

private lemma nthRootSeq_pow_agree {L : PseudoDifferentialOp D} {m : ℕ} (hm : 0 < m)
    (hOrd : L.IsOrderLe (m : ℤ)) (hLead : L.coeff (m : ℤ) = 1) (k : ℕ) :
    ∀ n : ℤ, (m : ℤ) - (k : ℤ) ≤ n → ((nthRootSeq L m k) ^ m).coeff n = L.coeff n := by
  induction k with
  | zero =>
    intro n hn
    simp only [Nat.cast_zero, sub_zero] at hn
    rw [nthRootSeq]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [← derivPow_natCast, coeff_derivPow, ite_eq_left rfl, hLead]
    · rw [← derivPow_natCast, coeff_derivPow, ite_eq_right (ne_of_gt hgt), hOrd n hgt]
  | succ k ih =>
    intro n hn
    set Q := nthRootSeq L m k
    set c : A := algebraMap ℚ A (1 / (m : ℚ)) *
      (L.coeff ((m : ℤ) - 1 - k) - (Q ^ m).coeff ((m : ℤ) - 1 - k))
    set R : PseudoDifferentialOp D := single (-(k : ℤ)) c
    have hQ := nthRootSeq_order_one L m k
    have hR : R.IsOrderLe (-(k : ℤ)) := isOrderLe_single _ _
    have hPert := pow_add_perturbation_order_and_coeff hQ.1 hQ.2 k hR m
    change ((Q + R) ^ m).coeff n = L.coeff n
    have hsplit : ((Q + R) ^ m).coeff n = (Q ^ m).coeff n + ((Q + R) ^ m - Q ^ m).coeff n := by
      simp
    rw [hsplit]
    rcases lt_or_eq_of_le (show (m : ℤ) - 1 - k ≤ n by push_cast at hn ⊢; omega) with hgt | heq
    · rw [hPert.1 n hgt, add_zero, ih n (by omega)]
    · rw [← heq, hPert.2, coeff_single, ite_eq_left rfl]
      have hmc : (m : A) * c = L.coeff ((m : ℤ) - 1 - k) - (Q ^ m).coeff ((m : ℤ) - 1 - k) := by
        dsimp only [c]
        rw [← mul_assoc, ← _root_.map_natCast (algebraMap ℚ A) m, ← map_mul]
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        rw [mul_one_div_cancel hm0, map_one, one_mul]
      rw [hmc]
      ring

/-- Formal $m$-th root $L^{1/m} = \mathrm{D} + \sum_{k \ge 0} p_{-k} \mathrm{D}^{-k}$ of a monic
operator `L` of positive integer order `m ≥ 1` over a $\mathbb{Q}$-algebra. -/
def nthRoot (L : PseudoDifferentialOp D) (m : ℕ) (_hm : 0 < m) : PseudoDifferentialOp D :=
  ofCoeff D (fun n ↦ if 1 < n then 0 else (nthRootSeq L m (1 - n).toNat).coeff n) 1
    fun n hn ↦ by rw [ite_eq_left hn]

/-- The formal `m`-th root `nthRoot L m hm` has order at most `1`. -/
theorem isOrderLe_nthRoot (L : PseudoDifferentialOp D) (m : ℕ) (hm : 0 < m) :
    (nthRoot L m hm).IsOrderLe 1 := fun n hn ↦ by
  rw [nthRoot, coeff_ofCoeff, ite_eq_left hn]

/-- The formal `m`-th root `nthRoot L m hm` has leading `D^1`-coefficient `1`. -/
@[simp]
theorem coeff_nthRoot_one (L : PseudoDifferentialOp D) (m : ℕ) (hm : 0 < m) :
    (nthRoot L m hm).coeff 1 = 1 := by
  rw [nthRoot, coeff_ofCoeff, ite_eq_right (lt_irrefl 1), sub_self, Int.toNat_zero]
  exact (nthRootSeq_order_one L m 0).2

/-- Defining property `(nthRoot L m hm) ^ m = L` for any monic operator `L` of order `m > 0`. -/
theorem nthRoot_pow {L : PseudoDifferentialOp D} {m : ℕ} (hm : 0 < m)
    (hOrd : L.IsOrderLe (m : ℤ)) (hLead : L.coeff (m : ℤ) = 1) :
    nthRoot L m hm ^ m = L := by
  ext n
  set N : ℕ := (m - n).toNat + 1
  set Q := nthRootSeq L m N
  set R := nthRoot L m hm - Q
  have hQ := nthRootSeq_order_one L m N
  have hR : R.IsOrderLe (-(N : ℤ)) := fun r hr ↦ by
    rw [coeff_sub, nthRoot, coeff_ofCoeff]
    by_cases hr1 : 1 < r
    · rw [ite_eq_left hr1, hQ.1 r hr1, sub_zero]
    · rw [ite_eq_right hr1]
      have hst : -(N : ℤ) < r → (nthRootSeq L m N).coeff r =
          (nthRootSeq L m (1 - r).toNat).coeff r := by
        intro hrN
        rcases le_or_gt (1 - r).toNat N with hle | hgt
        · have hneg : -((1 - r).toNat : ℤ) < r := by omega
          exact nthRootSeq_stable L m (n := r) hle hneg
        · omega
      rw [hst hr, sub_self]
  have hPert := pow_add_perturbation_order_and_coeff hQ.1 hQ.2 N hR m
  have hsum : nthRoot L m hm = Q + R := by simp [R]
  rw [hsum]
  have hn1 : (m : ℤ) - 1 - (N : ℤ) < n := by omega
  have hcoeff : ((Q + R) ^ m).coeff n = (Q ^ m).coeff n := by
    have h0 := hPert.1 n hn1
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0
  rw [hcoeff]
  exact nthRootSeq_pow_agree hm hOrd hLead N n (by omega)

/-- Uniqueness of the monic $m$-th root: if `P` has order `≤ 1`, top coefficient `1`, and
`P ^ m = L`, then `P = nthRoot L m hm`. -/
theorem nthRoot_unique {L P : PseudoDifferentialOp D} {m : ℕ} (hm : 0 < m)
    (hOrd : L.IsOrderLe (m : ℤ)) (hLead : L.coeff (m : ℤ) = 1)
    (hP1 : P.IsOrderLe 1) (hPc1 : P.coeff 1 = 1) (hPow : P ^ m = L) :
    P = nthRoot L m hm := by
  set Q := nthRoot L m hm
  set R := P - Q
  by_contra hne
  have hex : ∃ k : ℕ, R.coeff (-(k : ℤ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← sub_eq_zero]
    ext n
    rcases lt_or_ge n 1 with hn | hn
    · have h0 : R.coeff (-(((-n).toNat : ℕ) : ℤ)) = 0 := hall (-n).toNat
      have hneg : -(((-n).toNat : ℕ) : ℤ) = n := by omega
      rwa [hneg] at h0
    · rcases eq_or_lt_of_le hn with rfl | hgt
      · rw [coeff_sub, hPc1, coeff_nthRoot_one, sub_self, coeff_zero]
      · rw [coeff_sub, hP1 n hgt, (isOrderLe_nthRoot L m hm) n hgt, sub_zero, coeff_zero]
  classical
  let k0 : ℕ := Nat.find hex
  have hk0 : R.coeff (-(k0 : ℤ)) ≠ 0 := Nat.find_spec hex
  have hR : R.IsOrderLe (-(k0 : ℤ)) := fun n hn ↦ by
    rcases lt_or_ge n 1 with hn1 | hn1
    · have hlt : (-n).toNat < k0 := by omega
      have h0 := Nat.find_min hex hlt
      push Not at h0
      rwa [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at h0
    · rcases eq_or_lt_of_le hn1 with rfl | hgt
      · rw [coeff_sub, hPc1, coeff_nthRoot_one, sub_self]
      · rw [coeff_sub, hP1 n hgt, (isOrderLe_nthRoot L m hm) n hgt, sub_zero]
  have hPert := pow_add_perturbation_order_and_coeff (isOrderLe_nthRoot L m hm)
    (coeff_nthRoot_one L m hm) k0 hR m
  have hQR : Q + R = P := by simp [Q, R]
  rw [hQR, hPow, nthRoot_pow hm hOrd hLead, sub_self, coeff_zero] at hPert
  have hzero : (m : A) * R.coeff (-(k0 : ℤ)) = 0 := hPert.2.symm
  have hunit : IsUnit (m : A) := by
    rw [← _root_.map_natCast (algebraMap ℚ A) m]
    exact IsUnit.map (algebraMap ℚ A) (Ne.isUnit (Nat.cast_ne_zero.mpr hm.ne'))
  exact hk0 (hunit.mul_right_eq_zero.mp hzero)

/-- The monic `m`-th root `nthRoot L m hm` commutes with `L`. -/
theorem nthRoot_comm_self {L : PseudoDifferentialOp D} {m : ℕ} (hm : 0 < m)
    (hOrd : L.IsOrderLe (m : ℤ)) (hLead : L.coeff (m : ℤ) = 1) :
    nthRoot L m hm * L = L * nthRoot L m hm := by
  have h : nthRoot L m hm * nthRoot L m hm ^ m = nthRoot L m hm ^ m * nthRoot L m hm :=
    (pow_succ' (nthRoot L m hm) m).symm.trans (pow_succ (nthRoot L m hm) m)
  rwa [nthRoot_pow hm hOrd hLead] at h

/-- Formal square root $L^{1/2}$ of a monic order-$2$ pseudo-differential operator `L`. -/
def sqrt (L : PseudoDifferentialOp D) : PseudoDifferentialOp D := nthRoot L 2 (by omega)

/-- Definitional formula for `PseudoDifferentialOp.sqrt`. -/
theorem sqrt_def (L : PseudoDifferentialOp D) : sqrt L = nthRoot L 2 (by omega) := by rw [sqrt]

/-- The formal square root `sqrt L` has order at most `1`. -/
theorem isOrderLe_sqrt (L : PseudoDifferentialOp D) : (sqrt L).IsOrderLe 1 :=
  isOrderLe_nthRoot L 2 (by omega)

@[simp]
theorem coeff_sqrt_one (L : PseudoDifferentialOp D) : (sqrt L).coeff 1 = 1 :=
  coeff_nthRoot_one L 2 (by omega)

/-- Defining square property `(sqrt L) ^ 2 = L` for monic order-`2` operators. -/
theorem sqrt_sq {L : PseudoDifferentialOp D}
    (hOrd : L.IsOrderLe 2) (hLead : L.coeff 2 = 1) : sqrt L ^ 2 = L :=
  nthRoot_pow (by omega) hOrd hLead

/-- Uniqueness of the monic order-`1` square root `sqrt L`. -/
theorem sqrt_unique {L P : PseudoDifferentialOp D}
    (hOrd : L.IsOrderLe 2) (hLead : L.coeff 2 = 1)
    (hP1 : P.IsOrderLe 1) (hPc1 : P.coeff 1 = 1) (hPow : P ^ 2 = L) :
    P = sqrt L :=
  nthRoot_unique (by omega) hOrd hLead hP1 hPc1 hPow

/-- The monic square root `sqrt L` commutes with `L`. -/
theorem sqrt_comm_self {L : PseudoDifferentialOp D}
    (hOrd : L.IsOrderLe 2) (hLead : L.coeff 2 = 1) :
    sqrt L * L = L * sqrt L :=
  nthRoot_comm_self (by omega) hOrd hLead

end Roots

section FunctorialRoots

/-- Intertwining ring homomorphisms commute with taking monic `m`-th roots `nthRoot`. -/
theorem mapHom_nthRoot {k₁ k₂ A B F : Type*} [CommSemiring k₁] [CommSemiring k₂]
    [CommRing A] [CommRing B] [Algebra k₁ A] [Algebra k₂ B] [Algebra ℚ A] [Algebra ℚ B]
    [FunLike F A B] [RingHomClass F A B]
    (D₁ : Derivation k₁ A A) (D₂ : Derivation k₂ B B) (φ : F) (hφ : ∀ a, φ (D₁ a) = D₂ (φ a))
    {L : PseudoDifferentialOp D₁} {m : ℕ} (hm : 0 < m)
    (hOrd : L.IsOrderLe (m : ℤ)) (hLead : L.coeff (m : ℤ) = 1) :
    mapHom D₁ D₂ φ hφ (nthRoot L m hm) =
      nthRoot (mapHom D₁ D₂ φ hφ L) m hm := by
  have hOrdB : (mapHom D₁ D₂ φ hφ L).IsOrderLe (m : ℤ) := fun n hn ↦ by
    rw [coeff_mapHom, hOrd n hn, map_zero]
  have hLeadB : (mapHom D₁ D₂ φ hφ L).coeff (m : ℤ) = 1 := by
    rw [coeff_mapHom, hLead, map_one]
  refine nthRoot_unique hm hOrdB hLeadB ?_ ?_ ?_
  · intro n hn; rw [coeff_mapHom, isOrderLe_nthRoot L m hm n hn, map_zero]
  · rw [coeff_mapHom, coeff_nthRoot_one, map_one]
  · rw [← map_pow, nthRoot_pow hm hOrd hLead]

end FunctorialRoots

/-! ### Non-vacuity and sharpness witnesses over $\mathbb{Q}[X]$ -/

section Witnesses

open scoped Polynomial

/-- Positive unit witness: `D + 1` in `ℚ[X]((D⁻¹))` is a unit. -/
theorem isUnit_polynomial_derivOp_add_one :
    IsUnit (derivOp (Polynomial.derivative' (R := ℚ)) + 1) := by
  refine isUnit_of_leadingCoeff_isUnit (M := 1) ?_ ?_
  · exact isOrderLe_derivOp.add_same (isOrderLe_one.mono (by omega))
  · rw [coeff_add, coeff_derivOp, coeff_one, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    exact isUnit_one

/-- Negative non-unit witness: `C X` is not a unit in `ℚ[X]((D⁻¹))`. -/
theorem not_isUnit_polynomial_C_X :
    ¬ IsUnit (C (Polynomial.X : ℚ[X]) :
      PseudoDifferentialOp (Polynomial.derivative' (R := ℚ))) := by
  rintro ⟨u, hu⟩
  have h1 : (C (Polynomial.X : ℚ[X]) :
        PseudoDifferentialOp (Polynomial.derivative' (R := ℚ))) *
      ((u⁻¹ : (PseudoDifferentialOp (Polynomial.derivative' (R := ℚ)))ˣ) :
        PseudoDifferentialOp (Polynomial.derivative' (R := ℚ))) = 1 := by
    rw [← hu, Units.mul_inv]
  have hc := congrArg (fun P : PseudoDifferentialOp (Polynomial.derivative' (R := ℚ)) ↦
    P.coeff 0) h1
  rw [coeff_C_mul, coeff_one, ite_eq_left rfl] at hc
  have hc0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hc
  simp at hc0

/-- Explicit leading coefficients of the square root of the Schrödinger operator `D² + X` over
`ℚ[X]`: $\sqrt{\mathrm{D}^2 + X} = \mathrm{D} + \frac{1}{2} X \mathrm{D}^{-1} - \frac{1}{4}
\mathrm{D}^{-2} + \dots$ -/
theorem sqrt_polynomial_schrodinger_coeffs :
    let D0 : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    let L : PseudoDifferentialOp D0 := derivPow D0 2 + C Polynomial.X
    let P : PseudoDifferentialOp D0 := sqrt L
    P ^ 2 = L ∧ P.coeff 1 = 1 ∧ P.coeff 0 = 0 ∧
      P.coeff (-1) = (1 / 2 : ℚ) • Polynomial.X ∧
      P.coeff (-2) = Polynomial.C (-1 / 4 : ℚ) := by
  intro D0 L P
  have hOrd : L.IsOrderLe 2 :=
    (isOrderLe_derivPow 2).add_same ((isOrderLe_C Polynomial.X).mono (by omega))
  have hLead : L.coeff 2 = 1 := by simp [L]
  have hSq : P ^ 2 = L := sqrt_sq hOrd hLead
  have hP1 : P.IsOrderLe 1 := isOrderLe_sqrt L
  have hPc1 : P.coeff 1 = 1 := coeff_sqrt_one L
  have hP2_eq : ∀ n : ℤ, (P * P).coeff n = L.coeff n := fun n ↦ by
    have := congrArg (fun Z : PseudoDifferentialOp D0 ↦ Z.coeff n) hSq
    simpa only [sq] using this
  have hc0 : P.coeff 0 = 0 := by
    have h1 := hP2_eq 1
    conv_lhs at h1 => rw [show (1 : ℤ) = 1 + 1 - 1 by rfl, coeff_mul_of_isOrderLe_sub_one hP1 hP1]
    have hD1 : D0 (1 : ℚ[X]) = 0 := D0.map_one_eq_zero
    have hL1 : L.coeff 1 = 0 := by simp [L]
    norm_num [hPc1, hD1, hL1] at h1
    exact h1
  have hch12 : Ring.choose (1 : ℤ) 2 = 0 := by
    rw [show (1 : ℤ) = (1 : ℕ) by rfl, Ring.choose_natCast]; decide
  have hch13 : Ring.choose (1 : ℤ) 3 = 0 := by
    rw [show (1 : ℤ) = (1 : ℕ) by rfl, Ring.choose_natCast]; decide
  have hcm1 : P.coeff (-1) = (1 / 2 : ℚ) • Polynomial.X := by
    have h0 := hP2_eq 0
    rw [coeff_mul_eq_sum_of_bounds hP1 hP1 0] at h0
    have hset : Finset.Icc (0 - 1 : ℤ) 1 = {-1, 0, 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_singleton] at h0
    have hr0 : (1 - 0 + (-1 : ℤ)).toNat + 1 = 1 := by omega
    have hr1 : (1 - 0 + (0 : ℤ)).toNat + 1 = 2 := by omega
    have hr2 : (1 - 0 + (1 : ℤ)).toNat + 1 = 3 := by omega
    rw [hr0, hr1, hr2] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Function.iterate_zero, id_eq, Function.iterate_one, hPc1, hc0,
      Ring.choose_zero_right, Ring.choose_one_right, Int.cast_one, one_mul, mul_zero,
      zero_mul, add_zero] at h0
    have hL0 : L.coeff 0 = Polynomial.X := by simp [L]
    norm_num [hch12, hPc1, hc0, D0.map_zero, hL0] at h0
    have h2 : (2 : ℚ[X]) * P.coeff (-1) = Polynomial.X := by linear_combination h0
    calc
      P.coeff (-1) = Polynomial.C (1 / 2 : ℚ) * ((2 : ℚ[X]) * P.coeff (-1)) := by
        rw [← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]; norm_num
      _ = Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by rw [h2]
      _ = (1 / 2 : ℚ) • Polynomial.X := by rw [Algebra.smul_def]; rfl
  have hcm2 : P.coeff (-2) = Polynomial.C (-1 / 4 : ℚ) := by
    have hm1 := hP2_eq (-1)
    rw [coeff_mul_eq_sum_of_bounds hP1 hP1 (-1)] at hm1
    have hset : Finset.Icc (-1 - 1 : ℤ) 1 = {-2, -1, 0, 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton] at hm1
    have hr0 : (1 - (-1 : ℤ) + (-2 : ℤ)).toNat + 1 = 1 := by omega
    have hr1 : (1 - (-1 : ℤ) + (-1 : ℤ)).toNat + 1 = 2 := by omega
    have hr2 : (1 - (-1 : ℤ) + (0 : ℤ)).toNat + 1 = 3 := by omega
    have hr3 : (1 - (-1 : ℤ) + (1 : ℤ)).toNat + 1 = 4 := by omega
    rw [hr0, hr1, hr2, hr3] at hm1
    have hDm1 : D0 (P.coeff (-1)) = Polynomial.C (1 / 2 : ℚ) := by
      rw [hcm1, Algebra.smul_def]
      change D0 (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) = Polynomial.C (1 / 2 : ℚ)
      simp [D0]
    have hLm1 : L.coeff (-1) = 0 := by simp [L]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Function.iterate_zero, id_eq, Function.iterate_one, hPc1, hc0,
      Ring.choose_zero_right, Ring.choose_one_right, Int.cast_one, one_mul, mul_zero,
      zero_mul, add_zero] at hm1
    norm_num [hch12, hch13, hc0, hPc1, hDm1, D0.map_zero, hLm1] at hm1
    have h2 : (2 : ℚ[X]) * P.coeff (-2) = -Polynomial.C (1 / 2 : ℚ) := by linear_combination hm1
    calc
      P.coeff (-2) = Polynomial.C (1 / 2 : ℚ) * ((2 : ℚ[X]) * P.coeff (-2)) := by
        rw [← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]; norm_num
      _ = Polynomial.C (1 / 2 : ℚ) * (-Polynomial.C (1 / 2 : ℚ)) := by rw [h2]
      _ = Polynomial.C (-1 / 4 : ℚ) := by rw [mul_neg, ← Polynomial.C_mul]; norm_num
  exact ⟨hSq, hPc1, hc0, hcm1, hcm2⟩

end Witnesses

end PseudoDifferentialOp

end Derivation

end
