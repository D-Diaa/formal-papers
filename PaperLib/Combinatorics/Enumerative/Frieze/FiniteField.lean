module

public import PaperLib.Combinatorics.Enumerative.Frieze.Basic
public import PaperLib.Combinatorics.Enumerative.Frieze.FareyGraph
public import Mathlib.Algebra.Field.ZMod

import PaperLib.Combinatorics.Enumerative.Frieze.Correspondence
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite-Field Farey Walk Counting and `Φ_m(p^r)` Arithmetic

This module develops the finite-field walk-counting and rational-arithmetic foundations for
enumerating tame and regular tame friezes over finite fields and prime-power residue rings:

1. **Quantum brackets, `q`-binomials, and `PaperLib.Frieze.phi`**:
   the polynomial `q`-bracket `PaperLib.Frieze.qBracket`, the `2`-element `q`-binomial
   `PaperLib.Frieze.qBinomTwo` (defined division-free via parity of `k`), and the
   Böhmler–Cuntz–Mabilat / Morier-Genoud enumeration function `PaperLib.Frieze.phi`, together
   with rational closed forms (`qBracket_eq_div`, `qBinomTwo_eq_div`), cleared-denominator step
   recurrences, `r = 1` specialization (`phi_prime_one`), and the width-`2` identity `phi_two`.
2. **Uniform out-degree and base-start walks**:
   canonical bijections `outNeighborEquivE1` and `outNeighborEquiv` proving uniform out-degree
   `Fintype.card R` in `fareyDigraph R`, and the exact count `card_baseStartWalk`
   (`(Fintype.card F) ^ (m - 1)`) of length-`m` walks starting with `e1 → e2` over any finite
   field `F`.
3. **Orbit-returning walks**:
   partitioning length-`m` base-start walks by projective equivalence of their terminal vertex to
   `e1` gives the exact recurrence `b_{m+1} = q^{m-1} - b_m`, yielding
   `card_baseEquivWalk_field_eq` and `card_baseEquivWalk_zmod_prime`.
4. **Semiclosed walks**:
   relating axis-endpoint walks `T_m(c)` and `T'_m(c)` via unipotent stabilizers, an edge-reversing
   involution, left `SL(2, F)` shift, and closed-form solution of the resulting recurrence in `ℚ`,
   yielding `card_baseSemiclosedWalk_field_eq` and `card_baseSemiclosedWalk_zmod_prime`, together
   with concrete examples on `ZMod 2`, `ZMod 3`, and `ZMod 5`.

## Main declarations

- `PaperLib.Frieze.qBracket`,
  `PaperLib.Frieze.qBracket_zero`, `PaperLib.Frieze.qBracket_succ`,
  `PaperLib.Frieze.qBracket_one_base`, `PaperLib.Frieze.qBracket_eq_div`
- `PaperLib.Frieze.qBinomTwo`,
  `PaperLib.Frieze.qBinomTwo_zero`, `PaperLib.Frieze.qBinomTwo_one`,
  `PaperLib.Frieze.qBinomTwo_two`, `PaperLib.Frieze.qBinomTwo_eq_div`
- `PaperLib.Frieze.phi`, `PaperLib.Frieze.phi_odd`,
  `PaperLib.Frieze.phi_even_even_ne_two`, `PaperLib.Frieze.phi_even_even_two_ne_one`,
  `PaperLib.Frieze.phi_even_otherwise`, `PaperLib.Frieze.phi_prime_one`,
  `PaperLib.Frieze.phi_two`
- `PaperLib.fareyDigraph.outNeighborEquivE1`, `PaperLib.fareyDigraph.outNeighborEquiv`,
  `PaperLib.fareyDigraph.outDegree_eq`, `PaperLib.fareyDigraph.card_baseStartWalk`
- `PaperLib.fareyDigraph.card_baseEquivWalk_field_eq`,
  `PaperLib.fareyDigraph.card_baseEquivWalk_zmod_prime`
- `PaperLib.fareyDigraph.natCard_axisStartWalk_inv`,
  `PaperLib.fareyDigraph.natCard_axisStartWalk_add_two`,
  `PaperLib.fareyDigraph.card_baseSemiclosedWalk_field_eq`,
  `PaperLib.fareyDigraph.card_baseSemiclosedWalk_zmod_prime`
- `PaperLib.Frieze.card_tameFrieze_field`,
  `PaperLib.Frieze.card_tameFrieze_zmod_prime`,
  `PaperLib.Frieze.card_regularTameFrieze_field`,
  `PaperLib.Frieze.card_regularTameFrieze_zmod_prime`

## References

* Sophie Morier-Genoud, *Counting Coxeter's friezes over a finite field via moduli spaces*,
  Algebraic Combinatorics (2021), `doi:10.5802/alco.140`.
* Ian Short, Matty van Son, and Andrei Zabolotskii, *Frieze patterns and Farey complexes*,
  Advances in Mathematics (2025), 110269, `doi:10.1016/j.aim.2025.110269`.
* Sophie Morier-Genoud, *Coxeter's frieze patterns at the crossroads of algebra, geometry and
  combinatorics*, Bull. London Math. Soc. (2015), `doi:10.1112/blms/bdv070`.
* Harold S. M. Coxeter, *Frieze patterns*, Acta Arith. 18 (1971), 297–310,
  `doi:10.4064/aa-18-1-297-310`.
* Martin Aigner, *Combinatorial Theory*, Springer (1997), `doi:10.1007/978-3-642-59101-3`.
* John H. Conway and Richard K. Guy, *The Book of Numbers*, Springer (1996),
  `doi:10.1007/978-1-4612-4072-3`.
-/

public section

open scoped MatrixGroups

namespace PaperLib

namespace Frieze

/-! ### Quantum Brackets, `q`-Binomials, and `Φ_m(p^r)` -/

section QuantumArithmetic

/-- The quantum integer (`q`-bracket) `[k]_q = ∑_{i=0}^{k-1} q^i` in `ℚ`. -/
@[expose] def qBracket (k : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range k, q ^ i

@[simp, grind =]
theorem qBracket_zero (q : ℚ) : qBracket 0 q = 0 := by
  simp [qBracket]

@[simp, grind =]
theorem qBracket_one (q : ℚ) : qBracket 1 q = 1 := by
  simp [qBracket]

theorem qBracket_succ (k : ℕ) (q : ℚ) :
    qBracket (k + 1) q = qBracket k q + q ^ k := by
  simp [qBracket, Finset.sum_range_succ]

theorem qBracket_succ' (k : ℕ) (q : ℚ) :
    qBracket (k + 1) q = 1 + q * qBracket k q := by
  simp [qBracket, Finset.sum_range_succ', Finset.mul_sum, mul_comm, pow_succ, add_comm]

@[simp]
theorem qBracket_one_base (k : ℕ) : qBracket k 1 = k := by
  simp [qBracket]

theorem mul_sub_one_qBracket (k : ℕ) (q : ℚ) :
    (q - 1) * qBracket k q = q ^ k - 1 := by
  rw [qBracket]
  exact mul_geom_sum q k

theorem qBracket_eq_div (k : ℕ) {q : ℚ} (hq : q ≠ 1) :
    qBracket k q = (q ^ k - 1) / (q - 1) := by
  rw [qBracket]
  exact geom_sum_eq hq k

/-- The `q`-binomial coefficient `[k choose 2]_q` in `ℚ`, defined without division via parity
of `k`. -/
@[expose] def qBinomTwo (k : ℕ) (q : ℚ) : ℚ :=
  if Even k then qBracket (k / 2) (q ^ 2) * qBracket (k - 1) q
  else qBracket k q * qBracket ((k - 1) / 2) (q ^ 2)

@[simp, grind =]
theorem qBinomTwo_zero (q : ℚ) : qBinomTwo 0 q = 0 := by
  simp [qBinomTwo]

@[simp, grind =]
theorem qBinomTwo_one (q : ℚ) : qBinomTwo 1 q = 0 := by
  simp [qBinomTwo]

@[simp, grind =]
theorem qBinomTwo_two (q : ℚ) : qBinomTwo 2 q = 1 := by
  simp [qBinomTwo]

theorem mul_sub_sq_mul_sub_one_qBinomTwo (k : ℕ) (q : ℚ) :
    (q ^ 2 - 1) * ((q - 1) * qBinomTwo k q) = (q ^ k - 1) * (q ^ (k - 1) - 1) := by
  rw [qBinomTwo]
  split_ifs with hk
  · obtain ⟨j, hj⟩ := hk
    rw [show k / 2 = j by omega]
    calc
      (q ^ 2 - 1) * ((q - 1) * (qBracket j (q ^ 2) * qBracket (k - 1) q))
          = ((q ^ 2 - 1) * qBracket j (q ^ 2)) * ((q - 1) * qBracket (k - 1) q) := by ring
      _ = ((q ^ 2) ^ j - 1) * (q ^ (k - 1) - 1) := by
        rw [mul_sub_one_qBracket, mul_sub_one_qBracket]
      _ = (q ^ k - 1) * (q ^ (k - 1) - 1) := by rw [← pow_mul, show 2 * j = k by omega]
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hk
    rw [show (k - 1) / 2 = j by omega]
    calc
      (q ^ 2 - 1) * ((q - 1) * (qBracket k q * qBracket j (q ^ 2)))
          = ((q - 1) * qBracket k q) * ((q ^ 2 - 1) * qBracket j (q ^ 2)) := by ring
      _ = (q ^ k - 1) * ((q ^ 2) ^ j - 1) := by
        rw [mul_sub_one_qBracket, mul_sub_one_qBracket]
      _ = (q ^ k - 1) * (q ^ (k - 1) - 1) := by rw [← pow_mul, show 2 * j = k - 1 by omega]

theorem qBinomTwo_eq_div (k : ℕ) {q : ℚ} (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    qBinomTwo k q = (q ^ k - 1) * (q ^ (k - 1) - 1) / ((q - 1) * (q ^ 2 - 1)) := by
  have hsq : q ^ 2 - 1 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp (by linear_combination h : (q - 1) * (q + 1) = 0) with h1 | h2
    · exact hq1 (sub_eq_zero.mp h1)
    · exact hqm1 (eq_neg_of_add_eq_zero_left h2)
  rw [eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hq1) hsq)]
  linear_combination mul_sub_sq_mul_sub_one_qBinomTwo k q

theorem mul_add_one_qBracket_sq_step (k : ℕ) (q : ℚ) :
    (q + 1) * (qBracket (k + 1) (q ^ 2) - q * qBracket k (q ^ 2)) = q ^ (2 * k + 1) + 1 := by
  rw [qBracket_succ, ← pow_mul]
  have h := mul_sub_one_qBracket k (q ^ 2)
  rw [← pow_mul] at h
  linear_combination -h

theorem mul_add_one_sub_one_qBinomTwo_step (k : ℕ) {q : ℚ} (hq1 : q ≠ 1) :
    (q + 1) * ((q - 1) * qBinomTwo (k + 1) q - q * ((q - 1) * qBinomTwo k q)) =
      q ^ (2 * k) - 1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hq1)
  have hk1 := mul_sub_sq_mul_sub_one_qBinomTwo (k + 1) q
  rw [Nat.add_sub_cancel] at hk1
  have hk0 := mul_sub_sq_mul_sub_one_qBinomTwo k q
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp only [Nat.zero_add, pow_one, pow_zero, sub_self, mul_zero] at hk1 hk0 ⊢
    linear_combination hk1 - q * hk0
  · have hpow1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ']
    have hpowk : q * q ^ (k - 1) = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    have hpow2 : q ^ (2 * k) = q ^ k * q ^ k := by rw [two_mul, pow_add]
    have hrhs :
        (q ^ (k + 1) - 1) * (q ^ k - 1) - q * ((q ^ k - 1) * (q ^ (k - 1) - 1)) =
          (q - 1) * (q ^ (2 * k) - 1) := by
      rw [hpow1, hpow2]
      calc
        (q * q ^ k - 1) * (q ^ k - 1) - q * ((q ^ k - 1) * (q ^ (k - 1) - 1))
            = (q ^ k - 1) * (q * q ^ k - 1 - (q ^ k - q)) := by
              linear_combination -(q ^ k - 1) * hpowk
        _ = (q - 1) * (q ^ k * q ^ k - 1) := by ring
    linear_combination hk1 - q * hk0 + hrhs

/-- The Böhmler–Cuntz–Mabilat / Morier-Genoud enumeration function `Φ_m(p^r)` counting regular
tame friezes of width `m` over `ZMod (p ^ r)` when `p` is prime and `r ≥ 1`. -/
@[expose] def phi (m p r : ℕ) : ℚ :=
  if m % 2 = 1 then
    (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) * qBracket (m / 2) ((p : ℚ) ^ 2)
  else
    let k := m / 2
    if k % 2 = 0 ∧ p ≠ 2 then
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) * (((p : ℚ) - 1) * qBinomTwo k p)
    else if k % 2 = 0 ∧ p = 2 ∧ r ≠ 1 then
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) *
        (((p : ℚ) - 1) * qBinomTwo k p + (p : ℚ) ^ (k - 1) - 1)
    else
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) *
        (((p : ℚ) - 1) * (qBinomTwo k p + qBracket (r - 1) ((p : ℚ) ^ (2 - (k : ℤ)))) +
          (p : ℚ) ^ (k - 1))

theorem phi_odd {m : ℕ} (hm : m % 2 = 1) (p r : ℕ) :
    phi m p r =
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) * qBracket (m / 2) ((p : ℚ) ^ 2) := by
  rw [phi]
  simp only [hm, ↓reduceIte]

theorem phi_even_even_ne_two {m p : ℕ} (hm : m % 2 = 0) (hk : (m / 2) % 2 = 0) (hp : p ≠ 2)
    (r : ℕ) :
    phi m p r =
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) * (((p : ℚ) - 1) * qBinomTwo (m / 2) p) := by
  have hm1 : m % 2 ≠ 1 := by omega
  rw [phi]
  simp only [hm1, ↓reduceIte, hk, hp, ne_eq, not_false_eq_true, and_self]

theorem phi_even_even_two_ne_one {m p r : ℕ} (hm : m % 2 = 0) (hk : (m / 2) % 2 = 0)
    (hp : p = 2) (hr : r ≠ 1) :
    phi m p r =
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) *
        (((p : ℚ) - 1) * qBinomTwo (m / 2) p + (p : ℚ) ^ (m / 2 - 1) - 1) := by
  have hm1 : m % 2 ≠ 1 := by omega
  rw [phi]
  simp only [hm1, ↓reduceIte, hk, hp, ne_eq, not_true_eq_false, and_false, hr, not_false_eq_true,
    and_true]

theorem phi_even_otherwise {m p r : ℕ} (hm : m % 2 = 0)
    (h : (m / 2) % 2 = 1 ∨ (p = 2 ∧ r = 1)) :
    phi m p r =
      (p : ℚ) ^ (((r : ℤ) - 1) * ((m : ℤ) - 3)) *
        (((p : ℚ) - 1) *
            (qBinomTwo (m / 2) p + qBracket (r - 1) ((p : ℚ) ^ (2 - ((m / 2 : ℕ) : ℤ)))) +
          (p : ℚ) ^ (m / 2 - 1)) := by
  have hm1 : m % 2 ≠ 1 := by omega
  have hnot1 : ¬ ((m / 2) % 2 = 0 ∧ p ≠ 2) := by
    rintro ⟨hk0, hp2⟩
    rcases h with hk1 | ⟨hp2', _⟩
    · omega
    · exact hp2 hp2'
  have hnot2 : ¬ ((m / 2) % 2 = 0 ∧ p = 2 ∧ r ≠ 1) := by
    rintro ⟨hk0, _, hr1⟩
    rcases h with hk1 | ⟨_, hr1'⟩
    · omega
    · exact hr1 hr1'
  rw [phi]
  simp only [hm1, ↓reduceIte, hnot1, hnot2]

theorem phi_prime_one (m p : ℕ) :
    phi m p 1 =
      if m % 2 = 1 then qBracket (m / 2) ((p : ℚ) ^ 2)
      else if (m / 2) % 2 = 0 ∧ p ≠ 2 then ((p : ℚ) - 1) * qBinomTwo (m / 2) p
      else ((p : ℚ) - 1) * qBinomTwo (m / 2) p + (p : ℚ) ^ (m / 2 - 1) := by
  rw [phi]
  simp only [Nat.cast_one, sub_self, zero_mul, zpow_zero, one_mul, Nat.sub_self, qBracket_zero,
    add_zero, ne_eq, not_true_eq_false, and_false, ↓reduceIte]

theorem phi_two (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) : phi 2 p r = 1 := by
  have hm : (2 : ℕ) % 2 = 0 := rfl
  have hk : (2 / 2 : ℕ) % 2 = 1 := rfl
  rw [phi_even_otherwise hm (Or.inl hk)]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast (by omega : p ≠ 1)
  have hdiv : (2 : ℕ) / 2 = 1 := rfl
  have hexp : (((r : ℤ) - 1) * (((2 : ℕ) : ℤ) - 3)) = -((r - 1 : ℕ) : ℤ) := by omega
  have hq : qBracket (r - 1) ((p : ℚ) ^ (2 - ((1 : ℕ) : ℤ))) =
      ((p : ℚ) ^ (r - 1) - 1) / ((p : ℚ) - 1) := by
    have hpow1 : (p : ℚ) ^ (2 - ((1 : ℕ) : ℤ)) = (p : ℚ) := by
      rw [show (2 : ℤ) - ((1 : ℕ) : ℤ) = 1 by decide, zpow_one]
    rw [hpow1, qBracket_eq_div _ hp1]
  rw [hdiv, qBinomTwo_one, zero_add, hq, hexp]
  have hsub1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hcancel :
      ((p : ℚ) - 1) * (((p : ℚ) ^ (r - 1) - 1) / ((p : ℚ) - 1)) + (p : ℚ) ^ (1 - 1) =
        (p : ℚ) ^ (r - 1) := by
    rw [mul_div_cancel₀ _ hsub1, Nat.sub_self, pow_zero]
    ring
  rw [hcancel, zpow_neg, zpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero (r - 1) hp0)

end QuantumArithmetic

end Frieze

namespace fareyDigraph

private abbrev BaseWalk (R : Type*) [CommRing R] (m : ℕ) :=
  { w : (fareyDigraph R).FinWalk m // w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 }

private abbrev BaseEquivWalkSub (R : Type*) [CommRing R] (m : ℕ) :=
  { w : (fareyDigraph R).FinWalk m //
    w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
      FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) }

private abbrev AxisWalk (F : Type*) [Field F] (m : ℕ) (c : F) (hc : c ≠ 0) :=
  { w : (fareyDigraph F).FinWalk m //
    w 0 = FareyVertex.e1 ∧
      w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) }

private abbrev AxisStartWalk (F : Type*) [Field F] (m : ℕ) (c : F) (hc : c ≠ 0) :=
  { w : (fareyDigraph F).FinWalk m //
    w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
      w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) }

/-! ### Uniform Out-Degree and Base-Start Walk Counting -/

section BaseStartWalks

private lemma fin_zero_succ_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (⟨0, hm⟩ : Fin m).succ = (1 : Fin (m + 1)) := by
  ext
  change 1 = 1 % (m + 1)
  exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma fin_zero_succ (m : ℕ) :
    (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) :=
  fin_zero_succ_eq_one (Nat.succ_pos m)

private lemma fin_one_castSucc {m : ℕ} (hm : 1 ≤ m) :
    (1 : Fin (m + 1)).castSucc = (1 : Fin (m + 2)) := by
  ext
  rw [Fin.val_castSucc]
  change 1 % (m + 1) = 1 % (m + 2)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma fin_one_succ (m : ℕ) :
    (1 : Fin (m + 2)).succ = (2 : Fin (m + 3)) := by
  ext
  change (1 % (m + 2)) + 1 = 2 % (m + 3)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma fin_last_succ (m : ℕ) :
    (Fin.last m).succ = Fin.last (m + 1) := by
  ext; rfl

/-- Out-neighbors of `FareyVertex.e1` in `fareyDigraph R` biject with `R` via the first
coordinate. -/
@[expose] def outNeighborEquivE1 (R : Type*) [CommRing R] :
    { v : FareyVertex R // (fareyDigraph R).Adj FareyVertex.e1 v } ≃ R where
  toFun v := v.1.fst
  invFun x := ⟨FareyVertex.mk x 1 isCoprime_one_right, by simp⟩
  left_inv v := by
    apply Subtype.ext
    ext
    · rfl
    · exact ((adj_e1_iff v.1).mp v.2).symm
  right_inv x := rfl

@[simp, grind =]
theorem outNeighborEquivE1_apply {R : Type*} [CommRing R]
    (v : { v : FareyVertex R // (fareyDigraph R).Adj FareyVertex.e1 v }) :
    outNeighborEquivE1 R v = v.1.fst := rfl

@[simp, grind =]
theorem outNeighborEquivE1_symm_apply {R : Type*} [CommRing R] (x : R) :
    ((outNeighborEquivE1 R).symm x).1 = FareyVertex.mk x 1 isCoprime_one_right := rfl

/-- Out-neighbors of any vertex `u` in `fareyDigraph R` biject with `R` via `SL(2, R)` vertex
transitivity. -/
@[expose] noncomputable def outNeighborEquiv (R : Type*) [CommRing R] (u : FareyVertex R) :
    { v : FareyVertex R // (fareyDigraph R).Adj u v } ≃ R :=
  let A : SL(2, R) := Classical.choose (exists_sl2_smul_eq (R := R) FareyVertex.e1 u)
  have hA : A • (FareyVertex.e1 : FareyVertex R) = u :=
    Classical.choose_spec (exists_sl2_smul_eq (R := R) FareyVertex.e1 u)
  let iso :
      { v : FareyVertex R // (fareyDigraph R).Adj u v } ≃
        { v : FareyVertex R // (fareyDigraph R).Adj FareyVertex.e1 v } :=
    { toFun := fun v ↦ ⟨A⁻¹ • v.1, by
        have h2 := (smul_adj_smul_iff A⁻¹ (A • FareyVertex.e1) v.1).mpr (by rw [hA]; exact v.2)
        rwa [inv_smul_smul] at h2⟩
      invFun := fun w ↦ ⟨A • w.1, by
        have h2 := (smul_adj_smul_iff A FareyVertex.e1 w.1).mpr w.2
        rwa [hA] at h2⟩
      left_inv := fun v ↦ Subtype.ext (smul_inv_smul A v.1)
      right_inv := fun w ↦ Subtype.ext (inv_smul_smul A w.1) }
  iso.trans (outNeighborEquivE1 R)

/-- Every vertex in `fareyDigraph R` over a finite commutative ring `R` has outdegree
`Fintype.card R`. -/
@[simp]
theorem outDegree_eq (R : Type*) [CommRing R] [Fintype R] (u : FareyVertex R) :
    (fareyDigraph R).outDegree u = Fintype.card R := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp).trans (outNeighborEquiv R u))

private def baseStartWalkSuccEquiv {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    BaseWalk R (m + 1) ≃
      Σ u : BaseWalk R m, { v : FareyVertex R // (fareyDigraph R).Adj u.1.last v } where
  toFun w :=
    ⟨⟨w.1.init, w.2.1, by rw [Digraph.FinWalk.init_apply, fin_one_castSucc hm]; exact w.2.2⟩,
      ⟨w.1 (Fin.last (m + 1)), by
        rw [Digraph.FinWalk.last_def, Digraph.FinWalk.init_apply, ← fin_last_succ m]
        exact w.1.adj (Fin.last m)⟩⟩
  invFun p :=
    ⟨p.1.1.snoc p.2.2,
      ⟨by change (p.1.1.snoc p.2.2) (0 : Fin (m + 1)).castSucc = FareyVertex.e1
          rw [Digraph.FinWalk.snoc_castSucc]; exact p.1.2.1,
       by rw [← fin_one_castSucc hm, Digraph.FinWalk.snoc_castSucc]; exact p.1.2.2⟩⟩
  left_inv w := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    refine Fin.lastCases (by rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last])
      (fun j ↦ by rw [Digraph.FinWalk.snoc_castSucc, Digraph.FinWalk.init_apply]) i
  right_inv p := by
    rcases p with ⟨⟨u, hu0, hu1⟩, ⟨v, hv⟩⟩
    have hinit : (u.snoc hv).init = u := by
      apply Digraph.FinWalk.ext; intro j
      rw [Digraph.FinWalk.init_apply, Digraph.FinWalk.snoc_castSucc]
    have hlast : (u.snoc hv).init.last = u.last := congrArg Digraph.FinWalk.last hinit
    apply Sigma.ext (Subtype.ext hinit)
      ((Subtype.heq_iff_coe_eq (fun z ↦ by rw [hlast])).mpr (Digraph.FinWalk.snoc_last u hv))

private lemma natCard_baseStartWalk_one (F : Type*) [Field F] :
    Nat.card (BaseWalk F 1) = 1 := by
  have : Subsingleton (BaseWalk F 1) := by
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    apply Subtype.ext
    apply Digraph.FinWalk.ext
    intro i
    fin_cases i
    · exact w₁.2.1.trans w₂.2.1.symm
    · exact w₁.2.2.trans w₂.2.2.symm
  have : Nonempty (BaseWalk F 1) :=
    ⟨⟨⟨fun i ↦ if i = 0 then FareyVertex.e1 else FareyVertex.e2, fun i ↦ by
        fin_cases i
        exact e1_adj_e2⟩,
      ⟨rfl, by simp [show (1 : Fin 2) ≠ 0 by decide]⟩⟩⟩
  exact Nat.card_unique

/-- `Nat.card` form of `card_baseStartWalk`. -/
theorem natCard_baseStartWalk (F : Type*) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m) :
    Nat.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 } =
      (Fintype.card F) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [natCard_baseStartWalk_one F, Nat.sub_self, pow_zero]
  | succ m hm ih =>
    have e1 := baseStartWalkSuccEquiv (R := F) hm
    have e2 :
        (Σ u : BaseWalk F m, { v : FareyVertex F // (fareyDigraph F).Adj u.1.last v }) ≃
          BaseWalk F m × F :=
      Equiv.sigmaEquivProdOfEquiv (fun u ↦ outNeighborEquiv F u.1.last)
    rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_eq_fintype_card (α := F), ih,
      Nat.add_sub_cancel]
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [← pow_succ, hsub]

/-- Over any finite field `F`, the number of length-`m` walks (`1 ≤ m`) in `fareyDigraph F`
starting with `e1 → e2` equals `(Fintype.card F) ^ (m - 1)`. -/
theorem card_baseStartWalk (F : Type*) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m)
    [Fintype { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 }] :
    Fintype.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 } =
      (Fintype.card F) ^ (m - 1) := by
  rw [Fintype.card_eq_nat_card (α := { w : (fareyDigraph F).FinWalk m //
      w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 })]
  exact natCard_baseStartWalk F m hm

end BaseStartWalks

/-! ### Orbit-Returning Base-Start Walks -/

section EquivWalks

private lemma equivVertex_e1_iff_snd_zero {R : Type*} [CommRing R] (v : FareyVertex R) :
    FareyVertex.EquivVertex FareyVertex.e1 v ↔ v.snd = 0 := by
  rw [FareyVertex.equivVertex_e1_iff]
  exact ⟨And.left, fun h ↦ ⟨h, isCoprime_zero_right.mp (h ▸ v.coprime)⟩⟩

private def baseEquivWalkSuccEquiv {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    BaseEquivWalkSub F (m + 1) ≃
      { u : (fareyDigraph F).FinWalk m //
        u 0 = FareyVertex.e1 ∧ u 1 = FareyVertex.e2 ∧
        ¬ FareyVertex.EquivVertex FareyVertex.e1 (u (Fin.last m)) } where
  toFun w :=
    ⟨w.1.init, w.2.1,
      by rw [Digraph.FinWalk.init_apply, fin_one_castSucc hm]; exact w.2.2.1,
      fun heq ↦ by
        have hsnd1 : (w.1.init (Fin.last m)).snd = 0 := (equivVertex_e1_iff_snd_zero _).mp heq
        have hsnd2 : (w.1 (Fin.last (m + 1))).snd = 0 := (equivVertex_e1_iff_snd_zero _).mp w.2.2.2
        have hadj := w.1.adj (Fin.last m)
        rw [fareyDigraph_adj, fin_last_succ m] at hadj
        rw [Digraph.FinWalk.init_apply] at hsnd1
        rw [hsnd1, hsnd2, mul_zero, zero_mul, sub_self] at hadj
        exact zero_ne_one hadj⟩
  invFun u :=
    let b : F := (u.1 (Fin.last m)).snd
    have hb : b ≠ 0 := fun h ↦ u.2.2.2 ((equivVertex_e1_iff_snd_zero _).mpr h)
    let v : FareyVertex F :=
      FareyVertex.mk (-b⁻¹) 0 (isCoprime_zero_right.mpr (neg_ne_zero.mpr (inv_ne_zero hb)).isUnit)
    have hadj : (fareyDigraph F).Adj u.1.last v := by
      rw [fareyDigraph_adj, Digraph.FinWalk.last_def]
      change (u.1 (Fin.last m)).fst * 0 - b * (-b⁻¹) = 1
      rw [mul_zero, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ hb]
    ⟨u.1.snoc hadj,
      by change (u.1.snoc hadj) (0 : Fin (m + 1)).castSucc = FareyVertex.e1
         rw [Digraph.FinWalk.snoc_castSucc]; exact u.2.1,
      by rw [← fin_one_castSucc hm, Digraph.FinWalk.snoc_castSucc]; exact u.2.2.1,
      by rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last,
          equivVertex_e1_iff_snd_zero]⟩
  left_inv w := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last]
      set b : F := (w.1.init (Fin.last m)).snd
      have hsnd2 : (w.1 (Fin.last (m + 1))).snd = 0 := (equivVertex_e1_iff_snd_zero _).mp w.2.2.2
      have hadj := w.1.adj (Fin.last m)
      rw [fareyDigraph_adj, fin_last_succ m] at hadj
      change (w.1 (Fin.last m).castSucc).fst * (w.1 (Fin.last (m + 1))).snd -
          b * (w.1 (Fin.last (m + 1))).fst = 1 at hadj
      rw [hsnd2, mul_zero, zero_sub] at hadj
      have hfst : (w.1 (Fin.last (m + 1))).fst = -b⁻¹ := by
        have hneg : -(w.1 (Fin.last (m + 1))).fst = b⁻¹ :=
          eq_inv_of_mul_eq_one_right (by linear_combination hadj)
        linear_combination -hneg
      ext <;> [exact hfst.symm; exact hsnd2.symm]
    · rw [Digraph.FinWalk.snoc_castSucc, Digraph.FinWalk.init_apply]
  right_inv u := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro j
    rw [Digraph.FinWalk.init_apply, Digraph.FinWalk.snoc_castSucc]

private noncomputable def subtypeSplitSumEquiv {α : Type*} (A B C : α → Prop) :
    { x : α // A x ∧ B x ∧ C x } ⊕ { x : α // A x ∧ B x ∧ ¬ C x } ≃
      { x : α // A x ∧ B x } where
  toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩)
  invFun x := by
    classical
    exact if h : C x.1 then Sum.inl ⟨x.1, x.2.1, x.2.2, h⟩ else Sum.inr ⟨x.1, x.2.1, x.2.2, h⟩
  left_inv x := by classical (rcases x with ⟨_, _, _, hxC⟩ | ⟨_, _, _, hxnC⟩ <;> simp [*])
  right_inv x := by classical dsimp only; split_ifs <;> rfl

/-- `Nat.card` form of `card_baseEquivWalk_field_eq`. -/
theorem natCard_baseEquivWalk_field_eq (F : Type*) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m) :
    ((Fintype.card F : ℚ) + 1) *
        (Nat.card { w : (fareyDigraph F).FinWalk m //
            w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
            FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) } : ℚ) =
      (Fintype.card F : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hempty : IsEmpty (BaseEquivWalkSub F 1) := ⟨fun ⟨w, _, hw1, hlast⟩ ↦ by
      have hsnd : (w (Fin.last 1)).snd = 0 := (equivVertex_e1_iff_snd_zero _).mp hlast
      have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hlast1, hw1, FareyVertex.e2_snd] at hsnd; exact one_ne_zero hsnd⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; simp
  | succ m hm ih =>
    have e := baseEquivWalkSuccEquiv (F := F) hm
    have eSplit := subtypeSplitSumEquiv
      (fun u : (fareyDigraph F).FinWalk m ↦ u 0 = FareyVertex.e1)
      (fun u : (fareyDigraph F).FinWalk m ↦ u 1 = FareyVertex.e2)
      (fun u : (fareyDigraph F).FinWalk m ↦ FareyVertex.EquivVertex FareyVertex.e1 (u (Fin.last m)))
    have hsum : Nat.card (BaseEquivWalkSub F m) + Nat.card (BaseEquivWalkSub F (m + 1)) =
        (Fintype.card F) ^ (m - 1) := by
      have hc := Nat.card_congr eSplit
      rwa [Nat.card_sum, ← Nat.card_congr e, natCard_baseStartWalk F m hm] at hc
    have hsumQ : (Nat.card (BaseEquivWalkSub F m) : ℚ) +
        (Nat.card (BaseEquivWalkSub F (m + 1)) : ℚ) = (Fintype.card F : ℚ) ^ (m - 1) := by
      exact_mod_cast hsum
    have hpowF : (Fintype.card F : ℚ) ^ m =
        (Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [Nat.add_sub_cancel, hpowF, pow_succ (-1 : ℚ) m]
    linear_combination ((Fintype.card F : ℚ) + 1) * hsumQ - ih

/-- Over any finite field `F`, the count `b_m` of length-`m` walks (`1 ≤ m`) in `fareyDigraph F`
starting with `e1 → e2` and ending in the projective orbit of `e1` satisfies
`(|F| + 1) * b_m = |F| ^ (m - 1) + (-1) ^ m`. -/
theorem card_baseEquivWalk_field_eq (F : Type*) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m)
    [Fintype { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) }] :
    ((Fintype.card F : ℚ) + 1) *
        (Fintype.card { w : (fareyDigraph F).FinWalk m //
            w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
            FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) } : ℚ) =
      (Fintype.card F : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m := by
  rw [Fintype.card_eq_nat_card (α := { w : (fareyDigraph F).FinWalk m //
      w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
      FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) })]
  exact natCard_baseEquivWalk_field_eq F m hm

/-- `Nat.card` form of `card_baseEquivWalk_zmod_prime`. -/
theorem natCard_baseEquivWalk_zmod_prime (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 1 ≤ m) :
    (Nat.card { w : (fareyDigraph (ZMod p)).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) } : ℚ) =
      ((p : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m) / ((p : ℚ) + 1) := by
  have h := natCard_baseEquivWalk_field_eq (ZMod p) m hm
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hp1, mul_comm]; simpa [ZMod.card p] using h

/-- Prime-field specialization of `card_baseEquivWalk_field_eq` over `ZMod p`. -/
theorem card_baseEquivWalk_zmod_prime (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
    [Fintype { w : (fareyDigraph (ZMod p)).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) }] :
    (Fintype.card { w : (fareyDigraph (ZMod p)).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) } : ℚ) =
      ((p : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m) / ((p : ℚ) + 1) := by
  rw [Fintype.card_eq_nat_card (α := { w : (fareyDigraph (ZMod p)).FinWalk m //
      w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
      FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) })]
  exact natCard_baseEquivWalk_zmod_prime p m hm

end EquivWalks

/-! ### Semiclosed Walks and Finite-Field Enumeration -/

section SemiclosedWalks

private def unipotentSL2 (R : Type*) [CommRing R] (t : R) : SL(2, R) :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two]⟩

@[simp]
private lemma unipotentSL2_apply (R : Type*) [CommRing R] (t : R) :
    (unipotentSL2 R t : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, t], ![0, 1]] := rfl

private lemma unipotentSL2_mul (R : Type*) [CommRing R] (t s : R) :
    unipotentSL2 R t * unipotentSL2 R s = unipotentSL2 R (t + s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma unipotentSL2_zero (R : Type*) [CommRing R] :
    unipotentSL2 R 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma unipotentSL2_smul_e1 (R : Type*) [CommRing R] (t : R) :
    unipotentSL2 R t • (FareyVertex.e1 : FareyVertex R) = FareyVertex.e1 := by
  ext <;> simp

private lemma unipotentSL2_smul_axis (R : Type*) [CommRing R] (t c : R) (hc : IsCoprime c 0) :
    unipotentSL2 R t • FareyVertex.mk c 0 hc = FareyVertex.mk c 0 hc := by
  ext <;> simp

private def walkToAxisEquiv {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m)
    (c : R) (hc : IsCoprime c 0) :
    { w : (fareyDigraph R).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w (Fin.last m) = FareyVertex.mk c 0 hc } ≃
      R × { w : (fareyDigraph R).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        w (Fin.last m) = FareyVertex.mk c 0 hc } where
  toFun w :=
    ((w.1 1).fst,
      ⟨smulFinWalk (unipotentSL2 R (-(w.1 1).fst)) w.1,
        ⟨by simp [w.2.1, unipotentSL2_smul_e1],
         by
          have hadj0 := w.1.adj ⟨0, hm⟩
          have hw0 : w.1 (⟨0, hm⟩ : Fin m).castSucc = FareyVertex.e1 := w.2.1
          have hw1 : w.1 (⟨0, hm⟩ : Fin m).succ = w.1 1 :=
            congrArg w.1 (fin_zero_succ_eq_one hm)
          rw [hw0, hw1] at hadj0
          have hsnd1 : (w.1 1).snd = 1 := (adj_e1_iff _).mp hadj0
          ext <;> simp [hsnd1],
         by simp [w.2.2, unipotentSL2_smul_axis]⟩⟩)
  invFun p :=
    ⟨smulFinWalk (unipotentSL2 R p.1) p.2.1,
      ⟨by simp [p.2.2.1, unipotentSL2_smul_e1],
       by simp [p.2.2.2.2, unipotentSL2_smul_axis]⟩⟩
  left_inv w := by
    apply Subtype.ext; dsimp only
    rw [← smulFinWalk_mul, unipotentSL2_mul, add_neg_cancel, unipotentSL2_zero, smulFinWalk_one]
  right_inv p := by
    rcases p with ⟨t, ⟨w, hw0, hw1, hwm⟩⟩
    have ht : (smulFinWalk (unipotentSL2 R t) w 1).fst = t := by simp [hw1]
    apply Prod.ext ht; apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    change (smulFinWalk (unipotentSL2 R (-(smulFinWalk (unipotentSL2 R t) w 1).fst))
      (smulFinWalk (unipotentSL2 R t) w)) i = w i
    rw [ht, ← smulFinWalk_mul, unipotentSL2_mul, neg_add_cancel, unipotentSL2_zero, smulFinWalk_one]

private theorem natCard_axisWalk_eq_mul (F : Type*) [Field F] [Fintype F]
    (m : ℕ) (hm : 1 ≤ m) {c : F} (hc : c ≠ 0) :
    Nat.card (AxisWalk F m c hc) = Fintype.card F * Nat.card (AxisStartWalk F m c hc) := by
  rw [Nat.card_congr (walkToAxisEquiv m hm c (isCoprime_zero_right.mpr hc.isUnit)),
    Nat.card_prod, Nat.card_eq_fintype_card (α := F)]

/-- Over a finite field `F`, the count of walks from `e1` to `(c, 0)` equals `|F|` times the
count of walks from `e1` through `e2` to `(c, 0)` whenever `1 ≤ m`. -/
theorem card_axisWalk_eq_mul_card_axisStartWalk (F : Type*) [Field F] [Fintype F]
    (m : ℕ) (hm : 1 ≤ m) {c : F} (hc : c ≠ 0)
    [Fintype { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧
        w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) }]
    [Fintype { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) }] :
    Fintype.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧
        w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) } =
      Fintype.card F * Fintype.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) } := by
  rw [Fintype.card_eq_nat_card (α := AxisWalk F m c hc),
    Fintype.card_eq_nat_card (α := AxisStartWalk F m c hc)]
  exact natCard_axisWalk_eq_mul F m hm hc

private def axisVertexFlip {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (v : FareyVertex F) : FareyVertex F :=
  FareyVertex.mk (c⁻¹ * v.fst) (-c * v.snd) <| by
    obtain ⟨a, b, hab⟩ := v.coprime
    refine ⟨a * c, -b * c⁻¹, ?_⟩
    calc
      (a * c) * (c⁻¹ * v.fst) + (-b * c⁻¹) * (-c * v.snd)
          = a * (c * c⁻¹) * v.fst + b * (c⁻¹ * c) * v.snd := by ring
      _ = a * v.fst + b * v.snd := by simp [hc]
      _ = 1 := hab

@[simp]
private lemma axisVertexFlip_fst {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (v : FareyVertex F) : (axisVertexFlip hc v).fst = c⁻¹ * v.fst := rfl

@[simp]
private lemma axisVertexFlip_snd {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (v : FareyVertex F) : (axisVertexFlip hc v).snd = -c * v.snd := rfl

private lemma axisVertexFlip_adj {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (u v : FareyVertex F) :
    (fareyDigraph F).Adj (axisVertexFlip hc u) (axisVertexFlip hc v) ↔
      (fareyDigraph F).Adj v u := by
  rw [fareyDigraph_adj, fareyDigraph_adj, axisVertexFlip_fst, axisVertexFlip_snd,
    axisVertexFlip_fst, axisVertexFlip_snd]
  have hid :
      (c⁻¹ * u.fst) * (-c * v.snd) - (-c * u.snd) * (c⁻¹ * v.fst) =
        (c * c⁻¹) * (v.fst * u.snd - v.snd * u.fst) := by ring
  rw [hid, mul_inv_cancel₀ hc, one_mul]

private def axisWalkFlipRev {F : Type*} [Field F] {m : ℕ} {c : F} (hc : c ≠ 0)
    (w : (fareyDigraph F).FinWalk m) : (fareyDigraph F).FinWalk m where
  toFun i := axisVertexFlip hc (w (Fin.rev i))
  adj' i := by
    rw [axisVertexFlip_adj, Fin.rev_castSucc, Fin.rev_succ]
    exact w.adj' (Fin.rev i)

private def axisWalkInvEquiv {F : Type*} [Field F] (m : ℕ) {c : F} (hc : c ≠ 0) :
    AxisWalk F m c hc ≃ AxisWalk F m c⁻¹ (inv_ne_zero hc) where
  toFun w :=
    ⟨axisWalkFlipRev hc w.1,
      ⟨by change axisVertexFlip hc (w.1 (Fin.rev 0)) = FareyVertex.e1
          rw [Fin.rev_zero, w.2.2]; ext <;> simp [hc],
       by change axisVertexFlip hc (w.1 (Fin.rev (Fin.last m))) = _
          rw [Fin.rev_last, w.2.1]; ext <;> simp⟩⟩
  invFun w :=
    ⟨axisWalkFlipRev (inv_ne_zero hc) w.1,
      ⟨by change axisVertexFlip (inv_ne_zero hc) (w.1 (Fin.rev 0)) = FareyVertex.e1
          rw [Fin.rev_zero, w.2.2]; ext <;> simp [hc],
       by change axisVertexFlip (inv_ne_zero hc) (w.1 (Fin.rev (Fin.last m))) = _
          rw [Fin.rev_last, w.2.1]; ext <;> simp⟩⟩
  left_inv w := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    change axisVertexFlip (inv_ne_zero hc) (axisVertexFlip hc (w.1 (Fin.rev (Fin.rev i)))) = w.1 i
    rw [Fin.rev_rev]; ext <;> simp [hc]
  right_inv w := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    change axisVertexFlip hc (axisVertexFlip (inv_ne_zero hc) (w.1 (Fin.rev (Fin.rev i)))) = w.1 i
    rw [Fin.rev_rev]; ext <;> simp [hc]

/-- Reflection symmetry `A'_m(c) = A'_m(c⁻¹)` for walks from `e1 → e2` to `(c, 0)`. -/
theorem natCard_axisStartWalk_inv (F : Type*) [Field F] [Finite F]
    (m : ℕ) (hm : 1 ≤ m) {c : F} (hc : c ≠ 0) :
    Nat.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        w (Fin.last m) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) } =
      Nat.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        w (Fin.last m) =
          FareyVertex.mk c⁻¹ 0 (isCoprime_zero_right.mpr (inv_ne_zero hc).isUnit) } := by
  have : Fintype F := Fintype.ofFinite F
  have h1 := natCard_axisWalk_eq_mul F m hm hc
  have h2 := natCard_axisWalk_eq_mul F m hm (inv_ne_zero hc)
  have heq : Nat.card (AxisWalk F m c hc) = Nat.card (AxisWalk F m c⁻¹ (inv_ne_zero hc)) :=
    Nat.card_congr (axisWalkInvEquiv m hc)
  rw [h1, h2] at heq
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos heq

private def stepShiftSL2 (R : Type*) [CommRing R] (y : R) : SL(2, R) :=
  ⟨Matrix.of ![![y, 1], ![-1, 0]], by simp [Matrix.det_fin_two]⟩

@[simp]
private lemma stepShiftSL2_apply (R : Type*) [CommRing R] (y : R) :
    (stepShiftSL2 R y : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![y, 1], ![-1, 0]] := rfl

private lemma stepShiftSL2_smul_e2 (R : Type*) [CommRing R] (y : R) :
    stepShiftSL2 R y • (FareyVertex.e2 : FareyVertex R) = FareyVertex.e1 := by
  ext <;> simp

private lemma stepShiftSL2_inv_smul_e1 (R : Type*) [CommRing R] (y : R) :
    (stepShiftSL2 R y)⁻¹ • (FareyVertex.e1 : FareyVertex R) = FareyVertex.e2 := by
  rw [← stepShiftSL2_smul_e2 R y, inv_smul_smul]

private lemma stepShiftSL2_smul_neg_one (R : Type*) [CommRing R] (v : FareyVertex R)
    (hv : v.fst = -1) : stepShiftSL2 R v.snd • v = FareyVertex.e2 := by
  ext <;> simp [hv]

private lemma stepShiftSL2_inv_smul_e2 (R : Type*) [CommRing R] (y : R) :
    (stepShiftSL2 R y)⁻¹ • (FareyVertex.e2 : FareyVertex R) =
      FareyVertex.mk (-1) y (isCoprime_one_right.neg_right.symm) := by
  have hs : stepShiftSL2 R y •
      FareyVertex.mk (-1) y (isCoprime_one_right.neg_right.symm) = FareyVertex.e2 :=
    stepShiftSL2_smul_neg_one R
      (FareyVertex.mk (-1) y (isCoprime_one_right.neg_right.symm)) rfl
  rw [← hs, inv_smul_smul]

private lemma stepShiftSL2_smul_axis (R : Type*) [CommRing R] (y c : R) (hc : IsCoprime c 0) :
    (stepShiftSL2 R y • FareyVertex.mk c 0 hc).fst = c * y ∧
      (stepShiftSL2 R y • FareyVertex.mk c 0 hc).snd = -c := by
  constructor <;> simp [mul_comm]

private def walkShiftSuccEquiv {F : Type*} [Field F] (m : ℕ) {c : F} (hc : c ≠ 0) :
    AxisStartWalk F (m + 2) c hc ≃
      { u : (fareyDigraph F).FinWalk (m + 1) //
        u 0 = FareyVertex.e1 ∧ u 1 = FareyVertex.e2 ∧ (u (Fin.last (m + 1))).snd = -c } where
  toFun w :=
    let y : F := (w.1 2).snd
    let A : SL(2, F) := stepShiftSL2 F y
    have hw2fst : (w.1 2).fst = -1 := by
      have hadj := w.1.adj 1
      have hw1 : w.1 (1 : Fin (m + 2)).castSucc = FareyVertex.e2 := by
        rw [fin_one_castSucc (by omega : 1 ≤ m + 1)]; exact w.2.2.1
      have hw2 : w.1 (1 : Fin (m + 2)).succ = w.1 2 := congrArg w.1 (fin_one_succ m)
      rw [hw1, hw2] at hadj
      exact (adj_e2_iff _).mp hadj
    ⟨⟨fun i ↦ A • w.1 i.succ, fun i ↦ by
        rw [smul_adj_smul_iff, Fin.succ_castSucc]; exact w.1.adj i.succ⟩,
      ⟨by change A • w.1 (0 : Fin (m + 2)).succ = FareyVertex.e1
          rw [fin_zero_succ, w.2.2.1, stepShiftSL2_smul_e2],
       by change A • w.1 (1 : Fin (m + 2)).succ = FareyVertex.e2
          rw [fin_one_succ m]; exact stepShiftSL2_smul_neg_one F (w.1 2) hw2fst,
       by change (A • w.1 (Fin.last (m + 1)).succ).snd = -c
          rw [fin_last_succ (m + 1), w.2.2.2]; exact (stepShiftSL2_smul_axis F y c _).2⟩⟩
  invFun u :=
    let y : F := c⁻¹ * (u.1 (Fin.last (m + 1))).fst
    let A : SL(2, F) := stepShiftSL2 F y
    let f : Fin (m + 3) → FareyVertex F := Fin.cons FareyVertex.e1 (fun j ↦ A⁻¹ • u.1 j)
    ⟨⟨f, fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · change (fareyDigraph F).Adj (f 0) (f (0 : Fin (m + 2)).succ)
          simp only [f, Fin.cons_zero, Fin.cons_succ]
          rw [u.2.1, stepShiftSL2_inv_smul_e1]; exact e1_adj_e2
        · change (fareyDigraph F).Adj (f (j.castSucc : Fin (m + 2)).succ) (f (j.succ).succ)
          simp only [f, Fin.cons_succ, smul_adj_smul_iff]; exact u.1.adj j⟩,
      ⟨rfl,
       by change f (1 : Fin (m + 3)) = FareyVertex.e2
          rw [← fin_zero_succ (m + 1)]; simp only [f, Fin.cons_succ]
          rw [u.2.1, stepShiftSL2_inv_smul_e1],
       by change f (Fin.last (m + 2)) = _
          rw [← fin_last_succ (m + 1)]; simp only [f, Fin.cons_succ]
          have hu : u.1 (Fin.last (m + 1)) =
              A • FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) := by
            ext
            · simp only [A, y, FareyVertex.sl2_smul_fst, stepShiftSL2_apply, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
              rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]
            · simp [A, u.2.2.2]
          rw [hu, inv_smul_smul]⟩⟩
  left_inv w := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact w.2.1.symm
    · change (stepShiftSL2 F (c⁻¹ * (stepShiftSL2 F (w.1 2).snd •
        w.1 (Fin.last (m + 1)).succ).fst))⁻¹ •
          (stepShiftSL2 F (w.1 2).snd • w.1 j.succ) = w.1 j.succ
      have hy : c⁻¹ * (stepShiftSL2 F (w.1 2).snd • w.1 (Fin.last (m + 1)).succ).fst =
          (w.1 2).snd := by
        rw [fin_last_succ (m + 1), w.2.2.2]
        have hf := (stepShiftSL2_smul_axis F (w.1 2).snd c
          (isCoprime_zero_right.mpr hc.isUnit)).1
        rw [hf, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [hy, inv_smul_smul]
  right_inv u := by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    let y : F := c⁻¹ * (u.1 (Fin.last (m + 1))).fst
    let f : Fin (m + 3) → FareyVertex F :=
      Fin.cons FareyVertex.e1 (fun j ↦ (stepShiftSL2 F y)⁻¹ • u.1 j)
    change stepShiftSL2 F (f 2).snd • f i.succ = u.1 i
    have hw2 : (f 2).snd = y := by
      rw [← fin_one_succ m]; simp only [f, Fin.cons_succ, u.2.2.1, stepShiftSL2_inv_smul_e2]
    rw [hw2]; simp only [f, Fin.cons_succ, smul_inv_smul]

private lemma sliceEndSnd_adj_inl {F : Type*} [Field F] {m : ℕ} {d : F} (hd : d ≠ 0)
    (x : F) (u₀ : AxisStartWalk F m d⁻¹ (inv_ne_zero hd)) :
    (fareyDigraph F).Adj u₀.1.last (FareyVertex.mk x d ⟨0, d⁻¹, by simp [hd]⟩) := by
  rw [fareyDigraph_adj, Digraph.FinWalk.last_def, u₀.2.2.2]
  change d⁻¹ * d - 0 * x = 1
  rw [zero_mul, sub_zero, inv_mul_cancel₀ hd]

private lemma sliceEndSnd_adj_inr {F : Type*} [Field F] {m : ℕ} {d : F} (hd : d ≠ 0)
    (u₀ : { u₀ : (fareyDigraph F).FinWalk m //
      u₀ 0 = FareyVertex.e1 ∧ u₀ 1 = FareyVertex.e2 ∧
      ¬ FareyVertex.EquivVertex FareyVertex.e1 (u₀ (Fin.last m)) }) :
    (fareyDigraph F).Adj u₀.1.last
      (FareyVertex.mk ((u₀.1 (Fin.last m)).snd⁻¹ * ((u₀.1 (Fin.last m)).fst * d - 1)) d
        ⟨0, d⁻¹, by simp [hd]⟩) := by
  have hz : (u₀.1 (Fin.last m)).snd ≠ 0 := fun h ↦ u₀.2.2.2 ((equivVertex_e1_iff_snd_zero _).mpr h)
  rw [fareyDigraph_adj, Digraph.FinWalk.last_def]
  change (u₀.1 (Fin.last m)).fst * d -
      (u₀.1 (Fin.last m)).snd *
        ((u₀.1 (Fin.last m)).snd⁻¹ * ((u₀.1 (Fin.last m)).fst * d - 1)) = 1
  rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]; ring

private noncomputable def sliceEndSndEquiv {F : Type*} [Field F] (m : ℕ) (hm : 1 ≤ m) {d : F}
    (hd : d ≠ 0) :
    { u : (fareyDigraph F).FinWalk (m + 1) //
        u 0 = FareyVertex.e1 ∧ u 1 = FareyVertex.e2 ∧ (u (Fin.last (m + 1))).snd = d } ≃
      (AxisStartWalk F m d⁻¹ (inv_ne_zero hd) × F) ⊕
        { u₀ : (fareyDigraph F).FinWalk m //
          u₀ 0 = FareyVertex.e1 ∧ u₀ 1 = FareyVertex.e2 ∧
          ¬ FareyVertex.EquivVertex FareyVertex.e1 (u₀ (Fin.last m)) } where
  toFun u := by
    classical
    exact if h0 : (u.1 (Fin.last m).castSucc).snd = 0 then
      Sum.inl
        (⟨u.1.init, u.2.1,
            by rw [Digraph.FinWalk.init_apply, fin_one_castSucc hm]; exact u.2.2.1,
            by
              have hadj := u.1.adj (Fin.last m)
              rw [fareyDigraph_adj, fin_last_succ m, u.2.2.2, h0, zero_mul, sub_zero] at hadj
              ext <;> [exact eq_inv_of_mul_eq_one_left hadj; exact h0]⟩,
          (u.1 (Fin.last (m + 1))).fst)
    else
      Sum.inr
        ⟨u.1.init, u.2.1,
          by rw [Digraph.FinWalk.init_apply, fin_one_castSucc hm]; exact u.2.2.1,
          fun heq ↦ h0 ((equivVertex_e1_iff_snd_zero _).mp heq)⟩
  invFun p :=
    match p with
    | Sum.inl (u₀, x) =>
      ⟨u₀.1.snoc (sliceEndSnd_adj_inl hd x u₀),
        ⟨by change (u₀.1.snoc _) (0 : Fin (m + 1)).castSucc = FareyVertex.e1
            rw [Digraph.FinWalk.snoc_castSucc]; exact u₀.2.1,
         by rw [← fin_one_castSucc hm, Digraph.FinWalk.snoc_castSucc]; exact u₀.2.2.1,
         by rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last]⟩⟩
    | Sum.inr u₀ =>
      ⟨u₀.1.snoc (sliceEndSnd_adj_inr hd u₀),
        ⟨by change (u₀.1.snoc _) (0 : Fin (m + 1)).castSucc = FareyVertex.e1
            rw [Digraph.FinWalk.snoc_castSucc]; exact u₀.2.1,
         by rw [← fin_one_castSucc hm, Digraph.FinWalk.snoc_castSucc]; exact u₀.2.2.1,
         by rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last]⟩⟩
  left_inv u := by
    classical
    dsimp only; split_ifs with h0
    · apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last]
        ext <;> [rfl; exact u.2.2.2.symm]
      · rw [Digraph.FinWalk.snoc_castSucc, Digraph.FinWalk.init_apply]
    · apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [← Digraph.FinWalk.last_def, Digraph.FinWalk.snoc_last]
        have hadj := u.1.adj (Fin.last m)
        rw [fareyDigraph_adj, fin_last_succ m, u.2.2.2] at hadj
        have hfst : (u.1 (Fin.last (m + 1))).fst =
            (u.1 (Fin.last m).castSucc).snd⁻¹ *
              ((u.1 (Fin.last m).castSucc).fst * d - 1) := by
          have hm1 : (u.1 (Fin.last m).castSucc).snd * (u.1 (Fin.last (m + 1))).fst =
              (u.1 (Fin.last m).castSucc).fst * d - 1 := by linear_combination -hadj
          have hm2 := congrArg ((u.1 (Fin.last m).castSucc).snd⁻¹ * ·) hm1
          rwa [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at hm2
        ext <;> [exact hfst.symm; exact u.2.2.2.symm]
      · rw [Digraph.FinWalk.snoc_castSucc, Digraph.FinWalk.init_apply]
  right_inv p := by
    classical
    rcases p with ⟨u₀, x⟩ | u₀
    · have hsnd : ((u₀.1.snoc (sliceEndSnd_adj_inl hd x u₀)) (Fin.last m).castSucc).snd = 0 := by
        rw [Digraph.FinWalk.snoc_castSucc, u₀.2.2.2]
      dsimp only; simp only [hsnd, ↓reduceDIte]; apply congrArg Sum.inl; apply Prod.ext
      · apply Subtype.ext; apply Digraph.FinWalk.ext; intro j
        rw [Digraph.FinWalk.init_apply, Digraph.FinWalk.snoc_castSucc]
      · change ((u₀.1.snoc (sliceEndSnd_adj_inl hd x u₀)).last).fst = x
        rw [Digraph.FinWalk.snoc_last]
    · have hsnd : ((u₀.1.snoc (sliceEndSnd_adj_inr hd u₀)) (Fin.last m).castSucc).snd ≠ 0 := by
        rw [Digraph.FinWalk.snoc_castSucc]
        exact fun h ↦ u₀.2.2.2 ((equivVertex_e1_iff_snd_zero _).mpr h)
      dsimp only; simp only [hsnd, ↓reduceDIte]; apply congrArg Sum.inr
      apply Subtype.ext; apply Digraph.FinWalk.ext; intro j
      rw [Digraph.FinWalk.init_apply, Digraph.FinWalk.snoc_castSucc]

/-- Two-step recurrence `A'_{m+2}(c) = |F| * A'_m(-c) + |X_{m+1}(F)|` for `1 ≤ m` and `c ≠ 0`. -/
theorem natCard_axisStartWalk_add_two (F : Type*) [Field F] [Fintype F]
    (m : ℕ) (hm : 1 ≤ m) {c : F} (hc : c ≠ 0) :
    Nat.card { w : (fareyDigraph F).FinWalk (m + 2) //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        w (Fin.last (m + 2)) = FareyVertex.mk c 0 (isCoprime_zero_right.mpr hc.isUnit) } =
      Fintype.card F *
          Nat.card { w : (fareyDigraph F).FinWalk m //
            w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
            w (Fin.last m) =
              FareyVertex.mk (-c) 0 (isCoprime_zero_right.mpr (neg_ne_zero.mpr hc).isUnit) } +
        Nat.card { w : (fareyDigraph F).FinWalk (m + 1) //
          w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
          FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last (m + 1))) } := by
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  have e1 := walkShiftSuccEquiv (F := F) m hc
  have e2 := sliceEndSndEquiv (F := F) m hm hnc
  have e3 := (baseEquivWalkSuccEquiv (F := F) hm).symm
  rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := F), mul_comm _ (Fintype.card F),
    natCard_axisStartWalk_inv F m hm hnc, Nat.card_congr e3]

private theorem natCard_axisStartWalk_one_eq_zero (F : Type*) [Field F]
    {c : F} (hc : c ≠ 0) :
    Nat.card (AxisStartWalk F 1 c hc) = 0 := by
  have hempty : IsEmpty (AxisStartWalk F 1 c hc) := by
    refine ⟨fun ⟨w, _, hw1, hlast⟩ ↦ ?_⟩
    have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast1, hw1] at hlast
    exact one_ne_zero (congrArg FareyVertex.snd hlast)
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private theorem natCard_axisStartWalk_two_neg_one (F : Type*) [Field F] :
    Nat.card (AxisStartWalk F 2 (-1) (neg_ne_zero.mpr one_ne_zero)) = 1 := by
  have : Subsingleton (AxisStartWalk F 2 (-1) (neg_ne_zero.mpr one_ne_zero)) := ⟨fun w₁ w₂ ↦ by
    apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
    fin_cases i <;> [exact w₁.2.1.trans w₂.2.1.symm; exact w₁.2.2.1.trans w₂.2.2.1.symm;
      exact w₁.2.2.2.trans w₂.2.2.2.symm]⟩
  have : Nonempty (AxisStartWalk F 2 (-1) (neg_ne_zero.mpr one_ne_zero)) :=
    ⟨⟨⟨![FareyVertex.e1, FareyVertex.e2,
        FareyVertex.mk (-1) 0 (isCoprime_zero_right.mpr (neg_ne_zero.mpr one_ne_zero).isUnit)],
      fun i ↦ by fin_cases i <;> simp [fareyDigraph_adj]⟩, ⟨rfl, rfl, rfl⟩⟩⟩
  exact Nat.card_unique

private theorem natCard_axisStartWalk_two_one (F : Type*) [Field F] [DecidableEq F] :
    Nat.card (AxisStartWalk F 2 1 one_ne_zero) = if (2 : F) = 0 then 1 else 0 := by
  by_cases h2 : (2 : F) = 0
  · simp only [h2, ↓reduceIte]
    have hneg : (-1 : F) = 1 := by linear_combination -h2
    have : Subsingleton (AxisStartWalk F 2 1 one_ne_zero) := ⟨fun w₁ w₂ ↦ by
      apply Subtype.ext; apply Digraph.FinWalk.ext; intro i
      fin_cases i <;> [exact w₁.2.1.trans w₂.2.1.symm; exact w₁.2.2.1.trans w₂.2.2.1.symm;
        exact w₁.2.2.2.trans w₂.2.2.2.symm]⟩
    have : Nonempty (AxisStartWalk F 2 1 one_ne_zero) :=
      ⟨⟨⟨![FareyVertex.e1, FareyVertex.e2,
          FareyVertex.mk 1 0 (isCoprime_zero_right.mpr one_ne_zero.isUnit)],
        fun i ↦ by fin_cases i <;> [exact e1_adj_e2; simp [fareyDigraph_adj, hneg]]⟩,
        ⟨rfl, rfl, rfl⟩⟩⟩
    exact Nat.card_unique
  · simp only [h2, ↓reduceIte]
    have hempty : IsEmpty (AxisStartWalk F 2 1 one_ne_zero) := ⟨fun ⟨w, _, hw1, hw2⟩ ↦ by
      have hadj := w.adj 1
      change (fareyDigraph F).Adj (w 1) (w (Fin.last 2)) at hadj
      rw [hw1, hw2, fareyDigraph_adj] at hadj
      simp only [FareyVertex.e2_fst, FareyVertex.e2_snd, mul_zero, one_mul, zero_sub] at hadj
      apply h2; linear_combination -hadj⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma mul_add_one_natCard_baseEquivWalk_even (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ((Fintype.card F : ℚ) + 1) * (Nat.card (BaseEquivWalkSub F (2 * k + 2)) : ℚ) =
      (Fintype.card F : ℚ) ^ (2 * k + 1) + 1 := by
  have hb := natCard_baseEquivWalk_field_eq F (2 * k + 2) (by omega)
  rw [hb, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  have hneg1 : (-1 : ℚ) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; norm_num
  rw [hneg1]

private lemma mul_add_one_natCard_baseEquivWalk_odd (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ((Fintype.card F : ℚ) + 1) * (Nat.card (BaseEquivWalkSub F (2 * k + 1)) : ℚ) =
      (Fintype.card F : ℚ) ^ (2 * k) - 1 := by
  have hb := natCard_baseEquivWalk_field_eq F (2 * k + 1) (by omega)
  rw [hb, show 2 * k + 1 - 1 = 2 * k by omega]
  have hneg1 : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hneg1]; ring

private lemma natCard_axisStartWalk_congr {F : Type*} [Field F]
    {m n : ℕ} (h : m = n) {c₁ c₂ : F} (hc : c₁ = c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Nat.card (AxisStartWalk F m c₁ hc₁) = Nat.card (AxisStartWalk F n c₂ hc₂) := by
  subst h hc; rfl

private lemma natCard_baseEquivWalkSub_congr {F : Type*} [Field F] {m n : ℕ} (h : m = n) :
    Nat.card (BaseEquivWalkSub F m) = Nat.card (BaseEquivWalkSub F n) := by
  subst h; rfl

private theorem natCard_axisStartWalk_odd (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ∀ {c : F} (hc : c ≠ 0),
      (Nat.card (AxisStartWalk F (2 * k + 1) c hc) : ℚ) =
        Frieze.qBracket k ((Fintype.card F : ℚ) ^ 2) := by
  induction k with
  | zero =>
    intro c hc; simp only [Frieze.qBracket_zero]
    exact_mod_cast natCard_axisStartWalk_one_eq_zero F hc
  | succ k ih =>
    intro c hc
    have hrec := natCard_axisStartWalk_add_two F (2 * k + 1) (by omega) hc
    rw [← natCard_axisStartWalk_congr (by ring : 2 * (k + 1) + 1 = (2 * k + 1) + 2)
        (rfl : c = c) hc hc,
      natCard_baseEquivWalkSub_congr (by ring : (2 * k + 1) + 1 = 2 * k + 2)] at hrec
    have hrecQ :
        (Nat.card (AxisStartWalk F (2 * (k + 1) + 1) c hc) : ℚ) =
          (Fintype.card F : ℚ) *
              (Nat.card (AxisStartWalk F (2 * k + 1) (-c) (neg_ne_zero.mpr hc)) : ℚ) +
            (Nat.card (BaseEquivWalkSub F (2 * k + 2)) : ℚ) := by
      exact_mod_cast hrec
    rw [hrecQ, ih (neg_ne_zero.mpr hc)]
    have hb' := mul_add_one_natCard_baseEquivWalk_even F k
    have hstep := Frieze.mul_add_one_qBracket_sq_step k (Fintype.card F : ℚ)
    have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hq1
    linear_combination hb' - hstep

private lemma natCard_axisStartWalk_even_diff_add (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 1 ≤ k) :
    let A : ℕ → ℚ := fun j ↦
      (Nat.card (AxisStartWalk F (2 * j) (-1) (neg_ne_zero.mpr one_ne_zero)) : ℚ)
    let B : ℕ → ℚ := fun j ↦ (Nat.card (AxisStartWalk F (2 * j) 1 one_ne_zero) : ℚ)
    (A k - B k = if (2 : F) = 0 then 0 else (-(Fintype.card F : ℚ)) ^ (k - 1)) ∧
      A k + B k =
        2 * (((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo k (Fintype.card F)) +
          (if (2 : F) = 0 then 2 else 1) * (Fintype.card F : ℚ) ^ (k - 1) := by
  intro A B
  have hq1 : (Fintype.card F : ℚ) ≠ 1 := by
    have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact_mod_cast (by omega : Fintype.card F ≠ 1)
  have hqp1 : (Fintype.card F : ℚ) + 1 ≠ 0 := by positivity
  induction k, hk using Nat.le_induction with
  | base =>
    have hA1 : A 1 = 1 := by dsimp only [A]; exact_mod_cast natCard_axisStartWalk_two_neg_one F
    have hB1 : B 1 = if (2 : F) = 0 then 1 else 0 := by
      dsimp only [B]; exact_mod_cast natCard_axisStartWalk_two_one F
    rw [hA1, hB1, Nat.sub_self, pow_zero, Frieze.qBinomTwo_one]
    by_cases h2 : (2 : F) = 0
    · simp only [h2, ↓reduceIte]; constructor <;> norm_num
    · simp only [h2, ↓reduceIte]; constructor <;> ring
  | succ k hk ih =>
    have hrecA := natCard_axisStartWalk_add_two F (2 * k) (by omega)
      (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
    have hrecB := natCard_axisStartWalk_add_two F (2 * k) (by omega) (one_ne_zero : (1 : F) ≠ 0)
    have hrecAQ :
        A (k + 1) = (Fintype.card F : ℚ) * B k +
          (Nat.card (BaseEquivWalkSub F (2 * k + 1)) : ℚ) := by
      dsimp only [A, B]
      have hsub := natCard_axisStartWalk_congr (F := F) (rfl : 2 * k = 2 * k)
        (neg_neg (1 : F)) (neg_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) one_ne_zero
      rw [hsub] at hrecA
      exact_mod_cast hrecA
    have hrecBQ :
        B (k + 1) = (Fintype.card F : ℚ) * A k +
          (Nat.card (BaseEquivWalkSub F (2 * k + 1)) : ℚ) := by
      dsimp only [A, B]; exact_mod_cast hrecB
    have hb' := mul_add_one_natCard_baseEquivWalk_odd F k
    have hstep := Frieze.mul_add_one_sub_one_qBinomTwo_step k hq1
    have hksub : (Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ (k - 1) =
        (Fintype.card F : ℚ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    constructor
    · rw [hrecAQ, hrecBQ, Nat.add_sub_cancel]
      by_cases h2 : (2 : F) = 0
      · simp only [h2, ↓reduceIte] at ih ⊢
        linear_combination -(Fintype.card F : ℚ) * ih.1
      · simp only [h2, ↓reduceIte] at ih ⊢
        have hpow : (-(Fintype.card F : ℚ)) ^ k =
            -(Fintype.card F : ℚ) * (-(Fintype.card F : ℚ)) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        linear_combination -(Fintype.card F : ℚ) * ih.1 - hpow
    · rw [Nat.add_sub_cancel]
      apply mul_left_cancel₀ hqp1
      by_cases h2 : (2 : F) = 0
      · simp only [h2, ↓reduceIte] at ih ⊢
        linear_combination ((Fintype.card F : ℚ) + 1) * (hrecAQ + hrecBQ) +
          ((Fintype.card F : ℚ) + 1) * (Fintype.card F : ℚ) * ih.2 + 2 * hb' - 2 * hstep +
          2 * ((Fintype.card F : ℚ) + 1) * hksub
      · simp only [h2, ↓reduceIte] at ih ⊢
        linear_combination ((Fintype.card F : ℚ) + 1) * (hrecAQ + hrecBQ) +
          ((Fintype.card F : ℚ) + 1) * (Fintype.card F : ℚ) * ih.2 + 2 * hb' - 2 * hstep +
          ((Fintype.card F : ℚ) + 1) * hksub

private theorem natCard_axisStartWalk_even_neg_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 1 ≤ k) :
    (Nat.card (AxisStartWalk F (2 * k) (-1) (neg_ne_zero.mpr one_ne_zero)) : ℚ) =
      if k % 2 = 0 ∧ (2 : F) ≠ 0 then
        ((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo k (Fintype.card F)
      else
        ((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo k (Fintype.card F) +
          (Fintype.card F : ℚ) ^ (k - 1) := by
  have hda := natCard_axisStartWalk_even_diff_add F hk
  dsimp only at hda
  by_cases h2 : (2 : F) = 0
  · simp only [h2, ↓reduceIte, ne_eq, not_true_eq_false, and_false] at hda ⊢
    linarith [hda.1, hda.2]
  · simp only [h2, ↓reduceIte] at hda
    have hpow : (-(Fintype.card F : ℚ)) ^ (k - 1) =
        (-1 : ℚ) ^ (k - 1) * (Fintype.card F : ℚ) ^ (k - 1) := by
      rw [← mul_pow, neg_one_mul]
    by_cases hk2 : k % 2 = 0
    · simp only [hk2, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hodd : (-1 : ℚ) ^ (k - 1) = -1 := by
        obtain ⟨j, hj⟩ : ∃ j, k = 2 * (j + 1) := ⟨k / 2 - 1, by omega⟩
        rw [hj, show 2 * (j + 1) - 1 = 2 * j + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hpow, hodd] at hda; linarith [hda.1, hda.2]
    · simp only [hk2, false_and, ↓reduceIte]
      have heven : (-1 : ℚ) ^ (k - 1) = 1 := by
        obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
        rw [hj, Nat.add_sub_cancel, pow_mul]; norm_num
      rw [hpow, heven] at hda; linarith [hda.1, hda.2]

private def baseSemiclosedEquivAxisWalk {R : Type*} [CommRing R] (m : ℕ) :
    { w : (fareyDigraph R).FinWalk m // w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 } ≃
      { w : (fareyDigraph R).FinWalk m //
        w 0 = FareyVertex.e1 ∧
        w (Fin.last m) = FareyVertex.mk (-1) 0 isCoprime_one_left.neg_left } := by
  have heq : (-FareyVertex.e1 : FareyVertex R) =
      FareyVertex.mk (-1) 0 isCoprime_one_left.neg_left := by ext <;> simp
  exact Equiv.subtypeEquivRight fun w ↦ by rw [heq]

/-- `Nat.card` form of `card_baseSemiclosedWalk_field_eq`. -/
theorem natCard_baseSemiclosedWalk_field_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 2 ≤ m) :
    (Nat.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 } : ℚ) =
      (Fintype.card F : ℚ) *
        (if m % 2 = 1 then
          Frieze.qBracket (m / 2) ((Fintype.card F : ℚ) ^ 2)
        else if (m / 2) % 2 = 0 ∧ (2 : F) ≠ 0 then
          ((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo (m / 2) (Fintype.card F)
        else
          ((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo (m / 2) (Fintype.card F) +
            (Fintype.card F : ℚ) ^ (m / 2 - 1)) := by
  have h1m : 1 ≤ m := by omega
  have heq0 :
      Nat.card { w : (fareyDigraph F).FinWalk m //
          w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 } =
        Nat.card (AxisWalk F m (-1) (neg_ne_zero.mpr one_ne_zero)) :=
    Nat.card_congr (baseSemiclosedEquivAxisWalk (R := F) m)
  rw [heq0, natCard_axisWalk_eq_mul F m h1m
    (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)), Nat.cast_mul]
  congr 1
  by_cases hm2 : m % 2 = 1
  · simp only [hm2, ↓reduceIte]
    have hcon := natCard_axisStartWalk_congr (F := F) (by omega : m = 2 * (m / 2) + 1)
      rfl (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
    rw [hcon]
    exact natCard_axisStartWalk_odd F (m / 2) (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  · simp only [hm2, ↓reduceIte]
    have hk : 1 ≤ m / 2 := by omega
    have hcon := natCard_axisStartWalk_congr (F := F) (by omega : m = 2 * (m / 2))
      rfl (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
    rw [hcon]
    exact natCard_axisStartWalk_even_neg_one F hk

/-- **Morier-Genoud's walk-counting theorem over arbitrary finite fields**:
for any finite field `F` of cardinality `q = Fintype.card F` and width `m ≥ 2`, the number of
length-`m` walks in `fareyDigraph F` from `e1` to `-e1` equals `q * A_m(F)` where `A_m(F)` is
`[k]_{q^2}` for `m = 2k + 1`, `(q - 1) * [k choose 2]_q` for `m = 2k` with `k` even and
`(2 : F) ≠ 0`, and `(q - 1) * [k choose 2]_q + q^(k - 1)` otherwise. -/
theorem card_baseSemiclosedWalk_field_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 2 ≤ m) :
    (Fintype.card { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 } : ℚ) =
      (Fintype.card F : ℚ) *
        (if m % 2 = 1 then
          Frieze.qBracket (m / 2) ((Fintype.card F : ℚ) ^ 2)
        else if (m / 2) % 2 = 0 ∧ (2 : F) ≠ 0 then
          ((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo (m / 2) (Fintype.card F)
        else
          ((Fintype.card F : ℚ) - 1) * Frieze.qBinomTwo (m / 2) (Fintype.card F) +
            (Fintype.card F : ℚ) ^ (m / 2 - 1)) := by
  rw [Fintype.card_eq_nat_card (α := { w : (fareyDigraph F).FinWalk m //
      w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 })]
  exact natCard_baseSemiclosedWalk_field_eq F m hm

/-- Prime-field specialization of `card_baseSemiclosedWalk_field_eq` over `ZMod p`, matching
`p * Frieze.phi m p 1`. -/
theorem card_baseSemiclosedWalk_zmod_prime (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 2 ≤ m) :
    (Fintype.card { w : (fareyDigraph (ZMod p)).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 } : ℚ) =
      (p : ℚ) * Frieze.phi m p 1 := by
  have h := card_baseSemiclosedWalk_field_eq (ZMod p) m hm
  have hp : p.Prime := Fact.out
  have htwo : (2 : ZMod p) = 0 ↔ p = 2 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    exact (Nat.dvd_prime Nat.prime_two).trans (or_iff_right hp.ne_one)
  have hne : (2 : ZMod p) ≠ 0 ↔ p ≠ 2 := not_congr htwo
  rw [Frieze.phi_prime_one, h, ZMod.card p]
  by_cases hm2 : m % 2 = 1
  · simp only [hm2, ↓reduceIte]
  · simp only [hm2, ↓reduceIte, hne]

end SemiclosedWalks

/-! ### Concrete Witnesses over `ZMod 2`, `ZMod 3`, and `ZMod 5` -/

section Witnesses

private theorem card_baseEquivWalk_zmod_two_four :
    Nat.card { w : (fareyDigraph (ZMod 2)).FinWalk 4 //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last 4)) } = 3 := by
  have h := natCard_baseEquivWalk_zmod_prime 2 4 (by omega)
  norm_num at h; exact_mod_cast h

private theorem card_baseEquivWalk_zmod_three_four :
    Nat.card { w : (fareyDigraph (ZMod 3)).FinWalk 4 //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last 4)) } = 7 := by
  have h := natCard_baseEquivWalk_zmod_prime 3 4 (by omega)
  norm_num at h; exact_mod_cast h

private theorem card_baseEquivWalk_zmod_five_four :
    Nat.card { w : (fareyDigraph (ZMod 5)).FinWalk 4 //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
        FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last 4)) } = 21 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := natCard_baseEquivWalk_zmod_prime 5 4 (by omega)
  norm_num at h; exact_mod_cast h

private theorem card_baseSemiclosedWalk_zmod_two_four :
    Fintype.card { w : (fareyDigraph (ZMod 2)).FinWalk 4 //
        w 0 = FareyVertex.e1 ∧ w (Fin.last 4) = -FareyVertex.e1 } = 6 ∧
      Frieze.phi 4 2 1 = 3 ∧ Frieze.phi 4 2 2 = 4 := by
  have h := card_baseSemiclosedWalk_zmod_prime 2 4 (by omega)
  have h41 : Frieze.phi 4 2 1 = 3 := by rw [Frieze.phi_prime_one]; norm_num [Frieze.qBinomTwo]
  have h42 : Frieze.phi 4 2 2 = 4 := by
    rw [Frieze.phi_even_even_two_ne_one (by decide) (by decide) rfl (by decide)]
    norm_num [Frieze.qBinomTwo]
  rw [h41] at h; norm_num at h; refine ⟨?_, h41, h42⟩; exact_mod_cast h

private theorem card_baseSemiclosedWalk_zmod_three_four :
    Fintype.card { w : (fareyDigraph (ZMod 3)).FinWalk 4 //
        w 0 = FareyVertex.e1 ∧ w (Fin.last 4) = -FareyVertex.e1 } = 6 ∧
      Frieze.phi 4 3 1 = 2 ∧ Frieze.phi 6 3 1 = 35 := by
  have h := card_baseSemiclosedWalk_zmod_prime 3 4 (by omega)
  have h41 : Frieze.phi 4 3 1 = 2 := by rw [Frieze.phi_prime_one]; norm_num [Frieze.qBinomTwo]
  have h61 : Frieze.phi 6 3 1 = 35 := by
    rw [Frieze.phi_prime_one]
    norm_num [Frieze.qBinomTwo, Frieze.qBracket, Finset.sum_range_succ, Nat.even_iff]
  rw [h41] at h; norm_num at h; refine ⟨?_, h41, h61⟩; exact_mod_cast h

private theorem card_baseSemiclosedWalk_zmod_five_six :
    Fintype.card { w : (fareyDigraph (ZMod 5)).FinWalk 6 //
        w 0 = FareyVertex.e1 ∧ w (Fin.last 6) = -FareyVertex.e1 } = 745 ∧
      Frieze.phi 6 5 1 = 149 ∧ Frieze.phi 5 5 1 = 26 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := card_baseSemiclosedWalk_zmod_prime 5 6 (by omega)
  have h61 : Frieze.phi 6 5 1 = 149 := by
    rw [Frieze.phi_prime_one]
    norm_num [Frieze.qBinomTwo, Frieze.qBracket, Finset.sum_range_succ, Nat.even_iff]
  have h51 : Frieze.phi 5 5 1 = 26 := by
    rw [Frieze.phi_prime_one]; norm_num [Frieze.qBracket, Finset.sum_range_succ]
  rw [h61] at h; norm_num at h; refine ⟨?_, h61, h51⟩; exact_mod_cast h

/-- Explicit length-`4` semiclosed walk in `fareyDigraph (ZMod 3)` from `e1` to `-e1`. -/
private def zmodThreeFourSemiclosedWalk : (fareyDigraph (ZMod 3)).FinWalk 4 where
  toFun := ![FareyVertex.e1, FareyVertex.e2, FareyVertex.mk (-1) 1 isCoprime_one_right,
    FareyVertex.mk 1 1 isCoprime_one_right, -FareyVertex.e1]
  adj' i := by fin_cases i; all_goals (rw [fareyDigraph_adj]; decide)

private theorem zmodThreeFourSemiclosedWalk_endpoints :
    zmodThreeFourSemiclosedWalk 0 = FareyVertex.e1 ∧
      zmodThreeFourSemiclosedWalk (Fin.last 4) = -FareyVertex.e1 := ⟨rfl, rfl⟩

end Witnesses

end fareyDigraph

namespace Frieze

section FriezeEnumeration

private def baseEquivWalkEquivExplicit (F : Type*) [Field F] (m : ℕ) :
    fareyDigraph.BaseEquivWalk F m ≃ { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
          FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) } :=
  ⟨fun w ↦ ⟨w.1, w.zero_eq, w.one_eq, w.equiv_last⟩, fun w ↦ ⟨w.1, w.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def baseSemiclosedWalkEquivExplicit (F : Type*) [Field F] (m : ℕ) :
    fareyDigraph.BaseSemiclosedWalk F m ≃ { w : (fareyDigraph F).FinWalk m //
        w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 } :=
  ⟨fun w ↦ ⟨w.1, w.zero_eq, w.last_eq⟩, fun w ↦ ⟨w.1, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Number of tame friezes of width `m ≥ 2` over any finite field `F`. -/
theorem card_tameFrieze_field (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 2 ≤ m) :
    (Fintype.card (TameFrieze F m) : ℚ) =
      ((Fintype.card F : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m) * ((Fintype.card F : ℚ) - 1) /
        ((Fintype.card F : ℚ) + 1) := by
  classical
  have hcard : Fintype.card (TameFrieze F m) =
      (Fintype.card F - 1) * Nat.card (fareyDigraph.BaseEquivWalk F m) := by
    rw [Fintype.card_eq_nat_card, Nat.card_congr (tameFriezeEquivProdBaseEquivWalk hm),
      Nat.card_prod, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]
  have hb := fareyDigraph.natCard_baseEquivWalk_field_eq F m (by omega)
  rw [← Nat.card_congr (baseEquivWalkEquivExplicit F m)] at hb
  have hwalk : (Nat.card (fareyDigraph.BaseEquivWalk F m) : ℚ) =
      ((Fintype.card F : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m) / ((Fintype.card F : ℚ) + 1) := by
    have hqp1 : (Fintype.card F : ℚ) + 1 ≠ 0 := by positivity
    rw [eq_div_iff hqp1, mul_comm]; exact hb
  have hq : (Fintype.card (TameFrieze F m) : ℚ) =
      ((Fintype.card F : ℚ) - 1) * (Nat.card (fareyDigraph.BaseEquivWalk F m) : ℚ) := by
    rw [hcard, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hq, hwalk]; ring

/-- Number of tame friezes of width `m ≥ 2` over `ZMod p` for prime `p`. -/
theorem card_tameFrieze_zmod_prime (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    (Fintype.card (TameFrieze (ZMod p) m) : ℚ) =
      ((p : ℚ) ^ (m - 1) + (-1 : ℚ) ^ m) * ((p : ℚ) - 1) / ((p : ℚ) + 1) := by
  simpa [ZMod.card p] using card_tameFrieze_field (ZMod p) hm

/-- Number of regular tame friezes of width `m ≥ 2` over any finite field `F`. -/
theorem card_regularTameFrieze_field (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 2 ≤ m) :
    (Fintype.card (RegularTameFrieze F m) : ℚ) =
      if m % 2 = 1 then
        qBracket (m / 2) ((Fintype.card F : ℚ) ^ 2)
      else if (m / 2) % 2 = 0 ∧ (2 : F) ≠ 0 then
        ((Fintype.card F : ℚ) - 1) * qBinomTwo (m / 2) (Fintype.card F)
      else
        ((Fintype.card F : ℚ) - 1) * qBinomTwo (m / 2) (Fintype.card F) +
          (Fintype.card F : ℚ) ^ (m / 2 - 1) := by
  have hcard : Nat.card (fareyDigraph.BaseSemiclosedWalk F m) =
      Fintype.card F * Fintype.card (RegularTameFrieze F m) := by
    rw [← Fintype.card_eq_nat_card,
      Fintype.card_congr (fareyDigraph.baseSemiclosedWalkEquivProdRegularTameFrieze hm),
      Fintype.card_prod]
  have hw := fareyDigraph.natCard_baseSemiclosedWalk_field_eq F m hm
  rw [← Nat.card_congr (baseSemiclosedWalkEquivExplicit F m)] at hw
  have hcardQ : (Fintype.card F : ℚ) * (Fintype.card (RegularTameFrieze F m) : ℚ) =
      (Nat.card (fareyDigraph.BaseSemiclosedWalk F m) : ℚ) := by
    exact_mod_cast hcard.symm
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  apply mul_left_cancel₀ hq0; rwa [hcardQ]

/-- Morier-Genoud's formula: number of regular tame friezes of width `m ≥ 2` over `ZMod p` for
prime `p` equals `Frieze.phi m p 1`. -/
theorem card_regularTameFrieze_zmod_prime (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    (Fintype.card (RegularTameFrieze (ZMod p) m) : ℚ) = phi m p 1 := by
  have h := card_regularTameFrieze_field (ZMod p) hm
  have hp : p.Prime := Fact.out
  have htwo : (2 : ZMod p) = 0 ↔ p = 2 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    exact (Nat.dvd_prime Nat.prime_two).trans (or_iff_right hp.ne_one)
  have hne : (2 : ZMod p) ≠ 0 ↔ p ≠ 2 := not_congr htwo
  rw [phi_prime_one, h, ZMod.card p]
  by_cases hm2 : m % 2 = 1
  · simp only [hm2, ↓reduceIte]
  · simp only [hm2, ↓reduceIte, hne]

end FriezeEnumeration

end Frieze

end PaperLib
