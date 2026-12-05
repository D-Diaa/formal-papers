module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Carry-Less Multiplication, CRC Burst Error Detection, and 2-Adic Newton Inversion

This module formalizes three foundational algorithms for binary arithmetic over `BitVec w` and
`Polynomial (ZMod 2)` under standard Lean axioms:

1. **Carry-less multiplication and the $\mathbb{F}_2[X]$ quotient ring isomorphism**:
   the canonical bijection `bitVecToPoly` / `polyToBitVec`, full carry-less multiplication
   `clmulFull`, truncated carry-less multiplication `clmul`, modular carry-less multiplication
   `clmulMod`, the ring wrappers `ClBitVecMod` and `ClBitVec`, and the ring isomorphisms
   `carrylessMul_gf2Poly_ringIso` and `carrylessMulTruncRingIso`.
2. **Cyclic redundancy check (CRC) error detection**:
   `crcRemainder`, `crcEncode`, `crcSyndrome`, Hamming weight `polyHammingWeight`, burst error
   predicates `IsBurstError`, single-bit/odd-weight/burst detection in
   `crcRemainder_burstError_detection`, burst-length sharpness, and concrete CRC-3 / CRC-4
   witnesses.
3. **Dumas--Hensel 2-adic Newton--Raphson inversion on `BitVec w`**:
   `newtonInvStep`, `newtonInvIter`, parity characterization `odd_toNat_iff_getLsbD_zero`,
   quadratic precision doubling and uniqueness in `oddBitVec_henselNewton_quadraticInvert`,
   and concrete `BitVec 8` and `GF(16)` witnesses.

## Main definitions

- `PaperLib.Data.BitVec.CarrylessHenselInverse.bitVecToPoly`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.polyToBitVec`: canonical correspondence between
  `BitVec w` and degree-`< w` polynomials in `Polynomial (ZMod 2)`.
- `PaperLib.Data.BitVec.CarrylessHenselInverse.clmulFull`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.clmul`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.clmulMod`: full, truncated, and modular carry-less
  multiplication on `BitVec w`.
- `PaperLib.Data.BitVec.CarrylessHenselInverse.ClBitVecMod`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.ClBitVec`: commutative ring wrappers for modular
  and truncated carry-less multiplication.
- `PaperLib.Data.BitVec.CarrylessHenselInverse.crcRemainder`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.crcEncode`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.crcSyndrome`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.IsBurstError`: CRC encoding, syndrome, and
  contiguous burst error predicates.
- `PaperLib.Data.BitVec.CarrylessHenselInverse.newtonInvStep`,
  `PaperLib.Data.BitVec.CarrylessHenselInverse.newtonInvIter`: 2-adic Newton--Raphson inversion
  iteration on `BitVec w`.

## Main results

- `PaperLib.Data.BitVec.CarrylessHenselInverse.carrylessMul_gf2Poly_ringIso`
- `PaperLib.Data.BitVec.CarrylessHenselInverse.carrylessMulTruncRingIso`
- `PaperLib.Data.BitVec.CarrylessHenselInverse.crcRemainder_burstError_detection`
- `PaperLib.Data.BitVec.CarrylessHenselInverse.crcSyndrome_burstError_sharpness`
- `PaperLib.Data.BitVec.CarrylessHenselInverse.oddBitVec_henselNewton_quadraticInvert`

## References

* J.-G. Dumas, *On Newton–Raphson Iteration for Multiplicative Inverses Modulo Prime Powers*
  (2013), IEEE Transactions on Computers, doi:10.1109/tc.2013.94.
* D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms* (1981),
  Addison-Wesley.
* S. Lang, *Algebra* (2002), 3rd ed., Graduate Texts in Mathematics, Springer New York, NY,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

bit-vector, carry-less multiplication, polynomial quotient ring, CRC, burst error detection,
Hensel lifting, Newton-Raphson inversion
-/

public section

namespace PaperLib.Data.BitVec.CarrylessHenselInverse

/-! ## Section 1: BitVec-Polynomial Correspondence and Carry-Less Multiplication -/

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private theorem zmod2_add_self (c : ZMod 2) : c + c = 0 :=
  CharTwo.add_self_eq_zero c

private theorem zmod2_neg_eq (c : ZMod 2) : -c = c :=
  CharTwo.neg_eq c

private theorem zmod2_poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact zmod2_add_self (p.coeff n)

private theorem zmod2_poly_neg_eq (p : Polynomial (ZMod 2)) : -p = p := by
  ext n
  rw [Polynomial.coeff_neg]
  exact zmod2_neg_eq (p.coeff n)

private theorem bitVec_getLsbD_of_le {w i : ℕ} (a : BitVec w) (hi : w ≤ i) :
    a.getLsbD i = false := by
  cases h : a.getLsbD i
  · rfl
  · exact False.elim ((Nat.not_lt.mpr hi) (BitVec.lt_of_getLsbD h))

private theorem coeff_finset_sum_range (f : ℕ → Polynomial (ZMod 2)) (n j : ℕ) :
    (∑ i ∈ Finset.range n, f i).coeff j = ∑ i ∈ Finset.range n, (f i).coeff j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih]

private theorem eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem modByMonic_modByMonic_self {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (p : Polynomial (ZMod 2)) : (p %ₘ g) %ₘ g = p %ₘ g :=
  (Polynomial.modByMonic_eq_self_iff hg).mpr (Polynomial.degree_modByMonic_lt p hg)

/-- Converts a `w`-bit vector into a polynomial over `ZMod 2` of degree strictly less than `w`. -/
noncomputable def bitVecToPoly {w : ℕ} (a : BitVec w) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range w, if a.getLsbD i then Polynomial.X ^ i else 0

theorem bitVecToPoly_def {w : ℕ} (a : BitVec w) :
    bitVecToPoly a = ∑ i ∈ Finset.range w, if a.getLsbD i then Polynomial.X ^ i else 0 := by
  rfl

@[simp]
theorem bitVecToPoly_coeff {w : ℕ} (a : BitVec w) (j : ℕ) :
    (bitVecToPoly a).coeff j = if j < w then (if a.getLsbD j then 1 else 0) else 0 := by
  rw [bitVecToPoly_def, coeff_finset_sum_range]
  have hterm : ∀ i : ℕ,
      (if a.getLsbD i then Polynomial.X ^ i else (0 : Polynomial (ZMod 2))).coeff j =
        if j = i then (if a.getLsbD i then (1 : ZMod 2) else 0) else 0 := by
    intro i
    by_cases ha : a.getLsbD i <;> by_cases hji : j = i <;>
      simp [ha, hji, Polynomial.coeff_X_pow]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < w
  · simp [hj]
  · simp [hj]

theorem bitVecToPoly_coeff_of_lt {w : ℕ} (a : BitVec w) {j : ℕ} (hj : j < w) :
    (bitVecToPoly a).coeff j = if a.getLsbD j then 1 else 0 := by
  rw [bitVecToPoly_coeff, ite_eq_left_iff.mpr (fun h => False.elim (h hj))]

theorem bitVecToPoly_coeff_of_le {w : ℕ} (a : BitVec w) {j : ℕ} (hj : w ≤ j) :
    (bitVecToPoly a).coeff j = 0 := by
  rw [bitVecToPoly_coeff, ite_eq_right_iff.mpr (fun h => False.elim ((Nat.not_lt.mpr hj) h))]

theorem bitVecToPoly_degree_lt {w : ℕ} (a : BitVec w) : (bitVecToPoly a).degree < w := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  exact bitVecToPoly_coeff_of_le a hm

theorem bitVecToPoly_natDegree_lt {w : ℕ} (hw : 0 < w) (a : BitVec w) :
    (bitVecToPoly a).natDegree < w := by
  by_cases h : bitVecToPoly a = 0
  · rw [h, Polynomial.natDegree_zero]
    exact hw
  · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr (bitVecToPoly_degree_lt a)

theorem bitVecToPoly_natDegree_lt_of_ne_zero {w : ℕ} {a : BitVec w} (ha : a ≠ 0#w) :
    (bitVecToPoly a).natDegree < w := by
  have hw : 0 < w := by
    by_contra h
    have hw0 : w = 0 := Nat.eq_zero_of_not_pos h
    subst hw0
    exact ha (Subsingleton.elim a 0#0)
  exact bitVecToPoly_natDegree_lt hw a

@[simp]
theorem bitVecToPoly_zero (w : ℕ) : bitVecToPoly (0#w) = 0 := by
  ext j
  rw [bitVecToPoly_coeff, Polynomial.coeff_zero, BitVec.getLsbD_zero]
  by_cases hj : j < w <;> simp [hj]

theorem bitVecToPoly_ofNat_one (w : ℕ) :
    bitVecToPoly (BitVec.ofNat w 1) = (1 : Polynomial (ZMod 2)) %ₘ Polynomial.X ^ w := by
  ext j
  have h1 : BitVec.ofNat w 1 = 1#w := rfl
  rw [h1, bitVecToPoly_coeff, BitVec.getLsbD_one]
  by_cases hw : w = 0
  · subst hw
    simp
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    have hdeg :
        (1 : Polynomial (ZMod 2)).degree < (Polynomial.X ^ w : Polynomial (ZMod 2)).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact Nat.cast_pos.mpr hwpos
    rw [(Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow w)).mpr hdeg]
    by_cases hj : j < w
    · by_cases hj0 : j = 0 <;> simp [hwpos, hj, hj0, Polynomial.coeff_one]
    · have hjne : j ≠ 0 := fun h0 => hj (h0 ▸ hwpos)
      simp [hj, hjne, Polynomial.coeff_one]

@[simp] theorem bitVecToPoly_one {w : ℕ} (hw : 0 < w) : bitVecToPoly (1#w) = 1 := by
  rw [show (1#w : BitVec w) = BitVec.ofNat w 1 from rfl, bitVecToPoly_ofNat_one,
    Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow w),
    Polynomial.degree_one, Polynomial.degree_X_pow]
  exact Nat.cast_pos.mpr hw

@[simp] theorem bitVecToPoly_xor {w : ℕ} (a b : BitVec w) :
    bitVecToPoly (a ^^^ b) = bitVecToPoly a + bitVecToPoly b := by
  ext j
  rw [Polynomial.coeff_add, bitVecToPoly_coeff, bitVecToPoly_coeff, bitVecToPoly_coeff,
    BitVec.getLsbD_xor]
  by_cases hj : j < w
  · simp only [hj, ↓reduceIte]
    cases a.getLsbD j <;> cases b.getLsbD j <;> decide
  · simp [hj]

theorem bitVecToPoly_injective (w : ℕ) : Function.Injective (@bitVecToPoly w) := by
  intro a b hab
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hcoeff : (bitVecToPoly a).coeff i = (bitVecToPoly b).coeff i := by rw [hab]
  rw [bitVecToPoly_coeff_of_lt a hi, bitVecToPoly_coeff_of_lt b hi] at hcoeff
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hcoeff ⊢

@[simp] theorem bitVecToPoly_eq_iff {w : ℕ} {a b : BitVec w} :
    bitVecToPoly a = bitVecToPoly b ↔ a = b := (bitVecToPoly_injective w).eq_iff

@[simp] theorem bitVecToPoly_eq_zero_iff {w : ℕ} {a : BitVec w} :
    bitVecToPoly a = 0 ↔ a = 0#w := by rw [← bitVecToPoly_zero w, bitVecToPoly_eq_iff]

private def polyToBitVecAux (w : ℕ) (p : Polynomial (ZMod 2)) : ℕ → BitVec w
  | 0 => 0#w
  | i + 1 =>
    let acc := polyToBitVecAux w p i
    if p.coeff i = 1 then acc ^^^ (1#w <<< i) else acc

/-- Truncates a polynomial over `ZMod 2` to its low `w` coefficients as a `BitVec w`. -/
def polyToBitVec (w : ℕ) (p : Polynomial (ZMod 2)) : BitVec w := polyToBitVecAux w p w

private theorem polyToBitVecAux_getLsbD (w : ℕ) (p : Polynomial (ZMod 2)) (m j : ℕ) :
    (polyToBitVecAux w p m).getLsbD j =
      (decide (j < w) && decide (j < m) && decide (p.coeff j = 1)) := by
  induction m with
  | zero =>
    simp [polyToBitVecAux, BitVec.getLsbD_zero]
  | succ m ih =>
    simp only [polyToBitVecAux]
    by_cases hm : p.coeff m = 1
    · simp only [hm, ↓reduceIte]
      rw [BitVec.getLsbD_xor, ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      rcases lt_trichotomy j m with hjm | hjm | hmj
      · have hjm' : j < m + 1 := Nat.lt_succ_of_lt hjm
        simp [hjm, hjm']
      · subst hjm
        have hjj : j < j + 1 := Nat.lt_succ_self j
        by_cases hjw : j < w
        · have hw0 : 0 < w := lt_of_le_of_lt (Nat.zero_le j) hjw
          simp [hjw, hw0, hjj, hm]
        · simp [hjw]
      · have hnot : ¬ (j < m) := Nat.not_lt.mpr (le_of_lt hmj)
        have hnot1 : ¬ (j < m + 1) := Nat.not_lt.mpr hmj
        have hsub : j - m ≠ 0 := Nat.sub_ne_zero_of_lt hmj
        simp [hnot, hnot1, hsub]
    · simp only [hm, ↓reduceIte]
      rw [ih]
      rcases lt_trichotomy j m with hjm | hjm | hmj
      · have hjm' : j < m + 1 := Nat.lt_succ_of_lt hjm
        simp [hjm, hjm']
      · subst hjm
        simp [hm]
      · have hnot : ¬ (j < m) := Nat.not_lt.mpr (le_of_lt hmj)
        have hnot1 : ¬ (j < m + 1) := Nat.not_lt.mpr hmj
        simp [hnot, hnot1]

@[simp]
theorem polyToBitVec_getLsbD (w : ℕ) (p : Polynomial (ZMod 2)) (j : ℕ) :
    (polyToBitVec w p).getLsbD j = (decide (j < w) && decide (p.coeff j = 1)) := by
  rw [polyToBitVec, polyToBitVecAux_getLsbD]
  by_cases hj : j < w <;> simp [hj]

@[simp]
theorem polyToBitVec_bitVecToPoly {w : ℕ} (a : BitVec w) :
    polyToBitVec w (bitVecToPoly a) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [polyToBitVec_getLsbD, bitVecToPoly_coeff_of_lt a hi]
  cases ha : a.getLsbD i <;> simp [hi]

@[simp]
theorem bitVecToPoly_polyToBitVec (w : ℕ) (p : Polynomial (ZMod 2)) :
    bitVecToPoly (polyToBitVec w p) = p %ₘ Polynomial.X ^ w := by
  ext j
  rw [bitVecToPoly_coeff, polyToBitVec_getLsbD]
  by_cases hj : j < w
  · have hdiv := (Polynomial.modByMonic_add_div p (Polynomial.X ^ w)).symm
    have hcoeff : p.coeff j = (p %ₘ Polynomial.X ^ w).coeff j +
        (Polynomial.X ^ w * (p /ₘ Polynomial.X ^ w)).coeff j := by
      rw [← Polynomial.coeff_add, ← hdiv]
    rw [Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h => False.elim ((Nat.not_le.mpr hj) h)),
      add_zero] at hcoeff
    simp only [hj, ↓reduceIte, decide_true, Bool.true_and]
    rw [hcoeff]
    rcases zmod2_eq_zero_or_one ((p %ₘ Polynomial.X ^ w).coeff j) with hc | hc <;>
      simp [hc]
  · simp only [hj, ↓reduceIte]
    have hdeg : (p %ₘ Polynomial.X ^ w).degree < w := by
      simpa [Polynomial.degree_X_pow] using
        Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow w)
    exact ((Polynomial.degree_lt_iff_coeff_zero _ w).mp hdeg j (Nat.not_lt.mp hj)).symm

@[simp]
theorem polyToBitVec_zero (w : ℕ) : polyToBitVec w 0 = 0#w := by
  apply bitVecToPoly_injective w
  simp [Polynomial.zero_modByMonic]

@[simp]
theorem polyToBitVec_one (w : ℕ) : polyToBitVec w 1 = BitVec.ofNat w 1 := by
  apply bitVecToPoly_injective w
  rw [bitVecToPoly_polyToBitVec, bitVecToPoly_ofNat_one]

@[simp]
theorem polyToBitVec_add (w : ℕ) (p q : Polynomial (ZMod 2)) :
    polyToBitVec w (p + q) = polyToBitVec w p ^^^ polyToBitVec w q := by
  apply bitVecToPoly_injective w
  rw [bitVecToPoly_xor, bitVecToPoly_polyToBitVec, bitVecToPoly_polyToBitVec,
    bitVecToPoly_polyToBitVec, Polynomial.add_modByMonic]

@[simp]
theorem polyToBitVec_modByMonic_X_pow (w : ℕ) (p : Polynomial (ZMod 2)) :
    polyToBitVec w (p %ₘ Polynomial.X ^ w) = polyToBitVec w p := by
  apply bitVecToPoly_injective w
  rw [bitVecToPoly_polyToBitVec, bitVecToPoly_polyToBitVec,
    modByMonic_modByMonic_self (Polynomial.monic_X_pow w)]

theorem bitVecToPoly_polyToBitVec_modByMonic {w : ℕ} {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hdeg : g.natDegree = w) (p : Polynomial (ZMod 2)) :
    bitVecToPoly (polyToBitVec w (p %ₘ g)) = p %ₘ g := by
  rw [bitVecToPoly_polyToBitVec]
  rw [Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow w), Polynomial.degree_X_pow]
  have hdg : (p %ₘ g).degree < g.degree := Polynomial.degree_modByMonic_lt p hg
  have hgdeg : g.degree = (w : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
  exact lt_of_lt_of_eq hdg hgdeg

private def clmulFullAux {w : ℕ} (a b : BitVec w) : ℕ → BitVec (2 * w)
  | 0 => 0#(2 * w)
  | i + 1 =>
    let acc := clmulFullAux a b i
    if a.getLsbD i then acc ^^^ ((b.setWidth (2 * w)) <<< i) else acc

/-- Full `2 * w`-bit carry-less (XOR-shift) product of two `w`-bit vectors. -/
def clmulFull {w : ℕ} (a b : BitVec w) : BitVec (2 * w) :=
  clmulFullAux a b w

private theorem bitVecToPoly_setWidth_shiftLeft {w i : ℕ} (b : BitVec w) (hi : i < w) :
    bitVecToPoly ((b.setWidth (2 * w)) <<< i) = Polynomial.X ^ i * bitVecToPoly b := by
  ext k
  rw [bitVecToPoly_coeff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    Polynomial.coeff_X_pow_mul']
  by_cases hk : k < 2 * w
  · simp only [hk, ↓reduceIte]
    by_cases hik : i ≤ k
    · have hki2w : k - i < 2 * w := lt_of_le_of_lt (Nat.sub_le k i) hk
      have hnot : ¬ (k < i) := Nat.not_lt.mpr hik
      simp only [hik, ↓reduceIte]
      rw [bitVecToPoly_coeff]
      by_cases hkiw : k - i < w
      · simp [hnot, hki2w, hkiw]
      · have hbf : b.getLsbD (k - i) = false :=
          bitVec_getLsbD_of_le b (Nat.not_lt.mp hkiw)
        simp [hnot, hki2w, hkiw, hbf]
    · have hki : k < i := Nat.lt_of_not_le hik
      simp [hki, hik]
  · simp only [hk, ↓reduceIte]
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte]
      rw [bitVecToPoly_coeff_of_le b (by omega)]
    · simp [hik]

private theorem bitVecToPoly_clmulFullAux {w : ℕ} (a b : BitVec w) :
    ∀ m ≤ w, bitVecToPoly (clmulFullAux a b m) =
      (∑ i ∈ Finset.range m, if a.getLsbD i then Polynomial.X ^ i else 0) * bitVecToPoly b
  | 0, _ => by simp [clmulFullAux]
  | m + 1, hm => by
    have hm' : m ≤ w := Nat.le_of_succ_le hm
    have hmw : m < w := Nat.lt_of_succ_le hm
    have ih := bitVecToPoly_clmulFullAux a b m hm'
    rw [clmulFullAux, Finset.sum_range_succ, add_mul]
    by_cases ha : a.getLsbD m
    · simp only [ha, ↓reduceIte]
      rw [bitVecToPoly_xor, ih, bitVecToPoly_setWidth_shiftLeft b hmw]
    · simp only [ha, ↓reduceIte, Bool.false_eq_true, zero_mul, add_zero]
      exact ih

@[simp]
theorem bitVecToPoly_clmulFull {w : ℕ} (a b : BitVec w) :
    bitVecToPoly (clmulFull a b) = bitVecToPoly a * bitVecToPoly b := by
  rw [clmulFull, bitVecToPoly_clmulFullAux a b w le_rfl, ← bitVecToPoly_def]

theorem clmulFull_eq_polyToBitVec {w : ℕ} (a b : BitVec w) :
    clmulFull a b = polyToBitVec (2 * w) (bitVecToPoly a * bitVecToPoly b) := by
  rw [← bitVecToPoly_clmulFull, polyToBitVec_bitVecToPoly]

theorem clmulFull_comm {w : ℕ} (a b : BitVec w) : clmulFull a b = clmulFull b a := by
  apply bitVecToPoly_injective (2 * w)
  rw [bitVecToPoly_clmulFull, bitVecToPoly_clmulFull, mul_comm]

/-- Low `w`-bit truncated carry-less product of two `w`-bit vectors. -/
def clmul {w : ℕ} (a b : BitVec w) : BitVec w :=
  (clmulFull a b).setWidth w

theorem clmul_def {w : ℕ} (a b : BitVec w) : clmul a b = (clmulFull a b).setWidth w := by
  rfl

private theorem bitVecToPoly_setWidth_eq {m w : ℕ} (hwm : w ≤ m) (v : BitVec m) :
    bitVecToPoly (v.setWidth w) = bitVecToPoly v %ₘ Polynomial.X ^ w := by
  rw [← bitVecToPoly_polyToBitVec]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, polyToBitVec_getLsbD,
    bitVecToPoly_coeff_of_lt v (lt_of_lt_of_le hi hwm)]
  cases hv : v.getLsbD i <;> simp [hi]

@[simp]
theorem bitVecToPoly_clmul {w : ℕ} (a b : BitVec w) :
    bitVecToPoly (clmul a b) = (bitVecToPoly a * bitVecToPoly b) %ₘ Polynomial.X ^ w := by
  rw [clmul, bitVecToPoly_setWidth_eq (Nat.le_mul_of_pos_left w (by decide)),
    bitVecToPoly_clmulFull]

theorem clmul_eq_polyToBitVec {w : ℕ} (a b : BitVec w) :
    clmul a b = polyToBitVec w ((bitVecToPoly a * bitVecToPoly b) %ₘ Polynomial.X ^ w) := by
  apply bitVecToPoly_injective w
  rw [bitVecToPoly_clmul, bitVecToPoly_polyToBitVec,
    modByMonic_modByMonic_self (Polynomial.monic_X_pow w)]

theorem clmul_comm {w : ℕ} (a b : BitVec w) : clmul a b = clmul b a := by
  apply bitVecToPoly_injective w
  rw [bitVecToPoly_clmul, bitVecToPoly_clmul, mul_comm]

/-- Carry-less multiplication of `w`-bit vectors reduced modulo a polynomial `g` over `ZMod 2`. -/
noncomputable def clmulMod {w : ℕ} (g : Polynomial (ZMod 2)) (a b : BitVec w) : BitVec w :=
  polyToBitVec w ((bitVecToPoly a * bitVecToPoly b) %ₘ g)

theorem clmulMod_def {w : ℕ} (g : Polynomial (ZMod 2)) (a b : BitVec w) :
    clmulMod g a b = polyToBitVec w ((bitVecToPoly a * bitVecToPoly b) %ₘ g) := by
  rfl

theorem bitVecToPoly_clmulMod {w : ℕ} {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hdeg : g.natDegree = w) (a b : BitVec w) :
    bitVecToPoly (clmulMod g a b) = (bitVecToPoly a * bitVecToPoly b) %ₘ g := by
  rw [clmulMod, bitVecToPoly_polyToBitVec_modByMonic hg hdeg]

theorem clmulMod_X_pow {w : ℕ} (a b : BitVec w) :
    clmulMod (Polynomial.X ^ w) a b = clmul a b := by
  rw [clmulMod, clmul_eq_polyToBitVec]

/-- Wrapper type equipping `BitVec w` with addition via `^^^` and carry-less multiplication
modulo a monic degree-`w` polynomial `g` over `ZMod 2`. -/
@[ext]
structure ClBitVecMod {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) where
  /-- Underlying `w`-bit vector. -/
  val : BitVec w

instance ClBitVecMod.instDecidableEq {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) : DecidableEq (ClBitVecMod g hg hdeg) :=
  fun a b => decidable_of_iff (a.val = b.val) ClBitVecMod.ext_iff.symm

private noncomputable def clModToQuot {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (x : ClBitVecMod g hg hdeg) :
    Polynomial (ZMod 2) ⧸ Ideal.span {g} :=
  Ideal.Quotient.mk (Ideal.span {g}) (bitVecToPoly x.val)

private theorem clModToQuot_injective {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} :
    Function.Injective (@clModToQuot w g hg hdeg) := by
  intro a b hab
  rw [clModToQuot, clModToQuot, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    Ideal.mem_span_singleton] at hab
  have hmod : bitVecToPoly a.val %ₘ g = bitVecToPoly b.val %ₘ g :=
    Polynomial.modByMonic_eq_of_dvd_sub hg hab
  have hgdeg : g.degree = (w : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
  have ha : bitVecToPoly a.val %ₘ g = bitVecToPoly a.val := by
    rw [Polynomial.modByMonic_eq_self_iff hg, hgdeg]
    exact bitVecToPoly_degree_lt a.val
  have hb : bitVecToPoly b.val %ₘ g = bitVecToPoly b.val := by
    rw [Polynomial.modByMonic_eq_self_iff hg, hgdeg]
    exact bitVecToPoly_degree_lt b.val
  rw [ha, hb, bitVecToPoly_eq_iff] at hmod
  exact ClBitVecMod.ext hmod

private theorem clModToQuot_zero {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} :
    @clModToQuot w g hg hdeg ⟨0#w⟩ = 0 := by
  simp [clModToQuot]

private theorem clModToQuot_one {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} :
    @clModToQuot w g hg hdeg ⟨polyToBitVec w 1⟩ = 1 := by
  rw [clModToQuot, bitVecToPoly_polyToBitVec]
  by_cases hw : w = 0
  · subst hw
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg hdeg
    have hsub : (1 : Polynomial (ZMod 2)) %ₘ (Polynomial.X ^ 0) - 1 ∈ Ideal.span {g} := by
      rw [hg1, Ideal.span_singleton_one]
      trivial
    change Ideal.Quotient.mk (Ideal.span {g}) _ = Ideal.Quotient.mk (Ideal.span {g}) 1
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact hsub
  · have hdeg1 :
        (1 : Polynomial (ZMod 2)).degree < (Polynomial.X ^ w : Polynomial (ZMod 2)).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)
    rw [(Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow w)).mpr hdeg1]
    rfl

private theorem clModToQuot_xor {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a b : ClBitVecMod g hg hdeg) :
    @clModToQuot w g hg hdeg ⟨a.val ^^^ b.val⟩ = clModToQuot a + clModToQuot b := by
  simp [clModToQuot, map_add]

private theorem clModToQuot_clmulMod {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a b : ClBitVecMod g hg hdeg) :
    @clModToQuot w g hg hdeg ⟨clmulMod g a.val b.val⟩ = clModToQuot a * clModToQuot b := by
  rw [clModToQuot, bitVecToPoly_clmulMod hg hdeg]
  have hsub : (bitVecToPoly a.val * bitVecToPoly b.val) %ₘ g -
      bitVecToPoly a.val * bitVecToPoly b.val ∈ Ideal.span {g} := by
    rw [Ideal.mem_span_singleton]
    have hcalc : (bitVecToPoly a.val * bitVecToPoly b.val) %ₘ g -
        bitVecToPoly a.val * bitVecToPoly b.val =
        -(g * ((bitVecToPoly a.val * bitVecToPoly b.val) /ₘ g)) := by
      calc (bitVecToPoly a.val * bitVecToPoly b.val) %ₘ g -
            bitVecToPoly a.val * bitVecToPoly b.val
          = (bitVecToPoly a.val * bitVecToPoly b.val) %ₘ g -
              ((bitVecToPoly a.val * bitVecToPoly b.val) %ₘ g +
                g * ((bitVecToPoly a.val * bitVecToPoly b.val) /ₘ g)) := by
              rw [Polynomial.modByMonic_add_div]
        _ = -(g * ((bitVecToPoly a.val * bitVecToPoly b.val) /ₘ g)) := by ring
    rw [hcalc]
    exact dvd_neg.mpr (dvd_mul_right g _)
  rw [clModToQuot, clModToQuot, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact hsub

private theorem clModToQuot_neg_self {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a : ClBitVecMod g hg hdeg) :
    -@clModToQuot w g hg hdeg a = clModToQuot a := by
  rw [clModToQuot, ← map_neg, zmod2_poly_neg_eq]

noncomputable instance ClBitVecMod.instCommRing {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) : CommRing (ClBitVecMod g hg hdeg) where
  zero := ⟨0#w⟩
  one := ⟨polyToBitVec w 1⟩
  add a b := ⟨a.val ^^^ b.val⟩
  neg a := a
  sub a b := ⟨a.val ^^^ b.val⟩
  mul a b := ⟨clmulMod g a.val b.val⟩
  nsmul := @nsmulRec _ ⟨⟨0#w⟩⟩ ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
  zsmul := @zsmulRec _ ⟨⟨0#w⟩⟩ ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩ ⟨id⟩
    (@nsmulRec _ ⟨⟨0#w⟩⟩ ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩)
  npow := @npowRec _ ⟨⟨polyToBitVec w 1⟩⟩ ⟨fun a b => ⟨clmulMod g a.val b.val⟩⟩
  add_assoc a b c := by
    apply clModToQuot_injective
    have h1 := clModToQuot_xor (⟨a.val ^^^ b.val⟩ : ClBitVecMod g hg hdeg) c
    have h2 := clModToQuot_xor a (⟨b.val ^^^ c.val⟩ : ClBitVecMod g hg hdeg)
    change clModToQuot ⟨(a.val ^^^ b.val) ^^^ c.val⟩ =
      clModToQuot ⟨a.val ^^^ (b.val ^^^ c.val)⟩
    rw [h1, h2, clModToQuot_xor a b, clModToQuot_xor b c, add_assoc]
  zero_add a := by
    apply clModToQuot_injective
    change clModToQuot ⟨0#w ^^^ a.val⟩ = clModToQuot a
    rw [clModToQuot_xor ⟨0#w⟩ a, clModToQuot_zero, zero_add]
  add_zero a := by
    apply clModToQuot_injective
    change clModToQuot ⟨a.val ^^^ 0#w⟩ = clModToQuot a
    rw [clModToQuot_xor a ⟨0#w⟩, clModToQuot_zero, add_zero]
  add_comm a b := by
    apply clModToQuot_injective
    change clModToQuot ⟨a.val ^^^ b.val⟩ = clModToQuot ⟨b.val ^^^ a.val⟩
    rw [clModToQuot_xor a b, clModToQuot_xor b a, add_comm]
  neg_add_cancel a := by
    apply clModToQuot_injective
    change clModToQuot ⟨a.val ^^^ a.val⟩ = clModToQuot ⟨0#w⟩
    rw [clModToQuot_xor a a, clModToQuot_zero]
    calc clModToQuot a + clModToQuot a
        = -clModToQuot a + clModToQuot a := by rw [clModToQuot_neg_self]
      _ = 0 := neg_add_cancel _
  sub_eq_add_neg _ _ := by rfl
  mul_assoc a b c := by
    apply clModToQuot_injective
    have h1 := clModToQuot_clmulMod (⟨clmulMod g a.val b.val⟩ : ClBitVecMod g hg hdeg) c
    have h2 := clModToQuot_clmulMod a (⟨clmulMod g b.val c.val⟩ : ClBitVecMod g hg hdeg)
    change clModToQuot ⟨clmulMod g (clmulMod g a.val b.val) c.val⟩ =
      clModToQuot ⟨clmulMod g a.val (clmulMod g b.val c.val)⟩
    rw [h1, h2, clModToQuot_clmulMod a b, clModToQuot_clmulMod b c, mul_assoc]
  one_mul a := by
    apply clModToQuot_injective
    change clModToQuot ⟨clmulMod g (polyToBitVec w 1) a.val⟩ = clModToQuot a
    rw [clModToQuot_clmulMod ⟨polyToBitVec w 1⟩ a, clModToQuot_one, one_mul]
  mul_one a := by
    apply clModToQuot_injective
    change clModToQuot ⟨clmulMod g a.val (polyToBitVec w 1)⟩ = clModToQuot a
    rw [clModToQuot_clmulMod a ⟨polyToBitVec w 1⟩, clModToQuot_one, mul_one]
  mul_comm a b := by
    apply clModToQuot_injective
    change clModToQuot ⟨clmulMod g a.val b.val⟩ = clModToQuot ⟨clmulMod g b.val a.val⟩
    rw [clModToQuot_clmulMod a b, clModToQuot_clmulMod b a, mul_comm]
  left_distrib a b c := by
    apply clModToQuot_injective
    have h1 := clModToQuot_clmulMod a (⟨b.val ^^^ c.val⟩ : ClBitVecMod g hg hdeg)
    have h2 := clModToQuot_xor (⟨clmulMod g a.val b.val⟩ : ClBitVecMod g hg hdeg)
      ⟨clmulMod g a.val c.val⟩
    change clModToQuot ⟨clmulMod g a.val (b.val ^^^ c.val)⟩ =
      clModToQuot ⟨clmulMod g a.val b.val ^^^ clmulMod g a.val c.val⟩
    rw [h1, h2, clModToQuot_xor b c, clModToQuot_clmulMod a b, clModToQuot_clmulMod a c,
      left_distrib]
  right_distrib a b c := by
    apply clModToQuot_injective
    have h1 := clModToQuot_clmulMod (⟨a.val ^^^ b.val⟩ : ClBitVecMod g hg hdeg) c
    have h2 := clModToQuot_xor (⟨clmulMod g a.val c.val⟩ : ClBitVecMod g hg hdeg)
      ⟨clmulMod g b.val c.val⟩
    change clModToQuot ⟨clmulMod g (a.val ^^^ b.val) c.val⟩ =
      clModToQuot ⟨clmulMod g a.val c.val ^^^ clmulMod g b.val c.val⟩
    rw [h1, h2, clModToQuot_xor a b, clModToQuot_clmulMod a c, clModToQuot_clmulMod b c,
      right_distrib]
  zero_mul a := by
    apply clModToQuot_injective
    change clModToQuot ⟨clmulMod g 0#w a.val⟩ = clModToQuot ⟨0#w⟩
    rw [clModToQuot_clmulMod ⟨0#w⟩ a, clModToQuot_zero, zero_mul]
  mul_zero a := by
    apply clModToQuot_injective
    change clModToQuot ⟨clmulMod g a.val 0#w⟩ = clModToQuot ⟨0#w⟩
    rw [clModToQuot_clmulMod a ⟨0#w⟩, clModToQuot_zero, mul_zero]
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  zsmul_zero' _ := by rfl
  zsmul_succ' _ _ := by rfl
  zsmul_neg' _ _ := by rfl
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl

@[simp] theorem ClBitVecMod.val_zero {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} : (0 : ClBitVecMod g hg hdeg).val = 0#w := by rfl

@[simp] theorem ClBitVecMod.val_one {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} :
    (1 : ClBitVecMod g hg hdeg).val = polyToBitVec w 1 := by rfl

@[simp] theorem ClBitVecMod.val_add {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a b : ClBitVecMod g hg hdeg) :
    (a + b).val = a.val ^^^ b.val := by rfl

@[simp] theorem ClBitVecMod.val_neg {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a : ClBitVecMod g hg hdeg) :
    (-a).val = a.val := by rfl

@[simp] theorem ClBitVecMod.val_sub {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a b : ClBitVecMod g hg hdeg) :
    (a - b).val = a.val ^^^ b.val := by rfl

@[simp] theorem ClBitVecMod.val_mul {w : ℕ} {g : Polynomial (ZMod 2)}
    {hg : g.Monic} {hdeg : g.natDegree = w} (a b : ClBitVecMod g hg hdeg) :
    (a * b).val = clmulMod g a.val b.val := by rfl

/-- Explicit ring isomorphism between `ClBitVecMod g hg hdeg` and the polynomial quotient ring
`(Polynomial (ZMod 2)) ⧸ Ideal.span {g}`. -/
noncomputable def carrylessMulGF2PolyRingIso {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) :
    ClBitVecMod g hg hdeg ≃+* (Polynomial (ZMod 2) ⧸ Ideal.span {g}) where
  toFun x := clModToQuot x
  invFun q :=
    ⟨Quotient.liftOn' q (fun p => polyToBitVec w (p %ₘ g)) (fun p₁ p₂ hrel => by
      have hsub : p₁ - p₂ ∈ Ideal.span {g} := by simpa [Submodule.quotientRel_def] using hrel
      rw [Ideal.mem_span_singleton] at hsub
      rw [Polynomial.modByMonic_eq_of_dvd_sub hg hsub])⟩
  left_inv x := by
    apply clModToQuot_injective
    have hgdeg : g.degree = (w : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
    have hself : bitVecToPoly x.val %ₘ g = bitVecToPoly x.val := by
      rw [Polynomial.modByMonic_eq_self_iff hg, hgdeg]
      exact bitVecToPoly_degree_lt x.val
    change clModToQuot ⟨polyToBitVec w (bitVecToPoly x.val %ₘ g)⟩ = clModToQuot x
    rw [hself, polyToBitVec_bitVecToPoly]
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h p =>
      change clModToQuot ⟨polyToBitVec w (p %ₘ g)⟩ = Ideal.Quotient.mk (Ideal.span {g}) p
      rw [clModToQuot, bitVecToPoly_polyToBitVec_modByMonic hg hdeg,
        Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
      have hcalc : p %ₘ g - p = -(g * (p /ₘ g)) := by
        calc p %ₘ g - p = p %ₘ g - (p %ₘ g + g * (p /ₘ g)) := by
              rw [Polynomial.modByMonic_add_div p g]
          _ = -(g * (p /ₘ g)) := by ring
      rw [hcalc]
      exact dvd_neg.mpr (dvd_mul_right g _)
  map_mul' a b := by
    change clModToQuot ⟨clmulMod g a.val b.val⟩ = clModToQuot a * clModToQuot b
    exact clModToQuot_clmulMod a b
  map_add' a b := by
    change clModToQuot ⟨a.val ^^^ b.val⟩ = clModToQuot a + clModToQuot b
    exact clModToQuot_xor a b

@[simp] theorem carrylessMulGF2PolyRingIso_apply {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) (x : ClBitVecMod g hg hdeg) :
    carrylessMulGF2PolyRingIso g hg hdeg x =
      Ideal.Quotient.mk (Ideal.span {g}) (bitVecToPoly x.val) := by rfl

@[simp] theorem carrylessMulGF2PolyRingIso_symm_mk {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) (p : Polynomial (ZMod 2)) :
    (carrylessMulGF2PolyRingIso g hg hdeg).symm (Ideal.Quotient.mk (Ideal.span {g}) p) =
      ⟨polyToBitVec w (p %ₘ g)⟩ := by rfl

/-- Carry-less multiplication modulo a monic degree-`w` polynomial `g ∈ 𝔽₂[X]` induces a canonical
ring isomorphism between `ClBitVecMod g hg hdeg` and `𝔽₂[X] ⧸ (g)`. -/
theorem carrylessMul_gf2Poly_ringIso {w : ℕ} (g : Polynomial (ZMod 2))
    (hg : g.Monic) (hdeg : g.natDegree = w) :
    ∃ e : ClBitVecMod g hg hdeg ≃+* (Polynomial (ZMod 2) ⧸ Ideal.span {g}),
      (∀ x : ClBitVecMod g hg hdeg,
        e x = Ideal.Quotient.mk (Ideal.span {g}) (bitVecToPoly x.val)) ∧
      (∀ p : Polynomial (ZMod 2),
        e.symm (Ideal.Quotient.mk (Ideal.span {g}) p) = ⟨polyToBitVec w (p %ₘ g)⟩) :=
  ⟨carrylessMulGF2PolyRingIso g hg hdeg,
    fun x => carrylessMulGF2PolyRingIso_apply g hg hdeg x,
    fun p => carrylessMulGF2PolyRingIso_symm_mk g hg hdeg p⟩

/-- Wrapper type equipping `BitVec w` with addition via `^^^` and truncated carry-less
multiplication `clmul` (corresponding to modulo `X ^ w`). -/
@[ext]
structure ClBitVec (w : ℕ) where
  /-- Underlying `w`-bit vector. -/
  val : BitVec w

instance ClBitVec.instDecidableEq (w : ℕ) : DecidableEq (ClBitVec w) :=
  fun a b => decidable_of_iff (a.val = b.val) ClBitVec.ext_iff.symm

private def clTruncToMod {w : ℕ} (x : ClBitVec w) :
    ClBitVecMod (Polynomial.X ^ w) (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w) :=
  ⟨x.val⟩

private theorem clTruncToMod_injective (w : ℕ) : Function.Injective (@clTruncToMod w) :=
  fun _ _ h => ClBitVec.ext (congrArg ClBitVecMod.val h)

noncomputable instance ClBitVec.instCommRing (w : ℕ) : CommRing (ClBitVec w) where
  zero := ⟨0#w⟩
  one := ⟨polyToBitVec w 1⟩
  add a b := ⟨a.val ^^^ b.val⟩
  neg a := a
  sub a b := ⟨a.val ^^^ b.val⟩
  mul a b := ⟨clmul a.val b.val⟩
  nsmul := @nsmulRec _ ⟨⟨0#w⟩⟩ ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
  zsmul := @zsmulRec _ ⟨⟨0#w⟩⟩ ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩ ⟨id⟩
    (@nsmulRec _ ⟨⟨0#w⟩⟩ ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩)
  npow := @npowRec _ ⟨⟨polyToBitVec w 1⟩⟩ ⟨fun a b => ⟨clmul a.val b.val⟩⟩
  add_assoc a b c := by
    apply clTruncToMod_injective w
    change (⟨(a.val ^^^ b.val) ^^^ c.val⟩ : ClBitVecMod _ _ _) = ⟨a.val ^^^ (b.val ^^^ c.val)⟩
    exact add_assoc (clTruncToMod a) (clTruncToMod b) (clTruncToMod c)
  zero_add a := by
    apply clTruncToMod_injective w
    change (⟨0#w ^^^ a.val⟩ : ClBitVecMod _ _ _) = ⟨a.val⟩
    exact zero_add (clTruncToMod a)
  add_zero a := by
    apply clTruncToMod_injective w
    change (⟨a.val ^^^ 0#w⟩ : ClBitVecMod _ _ _) = ⟨a.val⟩
    exact add_zero (clTruncToMod a)
  add_comm a b := by
    apply clTruncToMod_injective w
    change (⟨a.val ^^^ b.val⟩ : ClBitVecMod _ _ _) = ⟨b.val ^^^ a.val⟩
    exact add_comm (clTruncToMod a) (clTruncToMod b)
  neg_add_cancel a := by
    apply clTruncToMod_injective w
    change (⟨a.val ^^^ a.val⟩ : ClBitVecMod _ _ _) = ⟨0#w⟩
    exact neg_add_cancel (clTruncToMod a)
  sub_eq_add_neg _ _ := by rfl
  mul_assoc a b c := by
    apply clTruncToMod_injective w
    change (⟨clmul (clmul a.val b.val) c.val⟩ : ClBitVecMod _ _ _) =
      ⟨clmul a.val (clmul b.val c.val)⟩
    rw [← clmulMod_X_pow (clmul a.val b.val) c.val, ← clmulMod_X_pow a.val b.val,
      ← clmulMod_X_pow a.val (clmul b.val c.val), ← clmulMod_X_pow b.val c.val]
    exact mul_assoc (clTruncToMod a) (clTruncToMod b) (clTruncToMod c)
  one_mul a := by
    apply clTruncToMod_injective w
    change (⟨clmul (polyToBitVec w 1) a.val⟩ : ClBitVecMod _ _ _) = ⟨a.val⟩
    rw [← clmulMod_X_pow]; exact one_mul (clTruncToMod a)
  mul_one a := by
    apply clTruncToMod_injective w
    change (⟨clmul a.val (polyToBitVec w 1)⟩ : ClBitVecMod _ _ _) = ⟨a.val⟩
    rw [← clmulMod_X_pow]; exact mul_one (clTruncToMod a)
  mul_comm a b := by exact ClBitVec.ext (clmul_comm a.val b.val)
  left_distrib a b c := by
    apply clTruncToMod_injective w
    change (⟨clmul a.val (b.val ^^^ c.val)⟩ : ClBitVecMod _ _ _) =
      ⟨clmul a.val b.val ^^^ clmul a.val c.val⟩
    rw [← clmulMod_X_pow a.val (b.val ^^^ c.val), ← clmulMod_X_pow a.val b.val,
      ← clmulMod_X_pow a.val c.val]
    exact left_distrib (clTruncToMod a) (clTruncToMod b) (clTruncToMod c)
  right_distrib a b c := by
    apply clTruncToMod_injective w
    change (⟨clmul (a.val ^^^ b.val) c.val⟩ : ClBitVecMod _ _ _) =
      ⟨clmul a.val c.val ^^^ clmul b.val c.val⟩
    rw [← clmulMod_X_pow (a.val ^^^ b.val) c.val, ← clmulMod_X_pow a.val c.val,
      ← clmulMod_X_pow b.val c.val]
    exact right_distrib (clTruncToMod a) (clTruncToMod b) (clTruncToMod c)
  zero_mul a := by
    apply clTruncToMod_injective w
    change (⟨clmul 0#w a.val⟩ : ClBitVecMod _ _ _) = ⟨0#w⟩
    rw [← clmulMod_X_pow]; exact zero_mul (clTruncToMod a)
  mul_zero a := by
    apply clTruncToMod_injective w
    change (⟨clmul a.val 0#w⟩ : ClBitVecMod _ _ _) = ⟨0#w⟩
    rw [← clmulMod_X_pow]; exact mul_zero (clTruncToMod a)
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  zsmul_zero' _ := by rfl
  zsmul_succ' _ _ := by rfl
  zsmul_neg' _ _ := by rfl
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl

@[simp] theorem ClBitVec.val_zero (w : ℕ) : (0 : ClBitVec w).val = 0#w := by rfl

@[simp] theorem ClBitVec.val_one (w : ℕ) : (1 : ClBitVec w).val = polyToBitVec w 1 := by rfl

@[simp] theorem ClBitVec.val_add {w : ℕ} (a b : ClBitVec w) : (a + b).val = a.val ^^^ b.val := by
  rfl

@[simp] theorem ClBitVec.val_neg {w : ℕ} (a : ClBitVec w) : (-a).val = a.val := by rfl

@[simp] theorem ClBitVec.val_sub {w : ℕ} (a b : ClBitVec w) : (a - b).val = a.val ^^^ b.val := by
  rfl

@[simp] theorem ClBitVec.val_mul {w : ℕ} (a b : ClBitVec w) : (a * b).val = clmul a.val b.val := by
  rfl

/-- Explicit ring isomorphism between truncated carry-less bit-vectors `ClBitVec w` and
`(Polynomial (ZMod 2)) ⧸ Ideal.span {Polynomial.X ^ w}`. -/
noncomputable def carrylessMulTruncRingIso (w : ℕ) :
    ClBitVec w ≃+*
      (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ w : Polynomial (ZMod 2))}) where
  toFun x := carrylessMulGF2PolyRingIso (Polynomial.X ^ w)
    (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w) ⟨x.val⟩
  invFun q := ⟨((carrylessMulGF2PolyRingIso (Polynomial.X ^ w)
    (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w)).symm q).val⟩
  left_inv x := ClBitVec.ext (congrArg ClBitVecMod.val
    ((carrylessMulGF2PolyRingIso (Polynomial.X ^ w)
      (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w)).left_inv ⟨x.val⟩))
  right_inv q := (carrylessMulGF2PolyRingIso (Polynomial.X ^ w)
    (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w)).right_inv q
  map_mul' a b := by
    have hm := (carrylessMulGF2PolyRingIso (Polynomial.X ^ w)
      (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w)).map_mul ⟨a.val⟩ ⟨b.val⟩
    change carrylessMulGF2PolyRingIso _ _ _ ⟨clmul a.val b.val⟩ = _
    rw [← clmulMod_X_pow]; exact hm
  map_add' a b := (carrylessMulGF2PolyRingIso (Polynomial.X ^ w)
    (Polynomial.monic_X_pow w) (Polynomial.natDegree_X_pow w)).map_add ⟨a.val⟩ ⟨b.val⟩

@[simp] theorem carrylessMulTruncRingIso_apply (w : ℕ) (x : ClBitVec w) :
    carrylessMulTruncRingIso w x =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ w : Polynomial (ZMod 2))})
        (bitVecToPoly x.val) := by rfl

@[simp] theorem carrylessMulTruncRingIso_symm_mk (w : ℕ) (p : Polynomial (ZMod 2)) :
    (carrylessMulTruncRingIso w).symm
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ w : Polynomial (ZMod 2))}) p) =
      ⟨polyToBitVec w p⟩ := by
  change (⟨((carrylessMulGF2PolyRingIso (Polynomial.X ^ w) (Polynomial.monic_X_pow w)
      (Polynomial.natDegree_X_pow w)).symm
        (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ w}) p)).val⟩ : ClBitVec w) =
    ⟨polyToBitVec w p⟩
  rw [carrylessMulGF2PolyRingIso_symm_mk, polyToBitVec_modByMonic_X_pow]

/-! ## Section 2: Cyclic Redundancy Check (CRC) Error Detection -/

/-- CRC remainder polynomial `(m * X ^ g.natDegree) %ₘ g`. -/
noncomputable def crcRemainder (g m : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  (m * Polynomial.X ^ g.natDegree) %ₘ g

theorem crcRemainder_def (g m : Polynomial (ZMod 2)) :
    crcRemainder g m = (m * Polynomial.X ^ g.natDegree) %ₘ g := by rfl

/-- Systematic CRC codeword `m * X ^ g.natDegree + crcRemainder g m`. -/
noncomputable def crcEncode (g m : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  m * Polynomial.X ^ g.natDegree + crcRemainder g m

theorem crcEncode_def (g m : Polynomial (ZMod 2)) :
    crcEncode g m = m * Polynomial.X ^ g.natDegree + crcRemainder g m := by rfl

/-- CRC syndrome `c %ₘ g` of a received polynomial `c`. -/
noncomputable def crcSyndrome (g c : Polynomial (ZMod 2)) : Polynomial (ZMod 2) := c %ₘ g

theorem crcSyndrome_def (g c : Polynomial (ZMod 2)) : crcSyndrome g c = c %ₘ g := by rfl

/-- Bit-vector CRC remainder of a `k`-bit message relative to generator `g`. -/
noncomputable def crcRemainderBV {k : ℕ} (g : Polynomial (ZMod 2)) (m : BitVec k) :
    BitVec g.natDegree := polyToBitVec g.natDegree (crcRemainder g (bitVecToPoly m))

/-- Bit-vector systematic CRC codeword of length `k + g.natDegree`. -/
noncomputable def crcEncodeBV {k : ℕ} (g : Polynomial (ZMod 2)) (m : BitVec k) :
    BitVec (k + g.natDegree) := polyToBitVec (k + g.natDegree) (crcEncode g (bitVecToPoly m))

/-- Bit-vector CRC syndrome of an `n`-bit received frame relative to generator `g`. -/
noncomputable def crcSyndromeBV {n : ℕ} (g : Polynomial (ZMod 2)) (c : BitVec n) :
    BitVec g.natDegree := polyToBitVec g.natDegree (crcSyndrome g (bitVecToPoly c))

theorem crcRemainderBV_def {k : ℕ} (g : Polynomial (ZMod 2)) (m : BitVec k) :
    crcRemainderBV g m = polyToBitVec g.natDegree (crcRemainder g (bitVecToPoly m)) := by rfl

theorem crcEncodeBV_def {k : ℕ} (g : Polynomial (ZMod 2)) (m : BitVec k) :
    crcEncodeBV g m = polyToBitVec (k + g.natDegree) (crcEncode g (bitVecToPoly m)) := by rfl

theorem crcSyndromeBV_def {n : ℕ} (g : Polynomial (ZMod 2)) (c : BitVec n) :
    crcSyndromeBV g c = polyToBitVec g.natDegree (crcSyndrome g (bitVecToPoly c)) := by rfl

@[simp]
theorem crcSyndrome_crcEncode {g : Polynomial (ZMod 2)} (hg : g.Monic) (m : Polynomial (ZMod 2)) :
    crcSyndrome g (crcEncode g m) = 0 := by
  rw [crcSyndrome, crcEncode, crcRemainder, Polynomial.add_modByMonic,
    modByMonic_modByMonic_self hg, zmod2_poly_add_self]

@[simp]
theorem crcSyndrome_add_error {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (m e : Polynomial (ZMod 2)) :
    crcSyndrome g (crcEncode g m + e) = e %ₘ g := by
  rw [crcSyndrome, Polynomial.add_modByMonic]
  change crcSyndrome g (crcEncode g m) + e %ₘ g = e %ₘ g
  rw [crcSyndrome_crcEncode hg m, zero_add]

theorem crcSyndrome_eq_zero_iff_dvd {g c : Polynomial (ZMod 2)} (hg : g.Monic) :
    crcSyndrome g c = 0 ↔ g ∣ c := by
  rw [crcSyndrome, Polynomial.modByMonic_eq_zero_iff_dvd hg]

theorem bitVecToPoly_crcRemainderBV {k : ℕ} {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (m : BitVec k) :
    bitVecToPoly (crcRemainderBV g m) = crcRemainder g (bitVecToPoly m) :=
  bitVecToPoly_polyToBitVec_modByMonic hg rfl _

theorem bitVecToPoly_crcEncodeBV {k : ℕ} {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (m : BitVec k) :
    bitVecToPoly (crcEncodeBV g m) = crcEncode g (bitVecToPoly m) := by
  rw [crcEncodeBV, bitVecToPoly_polyToBitVec,
    Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow (k + g.natDegree)),
    Polynomial.degree_X_pow]
  have h1 : (bitVecToPoly m * Polynomial.X ^ g.natDegree).degree <
      ((k + g.natDegree : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    by_cases hgn : g.natDegree ≤ n
    · rw [Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr (fun h => False.elim (h hgn))]
      exact bitVecToPoly_coeff_of_le m (by omega)
    · rw [Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h => False.elim (hgn h))]
  have h2 : (crcRemainder g (bitVecToPoly m)).degree < ((k + g.natDegree : ℕ) : WithBot ℕ) := by
    have hrem : (crcRemainder g (bitVecToPoly m)).degree < g.degree :=
      Polynomial.degree_modByMonic_lt _ hg
    rw [Polynomial.degree_eq_natDegree hg.ne_zero] at hrem
    exact lt_of_lt_of_le hrem (Nat.cast_le.mpr (Nat.le_add_left _ _))
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)

theorem bitVecToPoly_crcSyndromeBV {n : ℕ} {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (c : BitVec n) :
    bitVecToPoly (crcSyndromeBV g c) = crcSyndrome g (bitVecToPoly c) :=
  bitVecToPoly_polyToBitVec_modByMonic hg rfl _

@[simp]
theorem crcSyndromeBV_crcEncodeBV {k : ℕ} {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (m : BitVec k) :
    crcSyndromeBV g (crcEncodeBV g m) = 0#g.natDegree := by
  apply bitVecToPoly_injective g.natDegree
  rw [bitVecToPoly_crcSyndromeBV hg, bitVecToPoly_crcEncodeBV hg,
    crcSyndrome_crcEncode hg, bitVecToPoly_zero]

@[simp]
theorem crcSyndromeBV_xor_error {k : ℕ} {g : Polynomial (ZMod 2)} (hg : g.Monic)
    (m : BitVec k) (e : BitVec (k + g.natDegree)) :
    crcSyndromeBV g (crcEncodeBV g m ^^^ e) = crcSyndromeBV g e := by
  apply bitVecToPoly_injective g.natDegree
  rw [bitVecToPoly_crcSyndromeBV hg, bitVecToPoly_crcSyndromeBV hg, bitVecToPoly_xor,
    bitVecToPoly_crcEncodeBV hg, crcSyndrome_add_error hg, crcSyndrome]

/-- Hamming weight of a polynomial over `ZMod 2`, defined as the number of nonzero coefficients. -/
noncomputable def polyHammingWeight (e : Polynomial (ZMod 2)) : ℕ :=
  e.support.card

theorem polyHammingWeight_def (e : Polynomial (ZMod 2)) :
    polyHammingWeight e = e.support.card := by
  rfl

@[simp]
theorem polyHammingWeight_zero : polyHammingWeight 0 = 0 := by
  simp [polyHammingWeight]

@[simp]
theorem polyHammingWeight_X_pow (k : ℕ) : polyHammingWeight (Polynomial.X ^ k) = 1 := by
  simp [polyHammingWeight, Polynomial.support_X_pow]

private theorem eval_one_eq_natCast_polyHammingWeight (e : Polynomial (ZMod 2)) :
    e.eval 1 = (polyHammingWeight e : ZMod 2) := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow e]
  rw [eval_finset_sum]
  have hterm : ∀ i ∈ e.support,
      (Polynomial.C (e.coeff i) * Polynomial.X ^ i).eval (1 : ZMod 2) = 1 := by
    intro i hi
    have hne : e.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hc1 : e.coeff i = 1 := by
      rcases zmod2_eq_zero_or_one (e.coeff i) with hc | hc
      · exact False.elim (hne hc)
      · exact hc
    simp [hc1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, polyHammingWeight]

/-- Predicate asserting that `e` is a contiguous burst error of span strictly less than `b`
(length at most `b`), i.e., `e = X ^ k * q` with `q ≠ 0`, `q.natDegree < b`, and `q.coeff 0 = 1`. -/
def IsBurstError (b : ℕ) (e : Polynomial (ZMod 2)) : Prop :=
  ∃ (k : ℕ) (q : Polynomial (ZMod 2)),
    q ≠ 0 ∧ q.natDegree < b ∧ q.coeff 0 = 1 ∧ e = Polynomial.X ^ k * q

theorem isBurstError_iff (b : ℕ) (e : Polynomial (ZMod 2)) :
    IsBurstError b e ↔ ∃ (k : ℕ) (q : Polynomial (ZMod 2)),
      q ≠ 0 ∧ q.natDegree < b ∧ q.coeff 0 = 1 ∧ e = Polynomial.X ^ k * q :=
  Iff.rfl

theorem isBurstError_X_pow {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    IsBurstError b (Polynomial.X ^ k) :=
  ⟨k, 1, one_ne_zero, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hb,
    AddMonoidAlgebra.coeff_one_zero, (mul_one _).symm⟩

theorem isBurstError_self {g : Polynomial (ZMod 2)} (hg : g.Monic) (hc0 : g.coeff 0 = 1) :
    IsBurstError (g.natDegree + 1) g :=
  ⟨0, g, hg.ne_zero, Nat.lt_succ_self _, hc0, by simp⟩

private theorem zmod2_poly_X_mul_cancel {p q : Polynomial (ZMod 2)}
    (h : Polynomial.X * p = Polynomial.X * q) : p = q := by
  ext n
  have hcoeff := congrArg (fun r : Polynomial (ZMod 2) => r.coeff (n + 1)) h
  simpa [Polynomial.coeff_X_mul] using hcoeff

private theorem dvd_of_dvd_X_pow_mul {g q : Polynomial (ZMod 2)}
    (hc0 : g.coeff 0 = 1) : ∀ k : ℕ, g ∣ Polynomial.X ^ k * q → g ∣ q
  | 0, h => by simpa using h
  | k + 1, h => by
    rcases h with ⟨hpoly, hmul⟩
    have hcoeff0 : hpoly.coeff 0 = 0 := by
      have h0 : (Polynomial.X ^ (k + 1) * q).coeff 0 = (g * hpoly).coeff 0 :=
        congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hmul
      rw [Polynomial.mul_coeff_zero g hpoly, hc0, one_mul] at h0
      have hx0 : (Polynomial.X ^ (k + 1) * q).coeff 0 = 0 := by
        rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
      exact h0.symm.trans hx0
    rcases Polynomial.X_dvd_iff.mpr hcoeff0 with ⟨h', hh'⟩
    have hstep : Polynomial.X * (Polynomial.X ^ k * q) = Polynomial.X * (g * h') := by
      calc Polynomial.X * (Polynomial.X ^ k * q)
          = Polynomial.X ^ (k + 1) * q := by rw [pow_succ', mul_assoc]
        _ = g * (Polynomial.X * h') := by rw [hmul, hh']
        _ = Polynomial.X * (g * h') := by ring
    exact dvd_of_dvd_X_pow_mul hc0 k ⟨h', zmod2_poly_X_mul_cancel hstep⟩

private theorem zmod2_poly_natDegree_le_of_dvd {p q : Polynomial (ZMod 2)}
    (hpq : p ∣ q) (hq : q ≠ 0) : p.natDegree ≤ q.natDegree := by
  let _ : NoZeroDivisors (ZMod 2) := ⟨fun {a b} h => by
    fin_cases a <;> fin_cases b <;>
      first | (left; rfl) | (right; rfl) | exact False.elim (by revert h; decide)⟩
  exact Polynomial.natDegree_le_of_dvd hpq hq

theorem crcSyndrome_singleBit_ne_zero {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hdeg : 1 ≤ g.natDegree) (hc0 : g.coeff 0 = 1)
    (m : Polynomial (ZMod 2)) (k : ℕ) :
    crcSyndrome g (crcEncode g m + Polynomial.X ^ k) ≠ 0 := by
  intro hzero
  rw [crcSyndrome_add_error hg, Polynomial.modByMonic_eq_zero_iff_dvd hg] at hzero
  have h1 : g ∣ 1 := dvd_of_dvd_X_pow_mul hc0 k (by simpa using hzero)
  have hle : g.natDegree ≤ (1 : Polynomial (ZMod 2)).natDegree :=
    zmod2_poly_natDegree_le_of_dvd h1 one_ne_zero
  simp only [Polynomial.natDegree_one] at hle
  omega

theorem crcSyndrome_oddWeight_ne_zero {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hdiv : (Polynomial.X + 1) ∣ g) (m e : Polynomial (ZMod 2))
    (hodd : Odd (polyHammingWeight e)) :
    crcSyndrome g (crcEncode g m + e) ≠ 0 := by
  intro hzero
  rw [crcSyndrome_add_error hg, Polynomial.modByMonic_eq_zero_iff_dvd hg] at hzero
  have hx1 : (Polynomial.X + 1) ∣ e := dvd_trans hdiv hzero
  rcases hx1 with ⟨q, rfl⟩
  have hev : ((Polynomial.X + 1) * q).eval (1 : ZMod 2) = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_mul]
  rw [eval_one_eq_natCast_polyHammingWeight] at hev
  have hdvd2 : 2 ∣ polyHammingWeight ((Polynomial.X + 1) * q) :=
    (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp hev
  have _hmod0 : polyHammingWeight ((Polynomial.X + 1) * q) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd hdvd2
  have hmod1 : polyHammingWeight ((Polynomial.X + 1) * q) % 2 = 1 :=
    Nat.odd_iff.mp hodd
  omega

theorem crcSyndrome_burstError_ne_zero {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hc0 : g.coeff 0 = 1) (m e : Polynomial (ZMod 2))
    (he : IsBurstError g.natDegree e) :
    crcSyndrome g (crcEncode g m + e) ≠ 0 := by
  rcases he with ⟨k, q, hqne, hqdeg, _, rfl⟩
  intro hzero
  rw [crcSyndrome_add_error hg, Polynomial.modByMonic_eq_zero_iff_dvd hg] at hzero
  have hdvd : g ∣ q := dvd_of_dvd_X_pow_mul hc0 k hzero
  have hle : g.natDegree ≤ q.natDegree := zmod2_poly_natDegree_le_of_dvd hdvd hqne
  omega

/-- Combined CRC error-detection theorem: every monic generator `g` with `1 ≤ g.natDegree` and
`g.coeff 0 = 1` detects (1) all single-bit errors, (2) all odd-weight errors when `(X + 1) ∣ g`,
and (3) all contiguous burst errors of length up to `g.natDegree`. -/
theorem crcRemainder_burstError_detection {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hdeg : 1 ≤ g.natDegree) (hc0 : g.coeff 0 = 1)
    (m : Polynomial (ZMod 2)) :
    (∀ k : ℕ, crcSyndrome g (crcEncode g m + Polynomial.X ^ k) ≠ 0) ∧
    ((Polynomial.X + 1) ∣ g → ∀ e : Polynomial (ZMod 2),
      Odd (polyHammingWeight e) → crcSyndrome g (crcEncode g m + e) ≠ 0) ∧
    (∀ e : Polynomial (ZMod 2),
      IsBurstError g.natDegree e → crcSyndrome g (crcEncode g m + e) ≠ 0) :=
  ⟨fun k => crcSyndrome_singleBit_ne_zero hg hdeg hc0 m k,
   fun hdiv e hodd => crcSyndrome_oddWeight_ne_zero hg hdiv m e hodd,
   fun e he => crcSyndrome_burstError_ne_zero hg hc0 m e he⟩

/-- Burst-length sharpness: `g` itself has burst span `g.natDegree + 1` and syndrome `0`. -/
theorem crcSyndrome_burstError_sharpness {g : Polynomial (ZMod 2)}
    (hg : g.Monic) (hc0 : g.coeff 0 = 1) (m : Polynomial (ZMod 2)) :
    IsBurstError (g.natDegree + 1) g ∧ crcSyndrome g (crcEncode g m + g) = 0 := by
  refine ⟨isBurstError_self hg hc0, ?_⟩
  rw [crcSyndrome_add_error hg, Polynomial.modByMonic_eq_zero_iff_dvd hg]

private theorem xPow_add_X_add_one_spec (n : ℕ) (hn : 2 ≤ n) :
    let g : Polynomial (ZMod 2) := Polynomial.X ^ n + Polynomial.X + 1
    g.Monic ∧ g.natDegree = n ∧ g.coeff 0 = 1 := by
  intro g
  have hdeg_lt : (Polynomial.X + (1 : Polynomial (ZMod 2))).degree <
      (Polynomial.X ^ n : Polynomial (ZMod 2)).degree := by
    have h1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).degree ≤ (1 : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_add_le _ _) ?_; simp
    rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr hn)
  have heq : g = Polynomial.X ^ n + (Polynomial.X + 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]; exact (Polynomial.monic_X_pow n).add_of_left hdeg_lt
  · rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  · have hn0 : (0 : ℕ) ≠ n := by omega
    simp [g, hn0]

/-- Non-vacuity and burst-sharpness witness for `g₃ = X^3 + X + 1`. -/
private theorem crc3_generator_witness :
    let g₃ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
    g₃.Monic ∧ g₃.natDegree = 3 ∧ g₃.coeff 0 = 1 ∧
    IsBurstError 4 g₃ ∧ crcSyndrome g₃ (crcEncode g₃ (Polynomial.X ^ 2 + 1) + g₃) = 0 ∧
    (∀ k : ℕ, crcSyndrome g₃ (crcEncode g₃ (Polynomial.X ^ 2 + 1) + Polynomial.X ^ k) ≠ 0) ∧
    (∀ e : Polynomial (ZMod 2),
      IsBurstError 3 e → crcSyndrome g₃ (crcEncode g₃ (Polynomial.X ^ 2 + 1) + e) ≠ 0) := by
  intro g₃
  obtain ⟨hg3_monic, hg3_deg, hg3_c0⟩ := xPow_add_X_add_one_spec 3 (by decide)
  have hdet := crcRemainder_burstError_detection hg3_monic (by omega) hg3_c0 (Polynomial.X ^ 2 + 1)
  have hsharp := crcSyndrome_burstError_sharpness hg3_monic hg3_c0 (Polynomial.X ^ 2 + 1)
  rw [hg3_deg] at hdet hsharp
  exact ⟨hg3_monic, hg3_deg, hg3_c0, hsharp.1, hsharp.2, hdet.1, hdet.2.2⟩

/-- Non-vacuity witness for `g₄ = (X + 1)(X^3 + X + 1)` detecting odd-weight and ≤4-burst errors. -/
private theorem crc4_evenParity_witness :
    let g₄ : Polynomial (ZMod 2) := (Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X + 1)
    g₄.Monic ∧ g₄.natDegree = 4 ∧ g₄.coeff 0 = 1 ∧ (Polynomial.X + 1) ∣ g₄ ∧
    (∀ e : Polynomial (ZMod 2),
      Odd (polyHammingWeight e) → crcSyndrome g₄ (crcEncode g₄ Polynomial.X + e) ≠ 0) ∧
    (∀ e : Polynomial (ZMod 2),
      IsBurstError 4 e → crcSyndrome g₄ (crcEncode g₄ Polynomial.X + e) ≠ 0) := by
  intro g₄
  obtain ⟨hg3_monic, hg3_deg, _⟩ := xPow_add_X_add_one_spec 3 (by decide)
  have hx1_monic : (Polynomial.X + (1 : Polynomial (ZMod 2))).Monic := by
    simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
  have hg4_monic : g₄.Monic := hx1_monic.mul hg3_monic
  have hx1_deg : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree = 1 := by simp
  have hg4_deg : g₄.natDegree = 4 := by
    dsimp [g₄]
    rw [Polynomial.natDegree_mul' (by simp [hx1_monic.leadingCoeff, hg3_monic.leadingCoeff]),
      hx1_deg, hg3_deg]
  have hg4_c0 : g₄.coeff 0 = 1 := by dsimp [g₄]; rw [Polynomial.mul_coeff_zero]; simp
  have hdiv : (Polynomial.X + 1) ∣ g₄ := dvd_mul_right _ _
  have hdet := crcRemainder_burstError_detection hg4_monic (by omega) hg4_c0 Polynomial.X
  rw [hg4_deg] at hdet
  exact ⟨hg4_monic, hg4_deg, hg4_c0, hdiv, hdet.2.1 hdiv, hdet.2.2⟩

/-! ## Section 3: Dumas-Hensel 2-Adic Newton-Raphson Inversion on `BitVec w` -/

/-- One Newton--Raphson step `x * (2 - a * x)` for 2-adic inversion in `BitVec w`. -/
@[expose]
def newtonInvStep {w : ℕ} (a x : BitVec w) : BitVec w := x * (BitVec.ofNat w 2 - a * x)

theorem newtonInvStep_def {w : ℕ} (a x : BitVec w) :
    newtonInvStep a x = x * (BitVec.ofNat w 2 - a * x) := rfl

/-- Iterated Dumas--Hensel 2-adic Newton--Raphson reciprocal starting at `1`. -/
@[expose]
def newtonInvIter {w : ℕ} (a : BitVec w) : ℕ → BitVec w
  | 0 => BitVec.ofNat w 1
  | k + 1 => newtonInvStep a (newtonInvIter a k)

@[simp] theorem newtonInvIter_zero {w : ℕ} (a : BitVec w) :
    newtonInvIter a 0 = BitVec.ofNat w 1 := rfl

@[simp] theorem newtonInvIter_succ {w : ℕ} (a : BitVec w) (k : ℕ) :
    newtonInvIter a (k + 1) = newtonInvStep a (newtonInvIter a k) := rfl

/-- Parity of `a.toNat` holds if and only if bit `0` of `a` is `true`. -/
theorem odd_toNat_iff_getLsbD_zero {w : ℕ} (a : BitVec w) :
    Odd a.toNat ↔ a.getLsbD 0 = true := by
  rw [Nat.odd_iff, ← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_true_eq]

private theorem int_emod_modEq (a m : ℤ) : a % m ≡ a [ZMOD m] := by
  rw [Int.modEq_iff_dvd]; refine ⟨a / m, ?_⟩
  calc a - a % m = (a % m + m * (a / m)) - a % m := by rw [Int.emod_add_mul_ediv a m]
    _ = m * (a / m) := by ring

private theorem toNat_sub_modEq_int {w : ℕ} (u v : BitVec w) :
    ((u - v).toNat : ℤ) ≡ (u.toNat : ℤ) - (v.toNat : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  rw [Int.modEq_iff_dvd, BitVec.toNat_sub]
  have hle : v.toNat ≤ 2 ^ w := Nat.le_of_lt v.isLt
  have hcast : ((2 ^ w - v.toNat + u.toNat : ℕ) : ℤ) = (2 ^ w : ℤ) - v.toNat + u.toNat := by
    rw [Int.natCast_add, Int.ofNat_sub hle]; push_cast; rfl
  rw [Int.natCast_emod, hcast]
  have hpow : ((2 ^ w : ℕ) : ℤ) = (2 ^ w : ℤ) := by push_cast; rfl
  set S : ℤ := (2 ^ w : ℤ) - v.toNat + u.toNat
  have hrem : S % ((2 ^ w : ℕ) : ℤ) = S - (2 ^ w : ℤ) * (S / (2 ^ w : ℤ)) := by
    rw [hpow]; exact eq_sub_of_add_eq (Int.emod_add_mul_ediv S (2 ^ w : ℤ))
  refine ⟨S / (2 ^ w : ℤ) - 1, ?_⟩; rw [hrem]; dsimp [S]; ring

private theorem toNat_mul_modEq_int {w : ℕ} (u v : BitVec w) :
    ((u * v).toNat : ℤ) ≡ (u.toNat : ℤ) * (v.toNat : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  rw [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]; exact int_emod_modEq _ _

private theorem toNat_ofNat_modEq_int (w n : ℕ) :
    ((BitVec.ofNat w n).toNat : ℤ) ≡ (n : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  rw [BitVec.toNat_ofNat, Int.natCast_emod]; exact int_emod_modEq _ _

private theorem newtonInvStep_modEq_int {w : ℕ} (a x : BitVec w) :
    ((a.toNat : ℤ) * (newtonInvStep a x).toNat - 1) ≡
      -((a.toNat : ℤ) * x.toNat - 1) ^ 2 [ZMOD (2 ^ w : ℤ)] := by
  rw [newtonInvStep]
  have hmul := toNat_mul_modEq_int x (BitVec.ofNat w 2 - a * x)
  have hsub := toNat_sub_modEq_int (BitVec.ofNat w 2) (a * x)
  have hstep1 : ((BitVec.ofNat w 2 - a * x).toNat : ℤ) ≡
      2 - (a.toNat : ℤ) * x.toNat [ZMOD (2 ^ w : ℤ)] :=
    hsub.trans ((toNat_ofNat_modEq_int w 2).sub (toNat_mul_modEq_int a x))
  have hstep2 : ((x * (BitVec.ofNat w 2 - a * x)).toNat : ℤ) ≡
      (x.toNat : ℤ) * (2 - (a.toNat : ℤ) * x.toNat) [ZMOD (2 ^ w : ℤ)] :=
    hmul.trans (Int.ModEq.mul_left _ hstep1)
  have hstep3 := (Int.ModEq.mul_left (a.toNat : ℤ) hstep2).sub_right 1
  have halg : (a.toNat : ℤ) * ((x.toNat : ℤ) * (2 - (a.toNat : ℤ) * x.toNat)) - 1 =
      -((a.toNat : ℤ) * x.toNat - 1) ^ 2 := by ring
  simpa [halg] using hstep3

private theorem henselNewton_dvd_step {w : ℕ} {a : BitVec w} (ha : Odd a.toNat) :
    ∀ k : ℕ, (2 ^ (min w (2 ^ k)) : ℤ) ∣ ((a.toNat : ℤ) * (newtonInvIter a k).toNat - 1)
  | 0 => by
    simp only [pow_zero, newtonInvIter_zero, BitVec.toNat_ofNat]
    by_cases hw : w = 0
    · subst hw; simp
    · have hw1 : min w 1 = 1 := min_eq_right (Nat.pos_of_ne_zero hw)
      have h2w : 1 < 2 ^ w := Nat.one_lt_pow hw (by decide)
      rw [hw1, pow_one, Nat.mod_eq_of_lt h2w, Nat.cast_one, mul_one]
      rcases ha with ⟨t, ht⟩; exact ⟨t, by omega⟩
  | k + 1 => by
    have ih := henselNewton_dvd_step ha k
    have hm'_le_w : min w (2 ^ (k + 1)) ≤ w := min_le_left w (2 ^ (k + 1))
    have hm'_le_2m : min w (2 ^ (k + 1)) ≤ 2 * min w (2 ^ k) := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow]; rcases le_total w (2 ^ k) with hw_le | hk_le
      · rw [min_eq_left hw_le]; exact le_trans (min_le_left _ _) (by omega)
      · rw [min_eq_right hk_le]; exact min_le_right _ _
    have hdvd_w : (2 ^ (min w (2 ^ (k + 1))) : ℤ) ∣ (2 ^ w : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hm'_le_w
    have hdvd_diff : (2 ^ (min w (2 ^ (k + 1))) : ℤ) ∣
        (-((a.toNat : ℤ) * (newtonInvIter a k).toNat - 1) ^ 2) -
          ((a.toNat : ℤ) * (newtonInvIter a (k + 1)).toNat - 1) :=
      Int.modEq_iff_dvd.mp ((newtonInvStep_modEq_int a (newtonInvIter a k)).of_dvd hdvd_w)
    have hsq : (2 ^ (2 * min w (2 ^ k)) : ℤ) ∣
        ((a.toNat : ℤ) * (newtonInvIter a k).toNat - 1) ^ 2 := by
      rcases ih with ⟨q, hq⟩; refine ⟨q ^ 2, ?_⟩
      rw [hq, mul_pow, ← pow_mul, mul_comm (min w (2 ^ k)) 2]
    have hdvd_2m : (2 ^ (min w (2 ^ (k + 1))) : ℤ) ∣ (2 ^ (2 * min w (2 ^ k)) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hm'_le_2m
    have hdvd_sq := dvd_neg.mpr (dvd_trans hdvd_2m hsq)
    simpa [newtonInvIter_succ] using dvd_sub hdvd_sq hdvd_diff

/-- Modular ℕ form of the quadratic-precision congruence for `newtonInvIter`. -/
theorem oddBitVec_henselNewton_modEq_nat {w : ℕ} {a : BitVec w} (ha : Odd a.toNat) (k : ℕ) :
    (a * newtonInvIter a k).toNat % 2 ^ (min w (2 ^ k)) = 1 % 2 ^ (min w (2 ^ k)) := by
  have hdvd : (2 ^ (min w (2 ^ k)) : ℤ) ∣
      ((a.toNat : ℤ) * (newtonInvIter a k).toNat - 1) := henselNewton_dvd_step ha k
  have hmodz : ((a.toNat : ℤ) * (newtonInvIter a k).toNat) % (2 ^ (min w (2 ^ k)) : ℤ) =
      (1 : ℤ) % (2 ^ (min w (2 ^ k)) : ℤ) := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)
  have hmodn : (a.toNat * (newtonInvIter a k).toNat) % 2 ^ (min w (2 ^ k)) =
      1 % 2 ^ (min w (2 ^ k)) := by exact_mod_cast hmodz
  rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (min_le_left w (2 ^ k)))]
  exact hmodn

/-- Dumas--Hensel 2-adic Newton--Raphson multiplicative inversion on `BitVec w`:
for every odd `a : BitVec w`, the iterate `newtonInvIter a k` satisfies
`a * newtonInvIter a k ≡ 1 (mod 2 ^ min w (2 ^ k))`, achieves exact inverse once `w ≤ 2 ^ k`,
and is the unique inverse in `BitVec w`. -/
theorem oddBitVec_henselNewton_quadraticInvert {w : ℕ} {a : BitVec w} (ha : Odd a.toNat) :
    (∀ k : ℕ, (2 ^ (min w (2 ^ k)) : ℤ) ∣
      ((a.toNat : ℤ) * (newtonInvIter a k).toNat - 1)) ∧
    (∀ k : ℕ, w ≤ 2 ^ k →
      a * newtonInvIter a k = BitVec.ofNat w 1 ∧
      newtonInvIter a k * a = BitVec.ofNat w 1) ∧
    (∀ k : ℕ, w ≤ 2 ^ k →
      ∀ y : BitVec w, a * y = BitVec.ofNat w 1 ↔ y = newtonInvIter a k) := by
  have hpart2 : ∀ k : ℕ, w ≤ 2 ^ k →
      a * newtonInvIter a k = BitVec.ofNat w 1 ∧
      newtonInvIter a k * a = BitVec.ofNat w 1 := by
    intro k hk
    have hnat := oddBitVec_henselNewton_modEq_nat ha k
    rw [min_eq_left hk] at hnat
    have hax : a * newtonInvIter a k = BitVec.ofNat w 1 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
      simpa [BitVec.toNat_mul] using hnat
    exact ⟨hax, (BitVec.mul_comm a (newtonInvIter a k)).symm.trans hax⟩
  refine ⟨henselNewton_dvd_step ha, hpart2, fun k hk y => ?_⟩
  constructor
  · intro hy
    calc y = BitVec.ofNat w 1 * y := (BitVec.one_mul y).symm
      _ = (newtonInvIter a k * a) * y := by rw [(hpart2 k hk).2]
      _ = newtonInvIter a k * (a * y) := BitVec.mul_assoc _ _ _
      _ = newtonInvIter a k * BitVec.ofNat w 1 := by rw [hy]
      _ = newtonInvIter a k := BitVec.mul_one _
  · rintro rfl; exact (hpart2 k hk).1

/-- Bit-0 (`a.getLsbD 0 = true`) form of `oddBitVec_henselNewton_quadraticInvert`. -/
theorem oddBitVec_henselNewton_quadraticInvert_getLsbD {w : ℕ}
    {a : BitVec w} (ha : a.getLsbD 0 = true) :
    (∀ k : ℕ, (2 ^ (min w (2 ^ k)) : ℤ) ∣
      ((a.toNat : ℤ) * (newtonInvIter a k).toNat - 1)) ∧
    (∀ k : ℕ, w ≤ 2 ^ k →
      a * newtonInvIter a k = BitVec.ofNat w 1 ∧
      newtonInvIter a k * a = BitVec.ofNat w 1) ∧
    (∀ k : ℕ, w ≤ 2 ^ k →
      ∀ y : BitVec w, a * y = BitVec.ofNat w 1 ↔ y = newtonInvIter a k) :=
  oddBitVec_henselNewton_quadraticInvert ((odd_toNat_iff_getLsbD_zero a).mpr ha)

/-- Concrete 8-bit Dumas--Hensel witness: `5⁻¹ ≡ 205 (mod 256)` in 3 Newton steps. -/
private theorem henselNewton_bitVec8_witness :
    newtonInvIter 5#8 3 = 205#8 ∧ 5#8 * 205#8 = 1#8 := by decide

/-- Concrete `GF(16)` carry-less modular multiplication witness with `g = X^4 + X + 1`. -/
private theorem clBitVecMod_gf16_witness :
    let g : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1
    ∃ (hg : g.Monic) (hdeg : g.natDegree = 4),
      (⟨0b0010#4⟩ : ClBitVecMod g hg hdeg) * ⟨0b1000#4⟩ = ⟨0b0011#4⟩ ∧
      carrylessMulGF2PolyRingIso g hg hdeg ⟨0b0011#4⟩ =
        Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.X + 1) := by
  intro g
  obtain ⟨hg, hdeg, _⟩ := xPow_add_X_add_one_spec 4 (by decide)
  have hb4 : ∀ (v : BitVec 4), bitVecToPoly v =
      (if v.getLsbD 0 then 1 else 0) + (if v.getLsbD 1 then Polynomial.X else 0) +
      (if v.getLsbD 2 then Polynomial.X ^ 2 else 0) +
      (if v.getLsbD 3 then Polynomial.X ^ 3 else 0) := fun v => by
    rw [bitVecToPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]; simp
  have h2 : bitVecToPoly (0b0010#4) = Polynomial.X := by rw [hb4]; simp
  have h8 : bitVecToPoly (0b1000#4) = Polynomial.X ^ 3 := by rw [hb4]; simp
  have h3 : bitVecToPoly (0b0011#4) = Polynomial.X + 1 := by rw [hb4]; simp [add_comm]
  refine ⟨hg, hdeg, ?_, ?_⟩
  · apply ClBitVecMod.ext; rw [ClBitVecMod.val_mul, clmulMod_def]
    apply bitVecToPoly_injective 4; rw [bitVecToPoly_polyToBitVec_modByMonic hg hdeg, h2, h8, h3]
    have hsub : g ∣ Polynomial.X * Polynomial.X ^ 3 - (Polynomial.X + 1) := by
      refine ⟨1, ?_⟩; dsimp [g]
      have hx4 : (Polynomial.X : Polynomial (ZMod 2)) * Polynomial.X ^ 3 = Polynomial.X ^ 4 := by
        ring
      rw [hx4, mul_one, sub_eq_add_neg, zmod2_poly_neg_eq]; ring
    rw [Polynomial.modByMonic_eq_of_dvd_sub hg hsub,
      Polynomial.modByMonic_eq_self_iff hg, Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (by simp)
  · rw [carrylessMulGF2PolyRingIso_apply, h3]

end PaperLib.Data.BitVec.CarrylessHenselInverse

end
