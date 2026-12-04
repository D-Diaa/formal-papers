module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Symmetric Polynomials and Hanson–Petridis Interpolation Coefficients on Finite Sets

Foundational finite-set symmetric polynomial API and Hanson–Petridis Vandermonde/Lagrange
interpolation coefficients over commutative rings and fields (under standard Lean axioms).

1. **Symmetric polynomials on `Finset R`**: complete homogeneous symmetric evaluations
   `PaperLib.Finset.setCompleteHomog`, integer-indexed `PaperLib.Finset.completeHomogInt`,
   elementary symmetric evaluations `PaperLib.Finset.elemSymm`, and power sums
   `PaperLib.Finset.powerSum`, together with Newton's identities and explicit low-degree formulas
   up to degree `3`.
2. **Hanson–Petridis interpolation coefficients (`PaperLib.Finset.hpCoeff`)**: Vandermonde /
   Lagrange vanishing and normalization (`PaperLib.Finset.sum_pow_mul_hpCoeff_lt`,
   `PaperLib.Finset.sum_pow_mul_hpCoeff_pred`), Vandermonde uniqueness
   (`PaperLib.Finset.eq_hpCoeff_of_sum_pow_mul_eq`), and exact evaluation of higher-degree moments
   as complete homogeneous symmetric polynomials
   (`PaperLib.Finset.sum_pow_mul_hpCoeff_eq_setCompleteHomog`,
   `PaperLib.Finset.sum_pow_mul_hpCoeff_eq_completeHomogInt`).

## Main declarations

- `PaperLib.Finset.setCompleteHomog`, `PaperLib.Finset.completeHomogInt`,
  `PaperLib.Finset.elemSymm`, `PaperLib.Finset.powerSum`.
- `PaperLib.Finset.mul_elemSymm_eq_sum`, `PaperLib.Finset.nat_mul_elemSymm_eq_sum_Icc`,
  `PaperLib.Finset.sum_antidiagonal_setCompleteHomog_mul_neg_one_pow_mul_elemSymm`,
  `PaperLib.Finset.two_mul_elemSymm_two`, `PaperLib.Finset.six_mul_elemSymm_three`,
  `PaperLib.Finset.two_mul_setCompleteHomog_two`,
  `PaperLib.Finset.six_mul_setCompleteHomog_three`.
- `PaperLib.Finset.hpCoeff`, `PaperLib.Finset.sum_pow_mul_hpCoeff_lt`,
  `PaperLib.Finset.sum_pow_mul_hpCoeff_pred`,
  `PaperLib.Finset.eq_hpCoeff_of_sum_pow_mul_eq`,
  `PaperLib.Finset.sum_pow_mul_hpCoeff_eq_setCompleteHomog`,
  `PaperLib.Finset.sum_pow_mul_hpCoeff_eq_completeHomogInt`.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

section SymmetricFinset

variable {R : Type*} [CommSemiring R]

/-! ### Complete homogeneous symmetric evaluations on a finite set -/

/-- The degree-`m` complete homogeneous symmetric polynomial evaluated on the elements of a
finite set `S : Finset R`. -/
noncomputable def setCompleteHomog (S : Finset R) (m : ℕ) : R :=
  PowerSeries.coeff m (∏ s ∈ S, PowerSeries.mk fun n => s ^ n)

/-- Defining formula of `PaperLib.Finset.setCompleteHomog` as a power-series coefficient. -/
theorem setCompleteHomog_def (S : Finset R) (m : ℕ) :
    setCompleteHomog S m = PowerSeries.coeff m (∏ s ∈ S, PowerSeries.mk fun n => s ^ n) := by
  rfl

/-- Generating function of `PaperLib.Finset.setCompleteHomog`:
`∑ m, setCompleteHomog S m * X ^ m = ∏ s ∈ S, ∑ n, s ^ n * X ^ n`. -/
theorem setCompleteHomog_eq_prod_mk (S : Finset R) :
    PowerSeries.mk (setCompleteHomog S) = ∏ s ∈ S, PowerSeries.mk fun n => s ^ n := by
  ext m
  simp [setCompleteHomog_def]

/-- `setCompleteHomog S 0 = 1` for every finite set `S`. -/
@[simp]
theorem setCompleteHomog_zero (S : Finset R) : setCompleteHomog S 0 = 1 := by
  rw [setCompleteHomog_def, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  exact Finset.prod_eq_one fun s _ => by simp

/-- On the empty set, `setCompleteHomog ∅ m` is `1` when `m = 0` and `0` otherwise. -/
@[simp]
theorem setCompleteHomog_empty (m : ℕ) :
    setCompleteHomog (∅ : Finset R) m = if m = 0 then 1 else 0 := by
  rw [setCompleteHomog_def, Finset.prod_empty, PowerSeries.coeff_one]

/-- On a singleton `{a}`, `setCompleteHomog {a} m = a ^ m`. -/
@[simp]
theorem setCompleteHomog_singleton (a : R) (m : ℕ) :
    setCompleteHomog ({a} : Finset R) m = a ^ m := by
  rw [setCompleteHomog_def, Finset.prod_singleton, PowerSeries.coeff_mk]

/-- `PaperLib.Finset.setCompleteHomog` recurrence under `Finset.cons`. -/
theorem setCompleteHomog_cons (a : R) (S : Finset R) (ha : a ∉ S) (m : ℕ) :
    setCompleteHomog (S.cons a ha) m =
      ∑ p ∈ antidiagonal m, a ^ p.1 * setCompleteHomog S p.2 := by
  rw [setCompleteHomog_def, Finset.prod_cons, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mk, setCompleteHomog_def]

/-- `setCompleteHomog S 1 = ∑ s ∈ S, s`. -/
theorem setCompleteHomog_one (S : Finset R) : setCompleteHomog S 1 = ∑ s ∈ S, s := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
    rw [setCompleteHomog_cons a S ha 1, Finset.sum_cons, ← ih]
    have hant : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hant, Finset.sum_pair (by decide)]
    simp [add_comm]

/-- Removing `0` from `S` leaves `setCompleteHomog` unchanged in every degree. -/
theorem setCompleteHomog_erase_zero [DecidableEq R] (S : Finset R) (m : ℕ) :
    setCompleteHomog (S.erase 0) m = setCompleteHomog S m := by
  by_cases h0 : (0 : R) ∈ S
  · have hzero : PowerSeries.mk (fun n => (0 : R) ^ n) = 1 := by
      ext n
      cases n <;> simp
    rw [setCompleteHomog_def, setCompleteHomog_def, ← Finset.mul_prod_erase S _ h0, hzero, one_mul]
  · rw [Finset.erase_eq_of_notMem h0]

/-- Identification of `PaperLib.Finset.setCompleteHomog` with `MvPolynomial.eval Subtype.val` of
`MvPolynomial.hsymm`. -/
theorem setCompleteHomog_eq_eval_hsymm (S : Finset R) [DecidableEq S] (m : ℕ) :
    setCompleteHomog S m =
      MvPolynomial.eval (Subtype.val : S → R) (MvPolynomial.hsymm S R m) := by
  have h := congrArg (PowerSeries.coeff m)
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (σ := S) (R := R) (S := R) Subtype.val)
  simp only [PowerSeries.coeff_mk] at h
  rw [setCompleteHomog_def, ← Finset.prod_coe_sort S]
  exact h.symm

/-- Identification of `PaperLib.Finset.setCompleteHomog` with the sum over `Sym S m`. -/
theorem setCompleteHomog_eq_sum_sym (S : Finset R) [DecidableEq S] (m : ℕ) :
    setCompleteHomog S m = ∑ s : Sym S m, ((s : Multiset S).map Subtype.val).prod := by
  rw [setCompleteHomog_eq_eval_hsymm, TauCeti.eval_hsymm]

/-- Identification of `PaperLib.Finset.setCompleteHomog` with the sum over `S.piAntidiag m`. -/
theorem setCompleteHomog_eq_sum_piAntidiag [DecidableEq R] (S : Finset R) (m : ℕ) :
    setCompleteHomog S m = ∑ γ ∈ S.piAntidiag m, ∏ s ∈ S, s ^ γ s := by
  rw [setCompleteHomog_eq_eval_hsymm, TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_nbij' (fun γ r => if hr : r ∈ S then γ ⟨r, hr⟩ else 0)
    (fun δ i => δ i.1) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    rw [Finset.mem_piAntidiag] at hγ ⊢
    refine ⟨?_, fun r hr => ?_⟩
    · rw [← hγ.1, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    · by_cases hmem : r ∈ S
      · exact hmem
      · simp [hmem] at hr
  · intro δ hδ
    rw [Finset.mem_piAntidiag] at hδ ⊢
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    rw [← hδ.1, ← Finset.sum_coe_sort S]
  · intro γ _
    ext i
    simp [i.2]
  · intro δ hδ
    rw [Finset.mem_piAntidiag] at hδ
    ext r
    by_cases hr : r ∈ S
    · simp [hr]
    · simp [hr, not_imp_comm.mp (hδ.2 r) hr]
  · intro γ _
    rw [map_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]

/-- Integer-indexed complete homogeneous symmetric polynomial evaluated on `S`, defined to be `0`
for negative integers. -/
noncomputable def completeHomogInt (S : Finset R) (m : ℤ) : R :=
  if 0 ≤ m then setCompleteHomog S m.toNat else 0

/-- Defining formula of `PaperLib.Finset.completeHomogInt`. -/
theorem completeHomogInt_def (S : Finset R) (m : ℤ) :
    completeHomogInt S m = if 0 ≤ m then setCompleteHomog S m.toNat else 0 := by rfl

/-- At a nonnegative integer `m`, `completeHomogInt S m = setCompleteHomog S m.toNat`. -/
theorem completeHomogInt_of_nonneg (S : Finset R) {m : ℤ} (hm : 0 ≤ m) :
    completeHomogInt S m = setCompleteHomog S m.toNat := by
  simp [completeHomogInt_def, hm]

/-- At a natural number cast to `ℤ`, `completeHomogInt` reduces to `setCompleteHomog`. -/
@[simp]
theorem completeHomogInt_ofNat (S : Finset R) (n : ℕ) :
    completeHomogInt S (n : ℤ) = setCompleteHomog S n := by
  simp [completeHomogInt_def]

/-- At a negative integer `m`, `completeHomogInt` vanishes. -/
@[simp]
theorem completeHomogInt_neg (S : Finset R) {m : ℤ} (hm : m < 0) :
    completeHomogInt S m = 0 := by
  simp [completeHomogInt_def, not_le.mpr hm]

/-- `completeHomogInt S 0 = 1`. -/
@[simp]
theorem completeHomogInt_zero (S : Finset R) : completeHomogInt S 0 = 1 := by
  simpa using completeHomogInt_ofNat S 0

/-! ### Elementary symmetric evaluations and power sums on a finite set -/

/-- The degree-`m` elementary symmetric polynomial evaluated on the elements of `S : Finset R`. -/
def elemSymm (S : Finset R) (m : ℕ) : R :=
  ∑ t ∈ S.powersetCard m, ∏ s ∈ t, s

/-- Defining formula of `PaperLib.Finset.elemSymm`. -/
theorem elemSymm_def (S : Finset R) (m : ℕ) :
    elemSymm S m = ∑ t ∈ S.powersetCard m, ∏ s ∈ t, s := by rfl

/-- Identification of `PaperLib.Finset.elemSymm` with `Multiset.esymm S.val m`. -/
theorem elemSymm_eq_multiset_esymm (S : Finset R) (m : ℕ) :
    elemSymm S m = S.val.esymm m := by
  simpa [elemSymm_def] using (Finset.esymm_map_val id S m).symm

/-- Identification of `PaperLib.Finset.elemSymm` with `MvPolynomial.eval Subtype.val` of
`MvPolynomial.esymm`. -/
theorem elemSymm_eq_eval_esymm (S : Finset R) (m : ℕ) :
    elemSymm S m = MvPolynomial.eval (Subtype.val : S → R) (MvPolynomial.esymm S R m) := by
  rw [elemSymm_eq_multiset_esymm]
  change S.val.esymm m = (MvPolynomial.aeval (Subtype.val : S → R)) (MvPolynomial.esymm S R m)
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  congr 1
  rw [Finset.univ_eq_attach, Finset.attach_val]
  exact (Multiset.attach_map_val S.val).symm

/-- `elemSymm S 0 = 1` for every finite set `S`. -/
@[simp]
theorem elemSymm_zero (S : Finset R) : elemSymm S 0 = 1 := by
  simp [elemSymm_def]

/-- `elemSymm S 1 = ∑ s ∈ S, s`. -/
theorem elemSymm_one (S : Finset R) : elemSymm S 1 = ∑ s ∈ S, s := by
  simp [elemSymm_def, Finset.powersetCard_one]

/-- On the empty set, `elemSymm ∅ m` is `1` when `m = 0` and `0` otherwise. -/
@[simp]
theorem elemSymm_empty (m : ℕ) :
    elemSymm (∅ : Finset R) m = if m = 0 then 1 else 0 := by
  rw [elemSymm_eq_multiset_esymm, Finset.empty_val]
  cases m with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    exact Multiset.esymm_of_card_lt (by simp)

/-- `PaperLib.Finset.elemSymm` vanishes above `S.card`. -/
theorem elemSymm_of_card_lt {S : Finset R} {m : ℕ} (hm : S.card < m) :
    elemSymm S m = 0 := by
  rw [elemSymm_eq_multiset_esymm]
  exact Multiset.esymm_of_card_lt (by simpa using hm)

/-- `elemSymm S S.card = ∏ s ∈ S, s`. -/
theorem elemSymm_card (S : Finset R) : elemSymm S S.card = ∏ s ∈ S, s := by
  simp [elemSymm_def]

/-- If `R` is a domain and `0 ∉ S`, then `elemSymm S S.card ≠ 0`. -/
theorem elemSymm_card_ne_zero_of_zero_notMem [IsDomain R] {S : Finset R} (h0 : (0 : R) ∉ S) :
    elemSymm S S.card ≠ 0 := by
  rw [elemSymm_card]
  exact Finset.prod_ne_zero_iff.mpr fun s hs hzero => h0 (hzero ▸ hs)

/-- `PaperLib.Finset.elemSymm` recurrence under `Finset.cons`. -/
theorem elemSymm_cons (a : R) (S : Finset R) (ha : a ∉ S) (m : ℕ) :
    elemSymm (S.cons a ha) (m + 1) = elemSymm S (m + 1) + a * elemSymm S m := by
  simp [elemSymm_eq_multiset_esymm, Multiset.esymm_cons]

/-- The `m`-th power sum `∑ s ∈ S, s ^ m` of a finite set `S : Finset R`. -/
def powerSum (S : Finset R) (m : ℕ) : R :=
  ∑ s ∈ S, s ^ m

/-- Defining formula of `PaperLib.Finset.powerSum`. -/
theorem powerSum_def (S : Finset R) (m : ℕ) : powerSum S m = ∑ s ∈ S, s ^ m := by rfl

/-- `powerSum S 0 = (S.card : R)`. -/
@[simp]
theorem powerSum_zero (S : Finset R) : powerSum S 0 = (S.card : R) := by
  simp [powerSum_def]

/-- `powerSum S 1 = ∑ s ∈ S, s`. -/
@[simp]
theorem powerSum_one (S : Finset R) : powerSum S 1 = ∑ s ∈ S, s := by
  simp [powerSum_def]

/-- `powerSum (∅ : Finset R) m = 0`. -/
@[simp]
theorem powerSum_empty (m : ℕ) : powerSum (∅ : Finset R) m = 0 := by
  simp [powerSum_def]

/-- `powerSum ({a} : Finset R) m = a ^ m`. -/
@[simp]
theorem powerSum_singleton (a : R) (m : ℕ) : powerSum ({a} : Finset R) m = a ^ m := by
  simp [powerSum_def]

/-- `powerSum (S.cons a ha) m = a ^ m + powerSum S m`. -/
theorem powerSum_cons (a : R) (S : Finset R) (ha : a ∉ S) (m : ℕ) :
    powerSum (S.cons a ha) m = a ^ m + powerSum S m := by
  simp [powerSum_def]

/-- `powerSum (insert a S) m = a ^ m + powerSum S m` when `a ∉ S`. -/
theorem powerSum_insert [DecidableEq R] {a : R} {S : Finset R} (ha : a ∉ S) (m : ℕ) :
    powerSum (insert a S) m = a ^ m + powerSum S m := by
  simp [powerSum_def, ha]

/-- `powerSum (S ∪ {a}) m = powerSum S m + a ^ m` when `a ∉ S`. -/
theorem powerSum_add_singleton [DecidableEq R] {a : R} {S : Finset R} (ha : a ∉ S) (m : ℕ) :
    powerSum (S ∪ {a}) m = powerSum S m + a ^ m := by
  rw [Finset.union_comm, ← Finset.insert_eq, powerSum_insert ha, add_comm]

/-- Identification of `PaperLib.Finset.powerSum` with the multiset power sum
`(S.val.map (· ^ m)).sum`. -/
theorem powerSum_eq_multiset_sum_map (S : Finset R) (m : ℕ) :
    powerSum S m = (S.val.map (· ^ m)).sum := by
  rw [powerSum_def, Finset.sum_map_val]

/-- Identification of `PaperLib.Finset.powerSum` with `MvPolynomial.eval Subtype.val` of
`MvPolynomial.psum`. -/
theorem powerSum_eq_eval_psum (S : Finset R) (m : ℕ) :
    powerSum S m = MvPolynomial.eval (Subtype.val : S → R) (MvPolynomial.psum S R m) := by
  rw [powerSum_def, MvPolynomial.psum, map_sum]
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_pow, Finset.univ_eq_attach]
  exact (Finset.sum_attach S (· ^ m)).symm

end SymmetricFinset

/-! ### Newton's identities and low-degree formulas -/

section NewtonIdentities

variable {R : Type*} [CommRing R]

/-- **Newton's identities** for a finite set `S : Finset R`:
`k * e_k(S) = (-1)^(k+1) * ∑_{a+b=k, a < k} (-1)^a * e_a(S) * p_b(S)`. -/
theorem mul_elemSymm_eq_sum (S : Finset R) (k : ℕ) :
    (k : R) * elemSymm S k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * elemSymm S a.1 * powerSum S a.2 := by
  simpa only [elemSymm_eq_multiset_esymm, powerSum_eq_multiset_sum_map] using
    Multiset.mul_esymm_eq_sum S.val k

/-- **Newton's identities** in `Icc 1 j` form:
`j * e_j(S) = ∑ i ∈ Icc 1 j, (-1)^(i-1) * e_{j-i}(S) * p_i(S)`. -/
theorem nat_mul_elemSymm_eq_sum_Icc (S : Finset R) (j : ℕ) :
    (j : R) * elemSymm S j =
      ∑ i ∈ Icc 1 j, (-1) ^ (i - 1) * elemSymm S (j - i) * powerSum S i := by
  rw [mul_elemSymm_eq_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun a => a.2) (fun i => (j - i, i)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    rw [Finset.mem_Icc]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    omega
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    ext
    · dsimp; omega
    · rfl
  · intro _ _
    rfl
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    have ha1 : a.1 = j - a.2 := by omega
    have hpos : 1 ≤ a.2 := by omega
    have hle : a.2 ≤ j := by omega
    have hpow : (-1 : R) ^ (j + 1) * (-1 : R) ^ (j - a.2) = (-1 : R) ^ (a.2 - 1) := by
      rw [← pow_add]
      have heven : (j + 1) + (j - a.2) = (a.2 - 1) + 2 * (j + 1 - a.2) := by omega
      rw [heven, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [ha1]
    linear_combination (elemSymm S (j - a.2) * powerSum S a.2) * hpow

/-- Convolution identity between `setCompleteHomog` and signed `elemSymm`:
`∑_{a+b=m} h_a(S) * (-1)^b * e_b(S) = δ_{m, 0}`. -/
theorem sum_antidiagonal_setCompleteHomog_mul_neg_one_pow_mul_elemSymm (S : Finset R) (m : ℕ) :
    ∑ p ∈ antidiagonal m, setCompleteHomog S p.1 * ((-1) ^ p.2 * elemSymm S p.2) =
      if m = 0 then 1 else 0 := by
  classical
  have h := congrArg (MvPolynomial.eval (Subtype.val : S → R))
    (TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := S) R m)
  rw [map_sum] at h
  simp only [map_mul, map_pow, map_neg, map_one,
    ← setCompleteHomog_eq_eval_hsymm, ← elemSymm_eq_eval_esymm] at h
  rw [h, apply_ite (MvPolynomial.eval (Subtype.val : S → R)), map_one, map_zero]

/-- `setCompleteHomog S 1 = powerSum S 1`. -/
theorem setCompleteHomog_one_eq_powerSum (S : Finset R) :
    setCompleteHomog S 1 = powerSum S 1 := by
  rw [setCompleteHomog_one, powerSum_one]

/-- `elemSymm S 1 = powerSum S 1`. -/
theorem elemSymm_one_eq_powerSum (S : Finset R) : elemSymm S 1 = powerSum S 1 := by
  rw [elemSymm_one, powerSum_one]

/-- `2 * e_2(S) = p_1(S)^2 - p_2(S)`. -/
theorem two_mul_elemSymm_two (S : Finset R) :
    2 * elemSymm S 2 = powerSum S 1 ^ 2 - powerSum S 2 := by
  have h := Multiset.sum_map_pow_two_eq_esymm S.val
  simp only [← elemSymm_eq_multiset_esymm, ← powerSum_eq_multiset_sum_map,
    elemSymm_one_eq_powerSum] at h
  linear_combination h

/-- `6 * e_3(S) = p_1(S)^3 - 3 * p_1(S) * p_2(S) + 2 * p_3(S)`. -/
theorem six_mul_elemSymm_three (S : Finset R) :
    6 * elemSymm S 3 = powerSum S 1 ^ 3 - 3 * powerSum S 1 * powerSum S 2 + 2 * powerSum S 3 := by
  have h2 := two_mul_elemSymm_two S
  have h3 := Multiset.sum_map_pow_three_eq_esymm S.val
  simp only [← elemSymm_eq_multiset_esymm, ← powerSum_eq_multiset_sum_map,
    elemSymm_one_eq_powerSum] at h3
  linear_combination 3 * powerSum S 1 * h2 - 2 * h3

/-- `2 * h_2(S) = p_1(S)^2 + p_2(S)`. -/
theorem two_mul_setCompleteHomog_two (S : Finset R) :
    2 * setCompleteHomog S 2 = powerSum S 1 ^ 2 + powerSum S 2 := by
  have hc := sum_antidiagonal_setCompleteHomog_mul_neg_one_pow_mul_elemSymm S 2
  have hant : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hant, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hc
  simp only [setCompleteHomog_zero, setCompleteHomog_one_eq_powerSum, elemSymm_zero,
    elemSymm_one_eq_powerSum, pow_zero, pow_one, one_mul, mul_one,
    show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hc
  have h2 := two_mul_elemSymm_two S
  linear_combination 2 * hc - h2

/-- `6 * h_3(S) = p_1(S)^3 + 3 * p_1(S) * p_2(S) + 2 * p_3(S)`. -/
theorem six_mul_setCompleteHomog_three (S : Finset R) :
    6 * setCompleteHomog S 3 =
      powerSum S 1 ^ 3 + 3 * powerSum S 1 * powerSum S 2 + 2 * powerSum S 3 := by
  have hc := sum_antidiagonal_setCompleteHomog_mul_neg_one_pow_mul_elemSymm S 3
  have hant : antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [hant, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hc
  simp only [setCompleteHomog_zero, setCompleteHomog_one_eq_powerSum, elemSymm_zero,
    elemSymm_one_eq_powerSum, pow_zero, pow_one, one_mul, mul_one,
    show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at hc
  have he2 := two_mul_elemSymm_two S
  have he3 := six_mul_elemSymm_three S
  have hh2 := two_mul_setCompleteHomog_two S
  linear_combination 6 * hc + 3 * powerSum S 1 * hh2 - 3 * powerSum S 1 * he2 + he3

section Field

variable {K : Type*} [Field K]

/-- Over a field with `2 ≠ 0`, `e_2(S) = (p_1(S)^2 - p_2(S)) / 2`. -/
theorem elemSymm_two_eq (S : Finset K) (h2 : (2 : K) ≠ 0) :
    elemSymm S 2 = (powerSum S 1 ^ 2 - powerSum S 2) / 2 :=
  eq_div_of_mul_eq h2 (by rw [mul_comm]; exact two_mul_elemSymm_two S)

/-- Over a field with `6 ≠ 0`, `e_3(S) = (p_1(S)^3 - 3 * p_1(S) * p_2(S) + 2 * p_3(S)) / 6`. -/
theorem elemSymm_three_eq (S : Finset K) (h6 : (6 : K) ≠ 0) :
    elemSymm S 3 =
      (powerSum S 1 ^ 3 - 3 * powerSum S 1 * powerSum S 2 + 2 * powerSum S 3) / 6 :=
  eq_div_of_mul_eq h6 (by rw [mul_comm]; exact six_mul_elemSymm_three S)

/-- Over a field with `2 ≠ 0`, `h_2(S) = (p_1(S)^2 + p_2(S)) / 2`. -/
theorem setCompleteHomog_two_eq (S : Finset K) (h2 : (2 : K) ≠ 0) :
    setCompleteHomog S 2 = (powerSum S 1 ^ 2 + powerSum S 2) / 2 :=
  eq_div_of_mul_eq h2 (by rw [mul_comm]; exact two_mul_setCompleteHomog_two S)

/-- Over a field with `6 ≠ 0`, `h_3(S) = (p_1(S)^3 + 3 * p_1(S) * p_2(S) + 2 * p_3(S)) / 6`. -/
theorem setCompleteHomog_three_eq (S : Finset K) (h6 : (6 : K) ≠ 0) :
    setCompleteHomog S 3 =
      (powerSum S 1 ^ 3 + 3 * powerSum S 1 * powerSum S 2 + 2 * powerSum S 3) / 6 :=
  eq_div_of_mul_eq h6 (by rw [mul_comm]; exact six_mul_setCompleteHomog_three S)

end Field

end NewtonIdentities

/-! ### Hanson–Petridis interpolation coefficients -/

section HPCoeff

variable {K : Type*} [Field K]

/-- The Hanson–Petridis interpolation coefficient `(∏ s' ∈ S.erase s, (s - s'))⁻¹` for `s ∈ S`,
and `0` for `s ∉ S`. -/
noncomputable def hpCoeff (S : Finset K) (s : K) : K :=
  let _ := Classical.decEq K
  if s ∈ S then (∏ s' ∈ S.erase s, (s - s'))⁻¹ else 0

/-- Defining formula of `PaperLib.Finset.hpCoeff`. -/
theorem hpCoeff_def [DecidableEq K] (S : Finset K) (s : K) :
    hpCoeff S s = if s ∈ S then (∏ s' ∈ S.erase s, (s - s'))⁻¹ else 0 := by
  unfold hpCoeff
  convert rfl

/-- On `s ∈ S`, `hpCoeff S s = (∏ s' ∈ S.erase s, (s - s'))⁻¹`. -/
theorem hpCoeff_of_mem [DecidableEq K] {S : Finset K} {s : K} (hs : s ∈ S) :
    hpCoeff S s = (∏ s' ∈ S.erase s, (s - s'))⁻¹ := by
  simp [hpCoeff_def, hs]

/-- On `s ∉ S`, `hpCoeff S s = 0`. -/
@[simp]
theorem hpCoeff_of_notMem {S : Finset K} {s : K} (hs : s ∉ S) : hpCoeff S s = 0 := by
  classical
  simp [hpCoeff_def, hs]

/-- On `s ∈ S`, `hpCoeff S s ≠ 0`. -/
theorem hpCoeff_ne_zero_of_mem {S : Finset K} {s : K} (hs : s ∈ S) : hpCoeff S s ≠ 0 := by
  classical
  rw [hpCoeff_of_mem hs]
  exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun s' hs' =>
    sub_ne_zero.mpr (Finset.ne_of_mem_erase hs').symm)

/-- On a singleton `{a}`, `hpCoeff ({a} : Finset K) a = 1`. -/
@[simp]
theorem hpCoeff_singleton (a : K) : hpCoeff ({a} : Finset K) a = 1 := by
  classical
  rw [hpCoeff_of_mem (Finset.mem_singleton_self a), Finset.erase_singleton,
    Finset.prod_empty, inv_one]

/-- Combined Lagrange interpolation identity: for `j < S.card`,
`∑ s ∈ S, s ^ j * hpCoeff S s = if j = S.card - 1 then 1 else 0`. -/
theorem sum_pow_mul_hpCoeff_of_lt {S : Finset K} (_hS : S.Nonempty) {j : ℕ} (hj : j < S.card) :
    ∑ s ∈ S, s ^ j * hpCoeff S s = if j = S.card - 1 then 1 else 0 := by
  classical
  have hdeg : ((Polynomial.X : Polynomial K) ^ j).degree < S.card := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hj
  have hlag := Lagrange.coeff_eq_sum (s := S) (v := id) Function.injective_id.injOn hdeg
  have hcoeff : ((Polynomial.X : Polynomial K) ^ j).coeff (S.card - 1) =
      if j = S.card - 1 then 1 else 0 := by
    rw [Polynomial.coeff_X_pow]
    by_cases h : j = S.card - 1 <;> simp [h, eq_comm]
  rw [hlag] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp [div_eq_mul_inv, hpCoeff_of_mem hs]

/-- For `j < S.card - 1`, `∑ s ∈ S, s ^ j * hpCoeff S s = 0`. -/
theorem sum_pow_mul_hpCoeff_lt {S : Finset K} (hS : S.Nonempty) {j : ℕ}
    (hj : j < S.card - 1) : ∑ s ∈ S, s ^ j * hpCoeff S s = 0 := by
  have hj' : j < S.card := lt_of_lt_of_le hj (Nat.sub_le S.card 1)
  rw [sum_pow_mul_hpCoeff_of_lt hS hj', ite_eq_right_iff]
  intro h
  exact absurd h hj.ne

/-- For nonempty `S`, `∑ s ∈ S, s ^ (S.card - 1) * hpCoeff S s = 1`. -/
theorem sum_pow_mul_hpCoeff_pred {S : Finset K} (hS : S.Nonempty) :
    ∑ s ∈ S, s ^ (S.card - 1) * hpCoeff S s = 1 := by
  have hlt : S.card - 1 < S.card := Nat.sub_lt hS.card_pos zero_lt_one
  rw [sum_pow_mul_hpCoeff_of_lt hS hlt, ite_eq_left_iff]
  intro h
  exact absurd rfl h

/-- **Vandermonde uniqueness** for Hanson–Petridis interpolation coefficients: any weight `c` on
`S` matching the first `S.card` power moments of `hpCoeff S` agrees with `hpCoeff S` on `S`. -/
theorem eq_hpCoeff_of_sum_pow_mul_eq {S : Finset K} (hS : S.Nonempty) {c : K → K}
    (hc : ∀ j < S.card, ∑ s ∈ S, s ^ j * c s = if j = S.card - 1 then 1 else 0) :
    ∀ s ∈ S, c s = hpCoeff S s := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let V : Matrix (Fin S.card) (Fin S.card) K :=
    Matrix.transpose (Matrix.vandermonde fun i : Fin S.card => (e i : K))
  have hzero : V.mulVec (fun i : Fin S.card => c (e i).1 - hpCoeff S (e i).1) = 0 := by
    ext j
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [Equiv.sum_comp e (fun s : S => (s : K) ^ (j : ℕ) * (c s - hpCoeff S s)),
      Finset.sum_coe_sort S (fun s => s ^ (j : ℕ) * (c s - hpCoeff S s))]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hc j.1 j.2, sum_pow_mul_hpCoeff_of_lt hS j.2, sub_self]
  have hinj : Function.Injective fun i : Fin S.card => (e i : K) :=
    Subtype.val_injective.comp e.injective
  have hdet : V.det ≠ 0 := by
    dsimp [V]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hinv := congrArg V⁻¹.mulVec hzero
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V (Ne.isUnit hdet), Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  intro s hs
  have hsi := congrFun hinv (e.symm ⟨s, hs⟩)
  simpa [sub_eq_zero] using hsi

private theorem sum_pow_mul_hpCoeff_eq_setCompleteHomog_of_zero_notMem {S : Finset K}
    (hS : S.Nonempty) (h0 : (0 : K) ∉ S) (m : ℕ) :
    ∑ s ∈ S, s ^ (m + S.card - 1) * hpCoeff S s = setCompleteHomog S m := by
  classical
  let P : Polynomial K :=
    ∑ s ∈ S, Polynomial.C (hpCoeff S s * s ^ (S.card - 1)) *
      ∏ s' ∈ S.erase s, (1 - Polynomial.C s' * Polynomial.X)
  have hnatDegP : P.natDegree ≤ S.card - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le S _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s hs => ?_⟩
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ s' ∈ S.erase s,
        (1 - Polynomial.C s' * Polynomial.X : Polynomial K).natDegree ≤ 1 := by
      intro s' _
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp
    calc
      ∑ s' ∈ S.erase s, (1 - Polynomial.C s' * Polynomial.X : Polynomial K).natDegree
          ≤ ∑ _s' ∈ S.erase s, 1 := Finset.sum_le_sum h1
      _ = (S.erase s).card := by simp
      _ = S.card - 1 := Finset.card_erase_of_mem hs
  have hdegP : P.degree < S.card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have hpos : 1 ≤ S.card := hS.card_pos
    exact Nat.cast_lt.mpr (by omega)
  have hdeg1 : (1 : Polynomial K).degree < S.card := by
    rw [Polynomial.degree_one, ← WithBot.coe_zero, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact hS.card_pos
  let T : Finset K := S.image Inv.inv
  have hTcard : T.card = S.card := Finset.card_image_of_injective S inv_injective
  have hP1 : P = 1 := by
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq T
      (hTcard.symm ▸ hdegP) (hTcard.symm ▸ hdeg1) fun y hy => ?_
    rw [Finset.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu0 : u ≠ 0 := fun h => h0 (h ▸ hu)
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [Finset.sum_eq_single u]
    · have hprod : ∏ s' ∈ S.erase u, (1 - s' * u⁻¹) =
          (∏ s' ∈ S.erase u, (u - s')) * (u⁻¹) ^ (S.card - 1) := by
        have hcongr : ∏ s' ∈ S.erase u, (1 - s' * u⁻¹) =
            ∏ s' ∈ S.erase u, ((u - s') * u⁻¹) := by
          refine Finset.prod_congr rfl fun s' _ => ?_
          field_simp [hu0]
        rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hu]
      rw [hprod, hpCoeff_of_mem hu]
      have hne : ∏ s' ∈ S.erase u, (u - s') ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s' hs' => sub_ne_zero.mpr (Finset.ne_of_mem_erase hs').symm
      field_simp [hu0, hne]
      rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hu0)]
    · intro s hs hsu
      have hus : u ∈ S.erase s := Finset.mem_erase.mpr ⟨hsu.symm, hu⟩
      rw [Finset.prod_eq_zero hus (by simp [hu0]), mul_zero]
    · intro h
      exact absurd hu h
  have hps : (1 : PowerSeries K) =
      ∑ s ∈ S, PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) *
        ∏ s' ∈ S.erase s, (1 - PowerSeries.C s' * PowerSeries.X) := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) hP1
    simpa only [P, map_sum, map_mul, map_prod, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using hcoe.symm
  let H : PowerSeries K := ∏ s' ∈ S, PowerSeries.mk fun n => s' ^ n
  have hmul := congrArg (H * ·) hps
  rw [mul_one, Finset.mul_sum] at hmul
  have hterm : ∀ s ∈ S,
      H * (PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) *
        ∏ s' ∈ S.erase s, (1 - PowerSeries.C s' * PowerSeries.X)) =
      PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) * PowerSeries.mk fun n => s ^ n := by
    intro s hs
    have hH : H = PowerSeries.mk (fun n => s ^ n) *
        ∏ s' ∈ S.erase s, PowerSeries.mk fun n => s' ^ n := by
      dsimp [H]
      exact (Finset.mul_prod_erase S (fun s' => PowerSeries.mk fun n => s' ^ n) hs).symm
    calc
      H * (PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) *
          ∏ s' ∈ S.erase s, (1 - PowerSeries.C s' * PowerSeries.X))
          = PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) *
              (H * ∏ s' ∈ S.erase s, (1 - PowerSeries.C s' * PowerSeries.X)) := by ring
      _ = PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) *
            (PowerSeries.mk (fun n => s ^ n) *
              ∏ s' ∈ S.erase s, (PowerSeries.mk (fun n => s' ^ n) *
                (1 - PowerSeries.C s' * PowerSeries.X))) := by
            rw [hH, mul_assoc, Finset.prod_mul_distrib]
      _ = PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) * PowerSeries.mk fun n => s ^ n := by
            congr 1
            have h1 : ∏ s' ∈ S.erase s, (PowerSeries.mk (fun n => s' ^ n) *
                (1 - PowerSeries.C s' * PowerSeries.X)) = 1 :=
              Finset.prod_eq_one fun s' _ =>
                TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one s'
            rw [h1, mul_one]
  have hEq : H = ∑ s ∈ S, PowerSeries.C (hpCoeff S s * s ^ (S.card - 1)) *
      PowerSeries.mk fun n => s ^ n := by
    rw [hmul]
    exact Finset.sum_congr rfl hterm
  have hcoeff := congrArg (PowerSeries.coeff m) hEq
  rw [← setCompleteHomog_def, map_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hexp : S.card - 1 + m = m + S.card - 1 := by
    have hpos : 1 ≤ S.card := hS.card_pos
    omega
  rw [← hexp, pow_add]
  ring

/-- **Hanson–Petridis moment formula**: for any nonempty finite set `S : Finset K` and `m : ℕ`,
`∑ s ∈ S, s ^ (m + S.card - 1) * hpCoeff S s = setCompleteHomog S m`. -/
theorem sum_pow_mul_hpCoeff_eq_setCompleteHomog {S : Finset K} (hS : S.Nonempty) (m : ℕ) :
    ∑ s ∈ S, s ^ (m + S.card - 1) * hpCoeff S s = setCompleteHomog S m := by
  classical
  by_cases h0 : (0 : K) ∈ S
  · by_cases hcard : S.card = 1
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨a, rfl⟩ := hcard
      rw [Finset.mem_singleton] at h0
      subst h0
      simp
    · have hcard2 : 2 ≤ S.card := by
        have := hS.card_pos
        omega
      let S' : Finset K := S.erase 0
      have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem h0
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have h0' : (0 : K) ∉ S' := Finset.notMem_erase 0 S
      have hsub := sum_pow_mul_hpCoeff_eq_setCompleteHomog_of_zero_notMem hS'ne h0' m
      rw [setCompleteHomog_erase_zero] at hsub
      rw [← hsub, ← Finset.add_sum_erase S _ h0]
      have hzeroTerm : (0 : K) ^ (m + S.card - 1) * hpCoeff S 0 = 0 := by
        have hexp : m + S.card - 1 ≠ 0 := by omega
        rw [zero_pow hexp, zero_mul]
      rw [hzeroTerm, zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsS : s ∈ S := Finset.erase_subset 0 S hs
      have hs0 : s ≠ 0 := Finset.ne_of_mem_erase hs
      have herase : S.erase s = insert 0 (S'.erase s) := by
        ext x
        simp only [S', Finset.mem_erase, Finset.mem_insert]
        by_cases hx0 : x = 0
        · simp [hx0, hs0.symm, h0]
        · simp [hx0]
      have hnotMem : (0 : K) ∉ S'.erase s := fun h => h0' (Finset.erase_subset s S' h)
      have hhp : hpCoeff S s = s⁻¹ * hpCoeff S' s := by
        rw [hpCoeff_of_mem hsS, hpCoeff_of_mem hs, herase, Finset.prod_insert hnotMem, sub_zero,
          mul_inv]
      have hexp : m + S.card - 1 = (m + S'.card - 1) + 1 := by omega
      rw [hhp, hexp, pow_succ]
      calc
        s ^ (m + S'.card - 1) * s * (s⁻¹ * hpCoeff S' s)
            = s ^ (m + S'.card - 1) * (s * s⁻¹) * hpCoeff S' s := by ring
        _ = s ^ (m + S'.card - 1) * hpCoeff S' s := by rw [mul_inv_cancel₀ hs0, mul_one]
  · exact sum_pow_mul_hpCoeff_eq_setCompleteHomog_of_zero_notMem hS h0 m

/-- For `S.card - 1 ≤ j`,
`∑ s ∈ S, s ^ j * hpCoeff S s = setCompleteHomog S (j - (S.card - 1))`. -/
theorem sum_pow_mul_hpCoeff_eq_setCompleteHomog_of_le {S : Finset K} (hS : S.Nonempty) {j : ℕ}
    (hj : S.card - 1 ≤ j) :
    ∑ s ∈ S, s ^ j * hpCoeff S s = setCompleteHomog S (j - (S.card - 1)) := by
  have hexp : j - (S.card - 1) + S.card - 1 = j := by
    have hpos : 1 ≤ S.card := hS.card_pos
    omega
  simpa only [hexp] using sum_pow_mul_hpCoeff_eq_setCompleteHomog hS (j - (S.card - 1))

/-- Unified Hanson–Petridis moment formula for all `j : ℕ`:
`∑ s ∈ S, s ^ j * hpCoeff S s = completeHomogInt S ((j : ℤ) - S.card + 1)`. -/
theorem sum_pow_mul_hpCoeff_eq_completeHomogInt {S : Finset K} (hS : S.Nonempty) (j : ℕ) :
    ∑ s ∈ S, s ^ j * hpCoeff S s = completeHomogInt S ((j : ℤ) - S.card + 1) := by
  by_cases hj : j < S.card - 1
  · have hneg : (j : ℤ) - S.card + 1 < 0 := by omega
    rw [sum_pow_mul_hpCoeff_lt hS hj, completeHomogInt_neg S hneg]
  · have hge : S.card - 1 ≤ j := Nat.le_of_not_lt hj
    have hpos : 1 ≤ S.card := hS.card_pos
    have hcast : ((j - (S.card - 1) : ℕ) : ℤ) = (j : ℤ) - S.card + 1 := by omega
    rw [sum_pow_mul_hpCoeff_eq_setCompleteHomog_of_le hS hge, ← hcast, completeHomogInt_ofNat]

end HPCoeff

end PaperLib.Finset

end
