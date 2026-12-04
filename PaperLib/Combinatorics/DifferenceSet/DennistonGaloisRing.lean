module

public import PaperLib.Combinatorics.DifferenceSet.DennistonEven
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Truncated

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.MulP

/-!
# Galois Ring `GR(4, t)` Presentation via `TruncatedWittVector 2 2 F`

This module formalizes the Galois ring `GR(4, t) ≅ W₂(F)` via Mathlib's canonical length-`2`
truncated Witt ring `TruncatedWittVector 2 2 F`, establishing:

1. **Explicit Witt coordinate arithmetic**:
   formulas for `+`, `-`, `*`, `1`, and `2 * ·` on `TruncatedWittVector 2 2 F`, the
   `2`-adic multiplication map `galoisRingTwoMul`, and the coordinate equivalence
   `lengthTwoEquivProd : TruncatedWittVector 2 2 F ≃ F × F`.
2. **Canonical quotient presentation `(ZMod 4)[X] / (Φ) ≃+* W₂(F)`**:
   `galoisRingQuotientEquiv` constructs the canonical ring isomorphism
   `(Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) ≃+* TruncatedWittVector 2 2 F` for any monic
   `Φ : (ZMod 4)[X]` whose mod-`2` reduction is irreducible with a root generating `F`.

## Main declarations

- `TruncatedWittVector.coeff_zero_add_two`, `TruncatedWittVector.coeff_one_add_two`,
  `TruncatedWittVector.coeff_zero_mul_two`, `TruncatedWittVector.coeff_one_mul_two`,
  `TruncatedWittVector.four_eq_zero_two`: explicit length-`2` characteristic-`2` Witt arithmetic.
- `TruncatedWittVector.teichmullerTwo`, `TruncatedWittVector.teichmullerSet`,
  `TruncatedWittVector.galoisRingTwoMul`, `TruncatedWittVector.two_mul_teichmullerTwo`,
  `TruncatedWittVector.existsUnique_eq_teichmullerTwo_add_two_mul`,
  `TruncatedWittVector.lengthTwoEquivProd`, `TruncatedWittVector.card_lengthTwo`:
  Teichmüller set, canonical `2`-adic decomposition, and cardinality `|W₂(F)| = |F| ^ 2`.
- `TruncatedWittVector.zmodFourRingHom`, `TruncatedWittVector.galoisRingQuotientEquiv`:
  canonical ring isomorphism
  `(Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) ≃+* TruncatedWittVector 2 2 F`.
-/

@[expose] public section

/-! ### 1. Galois Ring `GR(4, t)` via `TruncatedWittVector 2 2 F` -/

namespace TruncatedWittVector

section GaloisRingCharFour

variable {F : Type*} [CommRing F]

theorem coeff_zero_add_two (x y : TruncatedWittVector 2 2 F) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    Fin.val_zero, WittVector.add_coeff_zero]

theorem coeff_zero_mul_two (x y : TruncatedWittVector 2 2 F) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    Fin.val_zero, WittVector.mul_coeff_zero]

private lemma wittVector_add_coeff_one_charTwo (u v : WittVector 2 F) [CharP F 2] :
    (u + v).coeff 1 = u.coeff 1 + v.coeff 1 + u.coeff 0 * v.coeff 0 := by
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let U : WittVector 2 P := WittVector.mk 2 fun i ↦ MvPolynomial.X (0, i)
  let V : WittVector 2 P := WittVector.mk 2 fun i ↦ MvPolynomial.X (1, i)
  have hg : WittVector.ghostComponent (p := 2) 1 (U + V) =
      WittVector.ghostComponent (p := 2) 1 U + WittVector.ghostComponent (p := 2) 1 V :=
    map_add (WittVector.ghostComponent (p := 2) 1) U V
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, pow_zero, tsub_zero, pow_one, one_mul, tsub_self,
    Nat.cast_ofNat] at hg
  have hP : (U + V).coeff 1 = U.coeff 1 + V.coeff 1 - U.coeff 0 * V.coeff 0 := by
    have hadd0 : (U + V).coeff 0 = U.coeff 0 + V.coeff 0 := WittVector.add_coeff_zero U V
    rw [hadd0] at hg
    have h2 : (2 : P) * (U + V).coeff 1 =
        (2 : P) * (U.coeff 1 + V.coeff 1 - U.coeff 0 * V.coeff 0) := by
      linear_combination hg
    exact mul_left_cancel₀ (by norm_num : (2 : P) ≠ 0) h2
  let φ : P →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F)
    fun ik ↦ if ik.1 = 0 then u.coeff ik.2 else v.coeff ik.2
  have hφU : WittVector.map φ U = u :=
    WittVector.ext fun i ↦ by rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφV : WittVector.map φ V = v :=
    WittVector.ext fun i ↦ by rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rw [← WittVector.map_coeff, map_add (WittVector.map φ), hφU, hφV, map_sub, map_add, map_mul,
    ← WittVector.map_coeff, ← WittVector.map_coeff, ← WittVector.map_coeff, ← WittVector.map_coeff,
    hφU, hφV, CharTwo.sub_eq_add] at hev
  exact hev

theorem coeff_one_add_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + x.coeff 0 * y.coeff 0 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.coeff_truncate, WittVector.coeff_truncate, Fin.val_one, Fin.val_zero]
  exact wittVector_add_coeff_one_charTwo u v

theorem coeff_zero_neg_two [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    (-x).coeff 0 = x.coeff 0 := by
  have h0 : (x + -x).coeff 0 = 0 := by rw [add_neg_cancel, coeff_zero]
  rw [coeff_zero_add_two] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

theorem coeff_one_neg_two [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    (-x).coeff 1 = x.coeff 1 + x.coeff 0 ^ 2 := by
  have h1 : (x + -x).coeff 1 = 0 := by rw [add_neg_cancel, coeff_zero]
  rw [coeff_one_add_two, coeff_zero_neg_two, ← sq] at h1
  have h2 : (-x).coeff 1 + (x.coeff 1 + x.coeff 0 ^ 2) = 0 := by
    linear_combination h1
  exact CharTwo.add_eq_zero.mp h2

@[simp, grind =]
theorem coeff_zero_sub_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x - y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  rw [sub_eq_add_neg, coeff_zero_add_two]
  rw [coeff_zero_neg_two]

theorem coeff_one_sub_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x - y).coeff 1 = x.coeff 1 + y.coeff 1 + y.coeff 0 ^ 2 + x.coeff 0 * y.coeff 0 := by
  rw [sub_eq_add_neg, coeff_one_add_two, coeff_one_neg_two, coeff_zero_neg_two]
  ring

theorem coeff_zero_one_two : (1 : TruncatedWittVector 2 2 F).coeff 0 = 1 := by
  rw [← map_one (WittVector.truncate (p := 2) (R := F) 2), WittVector.coeff_truncate, Fin.val_zero,
    WittVector.one_coeff_zero]

theorem coeff_one_one_two : (1 : TruncatedWittVector 2 2 F).coeff 1 = 0 := by
  rw [← map_one (WittVector.truncate (p := 2) (R := F) 2), WittVector.coeff_truncate, Fin.val_one]
  exact WittVector.one_coeff_eq_of_pos (p := 2) F 1 Nat.one_pos

@[simp, grind =]
theorem coeff_zero_two_mul [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    ((2 : TruncatedWittVector 2 2 F) * x).coeff 0 = 0 := by
  rw [two_mul, coeff_zero_add_two]
  rw [CharTwo.add_self_eq_zero]

@[simp, grind =]
theorem coeff_one_two_mul [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    ((2 : TruncatedWittVector 2 2 F) * x).coeff 1 = x.coeff 0 ^ 2 := by
  rw [two_mul, coeff_one_add_two]
  rw [CharTwo.add_self_eq_zero, zero_add, sq]

theorem four_eq_zero_two [CharP F 2] : (4 : TruncatedWittVector 2 2 F) = 0 := by
  have h4 : (4 : TruncatedWittVector 2 2 F) = 2 * (2 * 1) := by norm_num
  rw [h4]
  ext i
  fin_cases i
  · change ((2 : TruncatedWittVector 2 2 F) * ((2 : TruncatedWittVector 2 2 F) * 1)).coeff 0 =
        (0 : TruncatedWittVector 2 2 F).coeff 0
    rw [coeff_zero_two_mul, coeff_zero]
  · change ((2 : TruncatedWittVector 2 2 F) * ((2 : TruncatedWittVector 2 2 F) * 1)).coeff 1 =
        (0 : TruncatedWittVector 2 2 F).coeff 1
    rw [coeff_one_two_mul, coeff_zero_two_mul, zero_pow two_ne_zero, coeff_zero]

theorem coeff_one_mul_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x * y).coeff 1 = x.coeff 0 ^ 2 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ 2 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.coeff_truncate, WittVector.coeff_truncate, Fin.val_one, Fin.val_zero]
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let U : WittVector 2 P := WittVector.mk 2 fun i ↦ MvPolynomial.X (0, i)
  let V : WittVector 2 P := WittVector.mk 2 fun i ↦ MvPolynomial.X (1, i)
  have hg : WittVector.ghostComponent (p := 2) 1 (U * V) =
      WittVector.ghostComponent (p := 2) 1 U * WittVector.ghostComponent (p := 2) 1 V :=
    map_mul (WittVector.ghostComponent (p := 2) 1) U V
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, pow_zero, tsub_zero, pow_one, one_mul, tsub_self,
    Nat.cast_ofNat] at hg
  have hP : (U * V).coeff 1 =
      U.coeff 0 ^ 2 * V.coeff 1 + U.coeff 1 * V.coeff 0 ^ 2 + 2 * U.coeff 1 * V.coeff 1 := by
    have hmul0 : (U * V).coeff 0 = U.coeff 0 * V.coeff 0 := WittVector.mul_coeff_zero U V
    rw [hmul0] at hg
    have h2 : (2 : P) * (U * V).coeff 1 =
        (2 : P) * (U.coeff 0 ^ 2 * V.coeff 1 + U.coeff 1 * V.coeff 0 ^ 2 +
          2 * U.coeff 1 * V.coeff 1) := by
      linear_combination hg
    exact mul_left_cancel₀ (by norm_num : (2 : P) ≠ 0) h2
  let φ : P →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F)
    fun ik ↦ if ik.1 = 0 then u.coeff ik.2 else v.coeff ik.2
  have hφU : WittVector.map φ U = u :=
    WittVector.ext fun i ↦ by rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφV : WittVector.map φ V = v :=
    WittVector.ext fun i ↦ by rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rw [← WittVector.map_coeff, map_mul (WittVector.map φ), hφU, hφV, map_add, map_add, map_mul,
    map_mul, map_mul, map_mul, map_pow, map_pow, map_ofNat, ← WittVector.map_coeff,
    ← WittVector.map_coeff, ← WittVector.map_coeff, ← WittVector.map_coeff, hφU, hφV] at hev
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [hev, h2, zero_mul, zero_mul, add_zero]

/-- The Teichmüller lift `F →*₀ TruncatedWittVector 2 2 F` sending `a ↦ (a, 0)`. -/
noncomputable def teichmullerTwo (a : F) : TruncatedWittVector 2 2 F :=
  WittVector.truncate 2 (WittVector.teichmuller 2 a)

lemma teichmullerTwo_def (a : F) :
    teichmullerTwo a = WittVector.truncate 2 (WittVector.teichmuller 2 a) := rfl

@[simp, grind =]
lemma coeff_zero_teichmullerTwo (a : F) : (teichmullerTwo a).coeff 0 = a := by
  rw [teichmullerTwo, WittVector.coeff_truncate, Fin.val_zero, WittVector.teichmuller_coeff_zero]

@[simp, grind =]
lemma coeff_one_teichmullerTwo (a : F) : (teichmullerTwo a).coeff 1 = 0 := by
  rw [teichmullerTwo, WittVector.coeff_truncate, Fin.val_one]
  exact WittVector.teichmuller_coeff_pos 2 a 1 Nat.one_pos

@[simp]
lemma teichmullerTwo_zero : teichmullerTwo (0 : F) = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma teichmullerTwo_one : teichmullerTwo (1 : F) = 1 := by
  ext i; fin_cases i <;> simp [coeff_zero_one_two, coeff_one_one_two]

@[simp]
lemma teichmullerTwo_mul (a b : F) :
    teichmullerTwo (a * b) = teichmullerTwo a * teichmullerTwo b := by
  rw [teichmullerTwo, teichmullerTwo, teichmullerTwo, ← map_mul, ← map_mul]

end GaloisRingCharFour

section TeichmullerSet

/-- The Teichmüller set `𝓣 = {0} ∪ range teichmullerTwo = range teichmullerTwo` in `W₂(F)`. -/
noncomputable def teichmullerSet (F : Type*) [CommRing F] :
    Set (TruncatedWittVector 2 2 F) :=
  {0} ∪ Set.range (teichmullerTwo (F := F))

end TeichmullerSet

section GaloisRingCharFour

variable {F : Type*} [CommRing F]

lemma teichmullerSet_def :
    teichmullerSet F = {0} ∪ Set.range (teichmullerTwo (F := F)) := rfl

lemma teichmullerSet_eq_range :
    teichmullerSet F = Set.range (teichmullerTwo (F := F)) := by
  ext x
  simp only [teichmullerSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    or_iff_right_iff_imp]
  rintro rfl
  exact ⟨0, teichmullerTwo_zero⟩

@[simp]
lemma mem_teichmullerSet_iff (x : TruncatedWittVector 2 2 F) :
    x ∈ teichmullerSet F ↔ x.coeff 1 = 0 := by
  rw [teichmullerSet_eq_range, Set.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ coeff_one_teichmullerTwo a, fun hx ↦ ⟨x.coeff 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hx]

/-- In `W₂(F)` over a characteristic-`2` ring `F`, `2 * teichmuller a` has coordinates
`(0, a ^ 2)`. -/
def galoisRingTwoMul (a : F) : TruncatedWittVector 2 2 F :=
  TruncatedWittVector.mk 2 ![0, a]

lemma galoisRingTwoMul_def (a : F) :
    galoisRingTwoMul a = TruncatedWittVector.mk 2 ![0, a] := rfl

@[simp, grind =]
lemma coeff_zero_galoisRingTwoMul (a : F) : (galoisRingTwoMul a).coeff 0 = 0 := rfl

@[simp, grind =]
lemma coeff_one_galoisRingTwoMul (a : F) : (galoisRingTwoMul a).coeff 1 = a := rfl

lemma two_mul_teichmullerTwo [CharP F 2] (a : F) :
    (2 : TruncatedWittVector 2 2 F) * teichmullerTwo a = galoisRingTwoMul (a ^ 2) := by
  ext i; fin_cases i
  · change ((2 : TruncatedWittVector 2 2 F) * teichmullerTwo a).coeff 0 =
        (galoisRingTwoMul (a ^ 2)).coeff 0
    rw [coeff_zero_two_mul, coeff_zero_galoisRingTwoMul]
  · change ((2 : TruncatedWittVector 2 2 F) * teichmullerTwo a).coeff 1 =
        (galoisRingTwoMul (a ^ 2)).coeff 1
    rw [coeff_one_two_mul, coeff_zero_teichmullerTwo, coeff_one_galoisRingTwoMul]

lemma two_mul_teichmuller [CharP F 2] (a : F) :
    (2 : TruncatedWittVector 2 2 F) * WittVector.truncate 2 (WittVector.teichmuller 2 a) =
      galoisRingTwoMul (a ^ 2) :=
  two_mul_teichmullerTwo a

lemma galoisRingTwoMul_add [CharP F 2] (a b : F) :
    galoisRingTwoMul (a + b) = galoisRingTwoMul a + galoisRingTwoMul b := by
  ext i; fin_cases i
  · change (galoisRingTwoMul (a + b)).coeff 0 =
        (galoisRingTwoMul a + galoisRingTwoMul b).coeff 0
    simp only [coeff_zero_add_two, coeff_zero_galoisRingTwoMul, add_zero]
  · change (galoisRingTwoMul (a + b)).coeff 1 =
        (galoisRingTwoMul a + galoisRingTwoMul b).coeff 1
    simp only [coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
      mul_zero, add_zero]

lemma galoisRingTwoMul_injective :
    Function.Injective (galoisRingTwoMul (F := F)) := fun _ _ h ↦ by
  simpa using congrArg (coeff 1) h

/-- **Canonical `2`-adic Teichmüller decomposition in `GR(4, t) = W₂(F)`**:
over any finite field `F` of characteristic `2`, every element `x : TruncatedWittVector 2 2 F` has
a unique `2`-adic expansion `x = teichmullerTwo a + 2 * teichmullerTwo b` with `(a, b) : F × F`. -/
theorem existsUnique_eq_teichmullerTwo_add_two_mul {K : Type*} [Field K] [Finite K] [CharP K 2]
    (x : TruncatedWittVector 2 2 K) :
    ∃! ab : K × K, x = teichmullerTwo ab.1 + 2 * teichmullerTwo ab.2 := by
  let _ := Fintype.ofFinite K
  have hsq : Function.Bijective (fun t : K ↦ t ^ 2) := by
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    let _ : Algebra (ZMod 2) K := (ZMod.castHom dvd_rfl K).toAlgebra
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K).bijective
  obtain ⟨b, hb⟩ := hsq.2 (x.coeff 1)
  dsimp only at hb
  refine ⟨(x.coeff 0, b), ?_, ?_⟩
  · ext i; fin_cases i
    · change x.coeff 0 = (teichmullerTwo (x.coeff 0) + 2 * teichmullerTwo b).coeff 0
      rw [coeff_zero_add_two, coeff_zero_teichmullerTwo, coeff_zero_two_mul, add_zero]
    · change x.coeff 1 = (teichmullerTwo (x.coeff 0) + 2 * teichmullerTwo b).coeff 1
      rw [coeff_one_add_two, coeff_one_teichmullerTwo, coeff_one_two_mul, coeff_zero_two_mul,
        coeff_zero_teichmullerTwo, mul_zero, zero_add, add_zero, hb]
  · rintro ⟨a', b'⟩ hx'
    have ha : a' = x.coeff 0 := by
      have h0 := congrArg (coeff 0) hx'
      rw [coeff_zero_add_two, coeff_zero_teichmullerTwo, coeff_zero_two_mul, add_zero] at h0
      exact h0.symm
    have hb' : b' = b := hsq.1 <| by
      have h1 := congrArg (coeff 1) hx'
      rw [coeff_one_add_two, coeff_one_teichmullerTwo, coeff_one_two_mul, coeff_zero_two_mul,
        coeff_zero_teichmullerTwo, mul_zero, zero_add, add_zero] at h1
      exact h1.symm.trans hb.symm
    exact Prod.ext ha hb'

/-- Canonical coordinate equivalence `TruncatedWittVector 2 2 F ≃ F × F`. -/
def lengthTwoEquivProd (F : Type*) : TruncatedWittVector 2 2 F ≃ F × F where
  toFun x := (x.coeff 0, x.coeff 1)
  invFun p := TruncatedWittVector.mk 2 ![p.1, p.2]
  left_inv x := ext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

omit [CommRing F] in
@[simp, grind =]
lemma lengthTwoEquivProd_apply (x : TruncatedWittVector 2 2 F) :
    lengthTwoEquivProd F x = (x.coeff 0, x.coeff 1) := rfl

omit [CommRing F] in
/-- Cardinality of `TruncatedWittVector 2 2 F` for finite `F`: `|W₂(F)| = |F| ^ 2`. -/
theorem card_lengthTwo [Fintype F] [Fintype (TruncatedWittVector 2 2 F)] :
    Fintype.card (TruncatedWittVector 2 2 F) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (lengthTwoEquivProd F), Fintype.card_prod, sq]

end GaloisRingCharFour

/-- Canonical ring homomorphism `ZMod 4 →+* TruncatedWittVector 2 2 F` when `[CharP F 2]`. -/
noncomputable def zmodFourRingHom (F : Type*) [CommRing F] [CharP F 2] :
    ZMod 4 →+* TruncatedWittVector 2 2 F where
  toFun a := Nat.cast (ZMod.val a)
  map_zero' := by simp
  map_one' := by rw [show ZMod.val (1 : ZMod 4) = 1 by decide, Nat.cast_one]
  map_add' a b := by
    have h4 : (4 : TruncatedWittVector 2 2 F) = 0 := four_eq_zero_two
    have hdiv := Nat.div_add_mod (a.val + b.val) 4
    rw [ZMod.val_add]
    have hcast : ((a.val + b.val : ℕ) : TruncatedWittVector 2 2 F) =
        (((a.val + b.val) % 4 : ℕ) : TruncatedWittVector 2 2 F) := by
      conv_lhs => rw [← hdiv]
      push_cast
      rw [h4, zero_mul, zero_add]
    rw [← hcast, Nat.cast_add]
  map_mul' a b := by
    have h4 : (4 : TruncatedWittVector 2 2 F) = 0 := four_eq_zero_two
    have hdiv := Nat.div_add_mod (a.val * b.val) 4
    rw [ZMod.val_mul]
    have hcast : ((a.val * b.val : ℕ) : TruncatedWittVector 2 2 F) =
        (((a.val * b.val) % 4 : ℕ) : TruncatedWittVector 2 2 F) := by
      conv_lhs => rw [← hdiv]
      push_cast
      rw [h4, zero_mul, zero_add]
    rw [← hcast, Nat.cast_mul]

lemma coeff_zero_zmodFourRingHom {F : Type*} [CommRing F] [CharP F 2] (a : ZMod 4) :
    (zmodFourRingHom F a).coeff 0 = ZMod.castHom (by decide : 2 ∣ 4) F a := by
  let φ₀ : TruncatedWittVector 2 2 F →+* F :=
    { toFun := fun x ↦ x.coeff 0
      map_one' := coeff_zero_one_two
      map_mul' := coeff_zero_mul_two
      map_zero' := coeff_zero 2 2 F 0
      map_add' := coeff_zero_add_two }
  let f : ZMod 4 →+* F := φ₀.comp (zmodFourRingHom F)
  let g : ZMod 4 →+* F := ZMod.castHom (by decide : 2 ∣ 4) F
  have hfg : f = g := Subsingleton.elim f g
  exact DFunLike.congr_fun hfg a

section GaloisRingQuotient

/-- **Canonical Galois-ring presentation `(ZMod 4)[X] / (Φ) ≃+* W₂(F)`**:
if `F` is a finite field of characteristic `2`, `Φ : (ZMod 4)[X]` is monic whose mod-`2` reduction
`Φ₂` is irreducible, and `h : W₂(F)` is a root of `Φ` whose zeroth coordinate `g = h.coeff 0`
generates `F` over `ZMod 2` (i.e. `Polynomial.aeval g : (ZMod 2)[X] →+* F` is surjective), then
evaluating `X ↦ h` induces a ring isomorphism
`((Polynomial (ZMod 4)) ⧸ Ideal.span {Φ}) ≃+* TruncatedWittVector 2 2 F`. -/
noncomputable def galoisRingQuotientEquiv {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] (Φ : Polynomial (ZMod 4)) (hΦ_monic : Φ.Monic)
    (hΦ_irred : Irreducible (Φ.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))))
    {h : TruncatedWittVector 2 2 F}
    (hh_root : Polynomial.eval₂ (zmodFourRingHom F) h Φ = 0)
    (hg_gen : Function.Surjective (Polynomial.eval₂ (algebraMap (ZMod 2) F) (h.coeff 0))) :
    (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) ≃+* TruncatedWittVector 2 2 F := by
  classical
  let ev : Polynomial (ZMod 4) →+* TruncatedWittVector 2 2 F :=
    Polynomial.eval₂RingHom (zmodFourRingHom F) h
  have hker : Ideal.span {Φ} ≤ RingHom.ker ev := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hh_root
  let ψ : (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) →+* TruncatedWittVector 2 2 F :=
    Ideal.Quotient.lift (Ideal.span {Φ}) ev hker
  have hmod2 : ∀ P : Polynomial (ZMod 4),
      (ev P).coeff 0 =
        Polynomial.eval₂ (algebraMap (ZMod 2) F) (h.coeff 0)
          (P.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, coeff_zero_add_two, hp, hq, Polynomial.map_add, Polynomial.eval₂_add]
    | monomial n a =>
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.map_monomial,
        Polynomial.eval₂_monomial, coeff_zero_mul_two, coeff_zero_zmodFourRingHom]
      have hpow : (h ^ n).coeff 0 = h.coeff 0 ^ n := by
        induction n with
        | zero => simp [coeff_zero_one_two]
        | succ n ih => rw [pow_succ, pow_succ, coeff_zero_mul_two, ih]
      rw [hpow]
      have hcast : ZMod.castHom (by decide : 2 ∣ 4) F a =
          algebraMap (ZMod 2) F (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a) := by
        let f₁ : ZMod 4 →+* F := ZMod.castHom (by decide : 2 ∣ 4) F
        let f₂ : ZMod 4 →+* F :=
          (algebraMap (ZMod 2) F).comp (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
        exact DFunLike.congr_fun (Subsingleton.elim f₁ f₂) a
      rw [hcast]
  have hsurj_ev : Function.Surjective ev := by
    have hcoeff0_surj : ∀ a : F, ∃ P : Polynomial (ZMod 4), (ev P).coeff 0 = a := by
      intro a
      obtain ⟨Q, hQ⟩ := hg_gen a
      let liftQ : Polynomial (ZMod 4) :=
        ∑ n ∈ Q.support, Polynomial.monomial n ((Q.coeff n).val : ZMod 4)
      have hmap : liftQ.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = Q := by
        dsimp [liftQ]
        rw [Polynomial.map_sum]
        ext k
        rw [Polynomial.finsetSum_coeff]
        by_cases hk : k ∈ Q.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro n _ hnk
            simp [hnk]
          · intro hnot; exact (hnot hk).elim
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.notMem_support_iff.mp hk).symm
          · intro n hn
            have hnk : n ≠ k := fun h ↦ hk (h ▸ hn)
            simp [hnk]
      refine ⟨liftQ, ?_⟩
      rw [hmod2, hmap, hQ]
    have hsq_surj : Function.Surjective (fun t : F ↦ t ^ 2) := by
      have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
      simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective.2
    intro y
    obtain ⟨P, hP⟩ := hcoeff0_surj (y.coeff 0)
    obtain ⟨b, hb⟩ := hsq_surj (y.coeff 1 + (ev P).coeff 1)
    obtain ⟨Q, hQ⟩ := hcoeff0_surj b
    refine ⟨P + 2 * Q, ?_⟩
    ext i
    fin_cases i
    · change (ev (P + 2 * Q)).coeff 0 = y.coeff 0
      rw [map_add, map_mul, map_ofNat, coeff_zero_add_two]
      have h20 : ((2 : TruncatedWittVector 2 2 F) * ev Q).coeff 0 = 0 := by
        rw [two_mul, coeff_zero_add_two, CharTwo.add_self_eq_zero]
      rw [h20, add_zero, hP]
    · change (ev (P + 2 * Q)).coeff 1 = y.coeff 1
      rw [map_add, map_mul, map_ofNat, coeff_one_add_two]
      have h20 : ((2 : TruncatedWittVector 2 2 F) * ev Q).coeff 0 = 0 := by
        rw [two_mul, coeff_zero_add_two, CharTwo.add_self_eq_zero]
      have h21 : ((2 : TruncatedWittVector 2 2 F) * ev Q).coeff 1 = (ev Q).coeff 0 ^ 2 := by
        rw [two_mul, coeff_one_add_two, CharTwo.add_self_eq_zero, zero_add, sq]
      rw [h20, h21, mul_zero, add_zero, hQ]
      have hb' : b ^ 2 = y.coeff 1 + (ev P).coeff 1 := hb
      rw [hb']
      calc
        (ev P).coeff 1 + (y.coeff 1 + (ev P).coeff 1)
          = y.coeff 1 + ((ev P).coeff 1 + (ev P).coeff 1) := by ring
        _ = y.coeff 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨P, rfl⟩ := hsurj_ev y
    exact ⟨Ideal.Quotient.mk _ P, rfl⟩
  let d := Φ.natDegree
  have hΦ₂_root : Polynomial.eval₂ (algebraMap (ZMod 2) F) (h.coeff 0)
      (Φ.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))) = 0 := by
    rw [← hmod2, show ev Φ = 0 from hh_root, coeff_zero]
  have hΦ₂_deg : (Φ.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).natDegree = d :=
    hΦ_monic.natDegree_map _
  have hFcard : Fintype.card F = 2 ^ d := by
    let Φ₂ := Φ.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    let ev₂ : Polynomial (ZMod 2) →+* F :=
      Polynomial.eval₂RingHom (algebraMap (ZMod 2) F) (h.coeff 0)
    have hker₂ : RingHom.ker ev₂ = Ideal.span {Φ₂} := by
      have hmax : (Ideal.span {Φ₂} : Ideal (Polynomial (ZMod 2))).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hΦ_irred
      have hle : Ideal.span {Φ₂} ≤ RingHom.ker ev₂ := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hΦ₂_root
      refine (hmax.eq_of_le (fun htop ↦ ?_) hle).symm
      have h1 : (1 : Polynomial (ZMod 2)) ∈ RingHom.ker ev₂ := htop ▸ trivial
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    let eF : (Polynomial (ZMod 2) ⧸ Ideal.span {Φ₂}) ≃+* F :=
      (Ideal.quotientEquivAlgOfEq (ZMod 2) hker₂.symm).toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective hg_gen)
    have hΦ₂_monic : Φ₂.Monic := hΦ_monic.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    let pb := AdjoinRoot.powerBasis' hΦ₂_monic
    let _ : Fact (Irreducible Φ₂) := ⟨hΦ_irred⟩
    let _ : Module.Finite (ZMod 2) (AdjoinRoot Φ₂) := pb.finite
    have hdim : Module.finrank (ZMod 2) (AdjoinRoot Φ₂) = d := by
      rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hΦ₂_deg]
    have hcard_adjoin : Nat.card (AdjoinRoot Φ₂) = 2 ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdim, Nat.card_zmod]
    let eAdjoin : (Polynomial (ZMod 2) ⧸ Ideal.span {Φ₂}) ≃+* AdjoinRoot Φ₂ :=
      RingEquiv.refl _
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (eAdjoin.symm.trans eF).toEquiv]
    exact hcard_adjoin
  let _ : Fact (1 < 4) := ⟨by decide⟩
  let emb : (Fin d → ZMod 4) → (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) :=
    fun c ↦ Ideal.Quotient.mk _ (∑ i : Fin d, Polynomial.monomial i.1 (c i))
  have hemb_surj : Function.Surjective emb := by
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    let R := P %ₘ Φ
    have hPR : Ideal.Quotient.mk (Ideal.span {Φ}) P = Ideal.Quotient.mk (Ideal.span {Φ}) R := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨P /ₘ Φ, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div P Φ
      linear_combination -hdiv
    refine ⟨fun i ↦ R.coeff i.1, ?_⟩
    rw [hPR]
    dsimp only [emb]
    congr 1
    ext n
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n < d
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hne
        have hjn : j.1 ≠ n := fun h ↦ hne (Fin.ext h)
        simp [hjn]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · symm
        by_cases hR0 : R = 0
        · rw [hR0, Polynomial.coeff_zero]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hd_pos : 0 < d := by
            have hdeg := hΦ_irred.natDegree_pos
            rwa [hΦ₂_deg] at hdeg
          have hlt := Polynomial.degree_modByMonic_lt P hΦ_monic
          have hnd : R.natDegree < d := by
            rw [Polynomial.degree_eq_natDegree hR0,
              Polynomial.degree_eq_natDegree hΦ_monic.ne_zero] at hlt
            exact Nat.cast_lt.mp hlt
          omega
      · intro j _
        have hjn : j.1 ≠ n := by omega
        simp [hjn]
  let _ : Finite (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) := Finite.of_surjective emb hemb_surj
  let _ : Fintype (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) := Fintype.ofFinite _
  let _ : Fintype (TruncatedWittVector 2 2 F) := Fintype.ofEquiv (F × F) (lengthTwoEquivProd F).symm
  have hcard_le : Fintype.card (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) ≤
      Fintype.card (TruncatedWittVector 2 2 F) := by
    have h1 := Fintype.card_le_of_surjective emb hemb_surj
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 4] at h1
    rw [card_lengthTwo, hFcard, ← pow_mul, mul_comm d 2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact h1
  have hcard_ge : Fintype.card (TruncatedWittVector 2 2 F) ≤
      Fintype.card (Polynomial (ZMod 4) ⧸ Ideal.span {Φ}) :=
    Fintype.card_le_of_surjective ψ hsurj
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hsurj, le_antisymm hcard_le hcard_ge⟩
  exact RingEquiv.ofBijective ψ hbij

end GaloisRingQuotient

end TruncatedWittVector
