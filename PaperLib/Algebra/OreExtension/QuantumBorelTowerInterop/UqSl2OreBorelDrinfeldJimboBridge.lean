/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo
public import PaperLib.Algebra.QuantumGroup.UqSl2.Generic
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.QuantumGroups.UqSl2.OreTower

import all PaperLib.Algebra.QuantumGroup.DrinfeldJimbo
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.QuantumGroups.UqSl2.PBW

/-!
# Iterated Ore Borel Tower and Rank-One Drinfeld--Jimbo Bridge for $U_q(\mathfrak{sl}_2)$

This module bridges the three canonical realizations of the quantized enveloping algebra of
$\mathfrak{sl}_2$:

1. **General-rank Drinfeld--Jimbo specialization over arbitrary fields**: for any field $F$ in any
   universe and any parameter $q \in F$, we evaluate the rank-one Cartan datum
   `DrinfeldJimbo.sl2Datum` (`qRoot`, `serreExponent`), prove general quantum Serre vanishing
   identities (including vanishing of `DrinfeldJimbo.quantumSerreTerm` for commuting arguments of
   odd degree in any characteristic via `TauCeti.quantumBinomial_symm`, rank-one specializations on
   `QuantumGroup.UqSl2 F q`, and vacuity of off-diagonal Serre relations for `[Subsingleton I]`),
   and construct the canonical $F$-algebra isomorphism
   `rankOneDrinfeldJimboAlgEquiv : QuantizedEnveloping sl2Datum q ≃ₐ[F] QuantumGroup.UqSl2 F q`
   together with counit compatibility and the complex compatibility triangle with
   `DrinfeldJimbo.uqSl2AlgEquiv` and `QuantumGroup.UqSl2.equivTauCeti`.
2. **Triangular subalgebras and Borel transport**: we define the five standard triangular
   $F$-subalgebras of `QuantumGroup.UqSl2 F q` (`genericNilpotentPosSubalgebra`,
   `genericNilpotentNegSubalgebra`, `genericCartanSubalgebra`, `genericUpperBorelSubalgebra`,
   `genericLowerBorelSubalgebra`) and prove exact `Subalgebra.map` equalities matching their
   Drinfeld--Jimbo counterparts.
3. **Iterated Ore Borel tower and twist transport**: over $\mathbb{C}$ with `q ≠ 0`, we establish
   bijectivity and injectivity of the Ore twists `TauCeti.UqSl2.sigmaF` and `TauCeti.UqSl2.sigmaE`,
   construct `oreTowerToGenericEquiv`, `oreTowerToRankOneDrinfeldJimboEquiv`,
   `lowerBorelToGenericAlgHom` (with injectivity and range equal to
   `genericLowerBorelSubalgebra q`), and bidirectional equivalences `lowerBorel_toGenericSubalgebra`
   and `lowerBorelToDrinfeldJimboBorelNegEquiv`, and transport the Ore commutation laws
   (`sigmaF_sigmaE_commutation_transport`).
4. **PBW basis transport and domain preservation**: we transport `TauCeti.UqSl2.pbwBasis` to
   `genericPbwBasis` and `rankOneDrinfeldJimboPbwBasis` with generator left-multiplication actions
   and triangular factor memberships, prove step-by-step Ore degree additivity, `NoZeroDivisors`,
   and `IsDomain` preservation across the tower, and provide concrete non-vacuity witnesses.
-/

public noncomputable section

open LaurentPolynomial
open TauCeti (OreExtension laurentEval)

namespace Algebra.UqSl2CarrierInterop

open PaperLib

universe u v w

private theorem dj_serreExponent_def {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i j : I) :
    DrinfeldJimbo.serreExponent D i j = (1 - D.cartan i j).toNat := (rfl)

private theorem dj_quantumSerreTerm_def {K : Type u} [Field K] {A : Type v} [Ring A]
    [Algebra K A] (qi : K) (m : ℕ) (x y : A) :
    DrinfeldJimbo.quantumSerreTerm qi m x y =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ r * TauCeti.quantumBinomial qi m r) • (x ^ (m - r) * y * x ^ r) := (rfl)

private theorem dj_nilpotentPosSubalgebra_def {I : Type u}
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K) :
    DrinfeldJimbo.nilpotentPosSubalgebra D q =
      Algebra.adjoin K (Set.range (DrinfeldJimbo.e D q)) := (rfl)

private theorem dj_nilpotentNegSubalgebra_def {I : Type u}
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K) :
    DrinfeldJimbo.nilpotentNegSubalgebra D q =
      Algebra.adjoin K (Set.range (DrinfeldJimbo.f D q)) := (rfl)

private theorem dj_cartanSubalgebra_def {I : Type u}
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K) :
    DrinfeldJimbo.cartanSubalgebra D q =
      Algebra.adjoin K (Set.range (DrinfeldJimbo.k D q) ∪
        Set.range (DrinfeldJimbo.kInv D q)) := (rfl)

private theorem dj_borelPosSubalgebra_def {I : Type u}
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K) :
    DrinfeldJimbo.borelPosSubalgebra D q =
      DrinfeldJimbo.nilpotentPosSubalgebra D q ⊔ DrinfeldJimbo.cartanSubalgebra D q := (rfl)

private theorem dj_borelNegSubalgebra_def {I : Type u}
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K) :
    DrinfeldJimbo.borelNegSubalgebra D q =
      DrinfeldJimbo.nilpotentNegSubalgebra D q ⊔ DrinfeldJimbo.cartanSubalgebra D q := (rfl)

/-! ### 1. Rank-one Drinfeld--Jimbo specialization and quantum Serre identities -/

section QuantumSerre

/-- On `DrinfeldJimbo.sl2Datum`, the root-scaled parameter `qRoot` equals `q`. -/
theorem qRoot_sl2Datum {F : Type u} [Field F] (q : F) (i : Unit) :
    DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum q i = q := by
  rw [DrinfeldJimbo.qRoot_def, show DrinfeldJimbo.sl2Datum.symmetrizer i = 1 from rfl, pow_one]

/-- On `DrinfeldJimbo.sl2Datum`, the Serre exponent `serreExponent` is `0`. -/
@[simp] theorem serreExponent_sl2Datum (i j : Unit) :
    DrinfeldJimbo.serreExponent DrinfeldJimbo.sl2Datum i j = 0 := by
  rw [dj_serreExponent_def]
  have h : DrinfeldJimbo.sl2Datum.cartan i j = 2 := rfl
  rw [h]
  decide

private theorem symmetrizedMatrix_sl2Datum (i j : Unit) :
    DrinfeldJimbo.sl2Datum.symmetrizedMatrix i j = 2 := by
  rw [TauCeti.SymmetrizableDatum.symmetrizedMatrix_apply]
  rfl

/-- The degree-zero quantum Serre polynomial `quantumSerreTerm qi 0 x y` evaluates to `y`. -/
@[simp] theorem quantumSerreTerm_zero {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    (qi : K) (x y : A) : DrinfeldJimbo.quantumSerreTerm qi 0 x y = y := by
  rw [dj_quantumSerreTerm_def]; simp

/-- The degree-one quantum Serre polynomial `quantumSerreTerm qi 1 x y` is `x * y - y * x`. -/
@[simp] theorem quantumSerreTerm_one {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    (qi : K) (x y : A) : DrinfeldJimbo.quantumSerreTerm qi 1 x y = x * y - y * x := by
  rw [dj_quantumSerreTerm_def]; simp [Finset.sum_range_succ, sub_eq_add_neg]

private theorem neg_one_pow_sub_add_neg_one_pow {K : Type u} [Field K] {m r : ℕ}
    (hm : Odd m) (hr : r ≤ m) : (-1 : K) ^ (m - r) + (-1 : K) ^ r = 0 := by
  have hmul : ((-1 : K) ^ (m - r) + (-1 : K) ^ r) * (-1 : K) ^ r = 0 := by
    rw [add_mul, ← pow_add, Nat.sub_add_cancel hr, hm.neg_one_pow, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, neg_add_cancel]
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero))

/-- In any `K`-algebra `A` (of arbitrary characteristic), if `x` and `y` commute and `m` is odd,
then `DrinfeldJimbo.quantumSerreTerm qi m x y = 0`. -/
theorem quantumSerreTerm_of_commute_of_odd {K : Type u} [Field K] {A : Type v} [Ring A]
    [Algebra K A] (qi : K) {m : ℕ} (hm : Odd m) {x y : A} (hxy : Commute x y) :
    DrinfeldJimbo.quantumSerreTerm qi m x y = 0 := by
  have hterm : ∀ r ∈ Finset.range (m + 1),
      ((-1 : K) ^ r * TauCeti.quantumBinomial qi m r) • (x ^ (m - r) * y * x ^ r) =
        ((-1 : K) ^ r * TauCeti.quantumBinomial qi m r) • (x ^ m * y) := by
    intro r hr
    have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_assoc, ← (hxy.pow_left r).eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [dj_quantumSerreTerm_def, Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  rcases hm with ⟨k, rfl⟩
  set f : ℕ → K := fun r ↦ (-1 : K) ^ r * TauCeti.quantumBinomial qi (2 * k + 1) r
  have hsum : ∑ r ∈ Finset.range (2 * k + 1 + 1), f r = 0 := by
    rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by ring, Finset.sum_range_add]
    have hrefl : ∑ j ∈ Finset.range (k + 1), f (k + 1 + j) =
        ∑ j ∈ Finset.range (k + 1), f (2 * k + 1 - j) := by
      rw [← Finset.sum_range_reflect (fun j ↦ f (k + 1 + j)) (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 1; omega
    rw [hrefl, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ 2 * k + 1 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    have hsym := TauCeti.quantumBinomial_symm qi hjle
    have hsign := neg_one_pow_sub_add_neg_one_pow (K := K) ⟨k, rfl⟩ hjle
    calc f j + f (2 * k + 1 - j)
        = ((-1 : K) ^ (2 * k + 1 - j) + (-1 : K) ^ j) *
            TauCeti.quantumBinomial qi (2 * k + 1) j := by simp only [f, hsym]; ring
      _ = 0 := by rw [hsign, zero_mul]
  rw [hsum, zero_smul]

/-- Self-evaluation of the rank-one quantum Serre polynomial on `QuantumGroup.UqSl2 F q` vanishes
for every odd degree `m`. -/
theorem quantumSerreTerm_rankOne_vanishes {F : Type u} [Field F] (q : F) {m : ℕ}
    (hm : Odd m) (x : QuantumGroup.UqSl2 F q) :
    DrinfeldJimbo.quantumSerreTerm (DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum q ()) m x x = 0 :=
  quantumSerreTerm_of_commute_of_odd _ hm (Commute.refl x)

/-- Rank-one quantum Serre vanishing on `QuantumGroup.UqSl2.e q` for odd `m`. -/
theorem quantumSerreTerm_rankOne_e {F : Type u} [Field F] (q : F) {m : ℕ} (hm : Odd m) :
    DrinfeldJimbo.quantumSerreTerm (DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum q ()) m
      (QuantumGroup.UqSl2.e q) (QuantumGroup.UqSl2.e q) = 0 :=
  quantumSerreTerm_rankOne_vanishes q hm (QuantumGroup.UqSl2.e q)

/-- Rank-one quantum Serre vanishing on `QuantumGroup.UqSl2.f q` for odd `m`. -/
theorem quantumSerreTerm_rankOne_f {F : Type u} [Field F] (q : F) {m : ℕ} (hm : Odd m) :
    DrinfeldJimbo.quantumSerreTerm (DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum q ()) m
      (QuantumGroup.UqSl2.f q) (QuantumGroup.UqSl2.f q) = 0 :=
  quantumSerreTerm_rankOne_vanishes q hm (QuantumGroup.UqSl2.f q)

/-- Rank-one quantum Serre vanishing on `QuantumGroup.UqSl2.k q` for odd `m`. -/
theorem quantumSerreTerm_rankOne_k {F : Type u} [Field F] (q : F) {m : ℕ} (hm : Odd m) :
    DrinfeldJimbo.quantumSerreTerm (DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum q ()) m
      (QuantumGroup.UqSl2.k q) (QuantumGroup.UqSl2.k q) = 0 :=
  quantumSerreTerm_rankOne_vanishes q hm (QuantumGroup.UqSl2.k q)

/-- Degree-one self-evaluation of the rank-one quantum Serre polynomial vanishes identically. -/
theorem quantumSerreTerm_rankOne_one {F : Type u} [Field F] (q : F) (x : QuantumGroup.UqSl2 F q) :
    DrinfeldJimbo.quantumSerreTerm (DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum q ()) 1 x x = 0 :=
  quantumSerreTerm_rankOne_vanishes q odd_one x

/-- Any Cartan datum indexed by a `[Subsingleton I]` type has no off-diagonal quantum Serre
constraints. -/
theorem subsingleton_no_offDiag_serre {I : Type u} [Subsingleton I]
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K)
    {A : Type w} [Ring A] [Algebra K A] (x y : I → A) {i j : I} (hij : i ≠ j) :
    DrinfeldJimbo.quantumSerreTerm
      (DrinfeldJimbo.qRoot D q i) (DrinfeldJimbo.serreExponent D i j) (x i) (y j) = 0 :=
  (hij (Subsingleton.elim i j)).elim

/-- For any Cartan datum indexed by a `[Subsingleton I]` type, checking the diagonal relations
suffices for `DrinfeldJimbo.IsDrinfeldJimboFamily`. -/
theorem isDrinfeldJimboFamily_of_subsingleton {I : Type u} [Subsingleton I]
    (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K)
    {A : Type w} [Ring A] [Algebra K A] (e' f' k' kInv' : I → A)
    (hk1 : ∀ i, k' i * kInv' i = 1) (hk2 : ∀ i, kInv' i * k' i = 1)
    (hke : ∀ i, k' i * e' i = (q ^ D.symmetrizedMatrix i i) • (e' i * k' i))
    (hkf : ∀ i, k' i * f' i = (q ^ (-D.symmetrizedMatrix i i)) • (f' i * k' i))
    (hef : ∀ i, e' i * f' i - f' i * e' i =
      (DrinfeldJimbo.qRoot D q i - (DrinfeldJimbo.qRoot D q i)⁻¹)⁻¹ • (k' i - kInv' i)) :
    DrinfeldJimbo.IsDrinfeldJimboFamily D q e' f' k' kInv' := by
  refine ⟨hk1, hk2, ?_, ?_, ?_, hef, fun hij ↦ (hij (Subsingleton.elim _ _)).elim,
    fun hij ↦ (hij (Subsingleton.elim _ _)).elim, fun hij ↦ (hij (Subsingleton.elim _ _)).elim⟩
  · intro i j; obtain rfl := Subsingleton.elim i j; rfl
  · intro i j; obtain rfl := Subsingleton.elim i j; exact hke i
  · intro i j; obtain rfl := Subsingleton.elim i j; exact hkf i

end QuantumSerre

section RankOneEquiv

private theorem rankOne_uqSl2_family {F : Type u} [Field F] (q : F) :
    DrinfeldJimbo.IsDrinfeldJimboFamily DrinfeldJimbo.sl2Datum q
      (fun _ ↦ QuantumGroup.UqSl2.e q) (fun _ ↦ QuantumGroup.UqSl2.f q)
      (fun _ ↦ QuantumGroup.UqSl2.k q) (fun _ ↦ QuantumGroup.UqSl2.kInv q) := by
  refine isDrinfeldJimboFamily_of_subsingleton DrinfeldJimbo.sl2Datum q _ _ _ _
    (fun _ ↦ QuantumGroup.UqSl2.k_mul_kInv) (fun _ ↦ QuantumGroup.UqSl2.kInv_mul_k)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [symmetrizedMatrix_sl2Datum, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    exact QuantumGroup.UqSl2.k_mul_e
  · rw [symmetrizedMatrix_sl2Datum, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
      ← inv_pow]
    exact QuantumGroup.UqSl2.k_mul_f
  · rw [qRoot_sl2Datum]; exact QuantumGroup.UqSl2.e_mul_f_sub_f_mul_e

/-- Canonical `F`-algebra homomorphism from `DrinfeldJimbo.QuantizedEnveloping sl2Datum q` to
`QuantumGroup.UqSl2 F q`. -/
@[nolint defsWithUnderscore]
def rankOneDrinfeldJimbo_to_uqSl2AlgHom {F : Type u} [Field F] (q : F) :
    DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q →ₐ[F] QuantumGroup.UqSl2 F q :=
  DrinfeldJimbo.lift DrinfeldJimbo.sl2Datum q
    (fun _ ↦ QuantumGroup.UqSl2.e q) (fun _ ↦ QuantumGroup.UqSl2.f q)
    (fun _ ↦ QuantumGroup.UqSl2.k q) (fun _ ↦ QuantumGroup.UqSl2.kInv q)
    (rankOne_uqSl2_family q)

/-- Canonical `F`-algebra homomorphism from `QuantumGroup.UqSl2 F q` to
`DrinfeldJimbo.QuantizedEnveloping sl2Datum q`. -/
def uqSl2ToRankOneDrinfeldJimboAlgHom {F : Type u} [Field F] (q : F) :
    QuantumGroup.UqSl2 F q →ₐ[F] DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q :=
  QuantumGroup.UqSl2.lift
    (DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q ()) (DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q ())
    (DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q ()) (DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q ())
    (DrinfeldJimbo.k_mul_kInv DrinfeldJimbo.sl2Datum q ())
    (DrinfeldJimbo.kInv_mul_k DrinfeldJimbo.sl2Datum q ())
    (by
      have h := DrinfeldJimbo.k_mul_e DrinfeldJimbo.sl2Datum q () ()
      rwa [symmetrizedMatrix_sl2Datum, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at h)
    (by
      have h := DrinfeldJimbo.k_mul_f DrinfeldJimbo.sl2Datum q () ()
      rwa [symmetrizedMatrix_sl2Datum, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
        ← inv_pow] at h)
    (by have h := DrinfeldJimbo.e_mul_f_same DrinfeldJimbo.sl2Datum q (); rwa [qRoot_sl2Datum] at h)

/-- Evaluating `rankOneDrinfeldJimbo_to_uqSl2AlgHom q` on `DrinfeldJimbo.e` gives `e q`. -/
@[simp] theorem rankOneDrinfeldJimbo_to_uqSl2AlgHom_e {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimbo_to_uqSl2AlgHom q (DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.e q := DrinfeldJimbo.lift_e _ _ _ _ _ _ _ i

/-- Evaluating `rankOneDrinfeldJimbo_to_uqSl2AlgHom q` on `DrinfeldJimbo.f` gives `f q`. -/
@[simp] theorem rankOneDrinfeldJimbo_to_uqSl2AlgHom_f {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimbo_to_uqSl2AlgHom q (DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.f q := DrinfeldJimbo.lift_f _ _ _ _ _ _ _ i

/-- Evaluating `rankOneDrinfeldJimbo_to_uqSl2AlgHom q` on `DrinfeldJimbo.k` gives `k q`. -/
@[simp] theorem rankOneDrinfeldJimbo_to_uqSl2AlgHom_k {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimbo_to_uqSl2AlgHom q (DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.k q := DrinfeldJimbo.lift_k _ _ _ _ _ _ _ i

/-- Evaluating `rankOneDrinfeldJimbo_to_uqSl2AlgHom q` on `DrinfeldJimbo.kInv` gives `kInv q`. -/
@[simp] theorem rankOneDrinfeldJimbo_to_uqSl2AlgHom_kInv {F : Type u} [Field F] (q : F)
    (i : Unit) :
    rankOneDrinfeldJimbo_to_uqSl2AlgHom q (DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.kInv q := DrinfeldJimbo.lift_kInv _ _ _ _ _ _ _ i

/-- Evaluating `uqSl2ToRankOneDrinfeldJimboAlgHom q` on `e q` gives `DrinfeldJimbo.e`. -/
@[simp] theorem uqSl2ToRankOneDrinfeldJimboAlgHom_e {F : Type u} [Field F] (q : F) :
    uqSl2ToRankOneDrinfeldJimboAlgHom q (QuantumGroup.UqSl2.e q) =
      DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q () := QuantumGroup.UqSl2.lift_e

/-- Evaluating `uqSl2ToRankOneDrinfeldJimboAlgHom q` on `f q` gives `DrinfeldJimbo.f`. -/
@[simp] theorem uqSl2ToRankOneDrinfeldJimboAlgHom_f {F : Type u} [Field F] (q : F) :
    uqSl2ToRankOneDrinfeldJimboAlgHom q (QuantumGroup.UqSl2.f q) =
      DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q () := QuantumGroup.UqSl2.lift_f

/-- Evaluating `uqSl2ToRankOneDrinfeldJimboAlgHom q` on `k q` gives `DrinfeldJimbo.k`. -/
@[simp] theorem uqSl2ToRankOneDrinfeldJimboAlgHom_k {F : Type u} [Field F] (q : F) :
    uqSl2ToRankOneDrinfeldJimboAlgHom q (QuantumGroup.UqSl2.k q) =
      DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q () := QuantumGroup.UqSl2.lift_k

/-- Evaluating `uqSl2ToRankOneDrinfeldJimboAlgHom q` on `kInv q` gives `DrinfeldJimbo.kInv`. -/
@[simp] theorem uqSl2ToRankOneDrinfeldJimboAlgHom_kInv {F : Type u} [Field F] (q : F) :
    uqSl2ToRankOneDrinfeldJimboAlgHom q (QuantumGroup.UqSl2.kInv q) =
      DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q () := QuantumGroup.UqSl2.lift_kInv

/-- Canonical `F`-algebra isomorphism identifying
`DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q` with `QuantumGroup.UqSl2 F q`
over an arbitrary field `F` and parameter `q : F`. -/
def rankOneDrinfeldJimboAlgEquiv {F : Type u} [Field F] (q : F) :
    DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q ≃ₐ[F] QuantumGroup.UqSl2 F q :=
  AlgEquiv.ofAlgHom (rankOneDrinfeldJimbo_to_uqSl2AlgHom q)
    (uqSl2ToRankOneDrinfeldJimboAlgHom q)
    (by apply QuantumGroup.UqSl2.hom_ext <;> simp)
    (by apply DrinfeldJimbo.hom_ext <;> rintro ⟨⟩ <;> simp)

/-- `rankOneDrinfeldJimboAlgEquiv q` sends `DrinfeldJimbo.e` to `QuantumGroup.UqSl2.e q`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_e {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimboAlgEquiv q (DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.e q := rankOneDrinfeldJimbo_to_uqSl2AlgHom_e q i

/-- `rankOneDrinfeldJimboAlgEquiv q` sends `DrinfeldJimbo.f` to `QuantumGroup.UqSl2.f q`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_f {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimboAlgEquiv q (DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.f q := rankOneDrinfeldJimbo_to_uqSl2AlgHom_f q i

/-- `rankOneDrinfeldJimboAlgEquiv q` sends `DrinfeldJimbo.k` to `QuantumGroup.UqSl2.k q`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_k {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimboAlgEquiv q (DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.k q := rankOneDrinfeldJimbo_to_uqSl2AlgHom_k q i

/-- `rankOneDrinfeldJimboAlgEquiv q` sends `DrinfeldJimbo.kInv` to `QuantumGroup.UqSl2.kInv q`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_kInv {F : Type u} [Field F] (q : F) (i : Unit) :
    rankOneDrinfeldJimboAlgEquiv q (DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q i) =
      QuantumGroup.UqSl2.kInv q := rankOneDrinfeldJimbo_to_uqSl2AlgHom_kInv q i

/-- `rankOneDrinfeldJimboAlgEquiv q` sends `DrinfeldJimbo.kUnit` to `QuantumGroup.UqSl2.kUnit q`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_kUnit {F : Type u} [Field F] (q : F) (i : Unit) :
    Units.map (rankOneDrinfeldJimboAlgEquiv q :
      DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q →* QuantumGroup.UqSl2 F q)
      (DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q i) = QuantumGroup.UqSl2.kUnit q := by
  ext; simp

/-- `(rankOneDrinfeldJimboAlgEquiv q).symm` sends `QuantumGroup.UqSl2.e q` to `DrinfeldJimbo.e`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_symm_e {F : Type u} [Field F] (q : F) :
    (rankOneDrinfeldJimboAlgEquiv q).symm (QuantumGroup.UqSl2.e q) =
      DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q () := uqSl2ToRankOneDrinfeldJimboAlgHom_e q

/-- `(rankOneDrinfeldJimboAlgEquiv q).symm` sends `QuantumGroup.UqSl2.f q` to `DrinfeldJimbo.f`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_symm_f {F : Type u} [Field F] (q : F) :
    (rankOneDrinfeldJimboAlgEquiv q).symm (QuantumGroup.UqSl2.f q) =
      DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q () := uqSl2ToRankOneDrinfeldJimboAlgHom_f q

/-- `(rankOneDrinfeldJimboAlgEquiv q).symm` sends `QuantumGroup.UqSl2.k q` to `DrinfeldJimbo.k`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_symm_k {F : Type u} [Field F] (q : F) :
    (rankOneDrinfeldJimboAlgEquiv q).symm (QuantumGroup.UqSl2.k q) =
      DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q () := uqSl2ToRankOneDrinfeldJimboAlgHom_k q

/-- `(rankOneDrinfeldJimboAlgEquiv q).symm` sends `QuantumGroup.UqSl2.kInv q` to
`DrinfeldJimbo.kInv`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_symm_kInv {F : Type u} [Field F] (q : F) :
    (rankOneDrinfeldJimboAlgEquiv q).symm (QuantumGroup.UqSl2.kInv q) =
      DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q () := uqSl2ToRankOneDrinfeldJimboAlgHom_kInv q

/-- `(rankOneDrinfeldJimboAlgEquiv q).symm` sends `QuantumGroup.UqSl2.kUnit q` to
`DrinfeldJimbo.kUnit`. -/
@[simp] theorem rankOneDrinfeldJimboAlgEquiv_symm_kUnit {F : Type u} [Field F] (q : F) :
    Units.map ((rankOneDrinfeldJimboAlgEquiv q).symm :
      QuantumGroup.UqSl2 F q →* DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q)
      (QuantumGroup.UqSl2.kUnit q) = DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q () := by
  ext; simp

/-- `rankOneDrinfeldJimboAlgEquiv q` intertwines the unconditional counit of
`DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q` with `QuantumGroup.UqSl2.counit q`. -/
theorem rankOneDrinfeldJimbo_counit_compat {F : Type u} [Field F] (q : F)
    (x : DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) :
    QuantumGroup.UqSl2.counit q (rankOneDrinfeldJimboAlgEquiv q x) =
      DrinfeldJimbo.counit DrinfeldJimbo.sl2Datum q x := by
  have h : (QuantumGroup.UqSl2.counit q).comp (rankOneDrinfeldJimboAlgEquiv q).toAlgHom =
      DrinfeldJimbo.counit DrinfeldJimbo.sl2Datum q := by
    apply DrinfeldJimbo.hom_ext <;> rintro ⟨⟩ <;> simp
  exact DFunLike.congr_fun h x

private theorem dj_uqSl2AlgEquiv_e (q : ℂ) :
    DrinfeldJimbo.uqSl2AlgEquiv q (DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q ()) =
      TauCeti.UqSl2.e q := DrinfeldJimbo.lift_e _ _ _ _ _ _ _ ()

private theorem dj_uqSl2AlgEquiv_f (q : ℂ) :
    DrinfeldJimbo.uqSl2AlgEquiv q (DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q ()) =
      TauCeti.UqSl2.f q := DrinfeldJimbo.lift_f _ _ _ _ _ _ _ ()

private theorem dj_uqSl2AlgEquiv_k (q : ℂ) :
    DrinfeldJimbo.uqSl2AlgEquiv q (DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q ()) =
      TauCeti.UqSl2.k q := DrinfeldJimbo.lift_k _ _ _ _ _ _ _ ()

private theorem dj_uqSl2AlgEquiv_kInv (q : ℂ) :
    DrinfeldJimbo.uqSl2AlgEquiv q (DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q ()) =
      TauCeti.UqSl2.kInv q := DrinfeldJimbo.lift_kInv _ _ _ _ _ _ _ ()

/-- Pointwise compatibility triangle over `ℂ` identifying
`QuantumGroup.UqSl2.equivTauCeti q ∘ rankOneDrinfeldJimboAlgEquiv q` with
`DrinfeldJimbo.uqSl2AlgEquiv q`. -/
theorem rankOneDrinfeldJimbo_tauCeti_triangle (q : ℂ)
    (x : DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) :
    QuantumGroup.UqSl2.equivTauCeti q (rankOneDrinfeldJimboAlgEquiv q x) =
      DrinfeldJimbo.uqSl2AlgEquiv q x := by
  have h : (QuantumGroup.UqSl2.equivTauCeti q).toAlgHom.comp
      (rankOneDrinfeldJimboAlgEquiv q).toAlgHom = (DrinfeldJimbo.uqSl2AlgEquiv q).toAlgHom := by
    apply DrinfeldJimbo.hom_ext <;> rintro ⟨⟩ <;>
      simp [dj_uqSl2AlgEquiv_e, dj_uqSl2AlgEquiv_f, dj_uqSl2AlgEquiv_k, dj_uqSl2AlgEquiv_kInv]
  exact DFunLike.congr_fun h x

/-- Equivalence-level compatibility triangle over `ℂ`:
`(rankOneDrinfeldJimboAlgEquiv q).trans (QuantumGroup.UqSl2.equivTauCeti q) =
DrinfeldJimbo.uqSl2AlgEquiv q`. -/
theorem rankOneDrinfeldJimboAlgEquiv_trans_equivTauCeti (q : ℂ) :
    (rankOneDrinfeldJimboAlgEquiv q).trans (QuantumGroup.UqSl2.equivTauCeti q) =
      DrinfeldJimbo.uqSl2AlgEquiv q :=
  AlgEquiv.ext (rankOneDrinfeldJimbo_tauCeti_triangle q)

end RankOneEquiv

/-! ### 2. Generic triangular subalgebras and Drinfeld--Jimbo subalgebra transport -/

section TriangularSubalgebras

variable {F : Type u} [Field F]

/-- Positive nilpotent subalgebra `U_q(n_+)` of `QuantumGroup.UqSl2 F q`. -/
def genericNilpotentPosSubalgebra (q : F) : Subalgebra F (QuantumGroup.UqSl2 F q) :=
  Algebra.adjoin F {QuantumGroup.UqSl2.e q}

/-- Definitional formula for `genericNilpotentPosSubalgebra`. -/
theorem genericNilpotentPosSubalgebra_def (q : F) :
    genericNilpotentPosSubalgebra q = Algebra.adjoin F {QuantumGroup.UqSl2.e q} := (rfl)

/-- Negative nilpotent subalgebra `U_q(n_-)` of `QuantumGroup.UqSl2 F q`. -/
def genericNilpotentNegSubalgebra (q : F) : Subalgebra F (QuantumGroup.UqSl2 F q) :=
  Algebra.adjoin F {QuantumGroup.UqSl2.f q}

/-- Definitional formula for `genericNilpotentNegSubalgebra`. -/
theorem genericNilpotentNegSubalgebra_def (q : F) :
    genericNilpotentNegSubalgebra q = Algebra.adjoin F {QuantumGroup.UqSl2.f q} := (rfl)

/-- Cartan subalgebra `U_q(h)` of `QuantumGroup.UqSl2 F q`. -/
def genericCartanSubalgebra (q : F) : Subalgebra F (QuantumGroup.UqSl2 F q) :=
  Algebra.adjoin F {QuantumGroup.UqSl2.k q, QuantumGroup.UqSl2.kInv q}

/-- Definitional formula for `genericCartanSubalgebra`. -/
theorem genericCartanSubalgebra_def (q : F) :
    genericCartanSubalgebra q =
      Algebra.adjoin F {QuantumGroup.UqSl2.k q, QuantumGroup.UqSl2.kInv q} := (rfl)

/-- Upper Borel subalgebra `U_q(b_+)` of `QuantumGroup.UqSl2 F q`. -/
def genericUpperBorelSubalgebra (q : F) : Subalgebra F (QuantumGroup.UqSl2 F q) :=
  genericNilpotentPosSubalgebra q ⊔ genericCartanSubalgebra q

/-- Definitional formula for `genericUpperBorelSubalgebra`. -/
theorem genericUpperBorelSubalgebra_def (q : F) :
    genericUpperBorelSubalgebra q =
      genericNilpotentPosSubalgebra q ⊔ genericCartanSubalgebra q := (rfl)

/-- Lower Borel subalgebra `U_q(b_-)` of `QuantumGroup.UqSl2 F q`. -/
def genericLowerBorelSubalgebra (q : F) : Subalgebra F (QuantumGroup.UqSl2 F q) :=
  genericNilpotentNegSubalgebra q ⊔ genericCartanSubalgebra q

/-- Definitional formula for `genericLowerBorelSubalgebra`. -/
theorem genericLowerBorelSubalgebra_def (q : F) :
    genericLowerBorelSubalgebra q =
      genericNilpotentNegSubalgebra q ⊔ genericCartanSubalgebra q := (rfl)

/-- `e q` belongs to `genericNilpotentPosSubalgebra q`. -/
@[simp] theorem e_mem_genericNilpotentPosSubalgebra (q : F) :
    QuantumGroup.UqSl2.e q ∈ genericNilpotentPosSubalgebra q :=
  Algebra.subset_adjoin (Set.mem_singleton _)

/-- `f q` belongs to `genericNilpotentNegSubalgebra q`. -/
@[simp] theorem f_mem_genericNilpotentNegSubalgebra (q : F) :
    QuantumGroup.UqSl2.f q ∈ genericNilpotentNegSubalgebra q :=
  Algebra.subset_adjoin (Set.mem_singleton _)

/-- `k q` belongs to `genericCartanSubalgebra q`. -/
@[simp] theorem k_mem_genericCartanSubalgebra (q : F) :
    QuantumGroup.UqSl2.k q ∈ genericCartanSubalgebra q := Algebra.subset_adjoin (by simp)

/-- `kInv q` belongs to `genericCartanSubalgebra q`. -/
@[simp] theorem kInv_mem_genericCartanSubalgebra (q : F) :
    QuantumGroup.UqSl2.kInv q ∈ genericCartanSubalgebra q := Algebra.subset_adjoin (by simp)

/-- `e q` belongs to `genericUpperBorelSubalgebra q`. -/
@[simp] theorem e_mem_genericUpperBorelSubalgebra (q : F) :
    QuantumGroup.UqSl2.e q ∈ genericUpperBorelSubalgebra q :=
  Algebra.mem_sup_left (e_mem_genericNilpotentPosSubalgebra q)

/-- `k q` belongs to `genericUpperBorelSubalgebra q`. -/
@[simp] theorem k_mem_genericUpperBorelSubalgebra (q : F) :
    QuantumGroup.UqSl2.k q ∈ genericUpperBorelSubalgebra q :=
  Algebra.mem_sup_right (k_mem_genericCartanSubalgebra q)

/-- `kInv q` belongs to `genericUpperBorelSubalgebra q`. -/
@[simp] theorem kInv_mem_genericUpperBorelSubalgebra (q : F) :
    QuantumGroup.UqSl2.kInv q ∈ genericUpperBorelSubalgebra q :=
  Algebra.mem_sup_right (kInv_mem_genericCartanSubalgebra q)

/-- `f q` belongs to `genericLowerBorelSubalgebra q`. -/
@[simp] theorem f_mem_genericLowerBorelSubalgebra (q : F) :
    QuantumGroup.UqSl2.f q ∈ genericLowerBorelSubalgebra q :=
  Algebra.mem_sup_left (f_mem_genericNilpotentNegSubalgebra q)

/-- `k q` belongs to `genericLowerBorelSubalgebra q`. -/
@[simp] theorem k_mem_genericLowerBorelSubalgebra (q : F) :
    QuantumGroup.UqSl2.k q ∈ genericLowerBorelSubalgebra q :=
  Algebra.mem_sup_right (k_mem_genericCartanSubalgebra q)

/-- `kInv q` belongs to `genericLowerBorelSubalgebra q`. -/
@[simp] theorem kInv_mem_genericLowerBorelSubalgebra (q : F) :
    QuantumGroup.UqSl2.kInv q ∈ genericLowerBorelSubalgebra q :=
  Algebra.mem_sup_right (kInv_mem_genericCartanSubalgebra q)

/-- The upper and lower Borel subalgebras generate all of `QuantumGroup.UqSl2 F q`. -/
theorem genericUpperBorelSubalgebra_sup_genericLowerBorelSubalgebra (q : F) :
    genericUpperBorelSubalgebra q ⊔ genericLowerBorelSubalgebra q = ⊤ := by
  suffices h : ∀ x : QuantumGroup.UqSl2 F q,
      x ∈ genericUpperBorelSubalgebra q ⊔ genericLowerBorelSubalgebra q from
    le_antisymm le_top fun x _ ↦ h x
  intro x
  induction x using QuantumGroup.UqSl2.induction with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | generator g =>
    cases g <;> simp only [← QuantumGroup.UqSl2.e_def, ← QuantumGroup.UqSl2.f_def,
      ← QuantumGroup.UqSl2.k_def, ← QuantumGroup.UqSl2.kInv_def]
    · exact Algebra.mem_sup_left (e_mem_genericUpperBorelSubalgebra q)
    · exact Algebra.mem_sup_right (f_mem_genericLowerBorelSubalgebra q)
    · exact Algebra.mem_sup_left (k_mem_genericUpperBorelSubalgebra q)
    · exact Algebra.mem_sup_left (kInv_mem_genericUpperBorelSubalgebra q)
  | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

/-- `rankOneDrinfeldJimboAlgEquiv q` maps `DrinfeldJimbo.nilpotentPosSubalgebra` onto
`genericNilpotentPosSubalgebra q`. -/
theorem map_nilpotentPosSubalgebra (q : F) :
    (DrinfeldJimbo.nilpotentPosSubalgebra DrinfeldJimbo.sl2Datum q).map
      (rankOneDrinfeldJimboAlgEquiv q).toAlgHom = genericNilpotentPosSubalgebra q := by
  rw [dj_nilpotentPosSubalgebra_def, genericNilpotentPosSubalgebra_def, AlgHom.map_adjoin]
  congr 1; ext x; simp [eq_comm]

/-- `rankOneDrinfeldJimboAlgEquiv q` maps `DrinfeldJimbo.nilpotentNegSubalgebra` onto
`genericNilpotentNegSubalgebra q`. -/
theorem map_nilpotentNegSubalgebra (q : F) :
    (DrinfeldJimbo.nilpotentNegSubalgebra DrinfeldJimbo.sl2Datum q).map
      (rankOneDrinfeldJimboAlgEquiv q).toAlgHom = genericNilpotentNegSubalgebra q := by
  rw [dj_nilpotentNegSubalgebra_def, genericNilpotentNegSubalgebra_def, AlgHom.map_adjoin]
  congr 1; ext x; simp [eq_comm]

/-- `rankOneDrinfeldJimboAlgEquiv q` maps `DrinfeldJimbo.cartanSubalgebra` onto
`genericCartanSubalgebra q`. -/
theorem map_cartanSubalgebra (q : F) :
    (DrinfeldJimbo.cartanSubalgebra DrinfeldJimbo.sl2Datum q).map
      (rankOneDrinfeldJimboAlgEquiv q).toAlgHom = genericCartanSubalgebra q := by
  rw [dj_cartanSubalgebra_def, genericCartanSubalgebra_def, AlgHom.map_adjoin]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, AlgEquiv.coe_toAlgHom,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
    · exact Or.inl (rankOneDrinfeldJimboAlgEquiv_k q ())
    · exact Or.inr (rankOneDrinfeldJimboAlgEquiv_kInv q ())
  · rintro (rfl | rfl)
    · exact ⟨DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q (), Or.inl ⟨(), rfl⟩,
        rankOneDrinfeldJimboAlgEquiv_k q ()⟩
    · exact ⟨DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q (), Or.inr ⟨(), rfl⟩,
        rankOneDrinfeldJimboAlgEquiv_kInv q ()⟩

private theorem subalgebra_map_sup {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (φ : A →ₐ[F] B) (S T : Subalgebra F A) : (S ⊔ T).map φ = S.map φ ⊔ T.map φ :=
  le_antisymm (Subalgebra.map_le.mpr (sup_le (Subalgebra.map_le.mp le_sup_left)
    (Subalgebra.map_le.mp le_sup_right)))
    (sup_le (Subalgebra.map_mono le_sup_left) (Subalgebra.map_mono le_sup_right))

/-- `rankOneDrinfeldJimboAlgEquiv q` maps `DrinfeldJimbo.borelPosSubalgebra` onto
`genericUpperBorelSubalgebra q`. -/
theorem map_borelPosSubalgebra (q : F) :
    (DrinfeldJimbo.borelPosSubalgebra DrinfeldJimbo.sl2Datum q).map
      (rankOneDrinfeldJimboAlgEquiv q).toAlgHom = genericUpperBorelSubalgebra q := by
  rw [dj_borelPosSubalgebra_def, subalgebra_map_sup, map_nilpotentPosSubalgebra,
    map_cartanSubalgebra, genericUpperBorelSubalgebra_def]

/-- `rankOneDrinfeldJimboAlgEquiv q` maps `DrinfeldJimbo.borelNegSubalgebra` onto
`genericLowerBorelSubalgebra q`. -/
theorem map_borelNegSubalgebra (q : F) :
    (DrinfeldJimbo.borelNegSubalgebra DrinfeldJimbo.sl2Datum q).map
      (rankOneDrinfeldJimboAlgEquiv q).toAlgHom = genericLowerBorelSubalgebra q := by
  rw [dj_borelNegSubalgebra_def, subalgebra_map_sup, map_nilpotentNegSubalgebra,
    map_cartanSubalgebra, genericLowerBorelSubalgebra_def]

end TriangularSubalgebras

/-! ### 3. Iterated Ore Borel tower bridge and twist commutation transport -/

section OreBorelTower

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The lower Ore twist `TauCeti.UqSl2.sigmaF q` is bijective on `ℂ[T;T⁻¹]`. -/
theorem sigmaF_bijective : Function.Bijective (TauCeti.UqSl2.sigmaF q) := by
  let u : ℂˣ := Units.mk0 q Fact.out ^ 2
  have h1 : u⁻¹ * u = 1 := inv_mul_cancel u
  have h2 : u * u⁻¹ = 1 := mul_inv_cancel u
  refine Function.bijective_iff_has_inverse.mpr ⟨rescale ℂ u⁻¹, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [TauCeti.UqSl2.sigmaF_apply]; change rescale ℂ u⁻¹ (rescale ℂ u a) = a
    rw [rescale_rescale, h1, rescale_one, AlgHom.id_apply]
  · rw [TauCeti.UqSl2.sigmaF_apply]; change rescale ℂ u (rescale ℂ u⁻¹ a) = a
    rw [rescale_rescale, h2, rescale_one, AlgHom.id_apply]

/-- The lower Ore twist `TauCeti.UqSl2.sigmaF q` is injective on `ℂ[T;T⁻¹]`. -/
theorem sigmaF_injective : Function.Injective (TauCeti.UqSl2.sigmaF q) :=
  (sigmaF_bijective q).injective

/-- Applying `TauCeti.UqSl2.sigmaE q` to `OreExtension.C (sigmaF q a)` recovers
`OreExtension.C a`. -/
theorem sigmaE_C_sigmaF (a : ℂ[T;T⁻¹]) :
    TauCeti.UqSl2.sigmaE q (OreExtension.C (TauCeti.UqSl2.sigmaF q a)) = OreExtension.C a := by
  let u : ℂˣ := Units.mk0 q Fact.out ^ 2
  have h1 : u⁻¹ * u = 1 := inv_mul_cancel u
  rw [TauCeti.UqSl2.sigmaE_C, TauCeti.UqSl2.sigmaF_apply]
  change OreExtension.C (rescale ℂ u⁻¹ (rescale ℂ u a)) = OreExtension.C a
  rw [rescale_rescale, h1, rescale_one, AlgHom.id_apply]

private def sigmaEInvHom : TauCeti.UqSl2.LowerBorel q →ₐ[ℂ] TauCeti.UqSl2.LowerBorel q :=
  OreExtension.liftAlgHom (OreExtension.CAlgHom.comp (TauCeti.UqSl2.sigmaF q))
    OreExtension.X fun a ↦ by simp [OreExtension.X_mul_C]

/-- The upper Ore twist `TauCeti.UqSl2.sigmaE q` is bijective on `TauCeti.UqSl2.LowerBorel q`. -/
theorem sigmaE_bijective : Function.Bijective (TauCeti.UqSl2.sigmaE q) := by
  let u : ℂˣ := Units.mk0 q Fact.out ^ 2
  have h2 : u * u⁻¹ = 1 := mul_inv_cancel u
  refine Function.bijective_iff_has_inverse.mpr ⟨sigmaEInvHom q, fun b ↦ ?_, fun b ↦ ?_⟩
  · have h : (sigmaEInvHom q).comp (TauCeti.UqSl2.sigmaE q) = AlgHom.id ℂ _ :=
      OreExtension.algHom_ext
        (fun a ↦ by
          simp only [AlgHom.comp_apply, sigmaEInvHom, TauCeti.UqSl2.sigmaE_C,
            OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C, TauCeti.UqSl2.sigmaF_apply,
            AlgHom.id_apply]
          change OreExtension.C (rescale ℂ u (rescale ℂ u⁻¹ a)) = OreExtension.C a
          rw [rescale_rescale, h2, rescale_one, AlgHom.id_apply])
        (by simp [sigmaEInvHom])
    exact DFunLike.congr_fun h b
  · have h : (TauCeti.UqSl2.sigmaE q).comp (sigmaEInvHom q) = AlgHom.id ℂ _ :=
      OreExtension.algHom_ext
        (fun a ↦ by
          rw [AlgHom.comp_apply, sigmaEInvHom, OreExtension.liftAlgHom_C, AlgHom.comp_apply,
            OreExtension.CAlgHom_eq_C, sigmaE_C_sigmaF, AlgHom.id_apply])
        (by simp [sigmaEInvHom])
    exact DFunLike.congr_fun h b

/-- The upper Ore twist `TauCeti.UqSl2.sigmaE q` is injective on `TauCeti.UqSl2.LowerBorel q`. -/
theorem sigmaE_injective : Function.Injective (TauCeti.UqSl2.sigmaE q) :=
  (sigmaE_bijective q).injective

/-- Canonical `ℂ`-algebra isomorphism identifying `TauCeti.UqSl2.OreTower q` with
`QuantumGroup.UqSl2 ℂ q`. -/
def oreTowerToGenericEquiv : TauCeti.UqSl2.OreTower q ≃ₐ[ℂ] QuantumGroup.UqSl2 ℂ q :=
  (TauCeti.UqSl2.oreTowerEquiv q).symm.trans (QuantumGroup.UqSl2.equivTauCeti q).symm

/-- Definitional formula for `oreTowerToGenericEquiv`. -/
theorem oreTowerToGenericEquiv_def :
    oreTowerToGenericEquiv q =
      (TauCeti.UqSl2.oreTowerEquiv q).symm.trans (QuantumGroup.UqSl2.equivTauCeti q).symm :=
  (rfl)

/-- `oreTowerToGenericEquiv q` sends `X` to `QuantumGroup.UqSl2.e q`. -/
@[simp] theorem oreTowerToGenericEquiv_X :
    oreTowerToGenericEquiv q OreExtension.X = QuantumGroup.UqSl2.e q := by
  simp [oreTowerToGenericEquiv]

/-- `oreTowerToGenericEquiv q` sends `C X` to `QuantumGroup.UqSl2.f q`. -/
@[simp] theorem oreTowerToGenericEquiv_C_X :
    oreTowerToGenericEquiv q (OreExtension.C OreExtension.X) = QuantumGroup.UqSl2.f q := by
  simp [oreTowerToGenericEquiv]

/-- `oreTowerToGenericEquiv q` sends `C (C a)` to `laurentEval (kUnit q) a`. -/
@[simp] theorem oreTowerToGenericEquiv_C_C (a : ℂ[T;T⁻¹]) :
    oreTowerToGenericEquiv q (OreExtension.C (OreExtension.C a)) =
      laurentEval (QuantumGroup.UqSl2.kUnit q) a := by
  have hu : Units.map ((QuantumGroup.UqSl2.equivTauCeti q).symm.toAlgHom :
      TauCeti.UqSl2 q →* QuantumGroup.UqSl2 ℂ q) (TauCeti.UqSl2.kUnit q) =
      QuantumGroup.UqSl2.kUnit q := by ext; simp
  rw [oreTowerToGenericEquiv, AlgEquiv.trans_apply, TauCeti.UqSl2.oreTowerEquiv_symm_C_C,
    ← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply, TauCeti.comp_laurentEval, hu]

/-- `oreTowerToGenericEquiv q` sends `C (C (T n))` to the `n`-th power of `kUnit q`. -/
theorem oreTowerToGenericEquiv_C_C_T (n : ℤ) :
    oreTowerToGenericEquiv q (OreExtension.C (OreExtension.C (T n))) =
      ((QuantumGroup.UqSl2.kUnit q ^ n : (QuantumGroup.UqSl2 ℂ q)ˣ) :
        QuantumGroup.UqSl2 ℂ q) := by simp

/-- `(oreTowerToGenericEquiv q).symm` sends `QuantumGroup.UqSl2.e q` to `X`. -/
@[simp] theorem oreTowerToGenericEquiv_symm_e :
    (oreTowerToGenericEquiv q).symm (QuantumGroup.UqSl2.e q) = OreExtension.X := by
  simp [oreTowerToGenericEquiv]

/-- `(oreTowerToGenericEquiv q).symm` sends `QuantumGroup.UqSl2.f q` to `C X`. -/
@[simp] theorem oreTowerToGenericEquiv_symm_f :
    (oreTowerToGenericEquiv q).symm (QuantumGroup.UqSl2.f q) =
      OreExtension.C OreExtension.X := by simp [oreTowerToGenericEquiv]

/-- `(oreTowerToGenericEquiv q).symm` sends `QuantumGroup.UqSl2.k q` to `C (C (T 1))`. -/
@[simp] theorem oreTowerToGenericEquiv_symm_k :
    (oreTowerToGenericEquiv q).symm (QuantumGroup.UqSl2.k q) =
      OreExtension.C (OreExtension.C (T 1)) := by simp [oreTowerToGenericEquiv]

/-- `(oreTowerToGenericEquiv q).symm` sends `QuantumGroup.UqSl2.kInv q` to `C (C (T (-1)))`. -/
@[simp] theorem oreTowerToGenericEquiv_symm_kInv :
    (oreTowerToGenericEquiv q).symm (QuantumGroup.UqSl2.kInv q) =
      OreExtension.C (OreExtension.C (T (-1))) := by simp [oreTowerToGenericEquiv]

/-- Canonical `ℂ`-algebra isomorphism identifying `TauCeti.UqSl2.OreTower q` with
`DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q`. -/
def oreTowerToRankOneDrinfeldJimboEquiv :
    TauCeti.UqSl2.OreTower q ≃ₐ[ℂ]
      DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q :=
  (oreTowerToGenericEquiv q).trans (rankOneDrinfeldJimboAlgEquiv q).symm

/-- Definitional formula for `oreTowerToRankOneDrinfeldJimboEquiv`. -/
theorem oreTowerToRankOneDrinfeldJimboEquiv_def :
    oreTowerToRankOneDrinfeldJimboEquiv q =
      (oreTowerToGenericEquiv q).trans (rankOneDrinfeldJimboAlgEquiv q).symm := (rfl)

/-- `oreTowerToRankOneDrinfeldJimboEquiv q` sends `X` to `DrinfeldJimbo.e`. -/
@[simp] theorem oreTowerToRankOneDrinfeldJimboEquiv_X :
    oreTowerToRankOneDrinfeldJimboEquiv q OreExtension.X =
      DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q () := by
  simp [oreTowerToRankOneDrinfeldJimboEquiv]

/-- `oreTowerToRankOneDrinfeldJimboEquiv q` sends `C X` to `DrinfeldJimbo.f`. -/
@[simp] theorem oreTowerToRankOneDrinfeldJimboEquiv_C_X :
    oreTowerToRankOneDrinfeldJimboEquiv q (OreExtension.C OreExtension.X) =
      DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q () := by
  simp [oreTowerToRankOneDrinfeldJimboEquiv]

/-- `(oreTowerToRankOneDrinfeldJimboEquiv q).symm` sends `DrinfeldJimbo.e` to `X`. -/
@[simp] theorem oreTowerToRankOneDrinfeldJimboEquiv_symm_e (i : Unit) :
    (oreTowerToRankOneDrinfeldJimboEquiv q).symm (DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q i) =
      OreExtension.X := by simp [oreTowerToRankOneDrinfeldJimboEquiv]

/-- `(oreTowerToRankOneDrinfeldJimboEquiv q).symm` sends `DrinfeldJimbo.f` to `C X`. -/
@[simp] theorem oreTowerToRankOneDrinfeldJimboEquiv_symm_f (i : Unit) :
    (oreTowerToRankOneDrinfeldJimboEquiv q).symm (DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q i) =
      OreExtension.C OreExtension.X := by simp [oreTowerToRankOneDrinfeldJimboEquiv]

/-- `(oreTowerToRankOneDrinfeldJimboEquiv q).symm` sends `DrinfeldJimbo.k` to `C (C (T 1))`. -/
@[simp] theorem oreTowerToRankOneDrinfeldJimboEquiv_symm_k (i : Unit) :
    (oreTowerToRankOneDrinfeldJimboEquiv q).symm (DrinfeldJimbo.k DrinfeldJimbo.sl2Datum q i) =
      OreExtension.C (OreExtension.C (T 1)) := by simp [oreTowerToRankOneDrinfeldJimboEquiv]

/-- `(oreTowerToRankOneDrinfeldJimboEquiv q).symm` sends `DrinfeldJimbo.kInv` to
`C (C (T (-1)))`. -/
@[simp] theorem oreTowerToRankOneDrinfeldJimboEquiv_symm_kInv (i : Unit) :
    (oreTowerToRankOneDrinfeldJimboEquiv q).symm
      (DrinfeldJimbo.kInv DrinfeldJimbo.sl2Datum q i) =
      OreExtension.C (OreExtension.C (T (-1))) := by simp [oreTowerToRankOneDrinfeldJimboEquiv]

/-- Canonical `ℂ`-algebra embedding of `TauCeti.UqSl2.LowerBorel q` into
`QuantumGroup.UqSl2 ℂ q`. -/
def lowerBorelToGenericAlgHom : TauCeti.UqSl2.LowerBorel q →ₐ[ℂ] QuantumGroup.UqSl2 ℂ q :=
  (oreTowerToGenericEquiv q).toAlgHom.comp OreExtension.CAlgHom

private theorem lowerBorelToGenericAlgHom_apply (b : TauCeti.UqSl2.LowerBorel q) :
    lowerBorelToGenericAlgHom q b = oreTowerToGenericEquiv q (OreExtension.C b) := by
  rw [lowerBorelToGenericAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    OreExtension.CAlgHom_eq_C]

/-- `lowerBorelToGenericAlgHom q` sends `X` to `QuantumGroup.UqSl2.f q`. -/
@[simp] theorem lowerBorelToGenericAlgHom_X :
    lowerBorelToGenericAlgHom q OreExtension.X = QuantumGroup.UqSl2.f q := by
  simp [lowerBorelToGenericAlgHom]

/-- `lowerBorelToGenericAlgHom q` sends `C a` to `laurentEval (kUnit q) a`. -/
@[simp] theorem lowerBorelToGenericAlgHom_C (a : ℂ[T;T⁻¹]) :
    lowerBorelToGenericAlgHom q (OreExtension.C a) =
      laurentEval (QuantumGroup.UqSl2.kUnit q) a := by simp [lowerBorelToGenericAlgHom]

/-- `lowerBorelToGenericAlgHom q` sends `C (T n)` to the `n`-th power of `kUnit q`. -/
theorem lowerBorelToGenericAlgHom_C_T (n : ℤ) :
    lowerBorelToGenericAlgHom q (OreExtension.C (T n)) =
      ((QuantumGroup.UqSl2.kUnit q ^ n : (QuantumGroup.UqSl2 ℂ q)ˣ) :
        QuantumGroup.UqSl2 ℂ q) := by simp

/-- `lowerBorelToGenericAlgHom q` sends `monomial n a` to `laurentEval (kUnit q) a * f q ^ n`. -/
@[simp] theorem lowerBorelToGenericAlgHom_monomial (n : ℕ) (a : ℂ[T;T⁻¹]) :
    lowerBorelToGenericAlgHom q (OreExtension.monomial n a) =
      laurentEval (QuantumGroup.UqSl2.kUnit q) a * QuantumGroup.UqSl2.f q ^ n := by
  rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    lowerBorelToGenericAlgHom_C, lowerBorelToGenericAlgHom_X]

/-- `lowerBorelToGenericAlgHom q` is injective. -/
theorem lowerBorelToGenericAlgHom_injective :
    Function.Injective (lowerBorelToGenericAlgHom q) := by
  intro a b h
  rw [lowerBorelToGenericAlgHom_apply, lowerBorelToGenericAlgHom_apply] at h
  have hc := (oreTowerToGenericEquiv q).injective h
  rw [← OreExtension.CRingHom_eq_C, ← OreExtension.CRingHom_eq_C] at hc
  exact OreExtension.CRingHom_injective hc

omit [Fact (q ≠ 0)] in
private theorem kUnit_zpow_mem_lowerBorel' (n : ℤ) :
    ((QuantumGroup.UqSl2.kUnit q ^ n : (QuantumGroup.UqSl2 ℂ q)ˣ) :
      QuantumGroup.UqSl2 ℂ q) ∈ genericLowerBorelSubalgebra q := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, QuantumGroup.UqSl2.kUnit_val]
    exact (genericLowerBorelSubalgebra q).mul_mem ih (k_mem_genericLowerBorelSubalgebra q)
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, QuantumGroup.UqSl2.kUnit_inv]
    exact (genericLowerBorelSubalgebra q).mul_mem ih (kInv_mem_genericLowerBorelSubalgebra q)

omit [Fact (q ≠ 0)] in
private theorem laurentEval_kUnit_mem_lowerBorel (a : ℂ[T;T⁻¹]) :
    laurentEval (QuantumGroup.UqSl2.kUnit q) a ∈ genericLowerBorelSubalgebra q := by
  induction a using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add]; exact (genericLowerBorelSubalgebra q).add_mem hp hr
  | C_mul_T n c =>
    rw [map_mul, AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T]
    exact (genericLowerBorelSubalgebra q).mul_mem
      ((genericLowerBorelSubalgebra q).algebraMap_mem c) (kUnit_zpow_mem_lowerBorel' q n)

/-- The image of `lowerBorelToGenericAlgHom q` equals `genericLowerBorelSubalgebra q`. -/
theorem lowerBorelToGenericAlgHom_range :
    AlgHom.range (lowerBorelToGenericAlgHom q) = genericLowerBorelSubalgebra q := by
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    change lowerBorelToGenericAlgHom q b ∈ genericLowerBorelSubalgebra q
    induction b using OreExtension.induction_on_mul with
    | C a => rw [lowerBorelToGenericAlgHom_C]; exact laurentEval_kUnit_mem_lowerBorel q a
    | X => rw [lowerBorelToGenericAlgHom_X]; exact f_mem_genericLowerBorelSubalgebra q
    | add p r hp hr => rw [map_add]; exact (genericLowerBorelSubalgebra q).add_mem hp hr
    | mul p r hp hr => rw [map_mul]; exact (genericLowerBorelSubalgebra q).mul_mem hp hr
  · rw [genericLowerBorelSubalgebra_def, genericNilpotentNegSubalgebra_def,
      genericCartanSubalgebra_def]
    refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro x rfl; exact ⟨OreExtension.X, lowerBorelToGenericAlgHom_X q⟩
    · rintro x (rfl | rfl)
      · exact ⟨OreExtension.C (T 1), by simp⟩
      · exact ⟨OreExtension.C (T (-1)), by simp⟩

/-- Bidirectional `ℂ`-algebra isomorphism between `TauCeti.UqSl2.LowerBorel q` and
`genericLowerBorelSubalgebra q`. -/
@[nolint defsWithUnderscore]
def lowerBorel_toGenericSubalgebra :
    TauCeti.UqSl2.LowerBorel q ≃ₐ[ℂ] genericLowerBorelSubalgebra q :=
  (AlgEquiv.ofInjective (lowerBorelToGenericAlgHom q)
    (lowerBorelToGenericAlgHom_injective q)).trans
    (Subalgebra.equivOfEq _ _ (lowerBorelToGenericAlgHom_range q))

/-- Coercing `lowerBorel_toGenericSubalgebra q X` to `QuantumGroup.UqSl2 ℂ q` gives `f q`. -/
@[simp] theorem lowerBorel_toGenericSubalgebra_X :
    ((lowerBorel_toGenericSubalgebra q OreExtension.X :
      genericLowerBorelSubalgebra q) : QuantumGroup.UqSl2 ℂ q) = QuantumGroup.UqSl2.f q := by
  simp [lowerBorel_toGenericSubalgebra]

/-- Coercing `lowerBorel_toGenericSubalgebra q (C a)` to `QuantumGroup.UqSl2 ℂ q` gives
`laurentEval (kUnit q) a`. -/
@[simp] theorem lowerBorel_toGenericSubalgebra_C (a : ℂ[T;T⁻¹]) :
    ((lowerBorel_toGenericSubalgebra q (OreExtension.C a) :
      genericLowerBorelSubalgebra q) : QuantumGroup.UqSl2 ℂ q) =
      laurentEval (QuantumGroup.UqSl2.kUnit q) a := by
  simp [lowerBorel_toGenericSubalgebra]

/-- Coercing `lowerBorel_toGenericSubalgebra q (C (T n))` to `QuantumGroup.UqSl2 ℂ q` gives
the `n`-th power of `kUnit q`. -/
theorem lowerBorel_toGenericSubalgebra_C_T (n : ℤ) :
    ((lowerBorel_toGenericSubalgebra q (OreExtension.C (T n)) :
      genericLowerBorelSubalgebra q) : QuantumGroup.UqSl2 ℂ q) =
      ((QuantumGroup.UqSl2.kUnit q ^ n : (QuantumGroup.UqSl2 ℂ q)ˣ) :
        QuantumGroup.UqSl2 ℂ q) := by simp

/-- `(lowerBorel_toGenericSubalgebra q).symm` sends `f q` to `X`. -/
@[simp] theorem lowerBorel_toGenericSubalgebra_symm_f :
    (lowerBorel_toGenericSubalgebra q).symm
      ⟨QuantumGroup.UqSl2.f q, f_mem_genericLowerBorelSubalgebra q⟩ = OreExtension.X := by
  rw [AlgEquiv.symm_apply_eq]; ext; simp

/-- `(lowerBorel_toGenericSubalgebra q).symm` sends `k q` to `C (T 1)`. -/
@[simp] theorem lowerBorel_toGenericSubalgebra_symm_k :
    (lowerBorel_toGenericSubalgebra q).symm
      ⟨QuantumGroup.UqSl2.k q, k_mem_genericLowerBorelSubalgebra q⟩ = OreExtension.C (T 1) := by
  rw [AlgEquiv.symm_apply_eq]; ext; simp

/-- `(lowerBorel_toGenericSubalgebra q).symm` sends `kInv q` to `C (T (-1))`. -/
@[simp] theorem lowerBorel_toGenericSubalgebra_symm_kInv :
    (lowerBorel_toGenericSubalgebra q).symm
      ⟨QuantumGroup.UqSl2.kInv q, kInv_mem_genericLowerBorelSubalgebra q⟩ =
      OreExtension.C (T (-1)) := by
  rw [AlgEquiv.symm_apply_eq]; ext; simp

private def rankOneLowerBorelSubalgebraEquiv :
    genericLowerBorelSubalgebra q ≃ₐ[ℂ]
      DrinfeldJimbo.borelNegSubalgebra DrinfeldJimbo.sl2Datum q where
  toFun | ⟨x, hx⟩ => ⟨(rankOneDrinfeldJimboAlgEquiv q).symm x, by
    rw [← map_borelNegSubalgebra q] at hx
    rcases hx with ⟨y, hy, hyx⟩
    simpa [← hyx] using hy⟩
  invFun | ⟨y, hy⟩ => ⟨rankOneDrinfeldJimboAlgEquiv q y, by
    rw [← map_borelNegSubalgebra q]; exact ⟨y, hy, rfl⟩⟩
  left_inv | ⟨x, hx⟩ => Subtype.ext (by simp)
  right_inv | ⟨y, hy⟩ => Subtype.ext (by simp)
  map_mul' | ⟨x, hx⟩, ⟨y, hy⟩ => Subtype.ext (map_mul _ _ _)
  map_add' | ⟨x, hx⟩, ⟨y, hy⟩ => Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)

/-- Bidirectional `ℂ`-algebra isomorphism between `TauCeti.UqSl2.LowerBorel q` and
`DrinfeldJimbo.borelNegSubalgebra DrinfeldJimbo.sl2Datum q`. -/
def lowerBorelToDrinfeldJimboBorelNegEquiv :
    TauCeti.UqSl2.LowerBorel q ≃ₐ[ℂ]
      DrinfeldJimbo.borelNegSubalgebra DrinfeldJimbo.sl2Datum q :=
  (lowerBorel_toGenericSubalgebra q).trans (rankOneLowerBorelSubalgebraEquiv q)

/-- Coercing `lowerBorelToDrinfeldJimboBorelNegEquiv q X` to `QuantizedEnveloping sl2Datum q`
gives `DrinfeldJimbo.f sl2Datum q ()`. -/
@[simp] theorem lowerBorelToDrinfeldJimboBorelNegEquiv_X :
    ((lowerBorelToDrinfeldJimboBorelNegEquiv q OreExtension.X :
      DrinfeldJimbo.borelNegSubalgebra DrinfeldJimbo.sl2Datum q) :
      DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) =
      DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q () := by
  simp [lowerBorelToDrinfeldJimboBorelNegEquiv, rankOneLowerBorelSubalgebraEquiv]

/-- Coercing `lowerBorelToDrinfeldJimboBorelNegEquiv q (C a)` to `QuantizedEnveloping sl2Datum q`
gives `laurentEval (DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q ()) a`. -/
@[simp] theorem lowerBorelToDrinfeldJimboBorelNegEquiv_C (a : ℂ[T;T⁻¹]) :
    ((lowerBorelToDrinfeldJimboBorelNegEquiv q (OreExtension.C a) :
      DrinfeldJimbo.borelNegSubalgebra DrinfeldJimbo.sl2Datum q) :
      DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) =
      laurentEval (DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q ()) a := by
  have hu : Units.map ((rankOneDrinfeldJimboAlgEquiv q).symm.toAlgHom :
      QuantumGroup.UqSl2 ℂ q →* DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q)
      (QuantumGroup.UqSl2.kUnit q) = DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q () := by
    ext; simp
  simp only [lowerBorelToDrinfeldJimboBorelNegEquiv, AlgEquiv.trans_apply]
  change (rankOneDrinfeldJimboAlgEquiv q).symm
    ((lowerBorel_toGenericSubalgebra q (OreExtension.C a) :
      genericLowerBorelSubalgebra q) : QuantumGroup.UqSl2 ℂ q) = _
  rw [lowerBorel_toGenericSubalgebra_C, ← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply,
    TauCeti.comp_laurentEval, hu]

/-- Commutation of `QuantumGroup.UqSl2.f q` past Laurent evaluation at `kUnit q` via `sigmaF`. -/
theorem f_mul_laurentEval_kUnit (a : ℂ[T;T⁻¹]) :
    QuantumGroup.UqSl2.f q * laurentEval (QuantumGroup.UqSl2.kUnit q) a =
      laurentEval (QuantumGroup.UqSl2.kUnit q) (TauCeti.UqSl2.sigmaF q a) *
        QuantumGroup.UqSl2.f q := by
  have h : (OreExtension.C (σ := TauCeti.UqSl2.sigmaE q) (δ := TauCeti.UqSl2.deltaE q)
      OreExtension.X) * OreExtension.C (OreExtension.C a) =
      OreExtension.C (OreExtension.C (TauCeti.UqSl2.sigmaF q a)) *
        OreExtension.C OreExtension.X := by
    rw [← OreExtension.C_mul, ← OreExtension.C_mul, OreExtension.X_mul_C]; simp
  have h' := congrArg (oreTowerToGenericEquiv q) h
  simpa only [map_mul, oreTowerToGenericEquiv_C_X, oreTowerToGenericEquiv_C_C] using h'

/-- Transported skew-derivation commutation of `QuantumGroup.UqSl2.e q` past the lower Borel
subalgebra via `sigmaE` and `deltaE`. -/
theorem e_mul_lowerBorelToGenericAlgHom (b : TauCeti.UqSl2.LowerBorel q) :
    QuantumGroup.UqSl2.e q * lowerBorelToGenericAlgHom q b =
      lowerBorelToGenericAlgHom q (TauCeti.UqSl2.sigmaE q b) * QuantumGroup.UqSl2.e q +
        lowerBorelToGenericAlgHom q (TauCeti.UqSl2.deltaE q b) := by
  have h := congrArg (oreTowerToGenericEquiv q)
    (OreExtension.X_mul_C (σ := TauCeti.UqSl2.sigmaE q) (δ := TauCeti.UqSl2.deltaE q) b)
  simpa only [map_mul, map_add, oreTowerToGenericEquiv_X, ← lowerBorelToGenericAlgHom_apply]
    using h

/-- Joint transport of the lower and upper Ore commutation identities (`sigmaF` and `(sigmaE,
deltaE)`) to `QuantumGroup.UqSl2 ℂ q`. -/
theorem sigmaF_sigmaE_commutation_transport :
    (∀ a : ℂ[T;T⁻¹],
      QuantumGroup.UqSl2.f q * laurentEval (QuantumGroup.UqSl2.kUnit q) a =
        laurentEval (QuantumGroup.UqSl2.kUnit q) (TauCeti.UqSl2.sigmaF q a) *
          QuantumGroup.UqSl2.f q) ∧
    (∀ b : TauCeti.UqSl2.LowerBorel q,
      QuantumGroup.UqSl2.e q * lowerBorelToGenericAlgHom q b =
        lowerBorelToGenericAlgHom q (TauCeti.UqSl2.sigmaE q b) * QuantumGroup.UqSl2.e q +
          lowerBorelToGenericAlgHom q (TauCeti.UqSl2.deltaE q b)) :=
  ⟨f_mul_laurentEval_kUnit q, e_mul_lowerBorelToGenericAlgHom q⟩

end OreBorelTower

/-! ### 4. PBW basis transport, domain preservation, and witnesses -/

section PBWAndDomains

private theorem map_units_zpow {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (u : Aˣ) (b : ℤ) : f ((u ^ b : Aˣ) : A) = ((Units.map f u ^ b : Bˣ) : B) := by
  rw [← Units.coe_map, map_zpow]

/-- Poincaré--Birkhoff--Witt `ℂ`-basis of `QuantumGroup.UqSl2 ℂ q` for `q ≠ 0`, indexed by
`(a, b, c) : ℕ × ℤ × ℕ` corresponding to `f q ^ a * kUnit q ^ b * e q ^ c`. -/
def genericPbwBasis (q : ℂ) [Fact (q ≠ 0)] :
    Module.Basis (ℕ × ℤ × ℕ) ℂ (QuantumGroup.UqSl2 ℂ q) :=
  (TauCeti.UqSl2.pbwBasis q).map (QuantumGroup.UqSl2.equivTauCeti q).symm.toLinearEquiv

/-- Evaluating `genericPbwBasis q` at `(a, b, c)` yields `f q ^ a * kUnit q ^ b * e q ^ c`. -/
@[simp] theorem genericPbwBasis_apply (q : ℂ) [Fact (q ≠ 0)] (a : ℕ) (b : ℤ) (c : ℕ) :
    genericPbwBasis q (a, b, c) = QuantumGroup.UqSl2.f q ^ a *
      ((QuantumGroup.UqSl2.kUnit q ^ b : (QuantumGroup.UqSl2 ℂ q)ˣ) : QuantumGroup.UqSl2 ℂ q) *
      QuantumGroup.UqSl2.e q ^ c := by
  have hu : Units.map ((QuantumGroup.UqSl2.equivTauCeti q).symm :
      TauCeti.UqSl2 q →* QuantumGroup.UqSl2 ℂ q) (TauCeti.UqSl2.kUnit q) =
      QuantumGroup.UqSl2.kUnit q := by ext; simp
  rw [genericPbwBasis, Module.Basis.map_apply, TauCeti.UqSl2.pbwBasis_apply,
    AlgEquiv.toLinearEquiv_apply, map_mul, map_mul, map_pow, map_pow,
    QuantumGroup.UqSl2.equivTauCeti_symm_f, QuantumGroup.UqSl2.equivTauCeti_symm_e]
  congr 1; congr 1
  change ((QuantumGroup.UqSl2.equivTauCeti q).symm : TauCeti.UqSl2 q →* QuantumGroup.UqSl2 ℂ q)
    ((TauCeti.UqSl2.kUnit q ^ b : (TauCeti.UqSl2 q)ˣ) : TauCeti.UqSl2 q) = _
  rw [map_units_zpow, hu]

/-- Left multiplication by `f q` shifts the first PBW exponent by `1`. -/
theorem f_mul_genericPbwBasis (q : ℂ) [Fact (q ≠ 0)] (a : ℕ) (b : ℤ) (c : ℕ) :
    QuantumGroup.UqSl2.f q * genericPbwBasis q (a, b, c) = genericPbwBasis q (a + 1, b, c) := by
  simp only [genericPbwBasis_apply, pow_succ', mul_assoc]

/-- Left multiplication by `k q` shifts the Cartan PBW exponent by `+1` with factor
`(q⁻¹ ^ 2) ^ a`. -/
theorem k_mul_genericPbwBasis (q : ℂ) [Fact (q ≠ 0)] (a : ℕ) (b : ℤ) (c : ℕ) :
    QuantumGroup.UqSl2.k q * genericPbwBasis q (a, b, c) =
      (q⁻¹ ^ 2) ^ a • genericPbwBasis q (a, b + 1, c) := by
  have h := congrArg (QuantumGroup.UqSl2.equivTauCeti q).symm
    (TauCeti.UqSl2.k_mul_pbwBasis (q := q) a b c)
  simpa [genericPbwBasis, Module.Basis.map_apply] using h

/-- Left multiplication by `kInv q` shifts the Cartan PBW exponent by `-1` with factor
`(q ^ 2) ^ a`. -/
theorem kInv_mul_genericPbwBasis (q : ℂ) [Fact (q ≠ 0)] (a : ℕ) (b : ℤ) (c : ℕ) :
    QuantumGroup.UqSl2.kInv q * genericPbwBasis q (a, b, c) =
      (q ^ 2) ^ a • genericPbwBasis q (a, b - 1, c) := by
  have h := congrArg (QuantumGroup.UqSl2.equivTauCeti q).symm
    (TauCeti.UqSl2.kInv_mul_pbwBasis (q := q) a b c)
  simpa [genericPbwBasis, Module.Basis.map_apply] using h

/-- Every power `f q ^ a` lies in `genericNilpotentNegSubalgebra q`. -/
theorem f_pow_mem_genericNilpotentNegSubalgebra {F : Type u} [Field F] (q : F) (a : ℕ) :
    QuantumGroup.UqSl2.f q ^ a ∈ genericNilpotentNegSubalgebra q :=
  Subalgebra.pow_mem _ (f_mem_genericNilpotentNegSubalgebra q) a

/-- Every integer power `kUnit q ^ b` lies in `genericCartanSubalgebra q`. -/
theorem kUnit_zpow_mem_genericCartanSubalgebra {F : Type u} [Field F] (q : F) (b : ℤ) :
    ((QuantumGroup.UqSl2.kUnit q ^ b : (QuantumGroup.UqSl2 F q)ˣ) : QuantumGroup.UqSl2 F q) ∈
      genericCartanSubalgebra q := by
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, QuantumGroup.UqSl2.kUnit_val]
    exact (genericCartanSubalgebra q).mul_mem ih (k_mem_genericCartanSubalgebra q)
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, QuantumGroup.UqSl2.kUnit_inv]
    exact (genericCartanSubalgebra q).mul_mem ih (kInv_mem_genericCartanSubalgebra q)

/-- Every power `e q ^ c` lies in `genericNilpotentPosSubalgebra q`. -/
theorem e_pow_mem_genericNilpotentPosSubalgebra {F : Type u} [Field F] (q : F) (c : ℕ) :
    QuantumGroup.UqSl2.e q ^ c ∈ genericNilpotentPosSubalgebra q :=
  Subalgebra.pow_mem _ (e_mem_genericNilpotentPosSubalgebra q) c

/-- Each PBW monomial `f q ^ a * kUnit q ^ b * e q ^ c` factors into the three triangular
subalgebras of `QuantumGroup.UqSl2 F q`. -/
theorem genericPbwBasis_triangular_factors {F : Type u} [Field F] (q : F)
    (a : ℕ) (b : ℤ) (c : ℕ) :
    QuantumGroup.UqSl2.f q ^ a ∈ genericNilpotentNegSubalgebra q ∧
      ((QuantumGroup.UqSl2.kUnit q ^ b : (QuantumGroup.UqSl2 F q)ˣ) :
        QuantumGroup.UqSl2 F q) ∈ genericCartanSubalgebra q ∧
      QuantumGroup.UqSl2.e q ^ c ∈ genericNilpotentPosSubalgebra q :=
  ⟨f_pow_mem_genericNilpotentNegSubalgebra q a,
    kUnit_zpow_mem_genericCartanSubalgebra q b,
    e_pow_mem_genericNilpotentPosSubalgebra q c⟩

/-- Poincaré--Birkhoff--Witt `ℂ`-basis of
`DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q` for `q ≠ 0`. -/
def rankOneDrinfeldJimboPbwBasis (q : ℂ) [Fact (q ≠ 0)] :
    Module.Basis (ℕ × ℤ × ℕ) ℂ (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) :=
  (genericPbwBasis q).map (rankOneDrinfeldJimboAlgEquiv q).symm.toLinearEquiv

/-- Evaluating `rankOneDrinfeldJimboPbwBasis q` at `(a, b, c)` yields the ordered PBW monomial. -/
@[simp] theorem rankOneDrinfeldJimboPbwBasis_apply (q : ℂ) [Fact (q ≠ 0)]
    (a : ℕ) (b : ℤ) (c : ℕ) :
    rankOneDrinfeldJimboPbwBasis q (a, b, c) = DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q () ^ a *
      ((DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q () ^ b :
        (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q)ˣ) :
        DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) *
      DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q () ^ c := by
  rw [rankOneDrinfeldJimboPbwBasis, Module.Basis.map_apply, genericPbwBasis_apply,
    AlgEquiv.toLinearEquiv_apply, map_mul, map_mul, map_pow, map_pow,
    rankOneDrinfeldJimboAlgEquiv_symm_f, rankOneDrinfeldJimboAlgEquiv_symm_e]
  congr 1; congr 1
  change ((rankOneDrinfeldJimboAlgEquiv q).symm :
      QuantumGroup.UqSl2 ℂ q →* DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q)
    ((QuantumGroup.UqSl2.kUnit q ^ b : (QuantumGroup.UqSl2 ℂ q)ˣ) : QuantumGroup.UqSl2 ℂ q) = _
  rw [map_units_zpow, rankOneDrinfeldJimboAlgEquiv_symm_kUnit]

/-- Each PBW monomial `f () ^ a * kUnit () ^ b * e () ^ c` factors into the three
Drinfeld--Jimbo triangular subalgebras. -/
theorem rankOneDrinfeldJimboPbwBasis_triangular_factors {F : Type u} [Field F] (q : F)
    (a : ℕ) (b : ℤ) (c : ℕ) :
    DrinfeldJimbo.f DrinfeldJimbo.sl2Datum q () ^ a ∈
        DrinfeldJimbo.nilpotentNegSubalgebra DrinfeldJimbo.sl2Datum q ∧
      ((DrinfeldJimbo.kUnit DrinfeldJimbo.sl2Datum q () ^ b :
        (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q)ˣ) :
        DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) ∈
        DrinfeldJimbo.cartanSubalgebra DrinfeldJimbo.sl2Datum q ∧
      DrinfeldJimbo.e DrinfeldJimbo.sl2Datum q () ^ c ∈
        DrinfeldJimbo.nilpotentPosSubalgebra DrinfeldJimbo.sl2Datum q := by
  rw [dj_nilpotentNegSubalgebra_def, dj_cartanSubalgebra_def, dj_nilpotentPosSubalgebra_def]
  refine ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self ())) a, ?_,
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self ())) c⟩
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, DrinfeldJimbo.val_kUnit]
    exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (Or.inl (Set.mem_range_self ())))
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, DrinfeldJimbo.val_inv_kUnit]
    exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (Or.inr (Set.mem_range_self ())))

/-- Natural degree is additive on nonzero products in `TauCeti.UqSl2.LowerBorel q`. -/
theorem lowerBorel_natDegree_mul (q : ℂ) [Fact (q ≠ 0)]
    {p r : TauCeti.UqSl2.LowerBorel q} (hp : p ≠ 0) (hr : r ≠ 0) :
    OreExtension.natDegree (p * r) = OreExtension.natDegree p + OreExtension.natDegree r :=
  OreExtension.natDegree_mul (sigmaF_injective q) hp hr

/-- `TauCeti.UqSl2.LowerBorel q` has no zero divisors for every nonzero `q : ℂ`. -/
theorem lowerBorel_noZeroDivisors (q : ℂ) [Fact (q ≠ 0)] :
    NoZeroDivisors (TauCeti.UqSl2.LowerBorel q) :=
  OreExtension.noZeroDivisors (sigmaF_injective q)

/-- `TauCeti.UqSl2.LowerBorel q` is a domain for every nonzero `q : ℂ`. -/
theorem lowerBorel_isDomain (q : ℂ) [Fact (q ≠ 0)] :
    IsDomain (TauCeti.UqSl2.LowerBorel q) :=
  OreExtension.isDomain (sigmaF_injective q)

/-- Natural degree is additive on nonzero products in `TauCeti.UqSl2.OreTower q`. -/
theorem oreTower_natDegree_mul (q : ℂ) [Fact (q ≠ 0)]
    {p r : TauCeti.UqSl2.OreTower q} (hp : p ≠ 0) (hr : r ≠ 0) :
    OreExtension.natDegree (p * r) = OreExtension.natDegree p + OreExtension.natDegree r := by
  let _ := lowerBorel_noZeroDivisors q
  exact OreExtension.natDegree_mul (sigmaE_injective q) hp hr

/-- `TauCeti.UqSl2.OreTower q` has no zero divisors for every nonzero `q : ℂ`. -/
theorem oreTower_noZeroDivisors (q : ℂ) [Fact (q ≠ 0)] :
    NoZeroDivisors (TauCeti.UqSl2.OreTower q) := by
  let _ := lowerBorel_noZeroDivisors q
  exact OreExtension.noZeroDivisors (sigmaE_injective q)

/-- `TauCeti.UqSl2.OreTower q` is a domain for every nonzero `q : ℂ`. -/
theorem oreTower_isDomain (q : ℂ) [Fact (q ≠ 0)] :
    IsDomain (TauCeti.UqSl2.OreTower q) := by
  let _ := lowerBorel_isDomain q
  exact OreExtension.isDomain (sigmaE_injective q)

/-- `QuantumGroup.UqSl2 ℂ q` has no zero divisors for every nonzero `q : ℂ`. -/
theorem genericUqSl2_noZeroDivisors (q : ℂ) [Fact (q ≠ 0)] :
    NoZeroDivisors (QuantumGroup.UqSl2 ℂ q) := by
  let _ := oreTower_noZeroDivisors q
  exact Function.Injective.noZeroDivisors (oreTowerToGenericEquiv q).symm
    (oreTowerToGenericEquiv q).symm.injective (map_zero _) (map_mul _)

/-- `QuantumGroup.UqSl2 ℂ q` is a domain for every nonzero `q : ℂ`. -/
theorem genericUqSl2_isDomain (q : ℂ) [Fact (q ≠ 0)] :
    IsDomain (QuantumGroup.UqSl2 ℂ q) := by
  let _ := oreTower_isDomain q
  exact MulEquiv.isDomain (TauCeti.UqSl2.OreTower q) (oreTowerToGenericEquiv q).symm.toMulEquiv

/-- `DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q` has no zero divisors for every
nonzero `q : ℂ`. -/
theorem rankOneDrinfeldJimbo_noZeroDivisors (q : ℂ) [Fact (q ≠ 0)] :
    NoZeroDivisors (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) := by
  let _ := oreTower_noZeroDivisors q
  exact Function.Injective.noZeroDivisors (oreTowerToRankOneDrinfeldJimboEquiv q).symm
    (oreTowerToRankOneDrinfeldJimboEquiv q).symm.injective (map_zero _) (map_mul _)

/-- `DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q` is a domain for every
nonzero `q : ℂ`. -/
theorem rankOneDrinfeldJimbo_isDomain (q : ℂ) [Fact (q ≠ 0)] :
    IsDomain (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum q) := by
  let _ := oreTower_isDomain q
  exact MulEquiv.isDomain (TauCeti.UqSl2.OreTower q)
    (oreTowerToRankOneDrinfeldJimboEquiv q).symm.toMulEquiv

/-- `genericLowerBorelSubalgebra q` is a domain for every nonzero `q : ℂ`. -/
theorem genericLowerBorelSubalgebra_isDomain (q : ℂ) [Fact (q ≠ 0)] :
    IsDomain (genericLowerBorelSubalgebra q) := by
  let _ := lowerBorel_isDomain q
  exact MulEquiv.isDomain (TauCeti.UqSl2.LowerBorel q)
    (lowerBorel_toGenericSubalgebra q).symm.toMulEquiv

/-- Concrete rational witness at `q = 2 : ℚ`: rank-one Drinfeld--Jimbo parameter evaluation,
quantum Serre vanishing, nonvanishing of `e`, noncommutativity of `e` and `f`, and
nontriviality. -/
theorem rankOneBridge_rat_two_witness :
    DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum (2 : ℚ) () = 2 ∧
      DrinfeldJimbo.serreExponent DrinfeldJimbo.sl2Datum () () = 0 ∧
      DrinfeldJimbo.quantumSerreTerm
        (DrinfeldJimbo.qRoot DrinfeldJimbo.sl2Datum (2 : ℚ) ()) 1
        (QuantumGroup.UqSl2.e (2 : ℚ)) (QuantumGroup.UqSl2.e (2 : ℚ)) = 0 ∧
      DrinfeldJimbo.e DrinfeldJimbo.sl2Datum (2 : ℚ) () ≠ 0 ∧
      ¬ Commute (DrinfeldJimbo.e DrinfeldJimbo.sl2Datum (2 : ℚ) ())
        (DrinfeldJimbo.f DrinfeldJimbo.sl2Datum (2 : ℚ) ()) ∧
      Nontrivial (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum (2 : ℚ)) := by
  have hq : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0 := QuantumGroup.UqSl2.rat_two_sub_inv_ne_zero
  refine ⟨qRoot_sl2Datum (2 : ℚ) (), serreExponent_sl2Datum () (),
    quantumSerreTerm_rankOne_one (2 : ℚ) (QuantumGroup.UqSl2.e (2 : ℚ)), ?_, ?_,
    @Equiv.nontrivial _ _ (rankOneDrinfeldJimboAlgEquiv (2 : ℚ)).toEquiv
      (QuantumGroup.UqSl2.nontrivial hq)⟩
  · intro he
    have h1 := congrArg (rankOneDrinfeldJimboAlgEquiv (2 : ℚ)) he
    simp only [rankOneDrinfeldJimboAlgEquiv_e, map_zero] at h1
    exact QuantumGroup.UqSl2.e_ne_zero hq h1
  · intro hcomm
    have h1 : Commute (QuantumGroup.UqSl2.e (2 : ℚ)) (QuantumGroup.UqSl2.f (2 : ℚ)) := by
      simpa using hcomm.map (rankOneDrinfeldJimboAlgEquiv (2 : ℚ))
    exact QuantumGroup.UqSl2.not_commute_e_f hq h1

/-- Concrete complex witness at `q = 2 : ℂ`: domain structure across the iterated Ore Borel
tower, `QuantumGroup.UqSl2 ℂ 2`, `DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum 2`,
`genericLowerBorelSubalgebra 2`, and nonvanishing of `e 2 * f 2`. -/
theorem oreBorelTower_complex_two_witness :
    let _ : Fact ((2 : ℂ) ≠ 0) := ⟨two_ne_zero⟩
    IsDomain (TauCeti.UqSl2.LowerBorel (2 : ℂ)) ∧
      IsDomain (TauCeti.UqSl2.OreTower (2 : ℂ)) ∧
      IsDomain (QuantumGroup.UqSl2 ℂ 2) ∧
      IsDomain (DrinfeldJimbo.QuantizedEnveloping DrinfeldJimbo.sl2Datum (2 : ℂ)) ∧
      IsDomain (genericLowerBorelSubalgebra (2 : ℂ)) ∧
      QuantumGroup.UqSl2.e (2 : ℂ) * QuantumGroup.UqSl2.f (2 : ℂ) ≠ 0 := by
  let _ : Fact ((2 : ℂ) ≠ 0) := ⟨two_ne_zero⟩
  have hdom : IsDomain (QuantumGroup.UqSl2 ℂ 2) := genericUqSl2_isDomain (2 : ℂ)
  have hq : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  have hef : QuantumGroup.UqSl2.e (2 : ℂ) * QuantumGroup.UqSl2.f (2 : ℂ) ≠ 0 :=
    mul_ne_zero (QuantumGroup.UqSl2.e_ne_zero hq) (QuantumGroup.UqSl2.f_ne_zero hq)
  exact ⟨lowerBorel_isDomain (2 : ℂ), oreTower_isDomain (2 : ℂ), hdom,
    rankOneDrinfeldJimbo_isDomain (2 : ℂ), genericLowerBorelSubalgebra_isDomain (2 : ℂ), hef⟩

end PBWAndDomains

end Algebra.UqSl2CarrierInterop
