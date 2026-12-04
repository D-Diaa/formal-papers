/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PaperLib.Combinatorics.BooleanFunction.SymmetricCorrelation
public import PaperLib.Computability.Circuit.BooleanDegreeClosure

import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.Polynomial.BooleanCubeSymmetric
import PaperLib.NumberTheory.Padics.KummerLucas

/-!
# Symmetric Boolean Functions and Prime-Power Modular Counting in Prime Characteristic

This module develops the polynomial theory of symmetric Boolean functions and prime-power modular
counting functions `MOD_{p^a}` over commutative rings and fields of prime characteristic `p`,
combining Lucas's base-`p` binomial congruence (`PaperLib.NumberTheory.Padics.KummerLucas`),
elementary symmetric polynomials on the Boolean cube
(`PaperLib.Algebra.Polynomial.BooleanCubeSymmetric`), canonical multilinearization
(`PaperLib.Computability.Circuit.BooleanDegreeClosure`), subset Möbius inversion
(`CslibFrontier.Foundations.BooleanAnalysis.Mobius`), and Bhatnagar–Gopalan–Lipton weight
periodicity (`PaperLib.Combinatorics.BooleanFunction.SymmetricCorrelation`). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.BooleanFunction.modResidueFun`: Boolean indicator of `weight x ≡ r [MOD m]`.
* `PaperLib.BooleanFunction.modZeroFun`: Boolean indicator of `m ∣ weight x`.
* `PaperLib.BooleanFunction.modFun`: Boolean indicator `MOD_m` of `¬ m ∣ weight x`.
* `PaperLib.BooleanFunction.RepresentsBool`: exact representation of a Boolean function by a
  multivariate polynomial over a commutative ring `R` via `0`/`1` bit evaluation.
* `PaperLib.BooleanFunction.IsWeightPeriodic`: `m`-periodicity of a function on `{0, 1}^ι` as a
  function of Hamming weight.
* `PaperLib.BooleanFunction.modPrimePowResiduePoly`,
  `PaperLib.BooleanFunction.modPrimePowZeroPoly`,
  `PaperLib.BooleanFunction.modPrimePowPoly`: canonical multilinear polynomials representing
  `modResidueFun (p ^ a) r`, `modZeroFun (p ^ a)`, and `modFun (p ^ a)` in characteristic `p`.

## Main results

* `PaperLib.BooleanFunction.esymm_mem_restrictDegree`,
  `PaperLib.BooleanFunction.totalDegree_esymm_le`,
  `PaperLib.BooleanFunction.totalDegree_esymm`: multilinearity and exact total degree of
  `MvPolynomial.esymm`.
* `PaperLib.BooleanFunction.evalBitString_esymm`,
  `PaperLib.BooleanFunction.evalBitString_esymm_prime_pow`,
  `PaperLib.BooleanFunction.prime_pow_dvd_weight_iff_forall_evalBitString_esymm_eq_zero`,
  `PaperLib.BooleanFunction.weight_modEq_prime_pow_iff_forall_evalBitString_esymm_eq`: base-`p`
  Hamming-weight digit extraction and prime-power divisibility/congruence tests via `esymm`.
* `PaperLib.BooleanFunction.eq_zero_of_mem_restrictDegree_of_evalBitString_eq_zero`,
  `PaperLib.BooleanFunction.eq_of_mem_restrictDegree_of_evalBitString_eq`: uniqueness of
  multilinear polynomials on `{0, 1}^ι` over any commutative ring `R`.
* `PaperLib.BooleanFunction.representsBool_modPrimePowResiduePoly`,
  `PaperLib.BooleanFunction.representsBool_modPrimePowPoly`,
  `PaperLib.BooleanFunction.prime_pow_sub_one_le_totalDegree_of_representsBool_modResidueFun`,
  `PaperLib.BooleanFunction.prime_pow_sub_one_le_totalDegree_of_representsBool_modFun`,
  `PaperLib.BooleanFunction.totalDegree_modPrimePowResiduePoly`,
  `PaperLib.BooleanFunction.totalDegree_modPrimePowPoly`,
  `PaperLib.BooleanFunction.existsUnique_multilinear_representsBool_modResidueFun`,
  `PaperLib.BooleanFunction.existsUnique_multilinear_representsBool_modFun`: exact multilinear
  representation, uniqueness, and sharp degree `p ^ a - 1` of `MOD_{p^a}` in characteristic `p`.
* `PaperLib.BooleanFunction.IsWeightSymmetric.isWeightPeriodic_of_evalBitString_totalDegree_lt`,
  `IsWeightSymmetric.isWeightPeriodic_bool_of_representsBool_totalDegree_lt`,
  `PaperLib.BooleanFunction.exists_multilinear_totalDegree_lt_of_isWeightPeriodic`,
  `PaperLib.BooleanFunction.exists_multilinear_totalDegree_lt_iff_isWeightPeriodic`,
  `PaperLib.BooleanFunction.exists_multilinear_representsBool_totalDegree_lt_iff_isWeightPeriodic`,
  `PaperLib.BooleanFunction.prime_pow_le_totalDegree_of_not_isWeightPeriodic`: exact equivalence
  between `p ^ k`-weight-periodicity and representability by a multilinear polynomial of degree
  `< p ^ k` over any commutative ring of prime characteristic `p`.

## References

* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*,
  American Journal of Mathematics **1** (1878), no. 2, 184–196.
  DOI: `10.2307/2369308`.
* Roman Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*, Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987),
  77–82 (1987). DOI: `10.1145/28395.28404`.
* Richard Beigel and Jun Tarui, *On ACC*, Computational Complexity **4** (1994), 350–366.
  DOI: `10.1007/BF01263423`.
* Nayantara Bhatnagar, Parikshit Gopalan, and Richard J. Lipton, *Symmetric polynomials over
  `Z_m` and simultaneous communication protocols*, Journal of Computer and System Sciences **72**
  (2006), no. 2, 252–285. DOI: `10.1016/j.jcss.2005.07.004`.
* Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012.
  DOI: `10.1007/978-3-642-24508-4`, ISBN `978-3-642-24507-7`.
* Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
  DOI: `10.1017/cbo9781139814782`.
-/

public section

namespace PaperLib.BooleanFunction

open Finset Cslib Cslib.BitString PaperLib.BooleanCube
open scoped BigOperators

/-! ### Section 1: Multilinear Elementary Symmetric Polynomials and Base-`p` Weight Digits -/

section EsymmDigits

private noncomputable def indFinsupp {ι : Type*} (S : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma indFinsupp_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ι) :
    indFinsupp S j = if j ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [indFinsupp]
  | insert a s ha ih =>
    simp only [indFinsupp, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    rw [show (∑ i ∈ s, Finsupp.single i 1) j = indFinsupp s j from rfl, ih]
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja, eq_comm]

private lemma indFinsupp_apply_le_one {ι : Type*} (S : Finset ι) (j : ι) :
    indFinsupp S j ≤ 1 := by
  classical
  rw [indFinsupp_apply]
  split_ifs <;> omega

private lemma indFinsupp_injective {ι : Type*} : Function.Injective (indFinsupp (ι := ι)) := by
  classical
  intro S T hST
  ext j
  have hj := congrArg (fun f : ι →₀ ℕ ↦ f j) hST
  simp only [indFinsupp_apply] at hj
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp_all

private lemma indFinsupp_sum {ι : Type*} (S : Finset ι) :
    (indFinsupp S).sum (fun _ k ↦ k) = #S := by
  classical
  have hsupp : (indFinsupp S).support = S := by
    ext j
    simp only [Finsupp.mem_support_iff, indFinsupp_apply]
    by_cases hj : j ∈ S <;> simp [hj]
  rw [Finsupp.sum, hsupp]
  calc
    ∑ x ∈ S, indFinsupp S x = ∑ _x ∈ S, (1 : ℕ) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [indFinsupp_apply, hx]
    _ = #S := by simp

private lemma monomial_indFinsupp_mem_restrictDegree {ι R : Type*} [CommSemiring R]
    (S : Finset ι) (c : R) :
    MvPolynomial.monomial (indFinsupp S) c ∈ MvPolynomial.restrictDegree ι R 1 := by
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs i
  have hseq : s = indFinsupp S := by
    have hmem := MvPolynomial.support_monomial_subset hs
    exact Finset.mem_singleton.mp hmem
  rw [hseq]
  exact indFinsupp_apply_le_one S i

/-- Every elementary symmetric polynomial `MvPolynomial.esymm ι R d` is multilinear (degree at most
`1` in each variable). -/
theorem esymm_mem_restrictDegree {ι R : Type*} [Fintype ι] [CommSemiring R] (d : ℕ) :
    MvPolynomial.esymm ι R d ∈ MvPolynomial.restrictDegree ι R 1 := by
  rw [MvPolynomial.esymm_eq_sum_monomial]
  exact Submodule.sum_mem _ fun t _ ↦ monomial_indFinsupp_mem_restrictDegree t 1

/-- The total degree of `MvPolynomial.esymm ι R d` is at most `d`. -/
theorem totalDegree_esymm_le {ι R : Type*} [Fintype ι] [CommSemiring R] (d : ℕ) :
    (MvPolynomial.esymm ι R d).totalDegree ≤ d := by
  rw [MvPolynomial.esymm_eq_sum_monomial]
  refine MvPolynomial.totalDegree_finsetSum_le fun t ht ↦ ?_
  have hcard : #t = d := (Finset.mem_powersetCard.mp ht).2
  refine (MvPolynomial.totalDegree_monomial_le _ 1).trans ?_
  change (indFinsupp t).sum (fun _ k ↦ k) ≤ d
  rw [indFinsupp_sum, hcard]

/-- Over a nontrivial commutative semiring `R`, the total degree of `MvPolynomial.esymm ι R d`
equals `d` whenever `d ≤ Fintype.card ι`. -/
theorem totalDegree_esymm {ι R : Type*} [Fintype ι] [CommSemiring R] [Nontrivial R]
    {d : ℕ} (hd : d ≤ Fintype.card ι) :
    (MvPolynomial.esymm ι R d).totalDegree = d := by
  classical
  refine le_antisymm (totalDegree_esymm_le d) ?_
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa)
  have hcoeff : (MvPolynomial.esymm ι R d).coeff (indFinsupp S) = 1 := by
    rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum]
    have hmem : S ∈ Finset.powersetCard d (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    rw [Finset.sum_eq_single S]
    · simp [indFinsupp]
    · intro t _ htS
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exact absurd (indFinsupp_injective heq) htS
    · intro hnot
      exact absurd hmem hnot
  have hsupp : indFinsupp S ∈ (MvPolynomial.esymm ι R d).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact one_ne_zero
  calc
    d = #S := hScard.symm
    _ = (indFinsupp S).sum (fun _ k ↦ k) := (indFinsupp_sum S).symm
    _ ≤ (MvPolynomial.esymm ι R d).totalDegree := MvPolynomial.le_totalDegree hsupp

private lemma evalBitString_eq_eval_boolCubePoint {ι R : Type*} [CommRing R]
    (P : MvPolynomial ι R) (x : ι → Bool) :
    evalBitString P x = MvPolynomial.eval (PaperLib.MvPolynomial.boolCubePoint R x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [evalBitString_mul, evalBitString_X, hp, map_mul, MvPolynomial.eval_X]
    cases h : x i <;> simp [h]

/-- Evaluating `MvPolynomial.esymm ι R d` at a Boolean vector `x : ι → Bool` yields the binomial
coefficient `(weight x).choose d` cast into `R`. -/
theorem evalBitString_esymm {ι R : Type*} [Fintype ι] [CommRing R] (d : ℕ) (x : ι → Bool) :
    evalBitString (MvPolynomial.esymm ι R d) x = ((weight x).choose d : R) := by
  rw [evalBitString_eq_eval_boolCubePoint, PaperLib.MvPolynomial.eval_esymm_boolCubePoint]
  rfl

/-- In prime characteristic `p`, evaluating `MvPolynomial.esymm ι R (p ^ j)` at a Boolean vector
`x : ι → Bool` extracts the `j`-th base-`p` digit of `weight x` cast into `R`. -/
theorem evalBitString_esymm_prime_pow {ι R : Type*} [Fintype ι] [CommRing R] {p : ℕ}
    [CharP R p] (hp : p.Prime) (j : ℕ) (x : ι → Bool) :
    evalBitString (MvPolynomial.esymm ι R (p ^ j)) x = ((weight x / p ^ j % p : ℕ) : R) := by
  rw [evalBitString_esymm]
  exact PaperLib.NumberTheory.choose_prime_pow_cast_eq_digit hp (weight x) j

/-- In `ZMod p` for prime `p`, evaluating `MvPolynomial.esymm ι (ZMod p) (p ^ j)` at a Boolean
vector `x : ι → Bool` extracts the `j`-th base-`p` digit of `weight x`. -/
theorem evalBitString_esymm_prime_pow_zmod {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (j : ℕ) (x : ι → Bool) :
    evalBitString (MvPolynomial.esymm ι (ZMod p) (p ^ j)) x =
      ((weight x / p ^ j % p : ℕ) : ZMod p) :=
  evalBitString_esymm_prime_pow hp j x

private lemma natCast_eq_natCast_iff_modEq {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (m n : ℕ) : (m : R) = (n : R) ↔ m ≡ n [MOD p] := by
  rcases le_total m n with hmn | hnm
  · rw [Nat.modEq_iff_dvd' hmn, ← CharP.cast_eq_zero_iff R p (n - m), Nat.cast_sub hmn,
      sub_eq_zero, eq_comm]
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hnm, ← CharP.cast_eq_zero_iff R p (m - n),
      Nat.cast_sub hnm, sub_eq_zero]

/-- In prime characteristic `p`, `p ^ a ∣ weight x` if and only if
`evalBitString (esymm ι R (p ^ j)) x = 0` for every `j < a`. -/
theorem prime_pow_dvd_weight_iff_forall_evalBitString_esymm_eq_zero {ι R : Type*} [Fintype ι]
    [CommRing R] {p a : ℕ} [CharP R p] (hp : p.Prime) (x : ι → Bool) :
    p ^ a ∣ weight x ↔ ∀ j < a, evalBitString (MvPolynomial.esymm ι R (p ^ j)) x = 0 := by
  rw [PaperLib.NumberTheory.prime_pow_dvd_iff_forall_prime_dvd_choose hp]
  refine forall₂_congr fun j _ ↦ ?_
  rw [evalBitString_esymm, CharP.cast_eq_zero_iff R p]

/-- In prime characteristic `p`, `weight x ≡ r [MOD p ^ a]` if and only if
`evalBitString (esymm ι R (p ^ j)) x = ((r / p ^ j % p : ℕ) : R)` for every `j < a`. -/
theorem weight_modEq_prime_pow_iff_forall_evalBitString_esymm_eq {ι R : Type*} [Fintype ι]
    [CommRing R] {p a r : ℕ} [CharP R p] (hp : p.Prime) (x : ι → Bool) :
    weight x ≡ r [MOD p ^ a] ↔
      ∀ j < a, evalBitString (MvPolynomial.esymm ι R (p ^ j)) x = ((r / p ^ j % p : ℕ) : R) := by
  rw [PaperLib.NumberTheory.modEq_prime_pow_iff_forall_choose_prime_pow_modEq hp]
  refine forall₂_congr fun j _ ↦ ?_
  rw [← natCast_eq_natCast_iff_modEq (R := R),
    PaperLib.NumberTheory.choose_prime_pow_cast_eq_digit hp r j, evalBitString_esymm]

end EsymmDigits

/-! ### Section 2: Modular Counting Functions, Polynomial Representation, and Weight Periodicity -/

section ModFunctions

/-- The Boolean residue-class indicator function `x ↦ decide (weight x ≡ r [MOD m])`. -/
def modResidueFun {ι : Type*} [Fintype ι] (m r : ℕ) (x : ι → Bool) : Bool :=
  decide (weight x ≡ r [MOD m])

/-- Definitional unfolding of `modResidueFun`. -/
theorem modResidueFun_def {ι : Type*} [Fintype ι] (m r : ℕ) :
    modResidueFun (ι := ι) m r = fun x ↦ decide (weight x ≡ r [MOD m]) := by rfl

/-- Application lemma for `modResidueFun`. -/
@[simp, grind =]
theorem modResidueFun_apply {ι : Type*} [Fintype ι] (m r : ℕ) (x : ι → Bool) :
    modResidueFun m r x = decide (weight x ≡ r [MOD m]) := by rfl

/-- The Boolean divisibility indicator function `x ↦ decide (m ∣ weight x)`. -/
def modZeroFun {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) : Bool :=
  decide (m ∣ weight x)

/-- Definitional unfolding of `modZeroFun`. -/
theorem modZeroFun_def {ι : Type*} [Fintype ι] (m : ℕ) :
    modZeroFun (ι := ι) m = fun x ↦ decide (m ∣ weight x) := by rfl

/-- Application lemma for `modZeroFun`. -/
@[simp, grind =]
theorem modZeroFun_apply {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) :
    modZeroFun m x = decide (m ∣ weight x) := by rfl

/-- The Boolean modular counting function `MOD_m`: `x ↦ decide (¬ m ∣ weight x)`. -/
def modFun {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) : Bool :=
  decide (¬ m ∣ weight x)

/-- Definitional unfolding of `modFun`. -/
theorem modFun_def {ι : Type*} [Fintype ι] (m : ℕ) :
    modFun (ι := ι) m = fun x ↦ decide (¬ m ∣ weight x) := by rfl

/-- Application lemma for `modFun`. -/
@[simp, grind =]
theorem modFun_apply {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) :
    modFun m x = decide (¬ m ∣ weight x) := by rfl

/-- `modZeroFun m` coincides with `modResidueFun m 0`. -/
theorem modZeroFun_eq_modResidueFun_zero {ι : Type*} [Fintype ι] (m : ℕ) :
    modZeroFun (ι := ι) m = modResidueFun m 0 :=
  funext fun x ↦ by simp only [modZeroFun_apply, modResidueFun_apply, Nat.modEq_zero_iff_dvd]

/-- `modFun m` is the pointwise Boolean negation of `modZeroFun m`. -/
theorem modFun_eq_not_modZeroFun {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) :
    modFun m x = !modZeroFun m x := by
  simp only [modFun_apply, modZeroFun_apply, decide_not]

/-- A polynomial `P : MvPolynomial ι R` *represents* `f : (ι → Bool) → Bool` over `R` if
`evalBitString P x = bitVal R (f x)` for every `x : ι → Bool`. -/
def RepresentsBool {ι R : Type*} [CommRing R] (P : MvPolynomial ι R)
    (f : (ι → Bool) → Bool) : Prop :=
  ∀ x : ι → Bool, evalBitString P x = bitVal R (f x)

/-- Definitional unfolding of `RepresentsBool`. -/
theorem representsBool_def {ι R : Type*} [CommRing R] (P : MvPolynomial ι R)
    (f : (ι → Bool) → Bool) :
    RepresentsBool P f = ∀ x : ι → Bool, evalBitString P x = bitVal R (f x) := by rfl

/-- Pointwise characterization of `RepresentsBool`. -/
theorem representsBool_iff {ι R : Type*} [CommRing R] {P : MvPolynomial ι R}
    {f : (ι → Bool) → Bool} :
    RepresentsBool P f ↔ ∀ x : ι → Bool, evalBitString P x = bitVal R (f x) := by rfl

/-- A function `f : (ι → Bool) → α` is `m`-*weight-periodic* if it depends only on
`weight x [MOD m]`. -/
def IsWeightPeriodic {ι α : Type*} [Fintype ι] (m : ℕ) (f : (ι → Bool) → α) : Prop :=
  ∀ ⦃x y : ι → Bool⦄, weight x ≡ weight y [MOD m] → f x = f y

/-- Definitional unfolding of `IsWeightPeriodic`. -/
theorem isWeightPeriodic_def {ι α : Type*} [Fintype ι] (m : ℕ) (f : (ι → Bool) → α) :
    IsWeightPeriodic m f = ∀ ⦃x y : ι → Bool⦄, weight x ≡ weight y [MOD m] → f x = f y := by rfl

/-- Characterization of `IsWeightPeriodic` via congruence of Hamming weights modulo `m`. -/
theorem isWeightPeriodic_iff {ι α : Type*} [Fintype ι] {m : ℕ} {f : (ι → Bool) → α} :
    IsWeightPeriodic m f ↔ ∀ x y : ι → Bool, weight x ≡ weight y [MOD m] → f x = f y := by rfl

/-- Every `m`-weight-periodic function is weight-symmetric. -/
theorem IsWeightPeriodic.isWeightSymmetric {ι α : Type*} [Fintype ι] {m : ℕ}
    {f : (ι → Bool) → α} (hf : IsWeightPeriodic m f) : IsWeightSymmetric f :=
  isWeightSymmetric_iff.mpr fun _ _ hxy ↦ hf (hxy ▸ Nat.ModEq.refl _)

/-- Post-composition preserves `m`-weight-periodicity. -/
theorem IsWeightPeriodic.comp {ι α β : Type*} [Fintype ι] {m : ℕ} {f : (ι → Bool) → α}
    (hf : IsWeightPeriodic m f) (g : α → β) :
    IsWeightPeriodic m (fun x ↦ g (f x)) := fun _ _ hxy ↦ congrArg g (hf hxy)

/-- `modResidueFun m r` is `m`-weight-periodic. -/
theorem isWeightPeriodic_modResidueFun {ι : Type*} [Fintype ι] (m r : ℕ) :
    IsWeightPeriodic m (modResidueFun (ι := ι) m r) := fun _ _ hxy ↦ by
  simp only [modResidueFun_apply, decide_eq_decide]
  exact ⟨fun hx ↦ hxy.symm.trans hx, fun hy ↦ hxy.trans hy⟩

/-- `modZeroFun m` is `m`-weight-periodic. -/
theorem isWeightPeriodic_modZeroFun {ι : Type*} [Fintype ι] (m : ℕ) :
    IsWeightPeriodic m (modZeroFun (ι := ι) m) := by
  rw [modZeroFun_eq_modResidueFun_zero]; exact isWeightPeriodic_modResidueFun m 0

/-- `modFun m` is `m`-weight-periodic. -/
theorem isWeightPeriodic_modFun {ι : Type*} [Fintype ι] (m : ℕ) :
    IsWeightPeriodic m (modFun (ι := ι) m) := by
  rw [show modFun (ι := ι) m = fun x ↦ !modZeroFun m x from funext (modFun_eq_not_modZeroFun m)]
  exact (isWeightPeriodic_modZeroFun m).comp not

end ModFunctions

/-! ### Section 3: Exact Multilinear Representation and Exact Degree of `MOD_{p^a}` -/

section ModPrimePowPoly

/-- The canonical multilinear polynomial representing `modResidueFun (p ^ a) r` over any
commutative ring `R` of prime characteristic `p`. -/
noncomputable def modPrimePowResiduePoly (ι R : Type*) [Fintype ι] [CommRing R]
    (p a r : ℕ) : MvPolynomial ι R :=
  multilinearize
    (∏ j ∈ Finset.range a,
      (1 - (MvPolynomial.esymm ι R (p ^ j) - MvPolynomial.C ((r / p ^ j % p : ℕ) : R)) ^ (p - 1)))

/-- Definitional unfolding of `modPrimePowResiduePoly`. -/
theorem modPrimePowResiduePoly_def (ι R : Type*) [Fintype ι] [CommRing R] (p a r : ℕ) :
    modPrimePowResiduePoly ι R p a r =
      multilinearize
        (∏ j ∈ Finset.range a,
          (1 - (MvPolynomial.esymm ι R (p ^ j) -
            MvPolynomial.C ((r / p ^ j % p : ℕ) : R)) ^ (p - 1))) := by rfl

/-- The canonical multilinear polynomial representing `modZeroFun (p ^ a)` in characteristic `p`. -/
noncomputable def modPrimePowZeroPoly (ι R : Type*) [Fintype ι] [CommRing R]
    (p a : ℕ) : MvPolynomial ι R :=
  modPrimePowResiduePoly ι R p a 0

/-- Definitional unfolding of `modPrimePowZeroPoly`. -/
theorem modPrimePowZeroPoly_def (ι R : Type*) [Fintype ι] [CommRing R] (p a : ℕ) :
    modPrimePowZeroPoly ι R p a = modPrimePowResiduePoly ι R p a 0 := by rfl

/-- The canonical multilinear polynomial representing `modFun (p ^ a)` (`MOD_{p^a}`) in
characteristic `p`. -/
noncomputable def modPrimePowPoly (ι R : Type*) [Fintype ι] [CommRing R]
    (p a : ℕ) : MvPolynomial ι R :=
  1 - modPrimePowZeroPoly ι R p a

/-- Definitional unfolding of `modPrimePowPoly`. -/
theorem modPrimePowPoly_def (ι R : Type*) [Fintype ι] [CommRing R] (p a : ℕ) :
    modPrimePowPoly ι R p a = 1 - modPrimePowZeroPoly ι R p a := by rfl

/-- `modPrimePowResiduePoly` is multilinear. -/
theorem modPrimePowResiduePoly_mem_restrictDegree {ι R : Type*} [Fintype ι] [CommRing R]
    (p a r : ℕ) : modPrimePowResiduePoly ι R p a r ∈ MvPolynomial.restrictDegree ι R 1 :=
  multilinearize_mem_restrictDegree _

/-- `modPrimePowZeroPoly` is multilinear. -/
theorem modPrimePowZeroPoly_mem_restrictDegree {ι R : Type*} [Fintype ι] [CommRing R]
    (p a : ℕ) : modPrimePowZeroPoly ι R p a ∈ MvPolynomial.restrictDegree ι R 1 :=
  modPrimePowResiduePoly_mem_restrictDegree p a 0

/-- `modPrimePowPoly` is multilinear. -/
theorem modPrimePowPoly_mem_restrictDegree {ι R : Type*} [Fintype ι] [CommRing R]
    (p a : ℕ) : modPrimePowPoly ι R p a ∈ MvPolynomial.restrictDegree ι R 1 := by
  have hone : (1 : MvPolynomial ι R) ∈ MvPolynomial.restrictDegree ι R 1 := by
    have h1 : MvPolynomial.monomial (indFinsupp (∅ : Finset ι)) (1 : R) = 1 := by simp [indFinsupp]
    exact h1 ▸ monomial_indFinsupp_mem_restrictDegree ∅ 1
  exact Submodule.sub_mem _ hone (modPrimePowZeroPoly_mem_restrictDegree p a)

private lemma totalDegree_prod_le {ι κ R : Type*} [CommSemiring R] (s : Finset κ)
    (f : κ → MvPolynomial ι R) :
    (∏ j ∈ s, f j).totalDegree ≤ ∑ j ∈ s, (f j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma sum_range_pred_mul_pow (p a : ℕ) :
    ∑ j ∈ Finset.range a, (p - 1) * p ^ j = p ^ a - 1 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · cases k <;> simp
    · have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp
      have h2 : 1 ≤ p * p ^ k := Nat.mul_pos hp h1
      rw [pow_succ']
      zify [hp, h1, h2]
      ring

private lemma totalDegree_one_sub_le {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) :
    (1 - P).totalDegree ≤ P.totalDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The total degree of `modPrimePowResiduePoly ι R p a r` is at most `p ^ a - 1`. -/
theorem totalDegree_modPrimePowResiduePoly_le {ι R : Type*} [Fintype ι] [CommRing R]
    (p a r : ℕ) : (modPrimePowResiduePoly ι R p a r).totalDegree ≤ p ^ a - 1 := by
  refine (totalDegree_multilinearize_le _).trans ((totalDegree_prod_le _ _).trans ?_)
  calc
    ∑ j ∈ Finset.range a,
        (1 - (MvPolynomial.esymm ι R (p ^ j) -
          MvPolynomial.C ((r / p ^ j % p : ℕ) : R)) ^ (p - 1)).totalDegree
      ≤ ∑ j ∈ Finset.range a, (p - 1) * p ^ j := by
        refine Finset.sum_le_sum fun j _ ↦
          (totalDegree_one_sub_le _).trans ((MvPolynomial.totalDegree_pow _ _).trans
            (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_sub _ _).trans
              (max_le (totalDegree_esymm_le (p ^ j))
                (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)))))
    _ = p ^ a - 1 := sum_range_pred_mul_pow p a

/-- For `p > 0`, `modPrimePowResiduePoly ι R p a r` has total degree `< p ^ a`. -/
theorem totalDegree_modPrimePowResiduePoly_lt {ι R : Type*} [Fintype ι] [CommRing R]
    {p : ℕ} (hp : 0 < p) (a r : ℕ) : (modPrimePowResiduePoly ι R p a r).totalDegree < p ^ a :=
  Nat.lt_of_le_of_lt (totalDegree_modPrimePowResiduePoly_le p a r)
    (Nat.sub_lt (pow_pos hp a) Nat.one_pos)

/-- The total degree of `modPrimePowZeroPoly ι R p a` is at most `p ^ a - 1`. -/
theorem totalDegree_modPrimePowZeroPoly_le {ι R : Type*} [Fintype ι] [CommRing R] (p a : ℕ) :
    (modPrimePowZeroPoly ι R p a).totalDegree ≤ p ^ a - 1 :=
  totalDegree_modPrimePowResiduePoly_le p a 0

/-- For `p > 0`, `modPrimePowZeroPoly ι R p a` has total degree `< p ^ a`. -/
theorem totalDegree_modPrimePowZeroPoly_lt {ι R : Type*} [Fintype ι] [CommRing R]
    {p : ℕ} (hp : 0 < p) (a : ℕ) : (modPrimePowZeroPoly ι R p a).totalDegree < p ^ a :=
  totalDegree_modPrimePowResiduePoly_lt hp a 0

/-- The total degree of `modPrimePowPoly ι R p a` is at most `p ^ a - 1`. -/
theorem totalDegree_modPrimePowPoly_le {ι R : Type*} [Fintype ι] [CommRing R] (p a : ℕ) :
    (modPrimePowPoly ι R p a).totalDegree ≤ p ^ a - 1 :=
  (totalDegree_one_sub_le _).trans (totalDegree_modPrimePowZeroPoly_le p a)

/-- For `p > 0`, `modPrimePowPoly ι R p a` has total degree `< p ^ a`. -/
theorem totalDegree_modPrimePowPoly_lt {ι R : Type*} [Fintype ι] [CommRing R]
    {p : ℕ} (hp : 0 < p) (a : ℕ) : (modPrimePowPoly ι R p a).totalDegree < p ^ a :=
  Nat.lt_of_le_of_lt (totalDegree_modPrimePowPoly_le p a)
    (Nat.sub_lt (pow_pos hp a) Nat.one_pos)

private lemma one_sub_natCast_sub_pow_prime_sub_one {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] (hp : p.Prime) {u v : ℕ} (hu : u < p) (hv : v < p) :
    (1 : R) - ((u : R) - (v : R)) ^ (p - 1) = if u = v then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (1 : ZMod p) - ((u : ZMod p) - (v : ZMod p)) ^ (p - 1) = if u = v then 1 else 0 := by
    by_cases huv : u = v
    · subst huv
      have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
      simp [zero_pow hp1]
    · simp only [huv, ite_false]
      have hne : ((u : ZMod p) - (v : ZMod p)) ≠ 0 := by
        intro hzero
        have heq : (u : ZMod p) = (v : ZMod p) := sub_eq_zero.mp hzero
        have hmod : u % p = v % p := (ZMod.natCast_eq_natCast_iff' u v p).mp heq
        rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hmod
        exact huv hmod
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
  have hmap := congrArg (ZMod.castHom dvd_rfl R) hz
  simpa [apply_ite] using hmap

/-- In any commutative ring `R` of prime characteristic `p`, `modPrimePowResiduePoly ι R p a r`
represents `modResidueFun (p ^ a) r`. -/
theorem representsBool_modPrimePowResiduePoly {ι R : Type*} [Fintype ι] [CommRing R]
    {p : ℕ} [CharP R p] (hp : p.Prime) (a r : ℕ) :
    RepresentsBool (modPrimePowResiduePoly ι R p a r) (modResidueFun (p ^ a) r) := by
  intro x
  rw [modPrimePowResiduePoly_def, evalBitString_multilinearize, evalBitString_prod]
  have hterm :
      ∀ j ∈ Finset.range a,
        evalBitString
          (1 - (MvPolynomial.esymm ι R (p ^ j) -
            MvPolynomial.C ((r / p ^ j % p : ℕ) : R)) ^ (p - 1)) x =
          if weight x / p ^ j % p = r / p ^ j % p then (1 : R) else 0 := by
    intro j _
    simp only [evalBitString_sub, evalBitString_one, evalBitString_pow, evalBitString_C,
      evalBitString_esymm_prime_pow hp]
    exact one_sub_natCast_sub_pow_prime_sub_one hp (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
  rw [Finset.prod_congr rfl hterm]
  have hiff : weight x ≡ r [MOD p ^ a] ↔ ∀ j < a, weight x / p ^ j % p = r / p ^ j % p := by
    rw [weight_modEq_prime_pow_iff_forall_evalBitString_esymm_eq (R := R) hp]
    refine forall₂_congr fun j _ ↦ ?_
    rw [evalBitString_esymm_prime_pow hp, natCast_eq_natCast_iff_modEq]
    constructor
    · intro hmod
      change weight x / p ^ j % p % p = r / p ^ j % p % p at hmod
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos), Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)] at hmod
    · intro heq
      rw [heq]
  by_cases hmod : weight x ≡ r [MOD p ^ a]
  · have hall := hiff.mp hmod
    have hprod :
        ∏ j ∈ Finset.range a, (if weight x / p ^ j % p = r / p ^ j % p then (1 : R) else 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [hall j (Finset.mem_range.mp hj)]
    simp [hprod, modResidueFun_apply, hmod]
  · have hex : ∃ j ∈ Finset.range a, weight x / p ^ j % p ≠ r / p ^ j % p := by
      by_contra hnot
      push Not at hnot
      exact hmod (hiff.mpr fun j hj ↦ hnot j (Finset.mem_range.mpr hj))
    obtain ⟨j₀, hj₀, hne⟩ := hex
    have hprod :
        ∏ j ∈ Finset.range a, (if weight x / p ^ j % p = r / p ^ j % p then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero hj₀ (by simp [hne])
    simp [hprod, modResidueFun_apply, hmod]

/-- In any commutative ring `R` of prime characteristic `p`, `modPrimePowZeroPoly ι R p a`
represents `modZeroFun (p ^ a)`. -/
theorem representsBool_modPrimePowZeroPoly {ι R : Type*} [Fintype ι] [CommRing R]
    {p : ℕ} [CharP R p] (hp : p.Prime) (a : ℕ) :
    RepresentsBool (modPrimePowZeroPoly ι R p a) (modZeroFun (p ^ a)) := by
  rw [modPrimePowZeroPoly_def, modZeroFun_eq_modResidueFun_zero]
  exact representsBool_modPrimePowResiduePoly hp a 0

/-- In any commutative ring `R` of prime characteristic `p`, `modPrimePowPoly ι R p a`
represents `modFun (p ^ a)` (`MOD_{p^a}`). -/
theorem representsBool_modPrimePowPoly {ι R : Type*} [Fintype ι] [CommRing R]
    {p : ℕ} [CharP R p] (hp : p.Prime) (a : ℕ) :
    RepresentsBool (modPrimePowPoly ι R p a) (modFun (p ^ a)) := by
  intro x
  rw [modPrimePowPoly_def, evalBitString_sub, evalBitString_one,
    representsBool_modPrimePowZeroPoly hp a x, modFun_eq_not_modZeroFun, bitVal_not]

private lemma eq_indFinsupp_support_of_le_one {ι : Type*} {d : ι →₀ ℕ} (hd : ∀ i, d i ≤ 1) :
    d = indFinsupp d.support := by
  classical
  ext i
  rw [indFinsupp_apply]
  by_cases hi : i ∈ d.support
  · simp only [hi, ite_true]
    have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle : d i ≤ 1 := hd i
    omega
  · simp only [hi, ite_false]
    exact Finsupp.notMem_support_iff.mp hi

private lemma evalBitString_monomial_indFinsupp {ι R : Type*} [CommRing R]
    (S : Finset ι) (c : R) (x : ι → Bool) :
    evalBitString (MvPolynomial.monomial (indFinsupp S) c) x = c * monomial R S x := by
  classical
  rw [MvPolynomial.monomial_eq, evalBitString_mul, evalBitString_C]
  congr 1
  rw [Finsupp.prod_of_support_subset (f := indFinsupp S) (s := S)]
  · rw [evalBitString_prod, monomial]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [indFinsupp_apply, hi]
  · intro i hi
    have hne : indFinsupp S i ≠ 0 := Finsupp.mem_support_iff.mp hi
    by_contra hnot
    exact hne (by simp [indFinsupp_apply, hnot])
  · intro i _
    rw [pow_zero]

/-- **Uniqueness of multilinear polynomials over any commutative ring**: a multilinear polynomial
`P ∈ MvPolynomial.restrictDegree ι R 1` vanishing on all of `{0, 1}^ι` is identically zero. -/
theorem eq_zero_of_mem_restrictDegree_of_evalBitString_eq_zero {ι R : Type*} [CommRing R]
    {P : MvPolynomial ι R} (hP : P ∈ MvPolynomial.restrictDegree ι R 1)
    (heval : ∀ x : ι → Bool, evalBitString P x = 0) : P = 0 := by
  classical
  have hle : ∀ d ∈ P.support, ∀ i : ι, d i ≤ 1 :=
    (MvPolynomial.mem_restrictDegree ι P 1).mp hP
  let I : Finset ι := P.support.biUnion Finsupp.support
  have hP_eq :
      P = ∑ S ∈ I.powerset, MvPolynomial.monomial (indFinsupp S) (P.coeff (indFinsupp S)) := by
    conv_lhs => rw [P.as_sum]
    have hsub : P.support ⊆ I.powerset.image (indFinsupp (ι := ι)) := by
      intro d hd
      refine Finset.mem_image.mpr ⟨d.support, ?_, (eq_indFinsupp_support_of_le_one (hle d hd)).symm⟩
      exact Finset.mem_powerset.mpr fun i hi ↦ Finset.mem_biUnion.mpr ⟨d, hd, hi⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun S _ T _ h ↦ indFinsupp_injective h)]
    · intro d _ hdnot
      rw [MvPolynomial.notMem_support_iff.mp hdnot, map_zero]
  have hcoeff_zero : ∀ U ∈ I.powerset, P.coeff (indFinsupp U) = 0 := by
    intro U hU
    have hmob_lhs :
        subsetMobius (fun T : Finset ι ↦ evalBitString P fun i ↦ decide (i ∈ T)) U = 0 := by
      simp [heval, subsetMobius]
    have hmob_rhs :
        subsetMobius (fun T : Finset ι ↦ evalBitString P fun i ↦ decide (i ∈ T)) U =
          P.coeff (indFinsupp U) := by
      have heval_T :
          (fun T : Finset ι ↦ evalBitString P fun i ↦ decide (i ∈ T)) =
            fun T ↦ ∑ S ∈ I.powerset,
              P.coeff (indFinsupp S) * monomial R S (fun i ↦ decide (i ∈ T)) := by
        funext T
        conv_lhs => rw [hP_eq]
        simp only [evalBitString_sum, evalBitString_monomial_indFinsupp]
      rw [heval_T, subsetMobius_sum]
      simp only [subsetMobius_const_mul, subsetMobius_monomial, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', hU, ite_true]
    exact hmob_rhs.symm.trans hmob_lhs
  ext d
  by_cases hd : d ∈ P.support
  · have hmem : d.support ∈ I.powerset := by
      rw [Finset.mem_powerset]
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨d, hd, hi⟩
    rw [eq_indFinsupp_support_of_le_one (hle d hd), hcoeff_zero d.support hmem]
    simp
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

/-- Two multilinear polynomials over any commutative ring `R` that agree on all of `{0, 1}^ι` are
equal. -/
theorem eq_of_mem_restrictDegree_of_evalBitString_eq {ι R : Type*} [CommRing R]
    {P Q : MvPolynomial ι R} (hP : P ∈ MvPolynomial.restrictDegree ι R 1)
    (hQ : Q ∈ MvPolynomial.restrictDegree ι R 1)
    (heval : ∀ x : ι → Bool, evalBitString P x = evalBitString Q x) : P = Q := by
  have hsub : P - Q = 0 :=
    eq_zero_of_mem_restrictDegree_of_evalBitString_eq_zero (Submodule.sub_mem _ hP hQ) fun x ↦ by
      rw [evalBitString_sub, heval x, sub_self]
  exact sub_eq_zero.mp hsub

private lemma one_ne_zero_of_charP_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) : (1 : R) ≠ 0 := fun h ↦
  hp.not_dvd_one ((CharP.cast_eq_zero_iff R p 1).mp (by simpa using h))

private lemma neg_one_pow_ne_zero_of_charP_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (k : ℕ) : (-1 : R) ^ k ≠ 0 := fun h ↦ by
  have hsq : ((-1 : R) ^ k) * ((-1 : R) ^ k) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [h, zero_mul] at hsq
  exact one_ne_zero_of_charP_prime hp hsq.symm

private lemma weight_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    weight (fun i : ι ↦ decide (i ∈ T)) = #T := by simp [weight]

/-- **Sharp degree lower bound for `modResidueFun (p ^ a) r`**: over any commutative ring `R` of
prime characteristic `p`, if `p ^ a - 1 ≤ Fintype.card ι`, every polynomial `P` representing
`modResidueFun (p ^ a) r` has total degree at least `p ^ a - 1`. -/
theorem prime_pow_sub_one_le_totalDegree_of_representsBool_modResidueFun {ι R : Type*}
    [Fintype ι] [CommRing R] {p a r : ℕ} [CharP R p] (hp : p.Prime)
    (hcard : p ^ a - 1 ≤ Fintype.card ι) {P : MvPolynomial ι R}
    (hP : RepresentsBool P (modResidueFun (p ^ a) r)) : p ^ a - 1 ≤ P.totalDegree := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa)
  let r₀ : ℕ := r % p ^ a
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have hr₀_lt : r₀ < p ^ a := Nat.mod_lt r hpa_pos
  have hr₀_le : r₀ ≤ p ^ a - 1 := Nat.le_sub_one_of_lt hr₀_lt
  have hmob :
      subsetMobius (fun T : Finset ι ↦ evalBitString P fun i ↦ decide (i ∈ T)) S =
        (-1 : R) ^ (p ^ a - 1) := by
    rw [subsetMobius]
    have hterm :
        ∀ T ∈ S.powerset,
          (-1 : ℤ) ^ (#S - #T) • evalBitString P (fun i ↦ decide (i ∈ T)) =
            if #T = r₀ then (-1 : R) ^ (#S - r₀) else 0 := by
      intro T hT
      have hTlt : #T < p ^ a :=
        Nat.lt_of_le_of_lt (hScard ▸ Finset.card_le_card (Finset.mem_powerset.mp hT))
          (Nat.sub_lt hpa_pos Nat.one_pos)
      have hiff : weight (fun i ↦ decide (i ∈ T)) ≡ r [MOD p ^ a] ↔ #T = r₀ := by
        rw [weight_indicator]; change #T % p ^ a = r % p ^ a ↔ #T = r₀; rw [Nat.mod_eq_of_lt hTlt]
      rw [hP, modResidueFun_apply]
      by_cases hTr : #T = r₀
      · simp only [hTr, ite_true, decide_eq_true (hiff.mpr hTr), bitVal_true, zsmul_eq_mul, mul_one]
        push_cast; rfl
      · simp only [hTr, ite_false, decide_eq_false (mt hiff.mp hTr), bitVal_false, smul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hScard,
      PaperLib.NumberTheory.choose_prime_pow_sub_one_cast hp hr₀_lt, ← pow_add,
      Nat.add_sub_of_le hr₀_le]
  by_contra hlt
  have hzero :
      subsetMobius (fun T : Finset ι ↦ evalBitString P fun i ↦ decide (i ∈ T)) S = 0 :=
    subsetMobius_eq_zero_of_mem_lowDegree (evalBitString_mem_lowDegree P le_rfl) (by omega)
  exact neg_one_pow_ne_zero_of_charP_prime hp (p ^ a - 1) (hmob.symm.trans hzero)

/-- **Sharp degree lower bound for `MOD_{p^a}`**: over any commutative ring `R` of prime
characteristic `p`, if `p ^ a - 1 ≤ Fintype.card ι`, every polynomial `P` representing
`modFun (p ^ a)` has total degree at least `p ^ a - 1`. -/
theorem prime_pow_sub_one_le_totalDegree_of_representsBool_modFun {ι R : Type*}
    [Fintype ι] [CommRing R] {p a : ℕ} [CharP R p] (hp : p.Prime)
    (hcard : p ^ a - 1 ≤ Fintype.card ι) {P : MvPolynomial ι R}
    (hP : RepresentsBool P (modFun (p ^ a))) : p ^ a - 1 ≤ P.totalDegree := by
  have h1P : RepresentsBool (1 - P) (modResidueFun (p ^ a) 0) := fun x ↦ by
    rw [evalBitString_sub, evalBitString_one, hP x, modFun_eq_not_modZeroFun, bitVal_not,
      sub_sub_cancel, ← modZeroFun_eq_modResidueFun_zero]
  exact (prime_pow_sub_one_le_totalDegree_of_representsBool_modResidueFun hp hcard h1P).trans
    (totalDegree_one_sub_le P)

/-- Over characteristic `p`, `modPrimePowResiduePoly ι R p a r` has exact degree `p ^ a - 1`
whenever `p ^ a - 1 ≤ Fintype.card ι`. -/
theorem totalDegree_modPrimePowResiduePoly {ι R : Type*} [Fintype ι] [CommRing R]
    {p a r : ℕ} [CharP R p] (hp : p.Prime) (hcard : p ^ a - 1 ≤ Fintype.card ι) :
    (modPrimePowResiduePoly ι R p a r).totalDegree = p ^ a - 1 :=
  le_antisymm (totalDegree_modPrimePowResiduePoly_le p a r)
    (prime_pow_sub_one_le_totalDegree_of_representsBool_modResidueFun hp hcard
      (representsBool_modPrimePowResiduePoly hp a r))

/-- Over characteristic `p`, `modPrimePowZeroPoly ι R p a` has exact degree `p ^ a - 1` whenever
`p ^ a - 1 ≤ Fintype.card ι`. -/
theorem totalDegree_modPrimePowZeroPoly {ι R : Type*} [Fintype ι] [CommRing R]
    {p a : ℕ} [CharP R p] (hp : p.Prime) (hcard : p ^ a - 1 ≤ Fintype.card ι) :
    (modPrimePowZeroPoly ι R p a).totalDegree = p ^ a - 1 :=
  totalDegree_modPrimePowResiduePoly hp hcard

/-- Over characteristic `p`, `modPrimePowPoly ι R p a` has exact degree `p ^ a - 1` whenever
`p ^ a - 1 ≤ Fintype.card ι`. -/
theorem totalDegree_modPrimePowPoly {ι R : Type*} [Fintype ι] [CommRing R]
    {p a : ℕ} [CharP R p] (hp : p.Prime) (hcard : p ^ a - 1 ≤ Fintype.card ι) :
    (modPrimePowPoly ι R p a).totalDegree = p ^ a - 1 :=
  le_antisymm (totalDegree_modPrimePowPoly_le p a)
    (prime_pow_sub_one_le_totalDegree_of_representsBool_modFun hp hcard
      (representsBool_modPrimePowPoly hp a))

/-- Existence and uniqueness of the multilinear polynomial representing `modResidueFun (p ^ a) r`
over any commutative ring `R` of prime characteristic `p`, with its sharp degree bounds. -/
theorem existsUnique_multilinear_representsBool_modResidueFun {ι R : Type*} [Fintype ι]
    [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime) (a r : ℕ) :
    ∃! P : MvPolynomial ι R,
      P ∈ MvPolynomial.restrictDegree ι R 1 ∧ RepresentsBool P (modResidueFun (p ^ a) r) ∧
      P.totalDegree ≤ p ^ a - 1 ∧ P.totalDegree < p ^ a ∧
      (p ^ a - 1 ≤ Fintype.card ι → P.totalDegree = p ^ a - 1) := by
  refine ⟨modPrimePowResiduePoly ι R p a r,
    ⟨modPrimePowResiduePoly_mem_restrictDegree p a r, representsBool_modPrimePowResiduePoly hp a r,
      totalDegree_modPrimePowResiduePoly_le p a r, totalDegree_modPrimePowResiduePoly_lt hp.pos a r,
      fun hcard ↦ totalDegree_modPrimePowResiduePoly hp hcard⟩, ?_⟩
  rintro Q ⟨hQ_ml, hQ_repr, -, -, -⟩
  exact eq_of_mem_restrictDegree_of_evalBitString_eq hQ_ml
    (modPrimePowResiduePoly_mem_restrictDegree p a r) fun x ↦
    (hQ_repr x).trans (representsBool_modPrimePowResiduePoly hp a r x).symm

/-- Existence and uniqueness of the multilinear polynomial representing `modFun (p ^ a)`
(`MOD_{p^a}`) over any commutative ring `R` of prime characteristic `p`,
  with sharp degree bounds. -/
theorem existsUnique_multilinear_representsBool_modFun {ι R : Type*} [Fintype ι]
    [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime) (a : ℕ) :
    ∃! P : MvPolynomial ι R,
      P ∈ MvPolynomial.restrictDegree ι R 1 ∧ RepresentsBool P (modFun (p ^ a)) ∧
      P.totalDegree ≤ p ^ a - 1 ∧ P.totalDegree < p ^ a ∧
      (p ^ a - 1 ≤ Fintype.card ι → P.totalDegree = p ^ a - 1) := by
  refine ⟨modPrimePowPoly ι R p a,
    ⟨modPrimePowPoly_mem_restrictDegree p a, representsBool_modPrimePowPoly hp a,
      totalDegree_modPrimePowPoly_le p a, totalDegree_modPrimePowPoly_lt hp.pos a,
      fun hcard ↦ totalDegree_modPrimePowPoly hp hcard⟩, ?_⟩
  rintro Q ⟨hQ_ml, hQ_repr, -, -, -⟩
  exact eq_of_mem_restrictDegree_of_evalBitString_eq hQ_ml
    (modPrimePowPoly_mem_restrictDegree p a) fun x ↦
    (hQ_repr x).trans (representsBool_modPrimePowPoly hp a x).symm

end ModPrimePowPoly

/-! ### Section 4: The Periodicity Theorem and Exact Degree-`< p^k` Characterization -/

section PeriodicityCharacterization

/-- **Weight periodicity of low-degree symmetric polynomials**: over a commutative ring `R` of
prime characteristic `p`, any weight-symmetric `f : (ι → Bool) → R` represented on `{0, 1}^ι` by a
polynomial `P` of total degree `< p ^ k` is `p ^ k`-weight-periodic. -/
theorem IsWeightSymmetric.isWeightPeriodic_of_evalBitString_totalDegree_lt {ι R : Type*}
    [Fintype ι] [CommRing R] {p k : ℕ} [CharP R p] (hp : p.Prime) {f : (ι → Bool) → R}
    (hf : IsWeightSymmetric f) (P : MvPolynomial ι R) (hdeg : P.totalDegree < p ^ k)
    (heval : ∀ x : ι → Bool, evalBitString P x = f x) : IsWeightPeriodic (p ^ k) f := fun _ _ hw ↦
  hf.eq_of_weight_modEq_prime_pow hp hdeg
    ((funext heval : evalBitString P = f) ▸ evalBitString_mem_lowDegree P le_rfl) hw

private lemma bitVal_injective_of_charP_prime {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) : Function.Injective (bitVal R) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact absurd hab.symm (one_ne_zero_of_charP_prime hp)
  · exact absurd hab (one_ne_zero_of_charP_prime hp)
  · rfl

/-- **Weight periodicity of low-degree symmetric Boolean functions**: over a commutative ring `R`
of prime characteristic `p`, any weight-symmetric Boolean function represented by a polynomial of
total degree `< p ^ k` is `p ^ k`-weight-periodic. -/
theorem IsWeightSymmetric.isWeightPeriodic_bool_of_representsBool_totalDegree_lt {ι R : Type*}
    [Fintype ι] [CommRing R] {p k : ℕ} [CharP R p] (hp : p.Prime) {f : (ι → Bool) → Bool}
    (hf : IsWeightSymmetric f) (P : MvPolynomial ι R) (hdeg : P.totalDegree < p ^ k)
    (hP : RepresentsBool P f) :
    IsWeightPeriodic (p ^ k) f := by
  have hsym : IsWeightSymmetric (fun x ↦ bitVal R (f x)) := by
    rw [isWeightSymmetric_iff]
    intro x y hw
    exact congrArg (bitVal R) ((isWeightSymmetric_iff.mp hf) x y hw)
  have hper := hsym.isWeightPeriodic_of_evalBitString_totalDegree_lt hp P hdeg hP
  intro x y hw
  exact bitVal_injective_of_charP_prime hp (hper hw)

/-- Specialization of weight periodicity to `Cslib.BooleanFunction n` over `ZMod p`. -/
theorem booleanFunction_isSymmetric_isWeightPeriodic_of_representsBool {n p k : ℕ} (hp : p.Prime)
    {f : Cslib.BooleanFunction n} (hf : f.IsSymmetric)
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree < p ^ k) (hP : RepresentsBool P f) :
    IsWeightPeriodic (p ^ k) f :=
  IsWeightSymmetric.isWeightPeriodic_bool_of_representsBool_totalDegree_lt hp
    (isWeightSymmetric_iff_booleanFunction_isSymmetric.mpr hf) P hdeg hP

/-- **Converse of the periodicity theorem**: over a commutative ring `R` of prime characteristic
`p`, every `p ^ k`-weight-periodic function `f : (ι → Bool) → R` is represented on `{0, 1}^ι` by
a multilinear polynomial of total degree at most `p ^ k - 1 < p ^ k`. -/
theorem exists_multilinear_totalDegree_lt_of_isWeightPeriodic {ι R : Type*} [Fintype ι]
    [CommRing R] {p k : ℕ} [CharP R p] (hp : p.Prime) {f : (ι → Bool) → R}
    (hf : IsWeightPeriodic (p ^ k) f) :
    ∃ P : MvPolynomial ι R,
      P ∈ MvPolynomial.restrictDegree ι R 1 ∧ P.totalDegree ≤ p ^ k - 1 ∧
      P.totalDegree < p ^ k ∧ ∀ x : ι → Bool, evalBitString P x = f x := by
  classical
  let c : ℕ → R := fun r ↦
    if h : ∃ y : ι → Bool, weight y ≡ r [MOD p ^ k] then f h.choose else 0
  let P : MvPolynomial ι R :=
    ∑ r ∈ Finset.range (p ^ k), MvPolynomial.C (c r) * modPrimePowResiduePoly ι R p k r
  have hdeg_le : P.totalDegree ≤ p ^ k - 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa using totalDegree_modPrimePowResiduePoly_le (ι := ι) (R := R) p k r)
  refine ⟨P, Submodule.sum_mem _ fun r _ ↦ by
      rw [MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (modPrimePowResiduePoly_mem_restrictDegree p k r),
    hdeg_le, Nat.lt_of_le_of_lt hdeg_le (Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos), fun x ↦ ?_⟩
  let r₀ : ℕ := weight x % p ^ k
  have hr₀_mem : r₀ ∈ Finset.range (p ^ k) :=
    Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos k))
  have heval :
      evalBitString P x =
        ∑ r ∈ Finset.range (p ^ k), c r * bitVal R (modResidueFun (p ^ k) r x) := by
    simp only [P, evalBitString_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [evalBitString_mul, evalBitString_C, representsBool_modPrimePowResiduePoly hp k r x]
  rw [heval, Finset.sum_eq_single r₀]
  · have hmod : weight x ≡ r₀ [MOD p ^ k] := (Nat.mod_modEq (weight x) (p ^ k)).symm
    rw [modResidueFun_apply, decide_eq_true hmod, bitVal_true, mul_one]
    have hex : ∃ y : ι → Bool, weight y ≡ r₀ [MOD p ^ k] := ⟨x, hmod⟩
    simp only [c, hex, dite_true]
    exact hf (hex.choose_spec.trans hmod.symm)
  · intro r hr hne
    have hnot : ¬ weight x ≡ r [MOD p ^ k] := fun hmod ↦ hne <| by
      change weight x % p ^ k = r % p ^ k at hmod
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at hmod
      exact hmod.symm
    rw [modResidueFun_apply, decide_eq_false hnot, bitVal_false, mul_zero]
  · exact fun hnot ↦ absurd hr₀_mem hnot

/-- **Exact degree-`< p ^ k` characterization for `R`-valued weight-symmetric functions**: over a
commutative ring `R` of prime characteristic `p`, a weight-symmetric `f : (ι → Bool) → R` is
represented by a multilinear polynomial of degree `< p ^ k` iff `f` is `p ^ k`-weight-periodic. -/
theorem exists_multilinear_totalDegree_lt_iff_isWeightPeriodic {ι R : Type*} [Fintype ι]
    [CommRing R] {p k : ℕ} [CharP R p] (hp : p.Prime) {f : (ι → Bool) → R}
    (hf : IsWeightSymmetric f) :
    (∃ P : MvPolynomial ι R, P ∈ MvPolynomial.restrictDegree ι R 1 ∧ P.totalDegree < p ^ k ∧
      ∀ x : ι → Bool, evalBitString P x = f x) ↔ IsWeightPeriodic (p ^ k) f :=
  ⟨fun ⟨P, _, hdeg, heval⟩ ↦ hf.isWeightPeriodic_of_evalBitString_totalDegree_lt hp P hdeg heval,
    fun hper ↦ let ⟨P, hml, _, hlt, heval⟩ :=
      exists_multilinear_totalDegree_lt_of_isWeightPeriodic hp hper; ⟨P, hml, hlt, heval⟩⟩

/-- **Exact degree-`< p ^ k` characterization for symmetric Boolean functions**: over a commutative
ring `R` of prime characteristic `p`, a weight-symmetric `f : (ι → Bool) → Bool` is represented by
a multilinear polynomial of degree `< p ^ k` iff `f` is `p ^ k`-weight-periodic. -/
theorem exists_multilinear_representsBool_totalDegree_lt_iff_isWeightPeriodic {ι R : Type*}
    [Fintype ι] [CommRing R] {p k : ℕ} [CharP R p] (hp : p.Prime) {f : (ι → Bool) → Bool}
    (hf : IsWeightSymmetric f) :
    (∃ P : MvPolynomial ι R, P ∈ MvPolynomial.restrictDegree ι R 1 ∧ P.totalDegree < p ^ k ∧
      RepresentsBool P f) ↔ IsWeightPeriodic (p ^ k) f :=
  ⟨fun ⟨P, _, hdeg, hP⟩ ↦ hf.isWeightPeriodic_bool_of_representsBool_totalDegree_lt hp P hdeg hP,
    fun hper ↦ let ⟨P, hml, _, hlt, heval⟩ :=
      exists_multilinear_totalDegree_lt_of_isWeightPeriodic (R := R) hp (hper.comp (bitVal R))
      ⟨P, hml, hlt, heval⟩⟩

/-- **Degree lower bound from non-periodicity**: if a weight-symmetric Boolean function is not
`p ^ k`-weight-periodic, then every polynomial representing it over a commutative ring `R` of
prime characteristic `p` has total degree at least `p ^ k`. -/
theorem prime_pow_le_totalDegree_of_not_isWeightPeriodic {ι R : Type*} [Fintype ι]
    [CommRing R] {p k : ℕ} [CharP R p] (hp : p.Prime) {f : (ι → Bool) → Bool}
    (hf : IsWeightSymmetric f) (hnot : ¬ IsWeightPeriodic (p ^ k) f)
    {P : MvPolynomial ι R} (hP : RepresentsBool P f) : p ^ k ≤ P.totalDegree := by
  by_contra hlt
  exact hnot (hf.isWeightPeriodic_bool_of_representsBool_totalDegree_lt hp P
    (Nat.lt_of_not_ge hlt) hP)

end PeriodicityCharacterization

/-! ### Concrete Non-Degenerate Examples -/

example :
    modPrimePowPoly (Fin 4) (ZMod 2) 2 2 ∈ MvPolynomial.restrictDegree (Fin 4) (ZMod 2) 1 ∧
    RepresentsBool (modPrimePowPoly (Fin 4) (ZMod 2) 2 2) (modFun (ι := Fin 4) 4) ∧
    (modPrimePowPoly (Fin 4) (ZMod 2) 2 2).totalDegree = 3 ∧
    (modPrimePowPoly (Fin 4) (ZMod 2) 2 2).totalDegree < 4 ∧
    IsWeightPeriodic 4 (modFun (ι := Fin 4) 4) ∧
    ¬ IsWeightPeriodic 2 (modFun (ι := Fin 4) 4) ∧
    ∀ Q : MvPolynomial (Fin 4) (ZMod 2),
      RepresentsBool Q (modFun (ι := Fin 4) 4) → 3 ≤ Q.totalDegree := by
  have hdeg : (modPrimePowPoly (Fin 4) (ZMod 2) 2 2).totalDegree = 3 :=
    totalDegree_modPrimePowPoly Nat.prime_two (by decide : 2 ^ 2 - 1 ≤ Fintype.card (Fin 4))
  refine ⟨modPrimePowPoly_mem_restrictDegree 2 2, representsBool_modPrimePowPoly Nat.prime_two 2,
    hdeg, by omega, isWeightPeriodic_modFun 4, ?_, fun Q hQ ↦
      prime_pow_sub_one_le_totalDegree_of_representsBool_modFun Nat.prime_two
        (by decide : 2 ^ 2 - 1 ≤ Fintype.card (Fin 4)) hQ⟩
  intro hper2
  have hval := hper2 (x := fun _ : Fin 4 ↦ false) (y := fun i : Fin 4 ↦ decide (i.val < 2))
    (by decide)
  have hne : modFun (ι := Fin 4) 4 (fun _ ↦ false) ≠
      modFun (ι := Fin 4) 4 (fun i ↦ decide (i.val < 2)) := by decide
  exact hne hval

example :
    modPrimePowPoly (Fin 9) (ZMod 3) 3 2 ∈ MvPolynomial.restrictDegree (Fin 9) (ZMod 3) 1 ∧
    RepresentsBool (modPrimePowPoly (Fin 9) (ZMod 3) 3 2) (modFun (ι := Fin 9) 9) ∧
    (modPrimePowPoly (Fin 9) (ZMod 3) 3 2).totalDegree = 8 ∧
    (modPrimePowPoly (Fin 9) (ZMod 3) 3 2).totalDegree < 9 := by
  have hdeg : (modPrimePowPoly (Fin 9) (ZMod 3) 3 2).totalDegree = 8 :=
    totalDegree_modPrimePowPoly Nat.prime_three (by decide : 3 ^ 2 - 1 ≤ Fintype.card (Fin 9))
  exact ⟨modPrimePowPoly_mem_restrictDegree 3 2,
    representsBool_modPrimePowPoly Nat.prime_three 2, hdeg, by omega⟩

end PaperLib.BooleanFunction
