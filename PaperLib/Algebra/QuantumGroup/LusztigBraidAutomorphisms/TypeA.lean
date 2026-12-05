/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo.TypeA
public import PaperLib.Algebra.QuantumGroup.LusztigBraidAutomorphisms

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import PaperLib.Algebra.OreExtension.QuantumBorelTowerInterop.UqSl2OreBorelDrinfeldJimboBridge

/-!
# Type-$A_{n-1}$ Lusztig Braid Group Automorphisms and Integral Stability

Constructs Lusztig's braid group automorphisms in type $A_{n-1}$ ($q - q^{-1} \neq 0$,
$q + q^{-1} \neq 0$) over an arbitrary field $K$, proves their Artin braid group relations and
adjacent divided-power formulas, and establishes stability on Lusztig's integral form
$U_{\mathcal{A}}(\mathfrak{sl}_n)$. All results hold under standard Lean axioms.

## Main definitions

* `typeABraidHom`, `typeABraidInvHom`, `typeABraid`, `typeABraidIntegral`

## Main results

* `typeABraid_comp_symm`, `typeABraid_comm`, `typeABraid_braid`, `typeABraid_eDiv_adj`,
  `typeABraid_fDiv_adj`, `typeABraid_mem_lusztigForm`, `typeABraidIntegral_braid`

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, 1995,
  ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.

## Tags

quantum group, Drinfeld-Jimbo, type A, Lusztig braid automorphism, Artin braid relation
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.DrinfeldJimbo.Lusztig

open PaperLib.DrinfeldJimbo TypeA MulOpposite

universe u v w

section TypeAHelpers

open RestrictScalars (ringEquiv)

private abbrev toGen {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV ≃+* GenericEnveloping D :=
  (ringEquiv LaurentRing GenericField (QuantizedEnveloping D genericV)).symm

private lemma sl2_qRoot {K : Type v} [Field K] (q : K) : qRoot sl2Datum q () = q :=
  Algebra.UqSl2CarrierInterop.qRoot_sl2Datum q ()

private lemma signed_v_zpow_smul_mem {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (k : ℕ) (m : ℤ) {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) :
    toGen D (((-1 : GenericField) ^ k * genericV ^ m) • x) ∈ lusztigForm D := by
  have hsmul (a : LaurentRing) (y : QuantizedEnveloping D genericV) :
      toGen D (algebraMap LaurentRing GenericField a • y) = a • toGen D y := rfl
  rw [mul_smul, show (-1 : GenericField) ^ k =
      algebraMap LaurentRing GenericField ((-1 : LaurentRing) ^ k) by simp,
    ← algebraMap_T m, hsmul, hsmul]
  exact (lusztigForm D).smul_mem ((lusztigForm D).smul_mem hx _) _

private lemma mem_mul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    {x y : QuantizedEnveloping D genericV}
    (hx : toGen D x ∈ lusztigForm D) (hy : toGen D y ∈ lusztigForm D) :
    toGen D (x * y) ∈ lusztigForm D := by rw [map_mul]; exact (lusztigForm D).mul_mem hx hy

private lemma mem_pow {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) (n : ℕ) :
    toGen D (x ^ n) ∈ lusztigForm D := by rw [map_pow]; exact (lusztigForm D).pow_mem hx n

private lemma algEquiv_mem_lusztig {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (φ : QuantizedEnveloping D genericV ≃ₐ[GenericField] QuantizedEnveloping D genericV)
    (he : ∀ i n, toGen D (φ (eDiv D genericV i n)) ∈ lusztigForm D)
    (hf : ∀ i n, toGen D (φ (fDiv D genericV i n)) ∈ lusztigForm D)
    (hk : ∀ i, toGen D (φ (k D genericV i)) ∈ lusztigForm D)
    (hkI : ∀ i, toGen D (φ (kInv D genericV i)) ∈ lusztigForm D)
    {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) :
    toGen D (φ x) ∈ lusztigForm D := by
  let ψ : GenericEnveloping D →ₐ[LaurentRing] GenericEnveloping D :=
    { toRingHom := (toGen D).toRingHom.comp (φ.toRingHom.comp (toGen D).symm.toRingHom)
      commutes' := fun a ↦ by
        change toGen D (φ (algebraMap GenericField _ (algebraMap LaurentRing GenericField a))) = _
        rw [φ.commutes]; rfl }
  exact lusztigForm_induction D (p := fun y ↦ ψ y ∈ lusztigForm D) he hf hk hkI
    (fun a ↦ by rw [AlgHom.commutes]; exact (lusztigForm D).algebraMap_mem a)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (lusztigForm D).add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact (lusztigForm D).mul_mem ha hb) hx

private def algEquivOfLusztig {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (φ : QuantizedEnveloping D genericV ≃ₐ[GenericField] QuantizedEnveloping D genericV)
    (h1 : ∀ {x : QuantizedEnveloping D genericV}, (x : GenericEnveloping D) ∈ lusztigForm D →
      ((φ x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈ lusztigForm D)
    (h2 : ∀ {x : QuantizedEnveloping D genericV}, (x : GenericEnveloping D) ∈ lusztigForm D →
      ((φ.symm x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈ lusztigForm D) :
    lusztigForm D ≃ₐ[LaurentRing] lusztigForm D :=
  let mk (ψ : QuantizedEnveloping D genericV ≃ₐ[GenericField] QuantizedEnveloping D genericV)
      (h : ∀ {x : QuantizedEnveloping D genericV}, (x : GenericEnveloping D) ∈ lusztigForm D →
        ((ψ x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈ lusztigForm D) :
      lusztigForm D →ₐ[LaurentRing] lusztigForm D :=
    { toFun := fun u ↦ ⟨toGen D (ψ ((toGen D).symm u.1)), h u.2⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp)
      commutes' := fun a ↦ Subtype.ext <| by
        change toGen D (ψ (algebraMap GenericField _ (algebraMap LaurentRing GenericField a))) = _
        rw [ψ.commutes]; rfl }
  AlgEquiv.ofAlgHom (mk φ h1) (mk φ.symm h2)
    (AlgHom.ext fun u ↦ Subtype.ext (by simp [mk])) (AlgHom.ext fun u ↦ Subtype.ext (by simp [mk]))

private lemma mul_pred_even (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma qPow_comm_pow {K : Type v} [Field K] {A : Type w} [Semiring A] [Algebra K A]
    {c : K} {x y : A} (h : y * x = c • (x * y)) (n : ℕ) :
    (x * y) ^ n = c ^ (n * (n - 1) / 2) • (x ^ n * y ^ n) := by
  have hyx (k : ℕ) : y ^ k * x = c ^ k • (x * y ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        pow_succ', mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc (x ^ n), ← mul_assoc (y ^ n), hyx, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc (x ^ n) (x * y ^ n), ← mul_assoc (x ^ n) x,
      ← pow_succ, mul_assoc (x ^ (n + 1)), ← pow_succ]; congr 2; rw [Nat.add_sub_cancel]
    have h1 := mul_pred_even n; have h2 := mul_pred_even (n + 1); rw [Nat.add_sub_cancel] at h2
    have h3 : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n <;> [rfl; (rw [Nat.add_sub_cancel]; ring)]
    omega

private lemma neg_qPow_div {K : Type v} [Field K] {A : Type w} [Ring A] [Algebra K A]
    {q s : K} {x y : A} (n : ℕ) (e : ℤ) (h : y * x = q ^ e • (x * y)) :
    s • (-(x * y)) ^ n =
      ((-1 : K) ^ n * q ^ (e * (n * (n - 1) / 2 : ℕ))) • (s • (x ^ n * y ^ n)) := by
  rw [← neg_one_smul K (x * y), smul_pow, qPow_comm_pow h n, smul_smul, smul_smul, smul_smul,
    ← zpow_natCast (q ^ e), ← zpow_mul]; congr 1; ring

private lemma unop_sum {α β : Type*} [AddCommMonoid α] (s : Finset β) (f : β → αᵐᵒᵖ) :
    MulOpposite.unop (∑ x ∈ s, f x) = ∑ x ∈ s, MulOpposite.unop (f x) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, MulOpposite.unop_add, ih, Finset.sum_insert ha]

end TypeAHelpers

section TypeABraid

variable {K : Type v} [Field K]

private abbrev isAdj {n : ℕ} (i j : Fin (n - 1)) : Prop := (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i

private abbrev isDist {n : ℕ} (i j : Fin (n - 1)) : Prop := (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i

private abbrev tE {n : ℕ} (q : K) := e (typeADatum n) q

private abbrev tF {n : ℕ} (q : K) := f (typeADatum n) q

private abbrev tK {n : ℕ} (q : K) := k (typeADatum n) q

private abbrev tKI {n : ℕ} (q : K) := kInv (typeADatum n) q

private abbrev qI (q : K) (m : ℤ) : K := TauCeti.quantumInteger q m

private abbrev qF (q : K) (m : ℕ) : K := TauCeti.quantumFactorial q m

private lemma qF_succ (q : K) (m : ℕ) : qF q (m + 1) = qF q m * qI q ((m : ℤ) + 1) :=
  TauCeti.quantumFactorial_succ q m

private abbrev serreP {A : Type w} [Ring A] [Algebra K A] (q : K) (a b : A) : A :=
  a * a * b - (q + q⁻¹) • (a * b * a) + b * (a * a)

private abbrev qBr {A : Type w} [Ring A] [Algebra K A] (q : K) (a b : A) : A :=
  -(a * b) + q⁻¹ • (b * a)

private lemma fin_tri {n : ℕ} (i j : Fin (n - 1)) : i = j ∨ isAdj i j ∨ isDist i j := by
  by_cases h : i = j
  · exact Or.inl h
  · right; have : (i : ℕ) ≠ j := fun heq ↦ h (Fin.ext heq); omega

private lemma ne_of_adj {n : ℕ} {i j : Fin (n - 1)} (h : isAdj i j) : i ≠ j := by rintro rfl; omega

private lemma ne_of_dist {n : ℕ} {i j : Fin (n - 1)} (h : isDist i j) : i ≠ j := by
  rintro rfl; omega

private lemma not_adj_of_dist {n : ℕ} {i j : Fin (n - 1)} (h : isDist i j) : ¬ isAdj i j := by omega

private lemma sub_inv_ne_imp_ne {q : K} (hq : q - q⁻¹ ≠ 0) : q ≠ 0 := by rintro rfl; simp at hq

private lemma ef_comm {n : ℕ} {q : K} {i j : Fin (n - 1)} (h : i ≠ j) :
    tE q i * tF q j = tF q j * tE q i := sub_eq_zero.mp (e_mul_f_of_ne (typeADatum n) q h)

private lemma comm_qbracket_left {A : Type w} [Ring A] [Algebra K A] {c : K} {x y z : A}
    (hx : Commute x z) (hy : Commute y z) : Commute (-(x * y) + c • (y * x)) z :=
  ((hx.mul_left hy).neg_left).add_left ((hy.mul_left hx).smul_left c)

private lemma serre_factor_left {A : Type w} [Ring A] [Algebra K A] {q : K} (hq : q ≠ 0) (X Y : A) :
    serreP q Y X = Y * (Y * X - q • (X * Y)) - q⁻¹ • ((Y * X - q • (X * Y)) * Y) := by
  simp only [serreP, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
    inv_mul_cancel₀ hq, one_smul, add_smul, mul_assoc]; abel

private lemma serre_factor_right {A : Type w} [Ring A] [Algebra K A] {q : K} (hq : q ≠ 0)
    (X Y : A) : serreP q X Y = X * (X * Y - q⁻¹ • (Y * X)) - q • ((X * Y - q⁻¹ • (Y * X)) * X) := by
  simp only [serreP, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
    mul_inv_cancel₀ hq, one_smul, add_smul, mul_assoc]; abel

private lemma f_serre_op {n : ℕ} {q : K} {i j : Fin (n - 1)} (h : isAdj i j) :
    serreP q⁻¹ (op (tF q i)) (op (tF q j)) = 0 := by
  simp only [serreP, inv_inv, add_comm q⁻¹ q]
  have h0 := congrArg op (f_serre q h)
  simp only [op_zero, op_add, op_sub, op_smul, op_mul, mul_assoc] at h0
  rw [← h0]; simp only [mul_assoc]; abel

private lemma unop_serre_zero {A : Type w} [Ring A] [Algebra K A] {q : K} {x y : A}
    (h : serreP q⁻¹ (op x) (op y) = 0) : serreP q x y = 0 := by
  have hu := congrArg unop h
  simp only [serreP, inv_inv, unop_zero, unop_add, unop_sub, unop_smul, unop_mul, unop_op,
    add_comm q⁻¹ q, mul_assoc] at hu; rw [← hu]; simp only [serreP, mul_assoc]; abel

private lemma serre_qcomm {A : Type w} [Ring A] [Algebra K A] {q : K} (hq : q ≠ 0) {a b : A}
    (hab : serreP q a b = 0) (hba : serreP q b a = 0) :
    a * qBr q a b = q • (qBr q a b * a) ∧ qBr q a b * b = q • (b * qBr q a b) := by
  constructor
  · exact sub_eq_zero.mp <| by
      rw [show a * qBr q a b - q • (qBr q a b * a) = -serreP q a b by
        simp only [qBr, serreP, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
          smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hq, one_smul, add_smul, mul_assoc]; abel,
        hab, neg_zero]
  · exact sub_eq_zero.mp <| by
      rw [show qBr q a b * b - q • (b * qBr q a b) = -serreP q b a by
        simp only [qBr, serreP, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
          smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hq, one_smul, add_smul, mul_assoc]; abel,
        hba, neg_zero]

private lemma serre_braid_comm_neighbors {A : Type w} [Ring A] [Algebra K A] {q : K}
    (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {a b c : A} (hbc : b * c = c * b)
    (hab : serreP q a b = 0) (hac : serreP q a c = 0) :
    qBr q a b * qBr q a c = qBr q a c * qBr q a b := by
  set X := qBr q a b; set Y := qBr q a c
  have hba : (q + q⁻¹) • (a * b * a) = a * a * b + b * (a * a) :=
    (eq_of_sub_eq_zero (by rw [← hab]; abel_nf)).symm
  have hca : (q + q⁻¹) • (a * c * a) = a * a * c + c * (a * a) :=
    (eq_of_sub_eq_zero (by rw [← hac]; abel_nf)).symm
  have hdiff : (q + q⁻¹) • (X * Y - Y * X) = 0 := by
    have hexp : X * Y - Y * X = ((a * b * a) * c - (a * c * a) * b) -
        q⁻¹ • (b * (a * a) * c - c * (a * a) * b) +
        (q⁻¹ * q⁻¹) • (b * (a * c * a) - c * (a * b * a)) := by
      simp only [X, Y, qBr, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_sub, smul_neg, smul_smul, mul_assoc]
      rw [show a * (b * (c * a)) = a * (c * (b * a)) by rw [← mul_assoc b, hbc, mul_assoc]]; abel
    rw [hexp, smul_add, smul_sub, smul_sub, ← smul_mul_assoc (q + q⁻¹) (a * b * a),
      ← smul_mul_assoc (q + q⁻¹) (a * c * a), hba, hca, smul_smul, smul_smul,
      mul_comm (q + q⁻¹) (q⁻¹ * q⁻¹), ← smul_smul (q⁻¹ * q⁻¹), smul_sub (q + q⁻¹),
      ← mul_smul_comm (q + q⁻¹) b (a * c * a), ← mul_smul_comm (q + q⁻¹) c (a * b * a), hca, hba,
      show (q + q⁻¹) * q⁻¹ = 1 + q⁻¹ * q⁻¹ by rw [add_mul, mul_inv_cancel₀ hq]]
    simp only [add_mul, mul_add, mul_assoc, smul_sub, smul_add, add_smul, one_smul]
    rw [show a * (a * (b * c)) = a * (a * (c * b)) by rw [hbc],
      show b * (c * (a * a)) = c * (b * (a * a)) by rw [← mul_assoc b, hbc, mul_assoc]]; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hq2)

private lemma serre_braid_X_u_X {A : Type w} [Ring A] [Algebra K A] {q : K} (hq : q ≠ 0)
    {a b u : A} (hau : a * u = u * a) (hab : serreP q a b = 0) :
    (q + q⁻¹) • (qBr q a b * u * qBr q a b) = a * a * (b * u * b) -
      (1 + q⁻¹ * q⁻¹) • (a * (b * u * b) * a) + (q⁻¹ * q⁻¹) • (b * u * b * (a * a)) := by
  set X := qBr q a b
  have hba : (q + q⁻¹) • (a * b * a) = a * a * b + b * (a * a) :=
    (eq_of_sub_eq_zero (by rw [← hab]; abel_nf)).symm
  have hexp : X * u * X = (a * b * a) * (u * b) - q⁻¹ • (a * (b * u * b) * a) -
      q⁻¹ • (b * (a * a) * (u * b)) + (q⁻¹ * q⁻¹) • (b * u * (a * b * a)) := by
    simp only [X, qBr, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_neg, smul_smul, mul_assoc]
    rw [show a * (b * (u * (a * b))) = a * (b * (a * (u * b))) by
        rw [← mul_assoc u, ← hau, mul_assoc],
      show b * (a * (u * (a * b))) = b * (a * (a * (u * b))) by
        rw [← mul_assoc u, ← hau, mul_assoc],
      show b * (a * (u * (b * a))) = b * (u * (a * (b * a))) by
        rw [← mul_assoc a, hau, mul_assoc]]; abel
  rw [hexp, smul_add, smul_sub, smul_sub, ← smul_mul_assoc (q + q⁻¹) (a * b * a), hba,
    smul_smul, smul_smul, smul_smul, mul_comm (q + q⁻¹) (q⁻¹ * q⁻¹), ← smul_smul (q⁻¹ * q⁻¹),
    ← mul_smul_comm (q + q⁻¹) (b * u) (a * b * a), hba,
    show (q + q⁻¹) * q⁻¹ = 1 + q⁻¹ * q⁻¹ by rw [add_mul, mul_inv_cancel₀ hq]]
  have hua2 : u * (a * a) = a * a * u := by rw [← mul_assoc, ← hau, mul_assoc, ← hau, mul_assoc]
  simp only [add_mul, mul_add, smul_add, add_smul, one_smul, mul_assoc]
  rw [show b * (u * (a * (a * b))) = b * (a * (a * (u * b))) by
    rw [← mul_assoc a a b, ← mul_assoc u (a * a) b, hua2, mul_assoc, mul_assoc]]; abel

private lemma serre_braid_X_c {A : Type w} [Ring A] [Algebra K A] {q : K} (hq : q ≠ 0)
    (hq2 : q + q⁻¹ ≠ 0) {a b c : A} (hac : a * c = c * a)
    (hab : serreP q a b = 0) (hbc : serreP q b c = 0) : serreP q (qBr q a b) c = 0 := by
  set X := qBr q a b
  have hX2 : (q + q⁻¹) • (X * X) = a * a * (b * b) - (1 + q⁻¹ * q⁻¹) • (a * (b * b) * a) +
      (q⁻¹ * q⁻¹) • (b * b * (a * a)) := by
    simpa only [mul_one, one_mul] using
      serre_braid_X_u_X hq (mul_one a |>.trans (one_mul a).symm) hab
  have hca2 : c * (a * a) = a * a * c := by rw [← mul_assoc, ← hac, mul_assoc, ← hac, mul_assoc]
  have hS : (q + q⁻¹) • serreP q X c = a * a * serreP q b c -
      (1 + q⁻¹ * q⁻¹) • (a * serreP q b c * a) + (q⁻¹ * q⁻¹) • (serreP q b c * (a * a)) := by
    simp only [serreP]
    rw [smul_add, smul_sub, ← smul_mul_assoc, ← mul_smul_comm (q + q⁻¹) c, smul_comm (q + q⁻¹),
      hX2, serre_braid_X_u_X hq hac hab]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
    rw [show c * (a * (a * (b * b))) = a * (a * (c * (b * b))) by
        rw [← mul_assoc c a, ← hac, mul_assoc a c, ← mul_assoc c a, ← hac, mul_assoc],
      show c * (a * (b * (b * a))) = a * (c * (b * (b * a))) by
        rw [← mul_assoc c, ← hac, mul_assoc],
      show b * (b * (a * (a * c))) = b * (b * (c * (a * a))) by rw [← mul_assoc a a c, ← hca2],
      show a * (b * (b * (a * c))) = a * (b * (b * (c * a))) by rw [hac],
      smul_comm (q + q⁻¹) (1 + q⁻¹ * q⁻¹), smul_comm (q + q⁻¹) (q⁻¹ * q⁻¹)]; abel
  rw [hbc] at hS; simp only [mul_zero, zero_mul, smul_zero, sub_zero, add_zero] at hS
  exact (smul_eq_zero.mp hS).resolve_left hq2

private lemma serre_braid_c_X {A : Type w} [Ring A] [Algebra K A] {q : K} {a b c : A}
    (hac : a * c = c * a) (hcb : serreP q c b = 0) : serreP q c (qBr q a b) = 0 := by
  have h : serreP q c (qBr q a b) = -(a * serreP q c b) + q⁻¹ • (serreP q c b * a) := by
    simp only [serreP, qBr, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc, smul_add, smul_sub, smul_neg, mul_assoc]
    rw [show c * (a * b) = a * (c * b) by rw [← mul_assoc, ← hac, mul_assoc],
      show c * (a * (b * c)) = a * (c * (b * c)) by rw [← mul_assoc, ← hac, mul_assoc],
      show a * (c * (c * b)) = c * (c * (a * b)) by
        rw [← mul_assoc, hac, mul_assoc, ← mul_assoc a c, hac, mul_assoc],
      show c * (b * (a * c)) = c * (b * (c * a)) by rw [hac],
      show b * (a * (c * c)) = b * (c * (c * a)) by rw [← mul_assoc a c, hac, mul_assoc, hac],
      show c * (a * (c * b)) = c * (c * (a * b)) by rw [← mul_assoc a c, hac, mul_assoc],
      smul_comm (q + q⁻¹) q⁻¹]; abel
  rw [h, hcb]; simp

private lemma serre_braid_divPow {A : Type w} [Ring A] [Algebra K A] {q : K} (hq : q ≠ 0)
    {a b : A} (hab : serreP q a b = 0) (hba : serreP q b a = 0) {r : ℕ} (hr : qF q r ≠ 0) :
    (qF q r)⁻¹ • (qBr q a b) ^ r = ∑ s ∈ Finset.range (r + 1),
      ((-1 : K) ^ (r - s) * q ^ (-(s : ℤ))) •
        (((qF q (r - s))⁻¹ • a ^ (r - s)) * ((qF q r)⁻¹ • b ^ r) * ((qF q s)⁻¹ • a ^ s)) := by
  set X := qBr q a b; obtain ⟨haX, hXb⟩ := serre_qcomm hq hab hba
  have ha_pow_X (s : ℕ) : a ^ s * X = q ^ (s : ℤ) • (X * a ^ s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, mul_assoc, haX, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        ← zpow_one_add₀ hq, mul_assoc, show (1 : ℤ) + (s : ℤ) = ((s + 1 : ℕ) : ℤ) by omega]
  have hab_pow (k : ℕ) (hsub : q - q⁻¹ ≠ 0) :
      a * b ^ (k + 1) = q ^ (-((k + 1 : ℕ) : ℤ)) • (b ^ (k + 1) * a) -
        qI q ((k : ℤ) + 1) • (b ^ k * X) := by
    induction k with
    | zero =>
      simp only [pow_one, pow_zero, one_mul, Nat.cast_zero, zero_add, qI,
        TauCeti.quantumInteger_one hsub, one_smul, X, qBr, Nat.cast_one, zpow_neg_one]; abel
    | succ k ih =>
      rw [pow_succ b (k + 1), ← mul_assoc, ih, sub_mul, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (b ^ (k + 1)), show a * b = q⁻¹ • (b * a) - X by simp [X, qBr], mul_sub,
        mul_smul_comm, smul_sub, smul_smul, mul_assoc (b ^ k), hXb, mul_smul_comm, smul_smul,
        ← mul_assoc (b ^ (k + 1)), ← pow_succ, ← mul_assoc (b ^ k), ← pow_succ, ← zpow_sub_one₀ hq]
      have hqi : q ^ (-((k + 1 : ℕ) : ℤ)) + qI q ((k : ℤ) + 1) * q = qI q ((k + 1 : ℕ) + 1) := by
        rw [qI, qI, TauCeti.quantumInteger_def, TauCeti.quantumInteger_def,
          ← mul_div_cancel_right₀ (q ^ (-((k + 1 : ℕ) : ℤ))) hsub, div_mul_eq_mul_div, ← add_div]
        congr 1; rw [mul_sub, sub_mul, ← zpow_add_one₀ hq, ← zpow_sub_one₀ hq, ← zpow_add_one₀ hq,
          ← zpow_add_one₀ hq]; push_cast; ring_nf
      rw [show -((k + 1 : ℕ) : ℤ) - 1 = -(((k + 1 + 1 : ℕ) : ℤ)) by push_cast; omega,
        sub_sub, ← add_smul, hqi]
  induction r with
  | zero => simp
  | succ r ih =>
    have hfac_le (k : ℕ) (hk : k ≤ r + 1) : qF q k ≠ 0 := fun h0 ↦ by
      have hdiv (m : ℕ) : qF q (k + m) = 0 := by
        induction m with
        | zero => simpa using h0
        | succ m ihm => rw [← Nat.add_assoc, qF_succ, ihm, zero_mul]
      have := hdiv (r + 1 - k); rw [Nat.add_sub_of_le hk] at this; exact hr this
    have hsub : q - q⁻¹ ≠ 0 := fun h0 ↦ hfac_le 1 (Nat.succ_le_succ (Nat.zero_le r)) <| by
      rw [qF_succ, qI, TauCeti.quantumInteger_def]; simp [h0]
    have hr' : qF q r ≠ 0 := hfac_le r (Nat.le_succ r)
    have hint : qI q ((r : ℤ) + 1) ≠ 0 := fun h0 ↦
      hr (by rw [qF_succ, h0, mul_zero])
    obtain ⟨aD, haD_def⟩ : ∃ f : ℕ → A, ∀ k, (qF q k)⁻¹ • a ^ k = f k := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨bD, hbD_def⟩ : ∃ f : ℕ → A, ∀ k, (qF q k)⁻¹ • b ^ k = f k := ⟨_, fun _ ↦ rfl⟩
    have hbDX : bD r * X = q ^ (-((r + 1 : ℕ) : ℤ)) • (bD (r + 1) * a) - a * bD (r + 1) := by
      have h1 : qI q ((r : ℤ) + 1) • (b ^ r * X) =
          q ^ (-((r + 1 : ℕ) : ℤ)) • (b ^ (r + 1) * a) - a * b ^ (r + 1) := by
        rw [hab_pow r hsub]; abel
      have h2 := congrArg ((qF q (r + 1))⁻¹ • ·) h1
      have hsc : (qF q (r + 1))⁻¹ * qI q ((r : ℤ) + 1) = (qF q r)⁻¹ := by
        rw [qF_succ]; field_simp [hint, hr']
      simp only [smul_sub, smul_smul, hsc] at h2
      simpa only [← hbD_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (q ^ (-((r + 1 : ℕ) : ℤ)))] using h2
    have haD_mul (s : ℕ) (hs : s ≤ r) : a * aD s = qI q ((s : ℤ) + 1) • aD (s + 1) ∧
        aD s * a = qI q ((s : ℤ) + 1) • aD (s + 1) := by
      have hsi : qI q ((s : ℤ) + 1) ≠ 0 := fun h0 ↦ hfac_le (s + 1)
        (Nat.add_le_add_right hs 1) (by rw [qF_succ, h0, mul_zero])
      have hsc : (qF q s)⁻¹ = qI q ((s : ℤ) + 1) * (qF q (s + 1))⁻¹ := by
        rw [qF_succ]; field_simp [hsi, hfac_le s (Nat.le_succ_of_le hs)]
      exact ⟨by rw [← haD_def, ← haD_def, mul_smul_comm, smul_smul, ← pow_succ', hsc],
        by rw [← haD_def, ← haD_def, smul_mul_assoc, smul_smul, ← pow_succ, hsc]⟩
    have haDX (s : ℕ) : aD s * X = q ^ (s : ℤ) • (X * aD s) := by
      rw [← haD_def, smul_mul_assoc, mul_smul_comm, ha_pow_X, smul_comm]
    let g1 (t : ℕ) : A := ((-1 : K) ^ (r + 1 - t) * q ^ (-((r + 1 : ℕ) : ℤ)) * qI q (t : ℤ)) •
      (aD (r + 1 - t) * bD (r + 1) * aD t)
    let g2 (t : ℕ) : A := ((-1 : K) ^ (r + 1 - t) * qI q ((r + 1 - t : ℕ) : ℤ)) •
      (aD (r + 1 - t) * bD (r + 1) * aD t)
    have hstep_sum : (∑ s ∈ Finset.range (r + 1), ((-1 : K) ^ (r - s) * q ^ (-(s : ℤ))) •
          (aD (r - s) * bD r * aD s)) * X = qI q ((r : ℤ) + 1) • ∑ s ∈ Finset.range (r + 2),
            ((-1 : K) ^ (r + 1 - s) * q ^ (-(s : ℤ))) • (aD (r + 1 - s) * bD (r + 1) * aD s) := by
      rw [Finset.sum_mul]
      have hterm : ∀ s ∈ Finset.range (r + 1), ((-1 : K) ^ (r - s) * q ^ (-(s : ℤ))) •
          (aD (r - s) * bD r * aD s) * X = g1 (s + 1) + g2 s := fun s hs ↦ by
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        calc ((-1 : K) ^ (r - s) * q ^ (-(s : ℤ))) • (aD (r - s) * bD r * aD s) * X
            = (-1 : K) ^ (r - s) • (aD (r - s) * (bD r * X) * aD s) := by
              rw [smul_mul_assoc, mul_assoc (aD (r - s) * bD r), haDX, mul_smul_comm, smul_smul,
                mul_assoc ((-1 : K) ^ (r - s)), ← zpow_add₀ hq, neg_add_cancel, zpow_zero,
                mul_one, mul_assoc (aD (r - s)), ← mul_assoc (bD r), ← mul_assoc (aD (r - s))]
          _ = (-1 : K) ^ (r - s) • (q ^ (-((r + 1 : ℕ) : ℤ)) • (aD (r - s) * bD (r + 1) *
                (a * aD s)) - (aD (r - s) * a) * bD (r + 1) * aD s) := by
              rw [hbDX, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc (aD (r - s)),
                mul_assoc (bD (r + 1)), ← mul_assoc (aD (r - s)) (bD (r + 1)),
                ← mul_assoc (aD (r - s)) a]
          _ = g1 (s + 1) + g2 s := by
              rw [(haD_mul s hsr).1, (haD_mul (r - s) (Nat.sub_le r s)).2, mul_smul_comm,
                smul_mul_assoc, smul_mul_assoc, smul_sub, smul_smul, smul_smul, smul_smul,
                sub_eq_add_neg, ← neg_smul, show r - s + 1 = r + 1 - s by omega,
                show -((-1 : K) ^ (r - s) * qI q (((r - s : ℕ) : ℤ) + 1)) =
                  (-1 : K) ^ (r + 1 - s) * qI q ((r + 1 - s : ℕ) : ℤ) by
                  rw [show r + 1 - s = (r - s) + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
                  ring, mul_assoc]
              simp only [g1, g2, Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one, mul_assoc]
      have hS1 : ∑ s ∈ Finset.range (r + 1), g1 (s + 1) = ∑ t ∈ Finset.range (r + 2), g1 t := by
        symm; rw [Finset.sum_range_succ']
        simp only [g1, qI, Nat.cast_zero, TauCeti.quantumInteger_zero, mul_zero, zero_smul,
          add_zero]
      have hS2 : ∑ s ∈ Finset.range (r + 1), g2 s = ∑ t ∈ Finset.range (r + 2), g2 t := by
        symm; rw [Finset.sum_range_succ]
        simp only [g2, qI, Nat.sub_self, Nat.cast_zero, TauCeti.quantumInteger_zero, mul_zero,
          zero_smul, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.smul_sum, hS1, hS2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htr : t ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [g1, g2, ← add_smul, smul_smul]; congr 1
      have hid : q ^ (-((r + 1 : ℕ) : ℤ)) * qI q (t : ℤ) + qI q ((r + 1 - t : ℕ) : ℤ) =
          qI q ((r : ℤ) + 1) * q ^ (-(t : ℤ)) := by
        rw [qI, qI, qI, TauCeti.quantumInteger_def, TauCeti.quantumInteger_def,
          TauCeti.quantumInteger_def, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div]; congr 1
        rw [mul_sub, sub_mul, ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq,
          show -((r + 1 : ℕ) : ℤ) + (t : ℤ) = -((r + 1 - t : ℕ) : ℤ) by omega,
          show -((r + 1 : ℕ) : ℤ) + -(t : ℤ) = -((r : ℤ) + 1) + -(t : ℤ) by push_cast; omega,
          show ((r + 1 - t : ℕ) : ℤ) = ((r : ℤ) + 1) + -(t : ℤ) by omega]; ring
      linear_combination (-1 : K) ^ (r + 1 - t) * hid
    have hmul : (qF q (r + 1))⁻¹ • X ^ (r + 1) =
        (qI q ((r : ℤ) + 1))⁻¹ • (((qF q r)⁻¹ • X ^ r) * X) := by
      rw [pow_succ, smul_mul_assoc, smul_smul, qF_succ, mul_inv, mul_comm]
    have ih' := ih hr'; simp only [haD_def, hbD_def] at ih' ⊢
    rw [hmul, ih', hstep_sum, smul_smul, inv_mul_cancel₀ hint, one_smul]

private def typeATe {n : ℕ} (q : K) (i j : Fin (n - 1)) : UqSl K q n :=
  if j = i then -(tF q i * tK q i) else if isAdj i j then qBr q (tE q i) (tE q j) else tE q j

private def typeATf {n : ℕ} (q : K) (i j : Fin (n - 1)) : UqSl K q n :=
  if j = i then -(tKI q i * tE q i)
  else if isAdj i j then -(tF q j * tF q i) + q • (tF q i * tF q j) else tF q j

private def typeATk {n : ℕ} (q : K) (i j : Fin (n - 1)) : UqSl K q n :=
  if j = i then tKI q i else if isAdj i j then tK q j * tK q i else tK q j

private def typeATkInv {n : ℕ} (q : K) (i j : Fin (n - 1)) : UqSl K q n :=
  if j = i then tK q i else if isAdj i j then tKI q j * tKI q i else tKI q j

private lemma typeATe_comm_f_self {n : ℕ} {q : K} (hq : q - q⁻¹ ≠ 0) {i j : Fin (n - 1)}
    (hij : isAdj i j) : typeATe q i j * tF q i - tF q i * typeATe q i j = tE q j * tKI q i := by
  have hne : j ≠ i := (ne_of_adj hij).symm; simp only [typeATe, qBr, hne, ↓reduceIte, hij]
  have hefji := ef_comm (q := q) hne
  have hkIiE : tKI q i * tE q j = q • (tE q j * tKI q i) := by
    simpa [cartanEntry_of_adj hij] using kInv_mul_e (typeADatum n) q i j
  calc (-(tE q i * tE q j) + q⁻¹ • (tE q j * tE q i)) * tF q i -
        tF q i * (-(tE q i * tE q j) + q⁻¹ • (tE q j * tE q i))
      = -((tE q i * tF q i - tF q i * tE q i) * tE q j) +
        q⁻¹ • (tE q j * (tE q i * tF q i - tF q i * tE q i)) := by
        simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul,
          mul_sub, smul_sub, mul_assoc]
        rw [← mul_assoc (tF q i) (tE q j), ← hefji, mul_assoc, hefji]; abel
    _ = ((q - q⁻¹)⁻¹ * (q - q⁻¹)) • (tE q j * tKI q i) := by
        rw [e_mul_f_sub_f_mul_e, smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub,
          k_mul_e_of_adj q hij, hkIiE]; simp only [smul_sub, smul_smul]; module
    _ = tE q j * tKI q i := by rw [inv_mul_cancel₀ hq, one_smul]

private lemma typeATe_comm_f_adj {n : ℕ} {q : K} (hq : q - q⁻¹ ≠ 0) {i j : Fin (n - 1)}
    (hij : isAdj i j) : typeATe q i j * tF q j - tF q j * typeATe q i j = -(tK q j * tE q i) := by
  have hne : j ≠ i := (ne_of_adj hij).symm; have hq0 := sub_inv_ne_imp_ne hq
  simp only [typeATe, qBr, hne, ↓reduceIte, hij]
  have heifj := ef_comm (q := q) hne.symm
  have hkIjE : tKI q j * tE q i = q • (tE q i * tKI q j) := by
    simpa [cartanEntry_of_adj hij.symm] using kInv_mul_e (typeADatum n) q j i
  have hsc : (q - q⁻¹)⁻¹ * (q⁻¹ * q⁻¹ - 1) = -q⁻¹ := mul_left_cancel₀ hq <| by
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]; field_simp [hq0]; ring
  calc (-(tE q i * tE q j) + q⁻¹ • (tE q j * tE q i)) * tF q j -
        tF q j * (-(tE q i * tE q j) + q⁻¹ • (tE q j * tE q i))
      = -(tE q i * (tE q j * tF q j - tF q j * tE q j)) +
        q⁻¹ • ((tE q j * tF q j - tF q j * tE q j) * tE q i) := by
        simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul,
          mul_sub, smul_sub, mul_assoc, ← heifj]
        rw [← mul_assoc (tF q j), ← heifj, mul_assoc]; abel
    _ = ((q - q⁻¹)⁻¹ * (q⁻¹ * q⁻¹ - 1)) • (tE q i * tK q j) := by
        rw [e_mul_f_sub_f_mul_e, mul_smul_comm, smul_mul_assoc, smul_smul, mul_sub, sub_mul,
          k_mul_e_of_adj q hij.symm, hkIjE]; simp only [smul_sub, smul_smul]
        rw [show q⁻¹ * (q - q⁻¹)⁻¹ * q = (q - q⁻¹)⁻¹ by field_simp [hq0]]; module
    _ = -(tK q j * tE q i) := by rw [hsc, k_mul_e_of_adj q hij.symm, ← neg_smul]

private lemma e_self_comm_typeATf {n : ℕ} {q : K} (hq : q - q⁻¹ ≠ 0) {i j : Fin (n - 1)}
    (hij : isAdj i j) : tE q i * typeATf q i j - typeATf q i j * tE q i = tK q i * tF q j := by
  have hne : j ≠ i := (ne_of_adj hij).symm; have hq0 := sub_inv_ne_imp_ne hq
  simp only [typeATf, hne, ↓reduceIte, hij]; have heifj := ef_comm (q := q) hne.symm
  have hsc : (q - q⁻¹)⁻¹ * (q * q - 1) = q := mul_left_cancel₀ hq <| by
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]; field_simp [hq0]
  calc tE q i * (-(tF q j * tF q i) + q • (tF q i * tF q j)) -
        (-(tF q j * tF q i) + q • (tF q i * tF q j)) * tE q i
      = -(tF q j * (tE q i * tF q i - tF q i * tE q i)) +
        q • ((tE q i * tF q i - tF q i * tE q i) * tF q j) := by
        simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul,
          mul_sub, smul_sub, mul_assoc, heifj]; rw [← mul_assoc (tE q i), heifj, mul_assoc]; abel
    _ = ((q - q⁻¹)⁻¹ * (q * q - 1)) • (tF q j * tK q i) := by
        rw [e_mul_f_sub_f_mul_e, mul_smul_comm, smul_mul_assoc, smul_smul, mul_sub, sub_mul,
          k_mul_f_of_adj q hij, kInv_mul_f_of_adj q hij]; simp only [smul_sub, smul_smul]
        rw [show q * (q - q⁻¹)⁻¹ * q⁻¹ = (q - q⁻¹)⁻¹ by field_simp [hq0]]; module
    _ = tK q i * tF q j := by rw [hsc, k_mul_f_of_adj q hij]

private lemma typeATe_self_adj_comm {n : ℕ} {q : K} (hq : q - q⁻¹ ≠ 0) {i j : Fin (n - 1)}
    (hij : isAdj i j) :
    typeATe q i i * typeATe q i j - q • (typeATe q i j * typeATe q i i) = q • tE q j := by
  have hne : j ≠ i := (ne_of_adj hij).symm; have hq0 := sub_inv_ne_imp_ne hq
  have hkiX : tK q i * typeATe q i j = q • (typeATe q i j * tK q i) := by
    simp only [typeATe, qBr, hne, ↓reduceIte, hij, mul_add, add_mul, mul_neg, neg_mul,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc (tK q i), k_mul_e_self, k_mul_e_of_adj q hij,
      mul_assoc]
    simp only [smul_smul, smul_add, smul_neg]
    rw [show q ^ 2 * q⁻¹ = q by field_simp [hq0], show q⁻¹ * q ^ 2 = q by field_simp [hq0],
      mul_comm q⁻¹ q]
  have hfiX : tF q i * typeATe q i j = typeATe q i j * tF q i - tE q j * tKI q i :=
    eq_sub_of_add_eq' (by rw [← typeATe_comm_f_self hq hij]; abel)
  rw [show typeATe q i i = -(tF q i * tK q i) by simp [typeATe], neg_mul, mul_neg,
    mul_assoc (tF q i), hkiX, mul_smul_comm, ← mul_assoc (tF q i), hfiX, sub_mul,
    mul_assoc (tE q j), kInv_mul_k, mul_one, smul_sub, neg_sub, smul_neg, sub_neg_eq_add,
    mul_assoc]; abel

private lemma typeATf_self_adj_comm {n : ℕ} {q : K} (hq : q - q⁻¹ ≠ 0) {i j : Fin (n - 1)}
    (hij : isAdj i j) :
    typeATf q i i * typeATf q i j - q • (typeATf q i j * typeATf q i i) = -tF q j := by
  have hne : j ≠ i := (ne_of_adj hij).symm; have hq0 := sub_inv_ne_imp_ne hq
  have hkIX : tKI q i * typeATf q i j = q • (typeATf q i j * tKI q i) := by
    simp only [typeATf, hne, ↓reduceIte, hij, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc, ← mul_assoc (tKI q i), kInv_mul_f_self, kInv_mul_f_of_adj q hij, mul_assoc]
    simp only [smul_smul, smul_add, smul_neg]
    rw [show q ^ 2 * q⁻¹ = q by field_simp [hq0], show q⁻¹ * q ^ 2 = q by field_simp [hq0]]
  have heiX : tE q i * typeATf q i j = typeATf q i j * tE q i + tK q i * tF q j :=
    eq_add_of_sub_eq' (e_self_comm_typeATf hq hij)
  rw [show typeATf q i i = -(tKI q i * tE q i) by simp [typeATf], neg_mul, mul_neg,
    mul_assoc (tKI q i), heiX, mul_add, ← mul_assoc (tKI q i), hkIX, smul_mul_assoc,
    kInv_mul_k_mul, neg_add, smul_neg, sub_neg_eq_add, mul_assoc]; abel

private lemma k_mul_typeATe {n : ℕ} {q : K} (hq : q ≠ 0) (i u s : Fin (n - 1)) :
    tK q u * typeATe q i s =
      q ^ (cartanEntry u s - cartanEntry i s * cartanEntry u i) • (typeATe q i s * tK q u) := by
  rcases fin_tri i s with rfl | his | his
  · rw [show typeATe q i i = -(tF q i * tK q i) by simp [typeATe], mul_neg, neg_mul,
      ← mul_assoc (tK q u), k_mul_f, symmetrizedMatrix_typeADatum, smul_mul_assoc,
      mul_assoc (tF q i), k_mul_k _ _ u i, ← mul_assoc (tF q i), cartanEntry_self, smul_neg,
      show -cartanEntry u i = cartanEntry u i - 2 * cartanEntry u i by ring]
  · simp only [typeATe, qBr, (ne_of_adj his).symm, ↓reduceIte, his, cartanEntry_of_adj his,
      sub_neg_eq_add, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc (tK q u), k_mul_e, symmetrizedMatrix_typeADatum, mul_assoc]
    simp only [smul_smul, ← zpow_add₀ hq, smul_add, smul_neg, add_comm (cartanEntry u i),
      mul_comm q⁻¹, one_mul]
  · simp only [typeATe, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte,
      cartanEntry_of_dist his, zero_mul, sub_zero]
    simpa [symmetrizedMatrix_typeADatum] using k_mul_e (typeADatum n) q u s

private lemma k_mul_typeATf {n : ℕ} {q : K} (hq : q ≠ 0) (i u s : Fin (n - 1)) :
    tK q u * typeATf q i s =
      q ^ (-(cartanEntry u s - cartanEntry i s * cartanEntry u i)) • (typeATf q i s * tK q u) := by
  rcases fin_tri i s with rfl | his | his
  · rw [show typeATf q i i = -(tKI q i * tE q i) by simp [typeATf], mul_neg, neg_mul,
      ← mul_assoc (tK q u), k_mul_kInv_comm, mul_assoc (tKI q i), k_mul_e,
      symmetrizedMatrix_typeADatum, mul_smul_comm, cartanEntry_self, smul_neg, mul_assoc]
    exact congrArg (fun m ↦ -(q ^ m • (tKI q i * (tE q i * tK q u)))) (by ring)
  · simp only [typeATf, (ne_of_adj his).symm, ↓reduceIte, his, cartanEntry_of_adj his,
      sub_neg_eq_add, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc (tK q u), k_mul_f, symmetrizedMatrix_typeADatum, mul_assoc, one_mul,
      smul_smul, ← zpow_add₀ hq, smul_add, smul_neg, mul_comm q]
    rw [show -cartanEntry u s + -cartanEntry u i = -(cartanEntry u s + cartanEntry u i) by omega,
      show -cartanEntry u i + -cartanEntry u s = -(cartanEntry u s + cartanEntry u i) by omega]
  · simp only [typeATf, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte,
      cartanEntry_of_dist his, zero_mul, sub_zero]
    simpa [symmetrizedMatrix_typeADatum] using k_mul_f (typeADatum n) q u s

private lemma typeATk_mul_of_k_mul {n : ℕ} {q : K} (hq : q ≠ 0) {i r s : Fin (n - 1)}
    {x : UqSl K q n} {σ : ℤ}
    (h : ∀ u, tK q u * x = q ^ (σ * (cartanEntry u s - cartanEntry i s * cartanEntry u i)) •
      (x * tK q u)) :
    typeATk q i r * x = q ^ (σ * cartanEntry r s) • (x * typeATk q i r) := by
  have hkI (u) : tKI q u * x =
      q ^ (-(σ * (cartanEntry u s - cartanEntry i s * cartanEntry u i))) • (x * tKI q u) := by
    have h1 := congrArg (fun z ↦ tKI q u * z * tKI q u) (h u)
    rw [← mul_assoc (tKI q u), kInv_mul_k, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_assoc (tKI q u), mul_assoc x, k_mul_kInv, mul_one] at h1
    rw [h1, smul_smul, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_smul]
  rcases fin_tri i r with rfl | hir | hir
  · simp only [typeATk, ↓reduceIte, hkI, cartanEntry_self]; congr 2; ring
  · simp only [typeATk, (ne_of_adj hir).symm, hir, ↓reduceIte, mul_assoc, h, mul_smul_comm,
      ← mul_assoc (tK q r), smul_mul_assoc, smul_smul, ← zpow_add₀ hq, cartanEntry_self,
      cartanEntry_of_adj hir.symm]; congr 2; ring
  · simp only [typeATk, (ne_of_dist hir).symm, not_adj_of_dist hir, ↓reduceIte, h,
      cartanEntry_of_dist hir.symm, mul_zero, sub_zero]

private lemma typeATk_comm {n : ℕ} (q : K) (i r s : Fin (n - 1)) :
    Commute (typeATk q i r) (typeATk q i s) := by
  have hkC (u) : Commute (tK q u) (typeATk q i s) := by
    rcases fin_tri i s with rfl | his | his
    · simp only [typeATk, ↓reduceIte]; exact k_mul_kInv_comm _ _ u i
    · simp only [typeATk, (ne_of_adj his).symm, his, ↓reduceIte]
      exact Commute.mul_right (k_mul_k _ _ u s) (k_mul_k _ _ u i)
    · simp only [typeATk, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte]
      exact k_mul_k _ _ u s
  have hkIC (u) : Commute (tKI q u) (typeATk q i s) := by
    rcases fin_tri i s with rfl | his | his
    · simp only [typeATk, ↓reduceIte]; exact kInv_mul_kInv _ _ u i
    · simp only [typeATk, (ne_of_adj his).symm, his, ↓reduceIte]
      exact Commute.mul_right (k_mul_kInv_comm _ _ s u).symm (k_mul_kInv_comm _ _ i u).symm
    · simp only [typeATk, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte]
      exact (k_mul_kInv_comm _ _ s u).symm
  rcases fin_tri i r with rfl | hir | hir
  · simp only [typeATk, ↓reduceIte]; exact hkIC i
  · simp only [typeATk, (ne_of_adj hir).symm, hir, ↓reduceIte]
    exact Commute.mul_left (hkC r) (hkC i)
  · simp only [typeATk, (ne_of_dist hir).symm, not_adj_of_dist hir, ↓reduceIte]; exact hkC r

/-- Type-$A_{n-1}$ Lusztig braid endomorphism $T_i : U_q(\mathfrak{sl}_n) \to
U_q(\mathfrak{sl}_n)$ for $q - q^{-1} \neq 0$ and $q + q^{-1} \neq 0$. -/
def typeABraidHom {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    UqSl K q n →ₐ[K] UqSl K q n :=
  have hq0 : q ≠ 0 := sub_inv_ne_imp_ne hq
  liftTypeA (typeATe q i) (typeATf q i) (typeATk q i) (typeATkInv q i)
    (fun r ↦ by
      rcases fin_tri i r with rfl | hir | hir
      · simp [typeATk, typeATkInv]
      · simp only [typeATk, typeATkInv, (ne_of_adj hir).symm, hir, ↓reduceIte, mul_assoc]
        rw [← mul_assoc (tK q i), k_mul_kInv_comm, mul_assoc, k_mul_kInv, mul_one, k_mul_kInv]
      · simp [typeATk, typeATkInv, (ne_of_dist hir).symm, not_adj_of_dist hir])
    (fun r ↦ by
      rcases fin_tri i r with rfl | hir | hir
      · simp [typeATk, typeATkInv]
      · simp only [typeATk, typeATkInv, (ne_of_adj hir).symm, hir, ↓reduceIte, mul_assoc]
        rw [← mul_assoc (tKI q i), ← k_mul_kInv_comm, mul_assoc, kInv_mul_k, mul_one, kInv_mul_k]
      · simp [typeATk, typeATkInv, (ne_of_dist hir).symm, not_adj_of_dist hir])
    (fun r s ↦ (typeATk_comm q i r s).eq)
    (fun r s ↦ by
      simpa only [one_mul] using typeATk_mul_of_k_mul hq0 (i := i) (r := r) (s := s) (σ := 1)
        (fun u ↦ by simpa only [one_mul] using k_mul_typeATe hq0 i u s))
    (fun r s ↦ by
      simpa only [neg_one_mul] using typeATk_mul_of_k_mul hq0 (i := i) (r := r) (s := s) (σ := -1)
        (fun u ↦ by simpa only [neg_one_mul] using k_mul_typeATf hq0 i u s))
    (fun r ↦ by
      rcases fin_tri i r with rfl | hir | hir
      · simp only [typeATe, typeATf, typeATk, typeATkInv, ↓reduceIte, neg_mul_neg, mul_assoc,
          k_mul_kInv_mul]
        have hKEFK : tKI q i * (tE q i * (tF q i * tK q i)) = tE q i * tF q i := by
          rw [← mul_assoc (tKI q i), kInv_mul_e_self, smul_mul_assoc, mul_assoc (tE q i),
            ← mul_assoc (tKI q i), kInv_mul_f_self, smul_mul_assoc, mul_smul_comm, smul_smul,
            inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hq0), one_smul, mul_assoc (tF q i),
            kInv_mul_k, mul_one]
        rw [hKEFK, ← neg_sub (tE q i * tF q i), e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub]
      · set X := typeATe q i r
        have h1 : X * tF q i = tF q i * X + tE q r * tKI q i :=
          eq_add_of_sub_eq' (typeATe_comm_f_self hq hir)
        have h2 : X * tF q r = tF q r * X - tK q r * tE q i := sub_eq_zero.mp (by
          rw [show X * tF q r - (tF q r * X - tK q r * tE q i) =
            (X * tF q r - tF q r * X) + tK q r * tE q i by abel,
            typeATe_comm_f_adj hq hir, neg_add_cancel])
        have hfiKr : tF q i * tK q r = q⁻¹ • (tK q r * tF q i) := by
          rw [k_mul_f_of_adj q hir.symm, smul_smul, inv_mul_cancel₀ hq0, one_smul]
        simp only [typeATf, typeATk, typeATkInv, (ne_of_adj hir).symm, hir, ↓reduceIte]
        calc X * (-(tF q r * tF q i) + q • (tF q i * tF q r)) -
            (-(tF q r * tF q i) + q • (tF q i * tF q r)) * X
            = tK q r * (tE q i * tF q i - tF q i * tE q i) +
              (tE q r * tF q r - tF q r * tE q r) * tKI q i := by
              rw [mul_add, mul_neg, mul_smul_comm, ← mul_assoc X, h2, sub_mul, mul_assoc (tF q r),
                h1, mul_add, ← mul_assoc X, h1, add_mul, mul_assoc (tF q i), h2, mul_sub,
                mul_assoc (tE q r), kInv_mul_f_of_adj q hir, mul_smul_comm,
                ← mul_assoc (tF q i) (tK q r), hfiKr, smul_mul_assoc, smul_add, smul_sub,
                smul_smul, smul_smul, mul_inv_cancel₀ hq0, one_smul]
              simp only [add_mul, neg_mul, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, one_smul]
              abel
          _ = (q - q⁻¹)⁻¹ • (tK q r * tK q i - tKI q r * tKI q i) := by
              rw [e_mul_f_sub_f_mul_e, e_mul_f_sub_f_mul_e, mul_smul_comm, smul_mul_assoc,
                mul_sub, sub_mul, ← smul_add]; congr 1; abel
      · simp only [typeATe, typeATf, typeATk, typeATkInv, (ne_of_dist hir).symm,
          not_adj_of_dist hir, ↓reduceIte]; exact e_mul_f_sub_f_mul_e q r)
    (fun r s hrs ↦ by
      rcases fin_tri i r with rfl | hir | hir <;> rcases fin_tri i s with rfl | his | his
      · exact (hrs rfl).elim
      · have hne : s ≠ i := (ne_of_adj his).symm
        simp only [typeATe, typeATf, hne, his, ↓reduceIte, neg_mul, mul_neg]
        have hkf : tK q i * (-(tF q s * tF q i) + q • (tF q i * tF q s)) =
            q⁻¹ • ((-(tF q s * tF q i) + q • (tF q i * tF q s)) * tK q i) := by
          simpa [typeATf, hne, his, cartanEntry_of_adj his, cartanEntry_self] using
            k_mul_typeATf hq0 i i s
        rw [mul_assoc (tF q i), hkf, mul_smul_comm, ← mul_assoc (tF q i)]
        apply sub_eq_zero.mp
        rw [← smul_mul_assoc, ← neg_mul, ← mul_assoc _ (tF q i), ← neg_mul _ (tK q i), ← sub_mul]
        have h0 : -(q⁻¹ • (tF q i * (-(tF q s * tF q i) + q • (tF q i * tF q s)))) -
            -((-(tF q s * tF q i) + q • (tF q i * tF q s)) * tF q i) =
            -serreP q (tF q i) (tF q s) := by
          simp only [serreP, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
            smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hq0, one_smul, add_smul, mul_assoc]; abel
        rw [h0, show serreP q (tF q i) (tF q s) = 0 from f_serre q his, neg_zero, zero_mul]
      · simp only [typeATe, typeATf, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte]
        exact ((Commute.mul_left (commute_f q his) (k_mul_f_of_dist q his)).neg_left).eq
      · simp only [typeATe, qBr, typeATf, (ne_of_adj hir).symm, hir, ↓reduceIte, neg_mul, mul_neg]
        have hkI : qBr q (tE q i) (tE q r) * tKI q i = q • (tKI q i * qBr q (tE q i) (tE q r)) := by
          simp only [qBr, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
            mul_assoc, e_mul_kInv_self, e_mul_kInv_of_adj q hir]
          simp only [← mul_assoc (tE q _), e_mul_kInv_self, e_mul_kInv_of_adj q hir,
            smul_mul_assoc, smul_smul, smul_add, smul_neg]
          rw [show q⁻¹ * q ^ 2 = q by field_simp [hq0], show q ^ 2 * q⁻¹ = q by field_simp [hq0],
            mul_comm q⁻¹ q]; simp only [mul_assoc]
        rw [← mul_assoc _ (tKI q i), hkI, smul_mul_assoc, mul_assoc (tKI q i),
          ← mul_smul_comm, ← (serre_qcomm hq0 (e_serre q hir) (e_serre q hir.symm)).1, mul_assoc]
      · have hXfs : typeATe q i r * tF q s = tF q s * typeATe q i r := by
          simp only [typeATe, qBr, (ne_of_adj hir).symm, hir, ↓reduceIte]
          exact (comm_qbracket_left (ef_comm (ne_of_adj his)) (ef_comm hrs)).eq
        have hXfi : typeATe q i r * tF q i = tF q i * typeATe q i r + tE q r * tKI q i :=
          eq_add_of_sub_eq' (typeATe_comm_f_self hq hir)
        simp only [typeATf, (ne_of_adj his).symm, his, ↓reduceIte, mul_add, add_mul, mul_neg,
          neg_mul, mul_smul_comm, smul_mul_assoc]
        rw [← mul_assoc (typeATe q i r), hXfs, mul_assoc (tF q s), hXfi, mul_add,
          ← mul_assoc (typeATe q i r), hXfi, add_mul, mul_assoc (tF q i), hXfs,
          mul_assoc (tE q r), kInv_mul_f_of_adj q his, mul_smul_comm, smul_add, smul_smul,
          mul_inv_cancel₀ hq0, one_smul, ← mul_assoc (tE q r), ef_comm hrs]
        simp only [mul_assoc]; abel
      · simp only [typeATe, qBr, typeATf, (ne_of_adj hir).symm, hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]
        exact (comm_qbracket_left (ef_comm (ne_of_dist his)) (ef_comm hrs)).eq
      · simp only [typeATe, typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir, ↓reduceIte]
        exact ((Commute.mul_right (kInv_mul_e_of_dist q hir).symm
          (commute_e q hir.symm)).neg_right).eq
      · simp only [typeATe, typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir,
          (ne_of_adj his).symm, his, ↓reduceIte]
        exact (comm_qbracket_left (ef_comm hrs).symm (ef_comm (ne_of_dist hir).symm).symm).symm.eq
      · simp only [typeATe, typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir,
          (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte]; exact ef_comm hrs)
    (fun r s hrs ↦ by
      rcases fin_tri i r with rfl | hir | hir <;> rcases fin_tri i s with rfl | his | his <;>
        try (exfalso; omega)
      · simp only [typeATe, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte]
        exact ((Commute.mul_left (ef_comm (ne_of_dist his).symm).symm
          (k_mul_e_of_dist q his)).neg_left).eq
      · simp only [typeATe, (ne_of_adj hir).symm, hir, (ne_of_adj his).symm, his, ↓reduceIte]
        exact serre_braid_comm_neighbors hq0 hq2 (commute_e q hrs) (e_serre q hir) (e_serre q his)
      · simp only [typeATe, qBr, (ne_of_adj hir).symm, hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]
        exact (comm_qbracket_left (commute_e q his) (commute_e q hrs)).eq
      · simp only [typeATe, (ne_of_dist hir).symm, not_adj_of_dist hir, ↓reduceIte]
        exact ((Commute.mul_right (ef_comm (ne_of_dist hir).symm)
          (k_mul_e_of_dist q hir).symm).neg_right).eq
      · simp only [typeATe, qBr, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_adj his).symm,
          his, ↓reduceIte]
        exact (comm_qbracket_left (commute_e q hir) (commute_e q hrs.symm)).symm.eq
      · simp only [typeATe, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]; exact commute_e q hrs)
    (fun r s hrs ↦ by
      rcases fin_tri i r with rfl | hir | hir <;> rcases fin_tri i s with rfl | his | his <;>
        try (exfalso; omega)
      · simp only [typeATf, (ne_of_dist his).symm, not_adj_of_dist his, ↓reduceIte]
        exact ((Commute.mul_left (kInv_mul_f_of_dist q his) (ef_comm (ne_of_dist his))).neg_left).eq
      · simp only [typeATf, (ne_of_adj hir).symm, hir, (ne_of_adj his).symm, his, ↓reduceIte]
        have hop := serre_braid_comm_neighbors (A := (UqSl K q n)ᵐᵒᵖ) (q := q⁻¹) (inv_ne_zero hq0)
          (by simpa [add_comm] using hq2) (by simp [← op_mul, commute_f q hrs])
          (f_serre_op hir) (f_serre_op his)
        simpa [qBr, inv_inv] using (congrArg unop hop).symm
      · simp only [typeATf, (ne_of_adj hir).symm, hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]
        exact (comm_qbracket_left (commute_f q hrs) (commute_f q his)).eq
      · simp only [typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir, ↓reduceIte]
        exact ((Commute.mul_right (kInv_mul_f_of_dist q hir).symm
          (ef_comm (ne_of_dist hir)).symm).neg_right).eq
      · simp only [typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_adj his).symm, his,
          ↓reduceIte]; exact (comm_qbracket_left (commute_f q hrs.symm) (commute_f q hir)).symm.eq
      · simp only [typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]; exact commute_f q hrs)
    (fun r s hrs ↦ by
      rcases fin_tri i r with rfl | hir | hir <;> rcases fin_tri i s with rfl | his | his <;>
        try (exfalso; omega)
      · change serreP q (typeATe q i i) (typeATe q i s) = 0
        rw [serre_factor_left hq0, typeATe_self_adj_comm hq his, mul_smul_comm, smul_mul_assoc,
          smul_smul, inv_mul_cancel₀ hq0, one_smul,
          show typeATe q i i = -(tF q i * tK q i) by simp [typeATe], neg_mul, mul_neg,
          mul_assoc (tF q i), k_mul_e_of_adj q his, mul_smul_comm, smul_neg, smul_smul,
          mul_inv_cancel₀ hq0, one_smul, ← mul_assoc (tE q s), ef_comm (ne_of_adj his).symm,
          mul_assoc]; abel
      · have hXY : typeATe q i r * typeATe q i i - q⁻¹ • (typeATe q i i * typeATe q i r) =
            -tE q r := by
          have := congrArg (-q⁻¹ • ·) (typeATe_self_adj_comm hq hir)
          rw [smul_sub, neg_smul, neg_smul, smul_smul, smul_smul, neg_mul, inv_mul_cancel₀ hq0,
            one_smul, neg_one_smul] at this; rw [← this]; abel
        change serreP q (typeATe q i r) (typeATe q i i) = 0; rw [serre_factor_right hq0, hXY]
        have hXr := (serre_qcomm hq0 (e_serre q hir) (e_serre q hir.symm)).2
        simp only [typeATe, (ne_of_adj hir).symm, hir, ↓reduceIte] at hXr ⊢
        rw [mul_neg, neg_mul, smul_neg, sub_neg_eq_add, hXr, neg_add_cancel]
      · simp only [typeATe, (ne_of_adj hir).symm, hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]
        exact serre_braid_X_c hq0 hq2 (commute_e q his) (e_serre q hir) (e_serre q hrs)
      · simp only [typeATe, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_adj his).symm, his,
          ↓reduceIte]; exact serre_braid_c_X (commute_e q hir) (e_serre q hrs)
      · simp only [typeATe, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]; exact e_serre q hrs)
    (fun r s hrs ↦ by
      rcases fin_tri i r with rfl | hir | hir <;> rcases fin_tri i s with rfl | his | his <;>
        try (exfalso; omega)
      · change serreP q (typeATf q i i) (typeATf q i s) = 0
        rw [serre_factor_left hq0, typeATf_self_adj_comm hq his]
        have hfskI : tF q s * tKI q i = q • (tKI q i * tF q s) := by
          rw [kInv_mul_f_of_adj q his, smul_smul, mul_inv_cancel₀ hq0, one_smul]
        rw [show typeATf q i i = -(tKI q i * tE q i) by simp [typeATf], neg_mul, mul_neg, neg_neg,
          neg_mul, smul_neg, sub_neg_eq_add, mul_assoc (tKI q i), ef_comm (ne_of_adj his), mul_neg,
          smul_neg, ← mul_assoc (tF q s), hfskI, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hq0,
          one_smul, mul_assoc]; abel
      · have hXY : typeATf q i r * typeATf q i i - q⁻¹ • (typeATf q i i * typeATf q i r) =
            q⁻¹ • tF q r := by
          have := congrArg (-q⁻¹ • ·) (typeATf_self_adj_comm hq hir)
          rw [smul_sub, neg_smul, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul,
            inv_mul_cancel₀ hq0, one_smul] at this; rw [← this]; abel
        change serreP q (typeATf q i r) (typeATf q i i) = 0
        rw [serre_factor_right hq0, hXY, mul_smul_comm, smul_mul_assoc, smul_smul,
          mul_inv_cancel₀ hq0, one_smul]
        have hfr : typeATf q i r * tF q r = q • (tF q r * typeATf q i r) := by
          have h := congrArg (fun z ↦ q • unop z) (serre_qcomm (A := (UqSl K q n)ᵐᵒᵖ) (q := q⁻¹)
            (inv_ne_zero hq0) (f_serre_op hir) (f_serre_op hir.symm)).2
          simp only [qBr, inv_inv, unop_smul, unop_mul, unop_add, unop_neg, unop_op, smul_smul,
            mul_inv_cancel₀ hq0, one_smul] at h
          simpa only [typeATf, (ne_of_adj hir).symm, hir, ↓reduceIte] using h.symm
        rw [hfr, smul_smul, inv_mul_cancel₀ hq0, one_smul, sub_self]
      · simp only [typeATf, (ne_of_adj hir).symm, hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]
        exact unop_serre_zero <| by
          simpa [qBr, inv_inv, op_add, op_neg, op_mul, op_smul] using
            serre_braid_X_c (A := (UqSl K q n)ᵐᵒᵖ) (q := q⁻¹) (inv_ne_zero hq0)
              (by simpa [add_comm] using hq2) (by simp [← op_mul, commute_f q his])
              (f_serre_op hir) (f_serre_op hrs)
      · simp only [typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_adj his).symm, his,
          ↓reduceIte]
        exact unop_serre_zero <| by
          simpa [qBr, inv_inv, op_add, op_neg, op_mul, op_smul] using
            serre_braid_c_X (A := (UqSl K q n)ᵐᵒᵖ) (q := q⁻¹)
              (by simp [← op_mul, commute_f q hir]) (f_serre_op hrs)
      · simp only [typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir, (ne_of_dist his).symm,
          not_adj_of_dist his, ↓reduceIte]; exact f_serre q hrs)

/-- Inverse type-$A_{n-1}$ Lusztig braid endomorphism $T'_i : U_q(\mathfrak{sl}_n) \to
U_q(\mathfrak{sl}_n)$. -/
def typeABraidInvHom {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    UqSl K q n →ₐ[K] UqSl K q n :=
  have hq' : q⁻¹ - (q⁻¹)⁻¹ ≠ 0 := by rw [inv_inv, ← neg_sub]; exact neg_ne_zero.mpr hq
  have hq2' : q⁻¹ + (q⁻¹)⁻¹ ≠ 0 := by rw [inv_inv, add_comm]; exact hq2
  (invParam (typeADatum n) q).symm.toAlgHom.comp
    ((typeABraidHom hq' hq2' i).comp (invParam (typeADatum n) q).toAlgHom)

/-- Defining parameter-inversion formula for `typeABraidInvHom`. -/
theorem typeABraidInvHom_def {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    have hq' : q⁻¹ - (q⁻¹)⁻¹ ≠ 0 := by rw [inv_inv, ← neg_sub]; exact neg_ne_zero.mpr hq
    have hq2' : q⁻¹ + (q⁻¹)⁻¹ ≠ 0 := by rw [inv_inv, add_comm]; exact hq2
    typeABraidInvHom hq hq2 i =
      (invParam (typeADatum n) q).symm.toAlgHom.comp
        ((typeABraidHom hq' hq2' i).comp (invParam (typeADatum n) q).toAlgHom) := by
  rfl

private lemma typeABraidHom_comp_inv {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraidHom hq hq2 i).comp (typeABraidInvHom hq hq2 i) = AlgHom.id K (UqSl K q n) := by
  have hq0 := sub_inv_ne_imp_ne hq; apply hom_ext_of_k (typeADatum n) q
  · intro r; simp only [AlgHom.comp_apply, AlgHom.id_apply, typeABraidInvHom,
      AlgEquiv.coe_toAlgHom, invParam_e, typeABraidHom, liftTypeA_f]
    rcases fin_tri i r with rfl | hir | hir
    · simp [typeATf, typeATkInv]
    · simp only [typeATf, (ne_of_adj hir).symm, hir, ↓reduceIte, map_add, map_neg, map_mul,
        map_smul, invParam_symm_f, liftTypeA_e]
      have h := congrArg (q⁻¹ • ·) (typeATe_self_adj_comm hq hir)
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hq0, one_smul] at h
      change _ = tE q r; rw [← h]; abel
    · simp [typeATf, typeATe, (ne_of_dist hir).symm, not_adj_of_dist hir]
  · intro r; simp only [AlgHom.comp_apply, AlgHom.id_apply, typeABraidInvHom,
      AlgEquiv.coe_toAlgHom, invParam_f, typeABraidHom, liftTypeA_e]
    rcases fin_tri i r with rfl | hir | hir
    · simp [typeATe, typeATk, mul_assoc]
    · simp only [typeATe, qBr, (ne_of_adj hir).symm, hir, ↓reduceIte, inv_inv, map_add, map_neg,
        map_mul, map_smul, invParam_symm_e, liftTypeA_f]
      change _ = tF q r; rw [← neg_neg (tF q r), ← typeATf_self_adj_comm hq hir]; abel
    · simp [typeATe, typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir]
  · intro r; simp only [AlgHom.comp_apply, AlgHom.id_apply, typeABraidInvHom,
      AlgEquiv.coe_toAlgHom, invParam_k, typeABraidHom, liftTypeA_k]
    rcases fin_tri i r with rfl | hir | hir
    · simp [typeATk, typeATkInv]
    · simp [typeATk, (ne_of_adj hir).symm, hir, mul_assoc]
    · simp [typeATk, (ne_of_dist hir).symm, not_adj_of_dist hir]

private def typeATau {n : ℕ} (q : K) : UqSl K q n →ₐ[K] (UqSl K q n)ᵐᵒᵖ :=
  liftTypeA (fun r ↦ op (tE q r)) (fun r ↦ op (tF q r)) (fun r ↦ op (tKI q r)) (fun r ↦ op (tK q r))
    (fun r ↦ by simp [← op_mul]) (fun r ↦ by simp [← op_mul])
    (fun r s ↦ by simp [← op_mul, kInv_mul_kInv (typeADatum n) q r s])
    (fun r s ↦ by
      have h := e_mul_kInv (typeADatum n) q r s; rw [symmetrizedMatrix_typeADatum] at h
      rw [← op_mul, h, op_smul, op_mul])
    (fun r s ↦ by
      have h := f_mul_kInv (typeADatum n) q r s; rw [symmetrizedMatrix_typeADatum] at h
      rw [← op_mul, h, op_smul, op_mul])
    (fun r ↦ by
      rw [← op_mul, ← op_mul, ← op_sub, ← neg_sub (tE q r * tF q r), e_mul_f_sub_f_mul_e,
        ← smul_neg, neg_sub, op_smul, op_sub])
    (fun r s hrs ↦ by simp [← op_mul, ef_comm hrs])
    (fun r s hrs ↦ by simp [← op_mul, commute_e q hrs])
    (fun r s hrs ↦ by simp [← op_mul, commute_f q hrs])
    (fun r s hrs ↦ by
      have h := congrArg op (e_serre q hrs)
      simp only [op_zero, op_add, op_sub, op_smul, op_mul, mul_assoc] at h
      rw [← h]; simp only [mul_assoc]; abel)
    (fun r s hrs ↦ by
      have h := congrArg op (f_serre q hrs)
      simp only [op_zero, op_add, op_sub, op_smul, op_mul, mul_assoc] at h
      rw [← h]; simp only [mul_assoc]; abel)

private lemma typeATau_invol {n : ℕ} (q : K) (x : UqSl K q n) :
    unop (typeATau q (unop (typeATau q x))) = x := by
  let φ : UqSl K q n →ₐ[K] UqSl K q n :=
    { toFun := fun z ↦ unop (typeATau q (unop (typeATau q z)))
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp, map_zero' := by simp
      map_add' := fun _ _ ↦ by simp, commutes' := fun a ↦ by simp [AlgHom.commutes] }
  have h : φ = AlgHom.id K (UqSl K q n) := hom_ext_of_k (typeADatum n) q
    (fun r ↦ by simp [φ, typeATau]) (fun r ↦ by simp [φ, typeATau]) (fun r ↦ by simp [φ, typeATau])
  exact AlgHom.congr_fun h x

private lemma typeABraidInv_eq_tau {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) (x : UqSl K q n) :
    typeABraidInvHom hq hq2 i x =
      unop (typeATau q (typeABraidHom hq hq2 i (unop (typeATau q x)))) := by
  let ψ : UqSl K q n →ₐ[K] UqSl K q n :=
    { toFun := fun z ↦ unop (typeATau q (typeABraidHom hq hq2 i (unop (typeATau q z))))
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp, map_zero' := by simp
      map_add' := fun _ _ ↦ by simp, commutes' := fun a ↦ by simp [AlgHom.commutes] }
  suffices h : typeABraidInvHom hq hq2 i = ψ from AlgHom.congr_fun h x
  apply hom_ext_of_k (typeADatum n) q
  · intro r; simp only [typeABraidInvHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, invParam_e,
      typeABraidHom, liftTypeA_f, ψ, typeATau]
    rcases fin_tri i r with rfl | hir | hir
    · simp [typeATf, typeATe]
    · simp [typeATf, typeATe, qBr, (ne_of_adj hir).symm, hir]
    · simp [typeATf, typeATe, (ne_of_dist hir).symm, not_adj_of_dist hir]
  · intro r; simp only [typeABraidInvHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, invParam_f,
      typeABraidHom, liftTypeA_e, ψ, typeATau]
    rcases fin_tri i r with rfl | hir | hir
    · simp [typeATe, typeATf]
    · simp [typeATe, typeATf, qBr, (ne_of_adj hir).symm, hir, inv_inv]
    · simp [typeATe, typeATf, (ne_of_dist hir).symm, not_adj_of_dist hir]
  · intro r; simp only [typeABraidInvHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, invParam_k,
      typeABraidHom, liftTypeA_k, ψ, typeATau]
    rcases fin_tri i r with rfl | hir | hir
    · simp [typeATk, typeATkInv]
    · simp [typeATk, typeATkInv, (ne_of_adj hir).symm, hir, k_mul_k _ _ r i]
    · simp [typeATk, typeATkInv, (ne_of_dist hir).symm, not_adj_of_dist hir]

private lemma typeABraidInvHom_comp {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraidInvHom hq hq2 i).comp (typeABraidHom hq hq2 i) = AlgHom.id K (UqSl K q n) := by
  ext x; simp only [AlgHom.comp_apply, AlgHom.id_apply]
  have h1 := AlgHom.congr_fun (typeABraidHom_comp_inv hq hq2 i) (unop (typeATau q x))
  simp only [AlgHom.comp_apply, AlgHom.id_apply, typeABraidInv_eq_tau, typeATau_invol] at h1 ⊢
  rw [h1, typeATau_invol]

/-- Type-$A_{n-1}$ Lusztig braid automorphism $T_i : U_q(\mathfrak{sl}_n) \xrightarrow{\sim}
U_q(\mathfrak{sl}_n)$ for $q - q^{-1} \neq 0$ and $q + q^{-1} \neq 0$. -/
def typeABraid {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    UqSl K q n ≃ₐ[K] UqSl K q n :=
  AlgEquiv.ofAlgHom (typeABraidHom hq hq2 i) (typeABraidInvHom hq hq2 i)
    (typeABraidHom_comp_inv hq hq2 i) (typeABraidInvHom_comp hq hq2 i)

@[simp] theorem typeABraid_toAlgHom {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).toAlgHom = typeABraidHom hq hq2 i :=
  AlgHom.ext fun _ ↦ rfl

@[simp] theorem typeABraid_symm_toAlgHom {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).symm.toAlgHom = typeABraidInvHom hq hq2 i :=
  AlgHom.ext fun _ ↦ rfl

/-- $T_i \circ T_i^{-1} = \mathrm{id}$ on $U_q(\mathfrak{sl}_n)$. -/
theorem typeABraid_comp_symm {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).toAlgHom.comp (typeABraid hq hq2 i).symm.toAlgHom =
      AlgHom.id K (UqSl K q n) := typeABraidHom_comp_inv hq hq2 i

@[simp] theorem typeABraid_e_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    typeABraid hq hq2 i (e (typeADatum n) q i) =
      -(f (typeADatum n) q i * k (typeADatum n) q i) := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATe]

@[simp] theorem typeABraid_f_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    typeABraid hq hq2 i (f (typeADatum n) q i) =
      -(kInv (typeADatum n) q i * e (typeADatum n) q i) := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATf]

@[simp] theorem typeABraid_k_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    typeABraid hq hq2 i (k (typeADatum n) q i) = kInv (typeADatum n) q i := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATk]

@[simp] theorem typeABraid_kInv_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    typeABraid hq hq2 i (kInv (typeADatum n) q i) = k (typeADatum n) q i := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATkInv]

/-- Action of $T_i$ on an adjacent raising generator $E_j$ ($|i - j| = 1$). -/
theorem typeABraid_e_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    typeABraid hq hq2 i (e (typeADatum n) q j) =
      -(e (typeADatum n) q i * e (typeADatum n) q j) +
        q⁻¹ • (e (typeADatum n) q j * e (typeADatum n) q i) := by
  change typeABraidHom hq hq2 i _ = _
  simp [typeABraidHom, typeATe, qBr, (ne_of_adj hij).symm, hij]

/-- Action of $T_i$ on an adjacent lowering generator $F_j$ ($|i - j| = 1$). -/
theorem typeABraid_f_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    typeABraid hq hq2 i (f (typeADatum n) q j) =
      -(f (typeADatum n) q j * f (typeADatum n) q i) +
        q • (f (typeADatum n) q i * f (typeADatum n) q j) := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATf, (ne_of_adj hij).symm, hij]

/-- Action of $T_i$ on an adjacent Cartan generator $K_j$ ($|i - j| = 1$). -/
theorem typeABraid_k_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    typeABraid hq hq2 i (k (typeADatum n) q j) = k (typeADatum n) q j * k (typeADatum n) q i := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATk, (ne_of_adj hij).symm, hij]

/-- Action of $T_i$ on a non-adjacent raising generator $E_j$ ($|i - j| \ge 2$). -/
theorem typeABraid_e_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    typeABraid hq hq2 i (e (typeADatum n) q j) = e (typeADatum n) q j := by
  change typeABraidHom hq hq2 i _ = _
  simp [typeABraidHom, typeATe, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Action of $T_i$ on a non-adjacent lowering generator $F_j$ ($|i - j| \ge 2$). -/
theorem typeABraid_f_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    typeABraid hq hq2 i (f (typeADatum n) q j) = f (typeADatum n) q j := by
  change typeABraidHom hq hq2 i _ = _
  simp [typeABraidHom, typeATf, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Action of $T_i$ on a non-adjacent Cartan generator $K_j$ ($|i - j| \ge 2$). -/
theorem typeABraid_k_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    typeABraid hq hq2 i (k (typeADatum n) q j) = k (typeADatum n) q j := by
  change typeABraidHom hq hq2 i _ = _
  simp [typeABraidHom, typeATk, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Action of $T_i$ on an adjacent inverse Cartan generator $K_j^{-1}$ ($|i - j| = 1$). -/
theorem typeABraid_kInv_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    typeABraid hq hq2 i (kInv (typeADatum n) q j) =
      kInv (typeADatum n) q j * kInv (typeADatum n) q i := by
  change typeABraidHom hq hq2 i _ = _; simp [typeABraidHom, typeATkInv, (ne_of_adj hij).symm, hij]

/-- Action of $T_i$ on a non-adjacent inverse Cartan generator $K_j^{-1}$ ($|i - j| \ge 2$). -/
theorem typeABraid_kInv_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    typeABraid hq hq2 i (kInv (typeADatum n) q j) = kInv (typeADatum n) q j := by
  change typeABraidHom hq hq2 i _ = _
  simp [typeABraidHom, typeATkInv, (ne_of_dist hij).symm, not_adj_of_dist hij]

@[simp] theorem typeABraid_symm_e_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).symm (e (typeADatum n) q i) =
      -(kInv (typeADatum n) q i * f (typeADatum n) q i) := by
  change typeABraidInvHom hq hq2 i _ = _; simp [typeABraidInvHom, typeABraidHom, typeATf]

@[simp] theorem typeABraid_symm_f_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).symm (f (typeADatum n) q i) =
      -(e (typeADatum n) q i * k (typeADatum n) q i) := by
  change typeABraidInvHom hq hq2 i _ = _; simp [typeABraidInvHom, typeABraidHom, typeATe]

@[simp] theorem typeABraid_symm_k_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).symm (k (typeADatum n) q i) = kInv (typeADatum n) q i := by
  change typeABraidInvHom hq hq2 i _ = _; simp [typeABraidInvHom, typeABraidHom, typeATk]

@[simp] theorem typeABraid_symm_kInv_self {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    (typeABraid hq hq2 i).symm (kInv (typeADatum n) q i) = k (typeADatum n) q i := by
  change typeABraidInvHom hq hq2 i _ = _; simp [typeABraidInvHom, typeABraidHom, typeATkInv]

/-- Action of $T_i^{-1}$ on an adjacent raising generator $E_j$ ($|i - j| = 1$). -/
theorem typeABraid_symm_e_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (typeABraid hq hq2 i).symm (e (typeADatum n) q j) =
      -(e (typeADatum n) q j * e (typeADatum n) q i) +
        q⁻¹ • (e (typeADatum n) q i * e (typeADatum n) q j) := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATf, (ne_of_adj hij).symm, hij]

/-- Action of $T_i^{-1}$ on an adjacent lowering generator $F_j$ ($|i - j| = 1$). -/
theorem typeABraid_symm_f_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (typeABraid hq hq2 i).symm (f (typeADatum n) q j) =
      -(f (typeADatum n) q i * f (typeADatum n) q j) +
        q • (f (typeADatum n) q j * f (typeADatum n) q i) := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATe, qBr, (ne_of_adj hij).symm, hij, inv_inv]

/-- Action of $T_i^{-1}$ on an adjacent Cartan generator $K_j$ ($|i - j| = 1$). -/
theorem typeABraid_symm_k_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (typeABraid hq hq2 i).symm (k (typeADatum n) q j) =
      k (typeADatum n) q j * k (typeADatum n) q i := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATk, (ne_of_adj hij).symm, hij]

/-- Action of $T_i^{-1}$ on an adjacent inverse Cartan generator $K_j^{-1}$ ($|i - j| = 1$). -/
theorem typeABraid_symm_kInv_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (typeABraid hq hq2 i).symm (kInv (typeADatum n) q j) =
      kInv (typeADatum n) q j * kInv (typeADatum n) q i := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATkInv, (ne_of_adj hij).symm, hij]

/-- Action of $T_i^{-1}$ on a non-adjacent raising generator $E_j$ ($|i - j| \ge 2$). -/
theorem typeABraid_symm_e_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (typeABraid hq hq2 i).symm (e (typeADatum n) q j) = e (typeADatum n) q j := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATf, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Action of $T_i^{-1}$ on a non-adjacent lowering generator $F_j$ ($|i - j| \ge 2$). -/
theorem typeABraid_symm_f_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (typeABraid hq hq2 i).symm (f (typeADatum n) q j) = f (typeADatum n) q j := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATe, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Action of $T_i^{-1}$ on a non-adjacent Cartan generator $K_j$ ($|i - j| \ge 2$). -/
theorem typeABraid_symm_k_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (typeABraid hq hq2 i).symm (k (typeADatum n) q j) = k (typeADatum n) q j := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATk, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Action of $T_i^{-1}$ on a non-adjacent inverse Cartan generator $K_j^{-1}$ ($|i - j| \ge 2$). -/
theorem typeABraid_symm_kInv_dist {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (typeABraid hq hq2 i).symm (kInv (typeADatum n) q j) = kInv (typeADatum n) q j := by
  change typeABraidInvHom hq hq2 i _ = _
  simp [typeABraidInvHom, typeABraidHom, typeATkInv, (ne_of_dist hij).symm, not_adj_of_dist hij]

/-- Far Artin braid relation: $T_i \circ T_j = T_j \circ T_i$ whenever $|i - j| \ge 2$. -/
theorem typeABraid_comm {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (x : UqSl K q n) :
    typeABraid hq hq2 i (typeABraid hq hq2 j x) =
      typeABraid hq hq2 j (typeABraid hq hq2 i x) := by
  have eD {a b} := @typeABraid_e_dist K _ q hq hq2 n a b
  have fD {a b} := @typeABraid_f_dist K _ q hq hq2 n a b
  have kD {a b} := @typeABraid_k_dist K _ q hq hq2 n a b
  have kID {a b} := @typeABraid_kInv_dist K _ q hq hq2 n a b
  have eA {a b} := @typeABraid_e_adj K _ q hq hq2 n a b
  have fA {a b} := @typeABraid_f_adj K _ q hq hq2 n a b
  have kA {a b} := @typeABraid_k_adj K _ q hq hq2 n a b
  let T := typeABraid (n := n) hq hq2
  suffices h : (T i).toAlgHom.comp (T j).toAlgHom = (T j).toAlgHom.comp (T i).toAlgHom from
    AlgHom.congr_fun h x
  apply hom_ext_of_k (typeADatum n) q
  · intro r; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, T]
    rcases fin_tri i r with hri | hir | hir <;> rcases fin_tri j r with hjr | hjr | hjr <;>
      try (subst_vars; exfalso; omega)
    · subst hri; simp [eD hjr, fD hjr, kD hjr]
    · rw [eA hjr, eA hir]; simp only [map_add, map_neg, map_mul, map_smul, eD hij, eD hij.symm,
        eA hir, eA hjr, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_neg, smul_smul, mul_assoc]
      rw [← mul_assoc (tE q j) (tE q i), commute_e q hij.symm, mul_assoc (tE q i)]; abel
    · simp [eD hjr, eA hir, eD hij.symm]
    · subst hjr; simp [eD hir, fD hir, kD hir]
    · simp [eD hir, eA hjr, eD hij]
    · simp [eD hir, eD hjr]
  · intro r; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, T]
    rcases fin_tri i r with hri | hir | hir <;> rcases fin_tri j r with hjr | hjr | hjr <;>
      try (subst_vars; exfalso; omega)
    · subst hri; simp [fD hjr, eD hjr, kID hjr]
    · rw [fA hjr, fA hir]; simp only [map_add, map_neg, map_mul, map_smul, fD hij, fD hij.symm,
        fA hir, fA hjr, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_neg, smul_smul, mul_assoc]
      rw [← mul_assoc (tF q j) (tF q i), commute_f q hij.symm, mul_assoc (tF q i)]; abel
    · simp [fD hjr, fA hir, fD hij.symm]
    · subst hjr; simp [fD hir, eD hir, kID hir]
    · simp [fD hir, fA hjr, fD hij]
    · simp [fD hir, fD hjr]
  · intro r; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, T]
    rcases fin_tri i r with hri | hir | hir <;> rcases fin_tri j r with hjr | hjr | hjr <;>
      try (subst_vars; exfalso; omega)
    · subst hri; simp [kD hjr, kID hjr]
    · simp only [kA hjr, kA hir, map_mul, kD hij, kD hij.symm, mul_assoc]; rw [k_mul_k _ _ i j]
    · simp [kD hjr, kA hir, kD hij.symm]
    · subst hjr; simp [kD hir, kID hir]
    · simp [kD hir, kA hjr, kD hij]
    · simp [kD hir, kD hjr]

/-- Adjacent Artin braid relation: $T_i \circ T_j \circ T_i = T_j \circ T_i \circ T_j$ whenever
$|i - j| = 1$. -/
theorem typeABraid_braid {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (x : UqSl K q n) :
    typeABraid hq hq2 i (typeABraid hq hq2 j (typeABraid hq hq2 i x)) =
      typeABraid hq hq2 j (typeABraid hq hq2 i (typeABraid hq hq2 j x)) := by
  let T := typeABraid (n := n) hq hq2
  have hTe {a b : Fin (n - 1)} (hab : isAdj a b) : T a (T b (tE q a)) = tE q b := by
    have h : (T a).symm (tE q b) = T b (tE q a) := by
      rw [typeABraid_e_adj hq hq2 hab.symm]; change typeABraidInvHom hq hq2 a _ = _
      simp [typeABraidInvHom, typeABraidHom, typeATf, (ne_of_adj hab).symm, hab]
    rw [← h, AlgEquiv.apply_symm_apply]
  have hTf {a b : Fin (n - 1)} (hab : isAdj a b) : T a (T b (tF q a)) = tF q b := by
    have h : (T a).symm (tF q b) = T b (tF q a) := by
      rw [typeABraid_f_adj hq hq2 hab.symm]; change typeABraidInvHom hq hq2 a _ = _
      simp [typeABraidInvHom, typeABraidHom, typeATe, qBr, (ne_of_adj hab).symm, hab, inv_inv]
    rw [← h, AlgEquiv.apply_symm_apply]
  have hTk {a b : Fin (n - 1)} (hab : isAdj a b) : T a (T b (tK q a)) = tK q b := by
    rw [typeABraid_k_adj hq hq2 hab.symm, map_mul, typeABraid_k_self,
      typeABraid_k_adj hq hq2 hab, ← mul_assoc, ← k_mul_kInv_comm, mul_assoc, kInv_mul_k, mul_one]
  have hTkI {a b : Fin (n - 1)} (hab : isAdj a b) : T a (T b (tKI q a)) = tKI q b := by
    have h1 := congrArg (· * tKI q b)
      (by rw [← map_mul, ← map_mul, kInv_mul_k, map_one, map_one] :
        T a (T b (tKI q a)) * T a (T b (tK q a)) = 1)
    rw [hTk hab, mul_assoc, k_mul_kInv, mul_one, one_mul] at h1; exact h1
  have hE3 {a b r : Fin (n - 1)} (hab : isAdj a b) (har : isAdj a r) (hbr : isDist b r) :
      T a (T b (T a (tE q r))) = T b (T a (T b (tE q r))) := by
    dsimp only [T]; rw [typeABraid_e_dist hq hq2 hbr, typeABraid_e_adj hq hq2 har]
    simp only [map_add, map_neg, map_mul, map_smul, typeABraid_e_dist hq hq2 hbr,
      show typeABraid hq hq2 a (typeABraid hq hq2 b (tE q a)) = tE q b from hTe hab]
    rw [typeABraid_e_adj hq hq2 har, typeABraid_e_adj hq hq2 hab.symm]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_neg, smul_smul, mul_assoc]
    rw [← mul_assoc (tE q r) (tE q b), commute_e q hbr.symm, mul_assoc (tE q b)]; abel
  have hF3 {a b r : Fin (n - 1)} (hab : isAdj a b) (har : isAdj a r) (hbr : isDist b r) :
      T a (T b (T a (tF q r))) = T b (T a (T b (tF q r))) := by
    dsimp only [T]; rw [typeABraid_f_dist hq hq2 hbr, typeABraid_f_adj hq hq2 har]
    simp only [map_add, map_neg, map_mul, map_smul, typeABraid_f_dist hq hq2 hbr,
      show typeABraid hq hq2 a (typeABraid hq hq2 b (tF q a)) = tF q b from hTf hab]
    rw [typeABraid_f_adj hq hq2 har, typeABraid_f_adj hq hq2 hab.symm]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_neg, smul_smul, mul_assoc]
    rw [← mul_assoc (tF q b) (tF q r), commute_f q hbr, mul_assoc (tF q r)]; abel
  have hK3 {a b r : Fin (n - 1)} (hab : isAdj a b) (har : isAdj a r) (hbr : isDist b r) :
      T a (T b (T a (tK q r))) = T b (T a (T b (tK q r))) := by
    dsimp only [T]; rw [typeABraid_k_dist hq hq2 hbr, typeABraid_k_adj hq hq2 har]
    simp only [map_mul, typeABraid_k_dist hq hq2 hbr,
      show typeABraid hq hq2 a (typeABraid hq hq2 b (tK q a)) = tK q b from hTk hab]
    rw [typeABraid_k_adj hq hq2 har, typeABraid_k_adj hq hq2 hab.symm, mul_assoc, k_mul_k _ _ a b]
  suffices h : (T i).toAlgHom.comp ((T j).toAlgHom.comp (T i).toAlgHom) =
      (T j).toAlgHom.comp ((T i).toAlgHom.comp (T j).toAlgHom) from AlgHom.congr_fun h x
  apply hom_ext_of_k (typeADatum n) q
  · intro r; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rcases fin_tri i r with hri | hir | hir <;> rcases fin_tri j r with hjr | hjr | hjr <;>
      try (subst_vars; exfalso; omega)
    · subst hri; simp only [T, typeABraid_e_self, map_neg, map_mul]
      rw [hTf hij, hTk hij, hTe hij, typeABraid_e_self]
    · subst hjr; simp only [T, typeABraid_e_self, map_neg, map_mul]
      rw [hTf hij.symm, hTk hij.symm, hTe hij.symm, typeABraid_e_self]
    · exact hE3 hij hir hjr
    · exact (hE3 hij.symm hjr hir).symm
    · simp [T, typeABraid_e_dist hq hq2 hir, typeABraid_e_dist hq hq2 hjr]
  · intro r; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rcases fin_tri i r with hri | hir | hir <;> rcases fin_tri j r with hjr | hjr | hjr <;>
      try (subst_vars; exfalso; omega)
    · subst hri; simp only [T, typeABraid_f_self, map_neg, map_mul]
      rw [hTkI hij, hTe hij, hTf hij, typeABraid_f_self]
    · subst hjr; simp only [T, typeABraid_f_self, map_neg, map_mul]
      rw [hTkI hij.symm, hTe hij.symm, hTf hij.symm, typeABraid_f_self]
    · exact hF3 hij hir hjr
    · exact (hF3 hij.symm hjr hir).symm
    · simp [T, typeABraid_f_dist hq hq2 hir, typeABraid_f_dist hq hq2 hjr]
  · intro r; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rcases fin_tri i r with hri | hir | hir <;> rcases fin_tri j r with hjr | hjr | hjr <;>
      try (subst_vars; exfalso; omega)
    · subst hri; simp only [T, typeABraid_k_self]; rw [hTkI hij, hTk hij, typeABraid_k_self]
    · subst hjr; simp only [T, typeABraid_k_self]
      rw [hTkI hij.symm, hTk hij.symm, typeABraid_k_self]
    · exact hK3 hij hir hjr
    · exact (hK3 hij.symm hjr hir).symm
    · simp [T, typeABraid_k_dist hq hq2 hir, typeABraid_k_dist hq hq2 hjr]

/-- Divided-power formula for $T_i(E_j^{(r)})$ at adjacent roots $|i - j| = 1$. -/
theorem typeABraid_eDiv_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) {r : ℕ}
    (hr : TauCeti.quantumFactorial q r ≠ 0) :
    typeABraid hq hq2 i (eDiv (typeADatum n) q j r) =
      ∑ s ∈ Finset.range (r + 1), ((-1 : K) ^ (r - s) * q ^ (-(s : ℤ))) •
        (eDiv (typeADatum n) q i (r - s) * eDiv (typeADatum n) q j r *
          eDiv (typeADatum n) q i s) := by
  rw [eDiv_def, qRoot_typeADatum, map_smul, map_pow, typeABraid_e_adj hq hq2 hij]
  simpa only [eDiv_def, qRoot_typeADatum] using
    serre_braid_divPow (sub_inv_ne_imp_ne hq) (e_serre q hij) (e_serre q hij.symm) hr

/-- Divided-power formula for $T_i(F_j^{(r)})$ at adjacent roots $|i - j| = 1$. -/
theorem typeABraid_fDiv_adj {q : K} (hq : q - q⁻¹ ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {n : ℕ}
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) {r : ℕ}
    (hr : TauCeti.quantumFactorial q r ≠ 0) :
    typeABraid hq hq2 i (fDiv (typeADatum n) q j r) =
      ∑ s ∈ Finset.range (r + 1), ((-1 : K) ^ (r - s) * q ^ (s : ℤ)) •
        (fDiv (typeADatum n) q i s * fDiv (typeADatum n) q j r *
          fDiv (typeADatum n) q i (r - s)) := by
  have hop := serre_braid_divPow (A := (UqSl K q n)ᵐᵒᵖ) (q := q⁻¹)
    (inv_ne_zero (sub_inv_ne_imp_ne hq)) (f_serre_op hij) (f_serre_op hij.symm)
    (by simpa [qF, TauCeti.quantumFactorial_inv] using hr)
  have hu := congrArg unop hop; rw [unop_sum] at hu
  rw [fDiv_def, qRoot_typeADatum, map_smul, map_pow, typeABraid_f_adj hq hq2 hij]
  simpa only [fDiv_def, qRoot_typeADatum, qF, qBr, TauCeti.quantumFactorial_inv, inv_inv, zpow_neg,
    inv_zpow, unop_smul, unop_mul, unop_pow, unop_add, unop_neg, unop_op, mul_assoc] using hu

/-- Over $\mathbb{Q}(v)$, every type-$A_{n-1}$ Lusztig braid automorphism $T_i$ preserves the
integral form $U_{\mathcal{A}}(\mathfrak{sl}_n)$. -/
theorem typeABraid_mem_lusztigForm {n : ℕ} (i : Fin (n - 1))
    {x : UqSl GenericField genericV n}
    (hx : (x : GenericEnveloping (typeADatum n)) ∈ lusztigForm (typeADatum n)) :
    ((typeABraid genericV_sub_inv_ne_zero genericV_add_inv_ne_zero i x :
      UqSl GenericField genericV n) : GenericEnveloping (typeADatum n)) ∈
      lusztigForm (typeADatum n) := by
  have hfac (r : ℕ) : TauCeti.quantumFactorial genericV r ≠ 0 := by
    simpa [sl2_qRoot] using quantumFactorial_qRoot_genericV_ne_zero sl2Datum () r
  let D := typeADatum n
  refine algEquiv_mem_lusztig D (typeABraid genericV_sub_inv_ne_zero genericV_add_inv_ne_zero i)
    (fun j r ↦ ?_) (fun j r ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) hx
  · rcases fin_tri i j with rfl | hij | hij
    · have hkf := k_mul_f D genericV i i
      rw [symmetrizedMatrix_typeADatum, cartanEntry_self] at hkf
      rw [eDiv_def, map_smul, map_pow, typeABraid_e_self, neg_qPow_div r (-2) hkf,
        ← smul_mul_assoc, ← fDiv_def]
      exact signed_v_zpow_smul_mem D r _
        (mem_mul D (fDiv_mem_lusztigForm D i r) (mem_pow D (k_mem_lusztigForm D i) r))
    · rw [typeABraid_eDiv_adj _ _ hij (hfac r), map_sum]
      exact (lusztigForm D).sum_mem fun s _ ↦ signed_v_zpow_smul_mem D (r - s) _ (mem_mul D
        (mem_mul D (eDiv_mem_lusztigForm D i (r - s)) (eDiv_mem_lusztigForm D j r))
        (eDiv_mem_lusztigForm D i s))
    · rw [eDiv_def, map_smul, map_pow, typeABraid_e_dist _ _ hij, ← eDiv_def]
      exact eDiv_mem_lusztigForm D j r
  · rcases fin_tri i j with rfl | hij | hij
    · have hek := e_mul_kInv D genericV i i
      rw [symmetrizedMatrix_typeADatum, cartanEntry_self] at hek
      rw [fDiv_def, map_smul, map_pow, typeABraid_f_self, neg_qPow_div r 2 hek,
        ← mul_smul_comm, ← eDiv_def]
      exact signed_v_zpow_smul_mem D r _
        (mem_mul D (mem_pow D (kInv_mem_lusztigForm D i) r) (eDiv_mem_lusztigForm D i r))
    · rw [typeABraid_fDiv_adj _ _ hij (hfac r), map_sum]
      exact (lusztigForm D).sum_mem fun s _ ↦ signed_v_zpow_smul_mem D (r - s) _ (mem_mul D
        (mem_mul D (fDiv_mem_lusztigForm D i s) (fDiv_mem_lusztigForm D j r))
        (fDiv_mem_lusztigForm D i (r - s)))
    · rw [fDiv_def, map_smul, map_pow, typeABraid_f_dist _ _ hij, ← fDiv_def]
      exact fDiv_mem_lusztigForm D j r
  · rcases fin_tri i j with rfl | hij | hij
    · rw [typeABraid_k_self]; exact kInv_mem_lusztigForm D i
    · rw [typeABraid_k_adj _ _ hij]; exact mem_mul D (k_mem_lusztigForm D j) (k_mem_lusztigForm D i)
    · rw [typeABraid_k_dist _ _ hij]; exact k_mem_lusztigForm D j
  · rcases fin_tri i j with rfl | hij | hij
    · rw [typeABraid_kInv_self]; exact k_mem_lusztigForm D i
    · rw [typeABraid_kInv_adj _ _ hij]
      exact mem_mul D (kInv_mem_lusztigForm D j) (kInv_mem_lusztigForm D i)
    · rw [typeABraid_kInv_dist _ _ hij]; exact kInv_mem_lusztigForm D j

/-- Stability of Lusztig's integral form $U_{\mathcal{A}}(\mathfrak{sl}_n)$ under
$T_i^{-1}$. -/
theorem typeABraid_symm_mem_lusztigForm {n : ℕ} (i : Fin (n - 1))
    {x : UqSl GenericField genericV n}
    (hx : (x : GenericEnveloping (typeADatum n)) ∈ lusztigForm (typeADatum n)) :
    (((typeABraid genericV_sub_inv_ne_zero genericV_add_inv_ne_zero i).symm x :
      UqSl GenericField genericV n) : GenericEnveloping (typeADatum n)) ∈
      lusztigForm (typeADatum n) := by
  let G := toGen (typeADatum n); let L := lusztigForm (typeADatum n)
  have hτ : ∀ {y : UqSl GenericField genericV n}, G y ∈ L → G (unop (typeATau genericV y)) ∈ L :=
    fun {y} hy ↦ lusztigForm_induction (typeADatum n)
      (p := fun z ↦ G (unop (typeATau genericV (G.symm z))) ∈ L)
      (fun j r ↦ by
        change G (unop (typeATau genericV (eDiv (typeADatum n) genericV j r))) ∈ L
        rw [eDiv_def, map_smul, map_pow, typeATau, liftTypeA_e, unop_smul, unop_pow, unop_op,
          ← eDiv_def]; exact eDiv_mem_lusztigForm (typeADatum n) j r)
      (fun j r ↦ by
        change G (unop (typeATau genericV (fDiv (typeADatum n) genericV j r))) ∈ L
        rw [fDiv_def, map_smul, map_pow, typeATau, liftTypeA_f, unop_smul, unop_pow, unop_op,
          ← fDiv_def]; exact fDiv_mem_lusztigForm (typeADatum n) j r)
      (fun j ↦ by
        change G (unop (typeATau genericV (k (typeADatum n) genericV j))) ∈ L
        rw [typeATau, liftTypeA_k, unop_op]; exact kInv_mem_lusztigForm (typeADatum n) j)
      (fun j ↦ by
        change G (unop (typeATau genericV (kInv (typeADatum n) genericV j))) ∈ L
        rw [typeATau, liftTypeA_kInv, unop_op]; exact k_mem_lusztigForm (typeADatum n) j)
      (fun a ↦ by
        change G (unop (typeATau genericV (algebraMap GenericField _ (algebraMap _ _ a)))) ∈ L
        rw [AlgHom.commutes]; exact L.algebraMap_mem a)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, unop_add, map_add]; exact L.add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul, map_mul, unop_mul, map_mul]; exact L.mul_mem hb ha) hy
  change G (typeABraidInvHom genericV_sub_inv_ne_zero genericV_add_inv_ne_zero i x) ∈ L
  rw [typeABraidInv_eq_tau]; exact hτ (typeABraid_mem_lusztigForm i (hτ hx))

/-- Integral type-$A_{n-1}$ Lusztig braid $\mathcal{A}$-algebra automorphism
$T_{i, \mathcal{A}} : U_{\mathcal{A}}(\mathfrak{sl}_n) \xrightarrow{\sim}
U_{\mathcal{A}}(\mathfrak{sl}_n)$. -/
def typeABraidIntegral {n : ℕ} (i : Fin (n - 1)) :
    lusztigForm (typeADatum n) ≃ₐ[LaurentRing] lusztigForm (typeADatum n) :=
  algEquivOfLusztig (typeADatum n)
    (typeABraid genericV_sub_inv_ne_zero genericV_add_inv_ne_zero i)
    (typeABraid_mem_lusztigForm i) (typeABraid_symm_mem_lusztigForm i)

/-- Coercion of `typeABraidIntegral i u` agrees with `typeABraid`. -/
@[simp] theorem typeABraidIntegral_coe {n : ℕ} (i : Fin (n - 1))
    (u : lusztigForm (typeADatum n)) :
    ((typeABraidIntegral i u : lusztigForm (typeADatum n)) : GenericEnveloping (typeADatum n)) =
      ((typeABraid genericV_sub_inv_ne_zero genericV_add_inv_ne_zero i
        (u : GenericEnveloping (typeADatum n)) : UqSl GenericField genericV n) :
          GenericEnveloping (typeADatum n)) := by rfl

/-- Adjacent Artin braid relation on the integral form $U_{\mathcal{A}}(\mathfrak{sl}_n)$. -/
theorem typeABraidIntegral_braid {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (u : lusztigForm (typeADatum n)) :
    typeABraidIntegral i (typeABraidIntegral j (typeABraidIntegral i u)) =
      typeABraidIntegral j (typeABraidIntegral i (typeABraidIntegral j u)) := by
  apply Subtype.ext; simp only [typeABraidIntegral_coe]
  exact congrArg (toGen (typeADatum n)) (typeABraid_braid genericV_sub_inv_ne_zero
    genericV_add_inv_ne_zero hij ((toGen (typeADatum n)).symm u.1))

-- Concrete non-vacuity witness for type-$A_2$ braid automorphisms
example (x : UqSl ℚ 2 3) :
    let T := typeABraid (n := 3) (by norm_num : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0) (by norm_num)
    T 0 (T 1 (T 0 x)) = T 1 (T 0 (T 1 x)) :=
  typeABraid_braid (by norm_num) (by norm_num) (Or.inl rfl) x

end TypeABraid

end PaperLib.DrinfeldJimbo.Lusztig
