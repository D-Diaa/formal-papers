/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Faithful Brauer Lift Homomorphism and Green–Brauer Character on `GL_N(𝔽_q)`

Constructs the faithful multiplicative Brauer lift homomorphism
`brauerLiftHom Fq : (AlgebraicClosure Fq)ˣ →* ℂˣ` via prime-power Sylow decomposition of
`μ_{p'}(Fq̄)`, defines the Green–Brauer character `brauerChar Fq N : GL (Fin N) Fq → ℂ`, and
proves its class-function, power, Frobenius-power equivariance, diagonal-torus, block-sum,
and stabilization identities.
-/

public noncomputable section

open Matrix Module Polynomial TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom

/-! ### 1. Faithful Prime-Power Brauer Lift Homomorphism `(AlgebraicClosure Fq)ˣ →* ℂˣ` -/

section BrauerLiftHom

private lemma ringChar_prime_of_finiteField (Fq : Type*) [Field Fq] [Finite Fq] :
    (ringChar Fq).Prime :=
  CharP.char_is_prime Fq (ringChar Fq)

private lemma charP_algebraicClosure (Fq : Type*) [Field Fq] :
    CharP (AlgebraicClosure Fq) (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq (AlgebraicClosure Fq)).injective (ringChar Fq)

private lemma orderOf_pos_algClosure_unit (Fq : Type*) [Field Fq] [Finite Fq]
    (x : (AlgebraicClosure Fq)ˣ) : 0 < orderOf x := by
  have halg : IsIntegral Fq (x : AlgebraicClosure Fq) :=
    ((AlgebraicClosure.isAlgebraic Fq).isAlgebraic (x : AlgebraicClosure Fq)).isIntegral
  let S := Algebra.adjoin Fq ({(x : AlgebraicClosure Fq)} : Set (AlgebraicClosure Fq))
  have _ : Module.Finite Fq S := Algebra.finite_adjoin_simple_of_isIntegral halg
  have _ : Finite S := Module.finite_of_finite Fq
  have hxS : (x : AlgebraicClosure Fq) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hfin : IsOfFinOrder (⟨(x : AlgebraicClosure Fq), hxS⟩ : S) := by
    let f : ℕ → S := fun n ↦ ⟨(x : AlgebraicClosure Fq) ^ n, pow_mem hxS n⟩
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hpow : (x : AlgebraicClosure Fq) ^ (j - i) = 1 := by
      have hval : (x : AlgebraicClosure Fq) ^ i = (x : AlgebraicClosure Fq) ^ j :=
        congrArg Subtype.val hEq
      have hmul : (x : AlgebraicClosure Fq) ^ i * (x : AlgebraicClosure Fq) ^ (j - i) =
          (x : AlgebraicClosure Fq) ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hval]
      exact mul_left_cancel₀ (pow_ne_zero i (Units.ne_zero x)) hmul
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨j - i, Nat.sub_pos_of_lt hlt, Subtype.ext (by simpa using hpow)⟩
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hxk : x ^ k = 1 := Units.ext (by simpa using congrArg Subtype.val hk)
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hkpos, hxk⟩)

private lemma not_ringChar_dvd_orderOf_algClosure_unit (Fq : Type*) [Field Fq] [Finite Fq]
    (x : (AlgebraicClosure Fq)ˣ) : ¬ ringChar Fq ∣ orderOf x := by
  have hp : (ringChar Fq).Prime := ringChar_prime_of_finiteField Fq
  have _ : CharP (AlgebraicClosure Fq) (ringChar Fq) := charP_algebraicClosure Fq
  intro hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hordpos : 0 < orderOf x := orderOf_pos_algClosure_unit Fq x
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm; omega
  have hlt : m < orderOf x := by
    rw [hm]; exact lt_mul_of_one_lt_left hmpos hp.one_lt
  have hpow : ((x ^ m : (AlgebraicClosure Fq)ˣ) : AlgebraicClosure Fq) ^ ringChar Fq = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one, Units.val_one]
  have hsub : (((x ^ m : (AlgebraicClosure Fq)ˣ) : AlgebraicClosure Fq) - 1) ^ ringChar Fq = 0 := by
    have _ : Fact (ringChar Fq).Prime := ⟨hp⟩
    rw [sub_pow_char, hpow, one_pow, sub_self]
  have heq1 : x ^ m = 1 := Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
  exact (not_lt_of_ge (orderOf_le_of_pow_eq_one hmpos heq1)) hlt

private lemma exists_orderOf_eq_prime_algClosure (Fq : Type*) [Field Fq] [Finite Fq]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq) :
    ∃ g : (AlgebraicClosure Fq)ˣ, orderOf g = ℓ := by
  classical
  have _ : CharP (AlgebraicClosure Fq) (ringChar Fq) := charP_algebraicClosure Fq
  have hℓ0 : (ℓ : AlgebraicClosure Fq) ≠ 0 := by
    intro h0
    have hd : ringChar Fq ∣ ℓ := (CharP.cast_eq_zero_iff _ (ringChar Fq) ℓ).mp h0
    exact hne (((Nat.dvd_prime hℓ).mp hd).resolve_left
      (ringChar_prime_of_finiteField Fq).ne_one).symm
  let P : Polynomial (AlgebraicClosure Fq) := X ^ ℓ - 1
  have hPsep : P.Separable := by
    simpa [P] using Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure Fq) hℓ0 one_ne_zero
  have hPsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = ℓ := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hPsplit,
      show P = X ^ ℓ - C 1 by simp [P], Polynomial.natDegree_X_pow_sub_C]
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hPsep
  have hex : ∃ a ∈ P.roots, a ≠ 1 := by
    by_contra hall; push Not at hall
    have hle : P.roots.card ≤ 1 := by
      rw [← Multiset.toFinset_card_of_nodup hnodup]
      exact (Finset.card_le_card fun a ha ↦ Finset.mem_singleton.mpr
        (hall a (Multiset.mem_toFinset.mp ha))).trans (by simp)
    have := hℓ.two_le; omega
  obtain ⟨a, ha, ha1⟩ := hex
  have haroot : a ^ ℓ = 1 := by
    have hP0 : P ≠ 0 := by
      rw [show P = X ^ ℓ - C 1 by simp [P]]
      exact (Polynomial.monic_X_pow_sub_C 1 hℓ.ne_zero).ne_zero
    have h0 := (Polynomial.mem_roots hP0).mp ha
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] at h0
    exact h0
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hℓ.ne_zero] at haroot; exact zero_ne_one haroot
  let g : (AlgebraicClosure Fq)ˣ := Units.mk0 a ha0
  have hgpow : g ^ ℓ = 1 := Units.ext (by simpa [g] using haroot)
  have hgne : g ≠ 1 := fun h ↦ ha1 (congrArg Units.val h)
  have hdvd : orderOf g ∣ ℓ := orderOf_dvd_of_pow_eq_one hgpow
  refine ⟨g, ((Nat.dvd_prime hℓ).mp hdvd).resolve_left ?_⟩
  intro h1
  exact hgne (orderOf_eq_one_iff.mp h1)

private lemma exists_pow_eq_orderOf_mul (Fq : Type*) [Field Fq]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {e : ℕ} (he : 1 ≤ e) {g : (AlgebraicClosure Fq)ˣ}
    (hg : orderOf g = ℓ ^ e) :
    ∃ g' : (AlgebraicClosure Fq)ˣ, g' ^ ℓ = g ∧ orderOf g' = ℓ ^ (e + 1) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (g : AlgebraicClosure Fq) hℓ.pos
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hℓ.ne_zero] at ha; exact Units.ne_zero g ha.symm
  let g' : (AlgebraicClosure Fq)ˣ := Units.mk0 a ha0
  have hg'pow : g' ^ ℓ = g := Units.ext (by simpa [g'] using ha)
  refine ⟨g', hg'pow, ?_⟩
  have h1 : g' ^ ℓ ^ (e + 1) = 1 := by
    rw [pow_succ', pow_mul, hg'pow, ← hg, pow_orderOf_eq_one]
  have hdvd : orderOf g' ∣ ℓ ^ (e + 1) := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  by_cases hke : k ≤ e
  · exfalso
    have hpowe : g' ^ ℓ ^ e = 1 := by
      have hdiv : orderOf g' ∣ ℓ ^ e := hk ▸ pow_dvd_pow ℓ hke
      exact orderOf_dvd_iff_pow_eq_one.mp hdiv
    have hsub : ℓ ^ e = ℓ * ℓ ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
    have hg1 : g ^ ℓ ^ (e - 1) = 1 := by
      rw [← hg'pow, ← pow_mul, ← hsub, hpowe]
    have hle : ℓ ^ e ≤ ℓ ^ (e - 1) := by
      rw [← hg]; exact orderOf_le_of_pow_eq_one (pow_pos hℓ.pos _) hg1
    have hlt : ℓ ^ (e - 1) < ℓ ^ e := Nat.pow_lt_pow_right hℓ.one_lt (by omega)
    omega
  · have hkeq : k = e + 1 := by omega
    rw [hk, hkeq]

private def primRootTower (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq) :
    ∀ e : ℕ, { g : (AlgebraicClosure Fq)ˣ // orderOf g = ℓ ^ (e + 1) }
  | 0 => ⟨(exists_orderOf_eq_prime_algClosure Fq hℓ hne).choose,
      by rw [pow_one]; exact (exists_orderOf_eq_prime_algClosure Fq hℓ hne).choose_spec⟩
  | e + 1 =>
    let prev := primRootTower Fq ℓ hℓ hne e
    let h := exists_pow_eq_orderOf_mul Fq hℓ (Nat.succ_pos e) prev.2
    ⟨h.choose, h.choose_spec.2⟩

private lemma primRootTower_pow (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq) (e : ℕ) :
    (primRootTower Fq ℓ hℓ hne (e + 1)).1 ^ ℓ = (primRootTower Fq ℓ hℓ hne e).1 :=
  (exists_pow_eq_orderOf_mul Fq hℓ (Nat.succ_pos e)
    (primRootTower Fq ℓ hℓ hne e).2).choose_spec.1

private lemma primRootTower_pow_diff (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    (primRootTower Fq ℓ hℓ hne e₂).1 ^ ℓ ^ (e₂ - e₁) = (primRootTower Fq ℓ hℓ hne e₁).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (primRootTower Fq ℓ hℓ hne (e₁ + (d + 1))).1 ^ ℓ =
        (primRootTower Fq ℓ hℓ hne (e₁ + d)).1 := primRootTower_pow Fq ℓ hℓ hne (e₁ + d)
    set g := (primRootTower Fq ℓ hℓ hne (e₁ + (d + 1))).1
    change g ^ ℓ ^ (d + 1) = (primRootTower Fq ℓ hℓ hne e₁).1
    rw [pow_succ', pow_mul, hstep, ih (Nat.le_add_right e₁ d)]

private lemma exists_pow_primRootTower (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq) (e : ℕ)
    {x : (AlgebraicClosure Fq)ˣ} (hx : x ^ ℓ ^ (e + 1) = 1) :
    ∃ k : ℕ, (primRootTower Fq ℓ hℓ hne e).1 ^ k = x := by
  classical
  set g := (primRootTower Fq ℓ hℓ hne e).1
  have hgord : orderOf g = ℓ ^ (e + 1) := (primRootTower Fq ℓ hℓ hne e).2
  let P : Polynomial (AlgebraicClosure Fq) := X ^ (ℓ ^ (e + 1)) - C 1
  have hP0 : P ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero _ hℓ.ne_zero)).ne_zero
  let S : Finset (AlgebraicClosure Fq) :=
    (Finset.range (ℓ ^ (e + 1))).image fun k ↦ ((g ^ k : (AlgebraicClosure Fq)ˣ) :
      AlgebraicClosure Fq)
  have hinj : Set.InjOn (fun k : ℕ ↦ ((g ^ k : (AlgebraicClosure Fq)ˣ) : AlgebraicClosure Fq))
      (Finset.range (ℓ ^ (e + 1)) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hEq : g ^ a = g ^ b := Units.ext hab
    have hmod := pow_eq_pow_iff_modEq.mp hEq
    rw [hgord] at hmod
    exact (Nat.mod_eq_of_lt ha).symm.trans (Eq.trans hmod (Nat.mod_eq_of_lt hb))
  have hScard : S.card = ℓ ^ (e + 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, ← hgord,
      pow_orderOf_eq_one, one_pow, Units.val_one]
  have hRle : P.roots.toFinset.card ≤ ℓ ^ (e + 1) :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans (by rw [Polynomial.natDegree_X_pow_sub_C]))
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hxmem : (x : AlgebraicClosure Fq) ∈ S := by
    rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero, ← Units.val_pow_eq_pow_val, hx, Units.val_one]
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxmem
  exact ⟨k, Units.ext hk⟩

private def cplxRootUnit (m : ℕ) (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * k / m)) (Complex.exp_ne_zero _)

private lemma cplxRootUnit_norm (m k : ℕ) : ‖(cplxRootUnit m k : ℂ)‖ = 1 := by
  change ‖Complex.exp (2 * Real.pi * Complex.I * k / m)‖ = 1
  have hEq : (2 * (Real.pi : ℂ) * Complex.I * k / m) =
      (((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hEq, Complex.norm_exp_ofReal_mul_I]

private lemma cplxRootUnit_mul (m a b : ℕ) :
    cplxRootUnit m (a + b) = cplxRootUnit m a * cplxRootUnit m b := by
  apply Units.ext
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma cplxRootUnit_eq_one_iff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    cplxRootUnit m k = 1 ↔ m ∣ k := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Units.ext_iff]
  change Complex.exp (2 * Real.pi * Complex.I * k / m) = 1 ↔ m ∣ k
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hEq : ((k : ℝ) / m : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have : (2 * (Real.pi : ℂ) * Complex.I * k / m) =
          ((k : ℝ) / m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [← this, hn]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv : ((k : ℝ) / m : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi hEq
    have hreal : (k : ℝ) / m = (n : ℝ) := by exact_mod_cast hdiv
    have hmul : (k : ℝ) = (n : ℝ) * m := (div_eq_iff hm0).mp hreal
    have hnn : 0 ≤ n := by
      by_contra hlt; push Not at hlt
      have h1 : (n : ℝ) * m < 0 :=
        mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) (Nat.cast_pos.mpr hm)
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    lift n to ℕ using hnn
    refine ⟨n, ?_⟩
    have hk' : (k : ℝ) = ((m * n : ℕ) : ℝ) := by
      push_cast; rw [mul_comm (m : ℝ)]; exact hmul
    exact Nat.cast_injective hk'
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast; field_simp [hmC]

private lemma cplxRootUnit_scale {m d : ℕ} (hd : 0 < d) (k : ℕ) :
    cplxRootUnit (m * d) (k * d) = cplxRootUnit m k := by
  apply Units.ext
  change Complex.exp _ = Complex.exp _
  congr 1
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  rw [← mul_assoc (2 * (Real.pi : ℂ) * Complex.I) (k : ℂ) (d : ℂ),
    mul_div_mul_right _ _ hdC]

private lemma cplxRootUnit_congr_modEq {m : ℕ} (hm : 0 < m) {a b : ℕ} (h : a ≡ b [MOD m]) :
    cplxRootUnit m a = cplxRootUnit m b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  have hdvd : m ∣ b - a := (Nat.modEq_iff_dvd' hab).mp h
  have h1 : cplxRootUnit m (b - a) = 1 := (cplxRootUnit_eq_one_iff hm (b - a)).mpr hdvd
  rw [← Nat.add_sub_of_le hab, cplxRootUnit_mul, h1, mul_one]

private def primePartLiftVal (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq)
    (x : (AlgebraicClosure Fq)ˣ) (e : ℕ) (hx : x ^ ℓ ^ (e + 1) = 1) : ℂˣ :=
  cplxRootUnit (ℓ ^ (e + 1)) (exists_pow_primRootTower Fq ℓ hℓ hne e hx).choose

private lemma primePartLiftVal_eq (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq)
    {x : (AlgebraicClosure Fq)ˣ} {e : ℕ} (hx : x ^ ℓ ^ (e + 1) = 1)
    {k : ℕ} (hk : (primRootTower Fq ℓ hℓ hne e).1 ^ k = x) :
    primePartLiftVal Fq ℓ hℓ hne x e hx = cplxRootUnit (ℓ ^ (e + 1)) k := by
  unfold primePartLiftVal
  set c := (exists_pow_primRootTower Fq ℓ hℓ hne e hx).choose
  have hk0 : (primRootTower Fq ℓ hℓ hne e).1 ^ c = x :=
    (exists_pow_primRootTower Fq ℓ hℓ hne e hx).choose_spec
  have hmod : c ≡ k [MOD ℓ ^ (e + 1)] := by
    rw [← (primRootTower Fq ℓ hℓ hne e).2]
    exact pow_eq_pow_iff_modEq.mp (hk0.trans hk.symm)
  exact cplxRootUnit_congr_modEq (pow_pos hℓ.pos _) hmod

private lemma primePartLiftVal_indep (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar Fq)
    {x : (AlgebraicClosure Fq)ˣ} {e₁ e₂ : ℕ}
    (hx₁ : x ^ ℓ ^ (e₁ + 1) = 1) (hx₂ : x ^ ℓ ^ (e₂ + 1) = 1) :
    primePartLiftVal Fq ℓ hℓ hne x e₁ hx₁ = primePartLiftVal Fq ℓ hℓ hne x e₂ hx₂ := by
  wlog hle : e₁ ≤ e₂ generalizing e₁ e₂
  · exact (this hx₂ hx₁ (le_of_not_ge hle)).symm
  obtain ⟨k, hk⟩ := exists_pow_primRootTower Fq ℓ hℓ hne e₁ hx₁
  have hk2 : (primRootTower Fq ℓ hℓ hne e₂).1 ^ (k * ℓ ^ (e₂ - e₁)) = x := by
    rw [mul_comm, pow_mul, primRootTower_pow_diff Fq ℓ hℓ hne hle, hk]
  rw [primePartLiftVal_eq Fq ℓ hℓ hne hx₁ hk, primePartLiftVal_eq Fq ℓ hℓ hne hx₂ hk2]
  have hpow : ℓ ^ (e₂ + 1) = ℓ ^ (e₁ + 1) * ℓ ^ (e₂ - e₁) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, cplxRootUnit_scale (pow_pos hℓ.pos _)]

private lemma pPart_mul_commGroup {G : Type*} [CommGroup G] (ℓ : ℕ) {x y : G}
    (hx : orderOf x ≠ 0) (hy : orderOf y ≠ 0) :
    pPart ℓ (x * y) = pPart ℓ x * pPart ℓ y := by
  by_cases hℓ : ℓ.Prime
  · have hfx : ¬ ℓ ∣ orderOf (pFreePart ℓ x) := not_dvd_orderOf_pFreePart hℓ hx
    have hfy : ¬ ℓ ∣ orderOf (pFreePart ℓ y) := not_dvd_orderOf_pFreePart hℓ hy
    have hfxy : ¬ ℓ ∣ orderOf (pFreePart ℓ x * pFreePart ℓ y) := fun h ↦ by
      have hd := h.trans (Commute.orderOf_mul_dvd_mul_orderOf (Commute.all _ _))
      rcases hℓ.dvd_mul.mp hd with h1 | h2
      · exact hfx h1
      · exact hfy h2
    have hpx : orderOf (pPart ℓ x) = ℓ ^ (orderOf x).factorization ℓ := orderOf_pPart ℓ x
    have hpy : orderOf (pPart ℓ y) = ℓ ^ (orderOf y).factorization ℓ := orderOf_pPart ℓ y
    have hpxy_dvd : orderOf (pPart ℓ x * pPart ℓ y) ∣
        ℓ ^ ((orderOf x).factorization ℓ + (orderOf y).factorization ℓ) := by
      rw [pow_add, ← hpx, ← hpy]
      exact Commute.orderOf_mul_dvd_mul_orderOf (Commute.all _ _)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hpxy_dvd
    have hfac : (pFreePart ℓ x * pFreePart ℓ y) * (pPart ℓ x * pPart ℓ y) = x * y := by
      calc (pFreePart ℓ x * pFreePart ℓ y) * (pPart ℓ x * pPart ℓ y)
          = (pFreePart ℓ x * pPart ℓ x) * (pFreePart ℓ y * pPart ℓ y) := by ac_rfl
        _ = x * y := by rw [pFreePart_mul_pPart, pFreePart_mul_pPart]
    exact (eq_pPart hℓ (Commute.all _ _) hfac hfxy hk).symm
  · simp [pPart_of_not_prime hℓ]

private lemma prod_pPart_eq_self {G : Type*} [CommGroup G] {x : G} (hx : orderOf x ≠ 0) :
    ∏ ℓ ∈ (orderOf x).primeFactors, pPart ℓ x = x := by
  obtain ⟨n, hn⟩ : ∃ n, (orderOf x).primeFactors.card = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    have hempty : (orderOf x).primeFactors = ∅ := Finset.card_eq_zero.mp hn
    have hord1 : orderOf x = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ (orderOf x).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hx⟩
      rw [hempty] at hmem; exact Finset.notMem_empty p hmem
    rw [hempty, Finset.prod_empty, (orderOf_eq_one_iff.mp hord1).symm]
  | succ n ih =>
    obtain ⟨p, hp⟩ : (orderOf x).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hx' : orderOf (pFreePart p x) ≠ 0 := by
      rw [orderOf_pFreePart]; exact (Nat.ordCompl_pos p hx).ne'
    have hpf : (orderOf (pFreePart p x)).primeFactors = (orderOf x).primeFactors.erase p := by
      ext q
      rw [Nat.mem_primeFactors, Finset.mem_erase, Nat.mem_primeFactors, orderOf_pFreePart]
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        have hqp : q ≠ p := fun heq ↦
          Nat.not_dvd_ordCompl hpPrime hx (heq ▸ hqdvd)
        exact ⟨hqp, hq, hqdvd.trans (Nat.ordCompl_dvd _ _), hx⟩
      · rintro ⟨hqp, hq, hqdvd, _⟩
        refine ⟨hq, ?_, (Nat.ordCompl_pos p hx).ne'⟩
        have hcop : Nat.Coprime q (ordProj[p] (orderOf x)) :=
          ((Nat.coprime_primes hq hpPrime).mpr hqp).pow_right _
        rw [← Nat.ordProj_mul_ordCompl_eq_self (orderOf x) p] at hqdvd
        exact hcop.dvd_of_dvd_mul_left hqdvd
    have hcard : (orderOf (pFreePart p x)).primeFactors.card = n := by
      rw [hpf, Finset.card_erase_of_mem hp, hn]; omega
    have hih := ih hx' hcard
    rw [← Finset.mul_prod_erase _ _ hp]
    have hcongr : ∏ ℓ ∈ (orderOf x).primeFactors.erase p, pPart ℓ x =
        ∏ ℓ ∈ (orderOf (pFreePart p x)).primeFactors, pPart ℓ (pFreePart p x) := by
      rw [hpf]
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓp : ℓ ≠ p := (Finset.mem_erase.mp hℓ).1
      have hℓPrime : ℓ.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hℓ)
      have hx_eq : x = pFreePart p x * pPart p x := (pFreePart_mul_pPart p x).symm
      have hpPart_ord : orderOf (pPart p x) ≠ 0 := by
        rw [orderOf_pPart]; exact pow_ne_zero _ hpPrime.ne_zero
      have hℓ_not_dvd : ¬ ℓ ∣ orderOf (pPart p x) := by
        rw [orderOf_pPart]
        intro hd
        exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓPrime hpPrime).mp (hℓPrime.dvd_of_dvd_pow hd))
      have hkill : pPart ℓ (pPart p x) = 1 :=
        (pPart_eq_one_iff ℓ (pPart p x)).mpr (Or.inr (Or.inl hℓ_not_dvd))
      conv_lhs => rw [hx_eq]
      rw [pPart_mul_commGroup ℓ hx' hpPart_ord, hkill, mul_one]
    rw [hcongr, hih, mul_comm, pFreePart_mul_pPart]

private def brauerLiftPrimeFactor (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (x : (AlgebraicClosure Fq)ˣ) : ℂˣ :=
  if h : ℓ.Prime ∧ ℓ ≠ ringChar Fq then
    primePartLiftVal Fq ℓ h.1 h.2 (pPart ℓ x) ((orderOf x).factorization ℓ) (by
      have hord : orderOf (pPart ℓ x) = ℓ ^ (orderOf x).factorization ℓ := orderOf_pPart ℓ x
      rw [pow_succ, pow_mul, ← hord, pow_orderOf_eq_one, one_pow])
  else 1

private lemma brauerLiftPrimeFactor_eq_one_of_not_dvd (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) {x : (AlgebraicClosure Fq)ˣ} (hnd : ¬ ℓ ∣ orderOf x) :
    brauerLiftPrimeFactor Fq ℓ x = 1 := by
  have hp1 : pPart ℓ x = 1 := (pPart_eq_one_iff ℓ x).mpr (Or.inr (Or.inl hnd))
  unfold brauerLiftPrimeFactor
  split_ifs with h
  · have hpow : (primRootTower Fq ℓ h.1 h.2 ((orderOf x).factorization ℓ)).1 ^ 0 = pPart ℓ x := by
      simp [hp1]
    rw [primePartLiftVal_eq Fq ℓ h.1 h.2 _ hpow]
    exact (cplxRootUnit_eq_one_iff (pow_pos h.1.pos _) 0).mpr (dvd_zero _)
  · rfl

private lemma brauerLiftPrimeFactor_mul (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (x y : (AlgebraicClosure Fq)ˣ) :
    brauerLiftPrimeFactor Fq ℓ (x * y) =
      brauerLiftPrimeFactor Fq ℓ x * brauerLiftPrimeFactor Fq ℓ y := by
  unfold brauerLiftPrimeFactor
  split_ifs with h
  · have hx0 := (orderOf_pos_algClosure_unit Fq x).ne'
    have hy0 := (orderOf_pos_algClosure_unit Fq y).ne'
    let e := max ((orderOf x).factorization ℓ)
      (max ((orderOf y).factorization ℓ) ((orderOf (x * y)).factorization ℓ))
    have hpx : (pPart ℓ x) ^ ℓ ^ (e + 1) = 1 := by
      have hd : orderOf (pPart ℓ x) ∣ ℓ ^ (e + 1) := by
        rw [orderOf_pPart]
        exact pow_dvd_pow ℓ (Nat.le_succ_of_le (le_max_left _ _))
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    have hpy : (pPart ℓ y) ^ ℓ ^ (e + 1) = 1 := by
      have hd : orderOf (pPart ℓ y) ∣ ℓ ^ (e + 1) := by
        rw [orderOf_pPart]
        exact pow_dvd_pow ℓ (Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _)))
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    have hpxy : (pPart ℓ (x * y)) ^ ℓ ^ (e + 1) = 1 := by
      have hd : orderOf (pPart ℓ (x * y)) ∣ ℓ ^ (e + 1) := by
        rw [orderOf_pPart]
        exact pow_dvd_pow ℓ (Nat.le_succ_of_le ((le_max_right _ _).trans (le_max_right _ _)))
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    rw [primePartLiftVal_indep Fq ℓ h.1 h.2 _ hpxy,
      primePartLiftVal_indep Fq ℓ h.1 h.2 _ hpx,
      primePartLiftVal_indep Fq ℓ h.1 h.2 _ hpy]
    obtain ⟨kx, hkx⟩ := exists_pow_primRootTower Fq ℓ h.1 h.2 e hpx
    obtain ⟨ky, hky⟩ := exists_pow_primRootTower Fq ℓ h.1 h.2 e hpy
    have hkxy : (primRootTower Fq ℓ h.1 h.2 e).1 ^ (kx + ky) = pPart ℓ (x * y) := by
      rw [pow_add, hkx, hky, ← pPart_mul_commGroup ℓ hx0 hy0]
    rw [primePartLiftVal_eq Fq ℓ h.1 h.2 hpxy hkxy,
      primePartLiftVal_eq Fq ℓ h.1 h.2 hpx hkx,
      primePartLiftVal_eq Fq ℓ h.1 h.2 hpy hky,
      cplxRootUnit_mul]
  · simp

private lemma brauerLiftPrimeFactor_pow_ordProj (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) (x : (AlgebraicClosure Fq)ˣ) :
    brauerLiftPrimeFactor Fq ℓ x ^ ordProj[ℓ] (orderOf x) = 1 := by
  unfold brauerLiftPrimeFactor
  split_ifs with h
  · set e := (orderOf x).factorization ℓ
    have hpow1 : (pPart ℓ x) ^ ℓ ^ (e + 1) = 1 := by
      rw [pow_succ, pow_mul, ← orderOf_pPart ℓ x, pow_orderOf_eq_one, one_pow]
    obtain ⟨k, hk⟩ := exists_pow_primRootTower Fq ℓ h.1 h.2 e hpow1
    rw [primePartLiftVal_eq Fq ℓ h.1 h.2 hpow1 hk]
    have hkp : (primRootTower Fq ℓ h.1 h.2 e).1 ^ (k * ℓ ^ e) = 1 := by
      rw [pow_mul, hk, ← orderOf_pPart ℓ x, pow_orderOf_eq_one]
    have hdvd : ℓ ^ (e + 1) ∣ k * ℓ ^ e := by
      rw [← (primRootTower Fq ℓ h.1 h.2 e).2]; exact orderOf_dvd_of_pow_eq_one hkp
    have hpow_eq : cplxRootUnit (ℓ ^ (e + 1)) k ^ (ℓ ^ e) =
        cplxRootUnit (ℓ ^ (e + 1)) (k * ℓ ^ e) := by
      clear hdvd hkp
      induction ℓ ^ e with
      | zero =>
        rw [pow_zero, mul_zero]
        exact ((cplxRootUnit_eq_one_iff (pow_pos h.1.pos _) 0).mpr (dvd_zero _)).symm
      | succ n ih =>
        rw [pow_succ, ih, mul_add, mul_one, cplxRootUnit_mul]
    rw [hpow_eq]
    exact (cplxRootUnit_eq_one_iff (pow_pos h.1.pos _) _).mpr hdvd
  · simp

/-- **Faithful Multiplicative Brauer Lift Homomorphism** `(AlgebraicClosure Fq)ˣ →* ℂˣ`,
constructed canonically on each `ℓ`-primary component (`ℓ ≠ char Fq`)
(`\label{def:sct-bcl-hom}`). -/
def brauerLiftHom (Fq : Type*) [Field Fq] [Finite Fq] : (AlgebraicClosure Fq)ˣ →* ℂˣ where
  toFun x := ∏ ℓ ∈ (orderOf x).primeFactors, brauerLiftPrimeFactor Fq ℓ x
  map_one' := by simp
  map_mul' x y := by
    let S := (orderOf (x * y)).primeFactors ∪ ((orderOf x).primeFactors ∪ (orderOf y).primeFactors)
    have hsub (z : (AlgebraicClosure Fq)ˣ) (hz : (orderOf z).primeFactors ⊆ S) :
        ∏ ℓ ∈ (orderOf z).primeFactors, brauerLiftPrimeFactor Fq ℓ z =
          ∏ ℓ ∈ S, brauerLiftPrimeFactor Fq ℓ z := by
      refine Finset.prod_subset hz fun ℓ _ hnot ↦ ?_
      by_cases hℓp : ℓ.Prime
      · exact brauerLiftPrimeFactor_eq_one_of_not_dvd Fq ℓ fun hd ↦
          hnot (Nat.mem_primeFactors.mpr ⟨hℓp, hd, (orderOf_pos_algClosure_unit Fq z).ne'⟩)
      · unfold brauerLiftPrimeFactor; simp [hℓp]
    rw [hsub (x * y) Finset.subset_union_left,
      hsub x (Finset.subset_union_left.trans Finset.subset_union_right),
      hsub y (Finset.subset_union_right.trans Finset.subset_union_right),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦ brauerLiftPrimeFactor_mul Fq ℓ x y

/-- Every value of `brauerLiftHom` lies on the unit circle (`\label{thm:sct-bcl-hom}`). -/
theorem norm_brauerLiftHom (Fq : Type*) [Field Fq] [Finite Fq] (x : (AlgebraicClosure Fq)ˣ) :
    ‖(brauerLiftHom Fq x : ℂ)‖ = 1 := by
  change ‖(Units.coeHom ℂ) (∏ ℓ ∈ (orderOf x).primeFactors, brauerLiftPrimeFactor Fq ℓ x)‖ = 1
  rw [map_prod, norm_prod]
  refine Finset.prod_eq_one fun ℓ _ ↦ ?_
  unfold brauerLiftPrimeFactor
  split_ifs with h
  · exact cplxRootUnit_norm _ _
  · simp

/-- `brauerLiftHom Fq` is injective (`\label{thm:sct-bcl-hom}`). -/
theorem brauerLiftHom_injective (Fq : Type*) [Field Fq] [Finite Fq] :
    Function.Injective (brauerLiftHom Fq) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hx0 : orderOf x ≠ 0 := (orderOf_pos_algClosure_unit Fq x).ne'
  rw [← prod_pPart_eq_self hx0]
  refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
  have hℓPrime : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hℓne : ℓ ≠ ringChar Fq := fun heq ↦
    not_ringChar_dvd_orderOf_algClosure_unit Fq x (heq ▸ Nat.dvd_of_mem_primeFactors hℓ)
  have hkill_other : ∀ q ∈ (orderOf x).primeFactors, q ≠ ℓ →
      brauerLiftPrimeFactor Fq q x ^ ordCompl[ℓ] (orderOf x) = 1 := by
    intro q hq hqne
    have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : ordProj[q] (orderOf x) ∣ ordCompl[ℓ] (orderOf x) := by
      have hcop : Nat.Coprime (ordProj[q] (orderOf x)) (ordProj[ℓ] (orderOf x)) :=
        ((Nat.coprime_primes hqPrime hℓPrime).mpr hqne).pow _ _
      have h1 : ordProj[q] (orderOf x) ∣ ordProj[ℓ] (orderOf x) * ordCompl[ℓ] (orderOf x) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact Nat.ordProj_dvd _ _
      exact hcop.dvd_of_dvd_mul_left h1
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, pow_mul, brauerLiftPrimeFactor_pow_ordProj, one_pow]
  have hpow1 : brauerLiftPrimeFactor Fq ℓ x ^ ordCompl[ℓ] (orderOf x) = 1 := by
    have h := congrArg (fun u : ℂˣ ↦ u ^ ordCompl[ℓ] (orderOf x)) hx
    rw [one_pow] at h
    change (∏ q ∈ (orderOf x).primeFactors, brauerLiftPrimeFactor Fq q x) ^
        ordCompl[ℓ] (orderOf x) = 1 at h
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hℓ,
      Finset.prod_eq_one (fun q hq ↦ hkill_other q (Finset.mem_of_mem_erase hq)
        (Finset.ne_of_mem_erase hq)), mul_one] at h
    exact h
  have hpow2 : brauerLiftPrimeFactor Fq ℓ x ^ ordProj[ℓ] (orderOf x) = 1 :=
    brauerLiftPrimeFactor_pow_ordProj Fq ℓ x
  have hcop : Nat.Coprime (ordProj[ℓ] (orderOf x)) (ordCompl[ℓ] (orderOf x)) :=
    (Nat.coprime_ordCompl hℓPrime hx0).pow_left _
  have hfac1 : brauerLiftPrimeFactor Fq ℓ x = 1 := by
    have hd1 : orderOf (brauerLiftPrimeFactor Fq ℓ x) ∣ ordProj[ℓ] (orderOf x) :=
      orderOf_dvd_of_pow_eq_one hpow2
    have hd2 : orderOf (brauerLiftPrimeFactor Fq ℓ x) ∣ ordCompl[ℓ] (orderOf x) :=
      orderOf_dvd_of_pow_eq_one hpow1
    have h1 : orderOf (brauerLiftPrimeFactor Fq ℓ x) = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact orderOf_eq_one_iff.mp h1
  unfold brauerLiftPrimeFactor at hfac1
  rw [dite_eq_left ⟨hℓPrime, hℓne⟩] at hfac1
  set e := (orderOf x).factorization ℓ
  have hpx : (pPart ℓ x) ^ ℓ ^ (e + 1) = 1 := by
    rw [pow_succ, pow_mul, ← orderOf_pPart ℓ x, pow_orderOf_eq_one, one_pow]
  obtain ⟨k, hk⟩ := exists_pow_primRootTower Fq ℓ hℓPrime hℓne e hpx
  rw [primePartLiftVal_eq Fq ℓ hℓPrime hℓne hpx hk,
    cplxRootUnit_eq_one_iff (pow_pos hℓPrime.pos _)] at hfac1
  rw [← hk]
  exact orderOf_dvd_iff_pow_eq_one.mp ((primRootTower Fq ℓ hℓPrime hℓne e).2.symm ▸ hfac1)

/-- Zero-extended value of `brauerLiftHom Fq` on `AlgebraicClosure Fq`
(`\label{def:sct-bcl-hom}`). -/
def brauerLiftVal (Fq : Type*) [Field Fq] [Finite Fq] (x : AlgebraicClosure Fq) : ℂ :=
  let _ : Decidable (x = 0) := Classical.propDecidable _
  if hx : x = 0 then 0 else (brauerLiftHom Fq (Units.mk0 x hx) : ℂ)

@[simp] theorem brauerLiftVal_zero (Fq : Type*) [Field Fq] [Finite Fq] :
    brauerLiftVal Fq 0 = 0 := by simp [brauerLiftVal]

@[simp] theorem brauerLiftVal_unit (Fq : Type*) [Field Fq] [Finite Fq]
    (u : (AlgebraicClosure Fq)ˣ) :
    brauerLiftVal Fq (u : AlgebraicClosure Fq) = (brauerLiftHom Fq u : ℂ) := by
  simp [brauerLiftVal, Units.ne_zero]

@[simp] theorem brauerLiftVal_one (Fq : Type*) [Field Fq] [Finite Fq] :
    brauerLiftVal Fq 1 = 1 := by
  simpa using brauerLiftVal_unit Fq 1

theorem brauerLiftVal_mul (Fq : Type*) [Field Fq] [Finite Fq]
    (x y : AlgebraicClosure Fq) :
    brauerLiftVal Fq (x * y) = brauerLiftVal Fq x * brauerLiftVal Fq y := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
      simp [brauerLiftVal, hx, hy, hxy, hu]

theorem brauerLiftVal_pow (Fq : Type*) [Field Fq] [Finite Fq]
    (x : AlgebraicClosure Fq) (k : ℕ) :
    brauerLiftVal Fq (x ^ k) = (brauerLiftVal Fq x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, brauerLiftVal_mul, ih]

end BrauerLiftHom

/-! ### 2. Green–Brauer Character `brauerChar` and Structural Identities -/

section BrauerCharDef

/-- **Green–Brauer Character** of `GL (Fin N) Fq`: sum of `brauerLiftVal` over the characteristic
roots of `g` in `AlgebraicClosure Fq` (`\label{def:sct-bcl-char}`). -/
def brauerChar (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) (g : GL (Fin N) Fq) : ℂ :=
  (((g.val.map (algebraMap Fq (AlgebraicClosure Fq))).charpoly).roots.map
    (brauerLiftVal Fq)).sum

theorem brauerChar_eq_sum_roots (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) (g : GL (Fin N) Fq) :
    brauerChar Fq N g =
      (((g.val.map (algebraMap Fq (AlgebraicClosure Fq))).charpoly).roots.map
        (brauerLiftVal Fq)).sum := by
  unfold brauerChar; rfl

/-- `brauerChar Fq N` is a class function on `GL (Fin N) Fq` (`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_mem_classFunction (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    brauerChar Fq N ∈ TauCeti.ClassFunction ℂ (GL (Fin N) Fq) := by
  refine TauCeti.ClassFunction.mem_iff.mpr fun g c ↦ ?_
  unfold brauerChar
  congr 3
  set f := algebraMap Fq (AlgebraicClosure Fq)
  have h1 : ((c * g * c⁻¹ : GL (Fin N) Fq).val.map f) =
      (c.val.map f) * (g.val.map f) * (c⁻¹.val.map f) := by
    simp [Matrix.map_mul]
  rw [h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.map_mul]
  have hinv : (c⁻¹.val * c.val : Matrix (Fin N) (Fin N) Fq) = 1 := c.inv_val
  rw [hinv, Matrix.map_one f (map_zero f) (map_one f), Matrix.one_mul]

@[simp] theorem brauerChar_one (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    brauerChar Fq N 1 = (N : ℂ) := by
  unfold brauerChar
  set f := algebraMap Fq (AlgebraicClosure Fq)
  have h1 : ((1 : GL (Fin N) Fq).val.map f) =
      (1 : Matrix (Fin N) (Fin N) (AlgebraicClosure Fq)) :=
    Matrix.map_one f (map_zero f) (map_one f)
  rw [h1, Matrix.charpoly_one, Fintype.card_fin]
  have hroots :
      ((X - 1 : Polynomial (AlgebraicClosure Fq)) ^ N).roots = Multiset.replicate N 1 := by
    rw [Polynomial.roots_pow, show (X - 1 : Polynomial (AlgebraicClosure Fq)) = X - C 1 by simp,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  rw [hroots, Multiset.map_replicate, brauerLiftVal_one, Multiset.sum_replicate, nsmul_eq_mul,
    mul_one]

/-- Power formula `brauerChar (g^k) = ∑ (brauerLiftVal λ)^k` (`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_pow (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    (g : GL (Fin N) Fq) (k : ℕ) :
    brauerChar Fq N (g ^ k) =
      (((g.val.map (algebraMap Fq (AlgebraicClosure Fq))).charpoly).roots.map
        fun μ ↦ (brauerLiftVal Fq μ) ^ k).sum := by
  unfold brauerChar
  set A := g.val.map (algebraMap Fq (AlgebraicClosure Fq))
  have hAk : ((g ^ k : GL (Fin N) Fq).val.map (algebraMap Fq (AlgebraicClosure Fq))) = A ^ k := by
    rw [Units.val_pow_eq_pow_val, Matrix.map_pow]
  have hcp : (A ^ k).charpoly =
      ((A.charpoly.roots.map (· ^ k)).map fun a ↦ X - C a).prod := by
    rw [Multiset.map_map]
    simpa [Polynomial.aeval_X_pow] using
      Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly) (X ^ k)
  rw [hAk, hcp, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun μ _ ↦ brauerLiftVal_pow Fq μ k)

/-- Frobenius-power equivariance: for any `e : ℕ` and endomorphism `σ : Fq →+* Fq` acting as
`x ↦ x ^ (ringChar Fq ^ e)`, `brauerChar (GL.map σ g) = brauerChar (g ^ (ringChar Fq ^ e))`
(`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_map_iterateFrobenius (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    (e : ℕ) {σ : Fq →+* Fq} (hσ : ∀ x : Fq, σ x = x ^ (ringChar Fq ^ e))
    (g : GL (Fin N) Fq) :
    brauerChar Fq N (GeneralLinearGroup.map σ g) = brauerChar Fq N (g ^ (ringChar Fq ^ e)) := by
  have hp : (ringChar Fq).Prime := ringChar_prime_of_finiteField Fq
  have _ : CharP (AlgebraicClosure Fq) (ringChar Fq) := charP_algebraicClosure Fq
  have _ : ExpChar (AlgebraicClosure Fq) (ringChar Fq) := ExpChar.prime hp
  let F : AlgebraicClosure Fq →+* AlgebraicClosure Fq :=
    iterateFrobenius (AlgebraicClosure Fq) (ringChar Fq) e
  set f := algebraMap Fq (AlgebraicClosure Fq)
  set A := g.val.map f
  have hF_comm : ∀ x : Fq, f (σ x) = F (f x) := fun x ↦ by
    rw [hσ x, map_pow, iterateFrobenius_def]
  have hmat : ((GeneralLinearGroup.map σ g).val.map f) = A.map F := by
    ext i j
    simp only [GeneralLinearGroup.map_apply, Matrix.map_apply, A]
    exact hF_comm (g.val i j)
  have hcpA : A.charpoly = (A.charpoly.roots.map fun μ ↦ X - C μ).prod :=
    (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have hcpF : (A.map F).charpoly =
      ((A.charpoly.roots.map (· ^ (ringChar Fq ^ e))).map fun a ↦ X - C a).prod := by
    conv_lhs =>
      rw [Matrix.charpoly_map A F, hcpA, Polynomial.map_multiset_prod, Multiset.map_map]
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun μ _ ↦ ?_
    simp [F, iterateFrobenius_def]
  rw [brauerChar_pow, brauerChar, hmat, hcpF, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun μ _ ↦ brauerLiftVal_pow Fq μ _)

/-- On `Fq` itself, `brauerChar Fq N (g ^ Nat.card Fq) = brauerChar Fq N g`
(`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_pow_card (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) (g : GL (Fin N) Fq) :
    brauerChar Fq N (g ^ Nat.card Fq) = brauerChar Fq N g := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  obtain ⟨e, _, he⟩ := FiniteField.card Fq (ringChar Fq)
  have hcard : Nat.card Fq = ringChar Fq ^ e.val := by rw [Nat.card_eq_fintype_card, he]
  rw [hcard]
  have hid : ∀ x : Fq, RingHom.id Fq x = x ^ (ringChar Fq ^ e.val) := fun x ↦ by
    rw [RingHom.id_apply, ← he, FiniteField.pow_card]
  have h := brauerChar_map_iterateFrobenius Fq N e.val hid g
  simpa [GeneralLinearGroup.map_id] using h.symm

/-- Value of `brauerChar` on the diagonal torus `diagonalTorusHom Fq N u`
(`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_diagonalTorusHom (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    (u : Fin N → Fqˣ) :
    brauerChar Fq N (diagonalTorusHom Fq N u) =
      ∑ i : Fin N, (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom
        (u i)) : ℂ) := by
  unfold brauerChar
  set f := algebraMap Fq (AlgebraicClosure Fq)
  have hdiag : ((diagonalTorusHom Fq N u).val.map f) =
      Matrix.diagonal (fun i : Fin N ↦ f (u i : Fq)) := by
    ext i j
    rw [Matrix.map_apply, coe_diagonalTorusHom]
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.charpoly_diagonal]
  have hprod : (∏ i : Fin N, (X - C (f (u i : Fq)))).roots =
      Finset.univ.val.map (fun i : Fin N ↦ f (u i : Fq)) := by
    have hEq : (∏ i : Fin N, (X - C (f (u i : Fq)))) =
        ((Finset.univ.val.map (fun i : Fin N ↦ f (u i : Fq))).map fun μ ↦ X - C μ).prod := by
      rw [Multiset.map_map]; rfl
    rw [hEq, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hprod, Multiset.map_map]
  change ∑ i : Fin N, brauerLiftVal Fq (f (u i : Fq)) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : f (u i : Fq) = ((Units.map f.toMonoidHom (u i) : (AlgebraicClosure Fq)ˣ) :
      AlgebraicClosure Fq) := rfl
  rw [hval, brauerLiftVal_unit]

/-- Additivity of `brauerChar` under `blockDirectSumHom` (`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_blockDirectSumHom (Fq : Type*) [Field Fq] [Finite Fq] {m n : ℕ}
    (A : GL (Fin m) Fq) (B : GL (Fin n) Fq) :
    brauerChar Fq (m + n) (blockDirectSumHom Fq m n (A, B)) =
      brauerChar Fq m A + brauerChar Fq n B := by
  unfold brauerChar
  set f := algebraMap Fq (AlgebraicClosure Fq)
  have hblk : ((blockDirectSumHom Fq m n (A, B)).val.map f) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A.val.map f) 0 0 (B.val.map f)) := by
    have hbd : blockDirectSumHom Fq m n (A, B) =
        finSumFinEquiv.reindexGL Fq (TauCeti.fromBlocksGL (A, B)) := rfl
    rw [hbd]; ext i j
    simp only [Matrix.map_apply, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  have hcp : ((blockDirectSumHom Fq m n (A, B)).val.map f).charpoly =
      (A.val.map f).charpoly * (B.val.map f).charpoly := by
    rw [hblk, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
    (Matrix.charpoly_monic _).ne_zero), Multiset.map_add, Multiset.sum_add]

/-- Stabilization law `brauerChar (stabilizeGLHom Fq n g) = brauerChar g + 1`
(`\label{thm:sct-bcl-char}`). -/
theorem brauerChar_stabilizeGLHom (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ)
    (g : GL (Fin n) Fq) :
    brauerChar Fq (n + 1) (stabilizeGLHom Fq n g) = brauerChar Fq n g + 1 := by
  have h : stabilizeGLHom Fq n g = blockDirectSumHom Fq n 1 (g, 1) := rfl
  rw [h, brauerChar_blockDirectSumHom, brauerChar_one, Nat.cast_one]

end BrauerCharDef


end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
