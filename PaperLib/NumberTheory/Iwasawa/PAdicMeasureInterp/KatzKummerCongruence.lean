/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp.PadicMeasureMellin

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Mazur–Bernoulli Measures, `p`-Adic Mellin Transforms, and Kummer Congruences

Canonical textbook construction of the Mazur–Bernoulli regularized `p`-adic measure `μ_c` on `ℤ_p`,
sieved Euler-factor restriction `μ_c^*` to `ℤ_p^×`, generalized Bernoulli moments `B_{k, χ}`,
Teichmüller decomposition `ℤ_p^× ≅ μ_{p-1} × (1 + p ℤ_p)`, Iwasawa power-series Mellin transform
`L_p(s, χ) = ∫_{ℤ_p^×} ⟨x⟩^s χ(x) dμ(x) = F_{μ, χ}(u^s - 1)` interpolating generalized Bernoulli
values at negative integers, Clausen–von Staudt denominator-clearing criteria, exact classical
Kummer congruences `(1 - p^{k-1}) B_k / k ≡ (1 - p^{k'-1}) B_{k'} / k' (mod p^n)`, closed
`0`-binder realizations at `p = 5, 7`, and sharp counterexamples. Proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, 1997, Ch. 4–7, 12.
* N. Koblitz, *`p`-adic Numbers, `p`-adic Analysis, and Zeta-Functions*, 2nd ed., GTM 58, 1984.
* P. Colmez, *Fonctions d'une variable `p`-adique*, Astérisque 330 (2010), §II.
-/

public section
open scoped Polynomial PowerSeries Topology
open Finset Filter

namespace PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp
private lemma norm_sub_le_max_padic {α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    (x y : α) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
private lemma zmod_pow_zero_eq_zero' {p : ℕ} (a : ZMod (p ^ 0)) : a = 0 := by
  have hv : a.val = 0 := Nat.lt_one_iff.mp (by simpa [pow_zero] using ZMod.val_lt a)
  rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero]
private lemma p_dvd_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]
private lemma norm_le_p_pow_neg_of_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
  (PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr (Ideal.mem_span_singleton.mpr h)
/-! ### Section 1: Raabe Multiplication Theorem for Bernoulli Polynomials -/
section RaabeMultiplication
private noncomputable def raabePoly (m n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range m,
    (Polynomial.bernoulli n).comp ((Polynomial.X + Polynomial.C (j : ℚ)) * Polynomial.C (m : ℚ)⁻¹)
private lemma poly_eq_C_of_comp_one_add_X {P : ℚ[X]}
    (h : P.comp (1 + Polynomial.X) = P) : P = Polynomial.C (P.eval 0) := by
  let Q : ℚ[X] := P - Polynomial.C (P.eval 0)
  have hQshift : Q.comp (1 + Polynomial.X) = Q := by simp [Q, Polynomial.sub_comp, h]
  have hQnat : ∀ n : ℕ, Q.eval (n : ℚ) = 0 := fun n ↦ by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      have h1 := congrArg (Polynomial.eval (n : ℚ)) hQshift
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        add_comm] at h1
      simpa [Nat.cast_succ] using h1.trans ih
  by_contra hne; have hQne : Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hsub : S ⊆ Q.roots.toFinset := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨n, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hQnat n))
  have hle : Q.natDegree + 1 ≤ Q.natDegree := by
    calc Q.natDegree + 1 = S.card := by
            rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  omega
private lemma raabeDiff_comp_one_add_X (m k : ℕ) (hm : 1 ≤ m) :
    (Polynomial.C ((m : ℚ) ^ k) * raabePoly m (k + 1) - Polynomial.bernoulli (k + 1)).comp
      (1 + Polynomial.X) =
    Polynomial.C ((m : ℚ) ^ k) * raabePoly m (k + 1) - Polynomial.bernoulli (k + 1) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℚ[X] := fun j ↦ (Polynomial.bernoulli (k + 1)).comp
    ((Polynomial.X + Polynomial.C (j : ℚ)) * Polynomial.C (m : ℚ)⁻¹)
  have hshift : (raabePoly m (k + 1)).comp (1 + Polynomial.X) =
      ∑ j ∈ Finset.range m, f (j + 1) := by
    simp only [raabePoly, Polynomial.sum_comp, Polynomial.comp_assoc, f]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, f (j + 1) - ∑ j ∈ Finset.range n, f j = f n - f 0 :=
    fun n ↦ by induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih
  have hC1 : ((k + 1 : ℕ) : ℚ[X]) = Polynomial.C (k + 1 : ℚ) := by simp [Polynomial.C_add]
  have hcomp : (raabePoly m (k + 1)).comp (1 + Polynomial.X) - raabePoly m (k + 1) =
      Polynomial.C ((k + 1 : ℚ) * ((m : ℚ)⁻¹) ^ k) * Polynomial.X ^ k := by
    rw [hshift, show raabePoly m (k + 1) = ∑ j ∈ Finset.range m, f j from rfl, htele m]
    have harg : (Polynomial.X + Polynomial.C (m : ℚ)) * Polynomial.C (m : ℚ)⁻¹ =
        (1 + Polynomial.X).comp (Polynomial.X * Polynomial.C (m : ℚ)⁻¹) := by
      rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, add_mul, ← map_mul,
        mul_inv_cancel₀ hm0, map_one, add_comm]
    simp only [f]; rw [harg, ← Polynomial.comp_assoc, Polynomial.bernoulli_comp_one_add_X,
      Polynomial.add_comp, Nat.cast_zero, map_zero, add_zero, add_sub_cancel_left,
      add_tsub_cancel_right, nsmul_eq_mul, Polynomial.mul_comp, Polynomial.natCast_comp,
      Polynomial.X_pow_comp, mul_pow, ← map_pow, hC1, map_mul]; ring
  rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.bernoulli_comp_one_add_X, add_tsub_cancel_right, eq_add_of_sub_eq hcomp, mul_add,
    ← mul_assoc, ← map_mul, inv_pow, show (m : ℚ) ^ k * ((k + 1 : ℚ) * ((m : ℚ) ^ k)⁻¹) =
      (k + 1 : ℚ) by field_simp [pow_ne_zero k hm0], nsmul_eq_mul, hC1]; ring
private lemma derivative_raabeDiff (m k : ℕ) (hm : 1 ≤ m) :
    Polynomial.derivative (Polynomial.C ((m : ℚ) ^ (k + 1)) * raabePoly m (k + 2) -
      Polynomial.bernoulli (k + 2)) = Polynomial.C (k + 2 : ℚ) *
      (Polynomial.C ((m : ℚ) ^ k) * raabePoly m (k + 1) - Polynomial.bernoulli (k + 1)) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : (((k + 1 : ℕ) : ℚ[X]) + 1) = Polynomial.C (k + 2 : ℚ) := by
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_ofNat, Polynomial.C_eq_natCast]; ring
  have hd : Polynomial.derivative (raabePoly m (k + 2)) =
      Polynomial.C ((k + 2 : ℚ) * (m : ℚ)⁻¹) * raabePoly m (k + 1) := by
    simp only [raabePoly, map_sum, Polynomial.derivative_comp,
      Polynomial.derivative_bernoulli_add_one, Polynomial.mul_comp, Polynomial.natCast_comp,
      Polynomial.add_comp, Polynomial.one_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Polynomial.derivative ((Polynomial.X + Polynomial.C (j : ℚ)) *
      Polynomial.C (m : ℚ)⁻¹) = Polynomial.C (m : ℚ)⁻¹ by simp, map_mul, hC]; ring
  rw [map_sub, Polynomial.derivative_C_mul, hd, Polynomial.derivative_bernoulli_add_one, hC,
    ← mul_assoc, ← map_mul, show (m : ℚ) ^ (k + 1) * ((k + 2 : ℚ) * (m : ℚ)⁻¹) =
      (k + 2 : ℚ) * (m : ℚ) ^ k by rw [pow_succ]; field_simp [hm0], map_mul]; ring
/-- **Raabe Multiplication Theorem** for Bernoulli polynomials: for `1 ≤ m` and `k : ℕ`,
`m ^ k * ∑_{j=0}^{m-1} B_{k+1}((x + j) / m) = B_{k+1}(x)`. -/
theorem raabe_bernoulli_poly (k m : ℕ) (hm : 1 ≤ m) (x : ℚ) :
    (m : ℚ) ^ k * ∑ j ∈ Finset.range m, (Polynomial.bernoulli (k + 1)).eval ((x + j) / m) =
      (Polynomial.bernoulli (k + 1)).eval x := by
  have hd0 : Polynomial.derivative (Polynomial.C ((m : ℚ) ^ (k + 1)) * raabePoly m (k + 2) -
      Polynomial.bernoulli (k + 2)) = 0 := by
    rw [poly_eq_C_of_comp_one_add_X (raabeDiff_comp_one_add_X m (k + 1) hm),
      Polynomial.derivative_C]
  rw [derivative_raabeDiff m k hm] at hd0
  have hne : Polynomial.C (k + 2 : ℚ) ≠ 0 := by rw [ne_eq, Polynomial.C_eq_zero]; positivity
  have hev := congrArg (Polynomial.eval x) (sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hne))
  simpa [raabePoly, Polynomial.eval_finsetSum, Polynomial.eval_comp, div_eq_mul_inv] using hev
end RaabeMultiplication
/-! ### Section 2: Mazur–Bernoulli Regularized Measure, Sieving & Generalized Bernoulli Moments -/
section MazurBernoulliMeasure
variable {p : ℕ} [hp : Fact p.Prime]
private lemma norm_intCast_eq_one_of_not_dvd {z : ℤ} (hz : ¬ ((p : ℤ) ∣ z)) :
    ‖(z : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.norm_intCast_eq_padic_norm]
  exact le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt ((PadicInt.norm_int_lt_one_iff_dvd z).not.mpr hz))
private lemma isUnit_toZModPow_iff {r : ℕ} (hr : 1 ≤ r) (x : ℤ_[p]) :
    IsUnit (PadicInt.toZModPow r x) ↔ ¬ ((p : ℤ_[p]) ∣ x) := by
  refine ⟨fun hu hd ↦ ?_, fun hndvd ↦ (IsLocalRing.notMem_maximalIdeal.mp (by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton])).map (PadicInt.toZModPow r)⟩
  have h0 : PadicInt.toZModPow 1 x = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]; exact hd
  have h1 : IsUnit (PadicInt.toZModPow 1 x) := by
    rw [← PadicInt.cast_toZModPow 1 r hr x]
    exact hu.map (ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ 1)))
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  exact zero_ne_one (isUnit_zero_iff.mp (h0 ▸ h1))
/-- Rational Mazur–Bernoulli `c`-regularized weight at level `n` and residue `a : ZMod (p ^ n)`:
`B_1(a / p^n) - c * B_1((a * c⁻¹ mod p^n) / p^n)`. -/
@[expose] noncomputable def mazurBernoulliRat (p c n : ℕ) (a : ZMod (p ^ n)) : ℚ :=
  (Polynomial.bernoulli 1).eval ((a.val : ℚ) / (p : ℚ) ^ n) -
    (c : ℚ) * (Polynomial.bernoulli 1).eval (((a * (c : ZMod (p ^ n))⁻¹).val : ℚ) / (p : ℚ) ^ n)
private lemma exists_quot_sub_mul_inv {c n : ℕ} (hc : Nat.Coprime c p) (a : ZMod (p ^ n)) :
    ∃ q : ℤ, (a.val : ℤ) - (c : ℤ) * ((a * (c : ZMod (p ^ n))⁻¹).val : ℤ) = (p : ℤ) ^ n * q := by
  have hu : IsUnit (c : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime c (p ^ n)).mpr (hc.pow_right n)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mp (by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one, sub_self])
private lemma mazurBernoulliRat_eq_quot_add {c n : ℕ} (a : ZMod (p ^ n)) {q : ℤ}
    (hq : (a.val : ℤ) - (c : ℤ) * ((a * (c : ZMod (p ^ n))⁻¹).val : ℤ) = (p : ℤ) ^ n * q) :
    mazurBernoulliRat p c n a = (q : ℚ) + ((c : ℚ) - 1) / 2 := by
  have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hqQ : (a.val : ℚ) - (c : ℚ) * ((a * (c : ZMod (p ^ n))⁻¹).val : ℚ) =
      (p : ℚ) ^ n * (q : ℚ) := by exact_mod_cast hq
  simp only [mazurBernoulliRat, Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have h1 : (a.val : ℚ) / (p : ℚ) ^ n - (c : ℚ) * (((a * (c : ZMod (p ^ n))⁻¹).val : ℚ) /
      (p : ℚ) ^ n) = (q : ℚ) := by rw [← mul_div_assoc, ← sub_div, hqQ, mul_div_cancel_left₀ _ hpn]
  linarith
/-- Exact `p`-adic integrality of `mazurBernoulliRat p c n a` for every prime `p` (including
`p = 2`) and every `c` coprime to `p`. -/
theorem norm_mazurBernoulliRat_le_one {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) (a : ZMod (p ^ n)) :
    ‖((mazurBernoulliRat p c n a : ℚ) : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨q, hq⟩ := exists_quot_sub_mul_inv (p := p) hc a
  rw [mazurBernoulliRat_eq_quot_add a hq, Rat.cast_add, Rat.cast_intCast]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (Padic.norm_int_le_one q) ?_)
  by_cases hp2 : p = 2
  · subst hp2
    have hodd : ¬ (2 ∣ c) := fun h2 ↦ by
      have h := Nat.dvd_gcd h2 (dvd_refl 2); rw [hc.gcd_eq_one] at h; omega
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (c : ℤ) - 1 = 2 * m := ⟨((c : ℤ) - 1) / 2, by omega⟩
    rw [show (((c : ℚ) - 1) / 2 : ℚ) = (m : ℚ) by
      have : (c : ℚ) - 1 = 2 * (m : ℚ) := by exact_mod_cast hm
      linarith, Rat.cast_intCast]; exact Padic.norm_int_le_one m
  · have h2ne : ¬ ((p : ℤ) ∣ 2) := fun hdvd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (Int.ofNat_dvd.mp hdvd))
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, norm_div,
      show ‖(2 : ℚ_[p])‖ = 1 by simpa using norm_intCast_eq_one_of_not_dvd (p := p) h2ne, div_one]
    exact (norm_sub_le_max_padic _ _).trans
      (max_le (by simpa using Padic.norm_int_le_one (c : ℤ)) (by simp))
private lemma projSucc_inv_eq {p c n : ℕ} (hc : Nat.Coprime c p) :
    projSucc p n ((c : ZMod (p ^ (n + 1)))⁻¹) = (c : ZMod (p ^ n))⁻¹ := by
  have hu1 : IsUnit (c : ZMod (p ^ (n + 1))) :=
    (ZMod.isUnit_iff_coprime c (p ^ (n + 1))).mpr (hc.pow_right (n + 1))
  have hu0 : IsUnit (c : ZMod (p ^ n)) :=
    (ZMod.isUnit_iff_coprime c (p ^ n)).mpr (hc.pow_right n)
  have hmul : (c : ZMod (p ^ n)) * projSucc p n ((c : ZMod (p ^ (n + 1)))⁻¹) = 1 := by
    rw [← projSucc_natCast, ← map_mul, ZMod.mul_inv_of_unit _ hu1, map_one]
  rw [← one_mul (projSucc p n _), ← ZMod.inv_mul_of_unit _ hu0, mul_assoc, hmul, mul_one]
private lemma sum_fiber_bernoulli_eval (k n : ℕ) (a : ZMod (p ^ n)) :
    (p : ℚ) ^ k * ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a),
      (Polynomial.bernoulli (k + 1)).eval ((b.val : ℚ) / (p : ℚ) ^ (n + 1)) =
      (Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (p : ℚ) ^ n) := by
  rw [fiber_projSucc_eq_image, Finset.sum_image (injOn_fiberLift n a)]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hp0
  have hrew : ∑ j ∈ Finset.range p, (Polynomial.bernoulli (k + 1)).eval
      ((((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))).val : ℚ) / (p : ℚ) ^ (n + 1)) =
      ∑ j ∈ Finset.range p,
        (Polynomial.bernoulli (k + 1)).eval (((a.val : ℚ) / (p : ℚ) ^ n + (j : ℚ)) / (p : ℚ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hlt : a.val + j * p ^ n < p ^ (n + 1) := by
        have := ZMod.val_lt a; have := Finset.mem_range.mp hj
        rw [pow_succ']; nlinarith
      rw [ZMod.val_natCast_of_lt hlt]; congr 1; push_cast; rw [pow_succ]; field_simp [hpn, hp0]
  rw [hrew]; exact raabe_bernoulli_poly k p hp.out.one_le ((a.val : ℚ) / (p : ℚ) ^ n)
private lemma mazurBernoulliRat_compat {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) (a : ZMod (p ^ n)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a),
      mazurBernoulliRat p c (n + 1) b = mazurBernoulliRat p c n a := by
  have hu1 : IsUnit (c : ZMod (p ^ (n + 1))) :=
    (ZMod.isUnit_iff_coprime c (p ^ (n + 1))).mpr (hc.pow_right (n + 1))
  have hu0 : IsUnit (c : ZMod (p ^ n)) :=
    (ZMod.isUnit_iff_coprime c (p ^ n)).mpr (hc.pow_right n)
  simp only [mazurBernoulliRat, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 := sum_fiber_bernoulli_eval (p := p) 0 n a
  have h2 := sum_fiber_bernoulli_eval (p := p) 0 n (a * (c : ZMod (p ^ n))⁻¹)
  simp only [pow_zero, one_mul] at h1 h2
  have hbij :
      ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a),
        (Polynomial.bernoulli 1).eval
          (((b * (c : ZMod (p ^ (n + 1)))⁻¹).val : ℚ) / (p : ℚ) ^ (n + 1)) =
      ∑ b' ∈ Finset.univ.filter
          (fun b' : ZMod (p ^ (n + 1)) ↦ projSucc p n b' = a * (c : ZMod (p ^ n))⁻¹),
        (Polynomial.bernoulli 1).eval ((b'.val : ℚ) / (p : ℚ) ^ (n + 1)) :=
    Finset.sum_bij (fun b _ ↦ b * (c : ZMod (p ^ (n + 1)))⁻¹)
      (fun b hb ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
                     rw [map_mul, hb, projSucc_inv_eq hc])
      (fun _ _ _ _ heq ↦ by
        simpa [mul_assoc, ZMod.inv_mul_of_unit _ hu1] using
          congrArg (· * (c : ZMod (p ^ (n + 1)))) heq)
      (fun b' hb' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        exact ⟨b' * (c : ZMod (p ^ (n + 1))), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hb', projSucc_natCast,
            mul_assoc, ZMod.inv_mul_of_unit _ hu0, mul_one],
          by rw [mul_assoc, ZMod.mul_inv_of_unit _ hu1, mul_one]⟩) (fun _ _ ↦ rfl)
  rw [h1, hbij, h2]
end MazurBernoulliMeasure
/-- **Mazur–Bernoulli `p`-adic measure `μ_c`** on `ℤ_p` for `c` coprime to `p`, with coset masses
`B_1(a / p^n) - c * B_1((a * c⁻¹ mod p^n) / p^n)`. -/
@[expose] noncomputable def mazurBernoulliMeasure (p c : ℕ) [Fact p.Prime] (hc : Nat.Coprime c p) :
    PAdicMeasure p ℤ_[p] where
  level n a := Padic.lift (mazurBernoulliRat p c n a : ℚ_[p]) (norm_mazurBernoulliRat_le_one hc n a)
  compat n a := by
    apply PadicInt.coe_inj.mp; rw [PadicInt.coe_sum]
    simp only [PadicInt.coe_lift, ← Rat.cast_sum, mazurBernoulliRat_compat hc n a]
section MazurBernoulliMoments
variable {p : ℕ} [hp : Fact p.Prime]
lemma coe_mazurBernoulliMeasure_level {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) (a : ZMod (p ^ n)) :
    ((mazurBernoulliMeasure p c hc).level n a : ℚ_[p]) = (mazurBernoulliRat p c n a : ℚ_[p]) := rfl
/-- Continuous character function `x ↦ χ(x mod p^r)` on `ℤ_[p]`. -/
@[expose] noncomputable def charCont {r : ℕ} (χ : DirichletCharacter ℤ_[p] (p ^ r)) :
    C(ℤ_[p], ℤ_[p]) where
  toFun x := χ (PadicInt.toZModPow r x)
  continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨(p : ℝ) ^ (-(r : ℤ)), zpow_pos (by exact_mod_cast hp.out.pos) _, fun y hy ↦ by
      have hle : ‖y - x‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := (by simpa [dist_eq_norm] using hy : _ < _).le
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, sub_eq_zero] at hle; simp [hle, hε]⟩
@[simp] lemma charCont_apply {r : ℕ} (χ : DirichletCharacter ℤ_[p] (p ^ r)) (x : ℤ_[p]) :
    charCont χ x = χ (PadicInt.toZModPow r x) := rfl
lemma charCont_one_zero : charCont (1 : DirichletCharacter ℤ_[p] (p ^ 0)) = 1 :=
  ContinuousMap.ext fun x ↦ by
    rw [charCont_apply, show PadicInt.toZModPow 0 x = 1 from
      (zmod_pow_zero_eq_zero' _).trans (zmod_pow_zero_eq_zero' (p := p) 1).symm,
      MulChar.one_apply isUnit_one]; rfl
lemma charCont_one_one : charCont (1 : DirichletCharacter ℤ_[p] (p ^ 1)) = unitIndicator :=
  ContinuousMap.ext fun x ↦ by
    rw [charCont_apply]; by_cases hx : (p : ℤ_[p]) ∣ x
    · rw [unitIndicator_apply_of_dvd hx]
      exact MulChar.map_nonunit _ (fun hu ↦ (isUnit_toZModPow_iff le_rfl x).mp hu hx)
    · rw [unitIndicator_apply_of_not_dvd hx]
      exact MulChar.one_apply ((isUnit_toZModPow_iff le_rfl x).mpr hx)
lemma unitIndicator_mul_charCont {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℤ_[p] (p ^ r)) :
    unitIndicator * charCont χ = charCont χ :=
  ContinuousMap.ext fun x ↦ by
    rw [ContinuousMap.mul_apply, charCont_apply]; by_cases hx : (p : ℤ_[p]) ∣ x
    · rw [unitIndicator_apply_of_dvd hx, zero_mul]
      exact (χ.map_nonunit (fun hu ↦ (isUnit_toZModPow_iff hr x).mp hu hx)).symm
    · rw [unitIndicator_apply_of_not_dvd hx, one_mul]
/-- Generalized Bernoulli number `B_{n, χ} ∈ ℚ_[p]` for `χ : DirichletCharacter ℤ_[p] (p ^ r)`:
`B_{0, χ} = p^{-r} ∑_{b ∈ ZMod (p^r)} χ(b)` for `n = 0`, and
`B_{k+1, χ} = p^{rk} ∑_{b ∈ ZMod (p^r)} χ(b) B_{k+1}(b.val / p^r)` for `n = k + 1`.
At `r = 0, n = 1` this uses `B_1(0) = -1/2`, matching Mathlib's `bernoulli 1`. -/
@[expose] noncomputable def genBernoulli {r : ℕ} (n : ℕ) (χ : DirichletCharacter ℤ_[p] (p ^ r)) :
    ℚ_[p] :=
  match n with
  | 0 => ((p : ℚ_[p]) ^ r)⁻¹ * ∑ b : ZMod (p ^ r), (χ b : ℚ_[p])
  | k + 1 => ((p : ℚ_[p]) ^ (r * k)) * ∑ b : ZMod (p ^ r), (χ b : ℚ_[p]) *
      (((Polynomial.bernoulli (k + 1)).eval ((b.val : ℚ) / (p : ℚ) ^ r) : ℚ) : ℚ_[p])
theorem genBernoulli_one_zero (k : ℕ) :
    genBernoulli (k + 1) (1 : DirichletCharacter ℤ_[p] (p ^ 0)) = (bernoulli (k + 1) : ℚ_[p]) := by
  have huniv : (Finset.univ : Finset (ZMod (p ^ 0))) = {0} := Finset.ext fun b ↦
    ⟨fun _ ↦ Finset.mem_singleton.mpr (zmod_pow_zero_eq_zero' b), fun _ ↦ Finset.mem_univ _⟩
  have h1 : (1 : DirichletCharacter ℤ_[p] (p ^ 0)) (0 : ZMod (p ^ 0)) = 1 := by
    rw [show (0 : ZMod (p ^ 0)) = 1 from (zmod_pow_zero_eq_zero' (p := p) 1).symm,
      MulChar.one_apply isUnit_one]
  rw [genBernoulli, huniv, Finset.sum_singleton, h1, PadicInt.coe_one, one_mul, zero_mul, pow_zero,
    one_mul, ZMod.val_zero, Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero]
theorem genBernoulli_one_one (k : ℕ) :
    genBernoulli (k + 1) (1 : DirichletCharacter ℤ_[p] (p ^ 1)) =
      (1 - (p : ℚ_[p]) ^ k) * (bernoulli (k + 1) : ℚ_[p]) := by
  have hraabe := raabe_bernoulli_poly k p hp.out.one_le 0
  simp only [zero_add, Polynomial.bernoulli_eval_zero] at hraabe
  let g : ZMod (p ^ 1) → ℚ_[p] := fun b ↦
    (((Polynomial.bernoulli (k + 1)).eval ((b.val : ℚ) / (p : ℚ) ^ 1) : ℚ) : ℚ_[p])
  have hsplit : ∑ b : ZMod (p ^ 1), ((1 : DirichletCharacter ℤ_[p] (p ^ 1)) b : ℚ_[p]) * g b =
      ∑ b : ZMod (p ^ 1), if b = 0 then (0 : ℚ_[p]) else g b := Finset.sum_congr rfl fun b _ ↦ by
    have hc := congrArg (fun f : C(ℤ_[p], ℤ_[p]) ↦ f (b.val : ℤ_[p])) (charCont_one_one (p := p))
    simp only [charCont_apply, unitIndicator_apply, map_natCast, ZMod.natCast_zmod_val] at hc
    rw [hc]; by_cases hb : b = 0 <;> simp [hb]
  have hsum : ∑ b : ZMod (p ^ 1), ((1 : DirichletCharacter ℤ_[p] (p ^ 1)) b : ℚ_[p]) * g b =
      ((∑ j ∈ Finset.range p, (Polynomial.bernoulli (k + 1)).eval ((j : ℚ) / (p : ℚ)) -
        bernoulli (k + 1) : ℚ) : ℚ_[p]) := by
    rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      show Finset.univ.filter (fun b : ZMod (p ^ 1) ↦ ¬ b = 0) = Finset.univ.erase 0 by
        ext b; simp [Finset.mem_erase],
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : ZMod (p ^ 1)))),
      show g 0 = (bernoulli (k + 1) : ℚ_[p]) by simp [g, Polynomial.bernoulli_eval_zero],
      ← sum_range_pow_eq_zmod 1, Rat.cast_sub, Rat.cast_sum]
    congr 1; refine Finset.sum_congr (by rw [pow_one]) fun j hj ↦ ?_
    have hjlt : j < p ^ 1 := by simpa [pow_one] using Finset.mem_range.mp hj
    dsimp only [g]; rw [ZMod.val_natCast_of_lt hjlt, pow_one]
  rw [genBernoulli, one_mul, show ∑ b : ZMod (p ^ 1), _ = _ from hsum, Rat.cast_sub, mul_sub,
    show (p : ℚ_[p]) ^ k * ((∑ j ∈ Finset.range p,
        (Polynomial.bernoulli (k + 1)).eval ((j : ℚ) / (p : ℚ)) : ℚ) : ℚ_[p]) =
      (bernoulli (k + 1) : ℚ_[p]) by
        simpa [Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℚ_[p]) hraabe]; ring
private lemma bernoulli_eval_sum_fiber {r N : ℕ} (hrN : r ≤ N) (k : ℕ) (b : ZMod (p ^ r)) :
    (p : ℚ) ^ (N * k) * ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ N) ↦ projLe p hrN a = b),
      (Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (p : ℚ) ^ N) =
    (p : ℚ) ^ (r * k) * (Polynomial.bernoulli (k + 1)).eval ((b.val : ℚ) / (p : ℚ) ^ r) := by
  induction N, hrN using Nat.le_induction with
  | base => simp [projLe_refl, Finset.filter_eq']
  | succ m hrm ih =>
    rw [← ih, ← Finset.sum_fiberwise_of_maps_to (g := projSucc p m)
      (t := Finset.univ.filter (fun d : ZMod (p ^ m) ↦ projLe p hrm d = b)) (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [projSucc_eq_projLe, projLe_comp hrm (Nat.le_succ m), ha]),
      show (p : ℚ) ^ ((m + 1) * k) = (p : ℚ) ^ (m * k) * (p : ℚ) ^ k by
        rw [add_mul, one_mul, pow_add], mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun d hd ↦ ?_)
    rw [← sum_fiber_bernoulli_eval (p := p) k m d]
    refine congrArg _ (Finset.sum_congr (by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨fun h ↦ h.2, fun ha ↦ ⟨by
        rw [← projLe_comp hrm (Nat.le_succ m), ← projSucc_eq_projLe, ha, hd], ha⟩⟩) fun _ _ ↦ rfl)
private noncomputable def bernoulliTerm (p k N : ℕ) (a : ZMod (p ^ N)) : ℚ :=
  (p : ℚ) ^ (N * k) * (Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (p : ℚ) ^ N)
private noncomputable def bernoulliLevelErr (p c k N : ℕ) (a : ZMod (p ^ N)) : ℚ :=
  bernoulliTerm p k N a - (c : ℚ) ^ (k + 1) * bernoulliTerm p k N (a * (c : ZMod (p ^ N))⁻¹) -
    ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * mazurBernoulliRat p c N a
private lemma termwise_bernoulli_approx {c : ℕ} (hc : Nat.Coprime c p) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ZMod (p ^ N)),
      ‖(bernoulliLevelErr p c k N a : ℚ_[p])‖ ≤ C * (p : ℝ) ^ (-(N : ℤ)) := by
  let S : ℝ := ∑ i ∈ Finset.range k, ‖(bernoulli (k + 1 - i) : ℚ_[p])‖
  let C : ℝ := max (max (1 : ℝ) ‖((2 : ℚ_[p])⁻¹)‖) S
  have hC1 : (1 : ℝ) ≤ C := le_trans (le_max_left (1 : ℝ) _) (le_max_left _ _)
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
  have hC2 : ‖((2 : ℚ_[p])⁻¹)‖ ≤ C := le_trans (le_max_right (1 : ℝ) _) (le_max_left _ _)
  refine ⟨C, hC0, fun N a ↦ ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpn : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N hp0
  obtain ⟨q, hq⟩ := exists_quot_sub_mul_inv (p := p) hc a
  set a' : ZMod (p ^ N) := a * (c : ZMod (p ^ N))⁻¹
  have hdvd_pow : ∀ m : ℕ, (p : ℤ) ^ N ∣ ((c : ℤ) * (a'.val : ℤ)) ^ m - (a.val : ℤ) ^ m :=
    fun m ↦ dvd_trans ⟨-q, by linarith⟩ (sub_dvd_pow_sub_pow _ _ m)
  have hnorm_int_mul_pN : ∀ z : ℤ, (p : ℤ) ^ N ∣ z → ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    intro z ⟨w, hw⟩; rw [hw, Int.cast_mul, Int.cast_pow, Int.cast_natCast, norm_mul, norm_pow,
      Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (mul_le_mul_of_nonneg_left (Padic.norm_int_le_one (p := p) w)
      (zpow_nonneg (by positivity) _)).trans_eq (mul_one _)
  have hexp : ∀ u : ℕ, (p : ℚ) ^ (N * k) *
      (Polynomial.bernoulli (k + 1)).eval ((u : ℚ) / (p : ℚ) ^ N) =
      (u : ℚ) ^ (k + 1) / (p : ℚ) ^ N + (-1 / 2) * ((k + 1 : ℕ) : ℚ) * (u : ℚ) ^ k +
      ∑ i ∈ Finset.range k, (p : ℚ) ^ (N * (k - i)) * bernoulli (k + 1 - i) *
        ((k + 1).choose i : ℚ) * (u : ℚ) ^ i := fun u ↦ by
    rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum, Finset.sum_range_succ,
      Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum, Nat.sub_self]
    have htop : (p : ℚ) ^ (N * k) * (Polynomial.monomial (k + 1) (bernoulli 0 *
        ((k + 1).choose (k + 1) : ℚ))).eval ((u : ℚ) / (p : ℚ) ^ N) =
        (u : ℚ) ^ (k + 1) / (p : ℚ) ^ N := by
      simp only [Polynomial.eval_monomial, bernoulli_zero, Nat.choose_self, Nat.cast_one, mul_one,
        one_mul, div_pow, pow_succ, pow_mul]; field_simp [hpn]
    have hmid : (p : ℚ) ^ (N * k) * (Polynomial.monomial k (bernoulli (k + 1 - k) *
        ((k + 1).choose k : ℚ))).eval ((u : ℚ) / (p : ℚ) ^ N) =
        (-1 / 2) * ((k + 1 : ℕ) : ℚ) * (u : ℚ) ^ k := by
      rw [Polynomial.eval_monomial, show k + 1 - k = 1 by omega, bernoulli_one,
        Nat.choose_succ_self_right, div_pow, pow_mul]; field_simp [hpn]
    have hlow : ∑ i ∈ Finset.range k, (p : ℚ) ^ (N * k) * (Polynomial.monomial i (bernoulli
        (k + 1 - i) * ((k + 1).choose i : ℚ))).eval ((u : ℚ) / (p : ℚ) ^ N) =
        ∑ i ∈ Finset.range k, (p : ℚ) ^ (N * (k - i)) * bernoulli (k + 1 - i) *
          ((k + 1).choose i : ℚ) * (u : ℚ) ^ i := Finset.sum_congr rfl fun i hi ↦ by
      rw [Polynomial.eval_monomial, div_pow, ← pow_mul (p : ℚ) N i,
        show (p : ℚ) ^ (N * k) = (p : ℚ) ^ (N * (k - i)) * (p : ℚ) ^ (N * i) by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi))]]
      field_simp [pow_ne_zero (N * i) hp0]
    rw [htop, hmid, hlow]; ring
  let zTop : ℤ := q * ∑ j ∈ Finset.range (k + 1),
    (a.val : ℤ) ^ j * (((c : ℤ) * (a'.val : ℤ)) ^ (k - j) - (a.val : ℤ) ^ (k - j))
  let zMid : ℤ := ((k + 1 : ℕ) : ℤ) * (c : ℤ) * (((c : ℤ) * (a'.val : ℤ)) ^ k - (a.val : ℤ) ^ k)
  have htop_id : ((a.val : ℚ) ^ (k + 1) - ((c : ℚ) * (a'.val : ℚ)) ^ (k + 1)) / (p : ℚ) ^ N -
      ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * (q : ℚ) = (zTop : ℚ) := by
    have hgeom : (a.val : ℚ) ^ (k + 1) - ((c : ℚ) * (a'.val : ℚ)) ^ (k + 1) =
        ((a.val : ℚ) - (c : ℚ) * (a'.val : ℚ)) *
          ∑ j ∈ Finset.range (k + 1), (a.val : ℚ) ^ j * ((c : ℚ) * (a'.val : ℚ)) ^ (k - j) := by
      rw [← geom_sum₂_mul, mul_comm]; rfl
    have hqQ : (a.val : ℚ) - (c : ℚ) * (a'.val : ℚ) = (p : ℚ) ^ N * (q : ℚ) := by exact_mod_cast hq
    have hsum : ∑ j ∈ Finset.range (k + 1), (a.val : ℚ) ^ j * (a.val : ℚ) ^ (k - j) =
        ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k :=
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]).trans
        (by simp)
    rw [hgeom, hqQ, mul_assoc, mul_div_cancel_left₀ _ hpn,
      show ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * (q : ℚ) =
        (q : ℚ) * ∑ j ∈ Finset.range (k + 1), (a.val : ℚ) ^ j * (a.val : ℚ) ^ (k - j) by
        rw [hsum]; ring, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [zTop, Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmid_id : (-1 / 2) * ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k -
      (c : ℚ) ^ (k + 1) * ((-1 / 2) * ((k + 1 : ℕ) : ℚ) * (a'.val : ℚ) ^ k) -
      ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * (((c : ℚ) - 1) / 2) = (2 : ℚ)⁻¹ * (zMid : ℚ) := by
    simp only [zMid, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast]; ring
  have hfull : bernoulliLevelErr p c k N a = (zTop : ℚ) + (2 : ℚ)⁻¹ * (zMid : ℚ) +
      ∑ i ∈ Finset.range k, (p : ℚ) ^ (N * (k - i)) * bernoulli (k + 1 - i) *
        ((k + 1).choose i : ℚ) * ((a.val : ℚ) ^ i - (c : ℚ) ^ (k + 1) * (a'.val : ℚ) ^ i) := by
    rw [bernoulliLevelErr, bernoulliTerm, bernoulliTerm, hexp a.val, hexp a'.val,
      mazurBernoulliRat_eq_quot_add a hq, ← htop_id, ← hmid_id]
    have hlow_sub : (∑ i ∈ Finset.range k, (p : ℚ) ^ (N * (k - i)) * bernoulli (k + 1 - i) *
          ((k + 1).choose i : ℚ) * (a.val : ℚ) ^ i) - (c : ℚ) ^ (k + 1) * (∑ i ∈ Finset.range k,
          (p : ℚ) ^ (N * (k - i)) * bernoulli (k + 1 - i) * ((k + 1).choose i : ℚ) *
          (a'.val : ℚ) ^ i) = ∑ i ∈ Finset.range k, (p : ℚ) ^ (N * (k - i)) * bernoulli (k + 1 - i)
          * ((k + 1).choose i : ℚ) * ((a.val : ℚ) ^ i - (c : ℚ) ^ (k + 1) * (a'.val : ℚ) ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpowc : (c : ℚ) ^ (k + 1) * ((a'.val : ℚ) ^ (k + 1) / (p : ℚ) ^ N) =
        ((c : ℚ) * (a'.val : ℚ)) ^ (k + 1) / (p : ℚ) ^ N := by rw [mul_pow, mul_div_assoc]
    linear_combination hlow_sub - hpowc
  rw [hfull, Rat.cast_add, Rat.cast_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [Rat.cast_intCast]
      exact (hnorm_int_mul_pN zTop (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ ↦
        dvd_mul_of_dvd_right (hdvd_pow (k - j)) _) q)).trans
        (le_mul_of_one_le_left (zpow_nonneg (by positivity) _) hC1)
    · rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_intCast, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hnorm_int_mul_pN zMid (dvd_mul_of_dvd_right (hdvd_pow k) _))
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hC2 (zpow_nonneg (by positivity) _))
  · rw [Rat.cast_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hC0 (zpow_nonneg (by positivity) _)) fun i hi ↦ ?_
    have hik : 1 ≤ k - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    have hpow_le : ‖(p : ℚ_[p]) ^ (N * (k - i))‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by
        have hNle : N ≤ N * (k - i) := Nat.le_mul_of_pos_right N hik; omega)
    have hInt : ‖(((a.val : ℚ) ^ i - (c : ℚ) ^ (k + 1) * (a'.val : ℚ) ^ i : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [show (((a.val : ℚ) ^ i - (c : ℚ) ^ (k + 1) * (a'.val : ℚ) ^ i : ℚ) : ℚ_[p]) =
          (((a.val : ℤ) ^ i - (c : ℤ) ^ (k + 1) * (a'.val : ℤ) ^ i : ℤ) : ℚ_[p]) by push_cast; rfl]
      exact Padic.norm_int_le_one _
    have hch : ‖(((k + 1).choose i : ℚ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (((k + 1).choose i : ℕ) : ℤ)
    have hB_le : ‖(bernoulli (k + 1 - i) : ℚ_[p])‖ ≤ C :=
      (Finset.single_le_sum (f := fun j ↦ ‖(bernoulli (k + 1 - j) : ℚ_[p])‖)
        (fun _ _ ↦ norm_nonneg _) hi).trans (le_max_right (max (1 : ℝ) ‖((2 : ℚ_[p])⁻¹)‖) S)
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul]
    calc ‖(p : ℚ_[p]) ^ (N * (k - i))‖ * ‖(bernoulli (k + 1 - i) : ℚ_[p])‖ *
          ‖(((k + 1).choose i : ℚ) : ℚ_[p])‖ *
          ‖(((a.val : ℚ) ^ i - (c : ℚ) ^ (k + 1) * (a'.val : ℚ) ^ i : ℚ) : ℚ_[p])‖
        ≤ (p : ℝ) ^ (-(N : ℤ)) * C * 1 * 1 := by gcongr
      _ = C * (p : ℝ) ^ (-(N : ℤ)) := by ring
private lemma sum_char_bernoulliTerm {r N : ℕ} (hrN : r ≤ N)
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) (k : ℕ) :
    ∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) * (bernoulliTerm p k N a : ℚ_[p]) =
      genBernoulli (k + 1) χ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := projLe p hrN) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), genBernoulli, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfib : ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ N) ↦ projLe p hrN a = b),
        (χ (projLe p hrN a) : ℚ_[p]) * (bernoulliTerm p k N a : ℚ_[p]) =
      (χ b : ℚ_[p]) * (((p : ℚ) ^ (N * k) * ∑ a ∈ Finset.univ.filter
        (fun a : ZMod (p ^ N) ↦ projLe p hrN a = b),
        (Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (p : ℚ) ^ N) : ℚ) : ℚ_[p]) := by
    rw [Rat.cast_mul, Rat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.mp ha).2, bernoulliTerm, Rat.cast_mul]
  rw [hfib, bernoulli_eval_sum_fiber hrN k b, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]; ring
private lemma sum_char_bernoulliTerm_mul_c {r c N : ℕ} (hrN : r ≤ N) (hc : Nat.Coprime c p)
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) (k : ℕ) :
    ∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) *
      (((c : ℚ) ^ (k + 1) * bernoulliTerm p k N (a * (c : ZMod (p ^ N))⁻¹) : ℚ) : ℚ_[p]) =
    (χ (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ (k + 1) * genBernoulli (k + 1) χ := by
  have huN : IsUnit (c : ZMod (p ^ N)) := (ZMod.isUnit_iff_coprime c (p ^ N)).mpr (hc.pow_right N)
  have hbij : ∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) *
        (((c : ℚ) ^ (k + 1) * bernoulliTerm p k N (a * (c : ZMod (p ^ N))⁻¹) : ℚ) : ℚ_[p]) =
      ∑ a' : ZMod (p ^ N), (χ (projLe p hrN (a' * (c : ZMod (p ^ N)))) : ℚ_[p]) *
        (((c : ℚ) ^ (k + 1) * bernoulliTerm p k N a' : ℚ) : ℚ_[p]) :=
    Finset.sum_bij (fun a _ ↦ a * (c : ZMod (p ^ N))⁻¹) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ by
        simpa [mul_assoc, ZMod.inv_mul_of_unit _ huN] using congrArg (· * (c : ZMod (p ^ N))) heq)
      (fun a' _ ↦ ⟨a' * (c : ZMod (p ^ N)), Finset.mem_univ _, by
        rw [mul_assoc, ZMod.mul_inv_of_unit _ huN, mul_one]⟩)
      (fun _ _ ↦ by rw [mul_assoc, ZMod.inv_mul_of_unit _ huN, mul_one])
  rw [hbij, ← sum_char_bernoulliTerm hrN χ k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_mul, projLe_natCast, map_mul, PadicInt.coe_mul, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast]; ring
private lemma riemannSum_diff_eq_sum_err {r c N : ℕ} (hrN : r ≤ N) (hc : Nat.Coprime c p)
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) (k : ℕ) :
    (1 - (χ (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ (k + 1)) * genBernoulli (k + 1) χ -
      ((k + 1 : ℕ) : ℚ_[p]) * (riemannSum (mazurBernoulliMeasure p c hc)
        ((charCont χ * powCont (p := p) k : C(ℤ_[p], ℤ_[p]))) N : ℚ_[p]) =
    ∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) * (bernoulliLevelErr p c k N a : ℚ_[p]) := by
  have hriem : ((k + 1 : ℕ) : ℚ_[p]) * (riemannSum (mazurBernoulliMeasure p c hc)
      ((charCont χ * powCont (p := p) k : C(ℤ_[p], ℤ_[p]))) N : ℚ_[p]) =
      ∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) *
        ((((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * mazurBernoulliRat p c N a : ℚ) : ℚ_[p]) := by
    rw [riemannSum_eq_sum_range, PadicInt.coe_sum, Finset.mul_sum, ← sum_range_pow_eq_zmod N]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [ContinuousMap.mul_apply, charCont_apply, powCont_apply, PadicInt.coe_mul,
      PadicInt.coe_pow, PadicInt.coe_natCast, coe_mazurBernoulliMeasure_level,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp ha), map_natCast,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]; ring
  rw [sub_mul, one_mul, ← sum_char_bernoulliTerm_mul_c hrN hc χ k,
    ← sum_char_bernoulliTerm hrN χ k, hriem, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [bernoulliLevelErr, Rat.cast_sub, Rat.cast_sub]; ring
/-- **Master Generalized Bernoulli Moment Formula**: for every `r : ℕ`, every Dirichlet character
`χ : DirichletCharacter ℤ_[p] (p ^ r)`, every `c` coprime to `p`, and every `k : ℕ`,
`∫_{ℤ_p} χ(x) x^k dμ_c(x) = (1 - χ(c) c^{k+1}) B_{k+1, χ} / (k + 1)`. -/
theorem integral_charCont_mul_powCont_mazurBernoulli {r c : ℕ} (hc : Nat.Coprime c p)
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) (k : ℕ) :
    ((mazurBernoulliMeasure p c hc).integral (charCont χ * powCont (p := p) k) : ℚ_[p]) =
      (1 - (χ (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ (k + 1)) *
        genBernoulli (k + 1) χ / ((k + 1 : ℕ) : ℚ_[p]) := by
  have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  suffices hmul : ((k + 1 : ℕ) : ℚ_[p]) *
      ((mazurBernoulliMeasure p c hc).integral (charCont χ * powCont (p := p) k) : ℚ_[p]) =
      (1 - (χ (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ (k + 1)) * genBernoulli (k + 1) χ by
    rw [← hmul, mul_div_cancel_left₀ _ hk0]
  have htend1 : Tendsto (fun N ↦ ((k + 1 : ℕ) : ℚ_[p]) * (riemannSum (mazurBernoulliMeasure p c hc)
      ((charCont χ * powCont (p := p) k : C(ℤ_[p], ℤ_[p]))) N : ℚ_[p])) atTop
      (𝓝 (((k + 1 : ℕ) : ℚ_[p]) * ((mazurBernoulliMeasure p c hc).integral
        (charCont χ * powCont (p := p) k) : ℚ_[p]))) :=
    ((PadicInt.isOpenEmbedding_coe.continuous.tendsto _).comp ((mazurBernoulliMeasure p c hc
      ).tendsto_riemannSum (charCont χ * powCont (p := p) k))).const_mul ((k + 1 : ℕ) : ℚ_[p])
  have htend2 : Tendsto (fun N ↦ ((k + 1 : ℕ) : ℚ_[p]) * (riemannSum (mazurBernoulliMeasure p c hc)
      ((charCont χ * powCont (p := p) k : C(ℤ_[p], ℤ_[p]))) N : ℚ_[p])) atTop
      (𝓝 ((1 - (χ (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ (k + 1)) *
        genBernoulli (k + 1) χ)) := by
    obtain ⟨C, hC0, hC⟩ := termwise_bernoulli_approx (p := p) hc k
    rw [Metric.tendsto_atTop]; intro ε hε
    have hCpos : 0 < C + 1 := by linarith
    obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p (div_pos hε hCpos)
    refine ⟨max r M, fun N hN ↦ ?_⟩
    have hrN : r ≤ N := (le_max_left r M).trans hN
    have hMN : M ≤ N := (le_max_right r M).trans hN
    rw [dist_eq_norm, norm_sub_rev, riemannSum_diff_eq_sum_err hrN hc χ k]
    have hsum_le : ‖∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) *
        (bernoulliLevelErr p c k N a : ℚ_[p])‖ ≤ C * (p : ℝ) ^ (-(N : ℤ)) :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hC0 (zpow_nonneg (by positivity) _)) fun a _ ↦ by
          rw [norm_mul, PadicInt.norm_coe]
          exact (mul_le_mul (PadicInt.norm_le_one _) (hC N a) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
    have hpN_le : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(M : ℤ)) :=
      zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)
    calc ‖∑ a : ZMod (p ^ N), (χ (projLe p hrN a) : ℚ_[p]) * (bernoulliLevelErr p c k N a : ℚ_[p])‖
        ≤ C * (p : ℝ) ^ (-(N : ℤ)) := hsum_le
      _ ≤ (C + 1) * (p : ℝ) ^ (-(M : ℤ)) := (mul_le_mul_of_nonneg_right (by linarith)
          (zpow_nonneg (by positivity) _)).trans (mul_le_mul_of_nonneg_left hpN_le hCpos.le)
      _ < ε := (mul_lt_mul_of_pos_left hM hCpos).trans_eq (mul_div_cancel₀ ε hCpos.ne')
  exact tendsto_nhds_unique htend1 htend2
/-- **Exact Unsieved Moment Formula**: `∫_{ℤ_p} x^k dμ_c = (1 - c^{k+1}) B_{k+1} / (k + 1)`. -/
theorem integral_powCont_mazurBernoulli {c : ℕ} (hc : Nat.Coprime c p) (k : ℕ) :
    ((mazurBernoulliMeasure p c hc).integral (powCont k) : ℚ_[p]) =
      (1 - (c : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) / ((k + 1 : ℕ) : ℚ_[p]) := by
  have h := integral_charCont_mul_powCont_mazurBernoulli (p := p) (r := 0) hc 1 k
  rw [charCont_one_zero, one_mul, genBernoulli_one_zero, show (c : ZMod (p ^ 0)) = 1 from
    (zmod_pow_zero_eq_zero' _).trans (zmod_pow_zero_eq_zero' (p := p) 1).symm,
    MulChar.one_apply isUnit_one, PadicInt.coe_one, one_mul] at h; exact h
/-- **Exact Sieved Moment Formula** (Euler factor `(1 - p^k)`):
`∫_{ℤ_p^×} x^k dμ_c(x) = (1 - p^k) (1 - c^{k+1}) B_{k+1} / (k + 1)`. -/
theorem integral_powCont_sieve_mazurBernoulli {c : ℕ} (hc : Nat.Coprime c p) (k : ℕ) :
    ((mazurBernoulliMeasure p c hc).sieve.integral (powCont k) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - (c : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) /
        ((k + 1 : ℕ) : ℚ_[p]) := by
  rw [PAdicMeasure.integral_sieve, ← charCont_one_one,
    integral_charCont_mul_powCont_mazurBernoulli hc 1 k, genBernoulli_one_one,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime c (p ^ 1)).mpr (hc.pow_right 1)),
    PadicInt.coe_one, one_mul]; ring
/-- **Exact Twisted Sieved Moment Formula** for `r ≥ 1` and `χ : DirichletCharacter ℤ_[p] (p ^ r)`:
`∫_{ℤ_p^×} χ(x) x^k dμ_c(x) = (1 - χ(c) c^{k+1}) B_{k+1, χ} / (k + 1)`. -/
theorem integral_charCont_mul_powCont_sieve_mazurBernoulli {r c : ℕ} (hr : 1 ≤ r)
    (hc : Nat.Coprime c p) (χ : DirichletCharacter ℤ_[p] (p ^ r)) (k : ℕ) :
    ((mazurBernoulliMeasure p c hc).sieve.integral (charCont χ * powCont k) : ℚ_[p]) =
      (1 - (χ (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ (k + 1)) *
        genBernoulli (k + 1) χ / ((k + 1 : ℕ) : ℚ_[p]) := by
  rw [PAdicMeasure.integral_sieve, ← mul_assoc, unitIndicator_mul_charCont hr χ,
    integral_charCont_mul_powCont_mazurBernoulli hc χ k]
end MazurBernoulliMoments
/-! ### Section 3: Teichmüller Character, Iwasawa Log, and `p`-Adic Mellin Transform -/
section TeichmullerLift
variable {p : ℕ} [hp : Fact p.Prime]

private lemma pow_dvd_pow_sub_pow_prime {x y : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ (n + 1) ∣ x - y) : (p : ℤ_[p]) ^ (n + 2) ∣ x ^ p - y ^ p := by
  obtain ⟨d, hd⟩ := h
  rw [show x = (p : ℤ_[p]) ^ (n + 1) * d + y by linear_combination hd, add_pow,
    Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le j)) with hj1 | hj2
  · obtain rfl : j = 0 := by omega
    simp only [zero_add, pow_one, Nat.choose_one_right]
    exact ⟨y ^ (p - 1) * d, by rw [pow_succ]; ring⟩
  · have hge : n + 2 ≤ (j + 1) * (n + 1) := by
      have : 2 * (n + 1) ≤ (j + 1) * (n + 1) := Nat.mul_le_mul_right _ hj2; omega
    exact ((by rw [mul_pow, ← pow_mul, mul_comm (n + 1) (j + 1)]; exact
      (pow_dvd_pow (p : ℤ_[p]) hge).trans (dvd_mul_right _ _) :
        (p : ℤ_[p]) ^ (n + 2) ∣ ((p : ℤ_[p]) ^ (n + 1) * d) ^ (j + 1)).trans
      ⟨y ^ (p - (j + 1)) * (p.choose (j + 1) : ℤ_[p]), by ring⟩)
private lemma pow_dvd_iter_prime_pow (x : ℤ_[p]) (n : ℕ) :
    (p : ℤ_[p]) ^ (n + 1) ∣ x ^ (p ^ (n + 1)) - x ^ (p ^ n) := by
  induction n with
  | zero => simp [p_dvd_iff_toZMod_eq_zero, map_sub, map_pow, ZMod.pow_card]
  | succ n ih => simpa [pow_succ, pow_mul] using pow_dvd_pow_sub_pow_prime ih
private lemma cauchySeq_teichmuller (x : ℤ_[p]) : CauchySeq (fun n : ℕ ↦ x ^ (p ^ n)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hstep : ∀ k ≥ N, ‖x ^ (p ^ k) - x ^ (p ^ N)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hNk ih =>
      rw [show x ^ (p ^ (k + 1)) - x ^ (p ^ N) =
        (x ^ (p ^ (k + 1)) - x ^ (p ^ k)) + (x ^ (p ^ k) - x ^ (p ^ N)) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      exact (norm_le_p_pow_neg_of_dvd (pow_dvd_iter_prime_pow x k)).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))
  rw [dist_eq_norm, show x ^ (p ^ m) - x ^ (p ^ n) =
    (x ^ (p ^ m) - x ^ (p ^ N)) - (x ^ (p ^ n) - x ^ (p ^ N)) by ring]
  exact ((norm_sub_le_max_padic _ _).trans (max_le (hstep m hm) (hstep n hn))).trans_lt hN
/-- The Teichmüller lift `ω(x) = lim_{n → ∞} x^{p^n} ∈ ℤ_[p]`. -/
@[expose] noncomputable def teichmuller (x : ℤ_[p]) : ℤ_[p] :=
  limUnder atTop (fun n : ℕ ↦ x ^ (p ^ n))
theorem tendsto_teichmuller (x : ℤ_[p]) :
    Tendsto (fun n : ℕ ↦ x ^ (p ^ n)) atTop (𝓝 (teichmuller x)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_teichmuller x)
  simpa [teichmuller, hL.limUnder_eq] using hL
lemma teichmuller_mul (x y : ℤ_[p]) : teichmuller (x * y) = teichmuller x * teichmuller y :=
  tendsto_nhds_unique (tendsto_teichmuller (x * y))
    (((tendsto_teichmuller x).mul (tendsto_teichmuller y)).congr fun _ ↦ (mul_pow x y _).symm)
@[simp] lemma teichmuller_zero : teichmuller (0 : ℤ_[p]) = 0 :=
  tendsto_nhds_unique (tendsto_teichmuller 0) <|
    (tendsto_const_nhds (x := (0 : ℤ_[p]))).congr fun n ↦
      (zero_pow (pow_ne_zero n hp.out.ne_zero)).symm
@[simp] lemma teichmuller_one : teichmuller (1 : ℤ_[p]) = 1 :=
  tendsto_nhds_unique (tendsto_teichmuller 1) <|
    (tendsto_const_nhds (x := (1 : ℤ_[p]))).congr fun _ ↦ (one_pow _).symm
lemma teichmuller_pow_p (x : ℤ_[p]) : teichmuller x ^ p = teichmuller x :=
  tendsto_nhds_unique
    (((tendsto_teichmuller x).pow p).congr fun n ↦ by dsimp; rw [← pow_mul, ← pow_succ])
    ((tendsto_teichmuller x).comp (tendsto_add_atTop_nat 1))
lemma toZMod_teichmuller (x : ℤ_[p]) : PadicInt.toZMod (teichmuller x) = PadicInt.toZMod x := by
  have hnorm : ‖teichmuller x - x‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) :=
    le_of_tendsto ((tendsto_teichmuller x).sub tendsto_const_nhds).norm
      (Eventually.of_forall fun n ↦ norm_le_p_pow_neg_of_dvd (by
        rw [pow_one, p_dvd_iff_toZMod_eq_zero, map_sub, map_pow, sub_eq_zero]
        induction n with | zero => simp | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one, Ideal.mem_span_singleton,
    p_dvd_iff_toZMod_eq_zero, map_sub, sub_eq_zero] at hnorm; exact hnorm
lemma teichmuller_eq_of_toZMod_eq {x y : ℤ_[p]} (h : PadicInt.toZMod x = PadicInt.toZMod y) :
    teichmuller x = teichmuller y := by
  have hdvd : ∀ n : ℕ, (p : ℤ_[p]) ^ (n + 1) ∣ x ^ (p ^ n) - y ^ (p ^ n) := fun n ↦ by
    induction n with
    | zero => simp [p_dvd_iff_toZMod_eq_zero, map_sub, h]
    | succ n ih => simpa [pow_succ, pow_mul] using pow_dvd_pow_sub_pow_prime ih
  have hdiff : Tendsto (fun n : ℕ ↦ x ^ (p ^ n) - y ^ (p ^ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
    exact ((norm_le_p_pow_neg_of_dvd (hdvd n)).trans
      (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hN
  exact sub_eq_zero.mp
    (tendsto_nhds_unique ((tendsto_teichmuller x).sub (tendsto_teichmuller y)) hdiff)
lemma teichmuller_pow_p_sub_one {x : ℤ_[p]} (hx : ¬ ((p : ℤ_[p]) ∣ x)) :
    teichmuller x ^ (p - 1) = 1 := by
  have hne : teichmuller x ≠ 0 := fun h0 ↦ hx <| p_dvd_iff_toZMod_eq_zero.mpr <| by
    have hz := toZMod_teichmuller x; rw [h0, map_zero] at hz; exact hz.symm
  have hmul : teichmuller x * (teichmuller x ^ (p - 1) - 1) = 0 := by
    rw [mul_sub, mul_one, mul_comm, ← pow_succ, Nat.sub_add_cancel hp.out.one_le,
      teichmuller_pow_p, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
end TeichmullerLift
/-- The canonical Teichmüller Dirichlet character `ω : DirichletCharacter ℤ_[p] p`. -/
@[expose] noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] :
    DirichletCharacter ℤ_[p] p where
  toFun a := teichmuller (a.val : ℤ_[p])
  map_one' := by rw [← teichmuller_one (p := p)]; exact teichmuller_eq_of_toZMod_eq (by simp)
  map_mul' a b := by
    rw [← teichmuller_mul]; exact teichmuller_eq_of_toZMod_eq (by simp [map_mul])
  map_nonunit' a ha := by
    have ha0 : a = 0 := by by_contra hne; exact ha (IsUnit.mk0 a hne)
    simp [ha0]
/-- The Teichmüller character viewed at modulus `p ^ 1`. -/
@[expose] noncomputable def teichmullerCharPow (p : ℕ) [Fact p.Prime] :
    DirichletCharacter ℤ_[p] (p ^ 1) :=
  DirichletCharacter.changeLevel (by simp) (teichmullerChar p)
section TeichmullerAndMellin
variable {p : ℕ} [hp : Fact p.Prime]
lemma teichmullerChar_toZMod (x : ℤ_[p]) :
    teichmullerChar p (PadicInt.toZMod x) = teichmuller x :=
  teichmuller_eq_of_toZMod_eq (by rw [map_natCast, ZMod.natCast_zmod_val])
lemma charCont_teichmullerCharPow (x : ℤ_[p]) :
    charCont (teichmullerCharPow p) x = teichmuller x := by
  have h1 : PadicInt.toZModPow 1 x = ((PadicInt.toZMod x).val : ZMod (p ^ 1)) := by
    have hsp := PadicInt.toZMod_spec x
    rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero] at hsp
    simpa [ZMod.cast_eq_val] using hsp
  rw [charCont_apply]
  by_cases hu : IsUnit (PadicInt.toZModPow 1 x)
  · rw [← hu.unit_spec, teichmullerCharPow,
      DirichletCharacter.changeLevel_eq_cast_of_dvd (teichmullerChar p) (by simp) hu.unit,
      hu.unit_spec, h1, ZMod.cast_natCast (by simp : p ∣ p ^ 1), ZMod.natCast_zmod_val,
      teichmullerChar_toZMod]
  · have htoz : PadicInt.toZMod x = 0 := p_dvd_iff_toZMod_eq_zero.mp (by
      by_contra hndvd; exact hu ((isUnit_toZModPow_iff le_rfl x).mpr hndvd))
    rw [MulChar.map_nonunit _ hu, ← teichmullerChar_toZMod, htoz, MulChar.map_zero]
/-- Principal-unit projection `⟨x⟩ = x * ω(x)^{-1} ∈ 1 + p ℤ_p` on `ℤ_p^×` (`1` on `p ℤ_p`). -/
@[expose] noncomputable def principalUnit (x : ℤ_[p]) : ℤ_[p] :=
  if PadicInt.toZMod x = 0 then 1 else x * teichmuller x ^ (p - 2)
lemma dvd_principalUnit_sub_one (x : ℤ_[p]) : (p : ℤ_[p]) ∣ principalUnit x - 1 := by
  rw [p_dvd_iff_toZMod_eq_zero, map_sub, map_one, sub_eq_zero, principalUnit]
  by_cases h0 : PadicInt.toZMod x = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, map_mul, map_pow, toZMod_teichmuller]
    rw [mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by have := hp.out.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one h0
lemma teichmuller_mul_principalUnit {x : ℤ_[p]} (hx : ¬ ((p : ℤ_[p]) ∣ x)) :
    teichmuller x * principalUnit x = x := by
  simp only [principalUnit, p_dvd_iff_toZMod_eq_zero.not.mp hx, ↓reduceIte]
  rw [mul_left_comm, mul_comm (teichmuller x), ← pow_succ,
    show p - 2 + 1 = p - 1 by have := hp.out.two_le; omega, teichmuller_pow_p_sub_one hx, mul_one]
lemma principalUnit_mul {x y : ℤ_[p]} (hx : ¬ ((p : ℤ_[p]) ∣ x)) (hy : ¬ ((p : ℤ_[p]) ∣ y)) :
    principalUnit (x * y) = principalUnit x * principalUnit y := by
  have hnx := p_dvd_iff_toZMod_eq_zero.not.mp hx; have hny := p_dvd_iff_toZMod_eq_zero.not.mp hy
  simp only [principalUnit, hnx, hny, show PadicInt.toZMod (x * y) ≠ 0 by
    rw [map_mul]; exact mul_ne_zero hnx hny, ↓reduceIte, teichmuller_mul, mul_pow]; ring
lemma continuous_principalUnit : Continuous (principalUnit (p := p)) := by
  have hteich : Continuous (teichmuller (p := p)) := by
    rw [show (teichmuller (p := p)) = fun x ↦ charCont (teichmullerCharPow p) x from
      funext fun x ↦ (charCont_teichmullerCharPow x).symm]
    exact (charCont (teichmullerCharPow p)).continuous
  have heq : (principalUnit (p := p)) =
      fun x ↦ (1 - unitIndicator x) + unitIndicator x * (x * teichmuller x ^ (p - 2)) := by
    funext x
    have h1 : PadicInt.toZModPow 1 x = 0 ↔ PadicInt.toZMod x = 0 := by
      rw [← RingHom.mem_ker, ← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.ker_toZMod,
        PadicInt.maximalIdeal_eq_span_p, pow_one]
    simp only [principalUnit, unitIndicator_apply, h1]
    by_cases h0 : PadicInt.toZMod x = 0 <;> simp [h0]
  rw [heq]; exact (continuous_const.sub unitIndicator.continuous).add
    (unitIndicator.continuous.mul (continuous_id.mul (hteich.pow (p - 2))))
/-- `p`-adic exponentiation `z ^ s = ∑_{n=0}^∞ C(s, n) (z - 1)^n` for `z ∈ 1 + p ℤ_p`, `s ∈ ℤ_p`. -/
@[expose] noncomputable def principalUnitPow (z s : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, mahler n s * (z - 1) ^ n
private lemma norm_mahler_mul_pow_le {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1) (s : ℤ_[p]) (n : ℕ) :
    ‖mahler n s * (z - 1) ^ n‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have hz1 : ‖z - 1‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := norm_le_p_pow_neg_of_dvd (by simpa using hz)
  rw [norm_mul, norm_pow]
  calc ‖mahler n s‖ * ‖z - 1‖ ^ n
      ≤ 1 * ((p : ℝ) ^ (-((1 : ℕ) : ℤ))) ^ n :=
        mul_le_mul (PadicInt.norm_le_one _) (pow_le_pow_left₀ (norm_nonneg _) hz1 n)
          (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = (p : ℝ) ^ (-(n : ℤ)) := by rw [one_mul, ← zpow_natCast, ← zpow_mul]; simp
lemma summable_principalUnitPow {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1) (s : ℤ_[p]) :
    Summable (fun n : ℕ ↦ mahler n s * (z - 1) ^ n) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
  exact ((norm_mahler_mul_pow_le hz s n).trans
    (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hN
lemma principalUnitPow_natCast (z : ℤ_[p]) (m : ℕ) :
    principalUnitPow z (m : ℤ_[p]) = z ^ m := by
  rw [principalUnitPow, tsum_eq_sum (s := Finset.range (m + 1)) (fun n hn ↦ by
    have hlt : m < n := Nat.lt_of_not_ge (fun h ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    rw [mahler_natCast_eq, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul])]
  rw [show z ^ m = ((z - 1) + 1) ^ m by ring, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mahler_natCast_eq, one_pow, mul_one, mul_comm]
private lemma norm_principalUnitPow_sub_partialSum_le {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1)
    (s : ℤ_[p]) (N : ℕ) :
    ‖principalUnitPow z s - ∑ k ∈ Finset.range N, mahler k s * (z - 1) ^ k‖ ≤
      (p : ℝ) ^ (-(N : ℤ)) := by
  rw [principalUnitPow, sub_eq_of_eq_add'
    ((summable_principalUnitPow hz s).sum_add_tsum_nat_add N).symm]
  have hts : Summable (fun k : ℕ ↦ mahler (k + N) s * (z - 1) ^ (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_principalUnitPow hz s)
  exact le_of_tendsto hts.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun _ ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (by positivity) _)
      fun k _ ↦ (norm_mahler_mul_pow_le hz s (k + N)).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)))
private lemma continuous_principalUnitPow_comp {X : Type*} [TopologicalSpace X]
    {z s : X → ℤ_[p]} (hz_cont : Continuous z) (hs_cont : Continuous s)
    (hz : ∀ x, (p : ℤ_[p]) ∣ z x - 1) : Continuous (fun x ↦ principalUnitPow (z x) (s x)) := by
  have hcont_sum : ∀ M : ℕ,
      Continuous (fun y ↦ ∑ k ∈ Finset.range M, mahler k (s y) * (z y - 1) ^ k) := fun M ↦ by
    induction M with
    | zero => simpa using continuous_const
    | succ M ih =>
      rw [show (fun y ↦ ∑ k ∈ Finset.range (M + 1), mahler k (s y) * (z y - 1) ^ k) = fun y ↦
        (∑ k ∈ Finset.range M, mahler k (s y) * (z y - 1) ^ k) + mahler M (s y) * (z y - 1) ^ M from
        funext fun y ↦ Finset.sum_range_succ _ M]
      exact ih.add (((mahler M).continuous.comp hs_cont).mul ((hz_cont.sub continuous_const).pow M))
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  let g : X → ℤ_[p] := fun y ↦ ∑ k ∈ Finset.range N, mahler k (s y) * (z y - 1) ^ k
  filter_upwards [(Metric.continuousAt_iff'.mp ((hcont_sum N).continuousAt (x := x))) ε hε]
    with y hy
  rw [dist_eq_norm, show principalUnitPow (z y) (s y) - principalUnitPow (z x) (s x) =
    ((principalUnitPow (z y) (s y) - g y) + (g y - g x)) -
      (principalUnitPow (z x) (s x) - g x) by ring]
  refine (norm_sub_le_max_padic _ _).trans_lt (max_lt ?_
    ((norm_principalUnitPow_sub_partialSum_le (hz x) (s x) N).trans_lt hN))
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    ((norm_principalUnitPow_sub_partialSum_le (hz y) (s y) N).trans_lt hN)
    (by simpa [dist_eq_norm, g] using hy))
lemma continuous_principalUnitPow_snd {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1) :
    Continuous (fun s : ℤ_[p] ↦ principalUnitPow z s) :=
  continuous_principalUnitPow_comp continuous_const continuous_id (fun _ ↦ hz)
lemma continuous_principalUnitPow_fst (s : ℤ_[p]) :
    Continuous (fun x : ℤ_[p] ↦ principalUnitPow (principalUnit x) s) :=
  continuous_principalUnitPow_comp continuous_principalUnit continuous_const
    dvd_principalUnit_sub_one
lemma dvd_principalUnitPow_sub_one {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1) (s : ℤ_[p]) :
    (p : ℤ_[p]) ∣ principalUnitPow z s - 1 := by
  rw [← Ideal.mem_span_singleton, ← pow_one (p : ℤ_[p]), ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa [Finset.sum_range_one, mahler_apply] using norm_principalUnitPow_sub_partialSum_le hz s 1
lemma principalUnitPow_zero (z : ℤ_[p]) : principalUnitPow z 0 = 1 := by
  simpa using principalUnitPow_natCast z 0
lemma principalUnitPow_one (z : ℤ_[p]) : principalUnitPow z 1 = z := by
  simpa using principalUnitPow_natCast z 1
lemma principalUnitPow_add {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1) (s t : ℤ_[p]) :
    principalUnitPow z (s + t) = principalUnitPow z s * principalUnitPow z t := by
  have h1 : ∀ m : ℕ, ∀ u : ℤ_[p], principalUnitPow z ((m : ℤ_[p]) + u) =
      principalUnitPow z (m : ℤ_[p]) * principalUnitPow z u := fun m ↦
    congrFun (PadicInt.denseRange_natCast.equalizer
      ((continuous_principalUnitPow_snd hz).comp (continuous_const.add continuous_id))
      (continuous_const.mul (continuous_principalUnitPow_snd hz)) (funext fun n ↦ by
        dsimp; rw [← Nat.cast_add, principalUnitPow_natCast, principalUnitPow_natCast,
          principalUnitPow_natCast, pow_add]))
  exact congrFun (PadicInt.denseRange_natCast.equalizer
    ((continuous_principalUnitPow_snd hz).comp (continuous_id.add continuous_const))
    ((continuous_principalUnitPow_snd hz).mul continuous_const) (funext fun m ↦ h1 m t)) s
lemma principalUnitPow_mul {z : ℤ_[p]} (hz : (p : ℤ_[p]) ∣ z - 1) (s t : ℤ_[p]) :
    principalUnitPow z (s * t) = principalUnitPow (principalUnitPow z s) t := by
  refine congrFun (PadicInt.denseRange_natCast.equalizer
    ((continuous_principalUnitPow_snd hz).comp (continuous_const.mul continuous_id))
    (continuous_principalUnitPow_snd (dvd_principalUnitPow_sub_one hz s)) (funext fun m ↦ ?_)) t
  dsimp; rw [principalUnitPow_natCast]
  induction m with | zero => simp [principalUnitPow_zero] | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one, principalUnitPow_add hz, ih, pow_succ]
lemma principalUnitPow_base_mul {z₁ z₂ : ℤ_[p]} (hz₁ : (p : ℤ_[p]) ∣ z₁ - 1)
    (hz₂ : (p : ℤ_[p]) ∣ z₂ - 1) (s : ℤ_[p]) :
    principalUnitPow (z₁ * z₂) s = principalUnitPow z₁ s * principalUnitPow z₂ s := by
  have hz12 : (p : ℤ_[p]) ∣ z₁ * z₂ - 1 := by
    rw [show z₁ * z₂ - 1 = (z₁ - 1) * z₂ + (z₂ - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hz₁ z₂) hz₂
  exact congrFun (PadicInt.denseRange_natCast.equalizer (continuous_principalUnitPow_snd hz12)
    ((continuous_principalUnitPow_snd hz₁).mul (continuous_principalUnitPow_snd hz₂))
    (funext fun m ↦ by dsimp; rw [principalUnitPow_natCast, principalUnitPow_natCast,
      principalUnitPow_natCast, mul_pow])) s
/-- Continuous map `x ↦ ⟨x⟩ ^ s` on `ℤ_[p]`. -/
@[expose] noncomputable def principalUnitPowCont (s : ℤ_[p]) : C(ℤ_[p], ℤ_[p]) :=
  ⟨fun x ↦ principalUnitPow (principalUnit x) s, continuous_principalUnitPow_fst s⟩
@[simp] lemma principalUnitPowCont_apply (s x : ℤ_[p]) :
    principalUnitPowCont s x = principalUnitPow (principalUnit x) s := rfl
/-- Evaluation of `F ∈ ℤ_[p]⟦X⟧` at `t ∈ p ℤ_[p]` via `∑' n, F_n t^n`. -/
@[expose] noncomputable def evalPowerSeries (F : PowerSeries ℤ_[p]) (t : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, F.coeff n * t ^ n
/-- Fundamental evaluation identity for the Mahler–Amice transform: for `p ∣ t`,
`evalPowerSeries (amiceTransform μ) t = ∫_{ℤ_p} (1 + t)^x dμ(x)`. -/
theorem evalPowerSeries_amiceTransform (μ : PAdicMeasure p ℤ_[p]) {t : ℤ_[p]}
    (ht : (p : ℤ_[p]) ∣ t) :
    evalPowerSeries (amiceTransform μ) t =
      μ.integral ⟨fun x ↦ principalUnitPow (1 + t) x,
        continuous_principalUnitPow_snd (by simpa using ht)⟩ := by
  have h1t : (p : ℤ_[p]) ∣ (1 + t) - 1 := by simpa using ht
  let g : ℕ → C(ℤ_[p], ℤ_[p]) := fun n ↦ (t ^ n) • mahler n
  have hsum_g : Summable g := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
    have htn : ‖t ^ n‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
      norm_le_p_pow_neg_of_dvd (pow_dvd_pow_of_dvd ht n)
    have hgn : ‖g n‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
      (ContinuousMap.norm_le _ (zpow_nonneg (by positivity) _)).mpr fun x ↦ by
        simp only [g, ContinuousMap.smul_apply, smul_eq_mul, norm_mul]
        exact (mul_le_mul htn (PadicInt.norm_le_one _) (norm_nonneg _)
          (zpow_nonneg (by positivity) _)).trans_eq (mul_one _)
    exact (hgn.trans (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hN
  have htsum_eq : (∑' n, g n) = ⟨fun x ↦ principalUnitPow (1 + t) x,
      continuous_principalUnitPow_snd h1t⟩ := ContinuousMap.ext fun x ↦ by
    simpa [g, principalUnitPow, mul_comm] using (hsum_g.hasSum.map (ContinuousMap.evalCLM ℤ_[p] x)
      (ContinuousMap.evalCLM ℤ_[p] x).continuous).tsum_eq.symm
  rw [← htsum_eq, μ.integral_tsum hsum_g, evalPowerSeries]
  exact tsum_congr fun n ↦ by
    rw [coeff_amiceTransform, show μ.integral (g n) = t ^ n * μ.integral (mahler n) from
      μ.integral_smul (t ^ n) (mahler n), mul_comm]
private lemma one_add_p_pow_prime_pow (hp_odd : p ≠ 2) (n : ℕ) :
    ∃ v : ℤ_[p], ¬ ((p : ℤ_[p]) ∣ v) ∧
      (1 + (p : ℤ_[p])) ^ (p ^ n) = 1 + (p : ℤ_[p]) ^ (n + 1) * v := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  induction n with
  | zero => exact ⟨1, by simp [p_dvd_iff_toZMod_eq_zero], by simp⟩
  | succ n ih =>
    rcases ih with ⟨v, hv, hpow⟩
    have hbin : (1 + (p : ℤ_[p]) ^ (n + 1) * v) ^ p = 1 + (p : ℤ_[p]) ^ (n + 2) * v +
        ∑ i ∈ Finset.Ico 2 (p + 1), ((p : ℤ_[p]) ^ (n + 1) * v) ^ i * (p.choose i : ℤ_[p]) := by
      rw [add_comm 1, add_pow, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ p + 1),
        show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide),
        show ∑ i ∈ Finset.Ico 2 (p + 1), ((p : ℤ_[p]) ^ (n + 1) * v) ^ i * 1 ^ (p - i) *
          (p.choose i : ℤ_[p]) = ∑ i ∈ Finset.Ico 2 (p + 1),
            ((p : ℤ_[p]) ^ (n + 1) * v) ^ i * (p.choose i : ℤ_[p]) from
          Finset.sum_congr rfl fun _ _ ↦ by simp]
      simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
        Nat.choose_one_right, pow_succ]; ring
    have hdvd_tail : (p : ℤ_[p]) ^ (n + 3) ∣
        ∑ i ∈ Finset.Ico 2 (p + 1), ((p : ℤ_[p]) ^ (n + 1) * v) ^ i * (p.choose i : ℤ_[p]) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      rw [mul_pow, ← pow_mul]
      rcases eq_or_lt_of_le hip with hieq | hilt
      · rw [hieq]; exact (pow_dvd_pow (p : ℤ_[p]) (show n + 3 ≤ (n + 1) * p by
          have : (n + 1) * 3 ≤ (n + 1) * p := Nat.mul_le_mul_left _ hp3; omega)).trans
          ⟨v ^ p * (p.choose p : ℤ_[p]), by ring⟩
      · have hdvd_c : (p : ℤ_[p]) ∣ (p.choose i : ℤ_[p]) :=
          Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self hp.out (by omega) hilt)
        have hexp : n + 2 ≤ (n + 1) * i := by
          have : (n + 1) * 2 ≤ (n + 1) * i := Nat.mul_le_mul_left _ hi2; omega
        exact (by rw [pow_succ]; exact mul_dvd_mul (pow_dvd_pow (p : ℤ_[p]) hexp) hdvd_c :
          (p : ℤ_[p]) ^ (n + 3) ∣ (p : ℤ_[p]) ^ ((n + 1) * i) * (p.choose i : ℤ_[p])).trans
          ⟨v ^ i, by ring⟩
    obtain ⟨w, hw⟩ := hdvd_tail
    refine ⟨v + (p : ℤ_[p]) * w, fun hd ↦ hv (by simpa using dvd_sub hd (dvd_mul_right _ w)), ?_⟩
    rw [pow_succ, pow_mul, hpow, hbin, hw, pow_succ (p : ℤ_[p]) (n + 2)]; ring
/-- For any odd prime `p`, `s ↦ (1 + p) ^ s` is a bijection `ℤ_[p] → 1 + p ℤ_[p]`. -/
theorem bijective_expOneAddP (hp_odd : p ≠ 2) :
    Function.Bijective
      (fun s : ℤ_[p] ↦ (⟨principalUnitPow (1 + (p : ℤ_[p])) s,
        dvd_principalUnitPow_sub_one (by simp) s⟩ : {z : ℤ_[p] // (p : ℤ_[p]) ∣ z - 1})) := by
  have hp1 : (p : ℤ_[p]) ∣ (1 + (p : ℤ_[p])) - 1 := by simp
  constructor
  · intro s₁ s₂ heq
    have hval : principalUnitPow (1 + (p : ℤ_[p])) s₁ = principalUnitPow (1 + (p : ℤ_[p])) s₂ :=
      congrArg Subtype.val heq
    set t : ℤ_[p] := s₁ - s₂
    have ht1 : principalUnitPow (1 + (p : ℤ_[p])) t = 1 := by
      have hadd := principalUnitPow_add hp1 t s₂; rw [sub_add_cancel, hval] at hadd
      have hne : principalUnitPow (1 + (p : ℤ_[p])) s₂ ≠ 0 := fun h0 ↦ by
        have h1 : principalUnitPow (1 + (p : ℤ_[p])) (s₂ + -s₂) = 1 := by
          rw [add_neg_cancel, principalUnitPow_zero]
        rw [principalUnitPow_add hp1, h0, zero_mul] at h1; exact zero_ne_one h1
      exact mul_right_cancel₀ hne (by rw [one_mul]; exact hadd.symm)
    by_contra hne; have ht0 : t ≠ 0 := sub_ne_zero.mpr hne
    set k : ℕ := t.valuation; set u : ℤ_[p] := (PadicInt.unitCoeff ht0 : ℤ_[p])
    have ht_eq : t = (p : ℤ_[p]) ^ k * u := by rw [mul_comm]; exact PadicInt.unitCoeff_spec ht0
    have hnu : ¬ ((p : ℤ_[p]) ∣ u) := fun hd ↦ by
      have hle : ‖u‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := norm_le_p_pow_neg_of_dvd (by simpa using hd)
      rw [PadicInt.norm_units (PadicInt.unitCoeff ht0), Nat.cast_one, zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt); linarith
    obtain ⟨v, hv, hpow⟩ := one_add_p_pow_prime_pow (p := p) hp_odd k
    set z0 : ℤ_[p] := 1 + (p : ℤ_[p]) ^ (k + 1) * v
    have hz0_sub : z0 - 1 = (p : ℤ_[p]) ^ (k + 1) * v := add_sub_cancel_left 1 _
    have hzk : (p : ℤ_[p]) ∣ z0 - 1 := by
      rw [hz0_sub, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hft : principalUnitPow z0 u = 1 := by
      rw [← ht1, ht_eq, principalUnitPow_mul hp1,
        show (p : ℤ_[p]) ^ k = ((p ^ k : ℕ) : ℤ_[p]) by push_cast; rfl,
        principalUnitPow_natCast, hpow]
    have hsplit := (summable_principalUnitPow hzk u).sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, mahler_apply,
      Ring.choose_zero_right, mahler_apply, Ring.choose_one_right, ← principalUnitPow, hft]
      at hsplit
    have hts : Summable (fun m : ℕ ↦ mahler (m + 2) u * (z0 - 1) ^ (m + 2)) :=
      (summable_nat_add_iff 2).mpr (summable_principalUnitPow hzk u)
    have htail_le : ‖∑' m : ℕ, mahler (m + 2) u * (z0 - 1) ^ (m + 2)‖ ≤
        (p : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) :=
      le_of_tendsto hts.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun _ ↦
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (by positivity) _)
          fun m _ ↦ norm_le_p_pow_neg_of_dvd (by
            rw [hz0_sub, mul_pow, ← pow_mul]
            have hexp : k + 2 ≤ (k + 1) * (m + 2) := by
              have : (k + 1) * 2 ≤ (k + 1) * (m + 2) := Nat.mul_le_mul_left _ (by omega); omega
            exact (pow_dvd_pow (p : ℤ_[p]) hexp).trans ⟨mahler (m + 2) u * v ^ (m + 2), by ring⟩))
    have hdvd_uv : (p : ℤ_[p]) ^ (k + 2) ∣ u * (z0 - 1) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
        show u * (z0 - 1) = -(∑' m : ℕ, mahler (m + 2) u * (z0 - 1) ^ (m + 2)) by
          linear_combination hsplit, norm_neg]; exact htail_le
    have hp_dvd_uv : (p : ℤ_[p]) ∣ u * v := by
      obtain ⟨w, hw⟩ := hdvd_uv; rw [hz0_sub, pow_succ] at hw
      exact ⟨w, mul_left_cancel₀ (pow_ne_zero (k + 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
        (by linear_combination hw)⟩
    have htoZ : PadicInt.toZMod u * PadicInt.toZMod v = 0 := by
      rw [← map_mul, ← p_dvd_iff_toZMod_eq_zero]; exact hp_dvd_uv
    rcases mul_eq_zero.mp htoZ with hu0 | hv0
    · exact hnu (p_dvd_iff_toZMod_eq_zero.mpr hu0)
    · exact hv (p_dvd_iff_toZMod_eq_zero.mpr hv0)
  · rintro ⟨z, hz⟩
    let f : ℤ_[p] → ℤ_[p] := fun s ↦ principalUnitPow (1 + (p : ℤ_[p])) s
    have hclosed : IsClosed (Set.range f) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image (continuous_principalUnitPow_snd hp1)).isClosed
    have happrox : ∀ N : ℕ, ∃ m : ℕ, (p : ℤ_[p]) ^ (N + 1) ∣ z - (1 + (p : ℤ_[p])) ^ m := fun N ↦ by
      induction N with
      | zero => exact ⟨0, by simpa using hz⟩
      | succ N ih =>
        rcases ih with ⟨m, ⟨d, hd⟩⟩
        obtain ⟨v, hv, hpow⟩ := one_add_p_pow_prime_pow (p := p) hp_odd N
        have hv_ne : PadicInt.toZMod v ≠ 0 := p_dvd_iff_toZMod_eq_zero.not.mp hv
        have h1p_ne : PadicInt.toZMod ((1 + (p : ℤ_[p])) ^ m) ≠ 0 := by
          simp [map_pow, map_add, map_one, map_natCast]
        let a : ℕ := (PadicInt.toZMod d * (PadicInt.toZMod ((1 + (p : ℤ_[p])) ^ m))⁻¹ *
          (PadicInt.toZMod v)⁻¹).val
        refine ⟨m + p ^ N * a, ?_⟩
        rw [pow_add (1 + (p : ℤ_[p])), pow_mul (1 + (p : ℤ_[p])), hpow]
        set y : ℤ_[p] := (p : ℤ_[p]) ^ (N + 1) * v
        have hbin : ∀ j : ℕ, (p : ℤ_[p]) ^ (N + 2) ∣ (1 + y) ^ j - (1 + (j : ℤ_[p]) * y) := by
          intro j; induction j with
          | zero => simp
          | succ j ihj =>
            rw [show (1 + y) ^ (j + 1) - (1 + ((j + 1 : ℕ) : ℤ_[p]) * y) =
                (1 + y) * ((1 + y) ^ j - (1 + (j : ℤ_[p]) * y)) + (j : ℤ_[p]) * y ^ 2 by
              push_cast; rw [pow_succ]; ring]
            refine dvd_add (dvd_mul_of_dvd_right ihj _) (dvd_mul_of_dvd_right ?_ _)
            rw [show y = (p : ℤ_[p]) ^ (N + 1) * v from rfl, mul_pow, ← pow_mul]
            exact (pow_dvd_pow (p : ℤ_[p]) (by omega)).trans (dvd_mul_right _ _)
        have hcong : (p : ℤ_[p]) ∣ d - (1 + (p : ℤ_[p])) ^ m * ((a : ℤ_[p]) * v) := by
          rw [p_dvd_iff_toZMod_eq_zero, map_sub, map_mul, map_mul, map_natCast,
            ZMod.natCast_zmod_val,
            show PadicInt.toZMod ((1 + (p : ℤ_[p])) ^ m) * (PadicInt.toZMod d *
                (PadicInt.toZMod ((1 + (p : ℤ_[p])) ^ m))⁻¹ * (PadicInt.toZMod v)⁻¹ *
                PadicInt.toZMod v) = PadicInt.toZMod d by
              rw [mul_assoc _ _ (PadicInt.toZMod v), inv_mul_cancel₀ hv_ne, mul_one, mul_left_comm,
                mul_inv_cancel₀ h1p_ne, mul_one], sub_self]
        rw [show z - (1 + (p : ℤ_[p])) ^ m * (1 + y) ^ a =
            (p : ℤ_[p]) ^ (N + 1) * (d - (1 + (p : ℤ_[p])) ^ m * ((a : ℤ_[p]) * v)) -
              (1 + (p : ℤ_[p])) ^ m * ((1 + y) ^ a - (1 + (a : ℤ_[p]) * y)) by
          have hz_eq : z = (1 + (p : ℤ_[p])) ^ m + (p : ℤ_[p]) ^ (N + 1) * d := by
            linear_combination hd
          rw [hz_eq, show y = (p : ℤ_[p]) ^ (N + 1) * v from rfl]; ring]
        exact dvd_sub (by rw [pow_succ]; exact mul_dvd_mul_left _ hcong)
          (dvd_mul_of_dvd_right (hbin a) _)
    have hz_mem : z ∈ closure (Set.range f) := by
      rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
      obtain ⟨m, hm⟩ := happrox N; refine ⟨f (m : ℤ_[p]), ⟨(m : ℤ_[p]), rfl⟩, ?_⟩
      rw [dist_eq_norm, show f (m : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ m from
        principalUnitPow_natCast _ m]
      exact ((norm_le_p_pow_neg_of_dvd hm).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hN
    rw [hclosed.closure_eq] at hz_mem; rcases hz_mem with ⟨s, hs⟩; exact ⟨s, Subtype.ext hs⟩
/-- Canonical topological isomorphism `s ↦ (1 + p) ^ s` from `ℤ_[p]` onto `1 + p ℤ_[p]`. -/
@[expose] noncomputable def expOneAddPHom (hp_odd : p ≠ 2) :
    ℤ_[p] ≃ₜ {z : ℤ_[p] // (p : ℤ_[p]) ∣ z - 1} :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_expOneAddP (p := p) hp_odd))
    (Continuous.subtype_mk (continuous_principalUnitPow_snd (by simp)) _)
/-- Continuous Iwasawa logarithm `x ↦ log_{1+p}(⟨x⟩)` on `ℤ_[p]` for an odd prime `p`. -/
@[expose] noncomputable def iwasawaLogUnitCont (hp_odd : p ≠ 2) : C(ℤ_[p], ℤ_[p]) :=
  ⟨fun x ↦ (expOneAddPHom hp_odd).symm ⟨principalUnit x, dvd_principalUnit_sub_one x⟩,
    (expOneAddPHom hp_odd).symm.continuous.comp
      (Continuous.subtype_mk continuous_principalUnit _)⟩
lemma principalUnitPow_oneAddP_iwasawaLog (hp_odd : p ≠ 2) (x : ℤ_[p]) :
    principalUnitPow (1 + (p : ℤ_[p])) (iwasawaLogUnitCont hp_odd x) = principalUnit x :=
  congrArg Subtype.val ((expOneAddPHom hp_odd).apply_symm_apply
    ⟨principalUnit x, dvd_principalUnit_sub_one x⟩)
/-- **`p`-Adic Mellin Transform**: `L_p(s, χ) = ∫_{ℤ_p^×} ⟨x⟩^s χ(x) dμ(x)`. -/
@[expose] noncomputable def mellinTransform {r : ℕ} (μ : PAdicMeasure p ℤ_[p])
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) (s : ℤ_[p]) : ℤ_[p] :=
  μ.sieve.integral (principalUnitPowCont s * charCont χ)
/-- Iwasawa power series `F_{μ, χ}(T) ∈ ℤ_[p]⟦X⟧` representing `mellinTransform μ χ s` at
`T = (1 + p)^s - 1`. -/
@[expose] noncomputable def mellinPowerSeries {r : ℕ} (hp_odd : p ≠ 2) (μ : PAdicMeasure p ℤ_[p])
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) : PowerSeries ℤ_[p] :=
  amiceTransform ((μ.sieve.twist (charCont χ)).pushforward (iwasawaLogUnitCont hp_odd))
/-- **Iwasawa Power-Series Representation of the `p`-Adic Mellin Transform**:
`∫_{ℤ_p^×} ⟨x⟩^s χ(x) dμ(x) = F_{μ, χ}((1 + p)^s - 1)`. -/
theorem mellinTransform_eq_evalPowerSeries {r : ℕ} (hp_odd : p ≠ 2) (μ : PAdicMeasure p ℤ_[p])
    (χ : DirichletCharacter ℤ_[p] (p ^ r)) (s : ℤ_[p]) :
    mellinTransform μ χ s = evalPowerSeries (mellinPowerSeries hp_odd μ χ)
        (principalUnitPow (1 + (p : ℤ_[p])) s - 1) := by
  have hp1 : (p : ℤ_[p]) ∣ (1 + (p : ℤ_[p])) - 1 := by simp
  rw [mellinPowerSeries, evalPowerSeries_amiceTransform _ (dvd_principalUnitPow_sub_one hp1 s),
    PAdicMeasure.integral_pushforward, PAdicMeasure.integral_twist, mellinTransform]
  congr 1; apply ContinuousMap.ext; intro x
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, principalUnitPowCont_apply,
    ContinuousMap.coe_mk, add_sub_cancel]
  rw [← principalUnitPow_mul hp1, mul_comm s, principalUnitPow_mul hp1,
    principalUnitPow_oneAddP_iwasawaLog hp_odd x, mul_comm]
/-- **`c`-Regularized Kubota–Leopoldt / Mazur `p`-adic `L`-function** for an odd prime `p ≠ 2`,
`r ≥ 1`, `c` coprime to `p`: `L_p^{(c)}(s, χ) = -F_{μ_c, χ ω^{-1}}((1 + p)^{-s} - 1)`
(equivalently `- ∫_{ℤ_p^×} ⟨x⟩^{-s} χ(x) ω(x)^{-1} dμ_c(x)`). -/
@[expose] noncomputable def padicLFunctionRegularized {r c : ℕ} (hp_odd : p ≠ 2) (hr : 1 ≤ r)
    (hc : Nat.Coprime c p) (χ : DirichletCharacter ℤ_[p] (p ^ r)) (s : ℤ_[p]) : ℤ_[p] :=
  -evalPowerSeries (mellinPowerSeries hp_odd (mazurBernoulliMeasure p c hc)
    (χ * (DirichletCharacter.changeLevel (pow_dvd_pow p hr) (teichmullerCharPow p)) ^ (p - 2)))
    (principalUnitPow (1 + (p : ℤ_[p])) (-s) - 1)
/-- **Mellin Integral Formula for `padicLFunctionRegularized`** for an odd prime `p ≠ 2`. -/
theorem padicLFunctionRegularized_eq_mellinTransform {r c : ℕ} (hp_odd : p ≠ 2) (hr : 1 ≤ r)
    (hc : Nat.Coprime c p) (χ : DirichletCharacter ℤ_[p] (p ^ r)) (s : ℤ_[p]) :
    padicLFunctionRegularized hp_odd hr hc χ s = -mellinTransform (mazurBernoulliMeasure p c hc)
      (χ * (DirichletCharacter.changeLevel (pow_dvd_pow p hr) (teichmullerCharPow p)) ^ (p - 2))
      (-s) := by rw [padicLFunctionRegularized, ← mellinTransform_eq_evalPowerSeries hp_odd]
/-- **Iwasawa Power-Series Formula for `padicLFunctionRegularized`** via `T = (1 + p)^{-s} - 1`. -/
theorem padicLFunctionRegularized_eq_evalPowerSeries {r c : ℕ} (hp_odd : p ≠ 2) (hr : 1 ≤ r)
    (hc : Nat.Coprime c p) (χ : DirichletCharacter ℤ_[p] (p ^ r)) (s : ℤ_[p]) :
    padicLFunctionRegularized hp_odd hr hc χ s = -evalPowerSeries (mellinPowerSeries hp_odd
      (mazurBernoulliMeasure p c hc) (χ * (DirichletCharacter.changeLevel (pow_dvd_pow p hr)
        (teichmullerCharPow p)) ^ (p - 2))) (principalUnitPow (1 + (p : ℤ_[p])) (-s) - 1) := rfl
private lemma charCont_changeLevel_teichmuller {r : ℕ} (hr : 1 ≤ r) (x : ℤ_[p]) :
    charCont (DirichletCharacter.changeLevel (pow_dvd_pow p hr) (teichmullerCharPow p)) x =
      teichmuller x := by
  rw [charCont_apply]
  by_cases hu : IsUnit (PadicInt.toZModPow r x)
  · rw [← hu.unit_spec,
      DirichletCharacter.changeLevel_eq_cast_of_dvd (teichmullerCharPow p) (pow_dvd_pow p hr)
        hu.unit, hu.unit_spec,
      show ZMod.cast (PadicInt.toZModPow r x) = PadicInt.toZModPow 1 x by
        simpa [ZMod.castHom_apply] using PadicInt.cast_toZModPow 1 r hr x,
      ← charCont_apply, charCont_teichmullerCharPow]
  · have htoz : PadicInt.toZMod x = 0 := p_dvd_iff_toZMod_eq_zero.mp (by
      by_contra hndvd; exact hu ((isUnit_toZModPow_iff hr x).mpr hndvd))
    rw [MulChar.map_nonunit _ hu, ← teichmullerChar_toZMod, htoz, MulChar.map_zero]
/-- **Exact Interpolation of Generalized Bernoulli Special Values at Negative Integers**:
for an odd prime `p ≠ 2`, `r ≥ 1`, `c` coprime to `p`, `χ : DirichletCharacter ℤ_[p] (p ^ r)`,
and `n ≥ 1`, `L_p^{(c)}(1 - n, χ) = -(1 - χ_n(c) c^n) B_{n, χ_n} / n` with `χ_n = χ * ω_r^{-n}`. -/
theorem padicLFunctionRegularized_one_sub_nat {r c : ℕ} (hp_odd : p ≠ 2) (hr : 1 ≤ r)
    (hc : Nat.Coprime c p) (χ : DirichletCharacter ℤ_[p] (p ^ r)) {n : ℕ} (hn : 1 ≤ n) :
    let ωr : DirichletCharacter ℤ_[p] (p ^ r) :=
      DirichletCharacter.changeLevel (pow_dvd_pow p hr) (teichmullerCharPow p)
    let χn : DirichletCharacter ℤ_[p] (p ^ r) := χ * (ωr ^ (p - 2)) ^ n
    (padicLFunctionRegularized hp_odd hr hc χ (1 - (n : ℤ_[p])) : ℚ_[p]) =
      -(1 - (χn (c : ZMod (p ^ r)) : ℚ_[p]) * (c : ℚ_[p]) ^ n) *
        genBernoulli n χn / (n : ℚ_[p]) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one] at hk; subst hk; intro ωr χn
  have hfun : unitIndicator * (principalUnitPowCont (k : ℤ_[p]) * charCont (χ * ωr ^ (p - 2))) =
      unitIndicator * (charCont χn * powCont (p := p) k) := ContinuousMap.ext fun x ↦ by
    simp only [ContinuousMap.mul_apply, principalUnitPowCont_apply, powCont_apply]
    by_cases hx : (p : ℤ_[p]) ∣ x
    · simp [unitIndicator_apply_of_dvd hx]
    · simp only [unitIndicator_apply_of_not_dvd hx, one_mul]
      have hur : IsUnit (PadicInt.toZModPow r x) := (isUnit_toZModPow_iff hr x).mpr hx
      rw [principalUnitPow_natCast, charCont_apply, charCont_apply, MulChar.mul_apply,
        MulChar.mul_apply, ← hur.unit_spec, MulChar.pow_apply_coe, MulChar.pow_apply_coe,
        MulChar.pow_apply_coe, hur.unit_spec,
        show ωr (PadicInt.toZModPow r x) = teichmuller x from charCont_changeLevel_teichmuller hr x]
      have hinv : teichmuller x ^ (p - 2) * teichmuller x = 1 := by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by have := hp.out.two_le; omega,
          teichmuller_pow_p_sub_one hx]
      have hpow_eq : (teichmuller x ^ (p - 2)) ^ (k + 1) * x ^ k =
          principalUnit x ^ k * teichmuller x ^ (p - 2) := by
        rw [show x ^ k = teichmuller x ^ k * principalUnit x ^ k by
          rw [← mul_pow, teichmuller_mul_principalUnit hx],
          show (teichmuller x ^ (p - 2)) ^ (k + 1) * (teichmuller x ^ k * principalUnit x ^ k) =
            (teichmuller x ^ (p - 2) * teichmuller x) ^ k *
              (principalUnit x ^ k * teichmuller x ^ (p - 2)) by rw [pow_succ, mul_pow]; ring,
          hinv, one_pow, one_mul]
      rw [show principalUnit x ^ k * (χ (PadicInt.toZModPow r x) * teichmuller x ^ (p - 2)) =
        χ (PadicInt.toZModPow r x) * (principalUnit x ^ k * teichmuller x ^ (p - 2)) by ring,
        ← hpow_eq]; ring
  rw [padicLFunctionRegularized_eq_mellinTransform,
    show -(1 - ((k + 1 : ℕ) : ℤ_[p])) = (k : ℤ_[p]) by push_cast; ring,
    mellinTransform, PadicInt.coe_neg, PAdicMeasure.integral_sieve, hfun,
    ← PAdicMeasure.integral_sieve, integral_charCont_mul_powCont_sieve_mazurBernoulli hr hc χn k]
  ring
/-- **Special-Value Interpolation for the `c`-Regularized `p`-Adic Zeta Function (`χ = 1`)**:
for an odd prime `p ≠ 2` and `n ≥ 1` with `(p - 1) ∣ n`,
`L_p^{(c)}(1 - n, 1) = -(1 - c^n) (1 - p^{n-1}) B_n / n`. -/
theorem padicLFunctionRegularized_one_eval_of_dvd {c n : ℕ} (hp_odd : p ≠ 2) (hc : Nat.Coprime c p)
    (hn : 1 ≤ n) (hdiv : p - 1 ∣ n) :
    (padicLFunctionRegularized (p := p) (r := 1) hp_odd le_rfl hc 1 (1 - (n : ℤ_[p])) : ℚ_[p]) =
      -(1 - (c : ℚ_[p]) ^ n) * (1 - (p : ℚ_[p]) ^ (n - 1)) * (bernoulli n : ℚ_[p]) /
        (n : ℚ_[p]) := by
  have h := padicLFunctionRegularized_one_sub_nat (p := p) (r := 1) hp_odd le_rfl hc 1 hn
  dsimp only at h
  have hωn : (1 : DirichletCharacter ℤ_[p] (p ^ 1)) * (DirichletCharacter.changeLevel
      (pow_dvd_pow p le_rfl) (teichmullerCharPow p) ^ (p - 2)) ^ n = 1 := by
    rw [one_mul]; ext a; rw [MulChar.pow_apply_coe, MulChar.pow_apply_coe, MulChar.one_apply_coe]
    have hchar : DirichletCharacter.changeLevel (pow_dvd_pow p le_rfl) (teichmullerCharPow p)
        (a : ZMod (p ^ 1)) = teichmuller ((a : ZMod (p ^ 1)).val : ℤ_[p]) := by
      simpa [charCont_apply, map_natCast, ZMod.natCast_zmod_val] using
        charCont_changeLevel_teichmuller (p := p) (r := 1) le_rfl ((a : ZMod (p ^ 1)).val : ℤ_[p])
    have hndvd : ¬ ((p : ℤ_[p]) ∣ ((a : ZMod (p ^ 1)).val : ℤ_[p])) :=
      (isUnit_toZModPow_iff le_rfl ((a : ZMod (p ^ 1)).val : ℤ_[p])).mp (by
        rw [map_natCast, ZMod.natCast_zmod_val]; exact a.isUnit)
    obtain ⟨q, rfl⟩ := hdiv
    rw [hchar, ← pow_mul, mul_comm (p - 2), mul_assoc, pow_mul, teichmuller_pow_p_sub_one hndvd,
      one_pow]
  rw [hωn] at h; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime c (p ^ 1)).mpr (hc.pow_right 1)),
    PadicInt.coe_one, one_mul, genBernoulli_one_one, Nat.succ_sub_one]; ring
end TeichmullerAndMellin
/-! ### Section 4: Clausen–von Staudt Denominator-Clearing & Exact Classical Kummer Congruences -/
section ClausenVonStaudtAndKummer
variable {p : ℕ} [hp : Fact p.Prime]
private lemma exists_primitive_root_not_dvd {k : ℕ} (hndvd : ¬ (p - 1 ∣ k)) :
    ∃ c : ℕ, Nat.Coprime c p ∧ ‖(1 - (c : ℚ_[p]) ^ k)‖ = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let c : ℕ := ((g : ZMod p)).val
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hcpow : (c : ZMod p) ^ k ≠ 1 := fun h1 ↦ hndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr
    (Units.ext <| by push_cast; simpa [c, ZMod.natCast_zmod_val] using h1))
  refine ⟨c, (ZMod.isUnit_iff_coprime c p).mp <| by
    rw [show (c : ZMod p) = (g : ZMod p) from ZMod.natCast_zmod_val _]; exact g.isUnit, ?_⟩
  rw [show (1 - (c : ℚ_[p]) ^ k) = (((1 - (c : ℤ) ^ k : ℤ) : ℚ_[p])) by push_cast; rfl]
  exact norm_intCast_eq_one_of_not_dvd fun hd ↦ sub_ne_zero.mpr hcpow.symm <| by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
/-- **Denominator-Clearing Integrality**: for any `c` coprime to `p` and `k ≥ 1`,
`(1 - c^k) B_k / k` is always a `p`-adic integer (even when `(p - 1) ∣ k`). -/
theorem norm_regularized_bernoulli_div_le_one {c k : ℕ} (hc : Nat.Coprime c p) (hk : 1 ≤ k) :
    ‖(((1 - (c : ℚ) ^ k) * bernoulli k / (k : ℚ) : ℚ) : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [show (((1 - (c : ℚ) ^ (m + 1)) * bernoulli (m + 1) / ((m + 1 : ℕ) : ℚ) : ℚ) : ℚ_[p]) =
      ((mazurBernoulliMeasure p c hc).integral (powCont m) : ℚ_[p]) by
    rw [integral_powCont_mazurBernoulli hc m]; simp, PadicInt.norm_coe]
  exact PadicInt.norm_le_one _
/-- **Adams–von Staudt Integrality**: whenever `1 ≤ k` and `¬ (p - 1 ∣ k)`, `‖B_k / k‖_p ≤ 1`. -/
theorem norm_bernoulli_div_le_one_of_not_dvd {k : ℕ} (hk : 1 ≤ k) (hndvd : ¬ (p - 1 ∣ k)) :
    ‖((bernoulli k / (k : ℚ) : ℚ) : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨c, hc, hnorm1⟩ := exists_primitive_root_not_dvd (p := p) hndvd
  have hreg := norm_regularized_bernoulli_div_le_one (p := p) hc hk
  rw [show (((1 - (c : ℚ) ^ k) * bernoulli k / (k : ℚ) : ℚ) : ℚ_[p]) =
      (1 - (c : ℚ_[p]) ^ k) * ((bernoulli k / (k : ℚ) : ℚ) : ℚ_[p]) by
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
      Rat.cast_natCast]; ring, norm_mul, hnorm1, one_mul] at hreg; exact hreg
/-- **Clausen–von Staudt Denominator-Clearing Criterion**: for any prime `p` and `1 ≤ m`,
`B_{2m} / (2m)` is a `p`-adic integer if and only if `(p - 1) ∤ 2m`. -/
theorem norm_bernoulli_div_le_one_iff (m : ℕ) (hm : 1 ≤ m) :
    ‖((bernoulli (2 * m) / ((2 * m : ℕ) : ℚ) : ℚ) : ℚ_[p])‖ ≤ 1 ↔ ¬ (p - 1 ∣ 2 * m) := by
  refine ⟨fun hle hdiv ↦ ?_, norm_bernoulli_div_le_one_of_not_dvd (by omega)⟩
  have hvalB : padicValRat p (bernoulli (2 * m)) = -1 :=
    Bernoulli.padicValRat_bernoulli (Nat.pos_of_ne_zero (by omega)) hdiv
  have hBne : bernoulli (2 * m) ≠ 0 := fun h0 ↦ by simp [h0] at hvalB
  have hval_nonneg : (0 : ℤ) ≤ padicValRat p ((2 * m : ℕ) : ℚ) := by
    rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast,
    padicValRat.div hBne (Nat.cast_ne_zero.mpr (by omega)), hvalB] at hle; omega
/-- **Mazur-Regularized Kummer Congruence** (unconditional for all `k, k' ≥ 1`, `c` coprime to `p`):
`k ≡ k' [MOD (p - 1) p^{n-1}]` implies
`(1 - c^k)(1 - p^{k-1}) B_k / k ≡ (1 - c^{k'})(1 - p^{k'-1}) B_{k'} / k' (mod p^n)`. -/
theorem kummer_congruence_bernoulli_regularized {c n k k' : ℕ} (hc : Nat.Coprime c p)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hk' : 1 ≤ k') (hcongr : k ≡ k' [MOD (p - 1) * p ^ (n - 1)]) :
    ‖((((1 - (c : ℚ) ^ k) * (1 - (p : ℚ) ^ (k - 1)) * bernoulli k / (k : ℚ) -
        (1 - (c : ℚ) ^ k') * (1 - (p : ℚ) ^ (k' - 1)) * bernoulli k' / (k' : ℚ) : ℚ) : ℚ_[p]))‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk')
  have hnorm : ‖((mazurBernoulliMeasure p c hc).sieve.integral (powCont m) -
      (mazurBernoulliMeasure p c hc).sieve.integral (powCont m') : ℤ_[p])‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) :=
    norm_le_p_pow_neg_of_dvd (sieve_moment_congr (mazurBernoulliMeasure p c hc) hn
      (Nat.ModEq.add_right_cancel' 1 hcongr))
  rw [← PadicInt.norm_coe, PadicInt.coe_sub, integral_powCont_sieve_mazurBernoulli hc m,
    integral_powCont_sieve_mazurBernoulli hc m'] at hnorm
  convert hnorm using 2
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]; ring
/-- **Classical Kummer Congruence**: for any prime `p`, `1 ≤ n`, `1 ≤ k`, `1 ≤ k'` with
`k ≡ k' [MOD (p - 1) p^{n-1}]` and `(p - 1) ∤ k`,
`‖(1 - p^{k-1}) B_k / k - (1 - p^{k'-1}) B_{k'} / k'‖_p ≤ p^{-n}`. -/
theorem kummer_congruence_bernoulli {n k k' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hcongr : k ≡ k' [MOD (p - 1) * p ^ (n - 1)]) (hndvd : ¬ (p - 1 ∣ k)) :
    ‖((((1 - (p : ℚ) ^ (k - 1)) * bernoulli k / (k : ℚ) -
        (1 - (p : ℚ) ^ (k' - 1)) * bernoulli k' / (k' : ℚ) : ℚ) : ℚ_[p]))‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨c, hc, hnorm1⟩ := exists_primitive_root_not_dvd (p := p) hndvd
  have hndvd' : ¬ (p - 1 ∣ k') := fun hd ↦ hndvd <| Nat.dvd_iff_mod_eq_zero.mpr <|
    Eq.trans (hcongr.of_dvd (dvd_mul_right _ _)) (Nat.dvd_iff_mod_eq_zero.mp hd)
  let X : ℚ_[p] := (((1 - (p : ℚ) ^ (k - 1)) * bernoulli k / (k : ℚ) : ℚ) : ℚ_[p])
  let X' : ℚ_[p] := (((1 - (p : ℚ) ^ (k' - 1)) * bernoulli k' / (k' : ℚ) : ℚ) : ℚ_[p])
  have hX'_le : ‖X'‖ ≤ 1 := by
    rw [show X' = (1 - (p : ℚ_[p]) ^ (k' - 1)) * ((bernoulli k' / (k' : ℚ) : ℚ) : ℚ_[p]) by
      simp only [X', Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
        Rat.cast_natCast]; ring, norm_mul]
    have hp_le : ‖1 - (p : ℚ_[p]) ^ (k' - 1)‖ ≤ 1 :=
      (norm_sub_le_max_padic _ _).trans (max_le (by simp) (by
        rw [norm_pow, Padic.norm_p]; exact pow_le_one₀ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le))))
    exact (mul_le_mul hp_le (norm_bernoulli_div_le_one_of_not_dvd hk' hndvd')
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hc_not_dvd : ¬ ((p : ℤ_[p]) ∣ (c : ℤ_[p])) := fun hd ↦ hp.out.ne_one <|
    Nat.eq_one_of_dvd_one <| hc.gcd_eq_one ▸ Nat.dvd_gcd (by
      simpa [map_natCast, ZMod.natCast_eq_zero_iff] using p_dvd_iff_toZMod_eq_zero.mp hd)
      (dvd_refl p)
  have hcdiff : ‖(1 - (c : ℚ_[p]) ^ k') - (1 - (c : ℚ_[p]) ^ k)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    have htot : k ≡ k' [MOD Nat.totient (p ^ n)] := by
      rwa [Nat.totient_prime_pow hp.out hn, mul_comm]
    have hle := norm_le_p_pow_neg_of_dvd (pow_dvd_pow_sub_pow_of_modEq_totient hc_not_dvd htot)
    rw [← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_pow,
      PadicInt.coe_natCast] at hle; simpa [sub_sub_sub_cancel_left] using hle
  have hreg' : ‖(1 - (c : ℚ_[p]) ^ k) * X - (1 - (c : ℚ_[p]) ^ k') * X'‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
    convert kummer_congruence_bernoulli_regularized (p := p) hc hn hk hk' hcongr using 2
    simp only [X, X', Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_pow,
      Rat.cast_natCast]; ring
  have hmain : ‖(1 - (c : ℚ_[p]) ^ k) * (X - X')‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [show (1 - (c : ℚ_[p]) ^ k) * (X - X') = ((1 - (c : ℚ_[p]) ^ k) * X -
      (1 - (c : ℚ_[p]) ^ k') * X') + ((1 - (c : ℚ_[p]) ^ k') - (1 - (c : ℚ_[p]) ^ k)) * X' by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hreg' ?_); rw [norm_mul]
    exact (mul_le_mul hcdiff hX'_le (norm_nonneg _) (zpow_nonneg (by positivity) _)).trans_eq
      (mul_one _)
  rw [norm_mul, hnorm1, one_mul] at hmain; simpa [X, X', Rat.cast_sub] using hmain
end ClausenVonStaudtAndKummer
/-! ### Section 5: Closed `0`-Binder Realizations and Sharp Counterexamples -/
section RealizationsAndCounterexamples
private local instance instFactPrimeFiveKummer : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private local instance instFactPrimeSevenKummer : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show (7 : ℕ) ≠ 1 by decide, ↓reduceIte, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_four_eq, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)] at h
  norm_num [Nat.choose] at h; linarith
private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show (9 : ℕ) ≠ 1 by decide, ↓reduceIte, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_four_eq, bernoulli_six_eq, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide)] at h
  norm_num [Nat.choose] at h; linarith
private lemma padic_norm_rat_of_div {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hpa : ¬ ((p : ℤ) ∣ a)) (hpb : ¬ ((p : ℤ) ∣ b)) :
    ‖(((a : ℚ) / (b : ℚ) : ℚ) : ℚ_[p])‖ = 1 := by
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, norm_div,
    norm_intCast_eq_one_of_not_dvd hpa, norm_intCast_eq_one_of_not_dvd hpb, div_one]
private lemma padicFive_norm_div_five {a b : ℤ} (hpa : ¬ ((5 : ℤ) ∣ a)) (hpb : ¬ ((5 : ℤ) ∣ b)) :
    ‖((((a : ℚ) / (b : ℚ)) / (5 : ℚ) : ℚ) : ℚ_[5])‖ = 5 := by
  rw [Rat.cast_div, Rat.cast_ofNat, norm_div, padic_norm_rat_of_div (p := 5) hpa hpb,
    show ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 5)]; norm_num
/-- Concrete `p = 5` realization: classical Kummer congruence for `(2, 6)` mod `5`, exact
Mazur–Bernoulli moments at `c = 2`, Mellin power-series identity, and `5`-integrality of `B_2/2`. -/
theorem kummer_realization_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (‖((((1 - (5 : ℚ) ^ 1) * bernoulli 2 / 2 -
          (1 - (5 : ℚ) ^ 5) * bernoulli 6 / 6 : ℚ) : ℚ_[5]))‖ ≤ (5 : ℝ) ^ (-(1 : ℤ))) ∧
    (((mazurBernoulliMeasure 5 2 (by decide)).integral (powCont 1) : ℚ_[5]) =
      ((-1 / 4 : ℚ) : ℚ_[5])) ∧
    (((mazurBernoulliMeasure 5 2 (by decide)).sieve.integral (powCont 1) : ℚ_[5]) = 1) ∧
    (mellinTransform (mazurBernoulliMeasure 5 2 (by decide))
        (1 : DirichletCharacter ℤ_[5] (5 ^ 1)) (1 : ℤ_[5]) =
      evalPowerSeries (mellinPowerSeries (by decide) (mazurBernoulliMeasure 5 2 (by decide))
        (1 : DirichletCharacter ℤ_[5] (5 ^ 1)))
        (principalUnitPow (1 + (5 : ℤ_[5])) 1 - 1)) ∧
    (‖((bernoulli 2 / 2 : ℚ) : ℚ_[5])‖ ≤ 1) := by
  refine ⟨by simpa using kummer_congruence_bernoulli (p := 5) (n := 1) (k := 2) (k' := 6) le_rfl
              (by decide) (by decide) (by decide) (by decide),
    by rw [integral_powCont_mazurBernoulli (p := 5) (c := 2) (by decide) 1, bernoulli_two]
       norm_num,
    by rw [integral_powCont_sieve_mazurBernoulli (p := 5) (c := 2) (by decide) 1, bernoulli_two]
       norm_num,
    mellinTransform_eq_evalPowerSeries (p := 5) (by decide) _ _ 1,
    (norm_bernoulli_div_le_one_iff (p := 5) 1 le_rfl).mpr (by decide)⟩
/-- Concrete `p = 7` realization: classical Kummer congruences for `(2, 8)` and `(4, 10)` mod `7`,
`c = 3` sieved moment, and `p`-adic zeta interpolation at `s = -5` (`n = 6`, `6 ∣ 6`). -/
theorem kummer_realization_seven :
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    (‖((((1 - (7 : ℚ) ^ 1) * bernoulli 2 / 2 -
          (1 - (7 : ℚ) ^ 7) * bernoulli 8 / 8 : ℚ) : ℚ_[7]))‖ ≤ (7 : ℝ) ^ (-(1 : ℤ))) ∧
    (‖((((1 - (7 : ℚ) ^ 3) * bernoulli 4 / 4 -
          (1 - (7 : ℚ) ^ 9) * bernoulli 10 / 10 : ℚ) : ℚ_[7]))‖ ≤ (7 : ℝ) ^ (-(1 : ℤ))) ∧
    (((mazurBernoulliMeasure 7 3 (by decide)).sieve.integral (powCont 1) : ℚ_[7]) = (4 : ℚ_[7])) ∧
    ((padicLFunctionRegularized (p := 7) (r := 1) (by decide) le_rfl
        (by decide : Nat.Coprime 3 7) 1 (1 - (6 : ℤ_[7])) : ℚ_[7]) =
      -(1 - (3 : ℚ_[7]) ^ 6) * (1 - (7 : ℚ_[7]) ^ 5) * (bernoulli 6 : ℚ_[7]) / (6 : ℚ_[7])) := by
  refine ⟨by simpa using kummer_congruence_bernoulli (p := 7) (n := 1) (k := 2) (k' := 8) le_rfl
              (by decide) (by decide) (by decide) (by decide),
    by simpa using kummer_congruence_bernoulli (p := 7) (n := 1) (k := 4) (k' := 10) le_rfl
        (by decide) (by decide) (by decide) (by decide),
    by rw [integral_powCont_sieve_mazurBernoulli (p := 7) (c := 3) (by decide) 1, bernoulli_two]
       norm_num,
    by simpa using padicLFunctionRegularized_one_eval_of_dvd (p := 7) (c := 3) (n := 6) (by decide)
        (by decide) (by decide) (by decide)⟩
/-- Counterexample 1: `(p - 1) ∣ k` breaks both `p`-integrality (Clausen–von Staudt pole) and the
classical Kummer congruence at `p = 5`, `k = 4`, `k' = 8`. -/
theorem vonStaudt_pole_breaks_kummer_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (4 ≡ 8 [MOD (5 - 1) * 5 ^ (1 - 1)]) ∧ ((5 - 1) ∣ 4) ∧
    ¬ (‖((bernoulli 4 / 4 : ℚ) : ℚ_[5])‖ ≤ 1) ∧
    ¬ (‖((((1 - (5 : ℚ) ^ 3) * bernoulli 4 / 4 -
          (1 - (5 : ℚ) ^ 7) * bernoulli 8 / 8 : ℚ) : ℚ_[5]))‖ ≤ (5 : ℝ) ^ (-(1 : ℤ))) := by
  refine ⟨by decide, by decide,
    by simpa using (norm_bernoulli_div_le_one_iff (p := 5) 2 (by decide)).not.mpr (by decide), ?_⟩
  rw [show ((1 - (5 : ℚ) ^ 3) * bernoulli 4 / 4 - (1 - (5 : ℚ) ^ 7) * bernoulli 8 / 8 : ℚ) =
      ((-19469 : ℤ) : ℚ) / ((12 : ℤ) : ℚ) / (5 : ℚ) by
    rw [bernoulli_four_eq, bernoulli_eight_eq]; norm_num,
    padicFive_norm_div_five (by decide) (by decide)]; norm_num
/-- Counterexample 2: `p ∣ c` breaks Mazur–Bernoulli regularization integrality at `p = 5, c = 5`,
both at the weight level (`11/5`) and at the moment level (`(1 - 5^4) B_4 / 4 = 26/5`). -/
theorem nonCoprime_c_breaks_mazur_integrality_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (mazurBernoulliRat 5 5 1 (1 : ZMod (5 ^ 1)) = 11 / 5) ∧
    ¬ (‖((mazurBernoulliRat 5 5 1 (1 : ZMod (5 ^ 1)) : ℚ) : ℚ_[5])‖ ≤ 1) ∧
    ¬ (‖((((1 - (5 : ℚ) ^ 4) * bernoulli 4 / 4 : ℚ) : ℚ_[5]))‖ ≤ 1) := by
  have hrat : mazurBernoulliRat 5 5 1 (1 : ZMod (5 ^ 1)) = 11 / 5 := by
    rw [mazurBernoulliRat, show ((5 : ℕ) : ZMod (5 ^ 1)) = 0 by decide, ZMod.inv_zero, mul_zero,
      ZMod.val_zero, show (1 : ZMod (5 ^ 1)).val = 1 by decide]
    simp [Polynomial.bernoulli_one]; norm_num
  refine ⟨hrat, ?_, ?_⟩
  · rw [hrat, show (11 / 5 : ℚ) = ((11 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) / (5 : ℚ) by norm_num,
      padicFive_norm_div_five (by decide) (by decide)]; norm_num
  · rw [bernoulli_four_eq, show (1 - (5 : ℚ) ^ 4) * (-1 / 30) / 4 =
      ((26 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) / (5 : ℚ) by norm_num,
      padicFive_norm_div_five (by decide) (by decide)]; norm_num
/-- Counterexample 3: omitting `c`-regularization breaks `p`-adic integrality (`B_1(1/5) = -3/10`),
and perturbing a level-1 weight breaks projective compatibility at `p = 3`. -/
theorem unregularized_and_nonCompatible_breaks_measure :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ (‖(((Polynomial.bernoulli 1).eval (1 / 5 : ℚ) : ℚ) : ℚ_[5])‖ ≤ 1) ∧
    (∑ b ∈ Finset.univ.filter (fun b : ZMod (3 ^ 1) ↦ projSucc 3 0 b = 0),
        (mazurBernoulliRat 3 2 1 b + if b = 0 then (1 : ℚ) else 0)) ≠
      mazurBernoulliRat 3 2 0 (0 : ZMod (3 ^ 0)) := by
  refine ⟨?_, by rw [Finset.sum_add_distrib, mazurBernoulliRat_compat (p := 3) (c := 2) (by decide)
    0 0, Finset.sum_ite_eq']; simp⟩
  rw [show (Polynomial.bernoulli 1).eval (1 / 5 : ℚ) = ((-3 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) / (5 : ℚ) by
    simp [Polynomial.bernoulli_one]; norm_num, padicFive_norm_div_five (by decide) (by decide)]
  norm_num
/-- Counterexample 4: omitting the Euler factor `(1 - p^{k-1})` breaks the `c`-regularized Kummer
congruence at `p = 5`, `c = 2`, `k = 1`, `k' = 5` (difference `1/2`, norm `1 > 1/5`). -/
theorem omitting_euler_factor_breaks_kummer_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (1 ≡ 5 [MOD (5 - 1) * 5 ^ (1 - 1)]) ∧
    ¬ (‖((((1 - (2 : ℚ) ^ 1) * bernoulli 1 / 1 -
          (1 - (2 : ℚ) ^ 5) * bernoulli 5 / 5 : ℚ) : ℚ_[5]))‖ ≤ (5 : ℝ) ^ (-(1 : ℤ))) := by
  refine ⟨by decide, ?_⟩
  rw [bernoulli_one, bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    show (1 - (2 : ℚ) ^ 1) * (-1 / 2) / 1 - (1 - (2 : ℚ) ^ 5) * 0 / 5 =
      ((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) by norm_num,
    padic_norm_rat_of_div (p := 5) (by decide) (by decide)]; norm_num
/-- Counterexample 5: violating the congruence modulus `p - 1` breaks the Kummer congruence at
`p = 7`, `k = 2`, `k' = 4` (`2 ≢ 4 [MOD 6]`, difference `-67/20` has `7`-adic norm `1 > 1/7`). -/
theorem wrong_modulus_breaks_kummer_seven :
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    ¬ (2 ≡ 4 [MOD (7 - 1) * 7 ^ (1 - 1)]) ∧ ¬ (7 - 1 ∣ 2) ∧ ¬ (7 - 1 ∣ 4) ∧
    ¬ (‖((((1 - (7 : ℚ) ^ 1) * bernoulli 2 / 2 -
          (1 - (7 : ℚ) ^ 3) * bernoulli 4 / 4 : ℚ) : ℚ_[7]))‖ ≤ (7 : ℝ) ^ (-(1 : ℤ))) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [bernoulli_two, bernoulli_four_eq,
    show (1 - (7 : ℚ) ^ 1) * 6⁻¹ / 2 - (1 - (7 : ℚ) ^ 3) * (-1 / 30) / 4 =
      ((-67 : ℤ) : ℚ) / ((20 : ℤ) : ℚ) by norm_num,
    padic_norm_rat_of_div (p := 7) (by decide) (by decide)]; norm_num
end RealizationsAndCounterexamples
end PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp
