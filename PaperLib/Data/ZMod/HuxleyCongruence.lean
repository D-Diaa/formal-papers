/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.ZMod.CongruenceRootBound
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Data.ZMod.Count
import TauCeti.RingTheory.Polynomial.GaussNorm
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Huxley's Univariate Polynomial Congruence Root Bound

This module establishes Huxley's (1981) and Stewart's (1991) discriminant-controlled upper bound
on the number of roots of a univariate integer polynomial `f : ℤ[X]` modulo an arbitrary nonzero
modulus `ℓ : ℕ`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via the non-archimedean geometry of the algebraic closure `PadicAlgCl p` of `ℚ_[p]`.

For an integer polynomial `f : ℤ[X]` with nonzero discriminant `f.discr ≠ 0`:

1. If `f` is primitive modulo a prime `p` (`f.isPrimitiveModPrime p`) and `1 ≤ f.natDegree`,
   then for every exponent `m : ℕ`,
   `#(f.congrRootsFinset p m) ≤ f.natDegree * p ^ (padicValInt p f.discr / 2)`.
   Passing to `K := PadicAlgCl p` where `f` splits with root enumeration `α : Fin d → K`, the
   Gauss-norm identity `‖(f.leadingCoeff : K)‖ * ∏_{‖α j‖ > 1} ‖α j‖ = 1` reduces evaluation at
   every `x : ℤ` to `‖(f.eval x : K)‖ = ∏_{‖α i‖ ≤ 1} ‖(x : K) - α i‖`, and bounds the
   discriminant norm above by `(∏_{j ∈ I.erase i} ‖α i - α j‖) ^ 2` for every `p`-adically
   integral root `i ∈ I`. Partitioning the congruence roots by their closest root in `I` forces
   each cluster to lie in a single residue class modulo `p ^ (m - padicValInt p f.discr / 2)`.

2. Removing the primitivity hypothesis whenever `2 ≤ f.natDegree` via content extraction
   `f = C ((p : ℤ) ^ a) * g` and discriminant scaling
   `(C c * g).discr = c ^ (2 * g.natDegree - 2) * g.discr` yields the same bound
   `#(f.congrRootsFinset p m) ≤ f.natDegree * p ^ (padicValInt p f.discr / 2)` for every prime
   `p` and every `m : ℕ`.

3. Combining the prime-power bound across all prime factors of `ℓ` via Chinese Remainder Theorem
   multiplicativity (`Polynomial.card_modRootsFinset_eq_prod_primeFactors`) gives Huxley's bound:
   `#(f.modRootsFinset ℓ) ^ 2 ≤ (f.natDegree ^ ω(ℓ)) ^ 2 * f.discr.natAbs`
   and in real square-root form
   `(#(f.modRootsFinset ℓ) : ℝ) ≤ (f.natDegree : ℝ) ^ ω(ℓ) * Real.sqrt |(f.discr : ℝ)|`.

## Main definitions

* `Polynomial.modRootsFinset`: the finite set of roots of `f : ℤ[X]` in `ZMod ℓ` for nonzero `ℓ`.

## Main results

* `Polynomial.modRootsFinset_def`, `Polynomial.mem_modRootsFinset_iff`,
  `Polynomial.modRootsFinset_prime_pow`: unfolding, membership, and prime-power agreement with
  `Polynomial.congrRootsFinset`.
* `Polynomial.card_modRootsFinset_one`, `Polynomial.card_modRootsFinset_mul_of_coprime`,
  `Polynomial.card_modRootsFinset_eq_prod_primeFactors`: modulus-`1` bound, Chinese Remainder
  Theorem multiplicativity, and prime-power factorization of `#(f.modRootsFinset ℓ)`.
* `Polynomial.card_congrRootsFinset_le_pow_padicValInt_discr_of_isPrimitiveModPrime`:
  prime-power Huxley bound for primitive-mod-`p` polynomials of degree `≥ 1`.
* `Polynomial.card_congrRootsFinset_le_natDegree_mul_pow_padicValInt_discr`:
  unconditional prime-power Huxley bound for polynomials of degree `≥ 2` with `f.discr ≠ 0`.
* `Polynomial.card_modRootsFinset_sq_le_pow_omega_mul_natAbs_discr`,
  `Polynomial.card_modRootsFinset_le_pow_omega_mul_sqrt_discr`,
  `Polynomial.card_modRootsFinset_le_pow_omega_mul_sqrt_discr_of_le`:
  general-modulus Huxley congruence root bounds (exact squared integer form and real square-root
  forms).
* `Polynomial.card_modRootsFinset_X_mul_X_add_one_six`,
  `Polynomial.exists_linear_nonprimitive_counterexample_huxley`:
  sharp equality witness `X * (X + 1)` at `ℓ = 6` and sharpness counterexample `C 2 * X` at `ℓ = 2`
  showing `2 ≤ f.natDegree` cannot be dropped without primitivity.

## References

* [M. N. Huxley, *A note on polynomial congruences*][huxley1981], in *Recent Progress in Analytic
  Number Theory*, Vol. 1 (Durham, 1979), Academic Press, London--New York (1981), pp. 193--196.
* [C. L. Stewart, *On the number of solutions of polynomial congruences and Thue
  equations*][stewart1991], J. Amer. Math. Soc. 4 (1991), no. 4, 793--835.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 3, Sections 3--4; Ch. 4, Section 1,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [F. Q. Gouvêa, *p-adic Numbers: An Introduction*][gouvea1997] (1997), Universitext, Ch. 3 and Ch.
  5, doi:10.1007/978-3-642-59058-0, ISBN 3-540-62911-4, MR1488696.

## Tags

congruence roots, polynomial discriminant, p-adic absolute value, Gauss norm,
Chinese remainder theorem
-/

public section

open scoped Finset

namespace Polynomial

section ModRootsFinset

/-- The finite set of roots of `f : ℤ[X]` in `ZMod ℓ` for a nonzero modulus `ℓ`. -/
@[expose] noncomputable def modRootsFinset (f : ℤ[X]) (ℓ : ℕ) [NeZero ℓ] : Finset (ZMod ℓ) :=
  Finset.univ.filter fun x ↦ aeval x f = 0

/-- Unfolding identity for `Polynomial.modRootsFinset`. -/
lemma modRootsFinset_def (f : ℤ[X]) (ℓ : ℕ) [NeZero ℓ] :
    f.modRootsFinset ℓ = Finset.univ.filter fun x ↦ aeval x f = 0 :=
  rfl

@[simp, grind =]
lemma mem_modRootsFinset_iff {f : ℤ[X]} {ℓ : ℕ} [NeZero ℓ] {x : ZMod ℓ} :
    x ∈ f.modRootsFinset ℓ ↔ aeval x f = 0 := by
  simp only [modRootsFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At a prime power `p ^ n`, `f.modRootsFinset (p ^ n)` agrees with `f.congrRootsFinset p n`. -/
@[simp, grind =]
lemma modRootsFinset_prime_pow (f : ℤ[X]) (p n : ℕ) [NeZero (p ^ n)] :
    f.modRootsFinset (p ^ n) = f.congrRootsFinset p n := by
  ext x
  simp only [mem_modRootsFinset_iff, mem_congrRootsFinset_iff]

/-- At modulus `1`, `ZMod 1` has at most one root of `f`. -/
lemma card_modRootsFinset_one (f : ℤ[X]) : #(f.modRootsFinset 1) ≤ 1 := by
  simpa using (Finset.card_le_univ (f.modRootsFinset 1)).trans (by simp)

/-- Chinese Remainder Theorem multiplicativity for `Polynomial.modRootsFinset`: for coprime
nonzero moduli `m` and `n`,
`#(f.modRootsFinset (m * n)) = #(f.modRootsFinset m) * #(f.modRootsFinset n)`. -/
theorem card_modRootsFinset_mul_of_coprime (f : ℤ[X]) {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) :
    #(f.modRootsFinset (m * n)) = #(f.modRootsFinset m) * #(f.modRootsFinset n) := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have h1 : ∀ x : ZMod (m * n), aeval (e x).1 f = (e (aeval x f)).1 := fun x ↦
    aeval_algHom_apply ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom).toIntAlgHom x f
  have h2 : ∀ x : ZMod (m * n), aeval (e x).2 f = (e (aeval x f)).2 := fun x ↦
    aeval_algHom_apply ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom).toIntAlgHom x f
  have hmem : ∀ x : ZMod (m * n),
      x ∈ f.modRootsFinset (m * n) ↔ e x ∈ f.modRootsFinset m ×ˢ f.modRootsFinset n := fun x ↦ by
    rw [mem_modRootsFinset_iff, Finset.mem_product, mem_modRootsFinset_iff, mem_modRootsFinset_iff,
      h1, h2, ← Prod.mk_eq_zero, Prod.mk.eta, map_eq_zero_iff e e.injective]
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ (hmem x).mp hx)
    (fun x₁ _ x₂ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, (hmem (e.symm y)).mpr ?_, e.apply_symm_apply y⟩)
  simpa using hy

/-- Prime-power factorization of `#(f.modRootsFinset ℓ)` for any nonzero modulus `ℓ`. -/
theorem card_modRootsFinset_eq_prod_primeFactors (f : ℤ[X]) (ℓ : ℕ) [NeZero ℓ] :
    #(f.modRootsFinset ℓ) =
      ∏ p ∈ ℓ.primeFactors.attach,
        have : NeZero (p.1 ^ ℓ.factorization p.1) :=
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
        #(f.congrRootsFinset p.1 (ℓ.factorization p.1)) := by
  have hcard : ∀ (n : ℕ) [NeZero n],
      #(f.modRootsFinset n) = Nat.card {x : ZMod n // aeval x f = 0} := fun n _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hcard ℓ, ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors (NeZero.ne ℓ) f,
    ← Finset.prod_attach ℓ.primeFactors]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp only
  have : NeZero (p.1 ^ ℓ.factorization p.1) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [← modRootsFinset_prime_pow, hcard (p.1 ^ ℓ.factorization p.1)]

end ModRootsFinset

section PadicHuxley

private lemma padicAlgCl_norm_intCast {p : ℕ} [Fact p.Prime] (z : ℤ) :
    ‖(z : PadicAlgCl p)‖ = ‖(z : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) z]
  exact PadicAlgCl.norm_extends p (z : ℚ_[p])

private lemma padicAlgCl_norm_intCast_le_one {p : ℕ} [Fact p.Prime] (z : ℤ) :
    ‖(z : PadicAlgCl p)‖ ≤ 1 := by
  rw [padicAlgCl_norm_intCast]
  exact Padic.norm_int_le_one z

private lemma padicAlgCl_norm_intCast_eq_zpow {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    ‖(z : PadicAlgCl p)‖ = (p : ℝ) ^ (-(padicValInt p z : ℤ)) := by
  rw [padicAlgCl_norm_intCast, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hz),
    Padic.valuation_intCast]

private lemma padicAlgCl_norm_intCast_le_pow_iff_dvd {p : ℕ} [Fact p.Prime] (k : ℤ) (n : ℕ) :
    ‖(k : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ↔ (p : ℤ) ^ n ∣ k := by
  rw [padicAlgCl_norm_intCast, Padic.norm_int_le_pow_iff_dvd]

private lemma padicAlgCl_norm_sub_eq_right_of_lt {p : ℕ} [Fact p.Prime]
    {a b : PadicAlgCl p} (h : ‖a‖ < ‖b‖) :
    ‖a - b‖ = ‖b‖ := by
  have hna := PadicAlgCl.isNonarchimedean p
  rw [sub_eq_add_neg]
  have hlt : ‖a‖ < ‖-b‖ := by simpa using h
  simpa using hna.add_eq_right_of_lt norm_neg hlt

private lemma padicAlgCl_norm_sub_le_max {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using PadicAlgCl.isNonarchimedean p a (-b)

private lemma aeval_intCast_zmod_eq_zero_iff_dvd (f : ℤ[X]) (n : ℕ) (k : ℤ) :
    aeval (k : ZMod n) f = 0 ↔ (n : ℤ) ∣ f.eval k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, aeval_def,
    RingHom.ext_int (algebraMap ℤ (ZMod n)) (Int.castRingHom (ZMod n)),
    show (k : ZMod n) = Int.castRingHom (ZMod n) k from rfl, eval₂_hom, eq_intCast]

private lemma aeval_zmod_eq_zero_iff_dvd (f : ℤ[X]) (n : ℕ) [NeZero n] (x : ZMod n) :
    aeval x f = 0 ↔ (n : ℤ) ∣ f.eval (x.val : ℤ) := by
  have hxm : ((x.val : ℤ) : ZMod n) = x := by simp
  conv_lhs => rw [← hxm]
  exact aeval_intCast_zmod_eq_zero_iff_dvd f n (x.val : ℤ)

private lemma map_intCastRingHom_eq_C_mul_prod_X_sub_C {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    {α : Fin f.natDegree → PadicAlgCl p} (hα : IsRootEnumeration f α) :
    f.map (Int.castRingHom (PadicAlgCl p)) =
      C (f.leadingCoeff : PadicAlgCl p) * ∏ i : Fin f.natDegree, (X - C (α i)) := by
  have h := hα.map_eq_C_mul_prod_X_sub_C
  rwa [RingHom.ext_int (algebraMap ℤ (PadicAlgCl p)) (Int.castRingHom (PadicAlgCl p))] at h

private lemma prod_Ioi_mul_sq_eq_pow {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2 = (∏ i : Fin d, w i) ^ (2 * d - 2) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Finset.prod_of_isEmpty]
  · have hpair_sym :
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2 =
          ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (w i * w j) := by
      have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun a b : Fin d ↦ w a * w b)
      simp only [Finset.compl_singleton] at h
      calc
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2
            = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (w j * w i * (w i * w j)) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
        _ = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (w j * w i) := h
        _ = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (w i * w j) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
    have hstep : ∀ i : Fin d,
        ∏ j ∈ Finset.univ.erase i, (w i * w j) =
          w i ^ (d - 1) * ∏ j ∈ Finset.univ.erase i, w j := fun i ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hprod_erase :
        ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, w j = (∏ i : Fin d, w i) ^ (d - 1) := by
      have hmul_back :
          (∏ i : Fin d, w i) * (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, w j) =
            (∏ i : Fin d, w i) ^ d := by
        rw [← Finset.prod_mul_distrib]
        have hEach : ∀ i : Fin d,
            w i * ∏ j ∈ Finset.univ.erase i, w j = ∏ j : Fin d, w j := fun i ↦
          Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)
        simp_rw [hEach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hw_pos : 0 < ∏ i : Fin d, w i := Finset.prod_pos fun i _ ↦ hw i
      have hpow : (∏ i : Fin d, w i) ^ d =
          (∏ i : Fin d, w i) * (∏ i : Fin d, w i) ^ (d - 1) := by
        rw [← pow_succ', show d - 1 + 1 = d by omega]
      exact mul_left_cancel₀ hw_pos.ne' (hmul_back.trans hpow)
    rw [hpair_sym]
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow]
    rw [hprod_erase, ← pow_add, show d - 1 + (d - 1) = 2 * d - 2 by omega]

private lemma padicAlgCl_leadingCoeff_mul_prod_large_roots_eq_one {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf_prim : f.isPrimitiveModPrime p) {α : Fin f.natDegree → PadicAlgCl p}
    (hα : IsRootEnumeration f α) :
    ‖(f.leadingCoeff : PadicAlgCl p)‖ *
      ∏ j ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ (1 : ℝ) < ‖α i‖), ‖α j‖ = 1 := by
  classical
  let K := PadicAlgCl p
  let v : AbsoluteValue K ℝ := NormedField.toAbsoluteValue K
  have hv : ∀ x : K, v x = ‖x‖ := fun _ ↦ rfl
  have hna : IsNonarchimedean v := PadicAlgCl.isNonarchimedean p
  have hmap := map_intCastRingHom_eq_C_mul_prod_X_sub_C hα
  -- Step 1: Since `f` is primitive mod `p`, its Gauss norm at `1` equals `1`.
  have hgauss_f : (f.map (Int.castRingHom K)).gaussNorm v 1 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [gaussNorm_eq_iSup _ _ zero_le_one]
      refine ciSup_le fun i ↦ ?_
      simpa [hv, coeff_map] using padicAlgCl_norm_intCast_le_one (p := p) (f.coeff i)
    · obtain ⟨k₀, hk₀⟩ := (isPrimitiveModPrime_iff_exists_not_dvd_coeff f p).mp hf_prim
      have hnorm_k0 : ‖(f.coeff k₀ : K)‖ = 1 := by
        rw [padicAlgCl_norm_intCast]
        have hle := Padic.norm_int_le_one (p := p) (f.coeff k₀)
        have hnotlt : ¬ ‖(f.coeff k₀ : ℚ_[p])‖ < 1 := by
          rw [Padic.norm_intCast_lt_one_iff]
          exact hk₀
        linarith
      have hle := le_gaussNorm v (f.map (Int.castRingHom K)) zero_le_one k₀
      simpa [hv, coeff_map, hnorm_k0] using hle
  -- Step 2: Compute the Gauss norm of the split factorization and isolate `‖α j‖ > 1`.
  have hgauss_prod :
      (C (f.leadingCoeff : K) * ∏ i : Fin f.natDegree, (X - C (α i))).gaussNorm v 1 =
        ‖(f.leadingCoeff : K)‖ * ∏ i : Fin f.natDegree, max (1 : ℝ) ‖α i‖ := by
    rw [gaussNorm_mul hna one_pos, gaussNorm_C,
      Finset.prod_eq_multiset_prod, gaussNorm_multiset_prod hna zero_le_one,
      Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    simp only [Function.comp_apply, gaussNorm_X_sub_C zero_le_one, hv]
  have hprod_max :
      ∏ i : Fin f.natDegree, max (1 : ℝ) ‖α i‖ =
        ∏ j ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ (1 : ℝ) < ‖α i‖), ‖α j‖ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin f.natDegree ↦ (1 : ℝ) < ‖α i‖)]
    have hsmall :
        ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ ¬ (1 : ℝ) < ‖α i‖),
            max (1 : ℝ) ‖α i‖ = 1 :=
      Finset.prod_eq_one fun i hi ↦ max_eq_left (not_lt.mp (Finset.mem_filter.mp hi).2)
    have hlarge :
        ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ (1 : ℝ) < ‖α i‖),
            max (1 : ℝ) ‖α i‖ =
          ∏ j ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ (1 : ℝ) < ‖α i‖), ‖α j‖ :=
      Finset.prod_congr rfl fun j hj ↦ max_eq_right (Finset.mem_filter.mp hj).2.le
    rw [hsmall, mul_one, hlarge]
  rw [← hprod_max, ← hgauss_prod, ← hmap, hgauss_f]

private lemma padicAlgCl_norm_eval_int_eq_prod_small_roots {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf_prim : f.isPrimitiveModPrime p) {α : Fin f.natDegree → PadicAlgCl p}
    (hα : IsRootEnumeration f α) (x : ℤ) :
    ‖((f.eval x : ℤ) : PadicAlgCl p)‖ =
      ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ ‖α i‖ ≤ (1 : ℝ)),
        ‖(x : PadicAlgCl p) - α i‖ := by
  classical
  let K := PadicAlgCl p
  let I : Finset (Fin f.natDegree) := Finset.univ.filter fun i ↦ ‖α i‖ ≤ (1 : ℝ)
  let J : Finset (Fin f.natDegree) := Finset.univ.filter fun i ↦ (1 : ℝ) < ‖α i‖
  have heval : ((f.eval x : ℤ) : K) =
      (f.leadingCoeff : K) * ∏ i : Fin f.natDegree, ((x : K) - α i) := by
    have h1 := congrArg (Polynomial.eval (x : K)) (map_intCastRingHom_eq_C_mul_prod_X_sub_C hα)
    simpa [eval_map, eval₂_hom, eval_prod] using h1
  have hJ_split :
      ∏ i : Fin f.natDegree, ‖(x : K) - α i‖ =
        (∏ j ∈ J, ‖(x : K) - α j‖) * (∏ i ∈ I, ‖(x : K) - α i‖) := by
    have hcompl : Finset.univ.filter (fun i : Fin f.natDegree ↦ ¬ (1 : ℝ) < ‖α i‖) = I := by
      ext i; simp [I, not_lt]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin f.natDegree ↦ (1 : ℝ) < ‖α i‖), hcompl]
  have hJ_norm : ∏ j ∈ J, ‖(x : K) - α j‖ = ∏ j ∈ J, ‖α j‖ := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_gt : (1 : ℝ) < ‖α j‖ := (Finset.mem_filter.mp hj).2
    exact padicAlgCl_norm_sub_eq_right_of_lt ((padicAlgCl_norm_intCast_le_one x).trans_lt hj_gt)
  rw [heval, norm_mul, norm_prod, hJ_split, hJ_norm, ← mul_assoc,
    padicAlgCl_leadingCoeff_mul_prod_large_roots_eq_one hf_prim hα, one_mul]

private lemma padicAlgCl_norm_discr_le_prod_small_roots {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf_prim : f.isPrimitiveModPrime p) {α : Fin f.natDegree → PadicAlgCl p}
    (hα : IsRootEnumeration f α) :
    ‖(f.discr : PadicAlgCl p)‖ ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ ‖α i‖ ≤ (1 : ℝ)),
        ∏ j ∈ (Finset.univ.filter (fun i : Fin f.natDegree ↦ ‖α i‖ ≤ (1 : ℝ))).filter (i < ·),
          ‖α i - α j‖ ^ 2 := by
  classical
  let K := PadicAlgCl p
  let I : Finset (Fin f.natDegree) := Finset.univ.filter fun i ↦ ‖α i‖ ≤ (1 : ℝ)
  let J : Finset (Fin f.natDegree) := Finset.univ.filter fun i ↦ (1 : ℝ) < ‖α i‖
  let d := f.natDegree
  have hgauss := padicAlgCl_leadingCoeff_mul_prod_large_roots_eq_one hf_prim hα
  have hnorm_discr :
      ‖(f.discr : K)‖ =
        ‖(f.leadingCoeff : K)‖ ^ (2 * d - 2) *
          ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2 := by
    have h' := congrArg (norm : K → ℝ) (discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hα)
    simpa [norm_mul, norm_pow, norm_prod, d] using h'
  -- Step 1: Bound each pairwise difference `‖α r - α s‖ ^ 2` using weights `w i = max 1 ‖α i‖`.
  let w : Fin d → ℝ := fun i ↦ if ‖α i‖ ≤ (1 : ℝ) then 1 else ‖α i‖
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    dsimp [w]; split_ifs with hi
    · exact zero_lt_one
    · exact zero_lt_one.trans (not_le.mp hi)
  have hpair_le : ∀ r s : Fin d, r < s →
      ‖α r - α s‖ ^ 2 ≤
        (if r ∈ I ∧ s ∈ I then ‖α r - α s‖ ^ 2 else 1) * (w r * w s) ^ 2 := by
    intro r s _
    by_cases hr : r ∈ I <;> by_cases hs : s ∈ I
    · have hr' : ‖α r‖ ≤ 1 := (Finset.mem_filter.mp hr).2
      have hs' : ‖α s‖ ≤ 1 := (Finset.mem_filter.mp hs).2
      simp [hr, hs, w, hr', hs']
    · have hr' : ‖α r‖ ≤ 1 := (Finset.mem_filter.mp hr).2
      have hs' : 1 < ‖α s‖ := not_le.mp (by simpa [I] using hs)
      have hsub : ‖α r - α s‖ = ‖α s‖ :=
        padicAlgCl_norm_sub_eq_right_of_lt (hr'.trans_lt hs')
      simp [hr, hs, w, hr', not_le.mpr hs', hsub]
    · have hr' : 1 < ‖α r‖ := not_le.mp (by simpa [I] using hr)
      have hs' : ‖α s‖ ≤ 1 := (Finset.mem_filter.mp hs).2
      have hsub : ‖α r - α s‖ = ‖α r‖ := by
        rw [← norm_neg, neg_sub]
        exact padicAlgCl_norm_sub_eq_right_of_lt (hs'.trans_lt hr')
      simp [hr, hs, w, not_le.mpr hr', hs', hsub]
    · have hr' : 1 < ‖α r‖ := not_le.mp (by simpa [I] using hr)
      have hs' : 1 < ‖α s‖ := not_le.mp (by simpa [I] using hs)
      have hmax : max ‖α r‖ ‖α s‖ ≤ ‖α r‖ * ‖α s‖ :=
        max_le (le_mul_of_one_le_right (by positivity) hs'.le)
          (le_mul_of_one_le_left (by positivity) hr'.le)
      have hsub : ‖α r - α s‖ ≤ ‖α r‖ * ‖α s‖ :=
        (padicAlgCl_norm_sub_le_max (α r) (α s)).trans hmax
      simp only [hr, hs, and_self, ↓reduceIte, one_mul, w, not_le.mpr hr', not_le.mpr hs']
      exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  -- Step 2: Evaluate the weight product `(∏ (w i * w j) ^ 2)` and indicator product separately.
  have hprod_all : ∏ i : Fin d, w i = ∏ j ∈ J, ‖α j‖ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ (1 : ℝ) < ‖α i‖)]
    have h1 : ∏ i ∈ J, w i = ∏ j ∈ J, ‖α j‖ :=
      Finset.prod_congr rfl fun j hj ↦ by
        have : ¬ ‖α j‖ ≤ 1 := not_le.mpr (Finset.mem_filter.mp hj).2
        simp [w, this]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ (1 : ℝ) < ‖α i‖), w i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have : ‖α i‖ ≤ 1 := not_lt.mp (Finset.mem_filter.mp hi).2
        simp [w, this]
    rw [h1, h2, mul_one]
  have hprod_w :
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2 = (∏ j ∈ J, ‖α j‖) ^ (2 * d - 2) := by
    rw [prod_Ioi_mul_sq_eq_pow w hw_pos, hprod_all]
  have hprod_I :
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (if i ∈ I ∧ j ∈ I then ‖α i - α j‖ ^ 2 else 1) =
        ∏ i ∈ I, ∏ j ∈ I.filter (i < ·), ‖α i - α j‖ ^ 2 := by
    have hinner : ∀ i : Fin d,
        ∏ j ∈ Finset.Ioi i, (if i ∈ I ∧ j ∈ I then ‖α i - α j‖ ^ 2 else 1) =
          if i ∈ I then ∏ j ∈ I.filter (i < ·), ‖α i - α j‖ ^ 2 else 1 := fun i ↦ by
      by_cases hi : i ∈ I
      · simp only [hi, true_and, ↓reduceIte]
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext j
        simp [Finset.mem_Ioi, and_comm]
      · simp [hi]
    simp_rw [hinner]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp
  -- Step 3: Cancel `‖f.leadingCoeff‖ * ∏_{j ∈ J} ‖α j‖ = 1` via the Gauss-norm identity.
  have hprod_le :
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2 ≤
        (∏ i ∈ I, ∏ j ∈ I.filter (i < ·), ‖α i - α j‖ ^ 2) *
          (∏ j ∈ J, ‖α j‖) ^ (2 * d - 2) := by
    rw [← hprod_I, ← hprod_w]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sq_nonneg _) fun i _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j hj ↦ ?_
    exact hpair_le i j (Finset.mem_Ioi.mp hj)
  calc
    ‖(f.discr : K)‖
        = ‖(f.leadingCoeff : K)‖ ^ (2 * d - 2) *
            ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2 := hnorm_discr
    _ ≤ ‖(f.leadingCoeff : K)‖ ^ (2 * d - 2) *
          ((∏ i ∈ I, ∏ j ∈ I.filter (i < ·), ‖α i - α j‖ ^ 2) *
            (∏ j ∈ J, ‖α j‖) ^ (2 * d - 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (norm_nonneg _) _)
    _ = (‖(f.leadingCoeff : K)‖ * ∏ j ∈ J, ‖α j‖) ^ (2 * d - 2) *
          ∏ i ∈ I, ∏ j ∈ I.filter (i < ·), ‖α i - α j‖ ^ 2 := by
        rw [mul_pow]; ring
    _ = ∏ i ∈ I, ∏ j ∈ I.filter (i < ·), ‖α i - α j‖ ^ 2 := by
        rw [hgauss, one_pow, one_mul]

private lemma padicAlgCl_norm_discr_le_prod_erase_sq {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf_prim : f.isPrimitiveModPrime p) {α : Fin f.natDegree → PadicAlgCl p}
    (hα : IsRootEnumeration f α) {i₀ : Fin f.natDegree}
    (hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin f.natDegree ↦ ‖α i‖ ≤ (1 : ℝ))) :
    ‖(f.discr : PadicAlgCl p)‖ ≤
      (∏ j ∈ (Finset.univ.filter (fun i : Fin f.natDegree ↦ ‖α i‖ ≤ (1 : ℝ))).erase i₀,
        ‖α i₀ - α j‖) ^ 2 := by
  classical
  let I : Finset (Fin f.natDegree) := Finset.univ.filter fun i ↦ ‖α i‖ ≤ (1 : ℝ)
  have hpair_le_one : ∀ r ∈ I, ∀ s ∈ I, ‖α r - α s‖ ^ 2 ≤ 1 := fun r hr s hs ↦ by
    have hle1 : ‖α r - α s‖ ≤ 1 :=
      (padicAlgCl_norm_sub_le_max (α r) (α s)).trans
        (max_le (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2)
    nlinarith [norm_nonneg (α r - α s)]
  -- Step 1: Drop all pairs `{r, s}` in `I` with `r < s` that do not contain `i₀`.
  have hdrop :
      ∏ r ∈ I, ∏ s ∈ I.filter (r < ·), ‖α r - α s‖ ^ 2 ≤
        ∏ r ∈ I, ∏ s ∈ I.filter (r < ·),
          (if r = i₀ ∨ s = i₀ then ‖α r - α s‖ ^ 2 else 1) := by
    refine Finset.prod_le_prod₀ (fun r _ ↦ Finset.prod_nonneg fun s _ ↦ sq_nonneg _) fun r hr ↦ ?_
    refine Finset.prod_le_prod₀ (fun s _ ↦ sq_nonneg _) fun s hs ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hpair_le_one r hr s (Finset.mem_filter.mp hs).1
  -- Step 2: Collect pairs containing `i₀` into `(∏ j ∈ I.erase i₀, ‖α i₀ - α j‖) ^ 2`.
  have hkeep :
      ∏ r ∈ I, ∏ s ∈ I.filter (r < ·), (if r = i₀ ∨ s = i₀ then ‖α r - α s‖ ^ 2 else 1) =
        (∏ j ∈ I.erase i₀, ‖α i₀ - α j‖) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase I _ hi₀]
    have hgt :
        ∏ s ∈ I.filter (i₀ < ·), (if i₀ = i₀ ∨ s = i₀ then ‖α i₀ - α s‖ ^ 2 else 1) =
          ∏ s ∈ I.filter (i₀ < ·), ‖α i₀ - α s‖ ^ 2 := by
      refine Finset.prod_congr rfl fun s _ ↦ by simp
    have hlt :
        ∏ r ∈ I.erase i₀, ∏ s ∈ I.filter (r < ·),
            (if r = i₀ ∨ s = i₀ then ‖α r - α s‖ ^ 2 else 1) =
          ∏ r ∈ I.filter (· < i₀), ‖α i₀ - α r‖ ^ 2 := by
      have hinner : ∀ r ∈ I.erase i₀,
          ∏ s ∈ I.filter (r < ·), (if r = i₀ ∨ s = i₀ then ‖α r - α s‖ ^ 2 else 1) =
            if r < i₀ then ‖α i₀ - α r‖ ^ 2 else 1 := fun r hr ↦ by
        have hr_ne : r ≠ i₀ := (Finset.mem_erase.mp hr).1
        by_cases hlt_r : r < i₀
        · have hi0_mem : i₀ ∈ I.filter (r < ·) := Finset.mem_filter.mpr ⟨hi₀, hlt_r⟩
          rw [Finset.prod_eq_single_of_mem i₀ hi0_mem]
          · simp [hlt_r, norm_sub_rev]
          · intro s _ hs_ne
            simp [hr_ne, hs_ne]
        · simp only [hlt_r, ↓reduceIte]
          refine Finset.prod_eq_one fun s hs ↦ ?_
          have hs_ne : s ≠ i₀ := fun h ↦ hlt_r (h ▸ (Finset.mem_filter.mp hs).2)
          simp [hr_ne, hs_ne]
      rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hrI⟩, hlt⟩ ↦ ⟨hrI, hlt⟩, fun ⟨hrI, hlt⟩ ↦ ⟨⟨hlt.ne, hrI⟩, hlt⟩⟩
    rw [hgt, hlt]
    have hdisj : Disjoint (I.filter (i₀ < ·)) (I.filter (· < i₀)) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2
    rw [← Finset.prod_union hdisj]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hjI, hgt⟩ | ⟨hjI, hlt⟩)
      · exact ⟨hgt.ne', hjI⟩
      · exact ⟨hlt.ne, hjI⟩
    · rintro ⟨hne, hjI⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hjI, hlt⟩
      · exact Or.inl ⟨hjI, hgt⟩
  exact (padicAlgCl_norm_discr_le_prod_small_roots hf_prim hα).trans (hdrop.trans_eq hkeep)

private lemma card_filter_congr_mod_prime_pow_le {p m k : ℕ} [NeZero p] (hkm : k ≤ m)
    {S : Finset (ZMod (p ^ m))}
    (hcongr : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ^ (m - k) ∣ ((x.val : ℤ) - (y.val : ℤ))) :
    #S ≤ p ^ k := by
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hsub : S ⊆ Finset.univ.filter
        (fun x : ZMod (p ^ m) ↦ (x.val : ZMod (p ^ (m - k))) = (x₀.val : ZMod (p ^ (m - k)))) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      have hdvd := hcongr x hx x₀ hx₀
      have hcast : ((x.val : ℤ) : ZMod (p ^ (m - k))) = ((x₀.val : ℤ) : ZMod (p ^ (m - k))) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa [Int.cast_pow, dvd_neg] using hdvd.neg_right
      simpa using hcast
    have hcard := ZMod.card_filter_val_cast_prime_pow (p := p) (a := m) (b := m - k)
      (Nat.sub_le m k) (fun y : ZMod (p ^ (m - k)) ↦ y = (x₀.val : ZMod (p ^ (m - k))))
    have h1 : #{y : ZMod (p ^ (m - k)) | y = (x₀.val : ZMod (p ^ (m - k)))} = 1 := by
      rw [show (Finset.univ.filter fun y : ZMod (p ^ (m - k)) ↦
          y = (x₀.val : ZMod (p ^ (m - k)))) = {(x₀.val : ZMod (p ^ (m - k)))} by
            ext y; simp, Finset.card_singleton]
    rw [h1, mul_one, show m - (m - k) = k by omega] at hcard
    exact (Finset.card_le_card hsub).trans hcard.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- **Prime-power Huxley congruence root bound (primitive-mod-`p` case)**: for a prime `p`,
an integer polynomial `f : ℤ[X]` with `1 ≤ f.natDegree`, `f.discr ≠ 0`, and
`f.isPrimitiveModPrime p`, the number of roots of `f` modulo `p ^ m` is at most
`f.natDegree * p ^ (padicValInt p f.discr / 2)` for every `m : ℕ`. -/
theorem card_congrRootsFinset_le_pow_padicValInt_discr_of_isPrimitiveModPrime
    {f : ℤ[X]} {p : ℕ} [Fact p.Prime] (hdeg : 1 ≤ f.natDegree) (hdiscr : f.discr ≠ 0)
    (hf_prim : f.isPrimitiveModPrime p) (m : ℕ) :
    #(f.congrRootsFinset p m) ≤ f.natDegree * p ^ (padicValInt p f.discr / 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set k : ℕ := padicValInt p f.discr / 2
  by_cases hmk : m ≤ k
  · have hle_pm : #(f.congrRootsFinset p m) ≤ p ^ m := by
      simpa using Finset.card_le_univ (f.congrRootsFinset p m)
    exact hle_pm.trans
      ((Nat.pow_le_pow_right hp.pos hmk).trans (Nat.le_mul_of_pos_left _ hdeg))
  · have hkm : k < m := Nat.lt_of_not_ge hmk
    let K := PadicAlgCl p
    have hdeg_map : (f.map (algebraMap ℤ K)).natDegree = Fintype.card (Fin f.natDegree) := by
      rw [Fintype.card_fin]
      exact natDegree_map_eq_of_injective (algebraMap ℤ K).injective_int f
    have hsplits : (f.map (algebraMap ℤ K)).Splits := IsAlgClosed.splits _
    obtain ⟨α, hα⟩ := (exists_isRootEnumeration_iff_splits hdeg_map).mpr hsplits
    let I : Finset (Fin f.natDegree) := Finset.univ.filter fun i ↦ ‖α i‖ ≤ (1 : ℝ)
    let S : Finset (ZMod (p ^ m)) := f.congrRootsFinset p m
    -- Step 1: Every congruence root `x ∈ S` satisfies `‖f(x.val)‖ ≤ p ^ (-m)`.
    have heval_root : ∀ x ∈ S,
        ‖((f.eval (x.val : ℤ) : ℤ) : K)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := fun x hx ↦ by
      rw [mem_congrRootsFinset_iff, aeval_zmod_eq_zero_iff_dvd] at hx
      rw [padicAlgCl_norm_intCast_le_pow_iff_dvd]
      simpa using hx
    by_cases hI : I.Nonempty
    · -- Step 2: Assign each congruence root `x ∈ S` to a closest integral root `i ∈ I`.
      have hmin : ∀ x : ZMod (p ^ m),
          ∃ i ∈ I, ∀ j ∈ I, ‖((x.val : ℤ) : K) - α i‖ ≤ ‖((x.val : ℤ) : K) - α j‖ := fun x ↦
        I.exists_min_image (fun i ↦ ‖((x.val : ℤ) : K) - α i‖) hI
      choose idx hidx_mem hidx_min using hmin
      -- Step 3: Bound each cluster `S.filter (fun x ↦ idx x = i)` by `p ^ k`.
      have hcluster : ∀ i ∈ I, #(S.filter fun x ↦ idx x = i) ≤ p ^ k := fun i hi ↦ by
        refine card_filter_congr_mod_prime_pow_le hkm.le fun x hx y hy ↦ ?_
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxi : idx x = i := (Finset.mem_filter.mp hx).2
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hyi : idx y = i := (Finset.mem_filter.mp hy).2
        set D : ℝ := ∏ j ∈ I.erase i, ‖α i - α j‖
        have hD_sq : ‖(f.discr : K)‖ ≤ D ^ 2 :=
          padicAlgCl_norm_discr_le_prod_erase_sq hf_prim hα hi
        have hD_nonneg : 0 ≤ D := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        have hclose : ∀ z ∈ S, idx z = i →
            ‖((z.val : ℤ) : K) - α i‖ * D ≤ (p : ℝ) ^ (-(m : ℤ)) := fun z hzS hzi ↦ by
          have hev_eq := padicAlgCl_norm_eval_int_eq_prod_small_roots hf_prim hα (z.val : ℤ)
          have hprod_ge : ‖((z.val : ℤ) : K) - α i‖ * D ≤
              ∏ j ∈ I, ‖((z.val : ℤ) : K) - α j‖ := by
            rw [← Finset.mul_prod_erase I (fun j ↦ ‖((z.val : ℤ) : K) - α j‖) hi]
            refine mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_) (norm_nonneg _)
            have hjI : j ∈ I := Finset.mem_of_mem_erase hj
            have hmin_j : ‖((z.val : ℤ) : K) - α i‖ ≤ ‖((z.val : ℤ) : K) - α j‖ := by
              rw [← hzi]; exact hidx_min z j hjI
            have hdiff : α i - α j = (((z.val : ℤ) : K) - α j) - (((z.val : ℤ) : K) - α i) := by
              ring
            rw [hdiff]
            exact (padicAlgCl_norm_sub_le_max _ _).trans (max_le le_rfl hmin_j)
          exact hprod_ge.trans (hev_eq ▸ heval_root z hzS)
        have hx_le : ‖((x.val : ℤ) : K) - α i‖ * D ≤ (p : ℝ) ^ (-(m : ℤ)) := hclose x hxS hxi
        have hy_le : ‖((y.val : ℤ) : K) - α i‖ * D ≤ (p : ℝ) ^ (-(m : ℤ)) := hclose y hyS hyi
        have hxy_mul : ‖(((x.val : ℤ) - (y.val : ℤ) : ℤ) : K)‖ * D ≤ (p : ℝ) ^ (-(m : ℤ)) := by
          have hsub : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : K) =
              (((x.val : ℤ) : K) - α i) - (((y.val : ℤ) : K) - α i) := by
            push_cast; ring
          rw [hsub]
          have hmax := padicAlgCl_norm_sub_le_max
            (((x.val : ℤ) : K) - α i) (((y.val : ℤ) : K) - α i)
          calc
            ‖(((x.val : ℤ) : K) - α i) - (((y.val : ℤ) : K) - α i)‖ * D
                ≤ max ‖((x.val : ℤ) : K) - α i‖ ‖((y.val : ℤ) : K) - α i‖ * D :=
              mul_le_mul_of_nonneg_right hmax hD_nonneg
            _ = max (‖((x.val : ℤ) : K) - α i‖ * D) (‖((y.val : ℤ) : K) - α i‖ * D) :=
              max_mul_of_nonneg _ _ hD_nonneg
            _ ≤ (p : ℝ) ^ (-(m : ℤ)) := max_le hx_le hy_le
        -- Square both sides to avoid real square roots and apply integer `p`-adic valuation.
        set z : ℤ := (x.val : ℤ) - (y.val : ℤ)
        by_cases hz : z = 0
        · rw [hz]; exact dvd_zero _
        · have hz_sq : ‖(z : K)‖ ^ 2 * ‖(f.discr : K)‖ ≤ ((p : ℝ) ^ (-(m : ℤ))) ^ 2 := by
            calc
              ‖(z : K)‖ ^ 2 * ‖(f.discr : K)‖
                  ≤ ‖(z : K)‖ ^ 2 * D ^ 2 :=
                mul_le_mul_of_nonneg_left hD_sq (sq_nonneg _)
              _ = (‖(z : K)‖ * D) ^ 2 := (mul_pow _ _ 2).symm
              _ ≤ ((p : ℝ) ^ (-(m : ℤ))) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hD_nonneg) hxy_mul 2
          rw [padicAlgCl_norm_intCast_eq_zpow hz, padicAlgCl_norm_intCast_eq_zpow hdiscr] at hz_sq
          have hpow_lhs :
              ((p : ℝ) ^ (-(padicValInt p z : ℤ))) ^ 2 *
                  (p : ℝ) ^ (-(padicValInt p f.discr : ℤ)) =
                (p : ℝ) ^ (-((2 * padicValInt p z + padicValInt p f.discr : ℕ) : ℤ)) := by
            rw [← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul, ← zpow_add₀ hp_pos.ne']
            congr 1; push_cast; ring
          have hpow_rhs :
              ((p : ℝ) ^ (-(m : ℤ))) ^ 2 = (p : ℝ) ^ (-((2 * m : ℕ) : ℤ)) := by
            rw [← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul]
            congr 1; push_cast; ring
          rw [hpow_lhs, hpow_rhs, zpow_le_zpow_iff_right₀ hp_gt1, neg_le_neg_iff,
            Nat.cast_le] at hz_sq
          have hval : m - k ≤ padicValInt p z := by omega
          exact (padicValInt_dvd_iff (m - k) z).mpr (Or.inr hval)
      have hcard_S : #S = ∑ i ∈ I, #(S.filter fun x ↦ idx x = i) :=
        Finset.card_eq_sum_card_fiberwise (fun x _ ↦ hidx_mem x)
      calc
        #S = ∑ i ∈ I, #(S.filter fun x ↦ idx x = i) := hcard_S
        _ ≤ ∑ _i ∈ I, p ^ k := Finset.sum_le_sum hcluster
        _ = #I * p ^ k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ f.natDegree * p ^ k := by
          refine Nat.mul_le_mul_right _ ?_
          simpa using Finset.card_le_univ I
    · -- When `I = ∅` and `m ≥ 1`, every integer `x` has `‖f(x)‖ = 1 > p ^ (-m)`, so `S = ∅`.
      have hI_empty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hev := padicAlgCl_norm_eval_int_eq_prod_small_roots hf_prim hα (x.val : ℤ)
        have h1 : ‖((f.eval (x.val : ℤ) : ℤ) : K)‖ = 1 := by
          simpa [I, hI_empty] using hev
        have hle := heval_root x hx
        rw [h1] at hle
        have hlt : (p : ℝ) ^ (-(m : ℤ)) < 1 := by
          rw [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp_gt1]
          omega
        linarith
      rw [show #(f.congrRootsFinset p m) = #S from rfl, hS_empty, Finset.card_empty]
      exact Nat.zero_le _

private lemma exists_prime_pow_mul_isPrimitiveModPrime {f : ℤ[X]} (hf : f ≠ 0)
    (p : ℕ) [Fact p.Prime] :
    ∃ (a : ℕ) (g : ℤ[X]), g.isPrimitiveModPrime p ∧ f = C ((p : ℤ) ^ a) * g := by
  have hcontent_ne : f.content ≠ 0 := content_eq_zero_iff.not.mpr hf
  let a : ℕ := padicValInt p f.content
  have ha_dvd : (p : ℤ) ^ a ∣ f.content := padicValInt_dvd f.content
  have hC_dvd : C ((p : ℤ) ^ a) ∣ f := dvd_content_iff_C_dvd.mp ha_dvd
  obtain ⟨g, hg⟩ := hC_dvd
  refine ⟨a, g, ?_, hg⟩
  rw [isPrimitiveModPrime_iff_not_C_dvd]
  intro hp_dvd_g
  have hpow_succ : C ((p : ℤ) ^ (a + 1)) ∣ f := by
    obtain ⟨h, hh⟩ := hp_dvd_g
    refine ⟨h, ?_⟩
    rw [hg, hh, pow_succ, map_mul, mul_assoc]
  have hdvd_content : (p : ℤ) ^ (a + 1) ∣ f.content := dvd_content_iff_C_dvd.mpr hpow_succ
  have hle := (padicValInt_dvd_iff (a + 1) f.content).mp hdvd_content
  rcases hle with h0 | hle
  · exact hcontent_ne h0
  · exact Nat.not_succ_le_self a hle

/-- **Unconditional prime-power Huxley congruence root bound**: for any prime `p`, any integer
polynomial `f : ℤ[X]` with `2 ≤ f.natDegree` and `f.discr ≠ 0`, and any exponent `m : ℕ`,
`#(f.congrRootsFinset p m) ≤ f.natDegree * p ^ (padicValInt p f.discr / 2)`. -/
theorem card_congrRootsFinset_le_natDegree_mul_pow_padicValInt_discr
    {f : ℤ[X]} {p : ℕ} [Fact p.Prime] (hdeg : 2 ≤ f.natDegree) (hdiscr : f.discr ≠ 0) (m : ℕ) :
    #(f.congrRootsFinset p m) ≤ f.natDegree * p ^ (padicValInt p f.discr / 2) := by
  have hp : p.Prime := Fact.out
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  -- Step 1: Factor out the `p`-adic content `f = p ^ a * g` with `g` primitive modulo `p`.
  obtain ⟨a, g, hg_prim, hfg⟩ := exists_prime_pow_mul_isPrimitiveModPrime hf_ne p
  have hpa_ne : ((p : ℤ) ^ a) ≠ 0 := pow_ne_zero a (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hg_deg : g.natDegree = f.natDegree := by
    rw [hfg, natDegree_C_mul hpa_ne]
  have hdiscr_eq : f.discr = ((p : ℤ) ^ a) ^ (2 * g.natDegree - 2) * g.discr := by
    rw [hfg, TauCeti.discr_C_mul _ hpa_ne]
  have hg_discr : g.discr ≠ 0 := fun h0 ↦ hdiscr (by rw [hdiscr_eq, h0, mul_zero])
  have hval_discr :
      padicValInt p f.discr = (2 * f.natDegree - 2) * a + padicValInt p g.discr := by
    rw [hdiscr_eq, hg_deg, ← pow_mul, mul_comm a,
      padicValInt.mul (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)) hg_discr]
    congr 1
    rw [← Nat.cast_pow, padicValInt.of_nat, Nat.multiplicity_prime_pow]
  have hval_ge : a + padicValInt p g.discr / 2 ≤ padicValInt p f.discr / 2 := by
    rw [hval_discr]
    have hcoeff : 2 ≤ 2 * f.natDegree - 2 := by omega
    have h2a : 2 * a ≤ (2 * f.natDegree - 2) * a := Nat.mul_le_mul_right a hcoeff
    omega
  -- Step 2: Handle `m ≤ a` trivially and reduce `m > a` to `g` modulo `p ^ (m - a)`.
  by_cases hma : m ≤ a
  · have hle_pm : #(f.congrRootsFinset p m) ≤ p ^ m := by
      simpa using Finset.card_le_univ (f.congrRootsFinset p m)
    exact hle_pm.trans
      ((Nat.pow_le_pow_right hp.pos (hma.trans (le_trans (Nat.le_add_right _ _) hval_ge))).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < f.natDegree)))
  · have ham : a ≤ m := Nat.le_of_not_ge hma
    have hcard_eq :
        #(f.congrRootsFinset p m) = p ^ a * #(g.congrRootsFinset p (m - a)) := by
      have haeval_iff : ∀ x : ZMod (p ^ m),
          aeval x f = 0 ↔ aeval (x.val : ZMod (p ^ (m - a))) g = 0 := fun x ↦ by
        have h1 := aeval_zmod_eq_zero_iff_dvd f (p ^ m) x
        have h2 : aeval (x.val : ZMod (p ^ (m - a))) g = 0 ↔
            ((p ^ (m - a) : ℕ) : ℤ) ∣ g.eval (x.val : ℤ) := by
          rw [show (x.val : ZMod (p ^ (m - a))) = ((x.val : ℤ) : ZMod (p ^ (m - a))) by simp]
          exact aeval_intCast_zmod_eq_zero_iff_dvd g (p ^ (m - a)) (x.val : ℤ)
        have heval_fg : f.eval (x.val : ℤ) = (p : ℤ) ^ a * g.eval (x.val : ℤ) := by
          rw [hfg, eval_mul, eval_C]
        have hpow_m : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ a * ((p ^ (m - a) : ℕ) : ℤ) := by
          push_cast; rw [← pow_add, Nat.add_sub_of_le ham]
        rw [h1, h2, heval_fg, hpow_m]
        exact mul_dvd_mul_iff_left hpa_ne
      have hfilter :
          f.congrRootsFinset p m =
            Finset.univ.filter fun x : ZMod (p ^ m) ↦ aeval (x.val : ZMod (p ^ (m - a))) g = 0 := by
        ext x; simp [haeval_iff]
      rw [hfilter, ZMod.card_filter_val_cast_prime_pow (Nat.sub_le m a)
        (fun y : ZMod (p ^ (m - a)) ↦ aeval y g = 0), show m - (m - a) = a by omega,
        congrRootsFinset_def]
    have hg_bound :=
      card_congrRootsFinset_le_pow_padicValInt_discr_of_isPrimitiveModPrime
        (by omega : 1 ≤ g.natDegree) hg_discr hg_prim (m - a)
    rw [hcard_eq]
    calc
      p ^ a * #(g.congrRootsFinset p (m - a))
          ≤ p ^ a * (f.natDegree * p ^ (padicValInt p g.discr / 2)) :=
        Nat.mul_le_mul_left _ (hg_deg ▸ hg_bound)
      _ = f.natDegree * p ^ (a + padicValInt p g.discr / 2) := by
        rw [pow_add]; ring
      _ ≤ f.natDegree * p ^ (padicValInt p f.discr / 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hval_ge)

end PadicHuxley

section GeneralModulusHuxley

/-- **Huxley's univariate polynomial congruence root bound (exact squared integer form)**:
for any `f : ℤ[X]` with `2 ≤ f.natDegree` and `f.discr ≠ 0`, and any nonzero modulus `ℓ : ℕ`,
`#(f.modRootsFinset ℓ) ^ 2 ≤ (f.natDegree ^ ω(ℓ)) ^ 2 * f.discr.natAbs`. -/
theorem card_modRootsFinset_sq_le_pow_omega_mul_natAbs_discr {f : ℤ[X]}
    (hdeg : 2 ≤ f.natDegree) (hdiscr : f.discr ≠ 0) (ℓ : ℕ) [NeZero ℓ] :
    #(f.modRootsFinset ℓ) ^ 2 ≤
      (f.natDegree ^ ArithmeticFunction.cardDistinctFactors ℓ) ^ 2 * f.discr.natAbs := by
  rw [card_modRootsFinset_eq_prod_primeFactors, ← Finset.prod_pow]
  -- Step 1: Apply the prime-power Huxley bound to each factor `p ∈ ℓ.primeFactors`.
  have hprod_le :
      ∏ p ∈ ℓ.primeFactors.attach,
          (have : NeZero (p.1 ^ ℓ.factorization p.1) :=
            ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
          #(f.congrRootsFinset p.1 (ℓ.factorization p.1)) ^ 2) ≤
        ∏ p ∈ ℓ.primeFactors.attach,
          (f.natDegree ^ 2 * p.1 ^ (2 * (padicValInt p.1 f.discr / 2))) := by
    refine Finset.prod_le_prod fun p _ ↦ ?_
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have : NeZero (p.1 ^ ℓ.factorization p.1) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    have hprime := card_congrRootsFinset_le_natDegree_mul_pow_padicValInt_discr
      (p := p.1) hdeg hdiscr (ℓ.factorization p.1)
    have hsq := Nat.pow_le_pow_left hprime 2
    simpa [mul_pow, ← pow_mul, mul_comm 2] using hsq
  have hprod_deg :
      ∏ _p ∈ ℓ.primeFactors.attach, f.natDegree ^ 2 =
        (f.natDegree ^ ArithmeticFunction.cardDistinctFactors ℓ) ^ 2 := by
    rw [Finset.prod_const, Finset.card_attach,
      ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      ← pow_mul, ← pow_mul, mul_comm]
  -- Step 2: Collect prime powers dividing `f.discr` to bound their product by `f.discr.natAbs`.
  have hprod_discr_le :
      ∏ p ∈ ℓ.primeFactors.attach, p.1 ^ (2 * (padicValInt p.1 f.discr / 2)) ≤
        f.discr.natAbs := by
    have hpos : 0 < f.discr.natAbs := Int.natAbs_pos.mpr hdiscr
    have hdvd :
        ((∏ p ∈ ℓ.primeFactors, p ^ (2 * (padicValInt p f.discr / 2)) : ℕ) : ℤ) ∣ f.discr := by
      push_cast
      refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
      · intro p hp q hq hpq
        have hcop : (p ^ (2 * (padicValInt p f.discr / 2))).Coprime
            (q ^ (2 * (padicValInt q f.discr / 2))) :=
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
        simpa [Nat.cast_pow] using hcop.isCoprime
      · have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        have hle : 2 * (padicValInt p f.discr / 2) ≤ padicValInt p f.discr :=
          Nat.mul_div_le _ 2
        exact (padicValInt_dvd_iff _ f.discr).mpr (Or.inr hle)
    have hdvd_nat :
        ∏ p ∈ ℓ.primeFactors.attach, p.1 ^ (2 * (padicValInt p.1 f.discr / 2)) ∣
          f.discr.natAbs := by
      rw [Finset.prod_attach ℓ.primeFactors fun p ↦ p ^ (2 * (padicValInt p f.discr / 2))]
      exact Int.ofNat_dvd_left.mp hdvd
    exact Nat.le_of_dvd hpos hdvd_nat
  calc
    ∏ p ∈ ℓ.primeFactors.attach,
        (have : NeZero (p.1 ^ ℓ.factorization p.1) :=
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
        #(f.congrRootsFinset p.1 (ℓ.factorization p.1)) ^ 2)
        ≤ ∏ p ∈ ℓ.primeFactors.attach,
            (f.natDegree ^ 2 * p.1 ^ (2 * (padicValInt p.1 f.discr / 2))) := hprod_le
    _ = (∏ _p ∈ ℓ.primeFactors.attach, f.natDegree ^ 2) *
          (∏ p ∈ ℓ.primeFactors.attach, p.1 ^ (2 * (padicValInt p.1 f.discr / 2))) :=
        Finset.prod_mul_distrib
    _ = (f.natDegree ^ ArithmeticFunction.cardDistinctFactors ℓ) ^ 2 *
          (∏ p ∈ ℓ.primeFactors.attach, p.1 ^ (2 * (padicValInt p.1 f.discr / 2))) := by
        rw [hprod_deg]
    _ ≤ (f.natDegree ^ ArithmeticFunction.cardDistinctFactors ℓ) ^ 2 * f.discr.natAbs :=
        Nat.mul_le_mul_left _ hprod_discr_le

/-- **Huxley's univariate polynomial congruence root bound (real square-root form)**:
for any `f : ℤ[X]` with `2 ≤ f.natDegree` and `f.discr ≠ 0`, and any nonzero modulus `ℓ : ℕ`,
`(#(f.modRootsFinset ℓ) : ℝ) ≤ (f.natDegree : ℝ) ^ ω(ℓ) * Real.sqrt |(f.discr : ℝ)|`. -/
theorem card_modRootsFinset_le_pow_omega_mul_sqrt_discr {f : ℤ[X]}
    (hdeg : 2 ≤ f.natDegree) (hdiscr : f.discr ≠ 0) (ℓ : ℕ) [NeZero ℓ] :
    (#(f.modRootsFinset ℓ) : ℝ) ≤
      (f.natDegree : ℝ) ^ ArithmeticFunction.cardDistinctFactors ℓ *
        Real.sqrt |(f.discr : ℝ)| := by
  have hsq_nat := card_modRootsFinset_sq_le_pow_omega_mul_natAbs_discr hdeg hdiscr ℓ
  have hsq_real :
      (#(f.modRootsFinset ℓ) : ℝ) ^ 2 ≤
        ((f.natDegree : ℝ) ^ ArithmeticFunction.cardDistinctFactors ℓ *
          Real.sqrt |(f.discr : ℝ)|) ^ 2 := by
    have hcast :
        (#(f.modRootsFinset ℓ) : ℝ) ^ 2 ≤
          ((f.natDegree : ℝ) ^ ArithmeticFunction.cardDistinctFactors ℓ) ^ 2 *
            (f.discr.natAbs : ℝ) := by
      exact_mod_cast hsq_nat
    have habs : (f.discr.natAbs : ℝ) = |(f.discr : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← habs]
    exact hcast
  exact le_of_sq_le_sq hsq_real (by positivity)

/-- Degree-upper-bound form of Huxley's univariate polynomial congruence root bound: for any
`f : ℤ[X]` with `2 ≤ f.natDegree`, `f.natDegree ≤ d`, and `f.discr ≠ 0`, and any nonzero `ℓ : ℕ`,
`(#(f.modRootsFinset ℓ) : ℝ) ≤ (d : ℝ) ^ ω(ℓ) * Real.sqrt |(f.discr : ℝ)|`. -/
theorem card_modRootsFinset_le_pow_omega_mul_sqrt_discr_of_le {f : ℤ[X]} {d : ℕ}
    (hdeg : 2 ≤ f.natDegree) (hd : f.natDegree ≤ d) (hdiscr : f.discr ≠ 0) (ℓ : ℕ) [NeZero ℓ] :
    (#(f.modRootsFinset ℓ) : ℝ) ≤
      (d : ℝ) ^ ArithmeticFunction.cardDistinctFactors ℓ * Real.sqrt |(f.discr : ℝ)| := by
  refine (card_modRootsFinset_le_pow_omega_mul_sqrt_discr hdeg hdiscr ℓ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) _

end GeneralModulusHuxley

section Witnesses

/-- Sharp equality witness for Huxley's congruence root bound: for `Q = X * (X + 1) : ℤ[X]`,
`Q.natDegree = 2`, `Q.discr = 1`, and at `ℓ = 6` (`ω(6) = 2`),
`#(Q.modRootsFinset 6) = 4 = 2 ^ ω(6) * √|Q.discr|`. -/
theorem card_modRootsFinset_X_mul_X_add_one_six :
    let Q : ℤ[X] := X * (X + 1)
    Q.natDegree = 2 ∧
    Q.discr = 1 ∧
    ArithmeticFunction.cardDistinctFactors 6 = 2 ∧
    #(Q.modRootsFinset 6) = 4 ∧
    (#(Q.modRootsFinset 6) : ℝ) =
      (Q.natDegree : ℝ) ^ ArithmeticFunction.cardDistinctFactors 6 *
        Real.sqrt |(Q.discr : ℝ)| := by
  intro Q
  have hQ_eq : Q = X ^ 2 + X := by dsimp [Q]; ring
  have hdeg : Q.natDegree = 2 := by
    rw [hQ_eq]; compute_degree!
  have hdeg' : Q.degree = 2 := by
    rw [hQ_eq]; compute_degree!
  have hdiscr : Q.discr = 1 := by
    rw [discr_of_degree_eq_two hdeg', hQ_eq]
    simp [coeff_X_pow, coeff_X]
  have homega : ArithmeticFunction.cardDistinctFactors 6 = 2 := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide
  have hcheck : ∀ k ∈ Finset.range 6,
      ((k : ZMod 6) * ((k : ZMod 6) + 1) = 0 ↔
        (k : ZMod 6) ∈ ({0, 2, 3, 5} : Finset (ZMod 6))) := by decide
  have hfin : Q.modRootsFinset 6 = {0, 2, 3, 5} := by
    ext x
    rw [mem_modRootsFinset_iff]
    have hev : aeval x Q = x * (x + 1) := by simp [Q]
    rw [hev]
    simpa [ZMod.natCast_zmod_val] using hcheck x.val (Finset.mem_range.mpr (ZMod.val_lt x))
  have hcard : #(Q.modRootsFinset 6) = 4 := by rw [hfin]; decide
  refine ⟨hdeg, hdiscr, homega, hcard, ?_⟩
  rw [hcard, hdeg, hdiscr, homega]
  norm_num

/-- Sharpness counterexample showing the hypothesis `2 ≤ f.natDegree` cannot be dropped from
Huxley's bound without primitivity: `f = C 2 * X : ℤ[X]` has `f.natDegree = 1`, `f.discr = 1 ≠ 0`,
and `#(f.modRootsFinset 2) = 2 > 1 = 1 ^ ω(2) * √|f.discr|`. -/
theorem exists_linear_nonprimitive_counterexample_huxley :
    ∃ f : ℤ[X],
      f = C 2 * X ∧
      f.natDegree = 1 ∧
      f.discr = 1 ∧
      #(f.modRootsFinset 2) = 2 ∧
      (f.natDegree : ℝ) ^ ArithmeticFunction.cardDistinctFactors 2 *
        Real.sqrt |(f.discr : ℝ)| < (#(f.modRootsFinset 2) : ℝ) := by
  let f : ℤ[X] := C 2 * X
  have hdeg : f.natDegree = 1 := by
    dsimp [f]; compute_degree!
  have hdeg' : f.degree = 1 := by
    dsimp [f]; compute_degree!
  have hdiscr : f.discr = 1 := discr_of_degree_eq_one hdeg'
  have homega : ArithmeticFunction.cardDistinctFactors 2 = 1 :=
    ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two
  have hfin : f.modRootsFinset 2 = Finset.univ := by
    ext x
    simp [f, map_ofNat, show (2 : ZMod 2) = 0 from rfl]
  have hcard : #(f.modRootsFinset 2) = 2 := by
    rw [hfin, Finset.card_univ, ZMod.card]
  refine ⟨f, rfl, hdeg, hdiscr, hcard, ?_⟩
  rw [hcard, hdeg, hdiscr, homega]
  norm_num

end Witnesses

end Polynomial
