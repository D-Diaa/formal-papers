/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence.BernoulliLValues

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Arbitrary-Order Carlitz--Kummer Integrality, Cyclotomic $L$-Valuations, and Galois-Orbit Norms

Standalone textbook extension of `BernoulliLValues` to Dirichlet characters $\chi$ of arbitrary
finite order $d \ge 1$ valued in number fields $K$ (including cyclotomic fields
$K_\chi = \mathbb{Q}(\zeta_d)$), their localized rings of integers $\mathcal{O}_{K, \mathfrak{q}}$,
their $\mathfrak{q}$-adic completions, and DVR extensions $\mathcal{O}' / \mathbb{Z}_\ell$,
proved under standard Lean axioms.

## Main results

* **Carlitz--Kummer integrality**: `generalizedBernoulli_generating_function`,
  `natCast_pow_mul_dirichletLValueNegInt_mem_of_sum_eq_zero`,
  `carlitz_dirichletLValueNegInt_mem_of_ne_one`, `carlitz_composite_dirichletLValueNegInt_mem`,
  `not_dvd_den_dirichletLValueNegInt_modOne_of_nonKummerPole`,
  `dirichletLValueNegInt_one_eq_moebius_mul`, `carlitz_kummer_dirichletLValueNegInt_mem`,
  and weight-regime corollaries (`_of_two_mul_pred_lt`, `_two_mul_pred`, `_of_odd_succ`).
* **DVR $L$-values & $\mathbb{Q}$-agreement**: `padicLValueIntDvr`, `padicValLValueDvr`,
  `padicLValueIntDvr_padicInt_eq_padicLValueInt`, `padicValLValueDvr_padicInt_eq_padicValLValue`,
  `carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger`,
  `carlitz_kummer_dirichletLValueNegInt_mem_dvr`, `addVal_valuationInteger_eq_multiplicity`,
  `addVal_adicCompletionIntegers_eq_addVal_valuationInteger`.
* **Galois-orbit norm identity & sharpness**:
  `algebraMap_norm_dirichletLValueNegInt_eq_prod_embeddings`,
  `norm_dirichletLValueNegInt_eq_prod_automorphisms`,
  `padicValNat_norm_int_eq_sum_inertiaDeg_mul_multiplicity`,
  `galoisOrbit_norm_valuation_dirichletLValueNegInt`, `rational_dirichletChar_values`,
  `rational_dirichletChar_orderOf_le_two`, `not_exists_rational_dirichletChar_order_ge_three`.

## References

* L. Carlitz, *Arithmetic properties of generalized Bernoulli numbers*, J. Reine Angew. Math.
  **202** (1959), 174--182, doi:10.1515/crll.1959.202.174.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), 1--277, doi:10.1007/s00222-013-0448-1.
* M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. **27** (2014), 753--862, doi:10.1090/S0894-0347-2014-00786-4.
-/

public noncomputable section

open scoped BigOperators NumberField
open IsDedekindDomain

namespace PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence

/-! ### 1. Exponential Generating Function and Carlitz--Kummer Integrality -/

section CarlitzGeneratingFunction

private lemma charZero_of_algebra_rat {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A] :
    CharZero A :=
  ⟨fun a b h ↦ Nat.cast_injective (R := ℚ)
    ((RingHom.injective (algebraMap ℚ A)) (by simpa only [map_natCast] using h))⟩

/-- In any integral domain $\mathbb{Q}$-algebra $A$, `dirichletLValueNegInt k χ` satisfies
$L(1 - k, \chi) = -B_{k, \chi} \cdot k^{-1}$. -/
theorem dirichletLValueNegInt_eq_neg_mul_inv {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    {M : ℕ} [NeZero M] (k : ℕ) (χ : DirichletCharacter A M) :
    dirichletLValueNegInt k χ = -(χ.generalizedBernoulli k) * algebraMap ℚ A (k : ℚ)⁻¹ := by
  have : CharZero A := charZero_of_algebra_rat
  let K := FractionRing A
  have : CharZero K := IsFractionRing.charZero A
  let f : A →ₐ[ℚ] K :=
    { toRingHom := algebraMap A K
      commutes' := fun q ↦ RingHom.congr_fun
        (Subsingleton.elim ((algebraMap A K).comp (algebraMap ℚ A)) (algebraMap ℚ K)) q }
  apply IsFractionRing.injective A K
  have h1 := map_dirichletLValueNegInt k χ f
  rw [dirichletLValueNegInt_eq_neg_div] at h1
  change algebraMap A K (dirichletLValueNegInt k χ) = _ at h1
  rw [h1, map_mul, map_neg, show algebraMap A K (algebraMap ℚ A (k : ℚ)⁻¹) =
      algebraMap ℚ K (k : ℚ)⁻¹ from f.commutes _, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
    div_eq_mul_inv]
  congr 2
  exact (DirichletCharacter.map_generalizedBernoulli χ f k).symm

private lemma hurwitzCoeff_exp_sub_one_pow_int (m n : ℕ) :
    ∃ z : ℤ, (n.factorial : ℚ) * PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ m) = z := by
  induction m generalizing n with
  | zero =>
    by_cases hn : n = 0
    · exact ⟨1, by simp [hn]⟩
    · exact ⟨0, by simp [PowerSeries.coeff_one, hn]⟩
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.mul_sum]
    have hterm : ∀ p ∈ Finset.antidiagonal n, ∃ z : ℤ, (n.factorial : ℚ) *
        (PowerSeries.coeff p.1 ((PowerSeries.exp ℚ - 1) ^ m) *
          PowerSeries.coeff p.2 (PowerSeries.exp ℚ - 1)) = z := fun p hp ↦ by
      have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      obtain ⟨z₁, hz₁⟩ := ih p.1
      by_cases hp2 : p.2 = 0
      · exact ⟨0, by simp [hp2, PowerSeries.constantCoeff_exp]⟩
      · have hbin : (n.factorial : ℚ) =
            (n.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ) := by
          have := Nat.choose_mul_factorial_mul_factorial (show p.1 ≤ n by omega)
          rw [show n - p.1 = p.2 by omega] at this; exact_mod_cast this.symm
        refine ⟨(n.choose p.1 : ℤ) * z₁, ?_⟩
        rw [hbin, show PowerSeries.coeff p.2 (PowerSeries.exp ℚ - 1) = (p.2.factorial : ℚ)⁻¹ by
          simp [PowerSeries.coeff_exp, PowerSeries.coeff_one, hp2, one_div]]
        have hf2 : (p.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show (n.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ) *
              (PowerSeries.coeff p.1 ((PowerSeries.exp ℚ - 1) ^ m) * (p.2.factorial : ℚ)⁻¹) =
            (n.choose p.1 : ℚ) *
              ((p.1.factorial : ℚ) * PowerSeries.coeff p.1 ((PowerSeries.exp ℚ - 1) ^ m)) by
          field_simp [hf2], hz₁]; push_cast; rfl
    choose f hf using hterm
    refine ⟨∑ p ∈ (Finset.antidiagonal n).attach, f p.1 p.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
    exact Finset.sum_congr rfl fun p _ ↦ hf p.1 p.2

private lemma hurwitzCoeff_aeval_exp_sub_one_mem {A : Type*} [CommRing A] [Algebra ℚ A]
    (R : Subring A) (P : Polynomial A) (hP : ∀ j, P.coeff j ∈ R) (n : ℕ) :
    (n.factorial : A) * PowerSeries.coeff n (Polynomial.aeval (PowerSeries.exp A - 1) P) ∈ R := by
  rw [show Polynomial.aeval (PowerSeries.exp A - 1) P =
      ∑ j ∈ P.support, PowerSeries.C (P.coeff j) * (PowerSeries.exp A - 1) ^ j by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl,
    map_sum, Finset.mul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, show PowerSeries.exp A - 1 =
      PowerSeries.map (algebraMap ℚ A) (PowerSeries.exp ℚ - 1) by
    rw [map_sub, PowerSeries.map_exp, map_one], ← map_pow, PowerSeries.coeff_map]
  obtain ⟨z, hz⟩ := hurwitzCoeff_exp_sub_one_pow_int j n
  rw [mul_left_comm, show (n.factorial : A) * algebraMap ℚ A (PowerSeries.coeff n
      ((PowerSeries.exp ℚ - 1) ^ j)) = (z : A) by
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (algebraMap ℚ A) hz]
  exact R.mul_mem (hP j) (intCast_mem R z)

private lemma coeff_cancel_exp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A]
    {F G : PowerSeries A} (h : (PowerSeries.exp A - 1) * F = (PowerSeries.exp A - 1) * G) :
    F = G := by
  have h0 : (PowerSeries.exp A - 1) * (F - G) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
  suffices H : F - G = 0 from sub_eq_zero.mp H
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff (n + 1)) h0
    rw [map_zero, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 1] at hc
    · simpa [PowerSeries.coeff_exp, PowerSeries.coeff_one] using hc
    · intro k hk hk1; rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · simp [hk0, PowerSeries.constantCoeff_exp]
      · have hih := ih (n + 1 - k) (by omega); rw [map_zero] at hih; rw [hih, mul_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma hurwitz_extract_mem_subring_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    (R : Subring A) {D Q : Polynomial A} {h : ℕ → A}
    (hD : ∀ j, D.coeff j ∈ R) (hQ : ∀ j, Q.coeff j ∈ R)
    (heq : Polynomial.aeval (PowerSeries.exp A - 1) D *
        PowerSeries.mk (fun n ↦ algebraMap ℚ A (n.factorial : ℚ)⁻¹ * h n) =
      Polynomial.aeval (PowerSeries.exp A - 1) Q) :
    ∀ m : ℕ, (D.coeff 0) ^ (m + 1) * h m ∈ R := by
  let F : PowerSeries A := PowerSeries.mk (fun n ↦ algebraMap ℚ A (n.factorial : ℚ)⁻¹ * h n)
  let d : A := D.coeff 0
  have hD0 : PowerSeries.coeff 0 (Polynomial.aeval (PowerSeries.exp A - 1) D) = d := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def, map_sum, Finset.sum_eq_single 0]
    · simp [d]
    · intro j _ hj0
      simp [PowerSeries.constantCoeff_exp, zero_pow hj0]
    · intro h0; simp only [Polynomial.mem_support_iff, not_not] at h0; simp [h0]
  have hcan : ∀ n : ℕ, (n.factorial : A) * algebraMap ℚ A (n.factorial : ℚ)⁻¹ = 1 := fun n ↦ by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hc := congrArg (fun S ↦ (m.factorial : A) * PowerSeries.coeff m S) heq
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum, Finset.sum_range_succ', add_comm] at hc
    have ht0 : (m.factorial : A) * (PowerSeries.coeff 0 (Polynomial.aeval (PowerSeries.exp A - 1) D)
        * PowerSeries.coeff (m - 0) F) = d * h m := by
      rw [Nat.sub_zero, hD0, PowerSeries.coeff_mk,
        show (m.factorial : A) * (d * (algebraMap ℚ A (m.factorial : ℚ)⁻¹ * h m)) =
          d * (((m.factorial : A) * algebraMap ℚ A (m.factorial : ℚ)⁻¹) * h m) by ring,
        hcan m, one_mul]
    rw [ht0] at hc
    have hmul := congrArg (fun x ↦ d ^ m * x) hc
    rw [mul_add, Finset.mul_sum, show d ^ m * (d * h m) = d ^ (m + 1) * h m by
      rw [pow_succ]; ring] at hmul
    rw [eq_sub_of_add_eq hmul]
    refine R.sub_mem (R.mul_mem (pow_mem (hD 0) m) (hurwitzCoeff_aeval_exp_sub_one_mem R Q hQ m))
      (sum_mem fun j hj ↦ ?_)
    rw [Finset.mem_range] at hj
    have hbinA : (m.factorial : A) =
        (m.choose (j + 1) : A) * ((j + 1).factorial : A) * ((m - (j + 1)).factorial : A) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := A))
        (Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ m)).symm
    have hterm : d ^ m * ((m.factorial : A) *
          (PowerSeries.coeff (j + 1) (Polynomial.aeval (PowerSeries.exp A - 1) D) *
            PowerSeries.coeff (m - (j + 1)) F)) =
        (m.choose (j + 1) : A) * (((j + 1).factorial : A) *
          PowerSeries.coeff (j + 1) (Polynomial.aeval (PowerSeries.exp A - 1) D)) *
          d ^ j * (d ^ (m - (j + 1) + 1) * h (m - (j + 1))) := by
      rw [PowerSeries.coeff_mk, hbinA,
        show d ^ m = d ^ j * d ^ (m - (j + 1) + 1) by rw [← pow_add]; congr 1; omega]
      calc _ = (m.choose (j + 1) : A) * (((j + 1).factorial : A) *
              PowerSeries.coeff (j + 1) (Polynomial.aeval (PowerSeries.exp A - 1) D)) *
            d ^ j * (d ^ (m - (j + 1) + 1) *
              (((m - (j + 1)).factorial : A) * algebraMap ℚ A ((m - (j + 1)).factorial : ℚ)⁻¹ *
                h (m - (j + 1)))) := by ring
        _ = _ := by rw [hcan (m - (j + 1)), one_mul]
    rw [hterm]
    exact R.mul_mem (R.mul_mem (R.mul_mem (natCast_mem R _)
      (hurwitzCoeff_aeval_exp_sub_one_mem R D hD (j + 1))) (pow_mem (hD 0) j))
      (ih (m - (j + 1)) (by omega))

private lemma add_one_pow_coeff_mem {A : Type*} [CommRing A] (R : Subring A) (n j : ℕ) :
    ((Polynomial.X + (1 : Polynomial A)) ^ n).coeff j ∈ R := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  refine sum_mem fun r _ ↦ ?_
  rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  split_ifs <;> simp [natCast_mem R (n.choose r)]

private lemma geom_poly_coeffs_mem {A : Type*} [CommRing A] (R : Subring A) (n j : ℕ) :
    (∑ i ∈ Finset.range n, (Polynomial.X + (1 : Polynomial A)) ^ i).coeff j ∈ R := by
  rw [Polynomial.finsetSum_coeff]; exact sum_mem fun i _ ↦ add_one_pow_coeff_mem R i j

private lemma geom_poly_coeff_zero {A : Type*} [CommRing A] (n : ℕ) :
    (∑ i ∈ Finset.range n, (Polynomial.X + (1 : Polynomial A)) ^ i).coeff 0 = (n : A) := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl fun i _ ↦ (by
    simp [Polynomial.coeff_zero_eq_eval_zero] :
      ((Polynomial.X + (1 : Polynomial A)) ^ i).coeff 0 = (1 : A)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma geom_exp_pow_eval {A : Type*} [CommRing A] [Algebra ℚ A] (m n : ℕ) :
    (PowerSeries.exp A ^ m - 1) *
      Polynomial.aeval (PowerSeries.exp A - 1)
        (∑ j ∈ Finset.range n, ((Polynomial.X + (1 : Polynomial A)) ^ m) ^ j) =
      PowerSeries.exp A ^ (m * n) - 1 := by
  rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ show
      (PowerSeries.exp A ^ m - 1) * Polynomial.aeval (PowerSeries.exp A - 1)
        (((Polynomial.X + (1 : Polynomial A)) ^ m) ^ j) =
      (PowerSeries.exp A ^ m) ^ (j + 1) - (PowerSeries.exp A ^ m) ^ j by
    rw [map_pow, map_pow, map_add, Polynomial.aeval_X, map_one, sub_add_cancel]; ring,
    Finset.sum_range_sub (fun j ↦ (PowerSeries.exp A ^ m) ^ j), pow_zero, ← pow_mul]

/-- **Exponential generating function for generalized Bernoulli numbers**: for any commutative
$\mathbb{Q}$-algebra $A$, modulus $M \ge 1$, and Dirichlet character
$\chi : (\mathbb{Z}/M\mathbb{Z}) \to A$,
$$(e^{M X} - 1) \sum_{n = 0}^\infty \frac{B_{n, \chi}}{n!} X^n =
  X \sum_{a \in \mathbb{Z}/M\mathbb{Z}} \chi(a) \, e^{\tilde{a} X}.$$ -/
theorem generalizedBernoulli_generating_function {A : Type*} [CommRing A] [Algebra ℚ A]
    {M : ℕ} [NeZero M] (χ : DirichletCharacter A M) :
    (PowerSeries.exp A ^ M - 1) *
        PowerSeries.mk (fun n ↦ algebraMap ℚ A (n.factorial : ℚ)⁻¹ * χ.generalizedBernoulli n) =
      PowerSeries.X *
        ∑ a : ZMod M, PowerSeries.C (χ a) * PowerSeries.exp A ^ (if a = 0 then M else a.val) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let S : PowerSeries A := ∑ a : ZMod M, PowerSeries.C (χ a) * PowerSeries.rescale (M : A)
    (PowerSeries.mk fun n ↦
      Polynomial.aeval (((if a = 0 then M else a.val : ℕ) : A) * algebraMap ℚ A (M : ℚ)⁻¹)
        ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n))
  have hsum : (PowerSeries.exp A ^ M - 1) * S = PowerSeries.X *
      (∑ a : ZMod M, PowerSeries.C (χ a) * PowerSeries.exp A ^ (if a = 0 then M else a.val)) *
      PowerSeries.C (M : A) := by
    dsimp only [S]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let r : ℕ := if a = 0 then M else a.val
    let t : A := (r : A) * algebraMap ℚ A (M : ℚ)⁻¹
    have hbgf := congrArg (PowerSeries.rescale (M : A)) (Polynomial.bernoulli_generating_function t)
    rw [map_mul, map_mul, map_sub, map_one, PowerSeries.rescale_X,
      ← PowerSeries.exp_pow_eq_rescale_exp] at hbgf
    have hMt : t * (M : A) = (r : A) := by
      rw [show t = (r : A) * algebraMap ℚ A (M : ℚ)⁻¹ from rfl, ← map_natCast (algebraMap ℚ A) M,
        mul_assoc, ← map_mul, inv_mul_cancel₀ hM0, map_one, mul_one]
    have hcomp := RingHom.congr_fun (PowerSeries.rescale_mul t (M : A)) (PowerSeries.exp A)
    rw [hMt, RingHom.comp_apply, ← PowerSeries.exp_pow_eq_rescale_exp] at hcomp
    rw [← hcomp] at hbgf
    rw [show (PowerSeries.exp A ^ M - 1) * (PowerSeries.C (χ a) * _) =
        PowerSeries.C (χ a) * ((PowerSeries.rescale (M : A) _) * (PowerSeries.exp A ^ M - 1)) by
      ring, hbgf]; ring
  have hcoeff : S = PowerSeries.mk (fun n ↦ algebraMap ℚ A (n.factorial : ℚ)⁻¹ *
      χ.generalizedBernoulli n) * PowerSeries.C (M : A) := by
    ext n; dsimp only [S]
    rw [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
      DirichletCharacter.generalizedBernoulli_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heval :
        Polynomial.aeval (((if a = 0 then M else a.val : ℕ) : A) * algebraMap ℚ A (M : ℚ)⁻¹)
          ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) =
        algebraMap ℚ A (n.factorial : ℚ)⁻¹ * algebraMap ℚ A ((Polynomial.bernoulli n).eval
          (((if a = 0 then M else a.val : ℕ) : ℚ) / (M : ℚ))) := by
      rw [map_smul, Algebra.smul_def, one_div,
        show (((if a = 0 then M else a.val : ℕ) : A) * algebraMap ℚ A (M : ℚ)⁻¹) =
          algebraMap ℚ A ((((if a = 0 then M else a.val : ℕ) : ℚ) / (M : ℚ))) by
          rw [div_eq_mul_inv, map_mul, map_natCast], Polynomial.aeval_algebraMap_apply]; rfl
    have hMn : algebraMap ℚ A ((M : ℚ) ^ ((n : ℤ) - 1)) * (M : A) = (M : A) ^ n := by
      rw [← map_natCast (algebraMap ℚ A) M, ← map_mul, ← map_pow, zpow_sub₀ hM0, zpow_natCast,
        zpow_one, div_mul_cancel₀ _ hM0]
    rw [heval, ← hMn]; ring
  rw [hcoeff, ← mul_assoc] at hsum
  have hCM : PowerSeries.C (M : A) * PowerSeries.C (algebraMap ℚ A (M : ℚ)⁻¹) = 1 := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ A) M, ← map_mul, mul_inv_cancel₀ hM0, map_one,
      map_one]
  simpa only [mul_assoc, hCM, mul_one] using
    congrArg (· * PowerSeries.C (algebraMap ℚ A (M : ℚ)⁻¹)) hsum

private lemma shifted_lvalue_generating_function {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] {M : ℕ} [NeZero M] (χ : DirichletCharacter A M)
    (hsum0 : ∑ a : ZMod M, χ a = 0) :
    (PowerSeries.exp A ^ M - 1) *
        PowerSeries.mk (fun m ↦ algebraMap ℚ A (m.factorial : ℚ)⁻¹ *
          dirichletLValueNegInt (m + 1) χ) =
      -(∑ a : ZMod M, PowerSeries.C (χ a) * PowerSeries.exp A ^ (if a = 0 then M else a.val)) := by
  let H : PowerSeries A := PowerSeries.mk (fun m ↦
    algebraMap ℚ A (m.factorial : ℚ)⁻¹ * dirichletLValueNegInt (m + 1) χ)
  have hXH : PowerSeries.X * (-H) =
      PowerSeries.mk (fun n ↦ algebraMap ℚ A (n.factorial : ℚ)⁻¹ * χ.generalizedBernoulli n) := by
    ext n; cases n with
    | zero => simp [DirichletCharacter.generalizedBernoulli_zero, hsum0]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        dirichletLValueNegInt_eq_neg_mul_inv, show ((m + 1).factorial : ℚ)⁻¹ =
          (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm], map_mul]; ring
  have hgf := generalizedBernoulli_generating_function χ
  rw [← hXH] at hgf
  exact PowerSeries.X_mul_injective (by
    dsimp only
    rw [show PowerSeries.X * ((PowerSeries.exp A ^ M - 1) * H) =
      -((PowerSeries.exp A ^ M - 1) * (PowerSeries.X * (-H))) by ring, hgf]; ring)

/-- **Unconditional $M^k$-scaled Carlitz integrality**: for any integral domain
$\mathbb{Q}$-algebra $A$, subring $R \le A$, modulus $M \ge 1$, and character
$\chi : (\mathbb{Z}/M\mathbb{Z}) \to A$ taking values in $R$ with $\sum_a \chi(a) = 0$, we have
$M^k L(1 - k, \chi) \in R$ for all $k \ge 1$. -/
theorem natCast_pow_mul_dirichletLValueNegInt_mem_of_sum_eq_zero {A : Type*} [CommRing A]
    [IsDomain A] [Algebra ℚ A] (R : Subring A) {M : ℕ} [NeZero M] (χ : DirichletCharacter A M)
    (hχR : ∀ a, χ a ∈ R) (hsum0 : ∑ a : ZMod M, χ a = 0) {k : ℕ} (hk : 1 ≤ k) :
    (M : A) ^ k * dirichletLValueNegInt k χ ∈ R := by
  let D : Polynomial A := ∑ i ∈ Finset.range M, (Polynomial.X + 1) ^ i
  let Q : Polynomial A := -∑ a : ZMod M, Polynomial.C (χ a) *
    ∑ i ∈ Finset.range (if a = 0 then M else a.val), (Polynomial.X + 1) ^ i
  have hgeo1 : ∀ n : ℕ, (PowerSeries.exp A - 1) * Polynomial.aeval (PowerSeries.exp A - 1)
      (∑ i ∈ Finset.range n, (Polynomial.X + (1 : Polynomial A)) ^ i) =
      PowerSeries.exp A ^ n - 1 := fun n ↦ by
    simpa only [pow_one, one_mul] using geom_exp_pow_eval (A := A) 1 n
  have hQ_eval : (PowerSeries.exp A - 1) * Polynomial.aeval (PowerSeries.exp A - 1) Q =
      -(∑ a : ZMod M, PowerSeries.C (χ a) * PowerSeries.exp A ^ (if a = 0 then M else a.val)) := by
    dsimp only [Q]; rw [map_neg, mul_neg, map_sum, Finset.mul_sum]; congr 1
    have hsub : ∑ a : ZMod M, PowerSeries.C (χ a) *
        (PowerSeries.exp A ^ (if a = 0 then M else a.val) - 1) =
        ∑ a : ZMod M, PowerSeries.C (χ a) * PowerSeries.exp A ^ (if a = 0 then M else a.val) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← map_sum, hsum0, map_zero, sub_zero]
    rw [← hsub]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, mul_left_comm, hgeo1]; rfl
  have hDF : Polynomial.aeval (PowerSeries.exp A - 1) D *
      PowerSeries.mk (fun m ↦ algebraMap ℚ A (m.factorial : ℚ)⁻¹ *
        dirichletLValueNegInt (m + 1) χ) = Polynomial.aeval (PowerSeries.exp A - 1) Q := by
    apply coeff_cancel_exp_sub_one
    rw [← mul_assoc, hgeo1 M, hQ_eval]; exact shifted_lvalue_generating_function χ hsum0
  have hQ_mem : ∀ j, Q.coeff j ∈ R := fun j ↦ by
    dsimp only [Q]; rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    exact R.neg_mem (sum_mem fun a _ ↦ by
      rw [Polynomial.coeff_C_mul]; exact R.mul_mem (hχR a) (geom_poly_coeffs_mem R _ j))
  have hres := hurwitz_extract_mem_subring_pow R (geom_poly_coeffs_mem R M) hQ_mem hDF (k - 1)
  rwa [geom_poly_coeff_zero M, Nat.sub_add_cancel hk] at hres

/-- **Carlitz integrality for characters with zero sum**: if $\chi$ takes values in $R$,
$\sum_a \chi(a) = 0$, and $M^{-1} \in R$, then $L(1 - k, \chi) \in R$ for all $k \ge 1$. -/
theorem carlitz_dirichletLValueNegInt_mem_of_sum_eq_zero {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (R : Subring A) {M : ℕ} [NeZero M] (χ : DirichletCharacter A M)
    (hχR : ∀ a, χ a ∈ R) (hsum0 : ∑ a : ZMod M, χ a = 0)
    (hMinv : algebraMap ℚ A (M : ℚ)⁻¹ ∈ R) {k : ℕ} (hk : 1 ≤ k) :
    dirichletLValueNegInt k χ ∈ R := by
  have hcancel : algebraMap ℚ A (M : ℚ)⁻¹ ^ k * (M : A) ^ k = 1 := by
    rw [← mul_pow, ← map_natCast (algebraMap ℚ A) M, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)), map_one, one_pow]
  simpa only [← mul_assoc, hcancel, one_mul] using R.mul_mem (pow_mem hMinv k)
    (natCast_pow_mul_dirichletLValueNegInt_mem_of_sum_eq_zero R χ hχR hsum0 hk)

/-- **Carlitz integrality for arbitrary non-trivial Dirichlet characters** (Carlitz 1959):
over any integral domain $\mathbb{Q}$-algebra $A$, for any $\chi \ne 1$ valued in $R$ with
$M^{-1} \in R$, we have $L(1 - k, \chi) \in R$ for every $k \ge 1$. -/
theorem carlitz_dirichletLValueNegInt_mem_of_ne_one {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (R : Subring A) {M : ℕ} [NeZero M] {χ : DirichletCharacter A M}
    (hχ1 : χ ≠ 1) (hχR : ∀ a, χ a ∈ R) (hMinv : algebraMap ℚ A (M : ℚ)⁻¹ ∈ R)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletLValueNegInt k χ ∈ R :=
  carlitz_dirichletLValueNegInt_mem_of_sum_eq_zero R χ hχR
    (MulChar.sum_eq_zero_of_ne_one hχ1) hMinv hk

private lemma dirichletLValueNegInt_eq_of_modulus_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M = N) (k : ℕ)
    (χ : DirichletCharacter A M) (ψ : DirichletCharacter A N)
    (h : ∀ n : ℕ, χ (n : ZMod M) = ψ (n : ZMod N)) :
    dirichletLValueNegInt k χ = dirichletLValueNegInt k ψ := by
  subst hMN
  rw [show χ = ψ by ext u; simpa [ZMod.natCast_zmod_val] using h (u : ZMod M).val]

private lemma carlitz_natCast_pow_mul_mem_of_coprime_factor {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (R : Subring A) {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hcop : Nat.Coprime M₁ M₂)
    (χ₁ : DirichletCharacter A M₁) (χ₂ : DirichletCharacter A M₂)
    (hχ₁R : ∀ a, χ₁ a ∈ R) (hχ₂R : ∀ a, χ₂ a ∈ R)
    (hsum₂ : ∑ a : ZMod M₂, χ₂ a = 0) {k : ℕ} (hk : 1 ≤ k) :
    let _ : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
    (M₂ : A) ^ k * dirichletLValueNegInt k
      (χ₁.changeLevel (Nat.dvd_mul_right M₁ M₂) *
        χ₂.changeLevel (Nat.dvd_mul_left M₂ M₁)) ∈ R := by
  let _ : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  let χ : DirichletCharacter A (M₁ * M₂) :=
    χ₁.changeLevel (Nat.dvd_mul_right M₁ M₂) * χ₂.changeLevel (Nat.dvd_mul_left M₂ M₁)
  let p₁ : ZMod (M₁ * M₂) →+* ZMod M₁ := ZMod.castHom (Nat.dvd_mul_right M₁ M₂) (ZMod M₁)
  let p₂ : ZMod (M₁ * M₂) →+* ZMod M₂ := ZMod.castHom (Nat.dvd_mul_left M₂ M₁) (ZMod M₂)
  have hχ_split : ∀ a : ZMod (M₁ * M₂), χ a = χ₁ (p₁ a) * χ₂ (p₂ a) := fun a ↦ by
    by_cases hu : IsUnit a
    · rcases hu with ⟨u, rfl⟩
      simp only [χ, p₁, p₂, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd]; rfl
    · have hna : ¬ (a.val.Coprime (M₁ * M₂)) := by
        rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      rw [χ.map_nonunit hu]
      rcases not_and_or.mp (Nat.coprime_mul_iff_right.not.mp hna) with h1 | h2
      · rw [χ₁.map_nonunit (by
          rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_iff_coprime]; exact h1), zero_mul]
      · rw [χ₂.map_nonunit (by
          rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_iff_coprime]; exact h2), mul_zero]
  have hχR : ∀ a, χ a ∈ R := fun a ↦ by rw [hχ_split]; exact R.mul_mem (hχ₁R _) (hχ₂R _)
  let e := ZMod.chineseRemainder hcop
  have he_fst : ∀ a, (e a).1 = p₁ a := fun a ↦ by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]; rfl
  have he_snd : ∀ a, (e a).2 = p₂ a := fun a ↦ by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]; rfl
  have hsum_fixed : ∀ r : ZMod M₁,
      ∑ a ∈ Finset.univ.filter (fun a : ZMod (M₁ * M₂) ↦ p₁ a = r), χ a = 0 := fun r ↦ by
    rw [show (∑ a ∈ Finset.univ.filter (fun a : ZMod (M₁ * M₂) ↦ p₁ a = r), χ a) =
        ∑ b : ZMod M₂, χ₁ r * χ₂ b from
      Finset.sum_bij (fun a _ ↦ p₂ a) (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ h2 ↦ e.injective (Prod.ext
          (by rw [he_fst, he_fst, (Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2])
          (by rw [he_snd, he_snd, h2])))
        (fun b _ ↦ ⟨e.symm (r, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (he_fst _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (r, b)))⟩,
          (he_snd _).symm.trans (congrArg Prod.snd (e.apply_symm_apply (r, b)))⟩)
        (fun a ha ↦ by rw [hχ_split, (Finset.mem_filter.mp ha).2]),
      ← Finset.mul_sum, hsum₂, mul_zero]
  have hsum0 : ∑ a : ZMod (M₁ * M₂), χ a = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := p₁) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_eq_zero fun r _ ↦ hsum_fixed r
  let u : PowerSeries A := PowerSeries.exp A - 1
  let D : Polynomial A := ∑ j ∈ Finset.range M₂, ((Polynomial.X + 1) ^ M₁) ^ j
  let Q : Polynomial A := -∑ a : ZMod (M₁ * M₂), Polynomial.C (χ a) *
    ((Polynomial.X + 1) ^ ((if a = 0 then M₁ * M₂ else a.val) % M₁) *
      ∑ j ∈ Finset.range ((if a = 0 then M₁ * M₂ else a.val) / M₁),
        ((Polynomial.X + 1) ^ M₁) ^ j)
  have hD_mem : ∀ n, D.coeff n ∈ R := fun n ↦ by
    rw [Polynomial.finsetSum_coeff]
    exact sum_mem fun j _ ↦ by rw [← pow_mul]; exact add_one_pow_coeff_mem R _ n
  have hD0 : D.coeff 0 = (M₂ : A) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl fun j _ ↦ show
        (((Polynomial.X + (1 : Polynomial A)) ^ M₁) ^ j).coeff 0 = (1 : A) by
      simp [Polynomial.coeff_zero_eq_eval_zero], Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hQ_mem : ∀ n, Q.coeff n ∈ R := fun n ↦ by
    rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    refine R.neg_mem (sum_mem fun a _ ↦ ?_)
    rw [Polynomial.coeff_C_mul, Finset.mul_sum, Polynomial.finsetSum_coeff]
    exact R.mul_mem (hχR a) (sum_mem fun j _ ↦ by
      rw [← pow_mul, ← pow_add]; exact add_one_pow_coeff_mem R _ n)
  have hZ_Q : (PowerSeries.exp A ^ M₁ - 1) * Polynomial.aeval u Q =
      -(∑ a : ZMod (M₁ * M₂), PowerSeries.C (χ a) *
        PowerSeries.exp A ^ (if a = 0 then M₁ * M₂ else a.val)) := by
    rw [map_neg, mul_neg, map_sum, Finset.mul_sum]; congr 1
    have hrem_zero : ∑ a : ZMod (M₁ * M₂), PowerSeries.C (χ a) *
        PowerSeries.exp A ^ ((if a = 0 then M₁ * M₂ else a.val) % M₁) = 0 := by
      simp_rw [show ∀ a : ZMod (M₁ * M₂), (if a = 0 then M₁ * M₂ else a.val) % M₁ = (p₁ a).val from
        fun a ↦ by by_cases ha : a = 0; · subst ha; simp [p₁]
                   · simp only [ha, ↓reduceIte]
                     conv_rhs => rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.val_natCast]]
      rw [← Finset.sum_fiberwise_of_maps_to (g := p₁) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [show (∑ a ∈ Finset.univ.filter (fun a ↦ p₁ a = r), PowerSeries.C (χ a) *
            PowerSeries.exp A ^ (p₁ a).val) =
          PowerSeries.C (∑ a ∈ Finset.univ.filter (fun a ↦ p₁ a = r), χ a) *
            PowerSeries.exp A ^ r.val by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
        hsum_fixed r, map_zero, zero_mul]
    conv_rhs => rw [← sub_zero (∑ a : ZMod (M₁ * M₂), _), ← hrem_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set r : ℕ := if a = 0 then M₁ * M₂ else a.val
    rw [map_mul, Polynomial.aeval_C, ← PowerSeries.C_eq_algebraMap, map_mul, map_pow, map_add,
      Polynomial.aeval_X, map_one, sub_add_cancel, mul_left_comm,
      mul_left_comm (PowerSeries.exp A ^ M₁ - 1), geom_exp_pow_eval M₁ (r / M₁), mul_sub, mul_one,
      mul_sub, ← pow_add, add_comm, Nat.div_add_mod r M₁]
  have hDF : Polynomial.aeval u D *
      PowerSeries.mk (fun m ↦ algebraMap ℚ A (m.factorial : ℚ)⁻¹ *
        dirichletLValueNegInt (m + 1) χ) = Polynomial.aeval u Q := by
    have hfull : (PowerSeries.exp A ^ M₁ - 1) * (Polynomial.aeval u D * PowerSeries.mk (fun m ↦
        algebraMap ℚ A (m.factorial : ℚ)⁻¹ * dirichletLValueNegInt (m + 1) χ)) =
        (PowerSeries.exp A ^ M₁ - 1) * Polynomial.aeval u Q := by
      rw [← mul_assoc, geom_exp_pow_eval M₁ M₂, hZ_Q]
      exact shifted_lvalue_generating_function χ hsum0
    have hM1inv : (M₁ : A) * algebraMap ℚ A (M₁ : ℚ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℚ A) M₁, ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M₁)), map_one]
    have hcomp1 : PowerSeries.rescale (algebraMap ℚ A (M₁ : ℚ)⁻¹) (PowerSeries.exp A ^ M₁ - 1) =
        PowerSeries.exp A - 1 := by
      rw [map_sub, map_one, PowerSeries.exp_pow_eq_rescale_exp]
      have hc := RingHom.congr_fun (PowerSeries.rescale_mul (M₁ : A)
        (algebraMap ℚ A (M₁ : ℚ)⁻¹)) (PowerSeries.exp A)
      rw [hM1inv, PowerSeries.rescale_one, RingHom.comp_apply, RingHom.id_apply] at hc; rw [← hc]
    have hres := congrArg (PowerSeries.rescale (algebraMap ℚ A (M₁ : ℚ)⁻¹)) hfull
    conv_lhs at hres => rw [map_mul, hcomp1]
    conv_rhs at hres => rw [map_mul, hcomp1]
    have hback := congrArg (PowerSeries.rescale (M₁ : A)) (coeff_cancel_exp_sub_one hres)
    have hcomp_id : ∀ S : PowerSeries A,
        PowerSeries.rescale (M₁ : A) (PowerSeries.rescale (algebraMap ℚ A (M₁ : ℚ)⁻¹) S) = S :=
      fun S ↦ by
        have hc := RingHom.congr_fun
          (PowerSeries.rescale_mul (algebraMap ℚ A (M₁ : ℚ)⁻¹) (M₁ : A)) S
        rw [mul_comm, hM1inv, PowerSeries.rescale_one, RingHom.comp_apply, RingHom.id_apply] at hc
        exact hc.symm
    rwa [hcomp_id, hcomp_id] at hback
  have hres := hurwitz_extract_mem_subring_pow R hD_mem hQ_mem hDF (k - 1)
  rwa [hD0, Nat.sub_add_cancel hk] at hres

/-- **Carlitz global integrality for composite conductors** (Carlitz 1959, Theorem 3):
if $M = M_1 M_2$ with $\gcd(M_1, M_2) = 1$ and $\chi = \chi_1 \cdot \chi_2$ factors into two
characters $\chi_1 \pmod{M_1}$ and $\chi_2 \pmod{M_2}$ taking values in $R \le A$ with
$\sum \chi_1 = \sum \chi_2 = 0$, then $L(1 - k, \chi) \in R$ **globally** (with no invertibility
assumption on $M_1$ or $M_2$) for all $k \ge 1$. -/
theorem carlitz_composite_dirichletLValueNegInt_mem {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (R : Subring A) {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hcop : Nat.Coprime M₁ M₂)
    (χ₁ : DirichletCharacter A M₁) (χ₂ : DirichletCharacter A M₂)
    (hχ₁R : ∀ a, χ₁ a ∈ R) (hχ₂R : ∀ a, χ₂ a ∈ R)
    (hsum₁ : ∑ a : ZMod M₁, χ₁ a = 0) (hsum₂ : ∑ a : ZMod M₂, χ₂ a = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let _ : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
    dirichletLValueNegInt k
      (χ₁.changeLevel (Nat.dvd_mul_right M₁ M₂) *
        χ₂.changeLevel (Nat.dvd_mul_left M₂ M₁)) ∈ R := by
  let _ : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  let _ : NeZero (M₂ * M₁) := ⟨mul_ne_zero (NeZero.ne M₂) (NeZero.ne M₁)⟩
  set χ := χ₁.changeLevel (Nat.dvd_mul_right M₁ M₂) * χ₂.changeLevel (Nat.dvd_mul_left M₂ M₁)
  set ψ := χ₂.changeLevel (Nat.dvd_mul_right M₂ M₁) * χ₁.changeLevel (Nat.dvd_mul_left M₁ M₂)
  have h2 : (M₂ : A) ^ k * dirichletLValueNegInt k χ ∈ R :=
    carlitz_natCast_pow_mul_mem_of_coprime_factor R hcop χ₁ χ₂ hχ₁R hχ₂R hsum₂ hk
  have h1' : (M₁ : A) ^ k * dirichletLValueNegInt k ψ ∈ R :=
    carlitz_natCast_pow_mul_mem_of_coprime_factor R hcop.symm χ₂ χ₁ hχ₂R hχ₁R hsum₁ hk
  have hχ_eq : dirichletLValueNegInt k χ = dirichletLValueNegInt k ψ := by
    refine dirichletLValueNegInt_eq_of_modulus_eq (mul_comm M₁ M₂) k χ ψ fun n ↦ ?_
    by_cases hcopn : n.Coprime (M₁ * M₂)
    · have hZ : IsCoprime (n : ℤ) ((M₁ * M₂ : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]; exact hcopn
      have hZ' : IsCoprime (n : ℤ) ((M₂ * M₁ : ℕ) : ℤ) := mul_comm M₁ M₂ ▸ hZ
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ₁)
        (Nat.dvd_mul_right M₁ M₂) hZ
      have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ₂)
        (Nat.dvd_mul_left M₂ M₁) hZ
      have h3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ₂)
        (Nat.dvd_mul_right M₂ M₁) hZ'
      have h4 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ₁)
        (Nat.dvd_mul_left M₁ M₂) hZ'
      simp only [Int.cast_natCast] at h1 h2 h3 h4
      simp only [χ, ψ, MulChar.mul_apply, h1, h2, h3, h4, mul_comm]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),
        ψ.map_nonunit (by rw [ZMod.isUnit_iff_coprime, mul_comm]; exact hcopn)]
  have h1 : (M₁ : A) ^ k * dirichletLValueNegInt k χ ∈ R := hχ_eq ▸ h1'
  have hbez : (Nat.gcdA (M₁ ^ k) (M₂ ^ k) : A) * (M₁ : A) ^ k +
      (Nat.gcdB (M₁ ^ k) (M₂ ^ k) : A) * (M₂ : A) ^ k = 1 := by
    have hz := Nat.gcd_eq_gcd_ab (M₁ ^ k) (M₂ ^ k)
    rw [((hcop.pow_left k).pow_right k).gcd_eq_one] at hz
    have hA := congrArg (Int.cast (R := A)) hz; push_cast at hA
    rw [hA]; ring
  change dirichletLValueNegInt k χ ∈ R
  rw [show dirichletLValueNegInt k χ =
      (Nat.gcdA (M₁ ^ k) (M₂ ^ k) : A) * ((M₁ : A) ^ k * dirichletLValueNegInt k χ) +
      (Nat.gcdB (M₁ ^ k) (M₂ ^ k) : A) * ((M₂ : A) ^ k * dirichletLValueNegInt k χ) by
    conv_lhs => rw [← one_mul (dirichletLValueNegInt k χ), ← hbez]
    ring]
  exact R.add_mem (R.mul_mem (intCast_mem R _) h1) (R.mul_mem (intCast_mem R _) h2)

/-- **Adams / Kummer $\ell$-integrality without $\ell \nmid k$**: for every prime $\ell$ and
integer $k \ge 2$ with $(\ell - 1) \nmid k$, the rational zeta value $L(1 - k, 1) = -B_k / k$
is $\ell$-integral ($\ell \nmid \mathrm{den}(L(1 - k, 1))$). -/
theorem not_dvd_den_dirichletLValueNegInt_modOne_of_nonKummerPole {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hk : 2 ≤ k) (hnonpole : ¬ (ℓ - 1) ∣ k) :
    ¬ ℓ ∣ (dirichletLValueNegInt k (1 : DirichletCharacter ℚ 1)).den := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rcases Nat.even_or_odd k with _ | hodd
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
    let c : ℕ := (g : ZMod ℓ).val
    have hc_ne0 : c ≠ 0 := fun h0 ↦ Units.ne_zero g ((ZMod.val_eq_zero _).mp h0)
    have hc_ndvd : ¬ ℓ ∣ c := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hc_ne0) (ZMod.val_lt _)
    have hck_ndvd : ¬ ℓ ∣ (c ^ k - 1) := by
      intro hdvd
      have h0 : ((c ^ k - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub (Nat.one_le_pow k c (Nat.pos_of_ne_zero hc_ne0)), Nat.cast_one,
        sub_eq_zero] at h0
      have hgk : g ^ k = 1 := by
        ext; simp only [Units.val_pow_eq_pow_val, Units.val_one]
        rw [← ZMod.natCast_zmod_val (g : ZMod ℓ), ← Nat.cast_pow]; exact h0
      have hord : orderOf g = ℓ - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
      exact hnonpole (hord ▸ orderOf_dvd_of_pow_eq_one hgk)
    let Rℓ : Subring ℚ :=
      { carrier := {q : ℚ | ¬ ℓ ∣ q.den}
        mul_mem' := fun ha hb hd ↦ (hℓ.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd _ _))).elim ha hb
        one_mem' := by simp [hℓ.not_dvd_one]
        add_mem' := fun ha hb hd ↦ (hℓ.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd _ _))).elim ha hb
        zero_mem' := by simp [hℓ.not_dvd_one]
        neg_mem' := fun ha ↦ by simpa only [Set.mem_ofPred_eq, Rat.den_neg_eq_den] using ha }
    let D : Polynomial ℚ := ∑ j ∈ Finset.range c, (Polynomial.X + 1) ^ j
    let Q : Polynomial ℚ := -∑ j ∈ Finset.range c, ∑ i ∈ Finset.range j, (Polynomial.X + 1) ^ i
    let hseq : ℕ → ℚ := fun m ↦ (1 - (c : ℚ) ^ (m + 1)) * (-bernoulli (m + 1) / ((m + 1 : ℕ) : ℚ))
    let F : PowerSeries ℚ := PowerSeries.mk (fun m ↦ algebraMap ℚ ℚ (m.factorial : ℚ)⁻¹ * hseq m)
    let B : PowerSeries ℚ := PowerSeries.mk (fun n ↦ (n.factorial : ℚ)⁻¹ * bernoulli n)
    have hB_eq : B * (PowerSeries.exp ℚ - 1) = PowerSeries.X := by
      have h0 := Polynomial.bernoulli_generating_function (0 : ℚ)
      rw [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, mul_one] at h0
      convert h0 using 2; ext n; simp [B, Polynomial.bernoulli_eval_zero, one_div]
    have hBc_eq : PowerSeries.rescale (c : ℚ) B * (PowerSeries.exp ℚ ^ c - 1) =
        PowerSeries.C (c : ℚ) * PowerSeries.X := by
      simpa only [map_mul, map_sub, map_one, ← PowerSeries.exp_pow_eq_rescale_exp,
        PowerSeries.rescale_X] using congrArg (PowerSeries.rescale (c : ℚ)) hB_eq
    have hXF : PowerSeries.X * F = PowerSeries.rescale (c : ℚ) B - B := by
      ext n; cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_rescale, pow_zero,
          one_mul, sub_self]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_rescale,
          PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
          show ((m + 1).factorial : ℚ)⁻¹ = (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]]; dsimp only [hseq]; ring
    have hgeo1 : ∀ n : ℕ, (PowerSeries.exp ℚ - 1) * Polynomial.aeval (PowerSeries.exp ℚ - 1)
        (∑ i ∈ Finset.range n, (Polynomial.X + (1 : Polynomial ℚ)) ^ i) =
        PowerSeries.exp ℚ ^ n - 1 := fun n ↦ by
      simpa only [pow_one, one_mul] using geom_exp_pow_eval (A := ℚ) 1 n
    have hQ_eval : (PowerSeries.exp ℚ - 1) * Polynomial.aeval (PowerSeries.exp ℚ - 1) Q =
        PowerSeries.C (c : ℚ) - Polynomial.aeval (PowerSeries.exp ℚ - 1) D := by
      rw [map_neg, mul_neg, map_sum, map_sum, Finset.mul_sum,
        Finset.sum_congr rfl fun j _ ↦ show (PowerSeries.exp ℚ - 1) *
            Polynomial.aeval (PowerSeries.exp ℚ - 1)
              (∑ i ∈ Finset.range j, (Polynomial.X + (1 : Polynomial ℚ)) ^ i) =
            Polynomial.aeval (PowerSeries.exp ℚ - 1) ((Polynomial.X + (1 : Polynomial ℚ)) ^ j) - 1
          by rw [hgeo1 j, map_pow, map_add, Polynomial.aeval_X, map_one, sub_add_cancel],
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← map_natCast PowerSeries.C]; ring
    have hDF : Polynomial.aeval (PowerSeries.exp ℚ - 1) D * F =
        Polynomial.aeval (PowerSeries.exp ℚ - 1) Q := by
      apply coeff_cancel_exp_sub_one; apply PowerSeries.X_mul_injective
      calc PowerSeries.X * ((PowerSeries.exp ℚ - 1) *
              (Polynomial.aeval (PowerSeries.exp ℚ - 1) D * F))
          = ((PowerSeries.exp ℚ - 1) * Polynomial.aeval (PowerSeries.exp ℚ - 1) D) *
              (PowerSeries.X * F) := by ring
        _ = PowerSeries.rescale (c : ℚ) B * (PowerSeries.exp ℚ ^ c - 1) -
              Polynomial.aeval (PowerSeries.exp ℚ - 1) D * (B * (PowerSeries.exp ℚ - 1)) := by
            rw [hXF, mul_sub]
            rw [show (PowerSeries.exp ℚ - 1) * Polynomial.aeval (PowerSeries.exp ℚ - 1) D *
                PowerSeries.rescale (c : ℚ) B =
                PowerSeries.rescale (c : ℚ) B * (PowerSeries.exp ℚ ^ c - 1) by rw [hgeo1 c]; ring]
            ring
        _ = _ := by rw [hBc_eq, hB_eq, hQ_eval]; ring
    have hres := hurwitz_extract_mem_subring_pow Rℓ (geom_poly_coeffs_mem Rℓ c)
      (fun j ↦ by rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
                  exact Rℓ.neg_mem (sum_mem fun i _ ↦ geom_poly_coeffs_mem Rℓ i j)) hDF (k - 1)
    rw [geom_poly_coeff_zero c, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hres
    have hcinv : ((c : ℚ)⁻¹) ∈ Rℓ := by
      change ¬ ℓ ∣ ((c : ℚ)⁻¹).den
      rwa [Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hc_ne0)]
    have hprod : hseq (k - 1) ∈ Rℓ := by
      simpa only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr hc_ne0),
        one_pow, one_mul] using Rℓ.mul_mem (pow_mem hcinv k) hres
    have hck_inv : (1 - (c : ℚ) ^ k)⁻¹ ∈ Rℓ := by
      rw [show (1 - (c : ℚ) ^ k)⁻¹ = -(((c ^ k - 1 : ℕ) : ℚ)⁻¹) by
        rw [Nat.cast_sub (Nat.one_le_pow k c (Nat.pos_of_ne_zero hc_ne0)), Nat.cast_pow,
          Nat.cast_one, ← inv_neg, neg_sub]]
      apply Rℓ.neg_mem; change ¬ ℓ ∣ (((c ^ k - 1 : ℕ) : ℚ)⁻¹).den
      rwa [Rat.inv_natCast_den_of_pos
        (Nat.pos_of_ne_zero fun h0 ↦ hck_ndvd (by rw [h0]; exact dvd_zero ℓ))]
    have hne : (1 - (c : ℚ) ^ k) ≠ 0 := fun h0 ↦
      hck_ndvd (by rw [show c ^ k = 1 by exact_mod_cast (sub_eq_zero.mp h0).symm]; simp)
    rw [dirichletLValueNegInt_modOne_of_ne_one (by omega), Algebra.algebraMap_self,
      RingHom.id_apply]
    have h1 : hseq (k - 1) = (1 - (c : ℚ) ^ k) * (-bernoulli k / (k : ℚ)) := by
      dsimp only [hseq]; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    change -bernoulli k / (k : ℚ) ∈ Rℓ
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using
      Rℓ.mul_mem hck_inv (h1 ▸ hprod : (1 - (c : ℚ) ^ k) * (-bernoulli k / (k : ℚ)) ∈ Rℓ)
  · rw [dirichletLValueNegInt_modOne_of_ne_one (by omega), Algebra.algebraMap_self,
      RingHom.id_apply, bernoulli_eq_zero_of_odd hodd (by omega), neg_zero, zero_div, Rat.zero_den]
    exact hℓ.not_dvd_one

/-- **Euler-factor / Möbius formula for the trivial character modulo $M$**: for any commutative
$\mathbb{Q}$-algebra $A$, $M \ge 1$, and $k \ge 2$,
$$L(1 - k, 1_M) = \left(\sum_{d \mid M} \mu(d) \, d^{k - 1}\right) L(1 - k, 1).$$ -/
private theorem dirichletLValueNegInt_one_eq_moebius_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    {M : ℕ} [NeZero M] {k : ℕ} (hk : 2 ≤ k) :
    dirichletLValueNegInt k (1 : DirichletCharacter A M) =
      (∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : A) * (d : A) ^ (k - 1)) *
        dirichletLValueNegInt k (1 : DirichletCharacter A 1) := by
  have hQ : dirichletLValueNegInt k (1 : DirichletCharacter ℚ M) =
      (∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ (k - 1)) *
        dirichletLValueNegInt k (1 : DirichletCharacter ℚ 1) := by
    rw [dirichletLValueNegInt_eq_neg_div, dirichletLValueNegInt_modOne_of_ne_one (by omega),
      Algebra.algebraMap_self, RingHom.id_apply,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ hk]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hcop_sum : ∑ a : ZMod M, (1 : DirichletCharacter ℚ M) a *
          (Polynomial.bernoulli k).eval ((a.val : ℚ) / (M : ℚ)) =
        ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℚ) * ∑ j ∈ Finset.range (M / d),
          (Polynomial.bernoulli k).eval (((d * j : ℕ) : ℚ) / (M : ℚ)) := by
      have h1 : ∀ a : ZMod M, (1 : DirichletCharacter ℚ M) a =
          ∑ d ∈ (Nat.gcd a.val M).divisors, (ArithmeticFunction.moebius d : ℚ) := fun a ↦ by
        have hmob : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta :
            ArithmeticFunction ℤ)) (Nat.gcd a.val M) =
            ∑ d ∈ (Nat.gcd a.val M).divisors, ArithmeticFunction.moebius d :=
          ArithmeticFunction.coe_mul_zeta_apply
        rw [ArithmeticFunction.moebius_mul_coe_zeta] at hmob
        rw [(by exact_mod_cast (by simpa [ArithmeticFunction.one_apply] using hmob.symm :
            (∑ d ∈ (Nat.gcd a.val M).divisors, (ArithmeticFunction.moebius d : ℤ)) =
              if Nat.gcd a.val M = 1 then (1 : ℤ) else 0) :
          (∑ d ∈ (Nat.gcd a.val M).divisors, (ArithmeticFunction.moebius d : ℚ)) =
            if Nat.gcd a.val M = 1 then (1 : ℚ) else 0)]
        by_cases hu : IsUnit a
        · simp [MulChar.one_apply hu,
            (ZMod.isUnit_iff_coprime a.val M).mp (by simpa [ZMod.natCast_zmod_val] using hu)]
        · simp [MulChar.map_nonunit _ hu, show Nat.gcd a.val M ≠ 1 from fun h ↦
            hu (by rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]; exact h)]
      simp_rw [h1, Finset.sum_mul]
      rw [show (∑ a : ZMod M, ∑ d ∈ (Nat.gcd a.val M).divisors, (ArithmeticFunction.moebius d : ℚ) *
            (Polynomial.bernoulli k).eval ((a.val : ℚ) / (M : ℚ))) =
          ∑ n ∈ Finset.range M, ∑ d ∈ M.divisors.filter (· ∣ n), (ArithmeticFunction.moebius d : ℚ)
            * (Polynomial.bernoulli k).eval ((n : ℚ) / (M : ℚ)) from
        Finset.sum_bij (fun (a : ZMod M) _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
          (fun _ _ _ _ h ↦ ZMod.val_injective M h)
          (fun n hn ↦ ⟨(n : ZMod M), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
          (fun a _ ↦ Finset.sum_congr (by
            ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq,
              NeZero.ne M, not_false_eq_true, and_true]
            exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦
              ⟨⟨h1, h2⟩, fun h0 ↦ NeZero.ne M (Nat.eq_zero_of_gcd_eq_zero_right h0)⟩⟩)
            (fun _ _ ↦ rfl))]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
      have hdM := Nat.dvd_of_mem_divisors hd; have hd0 := Nat.pos_of_mem_divisors hd
      exact Finset.sum_bij (fun n _ ↦ n / d)
        (fun n hn ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hd0, Nat.div_mul_cancel hdM]; exact hn.1)
        (fun n₁ hn₁ n₂ hn₂ h ↦ by
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, h])
        (fun j hj ↦ ⟨d * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mul_div_cancel' hdM ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd0),
          dvd_mul_right d j⟩, Nat.mul_div_cancel_left j hd0⟩)
        (fun n hn ↦ by rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2])
    rw [hcop_sum, Finset.mul_sum]
    have hinner : ∀ d ∈ M.divisors, (M : ℚ) ^ (k - 1) * ∑ j ∈ Finset.range (M / d),
          (Polynomial.bernoulli k).eval (((d * j : ℕ) : ℚ) / (M : ℚ)) =
        (d : ℚ) ^ (k - 1) * bernoulli k := fun d hd ↦ by
      have hdM := Nat.dvd_of_mem_divisors hd; have hd0 := Nat.pos_of_mem_divisors hd
      have hMd_pos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hdM) hd0
      have hmul := PadicComplex.bernoulli_mul_eq k (M / d) hMd_pos 0
      simp only [zero_add, Polynomial.bernoulli_eval_zero] at hmul
      rw [show ((M / d : ℕ) : ℚ) ^ k = ((M / d : ℕ) : ℚ) * ((M / d : ℕ) : ℚ) ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)], mul_assoc] at hmul
      have hM_eq : (M : ℚ) = (d : ℚ) * ((M / d : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdM).symm
      rw [Finset.sum_congr rfl fun j _ ↦ show (Polynomial.bernoulli k).eval
            (((d * j : ℕ) : ℚ) / (M : ℚ)) =
            (Polynomial.bernoulli k).eval ((j : ℚ) / ((M / d : ℕ) : ℚ)) by
          congr 1; rw [hM_eq, Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr hd0.ne'],
        hM_eq, mul_pow, mul_assoc, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hMd_pos.ne') hmul]
    rw [show (∑ d ∈ M.divisors, (M : ℚ) ^ (k - 1) * ((ArithmeticFunction.moebius d : ℚ) *
          ∑ j ∈ Finset.range (M / d),
            (Polynomial.bernoulli k).eval (((d * j : ℕ) : ℚ) / (M : ℚ)))) =
        (∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ (k - 1)) * bernoulli k
      from by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [mul_left_comm, hinner d hd]; ring]
    ring
  have hmap := congrArg (algebraMap ℚ A) hQ
  have hL1 := map_dirichletLValueNegInt k (1 : DirichletCharacter ℚ M) (Algebra.ofId ℚ A)
  have hL2 := map_dirichletLValueNegInt k (1 : DirichletCharacter ℚ 1) (Algebra.ofId ℚ A)
  rw [show (1 : DirichletCharacter ℚ M).ringHomComp (Algebra.ofId ℚ A : ℚ →+* A) = 1 by
    ext; simp] at hL1
  rw [show (1 : DirichletCharacter ℚ 1).ringHomComp (Algebra.ofId ℚ A : ℚ →+* A) = 1 by
    ext; simp] at hL2
  change algebraMap ℚ A _ = _ at hL1 hL2
  rw [map_mul, map_sum, hL1, hL2] at hmap
  simpa only [map_mul, map_intCast, map_pow, map_natCast] using hmap

/-- **Master arbitrary-order Carlitz--Kummer integrality theorem**:
over any integral domain $\mathbb{Q}$-algebra $A$ and subring $R \le A$ containing all
$\ell$-integral rationals, for any prime $\ell \nmid M$, any integer $k \ge 2$, and any Dirichlet
character $\chi : (\mathbb{Z}/M\mathbb{Z}) \to A$ taking values in $R$, if either $\chi \ne 1$ or
$(\ell - 1) \nmid k$ then $L(1 - k, \chi) \in R$. -/
theorem carlitz_kummer_dirichletLValueNegInt_mem {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (R : Subring A) {ℓ M k : ℕ} [NeZero M] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (hk : 2 ≤ k) (χ : DirichletCharacter A M) (hχR : ∀ a, χ a ∈ R)
    (hR_rat : ∀ q : ℚ, ¬ ℓ ∣ q.den → algebraMap ℚ A q ∈ R)
    (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ k) :
    dirichletLValueNegInt k χ ∈ R := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hnp : ¬ (ℓ - 1) ∣ k := hnonpole.resolve_left (fun h ↦ h rfl)
    rw [dirichletLValueNegInt_one_eq_moebius_mul hk, dirichletLValueNegInt_modOne]
    refine R.mul_mem
      (sum_mem fun d _ ↦ R.mul_mem (intCast_mem R _) (pow_mem (natCast_mem R d) _)) ?_
    have hden := not_dvd_den_dirichletLValueNegInt_modOne_of_nonKummerPole hℓ hk hnp
    rw [dirichletLValueNegInt_modOne, Algebra.algebraMap_self, RingHom.id_apply] at hden
    exact hR_rat _ hden
  · exact carlitz_dirichletLValueNegInt_mem_of_ne_one R hχ1 hχR
      (hR_rat _ (by rwa [Rat.inv_natCast_den_of_pos (NeZero.pos M)])) (by omega)

/-- **Small-weight Carlitz--Kummer integrality regime** ($2(k - 1) + 1 < \ell$, $\ell \nmid 2M$):
$(\ell - 1) \nmid k$ holds automatically, so $L(1 - k, \chi) \in R$ unconditionally. -/
theorem carlitz_kummer_dirichletLValueNegInt_mem_of_two_mul_pred_lt {A : Type*} [CommRing A]
    [IsDomain A] [Algebra ℚ A] (R : Subring A) {ℓ M k : ℕ} [NeZero M]
    (hℓ : ℓ.Prime) (hℓ2M : ¬ ℓ ∣ 2 * M) (hk : 2 ≤ k) (hsmall : 2 * (k - 1) + 1 < ℓ)
    (χ : DirichletCharacter A M) (hχR : ∀ a, χ a ∈ R)
    (hR_rat : ∀ q : ℚ, ¬ ℓ ∣ q.den → algebraMap ℚ A q ∈ R) :
    dirichletLValueNegInt k χ ∈ R :=
  carlitz_kummer_dirichletLValueNegInt_mem R hℓ
    (fun h ↦ hℓ2M (dvd_mul_of_dvd_right h 2)) hk χ hχR hR_rat
    (Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))

/-- **Adjoint / double-weight Carlitz--Kummer regime** ($\ell \ge 5$, $\ell \nmid M$,
$\varphi(\ell) \nmid 2(k - 1)$): proves $\ell \nmid 2M$ and $L(1 - 2(k - 1), \chi) \in R$. -/
theorem carlitz_kummer_dirichletLValueNegInt_mem_two_mul_pred {A : Type*} [CommRing A]
    [IsDomain A] [Algebra ℚ A] (R : Subring A) {ℓ M k : ℕ} [NeZero M]
    (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hℓM : ¬ ℓ ∣ M) (hk : 2 ≤ k)
    (hnt : ¬ Nat.totient ℓ ∣ 2 * (k - 1))
    (χ : DirichletCharacter A M) (hχR : ∀ a, χ a ∈ R)
    (hR_rat : ∀ q : ℚ, ¬ ℓ ∣ q.den → algebraMap ℚ A q ∈ R) :
    ¬ ℓ ∣ 2 * M ∧ dirichletLValueNegInt (2 * (k - 1)) χ ∈ R := by
  refine ⟨fun h ↦ (hℓ.dvd_mul.mp h).elim (fun h2 ↦ by have := Nat.le_of_dvd (by norm_num) h2; omega)
    hℓM, ?_⟩
  rw [Nat.totient_prime hℓ] at hnt
  exact carlitz_kummer_dirichletLValueNegInt_mem R hℓ hℓM (by omega) χ hχR hR_rat (Or.inr hnt)

/-- **Even-weight $k = e + 1$ ($e \ge 1$ odd) Carlitz--Kummer integrality**: matching
$\chi(-1) = (-1)^{e + 1} = 1$, proves $L(-e, \chi) \in R$ under $\ell \nmid 2M$ and
$\chi \ne 1 \vee (\ell - 1) \nmid (e + 1)$. -/
theorem carlitz_kummer_dirichletLValueNegInt_mem_of_odd_succ {A : Type*} [CommRing A]
    [IsDomain A] [Algebra ℚ A] (R : Subring A) {ℓ M e : ℕ} [NeZero M]
    (hℓ : ℓ.Prime) (hℓ2M : ¬ ℓ ∣ 2 * M) (he : Odd e)
    (χ : DirichletCharacter A M) (hχR : ∀ a, χ a ∈ R)
    (hR_rat : ∀ q : ℚ, ¬ ℓ ∣ q.den → algebraMap ℚ A q ∈ R)
    (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ (e + 1)) :
    Even (e + 1) ∧ dirichletLValueNegInt (e + 1) χ ∈ R := by
  rcases he with ⟨m, rfl⟩
  exact ⟨⟨m + 1, by omega⟩,
    carlitz_kummer_dirichletLValueNegInt_mem R hℓ
      (fun h ↦ hℓ2M (dvd_mul_of_dvd_right h 2)) (by omega) χ hχR hR_rat hnonpole⟩

/-- Every Dirichlet character $\chi : (\mathbb{Z}/M\mathbb{Z}) \to K$ into a number field $K$
automatically takes values in the ring of integers $\mathcal{O}_K$. -/
theorem dirichletChar_mem_ringOfIntegers {K : Type*} [Field K]
    {M : ℕ} [NeZero M] (χ : DirichletCharacter K M) (a : ZMod M) :
    χ a ∈ Set.range (algebraMap (𝓞 K) K) := by
  refine ⟨⟨χ a, ?_⟩, rfl⟩
  by_cases hu : IsUnit a
  · rcases hu with ⟨u, rfl⟩
    refine ⟨Polynomial.X ^ M.totient - 1,
      Polynomial.monic_X_pow_sub_C 1 (Nat.totient_pos.mpr (NeZero.pos M)).ne', ?_⟩
    simp [← ZMod.card_units_eq_totient, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one]
  · rw [χ.map_nonunit hu]; exact isIntegral_zero

end CarlitzGeneratingFunction

/-! ### 2. DVR-Valued Integral $L$-Values, $\mathfrak{q}$-Adic Valuations, and Agreement -/

section DvrLValuesAndAgreement

/-- Canonical integral lift of `dirichletLValueNegInt k χ` into an integral subring
$\mathcal{O}'$ inside an algebra $E$ over $\mathbb{Q}$. -/
@[expose]
def padicLValueIntDvr (𝒪' : Type*) [CommRing 𝒪'] {E : Type*} [Field E] [Algebra ℚ E]
    [Algebra 𝒪' E] {M : ℕ} [NeZero M] (k : ℕ) (χ : DirichletCharacter E M)
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)) : 𝒪' :=
  Classical.choose hint

/-- Image of `padicLValueIntDvr` in the fraction field $E$ equals `dirichletLValueNegInt k χ`. -/
@[simp]
theorem algebraMap_padicLValueIntDvr (𝒪' : Type*) [CommRing 𝒪'] {E : Type*} [Field E] [Algebra ℚ E]
    [Algebra 𝒪' E] {M : ℕ} [NeZero M] (k : ℕ) (χ : DirichletCharacter E M)
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)) :
    algebraMap 𝒪' E (padicLValueIntDvr 𝒪' k χ hint) = dirichletLValueNegInt k χ :=
  Classical.choose_spec hint

/-- Uniqueness characterization of `padicLValueIntDvr` via `algebraMap 𝒪' E`. -/
theorem padicLValueIntDvr_eq_of_algebraMap_eq {𝒪' E : Type*} [CommRing 𝒪'] [Field E]
    [Algebra ℚ E] [Algebra 𝒪' E] (hinj : Function.Injective (algebraMap 𝒪' E))
    {M : ℕ} [NeZero M] {k : ℕ} {χ : DirichletCharacter E M}
    {hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)} {y : 𝒪'}
    (hy : algebraMap 𝒪' E y = dirichletLValueNegInt k χ) :
    padicLValueIntDvr 𝒪' k χ hint = y :=
  hinj (by rw [algebraMap_padicLValueIntDvr, hy])

/-- `padicLValueIntDvr 𝒪' k χ hint = 0` if and only if `dirichletLValueNegInt k χ = 0`. -/
theorem padicLValueIntDvr_eq_zero_iff {𝒪' E : Type*} [CommRing 𝒪'] [Field E]
    [Algebra ℚ E] [Algebra 𝒪' E] (hinj : Function.Injective (algebraMap 𝒪' E))
    {M : ℕ} [NeZero M] {k : ℕ} {χ : DirichletCharacter E M}
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)) :
    padicLValueIntDvr 𝒪' k χ hint = 0 ↔ dirichletLValueNegInt k χ = 0 :=
  ⟨fun h0 ↦ by rw [← algebraMap_padicLValueIntDvr 𝒪' k χ hint, h0, map_zero],
   fun h0 ↦ padicLValueIntDvr_eq_of_algebraMap_eq hinj (by rw [map_zero, h0])⟩

/-- Discrete valuation $v_{\mathcal{O}'}(L(1 - k, \chi)) \in \mathbb{N}_\infty$ of an integral
Dirichlet $L$-value over any DVR $\mathcal{O}'$. -/
@[expose]
def padicValLValueDvr (𝒪' : Type*) [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪']
    {E : Type*} [Field E] [Algebra ℚ E] [Algebra 𝒪' E]
    {M : ℕ} [NeZero M] (k : ℕ) (χ : DirichletCharacter E M)
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)) : ℕ∞ :=
  IsDiscreteValuationRing.addVal 𝒪' (padicLValueIntDvr 𝒪' k χ hint)

/-- Exact agreement of `padicLValueIntDvr` over $\mathbb{Z}_\ell$ with
`BernoulliLValues.padicLValueInt` when $K_\chi = \mathbb{Q}$ ($d \mid 2$, $f = 1$). -/
theorem padicLValueIntDvr_padicInt_eq_padicLValueInt (ℓ : ℕ) [Fact ℓ.Prime] {M : ℕ} [NeZero M]
    (k : ℕ) (χ : DirichletCharacter ℚ M)
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) :
    let χQ : DirichletCharacter ℚ_[ℓ] M := χ.ringHomComp (algebraMap ℚ ℚ_[ℓ])
    ∃ hintDvr : dirichletLValueNegInt k χQ ∈ Set.range (algebraMap ℤ_[ℓ] ℚ_[ℓ]),
      padicLValueIntDvr ℤ_[ℓ] k χQ hintDvr = padicLValueInt ℓ k χ hint := by
  intro χQ
  have hval : algebraMap ℤ_[ℓ] ℚ_[ℓ] (padicLValueInt ℓ k χ hint) =
      dirichletLValueNegInt k χQ := by
    change ((padicLValueInt ℓ k χ hint : ℤ_[ℓ]) : ℚ_[ℓ]) = dirichletLValueNegInt k χQ
    rw [coe_padicLValueInt, show dirichletLValueNegInt k χQ =
      algebraMap ℚ ℚ_[ℓ] (dirichletLValueNegInt k χ) by
        simpa [χQ] using (map_dirichletLValueNegInt k χ (Algebra.ofId ℚ ℚ_[ℓ])).symm]; rfl
  exact ⟨⟨padicLValueInt ℓ k χ hint, hval⟩,
    padicLValueIntDvr_eq_of_algebraMap_eq (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]) hval⟩

/-- Exact agreement of `padicValLValueDvr` over $\mathbb{Z}_\ell$ with
`BernoulliLValues.padicValLValue` when $K_\chi = \mathbb{Q}$ ($d \mid 2$, $f = 1$). -/
theorem padicValLValueDvr_padicInt_eq_padicValLValue (ℓ : ℕ) [Fact ℓ.Prime] {M : ℕ} [NeZero M]
    (k : ℕ) (χ : DirichletCharacter ℚ M)
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) :
    let χQ : DirichletCharacter ℚ_[ℓ] M := χ.ringHomComp (algebraMap ℚ ℚ_[ℓ])
    ∃ hintDvr : dirichletLValueNegInt k χQ ∈ Set.range (algebraMap ℤ_[ℓ] ℚ_[ℓ]),
      padicValLValueDvr ℤ_[ℓ] k χQ hintDvr = padicValLValue ℓ k χ hint := by
  obtain ⟨hintDvr, heq⟩ := padicLValueIntDvr_padicInt_eq_padicLValueInt ℓ k χ hint
  exact ⟨hintDvr, by rw [padicValLValueDvr, heq, padicValLValue_def]⟩

/-- **Number-field $\mathfrak{q}$-adic Carlitz--Kummer integrality**: for any number field $K$,
height-one prime $v \mid (\ell)$ ($\ell \nmid M$), $k \ge 2$, and $\chi$ with
$\chi \ne 1 \vee (\ell - 1) \nmid k$, $L(1 - k, \chi)$ lies in `(v.valuation K).integer`. -/
theorem carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger {K : Type*} [Field K]
    [NumberField K] {ℓ M k : ℕ} [NeZero M] (hℓ : ℓ.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (hℓv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (hℓM : ¬ ℓ ∣ M) (hk : 2 ≤ k) (χ : DirichletCharacter K M)
    (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ k) :
    dirichletLValueNegInt k χ ∈ Set.range (algebraMap (v.valuation K).integer K) := by
  refine carlitz_kummer_dirichletLValueNegInt_mem (algebraMap (v.valuation K).integer K).range
    hℓ hℓM hk χ (fun a ↦ ?_) (fun q hq ↦ ?_) hnonpole
  · obtain ⟨r, hr⟩ := dirichletChar_mem_ringOfIntegers χ a
    exact ⟨⟨χ a, by
      change v.valuation K (χ a) ≤ 1
      rw [← hr, HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one r⟩, rfl⟩
  · refine ⟨⟨algebraMap ℚ K q, ?_⟩, rfl⟩
    change v.valuation K (algebraMap ℚ K q) ≤ 1
    rw [show algebraMap ℚ K q = algebraMap (𝓞 K) K (q.num : 𝓞 K) /
        algebraMap (𝓞 K) K (q.den : 𝓞 K) by
          conv_lhs => rw [← Rat.num_div_den q]
          rw [map_div₀, map_intCast, map_natCast, map_intCast, map_natCast],
      map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap]
    have hden_not_mem : (q.den : 𝓞 K) ∉ v.asIdeal := fun hmem ↦ by
      have hz := Nat.gcd_eq_gcd_ab ℓ q.den; rw [(hℓ.coprime_iff_not_dvd.mpr hq).gcd_eq_one] at hz
      have hO := congrArg (Int.cast (R := 𝓞 K)) hz; push_cast at hO
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal (by
        rw [hO]; exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ hℓv)
          (v.asIdeal.mul_mem_right _ hmem)) isUnit_one)
    rw [v.intValuation_eq_one_iff.mpr hden_not_mem, div_one]; exact v.intValuation_le_one _

/-- **Complete / finite-free DVR Carlitz--Kummer integrality**: for any DVR $\mathcal{O}'$ over
$\mathbb{Z}_\ell$ with fraction field $E$, any $\ell \nmid M$, $k \ge 2$, and character
$\chi : (\mathbb{Z}/M\mathbb{Z}) \to E$ taking values in $\mathcal{O}'$ with
$\chi \ne 1 \vee (\ell - 1) \nmid k$, we have
`dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)`. -/
theorem carlitz_kummer_dirichletLValueNegInt_mem_dvr {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {𝒪' E : Type*} [CommRing 𝒪'] [Field E] [Algebra ℚ E] [Algebra ℤ_[ℓ] 𝒪'] [Algebra 𝒪' E]
    {M k : ℕ} [NeZero M] (hℓM : ¬ ℓ ∣ M) (hk : 2 ≤ k) (χ : DirichletCharacter E M)
    (hχO : ∀ a, χ a ∈ Set.range (algebraMap 𝒪' E))
    (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ k) :
    dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E) := by
  have : CharZero E := charZero_of_algebra_rat
  refine carlitz_kummer_dirichletLValueNegInt_mem (algebraMap 𝒪' E).range hℓ.out hℓM hk χ hχO
    (fun q hq ↦ ⟨algebraMap ℤ_[ℓ] 𝒪' (padicIntOfRat ℓ q hq), ?_⟩) hnonpole
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.pos.ne' : (q.den : E) ≠ 0)
  have hmulZ : (q.den : ℤ_[ℓ]) * padicIntOfRat ℓ q hq = (q.num : ℤ_[ℓ]) :=
    PadicInt.ext (by
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, coe_padicIntOfRat, PadicInt.coe_intCast]
      exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num q : (q.den : ℚ) * q = q.num))
  have hmulE := congrArg (fun z : ℤ_[ℓ] ↦ algebraMap 𝒪' E (algebraMap ℤ_[ℓ] 𝒪' z)) hmulZ
  simp only [map_mul, map_natCast, map_intCast] at hmulE
  rw [hmulE]
  simpa only [map_mul, map_natCast, map_intCast] using (congrArg (algebraMap ℚ E)
    (by rw [mul_comm]; exact Rat.mul_den_eq_num q : (q.den : ℚ) * q = q.num)).symm

private lemma val_eq_exp_neg_addVal {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (val : 𝒪 → WithZero (Multiplicative ℤ))
    (hval_mul : ∀ a b, val (a * b) = val a * val b) (hval_le : ∀ a, val a ≤ 1)
    (hunit : ∀ u, IsUnit u ↔ val u = 1) {π : 𝒪} (hπ : val π = WithZero.exp (-1 : ℤ))
    {x : 𝒪} (hx : x ≠ 0) :
    val x = WithZero.exp (-((IsDiscreteValuationRing.addVal 𝒪 x).toNat : ℤ)) := by
  have hπ_irr : Irreducible π := by
    refine ⟨fun hu ↦ absurd (WithZero.exp_injective (hπ.symm.trans ((hunit π).mp hu))) (by decide),
      fun a b hab ↦ ?_⟩
    have hv : WithZero.exp (-1 : ℤ) = val a * val b := hπ ▸ (hab ▸ hval_mul a b)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (show val a ≠ 0 from fun h0 ↦ by
      rw [h0, zero_mul] at hv; exact absurd hv (by simp))
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp (show val b ≠ 0 from fun h0 ↦ by
      rw [h0, mul_zero] at hv; exact absurd hv (by simp))
    let mz : ℤ := Multiplicative.toAdd m; let nz : ℤ := Multiplicative.toAdd n
    have hm' : WithZero.exp mz = val a := by simpa [mz, WithZero.exp] using hm
    have hn' : WithZero.exp nz = val b := by simpa [nz, WithZero.exp] using hn
    have hm_le : mz ≤ 0 := WithZero.exp_le_exp.mp (hm'.symm ▸ hval_le a)
    have hn_le : nz ≤ 0 := WithZero.exp_le_exp.mp (hn'.symm ▸ hval_le b)
    have hsum : (-1 : ℤ) = mz + nz := WithZero.exp_injective (by
      rw [WithZero.exp_add, hm', hn']; exact hv)
    rcases (show mz = 0 ∨ nz = 0 by omega) with hz | hz
    · exact Or.inl ((hunit a).mpr (by rw [← hm', hz]; rfl))
    · exact Or.inr ((hunit b).mpr (by rw [← hn', hz]; rfl))
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ_irr
  have hval_pow : ∀ k : ℕ, val (π ^ k) = (val π) ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact (hunit 1).mp isUnit_one
    | succ k ih => rw [pow_succ, hval_mul, ih, pow_succ]
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr u.isUnit,
    zero_add, hπ_irr.addVal_pow, ENat.toNat_natCast, hval_mul, (hunit u).mp u.isUnit, one_mul,
    hval_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring

/-- Exact identification of the DVR additive valuation on `(v.valuation K).integer` at an integral
element $r \in \mathcal{O}_K$ with `multiplicity v.asIdeal (Ideal.span {r})`. -/
theorem addVal_valuationInteger_eq_multiplicity {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {r : 𝓞 K} (hr : r ≠ 0) :
    let rV : (v.valuation K).integer := ⟨algebraMap (𝓞 K) K r, by
      change v.valuation K (algebraMap (𝓞 K) K r) ≤ 1
      rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one r⟩
    IsDiscreteValuationRing.addVal (v.valuation K).integer rV =
      (multiplicity v.asIdeal (Ideal.span {r}) : ℕ∞) := by
  intro rV; obtain ⟨πO, hπO⟩ := v.intValuation_exists_uniformizer
  have hrV : rV ≠ 0 := fun h0 ↦
    hr (IsFractionRing.injective (𝓞 K) K (by simpa [rV] using congrArg Subtype.val h0))
  have h1 := val_eq_exp_neg_addVal (fun z : (v.valuation K).integer ↦ v.valuation K (z : K))
    (fun a b ↦ by rw [MulMemClass.coe_mul, map_mul]) (fun a ↦ a.2)
    (fun _ ↦ Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _))
    (π := ⟨algebraMap (𝓞 K) K πO, by
      change v.valuation K (algebraMap (𝓞 K) K πO) ≤ 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, hπO]
      exact WithZero.exp_le_exp.mpr (by omega)⟩)
    (by change v.valuation K (algebraMap (𝓞 K) K πO) = _;
        rw [HeightOneSpectrum.valuation_of_algebraMap, hπO]) hrV
  rw [show v.valuation K (rV : K) = WithZero.exp (-(multiplicity v.asIdeal (Ideal.span {r}) : ℤ)) by
    change v.valuation K (algebraMap (𝓞 K) K r) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hr]] at h1
  have hz := WithZero.exp_injective h1
  rw [← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hrV)]
  exact_mod_cast (by omega : (IsDiscreteValuationRing.addVal (v.valuation K).integer rV).toNat =
    multiplicity v.asIdeal (Ideal.span {r}))

/-- **Completion invariance of the DVR valuation**: for any height-one prime $v$ of $\mathcal{O}_K$
and any $x \in (v.\mathrm{valuation}\; K).\mathrm{integer}$, its additive valuation in the
complete DVR `v.adicCompletionIntegers K` equals its additive valuation in
`(v.valuation K).integer`. -/
theorem addVal_adicCompletionIntegers_eq_addVal_valuationInteger {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : (v.valuation K).integer) :
    let xC : v.adicCompletionIntegers K := ⟨(x : K), by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact x.2⟩
    IsDiscreteValuationRing.addVal (v.adicCompletionIntegers K) xC =
      IsDiscreteValuationRing.addVal (v.valuation K).integer x := by
  intro xC
  by_cases hx : x = 0
  · subst hx
    have hxC : xC = 0 := Subtype.ext (map_zero (algebraMap K (v.adicCompletion K)))
    simp [hxC]
  · obtain ⟨πO, hπO⟩ := v.intValuation_exists_uniformizer
    have hxC : xC ≠ 0 := fun h0 ↦ hx (Subtype.ext (by
      have hv0 : v.valuation K (x : K) = 0 := by
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (x : K)]
        change Valued.v (xC : v.adicCompletion K) = 0
        rw [h0, ZeroMemClass.coe_zero, map_zero]
      by_contra hxK
      have hm := (v.valuation K).map_mul (x : K) (x : K)⁻¹
      rw [mul_inv_cancel₀ hxK, map_one, hv0, zero_mul] at hm; exact one_ne_zero hm))
    have hV := val_eq_exp_neg_addVal (fun z : (v.valuation K).integer ↦ v.valuation K (z : K))
      (fun a b ↦ by rw [MulMemClass.coe_mul, map_mul]) (fun a ↦ a.2)
      (fun _ ↦ Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _))
      (π := ⟨algebraMap (𝓞 K) K πO, by
        change v.valuation K (algebraMap (𝓞 K) K πO) ≤ 1
        rw [HeightOneSpectrum.valuation_of_algebraMap, hπO]
        exact WithZero.exp_le_exp.mpr (by omega)⟩)
      (by change v.valuation K (algebraMap (𝓞 K) K πO) = _;
          rw [HeightOneSpectrum.valuation_of_algebraMap, hπO]) hx
    have hC := val_eq_exp_neg_addVal
      (fun z : v.adicCompletionIntegers K ↦ Valued.v (z : v.adicCompletion K))
      (fun a b ↦ by rw [MulMemClass.coe_mul, map_mul]) (fun a ↦ a.2)
      (fun _ ↦ HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one)
      (π := ⟨((algebraMap (𝓞 K) K πO : K) : v.adicCompletion K), by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers,
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          HeightOneSpectrum.valuation_of_algebraMap, hπO]
        exact WithZero.exp_le_exp.mpr (by omega)⟩)
      (by change Valued.v ((algebraMap (𝓞 K) K πO : K) : v.adicCompletion K) = _;
          rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
            HeightOneSpectrum.valuation_of_algebraMap, hπO]) hxC
    rw [show Valued.v (xC : v.adicCompletion K) = v.valuation K (x : K) from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (x : K), hV] at hC
    have hz := WithZero.exp_injective hC
    rw [← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hxC),
      ← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hx)]
    exact_mod_cast (by omega :
      (IsDiscreteValuationRing.addVal (v.adicCompletionIntegers K) xC).toNat =
        (IsDiscreteValuationRing.addVal (v.valuation K).integer x).toNat)

end DvrLValuesAndAgreement

/-! ### 3. Galois-Orbit Norm Valuation Identity -/

section GaloisOrbitNormIdentity

private lemma padicValNat_finset_prod {ι : Type*} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat ℓ (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hℓ.out.not_dvd_one]
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      ← ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Nat.padicValNat_def, Nat.padicValNat_def,
      Nat.padicValNat_def, multiplicity_mul hℓ.out.prime
        (Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one, Nat.pos_of_ne_zero (mul_ne_zero ha ht)⟩)]

/-- **Embedding-product identity for norms of Dirichlet $L$-values**: for any number field $K$,
algebraically closed field $E$ over $\mathbb{Q}$, modulus $M \ge 1$, $k \ge 1$, and character
$\chi : (\mathbb{Z}/M\mathbb{Z}) \to K$,
$$\mathrm{algebraMap}_{\mathbb{Q} \to E}(\mathrm{Nm}_{K/\mathbb{Q}}(L(1 - k, \chi)))
  = \prod_{\sigma : K \hookrightarrow E} L(1 - k, \sigma \circ \chi).$$ -/
theorem algebraMap_norm_dirichletLValueNegInt_eq_prod_embeddings {K E : Type*} [Field K]
    [NumberField K] [Field E] [Algebra ℚ E] [IsAlgClosed E]
    {M : ℕ} [NeZero M] (k : ℕ) (χ : DirichletCharacter K M) :
    algebraMap ℚ E (Algebra.norm ℚ (dirichletLValueNegInt k χ)) =
      ∏ σ : K →ₐ[ℚ] E,
        dirichletLValueNegInt k (χ.ringHomComp (σ : K →+* E) : DirichletCharacter E M) := by
  rw [Algebra.norm_eq_prod_embeddings ℚ E (dirichletLValueNegInt k χ)]
  exact Finset.prod_congr rfl fun σ _ ↦ map_dirichletLValueNegInt k χ σ

/-- **Galois-orbit product identity for Galois number fields** (in particular cyclotomic fields
$K = \mathbb{Q}(\zeta_d)$):
$$\mathrm{algebraMap}_{\mathbb{Q} \to K}(\mathrm{Nm}_{K/\mathbb{Q}}(L(1 - k, \chi)))
  = \prod_{\sigma \in \mathrm{Gal}(K/\mathbb{Q})} L(1 - k, \sigma \circ \chi).$$ -/
theorem norm_dirichletLValueNegInt_eq_prod_automorphisms {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {M : ℕ} [NeZero M] (k : ℕ) (χ : DirichletCharacter K M) :
    algebraMap ℚ K (Algebra.norm ℚ (dirichletLValueNegInt k χ)) =
      ∏ σ : K ≃ₐ[ℚ] K,
        dirichletLValueNegInt k (χ.ringHomComp (σ : K →+* K) : DirichletCharacter K M) := by
  rw [Algebra.norm_eq_prod_automorphisms ℚ (dirichletLValueNegInt k χ)]
  exact Finset.prod_congr rfl fun σ _ ↦ map_dirichletLValueNegInt k χ σ.toAlgHom

/-- **Integral norm $\ell$-adic valuation decomposition**: for any number field $K$, nonzero
integer $r \in \mathcal{O}_K$, and rational prime $\ell$,
$$v_\ell(|\mathrm{Nm}_{\mathcal{O}_K / \mathbb{Z}}(r)|) =
  \sum_{\mathfrak{q} \in \mathrm{primesOverFinset}(\ell)}
    f(\mathfrak{q}/\ell) \cdot v_{\mathfrak{q}}(r).$$ -/
theorem padicValNat_norm_int_eq_sum_inertiaDeg_mul_multiplicity {K : Type*} [Field K]
    [NumberField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {r : 𝓞 K} (hr : r ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ r).natAbs =
      ∑ q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K),
        q.inertiaDeg ℤ * multiplicity q (Ideal.span {r}) := by
  classical
  have : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ.out).irreducible
  have hI0 : Ideal.span {r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hr
  have hfac := Ideal.finprod_heightOneSpectrum_factorization (I := Ideal.span {r}) hI0
  have hsup : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      v.maxPowDividing (Ideal.span {r})).Finite := Ideal.hasFiniteMulSupport hI0
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hsup.toFinset) (by simp)] at hfac
  have habs : (Algebra.norm ℤ r).natAbs =
      ∏ v ∈ hsup.toFinset, (Ideal.absNorm v.asIdeal) ^ multiplicity v.asIdeal (Ideal.span {r}) := by
    have hnorm_fac := congrArg Ideal.absNorm hfac
    rw [Ideal.absNorm_span_singleton r, map_prod] at hnorm_fac; rw [← hnorm_fac]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [v.maxPowDividing_eq_pow_multiplicity hI0, map_pow]
  rw [habs, padicValNat_finset_prod _ _ fun v _ ↦
    pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
  have hsp0 : Ideal.span {(ℓ : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hterm : ∀ v : HeightOneSpectrum (𝓞 K),
      padicValNat ℓ ((Ideal.absNorm v.asIdeal) ^ multiplicity v.asIdeal (Ideal.span {r})) =
      if v.asIdeal ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K) then
        v.asIdeal.inertiaDeg ℤ * multiplicity v.asIdeal (Ideal.span {r}) else 0 := fun v ↦ by
    have hne_bot : Ideal.under ℤ v.asIdeal ≠ ⊥ := fun hbot ↦
      (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot) (Int.natCast_eq_zero.mp (by
        have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ Ideal.under ℤ v.asIdeal := by
          rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem v.asIdeal
        rwa [hbot, Ideal.mem_bot] at hmem))
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ v.asIdeal)
    have hg0 : g ≠ 0 := fun h0 ↦ hne_bot (by rw [hg, h0, Ideal.span_singleton_eq_bot])
    have : v.asIdeal.IsPrime := v.isPrime
    have hg' : Ideal.under ℤ v.asIdeal = Ideal.span {g} := hg
    have hp_prime : g.natAbs.Prime := Int.prime_iff_natAbs_prime.mp
      ((Ideal.span_singleton_prime hg0).mp
        (hg' ▸ (inferInstance : (Ideal.under ℤ v.asIdeal).IsPrime)))
    have hp_eq : Ideal.under ℤ v.asIdeal = Ideal.span {(g.natAbs : ℤ)} := by
      rw [hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
    set p := g.natAbs
    have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hp_eq.symm⟩
    rw [← Ideal.pow_inertiaDeg p v.asIdeal, ← pow_mul]
    by_cases hpℓ : p = ℓ
    · subst hpℓ
      simp only [(mem_primesOverFinset_iff hsp0 (𝓞 K)).mpr ⟨v.isPrime, ⟨hp_eq.symm⟩⟩, ↓reduceIte,
        Nat.padicValNat_def]
      exact multiplicity_pow_self hℓ.out.ne_zero (Nat.isUnit_iff.not.mpr hℓ.out.ne_one) _
    · have hnot : v.asIdeal ∉ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K) := fun hm ↦ by
        have := Int.associated_iff.mp (Ideal.span_singleton_eq_span_singleton.mp
          (hp_eq.symm.trans ((mem_primesOverFinset_iff hsp0 (𝓞 K)).mp hm).2.over.symm))
        exact hpℓ (by omega)
      simp only [hnot, ↓reduceIte, Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd fun h ↦
        hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ.out hp_prime).mp (hℓ.out.dvd_of_dvd_pow h)).symm
  simp_rw [hterm]; rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun v _ _ ↦ v.asIdeal)
    (fun v hv _ ↦ (Finset.mem_filter.mp hv).2) (fun _ _ _ _ _ _ h ↦ HeightOneSpectrum.ext h)
    (fun q hq hqne ↦ ?_) (fun _ _ _ ↦ rfl)
  have hqm := (mem_primesOverFinset_iff hsp0 (𝓞 K)).mp hq
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨q, hqm.1, fun hb ↦ hsp0 (by rw [hqm.2.over, hb, Ideal.under_bot])⟩
  refine ⟨v, Finset.mem_filter.mpr ⟨?_, hq⟩, hqne, rfl⟩
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, v.maxPowDividing_eq_pow_multiplicity hI0]
  exact fun h1 ↦ v.isPrime.ne_top (top_le_iff.mp ((h1.trans Ideal.one_eq_top).symm.le.trans
    (Ideal.pow_le_self fun h0 ↦ hqne (by simp [v, h0]))))

/-- **Galois-orbit norm valuation identity for arbitrary-order Dirichlet $L$-values**:
for any number field $K$, rational prime $\ell \nmid M$, $k \ge 2$, and Dirichlet character
$\chi : (\mathbb{Z}/M\mathbb{Z}) \to K$ with $\chi \ne 1 \vee (\ell - 1) \nmid k$ and
$L(1 - k, \chi) \ne 0$, $\mathrm{Nm}_{K/\mathbb{Q}}(L(1 - k, \chi))$ is nonzero and
$\ell$-integral, and
$$v_\ell(\mathrm{Nm}_{K/\mathbb{Q}}(L(1 - k, \chi))) =
  \sum_{\mathfrak{q} \mid (\ell)} f(\mathfrak{q}/\ell) \cdot v_{\mathfrak{q}}(L(1 - k, \chi)).$$ -/
theorem galoisOrbit_norm_valuation_dirichletLValueNegInt {K : Type*} [Field K] [NumberField K]
    {ℓ M k : ℕ} [hℓ : Fact ℓ.Prime] [NeZero M] (hℓM : ¬ ℓ ∣ M) (hk : 2 ≤ k)
    (χ : DirichletCharacter K M) (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ k)
    (hne : dirichletLValueNegInt k χ ≠ 0) :
    let normL : ℚ := Algebra.norm ℚ (dirichletLValueNegInt k χ)
    ∃ (hden : ¬ ℓ ∣ normL.den)
      (hval : ∀ q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K),
        ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = q ∧
          ∃ hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap (v.valuation K).integer K),
            IsDiscreteValuationRing.addVal (v.valuation K).integer
              (padicLValueIntDvr (v.valuation K).integer k χ hint) =
            IsDiscreteValuationRing.addVal (v.adicCompletionIntegers K)
              ⟨(dirichletLValueNegInt k χ : K), by
                rw [HeightOneSpectrum.mem_adicCompletionIntegers,
                  HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
                rcases hint with ⟨y, hy⟩; rw [← hy]; exact y.2⟩),
      normL ≠ 0 ∧
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ normL hden) =
        ∑ q ∈ (primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K)).attach,
          (q.1.inertiaDeg ℤ : ℕ∞) *
            padicValLValueDvr ((hval q.1 q.2).choose.valuation K).integer k χ
              (hval q.1 q.2).choose_spec.2.choose := by
  classical
  intro normL
  have : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ.out).irreducible
  have hsp0 : Ideal.span {(ℓ : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hℓ_mem : ∀ q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K),
      (ℓ : 𝓞 K) ∈ q := fun q hq ↦ by
    have hlo := ((mem_primesOverFinset_iff hsp0 (𝓞 K)).mp hq).2.over
    have h1 : (ℓ : ℤ) ∈ Ideal.under ℤ q := by rw [← hlo]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under_def, Ideal.mem_comap] using h1
  have hval : ∀ q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K),
      ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = q ∧
        ∃ hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap (v.valuation K).integer K),
          IsDiscreteValuationRing.addVal (v.valuation K).integer
            (padicLValueIntDvr (v.valuation K).integer k χ hint) =
          IsDiscreteValuationRing.addVal (v.adicCompletionIntegers K)
            ⟨(dirichletLValueNegInt k χ : K), by
              rw [HeightOneSpectrum.mem_adicCompletionIntegers,
                HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
              rcases hint with ⟨y, hy⟩; rw [← hy]; exact y.2⟩ := fun q hq ↦ by
    have hqm := (mem_primesOverFinset_iff hsp0 (𝓞 K)).mp hq
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨q, hqm.1, fun hb ↦ hsp0 (by rw [hqm.2.over, hb, Ideal.under_bot])⟩
    have hint := carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger hℓ.out v
      (hℓ_mem q hq) hℓM hk χ hnonpole
    refine ⟨v, rfl, hint, ?_⟩
    convert (addVal_adicCompletionIntegers_eq_addVal_valuationInteger v
      (padicLValueIntDvr (v.valuation K).integer k χ hint)).symm using 2
    exact Subtype.ext (congrArg (algebraMap K (v.adicCompletion K))
      (algebraMap_padicLValueIntDvr (v.valuation K).integer k χ hint).symm)
  have hex_d : ∃ d : ℕ, 0 < d ∧ ¬ ℓ ∣ d ∧
      ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = (d : K) * dirichletLValueNegInt k χ := by
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hden1 := not_dvd_den_dirichletLValueNegInt_modOne_of_nonKummerPole hℓ.out hk
        (hnonpole.resolve_left (fun h ↦ h rfl))
      set q₀ : ℚ := dirichletLValueNegInt k (1 : DirichletCharacter ℚ 1)
      set c₀ : ℤ := ∑ d ∈ M.divisors, ArithmeticFunction.moebius d * (d : ℤ) ^ (k - 1)
      have hL_eq : dirichletLValueNegInt k (1 : DirichletCharacter K M) =
          algebraMap ℚ K ((c₀ : ℚ) * q₀) := by
        rw [dirichletLValueNegInt_one_eq_moebius_mul hk, map_mul, dirichletLValueNegInt_modOne,
          show q₀ = -bernoulli' k / (k : ℚ) by simp [q₀, dirichletLValueNegInt_modOne]]; simp [c₀]
      refine ⟨q₀.den, q₀.pos, hden1, (c₀ * q₀.num : 𝓞 K), ?_⟩
      have hq : (q₀.den : ℚ) * ((c₀ : ℚ) * q₀) = ((c₀ * q₀.num : ℤ) : ℚ) := by
        rw [mul_left_comm, mul_comm (q₀.den : ℚ), Rat.mul_den_eq_num]; push_cast; rfl
      rw [hL_eq]
      simpa only [map_mul, map_natCast, map_intCast, Int.cast_mul] using
        (congrArg (algebraMap ℚ K) hq).symm
    · rcases natCast_pow_mul_dirichletLValueNegInt_mem_of_sum_eq_zero (algebraMap (𝓞 K) K).range χ
        (dirichletChar_mem_ringOfIntegers χ) (MulChar.sum_eq_zero_of_ne_one hχ1) (k := k)
        (by omega) with ⟨r, hr⟩
      exact ⟨M ^ k, pow_pos (NeZero.pos M) k, fun h ↦ hℓM (hℓ.out.dvd_of_dvd_pow h), r,
        by simpa only [Nat.cast_pow] using hr⟩
  obtain ⟨d, hd_pos, hℓd, r, hr_eq⟩ := hex_d
  have hr0 : r ≠ 0 := fun h0 ↦ mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') hne
    (by rw [h0, map_zero] at hr_eq; exact hr_eq.symm)
  have hnorm_rel : (d : ℚ) ^ Module.finrank ℚ K * normL = (Algebra.norm ℤ r : ℚ) := by
    have h1 := congrArg (Algebra.norm ℚ) hr_eq
    rw [map_mul, show (d : K) = algebraMap ℚ K (d : ℚ) by simp, Algebra.norm_algebraMap,
      ← Algebra.coe_norm_int] at h1; exact h1.symm
  have hnorm_ne0 : normL ≠ 0 := fun h0 ↦ hr0 (IsFractionRing.injective (𝓞 K) K (by
    rw [map_zero]; exact (Algebra.norm_eq_zero_iff (S := K)).mp
      (by rw [← Algebra.coe_norm_int, ← hnorm_rel, h0, mul_zero])))
  have hden : ¬ ℓ ∣ normL.den := fun hdvd ↦ by
    rw [show normL = (Algebra.norm ℤ r : ℚ) / ((d ^ Module.finrank ℚ K : ℕ) : ℚ) by
      rw [Nat.cast_pow, eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd_pos.ne')), mul_comm]
      exact hnorm_rel, div_eq_mul_inv] at hdvd
    have hm := dvd_trans hdvd (Rat.mul_den_dvd _ _)
    rw [Rat.den_intCast, one_mul, Rat.inv_natCast_den_of_pos (pow_pos hd_pos _)] at hm
    exact hℓd (hℓ.out.dvd_of_dvd_pow hm)
  refine ⟨hden, hval, hnorm_ne0, ?_⟩
  have hval_normL : IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ normL hden) =
      (padicValNat ℓ (Algebra.norm ℤ r).natAbs : ℕ∞) := by
    have hden_int : ¬ ℓ ∣ ((Algebra.norm ℤ r : ℚ)).den := by
      rw [Rat.den_intCast]; exact hℓ.out.not_dvd_one
    have hmulZ : (d : ℤ_[ℓ]) ^ Module.finrank ℚ K * padicIntOfRat ℓ normL hden =
        padicIntOfRat ℓ (Algebra.norm ℤ r : ℚ) hden_int :=
      PadicInt.ext (by
        rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, coe_padicIntOfRat,
          coe_padicIntOfRat]; exact_mod_cast hnorm_rel)
    have hadd := congrArg (IsDiscreteValuationRing.addVal ℤ_[ℓ]) hmulZ
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
        ((PadicInt.isUnit_natCast_iff.mpr hℓd).pow _), zero_add,
      addVal_padicIntOfRat_eq_padicValNat (by
        rw [← hnorm_rel]
        exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd_pos.ne')) hnorm_ne0)
        hden_int] at hadd
    simpa [Rat.num_intCast] using hadd
  rw [hval_normL, padicValNat_norm_int_eq_sum_inertiaDeg_mul_multiplicity hr0, Nat.cast_sum,
    ← Finset.sum_attach (primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.cast_mul]; congr 1
  set v := (hval q.1 q.2).choose
  have hv_eq : v.asIdeal = q.1 := (hval q.1 q.2).choose_spec.1
  set hint := (hval q.1 q.2).choose_spec.2.choose
  rw [show multiplicity q.1 (Ideal.span {r}) = multiplicity v.asIdeal (Ideal.span {r}) from
      congrArg (fun I ↦ multiplicity I _) hv_eq.symm,
    ← addVal_valuationInteger_eq_multiplicity v hr0]
  let dV : (v.valuation K).integer := ⟨(d : K), by
    change v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) ≤ 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one _⟩
  have hdV_unit : IsUnit dV := by
    rw [Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)]
    change v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    intro hmem
    have hz := Nat.gcd_eq_gcd_ab ℓ d; rw [(hℓ.out.coprime_iff_not_dvd.mpr hℓd).gcd_eq_one] at hz
    have hO := congrArg (Int.cast (R := 𝓞 K)) hz; push_cast at hO
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal (by
      rw [hO]; exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ (hv_eq ▸ hℓ_mem q.1 q.2))
        (v.asIdeal.mul_mem_right _ hmem)) isUnit_one)
  have hrV_eq : (⟨algebraMap (𝓞 K) K r, by
      change v.valuation K (algebraMap (𝓞 K) K r) ≤ 1
      rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one r⟩ :
      (v.valuation K).integer) = dV * padicLValueIntDvr (v.valuation K).integer k χ hint :=
    Subtype.ext (by
      change algebraMap (𝓞 K) K r = (d : K) * algebraMap (v.valuation K).integer K _
      rw [algebraMap_padicLValueIntDvr, hr_eq])
  rw [hrV_eq, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hdV_unit, zero_add, padicValLValueDvr]

end GaloisOrbitNormIdentity

/-! ### 4. Rational Character Sharpness -/

section RationalSharpness

/-- **Rational Dirichlet character value restriction**: every Dirichlet character
$\chi : (\mathbb{Z}/M\mathbb{Z}) \to \mathbb{Q}$ takes values exclusively in $\{0, 1, -1\}$. -/
theorem rational_dirichletChar_values {M : ℕ} (χ : DirichletCharacter ℚ M) (a : ZMod M) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases hu : IsUnit a
  · rcases hu with ⟨u, rfl⟩
    by_cases hM : M = 0
    · subst hM
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inr (Or.inl (map_one χ))
      · exact (sq_eq_one_iff.mp (by rw [← map_pow]; simp : χ (-1 : ZMod 0) ^ 2 = 1)).elim
          (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
    · have : NeZero M := ⟨hM⟩
      have hpow : χ (u : ZMod M) ^ Fintype.card (ZMod M)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have h1 : |χ (u : ZMod M)| ^ Fintype.card (ZMod M)ˣ = 1 := by rw [← abs_pow, hpow, abs_one]
      have habs : |χ (u : ZMod M)| = 1 := by
        have hpos : 0 < Fintype.card (ZMod M)ˣ := Fintype.card_pos
        rcases lt_trichotomy |χ (u : ZMod M)| 1 with hlt | heq | hgt
        · exfalso; linarith [pow_lt_one₀ (abs_nonneg _) hlt hpos.ne']
        · exact heq
        · exfalso; linarith [one_lt_pow₀ hgt hpos.ne']
      exact ((abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp habs).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  · exact Or.inl (χ.map_nonunit hu)

/-- Every rational Dirichlet character satisfies $\chi^2 = 1$. -/
theorem rational_dirichletChar_sq_eq_one {M : ℕ} (χ : DirichletCharacter ℚ M) :
    χ ^ 2 = 1 := by
  ext u; rw [χ.pow_apply_coe, MulChar.one_apply_coe]
  rcases rational_dirichletChar_values χ (u : ZMod M) with h0 | h1 | hm1
  · exfalso
    have hm : χ (u : ZMod M) * χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h0, zero_mul] at hm; exact zero_ne_one hm
  · rw [h1, one_pow]
  · rw [hm1]; norm_num

/-- Every rational Dirichlet character has multiplicative order $\le 2$. -/
theorem rational_dirichletChar_orderOf_le_two {M : ℕ} (χ : DirichletCharacter ℚ M) :
    orderOf χ ≤ 2 :=
  Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (rational_dirichletChar_sq_eq_one χ))

/-- **Sharpness of cyclotomic coefficient extension**: no rational Dirichlet character can have
multiplicative order $d \ge 3$. -/
theorem not_exists_rational_dirichletChar_order_ge_three {M d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ χ : DirichletCharacter ℚ M, orderOf χ = d := by
  rintro ⟨χ, hχ⟩; have := rational_dirichletChar_orderOf_le_two χ; omega

end RationalSharpness

end PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence
