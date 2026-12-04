/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.Polynomial.Dickson
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticMeasure
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import TauCeti.NumberTheory.HurwitzClassNumber

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.QuadraticForm.HurwitzModified
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.EichlerSelberg
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

/-!
# Hurwitz Class Numbers, Eichler--Selberg Traces, and Odd-Prime Twist Infinitude

Develops the Hurwitz class-number and level-$1$ Eichler--Selberg trace infrastructure underlying
unconditional modulo-$\varpi$ nonvanishing of quadratic-twist special $L$-values:

1. **Hurwitz class numbers and generalized Bernoulli values**:
   proves `H(D₀) = -B_{1, χ_{-D₀}}` uniformly for every negative fundamental discriminant
   `-D₀ < 0` (including `D₀ = 3, 4`), identifies `algQuadTwistLValue` at `ψ = 1, r = 1` with
   `TauCeti.hurwitzClassNumber D₀`, proves the Hurwitz--Zagier integral prime-square scaling law
   `H(F² D₀) = c · H(D₀)` (`c ∈ ℤ`), evaluates the second-kind Dickson polynomials
   `P_4, P_6, P_8, P_{10}`, and proves the prime Eichler--Selberg trace sum
   `∑_{t² < 4q} H(4q - t²) P_{w+2}(t, q) = -2` for `w ∈ {2, 4, 6, 8}`.
2. **Dirichlet--CRT prime generators and odd-prime $s = 0$ infinitude**:
   constructs primes `q ≡ 7 (mod 8)` that are quadratic nonresidues modulo any prescribed finite
   set of odd primes (optionally with one prescribed residue class), analyzes the fundamental
   discriminant decomposition of `4 q - t²`, and proves unconditional infinitude of fundamental
   `-D₀ < 0` coprime to `ℓ L` with `L^{alg}(0, χ_{-D₀}) ∈ Oˣ` for all odd primes `ℓ ≥ 3` and
   all odd `L ≥ 1`.

## Main declarations

* `isFundamentalDiscr_neg_mod_four`, `hurwitzClassNumber_eq_neg_generalizedBernoulli_one_of_fund`,
  `map_algQuadTwistLValue_one_trivial_eq_hurwitzClassNumber`,
  `hurwitzClassNumber_sq_mul_eq_int_mul_of_fund`, `dickson_two_eval_low`,
  `eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve`.
* `exists_prime_mod_eight_and_all_nonresidue`,
  `exists_prime_mod_eight_and_prescribed_and_nonresidue`,
  `fundamental_neg_has_odd_prime_factor`, `four_mul_prime_sub_sq_props`,
  `infinite_fundDisc_coprime_unit_L0_all_odd_primes`.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM **138**, Springer, 1993.
* D. A. Cox, *Primes of the Form $x^2 + n y^2$*, 2nd ed., Wiley, 2013.
* A. Popa and D. Zagier, *J. Reine Angew. Math.* **762** (2020), 105--122.
* D. Zagier, *C. R. Acad. Sci. Paris* **281** (1975), 597--600.
-/

public section

noncomputable section

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticMeasure
open Iwasawa Iwasawa.RationalReduction
open scoped BigOperators MatrixGroups NumberField Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenTwistTrace

/-! ### 1. Hurwitz Class Numbers, Generalized Bernoulli Numbers, and Eichler--Selberg Traces -/

section HurwitzAndEichlerSelberg

/-- Every negative fundamental discriminant `-D₀` satisfies `-D₀ ≡ 0` or `1 [ZMOD 4]`. -/
theorem isFundamentalDiscr_neg_mod_four {D₀ : ℕ} (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) :
    (-(D₀ : ℤ)) ≡ 0 [ZMOD 4] ∨ (-(D₀ : ℤ)) ≡ 1 [ZMOD 4] :=
  hfund.emod_four_eq_zero_or_one

/-- Every negative fundamental discriminant `-D₀` has `D₀ ≠ 0`. -/
theorem nat_ne_zero_of_neg_fund {D₀ : ℕ} (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) :
    D₀ ≠ 0 := by
  intro h0
  rw [h0, Nat.cast_zero, neg_zero] at hfund
  exact hfund.ne_zero rfl

private lemma fundamentalDiscr_only_one_primitive_divisor {D₀ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) {g : ℕ} (hg : g ^ 2 ∣ D₀) (hg1 : g ≠ 1) :
    TauCeti.primitiveReducedForms (D₀ / g ^ 2) = ∅ := by
  have hD₀_ne : D₀ ≠ 0 := nat_ne_zero_of_neg_fund hfund
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hg
    exact hD₀_ne (zero_dvd_iff.mp hg)
  have hnot_q : ¬ ((D₀ / g ^ 2) % 4 = 0 ∨ (D₀ / g ^ 2) % 4 = 3) := by
    intro hq
    set m : ℕ := D₀ / g ^ 2
    have hmul : D₀ = g ^ 2 * m := (Nat.mul_div_cancel' hg).symm
    have hm_ne : m ≠ 0 := fun hm0 ↦ hD₀_ne (by rw [hmul, hm0, mul_zero])
    have hm_quad : (-(m : ℤ)).IsQuadraticDiscr := by
      rw [Int.isQuadraticDiscr_iff]; omega
    have h1 : -(D₀ : ℤ) = (g : ℤ) ^ 2 * -(m : ℤ) := by
      rw [hmul, Nat.cast_mul, Nat.cast_pow]; ring
    have hfull : -(D₀ : ℤ) = ((g * (-(m : ℤ)).conductorPart : ℕ) : ℤ) ^ 2 *
        (-(m : ℤ)).fundamentalDiscrPart := by
      calc
        -(D₀ : ℤ) = (g : ℤ) ^ 2 * -(m : ℤ) := h1
        _ = (g : ℤ) ^ 2 * (((-(m : ℤ)).conductorPart : ℤ) ^ 2 *
              (-(m : ℤ)).fundamentalDiscrPart) := by
            congr 1
            exact Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hm_quad (by omega)
        _ = ((g * (-(m : ℤ)).conductorPart : ℕ) : ℤ) ^ 2 * (-(m : ℤ)).fundamentalDiscrPart := by
            simp only [Nat.cast_mul]; ring
    have hcond1 : (-(D₀ : ℤ)).conductorPart = 1 := hfund.conductorPart_eq_one
    have hcond2 := (Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq
      (Int.isFundamentalDiscr_fundamentalDiscrPart (D := -(m : ℤ)) (by omega))
      (Nat.mul_pos hg_pos (Int.conductorPart_pos hm_quad (by omega))) hfull).2
    have hprod1 : g * (-(m : ℤ)).conductorPart = 1 := hcond2.trans hcond1
    exact hg1 (Nat.eq_one_of_mul_eq_one_right hprod1)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hf' := TauCeti.primitiveReducedForms_subset_reducedForms _ hf
  rw [TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two (by omega)] at hf'
  simp at hf'

private lemma zmod_sum_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (g : ZMod N → M) : ∑ a : ZMod N, g a = ∑ a ∈ Finset.range N, g a := by
  rw [← ZMod.sum_val_eq_sum_range (fun n ↦ g n)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ZMod.natCast_zmod_val]

/-- **Hurwitz class number = negative generalized Bernoulli number for every negative fundamental
discriminant**: for every `D₀ : ℕ` such that `-(D₀ : ℤ)` is a fundamental discriminant (including
`D₀ = 3` and `D₀ = 4`), `TauCeti.hurwitzClassNumber D₀ = -B_{1, χ_{-D₀}}`. -/
theorem hurwitzClassNumber_eq_neg_generalizedBernoulli_one_of_fund {D₀ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) [NeZero (-(D₀ : ℤ)).natAbs] :
    TauCeti.hurwitzClassNumber D₀ =
      -(TauCeti.kroneckerChar ℚ (-(D₀ : ℤ)) (isFundamentalDiscr_neg_mod_four hfund)
          hfund.ne_zero).generalizedBernoulli 1 := by
  have hD₀_ne : D₀ ≠ 0 := nat_ne_zero_of_neg_fund hfund
  have hD₀_pos : 0 < D₀ := Nat.pos_of_ne_zero hD₀_ne
  have hneg : (-(D₀ : ℤ)) < 0 := by omega
  have hmod := isFundamentalDiscr_neg_mod_four hfund
  have : NeZero D₀ := ⟨hD₀_ne⟩
  have : Fact (∀ r : ℚ, r ^ 2 ≠ ((-D₀ : ℤ) : ℚ) + 0 * r) :=
    ⟨fun r _ ↦ by
      have : ((-D₀ : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hneg
      nlinarith [sq_nonneg r]⟩
  let K := QuadraticAlgebra ℚ ((-D₀ : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ 0
  have : Fact (¬ IsSquare (-(D₀ : ℤ))) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
  have hdiscr : NumberField.discr K = -(D₀ : ℤ) := by
    rw [TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart
      (-(D₀ : ℤ)) hfund.emod_four_eq_zero_or_one, hfund.fundamentalDiscrPart_eq]
  have : NumberField.IsTotallyComplex K :=
    (QuadraticAlgebra.isTotallyComplex_iff (a := ((-D₀ : ℤ) : ℚ))).mpr (Int.cast_lt_zero.mpr hneg)
  have hH_single :
      TauCeti.hurwitzClassNumber D₀ =
        2 * (NumberField.classNumber K : ℚ) /
          (if D₀ = 3 then 6 else if D₀ = 4 then 4 else 2 : ℚ) := by
    rw [TauCeti.hurwitzClassNumber_eq_sum_card_primitiveReducedForms hD₀_ne,
      Finset.sum_eq_single 1]
    · rw [one_pow, Nat.div_one,
        ← TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms D₀ hfund]
    · intro g hg hg1
      rw [fundamentalDiscr_only_one_primitive_divisor hfund (Finset.mem_filter.mp hg).2 hg1]
      simp
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hD₀_ne, by simp⟩) hnot
  have hcard_u : (Nat.card (𝓞 K)ˣ : ℚ) = if D₀ = 3 then 6 else if D₀ = 4 then 4 else 2 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, hdiscr]
    by_cases h3 : D₀ = 3
    · subst h3; norm_num
    · by_cases h4 : D₀ = 4
      · subst h4; norm_num
      · have h3' : (-(D₀ : ℤ)) ≠ -3 := by omega
        have h4' : (-(D₀ : ℤ)) ≠ -4 := by omega
        simp [h3, h4, h3', h4']
  have hcnf := NumberField.classNumber_eq_neg_card_units_mul_generalizedBernoulli_one hK
  have hB_eq :
      DirichletCharacter.generalizedBernoulli
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
            (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ))
          1 =
        ((TauCeti.kroneckerChar ℚ (-(D₀ : ℤ)) hmod hfund.ne_zero).generalizedBernoulli 1 : ℂ) := by
    have hmap := DirichletCharacter.map_generalizedBernoulli
      (TauCeti.kroneckerChar ℚ (-(D₀ : ℤ)) hmod hfund.ne_zero) (Algebra.ofId ℚ ℂ) 1
    simp only [eq_ratCast] at hmap
    rw [hmap]
    have hN : (NumberField.discr K).natAbs = (-(D₀ : ℤ)).natAbs := by rw [hdiscr]
    generalize hχ₁ : (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ) = χ₁
    generalize hχ₂ : (TauCeti.kroneckerChar ℚ (-(D₀ : ℤ)) hmod hfund.ne_zero).ringHomComp
      (Algebra.ofId ℚ ℂ : ℚ →+* ℂ) = χ₂
    have heq_val : ∀ a : ℕ, χ₁ (a : ZMod _) = χ₂ (a : ZMod _) := fun a ↦ by
      rw [← hχ₁, ← hχ₂, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply,
        show (a : ZMod (NumberField.discr K).natAbs) = ((a : ℤ) : ZMod _) by simp,
        TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast, hdiscr,
        TauCeti.kroneckerChar_natCast]
      simp
    rw [DirichletCharacter.generalizedBernoulli_def, DirichletCharacter.generalizedBernoulli_def,
      zmod_sum_eq_sum_range, zmod_sum_eq_sum_range]
    refine congrArg₂ (· * ·) (by rw [hN]) (Finset.sum_congr (by rw [hN]) fun a ha ↦ ?_)
    have ha_lt : a < (-(D₀ : ℤ)).natAbs := Finset.mem_range.mp ha
    have ha1 : ((a : ZMod (NumberField.discr K).natAbs) = 0) ↔ a = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨fun hd ↦ Nat.eq_zero_of_dvd_of_lt hd (by omega), fun h ↦ by simp [h]⟩
    have ha2 : ((a : ZMod (-(D₀ : ℤ)).natAbs) = 0) ↔ a = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨fun hd ↦ Nat.eq_zero_of_dvd_of_lt hd ha_lt, fun h ↦ by simp [h]⟩
    have hv1 : (a : ZMod (NumberField.discr K).natAbs).val = a :=
      ZMod.val_natCast_of_lt (by omega)
    have hv2 : (a : ZMod (-(D₀ : ℤ)).natAbs).val = a := ZMod.val_natCast_of_lt ha_lt
    rw [heq_val a, hv1, hv2]
    by_cases h0 : a = 0
    · rw [ite_eq_left (ha1.mpr h0), ite_eq_left (ha2.mpr h0), hN]
    · rw [ite_eq_right (mt ha1.mp h0), ite_eq_right (mt ha2.mp h0), hN]
  rw [hB_eq] at hcnf
  have hu_ne : (if D₀ = 3 then (6 : ℚ) else if D₀ = 4 then 4 else 2) ≠ 0 := by
    split_ifs <;> norm_num
  have hcard_c : (Nat.card (𝓞 K)ˣ : ℂ) =
      ((if D₀ = 3 then (6 : ℚ) else if D₀ = 4 then 4 else 2 : ℚ) : ℂ) := by
    exact_mod_cast hcard_u
  rw [hcard_c] at hcnf
  apply Rat.cast_injective (α := ℂ)
  have hH_c : (TauCeti.hurwitzClassNumber D₀ : ℂ) =
      2 * (NumberField.classNumber K : ℂ) /
        ((if D₀ = 3 then (6 : ℚ) else if D₀ = 4 then 4 else 2 : ℚ) : ℂ) := by
    rw [hH_single]; push_cast; rfl
  have hu_c : ((if D₀ = 3 then (6 : ℚ) else if D₀ = 4 then 4 else 2 : ℚ) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr hu_ne
  rw [hH_c, hcnf, Rat.cast_neg]
  field_simp [hu_c]

/-- Bridge identifying `TauCeti.hurwitzClassNumber D₀` with `algQuadTwistLValue` at `ψ = 1, r = 1`
in any characteristic-zero field `K` extending a ring `O` where `D₀` is invertible. -/
theorem map_algQuadTwistLValue_one_trivial_eq_hurwitzClassNumber {O K : Type*} [CommRing O]
    [Field K] [CharZero K] [NeZero (2 : O)] (ι : O →+* K) (hι : Function.Injective ι) {D₀ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ)))
    (hf : IsUnit (algebraMap ℤ O (1 * (-(D₀ : ℤ)).natAbs))) :
    ι (algQuadTwistLValue hf (1 : DirichletCharacter O 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) =
      (TauCeti.hurwitzClassNumber D₀ : K) := by
  have hD₀_ne : D₀ ≠ 0 := nat_ne_zero_of_neg_fund hfund
  have hD₀_neg : (-(D₀ : ℤ)) < 0 := by omega
  have : NeZero (1 * (-(D₀ : ℤ)).natAbs) := ⟨by simp [hD₀_ne]⟩
  have : NeZero (-(D₀ : ℤ)).natAbs := ⟨by simp [hD₀_ne]⟩
  have hχ : quadTwistChar (1 : DirichletCharacter O 1) (isFundamentalDiscr_neg_mod_four hfund)
      hfund.ne_zero ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp) (isFundamentalDiscr_neg_mod_four hfund) hD₀_neg
  rw [map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div ι hι
    (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero hf hχ le_rfl, Nat.cast_one, div_one,
    hurwitzClassNumber_eq_neg_generalizedBernoulli_one_of_fund hfund, Rat.cast_neg]
  congr 1
  have hmap := DirichletCharacter.map_generalizedBernoulli
    (TauCeti.kroneckerChar ℚ (-(D₀ : ℤ)) (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero)
    (Algebra.ofId ℚ K) 1
  simp only [eq_ratCast] at hmap
  rw [hmap]
  have h1 : (1 : DirichletCharacter O 1).ringHomComp ι = (1 : DirichletCharacter K 1) := by
    ext x; simp [Subsingleton.elim x 1]
  rw [h1]
  have hN : 1 * (-(D₀ : ℤ)).natAbs = (-(D₀ : ℤ)).natAbs := one_mul _
  rw [DirichletCharacter.generalizedBernoulli_def, DirichletCharacter.generalizedBernoulli_def,
    zmod_sum_eq_sum_range, zmod_sum_eq_sum_range]
  refine congrArg₂ (· * ·) (by rw [hN]) (Finset.sum_congr (by rw [hN]) fun a ha ↦ ?_)
  have ha_lt : a < (-(D₀ : ℤ)).natAbs := Finset.mem_range.mp ha
  have hval :
      quadTwistChar (1 : DirichletCharacter K 1) (isFundamentalDiscr_neg_mod_four hfund)
        hfund.ne_zero (a : ZMod (1 * (-(D₀ : ℤ)).natAbs)) =
      ((TauCeti.kroneckerChar ℚ (-(D₀ : ℤ)) (isFundamentalDiscr_neg_mod_four hfund)
        hfund.ne_zero).ringHomComp (Algebra.ofId ℚ K : ℚ →+* K))
          (a : ZMod (-(D₀ : ℤ)).natAbs) := by
    rw [quadTwistChar_natCast, MulChar.ringHomComp_apply, TauCeti.kroneckerChar_natCast,
      Subsingleton.elim (a : ZMod 1) 1, map_one, one_mul, map_intCast]
  have hv1 : (a : ZMod (1 * (-(D₀ : ℤ)).natAbs)).val = a := ZMod.val_natCast_of_lt (by omega)
  have hv2 : (a : ZMod (-(D₀ : ℤ)).natAbs).val = a := ZMod.val_natCast_of_lt ha_lt
  have h01 : ((a : ZMod (1 * (-(D₀ : ℤ)).natAbs)) = 0) ↔ a = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd ↦ Nat.eq_zero_of_dvd_of_lt hd (by omega), fun h ↦ by simp [h]⟩
  have h02 : ((a : ZMod (-(D₀ : ℤ)).natAbs) = 0) ↔ a = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd ↦ Nat.eq_zero_of_dvd_of_lt hd ha_lt, fun h ↦ by simp [h]⟩
  rw [hval, hv1, hv2]
  by_cases h0 : a = 0
  · simp [h01.mpr h0, h02.mpr h0]
  · simp [mt h01.mp h0, mt h02.mp h0]

/-- **Hurwitz--Zagier integral prime-square scaling**: for every negative fundamental discriminant
`-D₀ < 0` and every `F ≠ 0`, `H(F ^ 2 * D₀)` is an **integer** multiple of `H(D₀)`. -/
theorem hurwitzClassNumber_sq_mul_eq_int_mul_of_fund {D₀ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) :
    ∀ F : ℕ, F ≠ 0 →
      ∃ c : ℤ, TauCeti.hurwitzClassNumber (F ^ 2 * D₀) =
        (c : ℚ) * TauCeti.hurwitzClassNumber D₀ := by
  have hD₀_ne : D₀ ≠ 0 := nat_ne_zero_of_neg_fund hfund
  have hD₀_mod : D₀ % 4 = 0 ∨ D₀ % 4 = 3 := by
    have := hfund.emod_four_eq_zero_or_one; omega
  intro F hF
  induction hcard : F.primeFactors.card generalizing F with
  | zero =>
    have hF1 : F = 1 := by
      have hemp : F.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      rw [Nat.primeFactors_eq_empty] at hemp
      exact hemp.resolve_left hF
    subst hF1
    exact ⟨1, by simp⟩
  | succ m ih =>
    have hne : F.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    set k : ℕ := F.factorization p
    have hpk_dvd : p ^ k ∣ F := Nat.ordProj_dvd F p
    set G : ℕ := F / p ^ k
    have hF_eq : F = p ^ k * G := (Nat.mul_div_cancel' hpk_dvd).symm
    have hG_ne : G ≠ 0 := fun h0 ↦ hF (by rw [hF_eq, h0, mul_zero])
    have hp_ndvd_G : ¬ p ∣ G := Nat.not_dvd_ordCompl hp hF
    have hG_pf : G.primeFactors = F.primeFactors.erase p := by
      ext q
      rw [Finset.mem_erase, Nat.mem_primeFactors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqG, _⟩
        exact ⟨fun hqp ↦ hp_ndvd_G (hqp ▸ hqG), hq,
          dvd_trans hqG (by rw [hF_eq]; exact dvd_mul_left G _), hF⟩
      · rintro ⟨hqp, hq, hqF, _⟩
        rw [hF_eq] at hqF
        rcases hq.dvd_mul.mp hqF with hqpk | hqG
        · exact absurd (Nat.prime_dvd_prime_iff_eq hq hp |>.mp (hq.dvd_of_dvd_pow hqpk)) hqp
        · exact ⟨hq, hqG, hG_ne⟩
    have hG_card : G.primeFactors.card = m := by
      rw [hG_pf, Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
    obtain ⟨cG, hcG⟩ := ih G hG_ne hG_card
    have hGD₀_ne : G ^ 2 * D₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hG_ne) hD₀_ne
    have hGD₀_mod : (G ^ 2 * D₀) % 4 = 0 ∨ (G ^ 2 * D₀) % 4 = 3 := by
      rcases Nat.mod_two_eq_zero_or_one G with h2 | h2
      · left
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h2
        rw [ht, show (2 * t) ^ 2 * D₀ = 4 * (t ^ 2 * D₀) by ring]; omega
      · have hsq : G ^ 2 % 4 = 1 := by
          rw [show G = 2 * (G / 2) + 1 by omega]; ring_nf; omega
        rcases hD₀_mod with h0 | h3 <;> [left; right] <;> rw [Nat.mul_mod, hsq] <;> omega
    have hmax : ∀ d : ℕ, d ^ 2 ∣ G ^ 2 * D₀ →
        ((G ^ 2 * D₀) / d ^ 2) % 4 = 0 ∨ ((G ^ 2 * D₀) / d ^ 2) % 4 = 3 → ¬ p ∣ d := by
      intro d hd hq hpd
      set n := (G ^ 2 * D₀) / d ^ 2
      have hmul : G ^ 2 * D₀ = d ^ 2 * n := (Nat.mul_div_cancel' hd).symm
      have hn_ne : n ≠ 0 := fun h0 ↦ hGD₀_ne (by rw [hmul, h0, mul_zero])
      have hn_quad : (-(n : ℤ)).IsQuadraticDiscr := by rw [Int.isQuadraticDiscr_iff]; omega
      have h1 : -((G ^ 2 * D₀ : ℕ) : ℤ) = (d : ℤ) ^ 2 * -(n : ℤ) := by
        rw [hmul, Nat.cast_mul, Nat.cast_pow]; ring
      have hfull : -((G ^ 2 * D₀ : ℕ) : ℤ) =
          ((d * (-(n : ℤ)).conductorPart : ℕ) : ℤ) ^ 2 * (-(n : ℤ)).fundamentalDiscrPart := by
        calc
          -((G ^ 2 * D₀ : ℕ) : ℤ) = (d : ℤ) ^ 2 * -(n : ℤ) := h1
          _ = (d : ℤ) ^ 2 * (((-(n : ℤ)).conductorPart : ℤ) ^ 2 *
                (-(n : ℤ)).fundamentalDiscrPart) := by
              congr 1
              exact Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hn_quad (by omega)
          _ = ((d * (-(n : ℤ)).conductorPart : ℕ) : ℤ) ^ 2 *
                (-(n : ℤ)).fundamentalDiscrPart := by
              simp only [Nat.cast_mul]; ring
      have hG_eq : -((G ^ 2 * D₀ : ℕ) : ℤ) = (G : ℤ) ^ 2 * (-(D₀ : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_pow]; ring
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_pow (by decide)] at hd; exact hGD₀_ne (zero_dvd_iff.mp hd)
      have hc1 := (Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq hfund
        (Nat.pos_of_ne_zero hG_ne) hG_eq).2
      have hc2 := (Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq
        (Int.isFundamentalDiscr_fundamentalDiscrPart (D := -(n : ℤ)) (by omega))
        (Nat.mul_pos hd_pos (Int.conductorPart_pos hn_quad (by omega))) hfull).2
      have hdG : d ∣ G := ⟨(-(n : ℤ)).conductorPart, (hc2.trans hc1.symm).symm⟩
      exact hp_ndvd_G (dvd_trans hpd hdG)
    have hscale := QuaternionEichler.hurwitzClassNumber_prime_pow_mul hGD₀_ne hGD₀_mod hp hmax k
    have hFsq : F ^ 2 * D₀ = p ^ (2 * k) * (G ^ 2 * D₀) := by rw [hF_eq]; ring
    let geom : ℤ := ∑ j ∈ Finset.range k, (p : ℤ) ^ j
    have hgeom : ((p : ℚ) - 1) * (geom : ℚ) = (p : ℚ) ^ k - 1 := by
      have h := geom_sum_mul (p : ℚ) k
      simp only [geom, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
      linear_combination h
    let fac : ℤ := 1 + ((p : ℤ) - TauCeti.kroneckerSym (-((G ^ 2 * D₀ : ℕ) : ℤ)) p) * geom
    have hfac_eq :
        ((p : ℚ) - 1) * (fac : ℚ) =
          ((p : ℚ) - 1) +
            ((p : ℚ) - (TauCeti.kroneckerSym (-((G ^ 2 * D₀ : ℕ) : ℤ)) p : ℚ)) *
              ((p : ℚ) ^ k - 1) := by
      simp only [fac, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      linear_combination
        ((p : ℚ) - (TauCeti.kroneckerSym (-((G ^ 2 * D₀ : ℕ) : ℤ)) p : ℚ)) * hgeom
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    have hstep : TauCeti.hurwitzClassNumber (F ^ 2 * D₀) =
        (fac : ℚ) * TauCeti.hurwitzClassNumber (G ^ 2 * D₀) := by
      apply mul_left_cancel₀ hp1_ne
      rw [hFsq, hscale, ← hfac_eq]
      ring
    refine ⟨fac * cG, ?_⟩
    rw [hstep, hcG, Int.cast_mul]
    ring

/-- Explicit closed forms of the second-kind Dickson polynomials `dickson 2 a w` at
`w = 2, 4, 6, 8` appearing in the level-one Eichler--Selberg trace formula for weights
`k = 4, 6, 8, 10`. -/
theorem dickson_two_eval_low {R : Type*} [CommRing R] (a t : R) :
    (Polynomial.dickson 2 a 2).eval t = t ^ 2 - a ∧
    (Polynomial.dickson 2 a 4).eval t = t ^ 4 - 3 * a * t ^ 2 + a ^ 2 ∧
    (Polynomial.dickson 2 a 6).eval t = t ^ 6 - 5 * a * t ^ 4 + 6 * a ^ 2 * t ^ 2 - a ^ 3 ∧
    (Polynomial.dickson 2 a 8).eval t =
      t ^ 8 - 7 * a * t ^ 6 + 15 * a ^ 2 * t ^ 4 - 10 * a ^ 3 * t ^ 2 + a ^ 4 := by
  have h0 : (Polynomial.dickson 2 a 0).eval t = 1 := by
    rw [Polynomial.dickson_zero]; norm_num
  have h1 : (Polynomial.dickson 2 a 1).eval t = t := by simp [Polynomial.dickson_one]
  have hstep : ∀ n : ℕ,
      (Polynomial.dickson 2 a (n + 2)).eval t =
        t * (Polynomial.dickson 2 a (n + 1)).eval t - a * (Polynomial.dickson 2 a n).eval t := by
    intro n
    rw [Polynomial.dickson_add_two]
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have h2 : (Polynomial.dickson 2 a 2).eval t = t ^ 2 - a := by rw [hstep 0, h1, h0]; ring
  have h3 : (Polynomial.dickson 2 a 3).eval t = t ^ 3 - 2 * a * t := by rw [hstep 1, h2, h1]; ring
  have h4 : (Polynomial.dickson 2 a 4).eval t = t ^ 4 - 3 * a * t ^ 2 + a ^ 2 := by
    rw [hstep 2, h3, h2]; ring
  have h5 : (Polynomial.dickson 2 a 5).eval t = t ^ 5 - 4 * a * t ^ 3 + 3 * a ^ 2 * t := by
    rw [hstep 3, h4, h3]; ring
  have h6 : (Polynomial.dickson 2 a 6).eval t =
      t ^ 6 - 5 * a * t ^ 4 + 6 * a ^ 2 * t ^ 2 - a ^ 3 := by rw [hstep 4, h5, h4]; ring
  have h7 : (Polynomial.dickson 2 a 7).eval t =
      t ^ 7 - 6 * a * t ^ 5 + 10 * a ^ 2 * t ^ 3 - 4 * a ^ 3 * t := by rw [hstep 5, h6, h5]; ring
  have h8 : (Polynomial.dickson 2 a 8).eval t =
      t ^ 8 - 7 * a * t ^ 6 + 15 * a ^ 2 * t ^ 4 - 10 * a ^ 3 * t ^ 2 + a ^ 4 := by
    rw [hstep 6, h7, h6]; ring
  exact ⟨h2, h4, h6, h8⟩

/-- **Level-one prime Eichler--Selberg trace sum in weights `k < 12`**: for every prime `q` and
every even `w ∈ {2, 4, 6, 8}` (`k = w + 2 < 12`), the cusp space `S_k(SL₂(ℤ))` is zero, giving
`∑_{t² < 4 q} H(4 q - t²) * P_{w+2}(t, q) = -2` in `ℚ`. -/
theorem eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve {q w : ℕ} (hq : q.Prime) (hw : Even w)
    (hw₀ : w ≠ 0) (hwlt : w < 10) :
    ∑ t ∈ (Finset.Icc (-4 * (q : ℤ)) (4 * q)).filter (fun t ↦ t ^ 2 < 4 * (q : ℤ)),
        TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
          (Polynomial.dickson 2 (q : ℚ) w).eval (t : ℚ) = -2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Subsingleton (CuspForm 𝒮ℒ ((w : ℤ) + 2)) :=
    TauCeti.subsingleton_cuspForm_levelOne (Or.inr (by omega))
  have htr0 : LinearMap.trace ℂ _ (TauCeti.heckeTCuspLevelOne ((w : ℤ) + 2) q) = 0 := by
    have hf0 : TauCeti.heckeTCuspLevelOne ((w : ℤ) + 2) q = 0 := Subsingleton.elim _ _
    rw [hf0, map_zero]
  have hes := TauCeti.trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min
    (k := (w : ℤ) + 2) (w := w) rfl hw hw₀ q
  rw [htr0] at hes
  have hdiv : q.divisorsAntidiagonal = {(1, q), (q, 1)} := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, _⟩
      rcases hq.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with ha1 | haq
      · left; subst ha1; exact ⟨rfl, by simpa using hab⟩
      · right; refine ⟨haq, ?_⟩; rw [haq] at hab; nlinarith [hq.pos]
    · rintro (⟨rfl, rfl⟩ | ⟨haq, rfl⟩)
      · exact ⟨one_mul _, hq.ne_zero⟩
      · rw [haq]; exact ⟨mul_one _, hq.ne_zero⟩
  have hpair_ne : (1, q) ≠ (q, 1) := fun h ↦ hq.ne_one (Prod.mk.inj h).1.symm
  have hmin : (∑ p ∈ q.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ (w + 1)) = 2 := by
    rw [hdiv, Finset.sum_pair hpair_ne, min_eq_left hq.one_le, min_eq_right hq.one_le]
    norm_num
  have hfilt :
      (Finset.Icc (-4 * (q : ℤ)) (4 * q)).filter (fun t ↦ t ^ 2 ≤ 4 * (q : ℤ)) =
        (Finset.Icc (-4 * (q : ℤ)) (4 * q)).filter (fun t ↦ t ^ 2 < 4 * (q : ℤ)) := by
    ext t
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
    have h2t : (2 : ℤ) ∣ t := by
      have hsq := Int.sq_emod_four t
      rcases Int.emod_two_eq_zero_or_one t with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · have : t ^ 2 % 4 = 1 := by
          rw [show t = 2 * (t / 2) + 1 by omega]; ring_nf; omega
        omega
    obtain ⟨s, rfl⟩ := h2t
    have hqs : (q : ℤ) = s ^ 2 := by linarith
    have hqsq : q = s.natAbs ^ 2 := by
      exact_mod_cast (by rw [Int.natAbs_sq]; exact hqs : (q : ℤ) = (s.natAbs : ℤ) ^ 2)
    exact hq.not_isSquare ⟨s.natAbs, by rw [hqsq, sq]⟩
  rw [hmin, hfilt] at hes
  have hsum_c :
      (∑ t ∈ (Finset.Icc (-4 * (q : ℤ)) (4 * q)).filter (fun t ↦ t ^ 2 < 4 * (q : ℤ)),
          (TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat : ℂ) *
            (Polynomial.dickson 2 (q : ℂ) w).eval (t : ℂ)) = -2 := by
    linear_combination 2 * hes
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_sum]
  convert hsum_c using 2 with t _
  · rw [Rat.cast_mul]
    congr 1
    have hmap : (Polynomial.dickson 2 (q : ℚ) w).map (Rat.castHom ℂ) =
        Polynomial.dickson 2 (q : ℂ) w := by
      rw [Polynomial.map_dickson]; simp
    rw [← Rat.coe_castHom, ← Polynomial.eval_map_apply (Rat.castHom ℂ), hmap]
    simp
  · norm_num

end HurwitzAndEichlerSelberg

/-! ### 2. Dirichlet--CRT Prime Generators and Odd-Prime $s = 0$ Infinitude -/

section PrimeGeneratorsAndOddInfinitude

private lemma exists_nat_coprime_jacobiSym_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, Nat.Coprime a p ∧ jacobiSym (a : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne2 : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hne2
  have hu0 : u ≠ 0 := fun h0 ↦ hu (by rw [h0]; exact ⟨0, by simp⟩)
  refine ⟨u.val, ?_, ?_⟩
  · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hu0 <| by
      rw [← ZMod.natCast_zmod_val u, ZMod.natCast_eq_zero_iff]; exact hd).symm
  · rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]
    exact hu

private lemma crt_exists_odd_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∃ a : ℕ, Nat.Coprime a (8 * ∏ p ∈ S, p) ∧ a ≡ 7 [MOD 8] ∧
      ∀ p ∈ S, jacobiSym (a : ℤ) p = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨7, by decide, rfl, fun p hp ↦ by simp at hp⟩
  | insert p S hpS ih =>
    have hp : p.Prime := (hS p (Finset.mem_insert_self p S)).1
    have hp2 : p ≠ 2 := (hS p (Finset.mem_insert_self p S)).2
    have hS' : ∀ r ∈ S, r.Prime ∧ r ≠ 2 := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨a₁, hcop₁, hmod8, hleg₁⟩ := ih hS'
    obtain ⟨a₂, hcop₂, hleg₂⟩ := exists_nat_coprime_jacobiSym_neg_one hp hp2
    have hcop_mod : Nat.Coprime (8 * ∏ r ∈ S, r) p := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp2 <| by
          have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd)
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this).symm
      · refine Nat.Coprime.prod_left fun r hr ↦ ?_
        have hrp := (hS' r hr).1
        exact (Nat.coprime_primes hrp hp).mpr (fun h ↦ hpS (h ▸ hr))
    let cr := Nat.chineseRemainder hcop_mod a₁ a₂
    refine ⟨cr.1, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert hpS, show 8 * (p * ∏ r ∈ S, r) = (8 * ∏ r ∈ S, r) * p by ring]
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, cr.2.1.gcd_eq]; exact hcop₁
      · rw [Nat.Coprime, cr.2.2.gcd_eq]; exact hcop₂
    · exact (cr.2.1.of_dvd (dvd_mul_right 8 _)).trans hmod8
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · have hmodr : (cr.1 : ℤ) % (r : ℤ) = (a₂ : ℤ) % (r : ℤ) := by
          exact_mod_cast cr.2.2
        rw [jacobiSym.mod_left, hmodr, ← jacobiSym.mod_left]
        exact hleg₂
      · have hmodr : cr.1 ≡ a₁ [MOD r] :=
          cr.2.1.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hrS) 8)
        have hmodrZ : (cr.1 : ℤ) % (r : ℤ) = (a₁ : ℤ) % (r : ℤ) := by exact_mod_cast hmodr
        rw [jacobiSym.mod_left, hmodrZ, ← jacobiSym.mod_left]
        exact hleg₁ r hrS

/-- **Dirichlet--CRT prime generator**: for any finite set `S` of odd primes, there exists a prime
`q` satisfying `q ≡ 7 [MOD 8]` and `jacobiSym (q : ℤ) p = -1` for every `p ∈ S`. -/
theorem exists_prime_mod_eight_and_all_nonresidue (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ≡ 7 [MOD 8] ∧ ∀ p ∈ S, jacobiSym (q : ℤ) p = -1 := by
  obtain ⟨a, hcop, hmod8, hleg⟩ := crt_exists_odd_primes S hS
  set M := 8 * ∏ p ∈ S, p
  have hM0 : M ≠ 0 := mul_ne_zero (by decide)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).1.ne_zero)
  obtain ⟨q, -, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hM0 hcop
  refine ⟨q, hq_prime, (hq_mod.of_dvd (dvd_mul_right 8 _)).trans hmod8, fun p hp ↦ ?_⟩
  have hmodp : q ≡ a [MOD p] :=
    hq_mod.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 8)
  have hmodpZ : (q : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by exact_mod_cast hmodp
  rw [jacobiSym.mod_left, hmodpZ, ← jacobiSym.mod_left]
  exact hleg p hp

/-- Variant of `exists_prime_mod_eight_and_all_nonresidue` additionally prescribing a residue
`q ≡ a₀ [MOD p₀]` at one distinguished odd prime `p₀ ∉ S`. -/
theorem exists_prime_mod_eight_and_prescribed_and_nonresidue {p₀ a₀ : ℕ} (hp₀ : p₀.Prime)
    (hp₀2 : p₀ ≠ 2) (ha₀ : Nat.Coprime a₀ p₀) (S : Finset ℕ) (hp₀S : p₀ ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ≡ 7 [MOD 8] ∧ q ≡ a₀ [MOD p₀] ∧
      ∀ p ∈ S, jacobiSym (q : ℤ) p = -1 := by
  obtain ⟨a₁, hcop₁, hmod8, hleg₁⟩ := crt_exists_odd_primes S hS
  have hcop_mod : Nat.Coprime (8 * ∏ p ∈ S, p) p₀ := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hp₀.coprime_iff_not_dvd.mpr fun hd ↦ hp₀2 <| by
        have : p₀ ∣ 2 := hp₀.dvd_of_dvd_pow (show p₀ ∣ 2 ^ 3 from hd)
        exact (Nat.prime_dvd_prime_iff_eq hp₀ Nat.prime_two).mp this).symm
    · refine Nat.Coprime.prod_left fun p hp ↦
        (Nat.coprime_primes (hS p hp).1 hp₀).mpr fun h ↦ hp₀S (h ▸ hp)
  let cr := Nat.chineseRemainder hcop_mod a₁ a₀
  set M := (8 * ∏ p ∈ S, p) * p₀
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).1.ne_zero)) hp₀.ne_zero
  have hcop_cr : Nat.Coprime cr.1 M := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, cr.2.1.gcd_eq]; exact hcop₁
    · rw [Nat.Coprime, cr.2.2.gcd_eq]; exact ha₀
  obtain ⟨q, -, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hM0 hcop_cr
  have hq_left : q ≡ a₁ [MOD 8 * ∏ p ∈ S, p] :=
    (hq_mod.of_dvd (dvd_mul_right _ p₀)).trans cr.2.1
  have hq_right : q ≡ a₀ [MOD p₀] := (hq_mod.of_dvd (dvd_mul_left p₀ _)).trans cr.2.2
  refine ⟨q, hq_prime, (hq_left.of_dvd (dvd_mul_right 8 _)).trans hmod8, hq_right, fun p hp ↦ ?_⟩
  have hmodp : q ≡ a₁ [MOD p] :=
    hq_left.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 8)
  have hmodpZ : (q : ℤ) % (p : ℤ) = (a₁ : ℤ) % (p : ℤ) := by exact_mod_cast hmodp
  rw [jacobiSym.mod_left, hmodpZ, ← jacobiSym.mod_left]
  exact hleg₁ p hp

/-- Every negative fundamental discriminant `-D₀ < 0` with `D₀ ∉ {4, 8}` has an odd prime factor. -/
theorem fundamental_neg_has_odd_prime_factor {D₀ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) (h4 : D₀ ≠ 4) (h8 : D₀ ≠ 8) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ D₀ := by
  have hD₀_ne : D₀ ≠ 0 := nat_ne_zero_of_neg_fund hfund
  by_contra hnone
  push Not at hnone
  set k := D₀.primeFactorsList.length
  have hpow2 : D₀ = 2 ^ k := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd hD₀_ne fun {p} hp hpd ↦ ?_
    by_contra hp2
    exact hnone p hp hp2 hpd
  have h16 : ¬ (16 : ℤ) ∣ -(D₀ : ℤ) := hfund.not_sixteen_dvd
  have h16n : ¬ 16 ∣ D₀ := fun hd ↦ h16 (by obtain ⟨k', hk⟩ := hd; exact ⟨-k', by omega⟩)
  have hexp : k < 4 := by
    by_contra hge
    have h24 : 2 ^ 4 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rw [← hpow2] at h24
    exact h16n h24
  have hmod4 := hfund.emod_four_eq_zero_or_one
  interval_cases k <;> simp_all

/-- Fundamental-conductor decomposition and congruence properties of `4 q - t²` for `q ≡ 7 [MOD 8]`
and `t² < 4 q`. -/
theorem four_mul_prime_sub_sq_props {q : ℕ} (hq8 : q ≡ 7 [MOD 8]) {t : ℤ}
    (ht : t ^ 2 < 4 * (q : ℤ)) :
    let n : ℕ := (4 * (q : ℤ) - t ^ 2).toNat
    let D₀ : ℕ := (-(n : ℤ)).fundamentalDiscrPart.natAbs
    let F : ℕ := (-(n : ℤ)).conductorPart
    Int.IsFundamentalDiscr (-(D₀ : ℤ)) ∧ n = F ^ 2 * D₀ ∧ F ≠ 0 ∧ D₀ ≠ 4 ∧ D₀ ≠ 8 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym (q : ℤ) p = -1 → ¬ p ∣ n ∧ ¬ p ∣ D₀) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n →
        TauCeti.kroneckerSym (-(D₀ : ℤ)) p = jacobiSym (t ^ 2 - 4 * (q : ℤ)) p) := by
  intro n D₀ F
  have hn_pos : 0 < n := by omega
  have hn_cast : (n : ℤ) = 4 * (q : ℤ) - t ^ 2 := Int.toNat_of_nonneg (by omega)
  have hnq : (-(n : ℤ)).IsQuadraticDiscr := by
    rw [Int.isQuadraticDiscr_iff, hn_cast, neg_sub]
    have hsq := Int.sq_emod_four t
    omega
  have hE_fund : (-(n : ℤ)).fundamentalDiscrPart.IsFundamentalDiscr :=
    Int.isFundamentalDiscr_fundamentalDiscrPart (by omega)
  have hF_pos : 0 < F := Int.conductorPart_pos hnq (by omega)
  have hdecomp : -(n : ℤ) = (F : ℤ) ^ 2 * (-(n : ℤ)).fundamentalDiscrPart :=
    Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hnq (by omega)
  have hE_neg : (-(n : ℤ)).fundamentalDiscrPart < 0 := by
    by_contra hge
    have : (0 : ℤ) ≤ (F : ℤ) ^ 2 * (-(n : ℤ)).fundamentalDiscrPart :=
      mul_nonneg (sq_nonneg _) (by omega)
    rw [← hdecomp] at this; omega
  have hE_eq : (-(n : ℤ)).fundamentalDiscrPart = -(D₀ : ℤ) := by dsimp [D₀]; omega
  have hD₀_fund : Int.IsFundamentalDiscr (-(D₀ : ℤ)) := hE_eq ▸ hE_fund
  have hn_eq : n = F ^ 2 * D₀ := by
    have : (n : ℤ) = ((F ^ 2 * D₀ : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow]
      rw [hE_eq] at hdecomp
      linarith
    exact Int.ofNat.inj this
  have h2_of_4sq : ∀ (x : ℤ), (4 : ℤ) ∣ x ^ 2 → (2 : ℤ) ∣ x := fun x h4x ↦ by
    rcases Int.emod_two_eq_zero_or_one x with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · have : x ^ 2 % 4 = 1 := by
        rw [show x = 2 * (x / 2) + 1 by omega]; ring_nf; omega
      obtain ⟨k, hk⟩ := h4x
      omega
  have hD₀_ne4 : D₀ ≠ 4 := by
    intro h4
    have hn4 : (n : ℤ) = 4 * (F : ℤ) ^ 2 := by
      exact_mod_cast (by rw [hn_eq, h4]; ring : n = 4 * F ^ 2)
    have h4n : (4 : ℤ) ∣ t ^ 2 := ⟨(q : ℤ) - (F : ℤ) ^ 2, by linarith⟩
    obtain ⟨s, rfl⟩ := h2_of_4sq t h4n
    have hq_sum : (q : ℤ) = s ^ 2 + (F : ℤ) ^ 2 := by linarith
    have hs4 := Int.sq_emod_four s
    have hF4 := Int.sq_emod_four (F : ℤ)
    have hq4 : (q : ℤ) % 4 = 3 := by have : q % 8 = 7 := hq8; omega
    omega
  have hD₀_ne8 : D₀ ≠ 8 := by
    intro h8
    have hn8 : (n : ℤ) = 8 * (F : ℤ) ^ 2 := by
      exact_mod_cast (by rw [hn_eq, h8]; ring : n = 8 * F ^ 2)
    have h4n : (4 : ℤ) ∣ t ^ 2 := ⟨(q : ℤ) - 2 * (F : ℤ) ^ 2, by linarith⟩
    obtain ⟨s, rfl⟩ := h2_of_4sq t h4n
    have hq_sum : (q : ℤ) = s ^ 2 + 2 * (F : ℤ) ^ 2 := by linarith
    have hsq8 : ∀ y : ℤ, y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := fun y ↦ by
      have h : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
          y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
      rcases h with h | h | h | h | h | h | h | h <;>
        [left; (right; left); (right; right); (right; left);
         left; (right; left); (right; right); (right; left)] <;>
        (rw [sq, Int.mul_emod, h]; decide)
    have hs8 := hsq8 s
    have hF8 := hsq8 (F : ℤ)
    have hq8' : (q : ℤ) % 8 = 7 := by have : q % 8 = 7 := hq8; omega
    omega
  have hndvd : ∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym (q : ℤ) p = -1 → ¬ p ∣ n ∧ ¬ p ∣ D₀ := by
    intro p hp hp2 hleg
    have : Fact p.Prime := ⟨hp⟩
    have hleg' : legendreSym p (q : ℤ) = -1 := by rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hnpn : ¬ p ∣ n := by
      intro hpn
      have hpz : (p : ℤ) ∣ 4 * (q : ℤ) - t ^ 2 := by
        rw [← hn_cast]; exact Int.natCast_dvd_natCast.mpr hpn
      have hsq : (4 * (q : ZMod p)) = (t : ZMod p) ^ 2 := by
        have h0 : ((4 * (q : ℤ) - t ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpz
        push_cast at h0
        exact sub_eq_zero.mp h0
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      have hqsq : IsSquare (q : ZMod p) := by
        refine ⟨(t : ZMod p) * (2 : ZMod p)⁻¹, ?_⟩
        calc
          (q : ZMod p) = (4 * (q : ZMod p)) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by
            field_simp [h2ne]; ring
          _ = ((t : ZMod p) ^ 2) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by rw [hsq]
          _ = ((t : ZMod p) * (2 : ZMod p)⁻¹) * ((t : ZMod p) * (2 : ZMod p)⁻¹) := by ring
      exact ((legendreSym.eq_neg_one_iff p).mp hleg') (by simpa using hqsq)
    exact ⟨hnpn, fun hpD ↦ hnpn (by rw [hn_eq]; exact dvd_mul_of_dvd_right hpD _)⟩
  have hkron : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n →
      TauCeti.kroneckerSym (-(D₀ : ℤ)) p = jacobiSym (t ^ 2 - 4 * (q : ℤ)) p := by
    intro p hp hp2 hnpn
    have : Fact p.Prime := ⟨hp⟩
    have hnpF : ¬ p ∣ F := fun hpF ↦
      hnpn (by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_pow hpF (by decide)) _)
    have hFcop : (F : ℤ).gcd p = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (hp.coprime_iff_not_dvd.mpr hnpF).symm
    have hmul : t ^ 2 - 4 * (q : ℤ) = -(D₀ : ℤ) * (F : ℤ) ^ 2 := by
      linarith [hn_cast, hdecomp, hE_eq]
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← TauCeti.kroneckerSym_eq_legendreSym _ p hp2, hmul,
      TauCeti.kroneckerSym_mul_sq (Int.natCast_ne_zero.mpr hF_pos.ne') hFcop]
  exact ⟨hD₀_fund, hn_eq, hF_pos.ne', hD₀_ne4, hD₀_ne8, hndvd, hkron⟩

/-- Helper lifting a finite sum of `K`-values termwise from `O` with vanishing residue. -/
theorem exists_lift_sum_residue_zero {O K ι : Type*} [CommRing O] [CommRing K] [IsLocalRing O]
    (φ : O →+* K) (J : Finset ι) (g : ι → K)
    (hstep : ∀ i ∈ J, ∃ w : O, φ w = g i ∧ IsLocalRing.residue O w = 0) :
    ∃ x : O, φ x = ∑ i ∈ J, g i ∧ IsLocalRing.residue O x = 0 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, map_zero _⟩
  | insert a s ha ih =>
    obtain ⟨wa, hwa, hwa_res⟩ := hstep a (Finset.mem_insert_self a s)
    obtain ⟨ws, hws, hws_res⟩ := ih fun i hi ↦ hstep i (Finset.mem_insert_of_mem hi)
    refine ⟨wa + ws, ?_, ?_⟩
    · rw [map_add, hwa, hws, Finset.sum_insert ha]
    · rw [map_add, hwa_res, hws_res, add_zero]

/-- **Unconditional Infinitude for ALL Odd Primes $\ell \ge 3$ and ALL Odd $L \ge 1$ at $s = 0$**:
over every characteristic-zero local integral domain `O` extending `ℤ_[ℓ]` with
`[CharP (ResidueField O) ℓ]`, there are infinitely many fundamental imaginary quadratic
discriminants `-D₀ < 0` coprime to `ℓ * L` such that `L^{alg}(0, χ_{-D₀}) = -B_{1, χ_{-D₀}}` is an
`Oˣ`-unit. -/
theorem infinite_fundDisc_coprime_unit_L0_all_odd_primes {O : Type*} [CommRing O] [IsDomain O]
    [CharZero O] [IsLocalRing O] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
    [CharP (IsLocalRing.ResidueField O) ℓ] (hℓ2 : ℓ ≠ 2) {L : ℕ} (hL : Odd L) :
    {D₀ : ℕ | ∃ (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))),
      Nat.Coprime D₀ (ℓ * L) ∧
      ∃ (hf : IsUnit (algebraMap ℤ O (1 * (-(D₀ : ℤ)).natAbs))),
        IsUnit (algQuadTwistLValue hf (1 : DirichletCharacter O 1)
          (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1)}.Infinite := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero (2 : O) := ⟨by norm_num⟩
  have hL0 : L ≠ 0 := fun h0 ↦ by rcases hL with ⟨k, hk⟩; omega
  rw [Set.infinite_iff_exists_gt]
  intro N
  let S : Finset ℕ :=
    ((ℓ * L).primeFactors ∪ (Finset.Icc 1 N).biUnion (fun d ↦ d.primeFactors)).filter (· ≠ 2)
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hmem, hp2⟩ := Finset.mem_filter.mp hp
    refine ⟨?_, hp2⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Nat.prime_of_mem_primeFactors h1
    · obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp h2
      exact Nat.prime_of_mem_primeFactors hpd
  obtain ⟨q, hq, hq8, hqleg⟩ := exists_prime_mod_eight_and_all_nonresidue S hS
  let I : Finset ℤ := (Finset.Icc (-4 * (q : ℤ)) (4 * q)).filter (fun t ↦ t ^ 2 < 4 * (q : ℤ))
  have hes := eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve hq (by decide : Even 2) (by decide)
    (by decide)
  have hℓ_mem_S : ℓ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hℓ, dvd_mul_right ℓ L, mul_ne_zero hℓ.ne_zero hL0⟩), hℓ2⟩
  by_contra hnone
  push Not at hnone
  let K := FractionRing O
  have hι : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hstep : ∀ t ∈ I, ∃ w : O,
      algebraMap O K w =
        ((TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
          (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) : ℚ) : K) ∧
      IsLocalRing.residue O w = 0 := by
    intro t ht
    have htlt : t ^ 2 < 4 * (q : ℤ) := (Finset.mem_filter.mp ht).2
    obtain ⟨hfund, hn_eq, hF_ne, h4, h8, hndvd, -⟩ := four_mul_prime_sub_sq_props hq8 htlt
    set n := (4 * (q : ℤ) - t ^ 2).toNat
    set D₀ := (-(n : ℤ)).fundamentalDiscrPart.natAbs
    have hcop_ℓL : Nat.Coprime D₀ (ℓ * L) := by
      refine Nat.coprime_of_dvd fun p hp hpD hpℓL ↦ ?_
      have hp2 : p ≠ 2 := fun h2 ↦ by
        subst h2
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hpℓL with h2ℓ | h2L
        · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2ℓ).symm
        · rcases hL with ⟨k, hk⟩; omega
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hp, hpℓL, mul_ne_zero hℓ.ne_zero hL0⟩), hp2⟩
      exact (hndvd p hp hp2 (hqleg p hpS)).2 hpD
    have hgt : N < D₀ := by
      by_contra hle
      have hD₀_pos : 0 < D₀ := Nat.pos_of_ne_zero (nat_ne_zero_of_neg_fund hfund)
      obtain ⟨p, hp, hp2, hpD⟩ := fundamental_neg_has_odd_prime_factor hfund h4 h8
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨D₀, Finset.mem_Icc.mpr ⟨hD₀_pos, by omega⟩,
          Nat.mem_primeFactors.mpr ⟨hp, hpD, hD₀_pos.ne'⟩⟩), hp2⟩
      exact (hndvd p hp hp2 (hqleg p hpS)).2 hpD
    have hndvd_ℓ : ¬ ℓ ∣ D₀ := fun hd ↦ (hndvd ℓ hℓ hℓ2 (hqleg ℓ hℓ_mem_S)).2 hd
    have hfZ : IsUnit ((1 * (-(D₀ : ℤ)).natAbs : ℕ) : ℤ_[ℓ]) := by
      rw [one_mul, Int.natAbs_neg, Int.natAbs_natCast]
      exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (hℓ.coprime_iff_not_dvd.mpr hndvd_ℓ))
    have hfO : IsUnit (algebraMap ℤ O (1 * (-(D₀ : ℤ)).natAbs)) := by
      convert hfZ.map (algebraMap ℤ_[ℓ] O) using 1
      rw [map_mul, map_one, one_mul, map_natCast, map_natCast, one_mul]
    have hnu : ¬ IsUnit (algQuadTwistLValue hfO (1 : DirichletCharacter O 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) := fun hu ↦
      not_le_of_gt hgt (hnone _ ⟨hfund, hcop_ℓL, hfO, hu⟩)
    obtain ⟨c, hc⟩ := hurwitzClassNumber_sq_mul_eq_int_mul_of_fund hfund _ hF_ne
    let v : O := algQuadTwistLValue hfO (1 : DirichletCharacter O 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1
    let w : O := (c : O) * ((t : O) ^ 2 - (q : O)) * v
    have hres0 : IsLocalRing.residue O v = 0 := by
      by_contra hne
      exact hnu ((IsLocalRing.residue_ne_zero_iff_isUnit v).mp hne)
    refine ⟨w, ?_, by simp [w, hres0]⟩
    have hv_K : algebraMap O K v = (TauCeti.hurwitzClassNumber D₀ : K) :=
      map_algQuadTwistLValue_one_trivial_eq_hurwitzClassNumber (algebraMap O K) hι hfund hfO
    simp only [w, map_mul, map_sub, map_pow, map_intCast, map_natCast, hv_K]
    rw [hn_eq, hc, (dickson_two_eval_low (q : ℚ) (t : ℚ)).1]
    push_cast
    ring
  obtain ⟨x, hx_eq, hx_res⟩ := exists_lift_sum_residue_zero (algebraMap O K) I _ hstep
  have hx_val : x = -2 := hι (by
    rw [hx_eq, ← Rat.cast_sum, hes, map_neg, map_ofNat]
    norm_num)
  rw [hx_val, map_neg, map_ofNat, neg_eq_zero] at hx_res
  have hℓdvd2 : ℓ ∣ 2 := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) ℓ 2).mp hx_res
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓdvd2)

end PrimeGeneratorsAndOddInfinitude

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenTwistTrace
