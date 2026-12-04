/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import PaperLib.NumberTheory.Height.Voutier
public import PaperLib.NumberTheory.LucasLehmer.IntrinsicDivisor

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Archimedean Euler-Totient Lower Bounds, Lehmer Heights, and Logarithmic-Form Reduction

Unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this
module develops four quantitative tools for cyclotomic Lehmer numbers $\phi_n(\alpha, \beta)$:

1. **Complex Lehmer root-ratio heights**: for `[IsLehmerPair ζ η c₁ c₂]` with
   $c_1 (c_1 - 4 c_2) < 0$, gives $|c_2| \ge 2$, $|\zeta| \ge \sqrt{2}$,
   $\log |\zeta| \ge \frac{1}{2} \log 2$, $[\mathbb{Q}(\zeta / \eta) : \mathbb{Q}] = 2$,
   $M(\zeta / \eta) = |c_2|$, and $h(\zeta / \eta) = \log |\zeta|$.
2. **Unified effective Lehmer-height lower bound**: defines `lehmerHeightLowerBound` combining
   sharp degree-$1$ ($\log 2$) and degree-$2$ ($\frac{1}{2} \log((1 + \sqrt{5}) / 2)$) bounds with
   Voutier's theorem ($d \ge 3$), plus the unit-circle degree-$2$ bound $h(\gamma) \ge \log 2 / 2$.
3. **Elementary totient and prime-factor bounds**: $|\{d \mid n : \mu(n / d) = \pm 1\}| =
   2^{\omega(n) - 1}$ ($n \ge 2$), $2^{\omega(n)} \le 2 \sqrt{n}$ ($n \ge 1$),
   $n / (\omega(n) + 1) \le \varphi(n)$, and $n / (\log n / \log 2 + 1) \le \varphi(n)$ ($n \ge 2$).
4. **Sharp single-form archimedean Euler-totient lower bound on $\log |\phi_n(\alpha, \beta)|$**:
   reduces $|\phi_n(\alpha, \beta)| \le n$ (and hence no primitive prime divisor of
   $\widetilde{u}_n(c_1, c_2)$ for $n \ge 5$, $n \ne 6$) to an exponential upper bound on
   $|n \log(\alpha / \beta) - k \pi i|$ with $|k| \le n + 1$.

## Main definitions and results

* `lehmerHeightLowerBound`, `nearestPeriodIndex`.
* `two_le_natAbs_c2_of_mul_disc_neg`, `sqrt_two_le_norm_zeta_of_mul_disc_neg`,
  `half_log_two_le_log_norm_zeta_of_mul_disc_neg`, `isAlgebraic_zeta_div_eta`,
  `natDegree_minpoly_zeta_div_eta_eq_two`, `mahlerMeasure_zeta_div_eta_eq`,
  `absLogHeight_zeta_div_eta_eq`, `lehmerHeightLowerBound_pos`,
  `lehmerHeightLowerBound_le_absLogHeight`, `half_log_two_le_absLogHeight_of_unitCircle_deg_two`,
  `card_divisors_moebius_eq_one`, `card_divisors_moebius_eq_neg_one`,
  `two_pow_card_primeFactors_le_two_mul_sqrt`, `div_card_primeFactors_add_one_le_totient`,
  `div_log_le_totient`, `abs_two_mul_nearestPeriodIndex_le`,
  `log_norm_lehmerCyclotomicComplex_ge_of_unitCircle_sharp`,
  `log_norm_lehmerCyclotomicComplex_ge_of_unitCircle`,
  `exists_linearForm_le_of_norm_lehmerCyclotomicComplex_le`,
  `exists_linearForm_le_of_no_primitiveDivisor`.

## References

* P. M. Voutier, *An effective lower bound for the height of algebraic numbers*, Acta Arith.
  **74** (1996), 81–95. DOI: `10.4064/aa-74-1-81-95`.
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, §3. DOI: `10.1515/crll.2001.080`.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge Univ. Press (2006).
  DOI: `10.1017/CBO9780511542879`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  AMS Math. Surveys Monogr. **104** (2003). DOI: `10.1090/surv/104`.
-/

public section

namespace PaperLib.NumberTheory.LucasLehmer

open Finset Polynomial
open scoped ArithmeticFunction.Moebius

/-! ### Section 1: Complex Lehmer Root-Ratio Heights -/

section ComplexLehmerHeight

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

private lemma natDegree_quad {R : Type*} [CommRing R] [IsDomain R] {a b c : R} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).natDegree = 2 := by
  have h1 : (C a * X ^ 2 : R[X]).natDegree = 2 := by rw [natDegree_C_mul ha, natDegree_X_pow]
  have h2 : (C b * X : R[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h3 : (C a * X ^ 2 + C b * X : R[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h3, natDegree_C]; decide), h3]

private lemma exists_pow_eq_one_of_quad_unit {γ : ℂ} {b : ℤ} (hroot : γ ^ 2 + (b : ℂ) * γ + 1 = 0)
    (hb : |b| ≤ 2) : ∃ m : ℕ, 0 < m ∧ γ ^ m = 1 := by
  rcases (show b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 by
      rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by simpa using sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      (show (γ - 1) ^ 2 = 0 by push_cast at hroot; linear_combination hroot))⟩
  · exact ⟨6, by decide, sub_eq_zero.mp (by
      push_cast at hroot; linear_combination (γ ^ 4 + γ ^ 3 - γ - 1) * hroot)⟩
  · exact ⟨4, by decide, sub_eq_zero.mp (by push_cast at hroot; linear_combination (γ^2 - 1)*hroot)⟩
  · exact ⟨3, by decide, sub_eq_zero.mp (by push_cast at hroot; linear_combination (γ - 1)*hroot)⟩
  · exact ⟨2, by decide, by rw [eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero
      (show (γ + 1) ^ 2 = 0 by push_cast at hroot; linear_combination hroot))]; norm_num⟩

private lemma zeta_div_eta_quad [hP : IsLehmerPair ζ η c₁ c₂] :
    (ζ / η) ^ 2 - (((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ)) * (ζ / η) + 1 = 0 := by
  have hsum_sq : ζ ^ 2 + η ^ 2 = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by
    rw [show ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) by ring, hP.add_sq_eq, hP.mul_eq]
    push_cast; ring
  have hmul := hP.mul_eq
  field_simp [IsLehmerPair.eta_ne_zero ζ η c₁ c₂, Int.cast_ne_zero.mpr hP.c2_ne_zero]
  linear_combination (ζ * η) * hsum_sq - (ζ ^ 2 + η ^ 2) * hmul

variable (ζ η) in
/-- In the complex regime $c_1 (c_1 - 4 c_2) < 0$, every Lehmer pair satisfies $|c_2| \ge 2$. -/
theorem two_le_natAbs_c2_of_mul_disc_neg [hP : IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) : 2 ≤ c₂.natAbs := by
  by_contra hlt; have hc₂_pos : 1 ≤ c₂.natAbs := Int.natAbs_pos.mpr hP.c2_ne_zero
  have hc₂_one : c₂.natAbs = 1 := by omega
  have hquad := zeta_div_eta_quad (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
  rcases Int.natAbs_eq c₂ with hc2 | hc2 <;> rw [hc₂_one, Nat.cast_one] at hc2 <;>
    rw [hc2] at hneg hquad
  · have : 1 ≤ c₁ ∧ c₁ ≤ 3 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨m, hm, hpow⟩ := exists_pow_eq_one_of_quad_unit
      (show (ζ / η) ^ 2 + ((2 - c₁ : ℤ) : ℂ) * (ζ / η) + 1 = 0 by
        push_cast at hquad ⊢; linear_combination hquad) (by rw [abs_le]; omega)
    exact hP.div_pow_ne_one hm hpow
  · have : -3 ≤ c₁ ∧ c₁ ≤ -1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨m, hm, hpow⟩ := exists_pow_eq_one_of_quad_unit
      (show (ζ / η) ^ 2 + ((c₁ + 2 : ℤ) : ℂ) * (ζ / η) + 1 = 0 by
        push_cast at hquad ⊢; linear_combination hquad) (by rw [abs_le]; omega)
    exact hP.div_pow_ne_one hm hpow

variable (η) in
/-- In the complex regime $c_1 (c_1 - 4 c_2) < 0$, $|\zeta| \ge \sqrt{2}$. -/
theorem sqrt_two_le_norm_zeta_of_mul_disc_neg [IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) : Real.sqrt 2 ≤ ‖ζ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg ζ), (norm_eta_eq_norm_zeta_of_mul_disc_neg (η := η) hneg).2]
  exact Real.sqrt_le_sqrt (by exact_mod_cast two_le_natAbs_c2_of_mul_disc_neg ζ η hneg)

variable (η) in
/-- In the complex regime $c_1 (c_1 - 4 c_2) < 0$, $\log |\zeta| \ge \frac{1}{2} \log 2$. -/
theorem half_log_two_le_log_norm_zeta_of_mul_disc_neg [IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) : Real.log 2 / 2 ≤ Real.log ‖ζ‖ := by
  rw [← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.log_le_log (Real.sqrt_pos.mpr (by norm_num))
    (sqrt_two_le_norm_zeta_of_mul_disc_neg η hneg)

variable (c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, $\zeta / \eta$ is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_zeta_div_eta [hP : IsLehmerPair ζ η c₁ c₂] : IsAlgebraic ℚ (ζ / η) := by
  let Q : ℚ[X] := C 1 * X ^ 2 + C (-(((c₁ - 2 * c₂ : ℤ) : ℚ) / (c₂ : ℚ))) * X + C 1
  refine ⟨Q, fun h0 ↦ by have := congrArg (eval 0) h0; simp [Q] at this, ?_⟩
  simp only [Q, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_ratCast, Rat.cast_neg,
    Rat.cast_div, Rat.cast_intCast, one_mul]
  linear_combination zeta_div_eta_quad (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)

private lemma eq_ratCast_of_natDegree_minpoly_eq_one {γ : ℂ} (hint : IsIntegral ℚ γ)
    (hd1 : (minpoly ℚ γ).natDegree = 1) : ∃ q : ℚ, γ = (q : ℂ) := by
  have hmin_eq : minpoly ℚ γ = X + C ((minpoly ℚ γ).coeff 0) := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp only [coeff_add, coeff_X, coeff_C, ↓reduceIte]
      simpa [leadingCoeff, hd1] using (minpoly.monic hint).leadingCoeff
    · simp only [coeff_add, coeff_X, coeff_C]
      simp [coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℚ γ).natDegree < k + 2)]
  have hroot := minpoly.aeval ℚ γ; rw [hmin_eq, map_add, aeval_X, aeval_C, eq_ratCast] at hroot
  exact ⟨-((minpoly ℚ γ).coeff 0), by simpa using eq_neg_of_add_eq_zero_left hroot⟩

/-- In the complex regime $c_1 (c_1 - 4 c_2) < 0$, $[\mathbb{Q}(\zeta / \eta) : \mathbb{Q}] = 2$. -/
theorem natDegree_minpoly_zeta_div_eta_eq_two [hP : IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) : (minpoly ℚ (ζ / η)).natDegree = 2 := by
  have hint : IsIntegral ℚ (ζ / η) := isAlgebraic_iff_isIntegral.mp (isAlgebraic_zeta_div_eta c₁ c₂)
  let Q : ℚ[X] := C 1 * X ^ 2 + C (-(((c₁ - 2 * c₂ : ℤ) : ℚ) / (c₂ : ℚ))) * X + C 1
  have hQ_deg : Q.natDegree = 2 := natDegree_quad one_ne_zero
  have hQ_root : aeval (ζ / η) Q = 0 := by
    simp only [Q, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_ratCast, Rat.cast_neg,
      Rat.cast_div, Rat.cast_intCast, one_mul]
    linear_combination zeta_div_eta_quad (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
  have hle : (minpoly ℚ (ζ / η)).natDegree ≤ 2 := hQ_deg ▸ natDegree_le_of_dvd
    (minpoly.dvd ℚ (ζ / η) hQ_root) fun h ↦ by rw [h, natDegree_zero] at hQ_deg; omega
  have hpos : 0 < (minpoly ℚ (ζ / η)).natDegree := minpoly.natDegree_pos hint
  by_contra hne
  obtain ⟨q, hγ_eq⟩ := eq_ratCast_of_natDegree_minpoly_eq_one hint (by omega)
  have hnorm1 : ‖ζ / η‖ = 1 := by
    rw [norm_div, (norm_eta_eq_norm_zeta_of_mul_disc_neg (ζ := ζ) (η := η) hneg).1,
      div_self (norm_ne_zero_iff.mpr (IsLehmerPair.zeta_ne_zero ζ η c₁ c₂))]
  rw [hγ_eq, Complex.norm_ratCast] at hnorm1
  have hq_sq : q ^ 2 = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm1 with h | h
    · rw [show q = 1 by exact_mod_cast h]; norm_num
    · rw [show q = -1 by exact_mod_cast h]; norm_num
  exact hP.div_pow_ne_one (by decide : 1 ≤ 2) (by rw [hγ_eq, ← Rat.cast_pow, hq_sq, Rat.cast_one])

/-- In the complex regime $c_1 (c_1 - 4 c_2) < 0$, the Mahler measure of the root ratio
$\zeta / \eta$ equals $|c_2|$. -/
theorem mahlerMeasure_zeta_div_eta_eq [hP : IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) :
    TauCeti.mahlerMeasure (ζ / η) = (c₂.natAbs : ℝ) := by
  have halg : IsAlgebraic ℚ (ζ / η) := isAlgebraic_zeta_div_eta c₁ c₂
  have hdeg : (minpoly ℚ (ζ / η)).natDegree = 2 := natDegree_minpoly_zeta_div_eta_eq_two hneg
  have hc2_pos : 0 < (c₂.natAbs : ℤ) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hP.c2_ne_zero)
  have hsign : c₂.sign * c₂ = (c₂.natAbs : ℤ) ∧ c₂.sign * c₂.sign = 1 := by
    rcases Int.lt_trichotomy c₂ 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos h.le]
      exact ⟨by ring, by norm_num⟩
    · exact absurd h hP.c2_ne_zero
    · rw [Int.sign_eq_one_of_pos h, Int.natAbs_of_nonneg h.le]; exact ⟨by ring, by norm_num⟩
  set a : ℤ := (c₂.natAbs : ℤ); set b : ℤ := -(c₂.sign * (c₁ - 2 * c₂))
  let P : ℤ[X] := C a * X ^ 2 + C b * X + C a
  have hP_c : P.coeff 0 = a ∧ P.coeff 1 = b ∧ P.coeff 2 = a :=
    ⟨by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp,
     by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp,
     by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp⟩
  have hP_deg : P.natDegree = 2 := natDegree_quad hc2_pos.ne'
  have hP_lc_pos : 0 < P.leadingCoeff := by rw [leadingCoeff, hP_deg, hP_c.2.2]; exact hc2_pos
  have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨q, hq⟩ ↦ by
    have hr_c2 : r ∣ c₂ := Int.dvd_natAbs.mp ⟨q.coeff 0, by
      have := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hq; rwa [hP_c.1, coeff_C_mul] at this⟩
    have hr1 : r ∣ b := ⟨q.coeff 1, by
      have := congrArg (fun f : ℤ[X] ↦ f.coeff 1) hq; rwa [hP_c.2.1, coeff_C_mul] at this⟩
    have hr_c1 : r ∣ c₁ := by
      have h2 : r ∣ c₂.sign * (c₂.sign * (c₁ - 2 * c₂)) :=
        dvd_mul_of_dvd_right (dvd_neg.mp hr1) c₂.sign
      rw [← mul_assoc, hsign.2, one_mul] at h2
      simpa using dvd_add h2 (dvd_mul_of_dvd_right hr_c2 2)
    exact Int.isUnit_iff_natAbs_eq.mpr <| Nat.eq_one_of_dvd_one <| hP.coprime_c1_c2 ▸
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hr_c1) (Int.natAbs_dvd_natAbs.mpr hr_c2)
  have ha_eq : (a : ℂ) = (c₂.sign : ℂ) * (c₂ : ℂ) := by
    have : (a : ℤ) = c₂.sign * c₂ := hsign.1.symm; exact_mod_cast this
  have hP_root : aeval (ζ / η) P = 0 := by
    simp only [P, eq_intCast, map_add, map_mul, map_intCast, map_pow, aeval_X]
    have hq := zeta_div_eta_quad (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
    have hc2_ne : (c₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP.c2_ne_zero
    rw [ha_eq, show (b : ℂ) = -((c₂.sign : ℂ) * ((c₁ - 2 * c₂ : ℤ) : ℂ)) by simp [b]]
    have hsc : (c₂.sign : ℂ) * (c₂ : ℂ) *
        ((ζ / η) ^ 2 - ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) * (ζ / η) + 1) = 0 := by rw [hq, mul_zero]
    rw [← hsc]; field_simp [hc2_ne]; ring
  have hP_map_irr : Irreducible (P.map (Int.castRingHom ℚ)) := by
    obtain ⟨q, hq⟩ : minpoly ℚ (ζ / η) ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ (ζ / η) (by
      change aeval (ζ / η) (P.map (algebraMap ℤ ℚ)) = 0; rw [aeval_map_algebraMap]; exact hP_root)
    have hdeg_map : (P.map (Int.castRingHom ℚ)).natDegree = 2 := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hP_deg]
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have : (P.map (Int.castRingHom ℚ)).natDegree = 0 := by rw [hq, h0, mul_zero, natDegree_zero]
      omega
    have hq_deg : q.natDegree = 0 := by
      have := natDegree_mul (minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp halg)) hq_ne
      rw [← hq, hdeg_map, hdeg] at this; omega
    have hq_unit : IsUnit q := Polynomial.eq_C_of_natDegree_eq_zero hq_deg ▸
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
        hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, h0, map_zero]))
    exact hq ▸ (associated_mul_unit_right _ _ hq_unit).irreducible
      (minpoly.irreducible (isAlgebraic_iff_isIntegral.mp halg))
  have hprim_eq : TauCeti.primitiveMinpoly (ζ / η) = P :=
    TauCeti.primitiveMinpoly_eq_of_irreducible
      ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mpr hP_map_irr)
      hP_lc_pos hP_root
  have hγ_ne : ζ / η ≠ 0 :=
    div_ne_zero (IsLehmerPair.zeta_ne_zero ζ η c₁ c₂) (IsLehmerPair.eta_ne_zero ζ η c₁ c₂)
  have hnorm_γ : ‖ζ / η‖ = 1 := by
    rw [norm_div, (norm_eta_eq_norm_zeta_of_mul_disc_neg (ζ := ζ) (η := η) hneg).1,
      div_self (norm_ne_zero_iff.mpr (IsLehmerPair.zeta_ne_zero ζ η c₁ c₂))]
  have hPc_fac : P.map (Int.castRingHom ℂ) = C (a : ℂ) * ((X - C (ζ / η)) * (X - C (ζ / η)⁻¹)) := by
    have hsum : ζ / η + (ζ / η)⁻¹ = ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) := by
      have h1 : (ζ / η) * (ζ / η + (ζ / η)⁻¹ - ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ)) = 0 := by
        rw [show (ζ / η) * (ζ / η + (ζ / η)⁻¹ - ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ)) =
          (ζ / η) ^ 2 - ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) * (ζ / η) + (ζ / η) * (ζ / η)⁻¹ by ring,
          mul_inv_cancel₀ hγ_ne]; exact zeta_div_eta_quad (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hγ_ne)
    have hba : (b : ℂ) = -(a : ℂ) * (ζ / η + (ζ / η)⁻¹) := by
      have hc2_ne : (c₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP.c2_ne_zero
      rw [hsum, ha_eq]; simp only [b, Int.cast_neg, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
      field_simp [hc2_ne]
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom]
    rw [hba, show C (-(a : ℂ) * (ζ / η + (ζ / η)⁻¹)) =
      -(C (a : ℂ) * (C (ζ / η) + C (ζ / η)⁻¹)) by simp only [map_neg, map_mul, map_add]; ring]
    have h1 : C (ζ / η) * C (ζ / η)⁻¹ = (1 : ℂ[X]) := by
      rw [← map_mul, mul_inv_cancel₀ hγ_ne, map_one]
    linear_combination -C (a : ℂ) * h1
  rw [TauCeti.mahlerMeasure_def, hprim_eq, hPc_fac, Polynomial.mahlerMeasure_mul,
    Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C, norm_inv, hnorm_γ, inv_one, max_self, mul_one, mul_one,
    Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Polynomial.leadingCoeff_C,
    Polynomial.roots_C]; simp [a]

/-- In the complex regime $c_1 (c_1 - 4 c_2) < 0$, the absolute logarithmic Weil height of the root
ratio $\zeta / \eta$ equals $\log |\zeta|$. -/
theorem absLogHeight_zeta_div_eta_eq [IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) :
    NumberField.absLogHeight₁ (ζ / η) = Real.log ‖ζ‖ := by
  have hlogM := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (x := ζ / η)
  rw [natDegree_minpoly_zeta_div_eta_eq_two hneg, mahlerMeasure_zeta_div_eta_eq hneg,
    ← (norm_eta_eq_norm_zeta_of_mul_disc_neg (ζ := ζ) (η := η) hneg).2, Real.log_pow] at hlogM
  push_cast at hlogM; linarith

end ComplexLehmerHeight

/-! ### Section 2: Unified Effective Lehmer-Height Lower Bound -/

section UnifiedVoutierHeight

/-- Effective strictly positive lower bound $h_{\min}(d)$ on the absolute logarithmic Weil height
of a nonzero algebraic non-root-of-unity of degree $d \ge 1$ over $\mathbb{Q}$. -/
noncomputable def lehmerHeightLowerBound (d : ℕ) : ℝ :=
  if d = 0 then 0 else if d = 1 then Real.log 2
  else if d = 2 then Real.log ((1 + Real.sqrt 5) / 2) / 2
  else NumberField.voutierBound d / (d : ℝ)

/-- Definitional unfolding of `lehmerHeightLowerBound`. -/
theorem lehmerHeightLowerBound_def (d : ℕ) :
    lehmerHeightLowerBound d =
      if d = 0 then 0 else if d = 1 then Real.log 2
      else if d = 2 then Real.log ((1 + Real.sqrt 5) / 2) / 2
      else NumberField.voutierBound d / (d : ℝ) := by unfold lehmerHeightLowerBound; rfl

/-- At degree $d = 0$, `lehmerHeightLowerBound 0 = 0`. -/
@[simp, grind =] theorem lehmerHeightLowerBound_zero : lehmerHeightLowerBound 0 = 0 := by
  simp [lehmerHeightLowerBound_def]

/-- At degree $d = 1$, `lehmerHeightLowerBound 1 = Real.log 2`. -/
@[simp, grind =] theorem lehmerHeightLowerBound_one : lehmerHeightLowerBound 1 = Real.log 2 := by
  simp [lehmerHeightLowerBound_def]

/-- At degree $d = 2$, `lehmerHeightLowerBound 2 = Real.log ((1 + Real.sqrt 5) / 2) / 2`. -/
@[simp, grind =] theorem lehmerHeightLowerBound_two :
    lehmerHeightLowerBound 2 = Real.log ((1 + Real.sqrt 5) / 2) / 2 := by
  simp [lehmerHeightLowerBound_def]

/-- For every degree $d \ge 3$, `lehmerHeightLowerBound d = NumberField.voutierBound d / d`. -/
theorem lehmerHeightLowerBound_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    lehmerHeightLowerBound d = NumberField.voutierBound d / (d : ℝ) := by
  simp [lehmerHeightLowerBound_def, show d ≠ 0 by omega, show d ≠ 1 by omega, show d ≠ 2 by omega]

/-- Strict positivity $h_{\min}(d) > 0$ for every algebraic degree $d \ge 1$. -/
theorem lehmerHeightLowerBound_pos {d : ℕ} (hd : 1 ≤ d) : 0 < lehmerHeightLowerBound d := by
  rcases eq_or_lt_of_le hd with rfl | h2
  · simp [Real.log_pos one_lt_two]
  · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | h3
    · rw [lehmerHeightLowerBound_two]
      exact div_pos (Real.log_pos (by
        linarith [Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 5)]))
        two_pos
    · rw [lehmerHeightLowerBound_of_three_le (by omega)]
      exact div_pos (NumberField.voutierBound_pos (by omega)) (by positivity)

private lemma monic_quad_int_eq {P : ℤ[X]} (hlc : P.leadingCoeff = 1) (hdeg : P.natDegree = 2) :
    P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext k; rcases k with _ | _ | _ | k
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; simp
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; simp
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, ↓reduceIte]
    simpa [leadingCoeff, hdeg] using hlc
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp [show k + 3 ≠ 2 by omega,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < k + 3 by omega)]

private lemma log_mahlerMeasure_ge_log_two_of_deg_one {γ : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hγ0 : γ ≠ 0) (hd : (minpoly ℚ γ).natDegree = 1) (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) :
    Real.log 2 ≤ Real.log (TauCeti.mahlerMeasure γ) := by
  refine Real.log_le_log (by norm_num) ?_
  set P : ℤ[X] := TauCeti.primitiveMinpoly γ
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  by_cases hlc2 : 2 ≤ P.leadingCoeff
  · exact (by exact_mod_cast hlc2 : (2 : ℝ) ≤ (P.leadingCoeff : ℝ)).trans
      (TauCeti.leadingCoeff_le_mahlerMeasure γ)
  have hlc1 : P.leadingCoeff = 1 := by omega
  have hdegP : P.natDegree = 1 := by rw [TauCeti.natDegree_primitiveMinpoly, hd]
  have hP_eq : P = X + C (P.coeff 0) := by
    ext n; rcases n with _ | _ | n
    · simp only [coeff_add, coeff_X, coeff_C]; simp
    · simp only [coeff_add, coeff_X, coeff_C, ↓reduceIte]; simpa [leadingCoeff, hdegP] using hlc1
    · simp only [coeff_add, coeff_X, coeff_C, show n + 2 ≠ 0 by omega, ↓reduceIte, add_zero]
      exact coeff_eq_zero_of_natDegree_lt (show P.natDegree < n + 2 by omega)
  have hPy : aeval γ P = 0 := TauCeti.aeval_primitiveMinpoly hγ
  rw [hP_eq] at hPy; set c : ℤ := P.coeff 0
  have hγ_eq : γ = -(c : ℂ) := eq_neg_of_add_eq_zero_left (by simpa [c] using hPy)
  have hc0 : c ≠ 0 := fun hc ↦ hγ0 (by rw [hc] at hγ_eq; simpa using hγ_eq)
  have hc_m1 : c ≠ -1 := fun hc ↦ hnot 1 one_pos (by rw [hc] at hγ_eq; simp [hγ_eq])
  have hc_1 : c ≠ 1 := fun hc ↦ hnot 2 (by decide) (by rw [hc] at hγ_eq; simp [hγ_eq])
  have hc_abs : (2 : ℝ) ≤ ‖γ‖ := by
    rw [hγ_eq, norm_neg, Complex.norm_intCast]
    exact_mod_cast (show (2 : ℤ) ≤ |c| by rcases abs_cases c with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have hmap : P.map (Int.castRingHom ℂ) = X - C γ := by
    rw [hP_eq, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_intCast, hγ_eq,
      map_neg, sub_neg_eq_add]
  rw [TauCeti.mahlerMeasure_def, hmap, Polynomial.mahlerMeasure_X_sub_C]
  exact hc_abs.trans (le_max_right 1 ‖γ‖)

private lemma primitiveMinpoly_monic_deg_two_root {γ : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hd : (minpoly ℚ γ).natDegree = 2) (hlc1 : (TauCeti.primitiveMinpoly γ).leadingCoeff = 1) :
    γ ^ 2 + ((TauCeti.primitiveMinpoly γ).coeff 1 : ℂ) * γ +
      ((TauCeti.primitiveMinpoly γ).coeff 0 : ℂ) = 0 := by
  have h := TauCeti.aeval_primitiveMinpoly hγ
  rw [monic_quad_int_eq hlc1 (by rw [TauCeti.natDegree_primitiveMinpoly, hd])] at h
  simpa [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_intCast] using h

private lemma golden_le_mahlerMeasure_of_deg_two {γ : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hd : (minpoly ℚ γ).natDegree = 2) (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) :
    (1 + Real.sqrt 5) / 2 ≤ TauCeti.mahlerMeasure γ := by
  have hphi_lt_two : (1 + Real.sqrt 5) / 2 < 2 := by
    have : Real.sqrt 5 < 3 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set P : ℤ[X] := TauCeti.primitiveMinpoly γ
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  by_cases hlc2 : 2 ≤ P.leadingCoeff
  · exact hphi_lt_two.le.trans <| (by exact_mod_cast hlc2 : (2 : ℝ) ≤ (P.leadingCoeff : ℝ)).trans
      (TauCeti.leadingCoeff_le_mahlerMeasure γ)
  have hlc1 : P.leadingCoeff = 1 := by omega
  have hdegP : P.natDegree = 2 := by rw [TauCeti.natDegree_primitiveMinpoly, hd]
  set b : ℤ := P.coeff 1; set c : ℤ := P.coeff 0
  have hroot : γ ^ 2 + (b : ℂ) * γ + (c : ℂ) = 0 :=
    primitiveMinpoly_monic_deg_two_root hγ hd hlc1
  set r₂ : ℂ := -(b : ℂ) - γ
  have hsum : γ + r₂ = -(b : ℂ) := by simp [r₂]
  have hprod : γ * r₂ = (c : ℂ) := by simp only [r₂]; linear_combination -hroot
  have hPc_fac : P.map (Int.castRingHom ℂ) = (X - C γ) * (X - C r₂) := by
    rw [monic_quad_int_eq hlc1 hdegP]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom]
    rw [show C (P.coeff 1 : ℂ) = -(C γ + C r₂) by rw [← map_add, hsum, map_neg, neg_neg],
      show C (P.coeff 0 : ℂ) = C γ * C r₂ by rw [← map_mul, hprod]]; ring
  have hM_eq : TauCeti.mahlerMeasure γ = max 1 ‖γ‖ * max 1 ‖r₂‖ := by
    rw [TauCeti.mahlerMeasure_def, hPc_fac, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_X_sub_C, Polynomial.mahlerMeasure_X_sub_C]
  have hmax_le_M : max ‖γ‖ ‖r₂‖ ≤ TauCeti.mahlerMeasure γ := by
    rw [hM_eq]; rcases le_total ‖γ‖ ‖r₂‖ with h | h
    · rw [max_eq_right h]; simpa using mul_le_mul (le_max_left 1 ‖γ‖) (le_max_right 1 ‖r₂‖)
        (norm_nonneg _) (by positivity)
    · rw [max_eq_left h]; simpa using mul_le_mul (le_max_right 1 ‖γ‖) (le_max_left 1 ‖r₂‖)
        zero_le_one (by positivity)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases (TauCeti.irreducible_primitiveMinpoly hγ).isUnit_or_isUnit hQ with h | h
    · exact not_isUnit_X h
    · have hQ0 : Q ≠ 0 := fun h0 ↦ (show P.Monic from hlc1).ne_zero (by rw [hQ, h0, mul_zero])
      have : Q.natDegree = 1 := by rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hdegP; omega
      have := Polynomial.natDegree_eq_zero_of_isUnit h; omega
  by_cases hc2 : 2 ≤ |c|
  · have : (2 : ℝ) ≤ ‖γ‖ * ‖r₂‖ := by
      rw [← norm_mul, hprod, Complex.norm_intCast]; exact_mod_cast hc2
    have : ‖γ‖ * ‖r₂‖ ≤ TauCeti.mahlerMeasure γ := hM_eq ▸
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
    linarith
  rcases (show c = 1 ∨ c = -1 by rcases abs_cases c with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) with hc1 | hcm1
  · have hb3 : 3 ≤ |b| := by
      by_contra hlt
      obtain ⟨m, hm, hpow⟩ := exists_pow_eq_one_of_quad_unit (by simpa [hc1] using hroot) (by omega)
      exact hnot m hm hpow
    have hsum_ge : (3 : ℝ) ≤ ‖γ‖ + ‖r₂‖ :=
      (hsum ▸ (by rw [norm_neg, Complex.norm_intCast]; exact_mod_cast hb3 : (3 : ℝ) ≤ ‖-(b : ℂ)‖))
        |>.trans (norm_add_le γ r₂)
    have hprod_one : ‖γ‖ * ‖r₂‖ = 1 := by rw [← norm_mul, hprod, hc1]; simp
    have hmax_ge : (2 : ℝ) ≤ max ‖γ‖ ‖r₂‖ := by
      set M := max ‖γ‖ ‖r₂‖
      have h1 : 0 ≤ (M - ‖γ‖) * (M - ‖r₂‖) :=
        mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr (le_max_right _ _))
      nlinarith [le_max_left ‖γ‖ ‖r₂‖, le_max_right ‖γ‖ ‖r₂‖, norm_nonneg γ]
    exact hphi_lt_two.le.trans (hmax_ge.trans hmax_le_M)
  · have hb_ne : b ≠ 0 := fun hb0 ↦ hnot 2 (by decide) (by
      rw [hb0, hcm1] at hroot; push_cast at hroot; linear_combination hroot)
    have hb_ge1 : (1 : ℝ) ≤ |(b : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |b| by rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    set s : ℝ := Real.sqrt ((b : ℝ) ^ 2 + 4)
    have hs_sq : s ^ 2 = (b : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hs_ge : Real.sqrt 5 ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_abs (b : ℝ)])
    set u : ℝ := (-(b : ℝ) + s) / 2; set v : ℝ := (-(b : ℝ) - s) / 2
    have hfac : (γ - (u : ℂ)) * (γ - (v : ℂ)) = 0 := by
      rw [show (γ - (u : ℂ)) * (γ - (v : ℂ)) =
        γ ^ 2 + (b : ℂ) * γ + (((b : ℝ) ^ 2 - s ^ 2) / 4 : ℝ) by simp only [u, v]; push_cast; ring,
        hs_sq]; rw [hcm1] at hroot; push_cast at hroot ⊢; linear_combination hroot
    have hmax_uv : (1 + Real.sqrt 5) / 2 ≤ max |u| |v| := by
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      rcases le_or_gt 0 (b : ℝ) with hb0 | hb0
      · have hv : |v| = ((b : ℝ) + s) / 2 := by
          rw [abs_of_nonpos (by simp only [v]; linarith)]; simp only [v]; ring
        exact (by linarith [abs_of_nonneg hb0] : (1 + Real.sqrt 5) / 2 ≤ |v|).trans
          (le_max_right |u| |v|)
      · have hu : |u| = (-(b : ℝ) + s) / 2 := abs_of_nonneg (by simp only [u]; linarith)
        exact (by linarith [abs_of_neg hb0] : (1 + Real.sqrt 5) / 2 ≤ |u|).trans
          (le_max_left |u| |v|)
    have huv_eq : max ‖γ‖ ‖r₂‖ = max |u| |v| := by
      rcases mul_eq_zero.mp hfac with hu | hv
      · have hγu : γ = (u : ℂ) := sub_eq_zero.mp hu
        have hr2v : r₂ = (v : ℂ) := by simp only [r₂, hγu, u, v]; push_cast; ring
        rw [hγu, hr2v, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      · have hγv : γ = (v : ℂ) := sub_eq_zero.mp hv
        have hr2u : r₂ = (u : ℂ) := by simp only [r₂, hγv, u, v]; push_cast; ring
        rw [hγv, hr2u, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          max_comm]
    exact hmax_uv.trans (huv_eq ▸ hmax_le_M)

/-- **Unified effective Lehmer-height lower bound.** For every nonzero algebraic number
$\gamma \in \mathbb{C}$ that is not a root of unity,
$h_{\min}(\deg_{\mathbb{Q}}(\gamma)) \le h(\gamma)$. -/
theorem lehmerHeightLowerBound_le_absLogHeight {γ : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hγ0 : γ ≠ 0) (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) :
    lehmerHeightLowerBound (minpoly ℚ γ).natDegree ≤ NumberField.absLogHeight₁ γ := by
  have hd_pos : 1 ≤ (minpoly ℚ γ).natDegree :=
    minpoly.natDegree_pos (isAlgebraic_iff_isIntegral.mp hγ)
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · have hd1' : (minpoly ℚ γ).natDegree = 1 := hd1.symm
    rw [hd1', lehmerHeightLowerBound_one]
    have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (x := γ)
    rw [hd1', Nat.cast_one, one_mul] at hlog
    exact hlog ▸ log_mahlerMeasure_ge_log_two_of_deg_one hγ hγ0 hd1' hnot
  · rcases eq_or_lt_of_le (show 2 ≤ (minpoly ℚ γ).natDegree by omega) with hd2' | hd3
    · have hd2'' : (minpoly ℚ γ).natDegree = 2 := hd2'.symm
      rw [hd2'', lehmerHeightLowerBound_two]
      have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (x := γ)
      rw [hd2''] at hlog
      have hlog_ge := Real.log_le_log (by positivity)
        (golden_le_mahlerMeasure_of_deg_two hγ hd2'' hnot)
      rw [hlog] at hlog_ge; push_cast at hlog_ge; linarith
    · rw [lehmerHeightLowerBound_of_three_le (by omega)]
      exact (NumberField.voutier_absLogHeight₁_gt hγ (by omega) hnot).le

/-- Every degree-$2$ algebraic $\gamma \in \mathbb{C}$ with $|\gamma| = 1$ and $\gamma^m \ne 1$
($m > 0$) satisfies $\frac{1}{2} \log 2 \le h(\gamma)$. -/
theorem half_log_two_le_absLogHeight_of_unitCircle_deg_two {γ : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hd : (minpoly ℚ γ).natDegree = 2) (hnorm : ‖γ‖ = 1) (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) :
    Real.log 2 / 2 ≤ NumberField.absLogHeight₁ γ := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly γ
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  have hlc2 : 2 ≤ P.leadingCoeff := by
    by_contra hlt; have hlc1 : P.leadingCoeff = 1 := by omega
    set b : ℤ := P.coeff 1; set c : ℤ := P.coeff 0
    have hroot : γ ^ 2 + (b : ℂ) * γ + (c : ℂ) = 0 := primitiveMinpoly_monic_deg_two_root hγ hd hlc1
    have hroot_conj : (starRingEnd ℂ γ) ^ 2 + (b : ℂ) * (starRingEnd ℂ γ) + (c : ℂ) = 0 := by
      simpa [map_add, map_mul, map_pow] using congrArg (starRingEnd ℂ) hroot
    have hne_conj : γ ≠ starRingEnd ℂ γ := fun heq ↦ by
      have him : γ.im = 0 := by
        have := congrArg Complex.im heq; simp only [Complex.conj_im] at this; linarith
      have hre_sq : γ.re ^ 2 = 1 := by
        have hnsq : Complex.normSq γ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
        rw [Complex.normSq_apply, him] at hnsq; nlinarith
      exact hnot 2 (by decide) (Complex.ext (by simp [sq, Complex.mul_re, him]; linarith)
        (by simp [sq, Complex.mul_im, him]))
    have hsum : γ + starRingEnd ℂ γ = -(b : ℂ) := by
      have hdiff : (γ - starRingEnd ℂ γ) * (γ + starRingEnd ℂ γ + (b : ℂ)) = 0 := by
        linear_combination hroot - hroot_conj
      linear_combination (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_conj)
    have hc1 : c = 1 := by
      have hc_eq : (c : ℂ) = γ * starRingEnd ℂ γ := by linear_combination hroot - γ * hsum
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one] at hc_eq
      exact_mod_cast hc_eq
    have hb_le : |b| ≤ 2 := by
      have hnorm_b : ‖(b : ℂ)‖ ≤ 2 := by
        rw [← norm_neg, ← hsum]
        exact (norm_add_le _ _).trans (by rw [Complex.norm_conj, hnorm]; norm_num)
      rw [Complex.norm_intCast] at hnorm_b; exact_mod_cast hnorm_b
    obtain ⟨m, hm, hpow⟩ := exists_pow_eq_one_of_quad_unit (by simpa [hc1] using hroot) hb_le
    exact hnot m hm hpow
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (x := γ)
  rw [hd] at hlog
  have hlog_ge := Real.log_le_log two_pos
    ((by exact_mod_cast hlc2 : (2 : ℝ) ≤ (P.leadingCoeff : ℝ)).trans
      (TauCeti.leadingCoeff_le_mahlerMeasure γ))
  rw [hlog] at hlog_ge; push_cast at hlog_ge; linarith

end UnifiedVoutierHeight

/-! ### Section 3: Elementary Totient and Prime-Factor Bounds -/

section TotientAndPrimeFactors

private lemma moebius_eq_one_or_neg_one_or_zero (k : ℕ) : μ k = 1 ∨ μ k = -1 ∨ μ k = 0 := by
  by_cases hk : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hk]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors k) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr (Or.inl h.neg_one_pow)
  · exact Or.inr (Or.inr (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk))

private lemma sum_divisors_moebius_split {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α)
    (hf0 : ∀ d ∈ n.divisors, μ (n / d) = 0 → f d = 0) :
    ∑ d ∈ n.divisors, f d = (∑ d ∈ n.divisors.filter (fun d ↦ μ (n / d) = 1), f d) +
      ∑ d ∈ n.divisors.filter (fun d ↦ μ (n / d) = -1), f d := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]; symm
  refine Finset.sum_subset (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    fun d hd hnot ↦ hf0 d hd ?_
  rw [mem_union, not_or] at hnot
  rcases moebius_eq_one_or_neg_one_or_zero (n / d) with h | h | h
  · exact absurd (mem_filter.mpr ⟨hd, h⟩) hnot.1
  · exact absurd (mem_filter.mpr ⟨hd, h⟩) hnot.2
  · exact h

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps; exact ⟨q, mem_insert_of_mem hqs, hpq⟩

private lemma card_divisors_squarefree_eq (n : ℕ) (hn : 1 ≤ n) :
    (n.divisors.filter Squarefree).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun e _ ↦ e.primeFactors)
    (fun e he ↦ by rw [mem_filter, Nat.mem_divisors] at he
                   exact Finset.mem_powerset.mpr (Nat.primeFactors_mono he.1.1 (by omega)))
    (fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [mem_filter, Nat.mem_divisors] at he₁ he₂
      rw [← Nat.prod_primeFactors_of_squarefree he₁.2, ← Nat.prod_primeFactors_of_squarefree he₂.2,
        heq]) fun S hS ↦ ?_
  have hS_sub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
  refine ⟨∏ p ∈ S, p, ?_, ?_⟩
  · rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hS_sub) (Nat.prod_primeFactors_dvd n),
      by omega⟩, Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd ↦ ?_⟩
    obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod hp S (dvd_trans (dvd_mul_right p p) hdvd)
    obtain rfl : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hS_sub hqS))).mp hpq
    rw [← Finset.mul_prod_erase S (fun q ↦ q) hqS] at hdvd
    obtain ⟨r, hrS, hpr⟩ :=
      prime_dvd_finset_prod hp (S.erase p) ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd)
    exact (mem_erase.mp hrS).1 ((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors (hS_sub (mem_of_mem_erase hrS)))).mp hpr).symm
  · ext p; rw [Nat.mem_primeFactors]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun hpS ↦ ⟨Nat.prime_of_mem_primeFactors (hS_sub hpS),
      Finset.dvd_prod_of_mem _ hpS, Finset.prod_ne_zero_iff.mpr fun q hq ↦
        (Nat.prime_of_mem_primeFactors (hS_sub hq)).ne_zero⟩⟩
    obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod hp S hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hS_sub hqS))).mp hpq]

private lemma card_divisors_moebius_pm_one {n : ℕ} (hn : 2 ≤ n) :
    (n.divisors.filter fun d ↦ μ (n / d) = 1).card = 2 ^ (n.primeFactors.card - 1) ∧
      (n.divisors.filter fun d ↦ μ (n / d) = -1).card = 2 ^ (n.primeFactors.card - 1) := by
  set A := n.divisors.filter fun d ↦ μ (n / d) = 1
  set B := n.divisors.filter fun d ↦ μ (n / d) = -1
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hcard_eq : A.card = B.card := by
    have h0 : ∑ d ∈ n.divisors, μ (n / d) = 0 := sum_divisors_moebius_div hn
    rw [sum_divisors_moebius_split n (fun d ↦ μ (n / d)) fun _ _ h ↦ h] at h0
    have hA : ∑ d ∈ A, μ (n / d) = (A.card : ℤ) := by
      rw [Finset.sum_congr rfl fun d hd ↦ (mem_filter.mp hd).2]; simp [A]
    have hB : ∑ d ∈ B, μ (n / d) = -(B.card : ℤ) := by
      rw [Finset.sum_congr rfl fun d hd ↦ (mem_filter.mp hd).2]; simp [B]
    change (∑ d ∈ A, μ (n / d)) + ∑ d ∈ B, μ (n / d) = 0 at h0
    rw [hA, hB] at h0; omega
  have hunion : A ∪ B = n.divisors.filter (fun d ↦ Squarefree (n / d)) := by
    ext d; simp only [A, B, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim
      (fun ⟨hd, _⟩ ↦ ⟨hd, ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)⟩)
      (fun ⟨hd, _⟩ ↦ ⟨hd, ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)⟩),
      fun ⟨hd, hsq⟩ ↦ ?_⟩
    have hne := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
    rcases moebius_eq_one_or_neg_one_or_zero (n / d) with h | h | h
    · exact Or.inl ⟨hd, h⟩
    · exact Or.inr ⟨hd, h⟩
    · exact absurd h hne
  have hbij : (n.divisors.filter (fun d ↦ Squarefree (n / d))).card =
      (n.divisors.filter Squarefree).card :=
    Finset.card_bij (fun d _ ↦ n / d)
      (fun d hd ↦ by rw [mem_filter, Nat.mem_divisors] at hd ⊢
                     exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, by omega⟩, hd.2⟩)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by
        rw [mem_filter, Nat.mem_divisors] at hd₁ hd₂
        rw [← Nat.div_div_self hd₁.1.1 (by omega), ← Nat.div_div_self hd₂.1.1 (by omega), heq])
      (fun e he ↦ by
        rw [mem_filter, Nat.mem_divisors] at he
        exact ⟨n / e, by rw [mem_filter, Nat.mem_divisors]; exact ⟨⟨Nat.div_dvd_of_dvd he.1.1,
          by omega⟩, by rw [Nat.div_div_self he.1.1 (by omega)]; exact he.2⟩,
          Nat.div_div_self he.1.1 (by omega)⟩)
  have hsum_cards : A.card + B.card = 2 ^ n.primeFactors.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hbij,
      card_divisors_squarefree_eq n (by omega)]
  have hpf_pos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨n.minFac,
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
  have hpow : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
    conv_lhs => rw [show n.primeFactors.card = (n.primeFactors.card - 1) + 1 by omega, pow_succ']
  omega

/-- For every integer $n \ge 2$, $|\{d \mid n : \mu(n / d) = 1\}| = 2^{\omega(n) - 1}$. -/
theorem card_divisors_moebius_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (n.divisors.filter fun d ↦ μ (n / d) = 1).card = 2 ^ (n.primeFactors.card - 1) :=
  (card_divisors_moebius_pm_one hn).1

/-- For every integer $n \ge 2$, $|\{d \mid n : \mu(n / d) = -1\}| = 2^{\omega(n) - 1}$. -/
theorem card_divisors_moebius_eq_neg_one {n : ℕ} (hn : 2 ≤ n) :
    (n.divisors.filter fun d ↦ μ (n / d) = -1).card = 2 ^ (n.primeFactors.card - 1) :=
  (card_divisors_moebius_pm_one hn).2

/-- For every integer $n \ge 1$, $2^{\omega(n)} \le 2 \sqrt{n}$. -/
theorem two_pow_card_primeFactors_le_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ 2 * Real.sqrt (n : ℝ) := by
  have hnat : 4 ^ n.primeFactors.card ≤ 4 * n := by
    set S := n.primeFactors; set S' := (S.erase 2).erase 3
    have hprod_le : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    have hS'_le : 4 ^ S'.card ≤ ∏ p ∈ S', p :=
      (by simp : 4 ^ S'.card = ∏ _ ∈ S', 4) ▸ Finset.prod_le_prod fun p hp ↦ by
        have := (mem_erase.mp hp).1; have := (mem_erase.mp (mem_erase.mp hp).2).1
        have := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hp))).two_le
        omega
    by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S
    · have h3' : 3 ∈ S.erase 2 := mem_erase.mpr ⟨by decide, h3⟩
      have hcard : S.card = S'.card + 2 := by
        have := Finset.card_erase_add_one h2; have := Finset.card_erase_add_one h3'
        dsimp only [S']; omega
      have hprod : ∏ p ∈ S, p = 2 * (3 * ∏ p ∈ S', p) := by
        rw [← Finset.mul_prod_erase S (fun p ↦ p) h2,
          ← Finset.mul_prod_erase (S.erase 2) (fun p ↦ p) h3']
      rw [hcard, pow_add]; nlinarith
    · have hS'_eq : S' = S.erase 2 := Finset.erase_eq_of_notMem fun h ↦ h3 (mem_of_mem_erase h)
      have hcard : S.card = S'.card + 1 := hS'_eq ▸ (Finset.card_erase_add_one h2).symm
      have := hS'_eq ▸ (Finset.mul_prod_erase S (fun p ↦ p) h2).symm
      rw [hcard, pow_succ]; nlinarith
    · have hS'_eq : S' = S.erase 3 := by simp [S', Finset.erase_eq_of_notMem h2]
      have hcard : S.card = S'.card + 1 := hS'_eq ▸ (Finset.card_erase_add_one h3).symm
      have := hS'_eq ▸ (Finset.mul_prod_erase S (fun p ↦ p) h3).symm
      rw [hcard, pow_succ]; nlinarith
    · have hS'_eq : S' = S := by
        simp [S', Finset.erase_eq_of_notMem h2, Finset.erase_eq_of_notMem h3]
      rw [← hS'_eq] at hprod_le ⊢; omega
  have hreal : ((2 : ℝ) ^ n.primeFactors.card) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [show ((2 : ℝ) ^ n.primeFactors.card) ^ 2 = ((4 ^ n.primeFactors.card : ℕ) : ℝ) by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      show (2 * Real.sqrt (n : ℝ)) ^ 2 = ((4 * n : ℕ) : ℝ) by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; push_cast; ring]
    exact_mod_cast hnat
  nlinarith [Real.sqrt_nonneg (n : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n.primeFactors.card]

private lemma prod_le_card_add_one_mul_prod_sub_one :
    ∀ k : ℕ, ∀ S : Finset ℕ, S.card = k → (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, p ≤ (k + 1) * ∏ p ∈ S, (p - 1) := by
  intro k; induction k with
  | zero => intro S hcard _; rw [Finset.card_eq_zero.mp hcard]; simp
  | succ k ih =>
    intro S hcard hge2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne; have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_ge2 : 2 ≤ m := hge2 m hm_mem
    have hm_ge : k + 2 ≤ m := by
      have hc := Finset.card_le_card (show S ⊆ Finset.Icc 2 m from
        fun p hp ↦ Finset.mem_Icc.mpr ⟨hge2 p hp, Finset.le_max' S p hp⟩)
      rw [hcard, Nat.card_Icc] at hc; omega
    have hih := ih (S.erase m) (by have := Finset.card_erase_add_one hm_mem; omega)
      fun p hp ↦ hge2 p (mem_of_mem_erase hp)
    rw [← Finset.mul_prod_erase S _ hm_mem, ← Finset.mul_prod_erase S (fun p ↦ p - 1) hm_mem]
    have hstep : m * (k + 1) ≤ (k + 2) * (m - 1) := by have hm1 : m = (m - 1) + 1 := by omega
                                                       nlinarith
    have := Nat.mul_le_mul_left m hih
    have := Nat.mul_le_mul_right (∏ p ∈ S.erase m, (p - 1)) hstep
    nlinarith

/-- For every natural number $n$, $\frac{n}{\omega(n) + 1} \le \varphi(n)$. -/
theorem div_card_primeFactors_add_one_le_totient (n : ℕ) :
    (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) ≤ (n.totient : ℝ) := by
  have hnat : n ≤ (n.primeFactors.card + 1) * n.totient := by
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := Finset.prod_pos fun p hp ↦ by
      have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    have h1 := Nat.mul_le_mul_left n.totient (prod_le_card_add_one_mul_prod_sub_one
      n.primeFactors.card n.primeFactors rfl fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [Nat.totient_mul_prod_primeFactors n] at h1
    exact Nat.le_of_mul_le_mul_right (by linarith) hpos
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (by linarith : n ≤ n.totient * (n.primeFactors.card + 1))

/-- For every integer $n \ge 2$, $\frac{n}{\log n / \log 2 + 1} \le \varphi(n)$. -/
theorem div_log_le_totient {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (Real.log (n : ℝ) / Real.log 2 + 1) ≤ (n.totient : ℝ) := by
  have h2pow : 2 ^ n.primeFactors.card ≤ n := (by simp : 2 ^ n.primeFactors.card =
    ∏ _ ∈ n.primeFactors, 2) ▸ (Finset.prod_le_prod fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have homega_le : (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)).trans
    (div_card_primeFactors_add_one_le_totient n)

end TotientAndPrimeFactors

/-! ### Section 4: Single-Form Archimedean Lower Bound on $\log |\phi_n(\alpha, \beta)|$ -/

section ArchimedeanSingleForm

/-- Nearest $2\pi$-period integer $j_0 = \mathrm{round}(n \arg(\gamma) / (2 \pi))$. -/
noncomputable def nearestPeriodIndex (γ : ℂ) (n : ℕ) : ℤ :=
  round ((n : ℝ) * γ.arg / (2 * Real.pi))

/-- Definitional unfolding of `nearestPeriodIndex`. -/
theorem nearestPeriodIndex_def (γ : ℂ) (n : ℕ) :
    nearestPeriodIndex γ n = round ((n : ℝ) * γ.arg / (2 * Real.pi)) := by
  unfold nearestPeriodIndex; rfl

/-- At $n = 0$, `nearestPeriodIndex γ 0 = 0`. -/
@[simp, grind =]
theorem nearestPeriodIndex_zero (γ : ℂ) : nearestPeriodIndex γ 0 = 0 := by
  simp [nearestPeriodIndex_def]

/-- Upper bound $|2 \cdot \mathrm{nearestPeriodIndex}(\gamma, n)| \le n + 1$. -/
theorem abs_two_mul_nearestPeriodIndex_le (γ : ℂ) (n : ℕ) :
    (2 * nearestPeriodIndex γ n).natAbs ≤ n + 1 := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  set x : ℝ := (n : ℝ) * γ.arg / (2 * Real.pi)
  have hx_abs : |x| ≤ (n : ℝ) / 2 := by
    rw [show x = (n : ℝ) * γ.arg / (2 * Real.pi) from rfl, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos h2pi]
    calc (n : ℝ) * |γ.arg| / (2 * Real.pi)
        ≤ (n : ℝ) * Real.pi / (2 * Real.pi) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi γ) (Nat.cast_nonneg n)) h2pi.le
      _ = (n : ℝ) / 2 := by field_simp [Real.pi_pos.ne']
  have htri : |(round x : ℝ)| - |x| ≤ |x - (round x : ℝ)| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have hr : |((2 * nearestPeriodIndex γ n : ℤ) : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [nearestPeriodIndex_def]; push_cast; rw [abs_mul, abs_of_pos two_pos]
    linarith [abs_sub_round x]
  exact_mod_cast (Int.abs_eq_natAbs _ ▸ (by exact_mod_cast hr :
    |(2 * nearestPeriodIndex γ n : ℤ)| ≤ (n + 1 : ℤ)))

private lemma nearestPeriodIndex_dist_le (γ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    |γ.arg / (2 * Real.pi) - (nearestPeriodIndex γ n : ℝ) / (n : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsub : |(n : ℝ) * γ.arg / (2 * Real.pi) - (nearestPeriodIndex γ n : ℝ)| ≤ 1 / 2 :=
    abs_sub_round _
  have hmul : |γ.arg / (2 * Real.pi) - (nearestPeriodIndex γ n : ℝ) / (n : ℝ)| * |(n : ℝ)| =
      |(n : ℝ) * γ.arg / (2 * Real.pi) - (nearestPeriodIndex γ n : ℝ)| := by
    rw [← abs_mul]; congr 1; field_simp [hn_pos.ne', Real.pi_pos.ne']
  rw [abs_of_pos hn_pos] at hmul; rw [le_div_iff₀ (by positivity)]; linarith

private lemma norm_one_sub_exp_mul_I (φ : ℝ) :
    ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 * |Real.sin (φ / 2)| := by
  set w : ℂ := ((φ / 2 : ℝ) : ℂ) * Complex.I
  have h1 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : Complex.exp w * Complex.exp w = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [w]; push_cast; ring
  have hfac : (1 : ℂ) - Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp w * (-2 * Complex.I * (Real.sin (φ / 2) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin, show -((φ / 2 : ℝ) : ℂ) * Complex.I = -w by simp [w]]
    calc (1 : ℂ) - Complex.exp ((φ : ℂ) * Complex.I)
        = Complex.exp w * (Complex.exp (-w) - Complex.exp w) := by linear_combination -h1 + h2
      _ = Complex.exp w * (-2 * Complex.I * ((Complex.exp (-w) - Complex.exp w) * Complex.I / 2)) :=
          by congr 1; linear_combination (Complex.exp (-w) - Complex.exp w) * Complex.I_sq
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma sum_divisors_moebius_mul_nat (n : ℕ) :
    ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * (d : ℝ) = (n.totient : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have htot : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, (d.totient : ℝ) = (m : ℝ) :=
      fun m _ ↦ by exact_mod_cast Nat.sum_totient m
    simpa only [Nat.sum_divisorsAntidiagonal' (fun x y ↦ (μ x : ℝ) * (y : ℝ))] using
      ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp htot n hn

private lemma sum_divisors_moebius_mul_log (g : ℕ) (hg : 1 ≤ g) :
    ∑ t ∈ g.divisors, (μ (g / t) : ℝ) * Real.log (t : ℝ) = ArithmeticFunction.vonMangoldt g := by
  have hlog : ∀ m : ℕ, 0 < m →
      ∑ d ∈ m.divisors, (ArithmeticFunction.vonMangoldt d : ℝ) = Real.log (m : ℝ) :=
    fun m _ ↦ ArithmeticFunction.vonMangoldt_sum
  simpa only [Nat.sum_divisorsAntidiagonal' (fun x y ↦ (μ x : ℝ) * Real.log (y : ℝ))] using
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hlog g hg

private lemma lehmerCyclotomicComplex_ne_zero_of_div_pow_ne_one {α β : ℂ} (hβ : β ≠ 0)
    (hnt : ∀ d : ℕ, 1 ≤ d → (α / β) ^ d ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    lehmerCyclotomicComplex α β n ≠ 0 := fun h0 ↦ by
  have hdvd : lehmerCyclotomicComplex α β n ∣ ∏ d ∈ n.divisors, lehmerCyclotomicComplex α β d :=
    Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n (by omega))
  rw [prod_divisors_lehmerCyclotomicComplex_eq_sub_pow α β hn, h0, zero_dvd_iff,
    sub_eq_zero] at hdvd
  exact hnt n hn (by rw [div_pow, hdvd, div_self (pow_ne_zero n hβ)])

private lemma log_norm_lehmerCyclotomicComplex_moebius_unitCircle {α β : ℂ} (hα : 0 < ‖α‖)
    (hβα : ‖β‖ = ‖α‖) (hnt : ∀ d : ℕ, 1 ≤ d → (α / β) ^ d ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ‖lehmerCyclotomicComplex α β n‖ =
      (n.totient : ℝ) * Real.log ‖α‖ +
        ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * Real.log ‖1 - (α / β) ^ d‖ := by
  have hβ_ne : β ≠ 0 := norm_pos_iff.mp (hβα.symm ▸ hα)
  have hsum_eq : ∀ m : ℕ, 0 < m →
      ∑ d ∈ m.divisors, Real.log ‖lehmerCyclotomicComplex α β d‖ = Real.log ‖α ^ m - β ^ m‖ :=
    fun m hm ↦ by
      rw [← prod_divisors_lehmerCyclotomicComplex_eq_sub_pow α β hm, norm_prod, Real.log_prod]
      exact fun d hd ↦ norm_ne_zero_iff.mpr
        (lehmerCyclotomicComplex_ne_zero_of_div_pow_ne_one hβ_ne hnt (Nat.pos_of_mem_divisors hd))
  have hinv : ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * Real.log ‖α ^ d - β ^ d‖ =
      Real.log ‖lehmerCyclotomicComplex α β n‖ := by
    simpa only [Nat.sum_divisorsAntidiagonal' (fun x y ↦ (μ x : ℝ) * Real.log ‖α ^ y - β ^ y‖)]
      using ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum_eq n hn
  rw [← hinv, ← sum_divisors_moebius_mul_nat, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hfac : α ^ d - β ^ d = -(β ^ d * (1 - (α / β) ^ d)) := by
    rw [div_pow]; field_simp [pow_ne_zero d hβ_ne]; ring
  have h1_ne : 1 - (α / β) ^ d ≠ 0 := sub_ne_zero.mpr (hnt d (Nat.pos_of_mem_divisors hd)).symm
  rw [hfac, norm_neg, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero d hβ_ne)) (norm_ne_zero_iff.mpr h1_ne),
    norm_pow, hβα, Real.log_pow]; ring

private lemma linearForm_norm_eq_unitCircle {γ : ℂ} (hnorm : ‖γ‖ = 1) (n : ℕ) (j : ℤ) :
    ‖(n : ℂ) * Complex.log γ - ((2 * j : ℤ) : ℂ) * (Real.pi * Complex.I)‖ =
      |(n : ℝ) * γ.arg - 2 * Real.pi * (j : ℝ)| := by
  rw [Complex.log, hnorm, Real.log_one, Complex.ofReal_zero, zero_add,
    show (n : ℂ) * ((γ.arg : ℂ) * Complex.I) - ((2 * j : ℤ) : ℂ) * (Real.pi * Complex.I) =
      (((n : ℝ) * γ.arg - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

private lemma exp_mul_arg_eq_of_norm_eq_one {γ : ℂ} (hnorm : ‖γ‖ = 1) (d : ℕ) (m : ℤ) :
    γ ^ d = Complex.exp ((((d : ℝ) * γ.arg - 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hγ_ne : γ ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)
  have hlog : Complex.log γ = (γ.arg : ℂ) * Complex.I := by
    rw [Complex.log, hnorm, Real.log_one, Complex.ofReal_zero, zero_add]
  have hγ_exp : γ = Complex.exp ((γ.arg : ℂ) * Complex.I) := by rw [← hlog, Complex.exp_log hγ_ne]
  conv_lhs => rw [hγ_exp]
  rw [← Complex.exp_nat_mul, show ((d : ℂ) * ((γ.arg : ℂ) * Complex.I)) =
      ((((d : ℝ) * γ.arg - 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) +
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma jordan_chord {φ : ℝ} (hφ : |φ| ≤ Real.pi) :
    2 / Real.pi * |φ| ≤ ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  rw [norm_one_sub_exp_mul_I]
  have hhalf_eq : |φ / 2| = |φ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhalf_le : |φ / 2| ≤ Real.pi / 2 := by rw [hhalf_eq]; linarith
  have hsin_ge : 2 / Real.pi * |φ / 2| ≤ |Real.sin (φ / 2)| := by
    rcases le_or_gt 0 (φ / 2) with h | h
    · rw [abs_of_nonneg h] at hhalf_le ⊢
      exact (Real.mul_le_sin h hhalf_le).trans (le_abs_self _)
    · rw [abs_of_neg h] at hhalf_le ⊢
      have h1 := Real.mul_le_sin (by linarith) hhalf_le
      rw [Real.sin_neg] at h1; exact h1.trans (by rw [← abs_neg]; exact le_abs_self _)
  rw [hhalf_eq] at hsin_ge; linarith

private lemma log_sin_div_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ Real.pi / 2) :
    Real.log (2 / Real.pi) ≤ Real.log (Real.sin x / x) ∧ Real.log (Real.sin x / x) ≤ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  exact ⟨Real.log_le_log (by positivity) ((le_div_iff₀ hx0).mpr (Real.mul_le_sin hx0.le hx)),
    Real.log_nonpos (div_pos hsin_pos hx0).le ((div_le_one hx0).mpr (Real.sin_le hx0.le))⟩

private lemma log_one_sub_pow_of_not_dvd {γ : ℂ} (hnorm : ‖γ‖ = 1) {n d : ℕ} (hn : 2 ≤ n)
    (hd_dvd : d ∣ n) (hrd : ¬ (n / Nat.gcd n (nearestPeriodIndex γ n).natAbs) ∣ d) :
    -Real.log (n : ℝ) ≤ Real.log ‖1 - γ ^ d‖ := by
  set θ : ℝ := γ.arg; set j₀ : ℤ := nearestPeriodIndex γ n
  set g : ℕ := Nat.gcd n j₀.natAbs; set r : ℕ := n / g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hgr : g * r = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n j₀.natAbs)
  set k_d : ℤ := round ((d : ℝ) * θ / (2 * Real.pi)); set q : ℕ := n / d
  have hqd : q * d = n := Nat.div_mul_cancel hd_dvd
  have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd_dvd) (by omega)
  have hne_int : k_d * (q : ℤ) - j₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨u, hu⟩ := Nat.dvd_gcd (Nat.div_dvd_of_dvd hd_dvd) (show q ∣ j₀.natAbs by
      rw [show j₀ = k_d * (q : ℤ) by linarith, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left q _)
    exact hrd ⟨u, by rw [mul_comm]; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by
      calc q * d = n := hqd
        _ = g * r := hgr.symm
        _ = q * (u * r) := by rw [show g = n.gcd j₀.natAbs from rfl, hu]; ring)⟩
  have hdiff_ge : (1 : ℝ) / (n : ℝ) ≤ |(k_d : ℝ) / (d : ℝ) - (j₀ : ℝ) / (n : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |((k_d * (q : ℤ) - j₀ : ℤ) : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k_d * (q : ℤ) - j₀| by
        rcases abs_cases (k_d * (q : ℤ) - j₀) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    have hqn : (q : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hqd
    rw [show (k_d : ℝ) / (d : ℝ) - (j₀ : ℝ) / (n : ℝ) = ((k_d * (q : ℤ) - j₀ : ℤ) : ℝ) / (n : ℝ) by
      push_cast; field_simp [(show (d : ℝ) ≠ 0 by positivity), hn_pos.ne']; rw [← hqn]; ring,
      abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right h1 hn_pos.le
  have htri : |(k_d : ℝ) / (d : ℝ) - (j₀ : ℝ) / (n : ℝ)| ≤
      |θ / (2 * Real.pi) - (k_d : ℝ) / (d : ℝ)| + |θ / (2 * Real.pi) - (j₀ : ℝ) / (n : ℝ)| := by
    rw [show (k_d : ℝ) / (d : ℝ) - (j₀ : ℝ) / (n : ℝ) =
      -(θ / (2 * Real.pi) - (k_d : ℝ) / (d : ℝ)) + (θ / (2 * Real.pi) - (j₀ : ℝ) / (n : ℝ)) by
        ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have hdist : 1 / (2 * (n : ℝ)) ≤ |θ / (2 * Real.pi) - (k_d : ℝ) / (d : ℝ)| := by
    have : (1 : ℝ) / (n : ℝ) - 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith [nearestPeriodIndex_dist_le γ (by omega : 1 ≤ n)]
  set φ : ℝ := (d : ℝ) * θ - 2 * Real.pi * (k_d : ℝ)
  have hφ_le : |φ| ≤ Real.pi := by
    rw [show φ = (2 * Real.pi) * ((d : ℝ) * θ / (2 * Real.pi) - (k_d : ℝ)) by
      simp only [φ]; field_simp [hpi_pos.ne'], abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_sub_round ((d : ℝ) * θ / (2 * Real.pi))]
  have hφ_ge : Real.pi / (n : ℝ) ≤ |φ| := by
    rw [show φ = (2 * Real.pi * (d : ℝ)) * (θ / (2 * Real.pi) - (k_d : ℝ) / (d : ℝ)) by
      simp only [φ]; field_simp [hpi_pos.ne', (show (d : ℝ) ≠ 0 by positivity)],
      abs_mul, abs_of_pos (by positivity)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    calc Real.pi / (n : ℝ) = 2 * Real.pi * 1 * (1 / (2 * (n : ℝ))) := by field_simp [hn_pos.ne']
      _ ≤ 2 * Real.pi * (d : ℝ) * |θ / (2 * Real.pi) - (k_d : ℝ) / (d : ℝ)| := by gcongr
  have hnorm_ge : (1 : ℝ) / (n : ℝ) ≤ ‖1 - γ ^ d‖ := by
    rw [exp_mul_arg_eq_of_norm_eq_one hnorm d k_d]
    calc (1 : ℝ) / (n : ℝ) ≤ 2 / (n : ℝ) := by gcongr; norm_num
      _ = 2 / Real.pi * (Real.pi / (n : ℝ)) := by field_simp [hpi_pos.ne']
      _ ≤ 2 / Real.pi * |φ| := by gcongr
      _ ≤ ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ := jordan_chord hφ_le
  rw [← Real.log_inv]; exact Real.log_le_log (by positivity) (by rwa [inv_eq_one_div])

private lemma log_one_sub_pow_of_dvd {γ : ℂ} (hnorm : ‖γ‖ = 1) {n d : ℕ} (hn : 2 ≤ n)
    (hd_dvd : d ∣ n) (hrd : (n / Nat.gcd n (nearestPeriodIndex γ n).natAbs) ∣ d) {δ : ℝ}
    (hδ : δ = |γ.arg / (2 * Real.pi) - (nearestPeriodIndex γ n : ℝ) / (n : ℝ)|) (hδ_pos : 0 < δ) :
    Real.log ‖1 - γ ^ d‖ = Real.log (2 * Real.pi * δ) + Real.log (d : ℝ) +
      Real.log (Real.sin (Real.pi * (d : ℝ) * δ) / (Real.pi * (d : ℝ) * δ)) := by
  set j₀ : ℤ := nearestPeriodIndex γ n; set g : ℕ := Nat.gcd n j₀.natAbs; set r : ℕ := n / g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
  have hgr : g * r = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n j₀.natAbs)
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left n j₀.natAbs) (by omega)
  have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos ⟨g, by rw [mul_comm, hgr]⟩ (by omega)
  obtain ⟨t, hdt⟩ := hrd
  obtain ⟨j₁, hj₁⟩ : (g : ℤ) ∣ j₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right n j₀.natAbs)
  set m_d : ℤ := j₁ * (t : ℤ)
  have hmd_eq : (m_d : ℝ) = (j₀ : ℝ) * (d : ℝ) / (n : ℝ) := by
    have h1 : (j₀ : ℝ) = (g : ℝ) * (j₁ : ℝ) := by exact_mod_cast hj₁
    have h2 : (d : ℝ) = (r : ℝ) * (t : ℝ) := by exact_mod_cast hdt
    have h3 : (n : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hgr.symm
    simp only [m_d, Int.cast_mul, Int.cast_natCast, h1, h2, h3]
    field_simp [(show (g : ℝ) ≠ 0 by positivity), (show (r : ℝ) ≠ 0 by positivity)]
  have hδ_le : δ ≤ 1 / (2 * (n : ℝ)) := hδ ▸ nearestPeriodIndex_dist_le γ (by omega)
  have hangle : |(d : ℝ) * γ.arg - 2 * Real.pi * (m_d : ℝ)| = 2 * Real.pi * (d : ℝ) * δ := by
    rw [hmd_eq, hδ, ← abs_of_pos (show 0 < 2 * Real.pi * (d : ℝ) by positivity), ← abs_mul]
    congr 1; field_simp [hn_pos.ne', hpi_pos.ne']
  have hx_pos : 0 < Real.pi * (d : ℝ) * δ := by positivity
  have hx_le : Real.pi * (d : ℝ) * δ ≤ Real.pi / 2 := calc
    Real.pi * (d : ℝ) * δ ≤ Real.pi * (n : ℝ) * (1 / (2 * (n : ℝ))) := by gcongr
    _ = Real.pi / 2 := by field_simp [hn_pos.ne']
  have hsin_pos : 0 < Real.sin (Real.pi * (d : ℝ) * δ) :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
  have hnorm_eq : ‖1 - γ ^ d‖ = 2 * Real.sin (Real.pi * (d : ℝ) * δ) := by
    rw [exp_mul_arg_eq_of_norm_eq_one hnorm d m_d, norm_one_sub_exp_mul_I]
    have hhalf : |((d : ℝ) * γ.arg - 2 * Real.pi * (m_d : ℝ)) / 2| = Real.pi * (d : ℝ) * δ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hangle]; ring
    rcases le_or_gt 0 (((d : ℝ) * γ.arg - 2 * Real.pi * (m_d : ℝ)) / 2) with h | h
    · rw [abs_of_nonneg h] at hhalf; rw [hhalf, abs_of_pos hsin_pos]
    · rw [abs_of_neg h] at hhalf
      rw [show ((d : ℝ) * γ.arg - 2 * Real.pi * (m_d : ℝ)) / 2 = -(Real.pi * (d : ℝ) * δ) by
        linarith, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
  rw [hnorm_eq, show 2 * Real.sin (Real.pi * (d : ℝ) * δ) =
      (2 * Real.pi * δ) * (d : ℝ) * (Real.sin (Real.pi * (d : ℝ) * δ) / (Real.pi * (d : ℝ) * δ))
      by field_simp [hx_pos.ne'],
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]

private lemma sum_dvd_moebius_main {n g : ℕ} (hn : 2 ≤ n) (hg_dvd : g ∣ n) {δ : ℝ}
    (hδ_pos : 0 < δ) :
    ∑ d ∈ n.divisors.filter (fun d ↦ n / g ∣ d),
        (μ (n / d) : ℝ) * (Real.log (2 * Real.pi * δ) + Real.log (d : ℝ)) =
      if g = 1 then Real.log (2 * Real.pi * (n : ℝ) * δ) else ArithmeticFunction.vonMangoldt g := by
  set r : ℕ := n / g
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
  have hgr : g * r = n := Nat.mul_div_cancel' hg_dvd
  have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos ⟨g, by rw [mul_comm, hgr]⟩ (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbij : ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d),
        (μ (n / d) : ℝ) * (Real.log (2 * Real.pi * δ) + Real.log (d : ℝ)) =
      ∑ t ∈ g.divisors, (μ (g / t) : ℝ) *
        (Real.log (2 * Real.pi * δ) + Real.log (r : ℝ) + Real.log (t : ℝ)) := by
    refine Finset.sum_bij (fun d _ ↦ d / r) ?_ ?_ ?_ ?_
    · intro d hd; rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hd_dvd, _⟩, ⟨t, hdt⟩⟩ := hd
      rw [Nat.mem_divisors, hdt, Nat.mul_div_cancel_left t (by omega)]
      rw [← hgr, hdt, mul_comm g r] at hd_dvd
      exact ⟨(Nat.mul_dvd_mul_iff_left (by omega : 0 < r)).mp hd_dvd, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      obtain ⟨t₁, ht₁⟩ := (mem_filter.mp hd₁).2; obtain ⟨t₂, ht₂⟩ := (mem_filter.mp hd₂).2
      rw [ht₁, ht₂, Nat.mul_div_cancel_left t₁ (by omega),
        Nat.mul_div_cancel_left t₂ (by omega)] at heq; rw [ht₁, ht₂, heq]
    · intro t ht; rw [Nat.mem_divisors] at ht
      have hrt : r * t ∣ n := by rw [← hgr, mul_comm g r]; exact Nat.mul_dvd_mul_left r ht.1
      exact ⟨r * t, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrt, by omega⟩, dvd_mul_right r t⟩,
        Nat.mul_div_cancel_left t (by omega)⟩
    · intro d hd; rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hd_dvd, _⟩, ⟨t, hdt⟩⟩ := hd
      have ht_pos : 1 ≤ t := by have := Nat.pos_of_dvd_of_pos hd_dvd (by omega); nlinarith
      rw [show n / d = g / (d / r) by rw [hdt, Nat.mul_div_cancel_left t (by omega), ← hgr,
          mul_comm g r, Nat.mul_div_mul_left g t (by omega)],
        show Real.log (d : ℝ) = Real.log (r : ℝ) + Real.log ((d / r : ℕ) : ℝ) by
          rw [hdt, Nat.mul_div_cancel_left t (by omega), Nat.cast_mul,
            Real.log_mul (by positivity) (by positivity)]]; ring
  rw [hbij, show ∑ t ∈ g.divisors, (μ (g / t) : ℝ) *
        (Real.log (2 * Real.pi * δ) + Real.log (r : ℝ) + Real.log (t : ℝ)) =
      (∑ t ∈ g.divisors, (μ (g / t) : ℝ)) * (Real.log (2 * Real.pi * δ) + Real.log (r : ℝ)) +
        ∑ t ∈ g.divisors, (μ (g / t) : ℝ) * Real.log (t : ℝ) by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring, sum_divisors_moebius_mul_log g hg_pos]
  by_cases hg1 : g = 1
  · subst hg1; have hrn : r = n := by omega
    simp only [↓reduceIte, Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
      ArithmeticFunction.vonMangoldt_apply_one, add_zero, hrn]
    rw [← Real.log_mul (by positivity) hn_pos.ne']; congr 1; ring
  · have hzero : ∑ t ∈ g.divisors, (μ (g / t) : ℝ) = 0 := by
      exact_mod_cast sum_divisors_moebius_div (by omega : 2 ≤ g)
    simp [hg1, hzero]

/-- **Sharp single-form archimedean Euler-totient lower bound on $\log |\phi_n(\alpha, \beta)|$.**
For any $\alpha, \beta \in \mathbb{C}$ with $|\alpha| = |\beta| > 0$ and $(\alpha / \beta)^d \ne 1$
for all $d \ge 1$, and any $n \ge 2$, the linear-form penalty enters only when
$\gcd(|j_0|, n) = 1$. -/
theorem log_norm_lehmerCyclotomicComplex_ge_of_unitCircle_sharp {α β : ℂ} (hα : 0 < ‖α‖)
    (hβα : ‖β‖ = ‖α‖) (hnt : ∀ d : ℕ, 1 ≤ d → (α / β) ^ d ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    (n.totient : ℝ) * Real.log ‖α‖ +
      (if Nat.Coprime (nearestPeriodIndex (α / β) n).natAbs n then
        Real.log ‖(n : ℂ) * Complex.log (α / β) -
          ((2 * nearestPeriodIndex (α / β) n : ℤ) : ℂ) * (Real.pi * Complex.I)‖
      else 0) -
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) ≤
      Real.log ‖lehmerCyclotomicComplex α β n‖ := by
  set γ : ℂ := α / β
  have hnorm_γ : ‖γ‖ = 1 := by rw [norm_div, hβα, div_self hα.ne']
  set j₀ : ℤ := nearestPeriodIndex γ n; set g : ℕ := Nat.gcd n j₀.natAbs; set r : ℕ := n / g
  set δ : ℝ := |γ.arg / (2 * Real.pi) - (j₀ : ℝ) / (n : ℝ)|
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hδ_le : δ ≤ 1 / (2 * (n : ℝ)) := nearestPeriodIndex_dist_le γ (by omega)
  have hL_eq : ‖(n : ℂ) * Complex.log γ - ((2 * j₀ : ℤ) : ℂ) * (Real.pi * Complex.I)‖ =
      2 * Real.pi * (n : ℝ) * δ := by
    rw [linearForm_norm_eq_unitCircle hnorm_γ n j₀]
    have hmul_pos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
    rw [show δ = |γ.arg / (2 * Real.pi) - (j₀ : ℝ) / (n : ℝ)| from rfl,
      ← abs_of_pos hmul_pos, ← abs_mul]; congr 1; field_simp [hn_pos.ne', hpi_pos.ne']
  have hδ_pos : 0 < δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm fun h0 ↦ by
    have heq : (n : ℝ) * γ.arg - 2 * Real.pi * (j₀ : ℝ) = 0 := by
      have h1 : γ.arg / (2 * Real.pi) - (j₀ : ℝ) / (n : ℝ) = 0 := abs_eq_zero.mp h0
      have h2 : 2 * Real.pi * (n : ℝ) * (γ.arg / (2 * Real.pi) - (j₀ : ℝ) / (n : ℝ)) =
          (n : ℝ) * γ.arg - 2 * Real.pi * (j₀ : ℝ) := by field_simp [hn_pos.ne', hpi_pos.ne']
      rw [h1, mul_zero] at h2; exact h2.symm
    exact hnt n (by omega) (by rw [exp_mul_arg_eq_of_norm_eq_one hnorm_γ n j₀, heq,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]))
  rw [log_norm_lehmerCyclotomicComplex_moebius_unitCircle hα hβα hnt (by omega)]
  let E : ℕ → ℝ := fun d ↦
    if r ∣ d then
      (μ (n / d) : ℝ) * Real.log (Real.sin (Real.pi * (d : ℝ) * δ) / (Real.pi * (d : ℝ) * δ))
    else (μ (n / d) : ℝ) * Real.log ‖1 - γ ^ d‖
  have htotal_eq : ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * Real.log ‖1 - γ ^ d‖ =
      (if g = 1 then Real.log (2 * Real.pi * (n : ℝ) * δ)
        else ArithmeticFunction.vonMangoldt g) + ∑ d ∈ n.divisors, E d := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ r ∣ d)
        (fun d ↦ (μ (n / d) : ℝ) * Real.log ‖1 - γ ^ d‖),
      ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ r ∣ d) E,
      show ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), (μ (n / d) : ℝ) * Real.log ‖1 - γ ^ d‖ =
        (∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d),
          (μ (n / d) : ℝ) * (Real.log (2 * Real.pi * δ) + Real.log (d : ℝ))) +
          ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), E d by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d hd ↦ by
          rw [log_one_sub_pow_of_dvd hnorm_γ hn (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
            (mem_filter.mp hd).2 rfl hδ_pos]; simp only [E, (mem_filter.mp hd).2, ↓reduceIte]; ring,
      show ∑ d ∈ n.divisors.filter (fun d ↦ ¬ r ∣ d), (μ (n / d) : ℝ) * Real.log ‖1 - γ ^ d‖ =
        ∑ d ∈ n.divisors.filter (fun d ↦ ¬ r ∣ d), E d from
        Finset.sum_congr rfl fun d hd ↦ by simp only [E, (mem_filter.mp hd).2, ↓reduceIte],
      sum_dvd_moebius_main hn (Nat.gcd_dvd_left n j₀.natAbs) hδ_pos]; ring
  have hmain_ge : (if Nat.Coprime j₀.natAbs n then
        Real.log ‖(n : ℂ) * Complex.log γ - ((2 * j₀ : ℤ) : ℂ) * (Real.pi * Complex.I)‖
      else 0) ≤ (if g = 1 then Real.log (2 * Real.pi * (n : ℝ) * δ)
        else ArithmeticFunction.vonMangoldt g) := by
    split_ifs with h1 h2 h3
    · rw [hL_eq]
    · exact absurd (Nat.coprime_comm.mp h1) h2
    · exact absurd (Nat.coprime_comm.mpr h3) h1
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hx_bound : ∀ d ∈ n.divisors, 0 < Real.pi * (d : ℝ) * δ ∧
      Real.pi * (d : ℝ) * δ ≤ Real.pi / 2 := fun d hd ↦ by
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
    exact ⟨by positivity, calc Real.pi * (d : ℝ) * δ
      ≤ Real.pi * (n : ℝ) * (1 / (2 * (n : ℝ))) := by gcongr
      _ = Real.pi / 2 := by field_simp [hn_pos.ne']⟩
  have hE_ge_one : ∀ d ∈ n.divisors, μ (n / d) = 1 → -Real.log (n : ℝ) ≤ E d := fun d hd hμ1 ↦ by
    by_cases hrd : r ∣ d
    · simp only [E, hrd, ↓reduceIte, hμ1, Int.cast_one, one_mul]
      have h2pi : (1 : ℝ) / (n : ℝ) ≤ 2 / Real.pi := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_le_div_iff₀ hn_pos hpi_pos]; linarith [Real.pi_lt_four]
      have hlog_le : -Real.log (n : ℝ) ≤ Real.log (2 / Real.pi) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by positivity) (by rw [inv_eq_one_div]; exact h2pi)
      exact hlog_le.trans (log_sin_div_bounds (hx_bound d hd).1 (hx_bound d hd).2).1
    · simp only [E, hrd, ↓reduceIte, hμ1, Int.cast_one, one_mul]
      exact log_one_sub_pow_of_not_dvd hnorm_γ hn (Nat.mem_divisors.mp hd).1 hrd
  have hE_ge_neg_one : ∀ d ∈ n.divisors, μ (n / d) = -1 → -Real.log 2 ≤ E d := fun d hd hμm1 ↦ by
    by_cases hrd : r ∣ d
    · simp only [E, hrd, ↓reduceIte, hμm1, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      linarith [(log_sin_div_bounds (hx_bound d hd).1 (hx_bound d hd).2).2, Real.log_pos one_lt_two]
    · simp only [E, hrd, ↓reduceIte, hμm1, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
      have hnorm_le : ‖1 - γ ^ d‖ ≤ 2 := (norm_sub_le _ _).trans (by
        rw [norm_one, norm_pow, hnorm_γ, one_pow]; norm_num)
      linarith [Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hnt d hd_pos).symm)) hnorm_le]
  have hE_sum : -((2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) ≤
      ∑ d ∈ n.divisors, E d := by
    rw [sum_divisors_moebius_split n E fun d _ hμ0 ↦ by simp [E, hμ0]]
    have hA_ge : (2 : ℝ) ^ (n.primeFactors.card - 1) * (-Real.log (n : ℝ)) ≤
        ∑ d ∈ n.divisors.filter fun d ↦ μ (n / d) = 1, E d := by
      rw [← show ((n.divisors.filter fun d ↦ μ (n / d) = 1).card : ℝ) =
        (2 : ℝ) ^ (n.primeFactors.card - 1) by exact_mod_cast card_divisors_moebius_eq_one hn]
      simpa using Finset.sum_le_sum fun d hd ↦ hE_ge_one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
    have hB_ge : (2 : ℝ) ^ (n.primeFactors.card - 1) * (-Real.log 2) ≤
        ∑ d ∈ n.divisors.filter fun d ↦ μ (n / d) = -1, E d := by
      rw [← show ((n.divisors.filter fun d ↦ μ (n / d) = -1).card : ℝ) =
        (2 : ℝ) ^ (n.primeFactors.card - 1) by exact_mod_cast card_divisors_moebius_eq_neg_one hn]
      simpa using Finset.sum_le_sum fun d hd ↦
        hE_ge_neg_one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
    linarith
  rw [htotal_eq]; linarith

/-- **Uniform single-form archimedean Euler-totient lower bound on $\log |\phi_n(\alpha, \beta)|$.**
Combines both coprimality branches of `log_norm_lehmerCyclotomicComplex_ge_of_unitCircle_sharp`. -/
theorem log_norm_lehmerCyclotomicComplex_ge_of_unitCircle {α β : ℂ} (hα : 0 < ‖α‖)
    (hβα : ‖β‖ = ‖α‖) (hnt : ∀ d : ℕ, 1 ≤ d → (α / β) ^ d ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    (n.totient : ℝ) * Real.log ‖α‖ +
      min 0 (Real.log ‖(n : ℂ) * Complex.log (α / β) -
        ((2 * nearestPeriodIndex (α / β) n : ℤ) : ℂ) * (Real.pi * Complex.I)‖) -
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) ≤
      Real.log ‖lehmerCyclotomicComplex α β n‖ := by
  have hsharp := log_norm_lehmerCyclotomicComplex_ge_of_unitCircle_sharp hα hβα hnt hn
  split_ifs at hsharp with hcop
  · linarith [min_le_right 0 (Real.log ‖(n : ℂ) * Complex.log (α / β) -
      ((2 * nearestPeriodIndex (α / β) n : ℤ) : ℂ) * (Real.pi * Complex.I)‖)]
  · linarith [min_le_left 0 (Real.log ‖(n : ℂ) * Complex.log (α / β) -
      ((2 * nearestPeriodIndex (α / β) n : ℤ) : ℂ) * (Real.pi * Complex.I)‖)]

/-- **Logarithmic-form reduction from $|\phi_n(\alpha, \beta)| \le n$.** Reduces
$|\phi_n(\alpha, \beta)| \le n$ in the unit-circle regime to an exponential upper bound on a
single nonzero linear form $\|n \log(\alpha / \beta) - k \pi i\|$ with $|k| \le n + 1$. -/
theorem exists_linearForm_le_of_norm_lehmerCyclotomicComplex_le {α β : ℂ} (hα : 0 < ‖α‖)
    (hβα : ‖β‖ = ‖α‖) (hnt : ∀ d : ℕ, 1 ≤ d → (α / β) ^ d ≠ 1) {n : ℕ} (hn : 2 ≤ n)
    (hphi : ‖lehmerCyclotomicComplex α β n‖ ≤ (n : ℝ))
    (hpos : Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
      (Real.log (n : ℝ) + Real.log 2) < (n.totient : ℝ) * Real.log ‖α‖) :
    ∃ k : ℤ, k.natAbs ≤ n + 1 ∧
      0 < ‖(n : ℂ) * Complex.log (α / β) - (k : ℂ) * (Real.pi * Complex.I)‖ ∧
      ‖(n : ℂ) * Complex.log (α / β) - (k : ℂ) * (Real.pi * Complex.I)‖ ≤
        Real.exp (-((n.totient : ℝ) * Real.log ‖α‖ - Real.log (n : ℝ) -
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2))) := by
  set j₀ : ℤ := nearestPeriodIndex (α / β) n; set k₀ : ℤ := 2 * j₀
  have hnorm_γ : ‖α / β‖ = 1 := by rw [norm_div, hβα, div_self hα.ne']
  have hL_pos : 0 < ‖(n : ℂ) * Complex.log (α / β) - (k₀ : ℂ) * (Real.pi * Complex.I)‖ := by
    rw [linearForm_norm_eq_unitCircle hnorm_γ n j₀]
    exact abs_pos.mpr fun h0 ↦ hnt n (by omega) (by rw [exp_mul_arg_eq_of_norm_eq_one hnorm_γ n j₀,
      h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero])
  have hlog_phi : Real.log ‖lehmerCyclotomicComplex α β n‖ ≤ Real.log (n : ℝ) := Real.log_le_log
    (norm_pos_iff.mpr (lehmerCyclotomicComplex_ne_zero_of_div_pow_ne_one
      (norm_pos_iff.mp (hβα.symm ▸ hα)) hnt (by omega))) hphi
  have hlower := log_norm_lehmerCyclotomicComplex_ge_of_unitCircle hα hβα hnt hn
  refine ⟨k₀, abs_two_mul_nearestPeriodIndex_le (α / β) n, hL_pos, ?_⟩
  rw [← Real.exp_log hL_pos]; refine Real.exp_le_exp.mpr ?_
  rcases le_total 0 (Real.log ‖(n : ℂ) * Complex.log (α / β) -
      (k₀ : ℂ) * (Real.pi * Complex.I)‖) with h | h
  · rw [min_eq_left h] at hlower; linarith
  · rw [min_eq_right h] at hlower; linarith

/-- **Logarithmic-form reduction for complex Lehmer pairs without primitive prime divisors.**
Combines `exists_linearForm_le_of_norm_lehmerCyclotomicComplex_le` with
`norm_lehmerCyclotomicComplex_le_of_no_primitiveDivisor`. -/
theorem exists_linearForm_le_of_no_primitiveDivisor {ζ η : ℂ} {c₁ c₂ : ℤ}
    [hP : IsLehmerPair ζ η c₁ c₂] (hneg : c₁ * (c₁ - 4 * c₂) < 0)
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j)
    (hpos : Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
      (Real.log (n : ℝ) + Real.log 2) < (n.totient : ℝ) * Real.log ‖ζ‖) :
    ∃ k : ℤ, k.natAbs ≤ n + 1 ∧
      0 < ‖(n : ℂ) * Complex.log (ζ / η) - (k : ℂ) * (Real.pi * Complex.I)‖ ∧
      ‖(n : ℂ) * Complex.log (ζ / η) - (k : ℂ) * (Real.pi * Complex.I)‖ ≤
        Real.exp (-((n.totient : ℝ) * Real.log ‖ζ‖ - Real.log (n : ℝ) -
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2))) :=
  exists_linearForm_le_of_norm_lehmerCyclotomicComplex_le
    (lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) (sqrt_two_le_norm_zeta_of_mul_disc_neg η hneg))
    (norm_eta_eq_norm_zeta_of_mul_disc_neg (ζ := ζ) (η := η) hneg).1
    (fun _ hd ↦ hP.div_pow_ne_one hd) (by omega)
    (norm_lehmerCyclotomicComplex_le_of_no_primitiveDivisor hn5 hn6 hno) hpos

end ArchimedeanSingleForm

/-! ### Non-vacuity and Sharpness Witnesses -/

section Witnesses

-- Non-vacuity and sharpness witnesses for Sections 2 and 3.
example :
    lehmerHeightLowerBound (minpoly ℚ (2 : ℂ)).natDegree ≤ NumberField.absLogHeight₁ (2 : ℂ) ∧
      0 < lehmerHeightLowerBound 1 ∧ 0 < lehmerHeightLowerBound 2 ∧
      0 < lehmerHeightLowerBound 3 ∧ ‖Complex.I‖ = 1 ∧ Complex.I ^ 4 = 1 ∧
      NumberField.absLogHeight₁ Complex.I < Real.log 2 / 2 := by
  have halg2 : IsAlgebraic ℚ (2 : ℂ) := ⟨X - C 2, (monic_X_sub_C _).ne_zero, by simp⟩
  have hnot2 : ∀ m : ℕ, 0 < m → (2 : ℂ) ^ m ≠ 1 := fun m hm hpow ↦ by
    have hnorm := congrArg norm hpow; rw [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
    linarith [one_lt_pow₀ (one_lt_two : (1 : ℝ) < 2) hm.ne']
  have h4 : Complex.I ^ 4 = 1 := by norm_num
  have halgI : IsAlgebraic ℚ Complex.I :=
    ⟨X ^ 2 + 1, fun h ↦ by have := congrArg (eval 0) h; norm_num at this, by simp⟩
  have hh0 : NumberField.absLogHeight₁ Complex.I = 0 := by
    have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (x := Complex.I)
    rw [(TauCeti.mahlerMeasure_eq_one_iff halgI).mpr (Or.inr ⟨4, by decide, h4⟩),
      Real.log_one] at hlog
    have := minpoly.natDegree_pos (isAlgebraic_iff_isIntegral.mp halgI)
    exact (mul_eq_zero.mp hlog.symm).resolve_left (by positivity)
  exact ⟨lehmerHeightLowerBound_le_absLogHeight halg2 (by norm_num) hnot2,
    lehmerHeightLowerBound_pos (by decide), lehmerHeightLowerBound_pos (by decide),
    lehmerHeightLowerBound_pos (by decide), Complex.norm_I, h4,
    by rw [hh0]; exact div_pos (Real.log_pos one_lt_two) two_pos⟩

example :
    ((6 : ℕ).divisors.filter fun d ↦ μ (6 / d) = 1).card = 2 ∧
      ((6 : ℕ).divisors.filter fun d ↦ μ (6 / d) = -1).card = 2 ∧
      (2 : ℝ) ^ (6 : ℕ).primeFactors.card ≤ 2 * Real.sqrt (6 : ℝ) ∧
      (6 : ℝ) / (((6 : ℕ).primeFactors.card : ℝ) + 1) ≤ ((6 : ℕ).totient : ℝ) ∧
      (6 : ℝ) / (Real.log (6 : ℝ) / Real.log 2 + 1) ≤ ((6 : ℕ).totient : ℝ) := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]; decide
  have hpf_card : (6 : ℕ).primeFactors.card = 2 := by rw [hpf]; decide
  exact ⟨by simpa [hpf_card] using card_divisors_moebius_eq_one (n := 6) (by decide),
    by simpa [hpf_card] using card_divisors_moebius_eq_neg_one (n := 6) (by decide),
    two_pow_card_primeFactors_le_two_mul_sqrt (by decide),
    div_card_primeFactors_add_one_le_totient 6, div_log_le_totient (by decide)⟩

-- Non-vacuity witness for Sections 1 and 4: `((1 + i√7) / 2, (1 - i√7) / 2, 1, 2)`.
example :
    ∃ ζ η : ℂ, IsLehmerPair ζ η 1 2 ∧ (minpoly ℚ (ζ / η)).natDegree = 2 ∧
      TauCeti.mahlerMeasure (ζ / η) = 2 ∧ NumberField.absLogHeight₁ (ζ / η) = Real.log ‖ζ‖ ∧
      (2 * nearestPeriodIndex (ζ / η) 5).natAbs ≤ 6 := by
  let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
  let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
  have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hadd : (ζ + η) ^ 2 = ((1 : ℤ) : ℂ) := by
    rw [show ζ + η = 1 by simp only [ζ, η]; push_cast; ring]; norm_num
  have hmul : ζ * η = ((2 : ℤ) : ℂ) := by
    rw [show ζ * η = (1 - Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2) / 4 by
      simp only [ζ, η]; push_cast; ring, Complex.I_sq, h7]; norm_num
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by
    rw [← show starRingEnd ℂ ζ = η by
      simp only [ζ, η, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring, Complex.norm_conj]
  have hnt : ∀ {m : ℕ}, 1 ≤ m → (ζ / η) ^ m ≠ 1 := fun {m} hm hpow ↦ by
    have hη_ne : η ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; norm_num at hmul
    have hγ_quad : (ζ / η) ^ 2 + (3 / 2 : ℂ) * (ζ / η) + 1 = 0 := by
      have hsum_sq : ζ ^ 2 + η ^ 2 = -3 := by
        rw [show ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) by ring, hadd, hmul]; norm_num
      field_simp [hη_ne]; linear_combination 2 * hsum_sq + 3 * hmul
    let Q : ℚ[X] := C 1 * X ^ 2 + C (3 / 2 : ℚ) * X + C 1
    have hQ_deg : Q.natDegree = 2 := natDegree_quad one_ne_zero
    have hQ_monic : Q.Monic := by
      rw [Polynomial.Monic, leadingCoeff, hQ_deg]
      simp only [Q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
    have hQ_root : aeval (ζ / η) Q = 0 := by
      simpa only [Q, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_ratCast,
        Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, one_mul] using hγ_quad
    have hint_int : IsIntegral ℤ (ζ / η) :=
      ⟨X ^ m - 1, monic_X_pow_sub_C _ (by omega), by simp [hpow]⟩
    have hint_rat : IsIntegral ℚ (ζ / η) := hint_int.tower_top
    have hdvd : minpoly ℚ (ζ / η) ∣ Q := minpoly.dvd ℚ (ζ / η) hQ_root
    have hdeg_le : (minpoly ℚ (ζ / η)).natDegree ≤ 2 :=
      hQ_deg ▸ natDegree_le_of_dvd hdvd hQ_monic.ne_zero
    have hdeg_pos : 1 ≤ (minpoly ℚ (ζ / η)).natDegree := minpoly.natDegree_pos hint_rat
    by_cases hd1 : (minpoly ℚ (ζ / η)).natDegree = 1
    · obtain ⟨q, hγ_rat⟩ := eq_ratCast_of_natDegree_minpoly_eq_one hint_rat hd1
      have hγ_eq : ζ / η = ((-3 : ℂ) + Complex.I * Real.sqrt 7) / 4 := (div_eq_iff hη_ne).mpr <| by
        rw [show ((-3 : ℂ) + Complex.I * Real.sqrt 7) / 4 * η = (1 + Complex.I * Real.sqrt 7) / 2 -
            (1 / 8 : ℂ) * (Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 + 7) by
          simp only [η]; push_cast; ring, Complex.I_sq, h7]; simp only [ζ]; push_cast; ring
      have him := congrArg Complex.im (hγ_rat.symm.trans hγ_eq); simp [Complex.div_ofNat_im] at him
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
    · have hmap_eq : (minpoly ℤ (ζ / η)).map (algebraMap ℤ ℚ) = Q := by
        rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint_int,
          (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_rat) hQ_monic hdvd
            (by omega)).symm]
      have hc1 := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hmap_eq
      simp only [Q, coeff_map, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        OfNat.one_ne_ofNat, one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero,
        eq_intCast] at hc1
      have : 2 * (minpoly ℤ (ζ / η)).coeff 1 = 3 := by
        exact_mod_cast (by linarith : (2 : ℚ) * ((minpoly ℤ (ζ / η)).coeff 1 : ℚ) = 3)
      omega
  have hP : IsLehmerPair ζ η 1 2 :=
    ⟨hadd, hmul, by decide, by decide, by decide, hnorm_eq.le, fun hm ↦ hnt hm⟩
  have hneg : (1 : ℤ) * (1 - 4 * 2) < 0 := by decide
  exact ⟨ζ, η, hP, @natDegree_minpoly_zeta_div_eta_eq_two ζ η 1 2 hP hneg,
    by simpa using @mahlerMeasure_zeta_div_eta_eq ζ η 1 2 hP hneg,
    @absLogHeight_zeta_div_eta_eq ζ η 1 2 hP hneg, abs_two_mul_nearestPeriodIndex_le (ζ / η) 5⟩

end Witnesses

end PaperLib.NumberTheory.LucasLehmer
