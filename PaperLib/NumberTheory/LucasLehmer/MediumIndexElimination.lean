/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LucasLehmer.IntrinsicDivisor
public import PaperLib.NumberTheory.Cyclotomic.CosineMinpoly
public import PaperLib.NumberTheory.Diophantine.BinaryForm.Cubic
public import PaperLib.NumberTheory.Diophantine.BinaryForm.Quartic

import PaperLib.NumberTheory.Diophantine.LjunggrenQuartic
import PaperLib.NumberTheory.Diophantine.PellQuarticGap
import PaperLib.NumberTheory.Diophantine.TzanakisCubic
import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Int.Basic

/-!
# Cyclotomic Binary Forms, Thue and Elliptic Reductions, and Medium-Index Elimination

Following Bilu–Hanrot–Voutier (*J. Reine Angew. Math.* **539** (2001), 75–122, §§4–6), this module
develops under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the general
homogeneous cyclotomic binary Thue form $F_n(u, v)$, explicit cubic and quartic cyclotomic forms
for $\varphi(n) \in \{6, 8\}$, and unconditional medium-index primitive divisor eliminations:

1. **General cyclotomic binary Thue form**: `cyclotomicBinaryForm` ($F_n(u, v)$ of degree
   $\varphi(n)/2$), homogeneity (`cyclotomicBinaryForm_homog`), Lehmer evaluation
   $\phi_n(c_1, c_2) = F_n(c_1 - 2 c_2, c_2)$ ($n \ge 3$), odd-doubling symmetry
   `cyclotomicBinaryForm_two_mul_of_odd`, and `thue_reduction_of_no_primitiveDivisor`.
2. **Explicit cubic and quartic forms ($\varphi(n) \in \{6, 8\}$)**: concrete
   `PaperLib.BinaryCubicForm ℤ` forms for $n \in \{7, 9, 14, 18\}$ (discriminants $49$ and $81$),
   `PaperLib.BinaryQuarticForm ℤ` forms for $n \in \{15, 16, 20, 24, 30\}$, and exact evaluations
   `lehmerCyclotomicInt_{seven,nine,fourteen,eighteen,fifteen,sixteen,twenty,twentyFour,thirty}`.
3. **Unconditional eliminations**: complete elimination at $n = 16$
   (`exists_primitiveDivisor_sixteen`, `exists_isLucasPrimitiveDivisor_sixteen`); complete
   classification of $8$-defective Lucas pairs with $P > 0$ (`(1, 2)`, `(2, 7)`); complete
   unit-case classification at $n = 9, 18$ via Ljunggren–Tzanakis's cubic Thue equation; and
   modular/quartic eliminations at $n \in \{10, 12, 20, 24\}$.

## References

* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Sections 4–6.
  DOI: `10.1515/crll.2001.080`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, 2003.
  DOI: `10.1090/surv/104`.
* N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, London Mathematical Society
  Student Texts **41**, Cambridge University Press, 1998.
  DOI: `10.1017/CBO9781107359994`.
* H. Cohen, *Number Theory, Volume I: Tools and Diophantine Equations*, Graduate Texts in
  Mathematics **239**, Springer, 2007. DOI: `10.1007/978-0-387-49923-9`.
-/

public section

namespace PaperLib.NumberTheory.LucasLehmer

open Finset Polynomial

/-! ### Section 1: General Cyclotomic Binary Thue Form -/

section CyclotomicBinaryForm

/-- The homogeneous cyclotomic binary Thue form $F_n(u, v)$ of degree $\varphi(n) / 2$ attached to
the cosine minimal polynomial $P_n = \mathrm{twoCosMinpolyInt}\ n \in \mathbb{Z}[X]$. -/
noncomputable def cyclotomicBinaryForm (n : ℕ) (u v : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n.totient / 2 + 1),
    (PaperLib.Cyclotomic.twoCosMinpolyInt n).coeff k * u ^ k * v ^ (n.totient / 2 - k)

/-- Definitional expansion of `cyclotomicBinaryForm`. -/
lemma cyclotomicBinaryForm_def (n : ℕ) (u v : ℤ) :
    cyclotomicBinaryForm n u v =
      ∑ k ∈ Finset.range (n.totient / 2 + 1),
        (PaperLib.Cyclotomic.twoCosMinpolyInt n).coeff k * u ^ k * v ^ (n.totient / 2 - k) := by
  unfold cyclotomicBinaryForm; rfl

/-- Homogeneity of `cyclotomicBinaryForm`: for all $n \in \mathbb{N}$ and $t, u, v \in \mathbb{Z}$,
$F_n(t u, t v) = t^{\varphi(n) / 2} F_n(u, v)$. -/
theorem cyclotomicBinaryForm_homog (n : ℕ) (t u v : ℤ) :
    cyclotomicBinaryForm n (t * u) (t * v) = t ^ (n.totient / 2) * cyclotomicBinaryForm n u v := by
  rw [cyclotomicBinaryForm_def, cyclotomicBinaryForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ n.totient / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : t ^ k * t ^ (n.totient / 2 - k) = t ^ (n.totient / 2) := by
    rw [← pow_add, Nat.add_sub_cancel' hkm]
  rw [mul_pow, mul_pow]
  linear_combination
    (PaperLib.Cyclotomic.twoCosMinpolyInt n).coeff k * u ^ k * v ^ (n.totient / 2 - k) * hpow

private lemma isLehmerPair_roots_ne_zero {ζ η : ℂ} {c₁ c₂ : ℤ} [hP : IsLehmerPair ζ η c₁ c₂] :
    ζ ≠ 0 ∧ η ≠ 0 := by
  have hprod : ζ * η ≠ 0 := by
    rw [hP.mul_eq]
    exact Int.cast_ne_zero.mpr hP.c2_ne_zero
  exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

private lemma isLehmerPair_disc_ne_zero {ζ η : ℂ} {c₁ c₂ : ℤ} [hP : IsLehmerPair ζ η c₁ c₂] :
    c₁ - 4 * c₂ ≠ 0 := by
  intro h0
  have hsub_sq : (ζ - η) ^ 2 = 0 := by
    have h1 : (ζ - η) ^ 2 = (ζ + η) ^ 2 - 4 * (ζ * η) := by ring
    rw [h1, hP.add_sq_eq, hP.mul_eq]
    exact_mod_cast h0
  have hζeq : ζ = η := sub_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
  have hη : η ≠ 0 := (isLehmerPair_roots_ne_zero (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)).2
  exact hP.div_pow_ne_one (m := 1) le_rfl (by rw [pow_one, hζeq, div_self hη])

private lemma two_le_natAbs_c2_of_mul_disc_neg {ζ η : ℂ} {c₁ c₂ : ℤ}
    [hP : IsLehmerPair ζ η c₁ c₂] (hneg : c₁ * (c₁ - 4 * c₂) < 0) :
    (c₁ - 2 * c₂).natAbs < 2 * c₂.natAbs ∧ 2 ≤ c₂.natAbs := by
  have hsq : (c₁ - 2 * c₂) ^ 2 < (2 * c₂) ^ 2 := by nlinarith
  have hlt : (c₁ - 2 * c₂).natAbs < 2 * c₂.natAbs := by
    by_contra hge; push Not at hge
    have hpow : (2 * c₂.natAbs) ^ 2 ≤ (c₁ - 2 * c₂).natAbs ^ 2 := Nat.pow_le_pow_left hge 2
    zify at hpow; rw [mul_pow, sq_abs, sq_abs] at hpow; linarith
  refine ⟨hlt, ?_⟩
  by_contra hv
  have hc2_pos : 0 < c₂.natAbs := Int.natAbs_pos.mpr hP.c2_ne_zero
  obtain ⟨hζ, hη⟩ := isLehmerPair_roots_ne_zero (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
  set z : ℂ := ζ / η
  have hz : z ≠ 0 := div_ne_zero hζ hη
  have hz_sum : z + z⁻¹ = ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) := by
    have hc2C : (c₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP.c2_ne_zero
    have hadd : ζ ^ 2 + η ^ 2 = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by
      push_cast; linear_combination hP.add_sq_eq - 2 * hP.mul_eq
    have hprod : ζ * η = (c₂ : ℂ) := hP.mul_eq
    dsimp only [z]; field_simp [hζ, hη, hc2C]
    linear_combination hadd * (c₂ : ℂ) - ((c₁ - 2 * c₂ : ℤ) : ℂ) * hprod
  have hz_quad : z ^ 2 - (((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ)) * z + 1 = 0 := by
    have := congrArg (fun w : ℂ ↦ w * z) hz_sum
    rw [add_mul, inv_mul_cancel₀ hz] at this; linear_combination this
  have hs_cases : c₁ - 2 * c₂ = -1 ∨ c₁ - 2 * c₂ = 0 ∨ c₁ - 2 * c₂ = 1 := by omega
  have hc2_cases : c₂ = 1 ∨ c₂ = -1 := by omega
  have hz12 : z ^ 12 = 1 := by
    have hcases : ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) = 0 ∨
        ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) = 1 ∨
        ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) = -1 := by
      rcases hs_cases with h | h | h <;> rcases hc2_cases with h2 | h2 <;>
        rw [h, h2] <;> norm_num
    rcases hcases with hs | hs | hs
    · rw [hs, zero_mul, sub_zero] at hz_quad
      have hz2 : z ^ 2 = -1 := by linear_combination hz_quad
      rw [show z ^ 12 = (z ^ 2) ^ 6 by ring, hz2]; norm_num
    · rw [hs, one_mul] at hz_quad
      have hz3 : z ^ 3 = -1 := by linear_combination (z + 1) * hz_quad
      rw [show z ^ 12 = (z ^ 3) ^ 4 by ring, hz3]; norm_num
    · rw [hs] at hz_quad
      have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz_quad
      rw [show z ^ 12 = (z ^ 3) ^ 4 by ring, hz3]; norm_num
  exact hP.div_pow_ne_one (m := 12) (by omega) hz12

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Exact binary-form identity for integer cyclotomic Lehmer numbers: for every Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every $n \ge 3$, $\phi_n(c_1, c_2) = F_n(c_1 - 2 c_2, c_2)$. -/
theorem cyclotomicBinaryForm_eq_lehmerCyclotomicInt [hP : IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn : 3 ≤ n) :
    lehmerCyclotomicInt c₁ c₂ n = cyclotomicBinaryForm n (c₁ - 2 * c₂) c₂ := by
  apply Int.cast_injective (α := ℂ)
  rw [IsLehmerPair.cast_lehmerCyclotomicInt ζ η c₁ c₂ hn]
  obtain ⟨hζ, hη⟩ := isLehmerPair_roots_ne_zero (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂)
  rw [lehmerCyclotomicComplex_eq_pow_mul_eval_cyclotomic hη (by omega)]
  set m : ℕ := n.totient / 2
  have h2m : 2 * m = n.totient := by
    rcases Nat.totient_even (by omega : 2 < n) with ⟨k, hk⟩; omega
  have hn2 : 2 < n := by omega
  have hPdeg : (PaperLib.Cyclotomic.twoCosMinpolyInt n).natDegree = m :=
    PaperLib.Cyclotomic.natDegree_twoCosMinpolyInt hn2
  have hlift : weilLiftPoly 1 m (PaperLib.Cyclotomic.twoCosMinpolyInt n) = cyclotomic n ℤ :=
    PaperLib.Cyclotomic.weilLiftPoly_twoCosMinpolyInt hn2
  have heval_cyc : (cyclotomic n ℂ).eval (ζ / η) = aeval (ζ / η) (cyclotomic n ℤ) := by
    rw [← Polynomial.map_cyclotomic_int n ℂ, Polynomial.aeval_def, Polynomial.eval_map]; rfl
  rw [heval_cyc, ← hlift, aeval_weilLiftPoly 1 m hPdeg.le (div_ne_zero hζ hη)]
  have hlead : η ^ n.totient * (ζ / η) ^ m = (c₂ : ℂ) ^ m := by
    rw [← h2m, div_pow, ← hP.mul_eq]; field_simp [hη]; ring
  have harg : ζ / η + (1 : ℂ) / (ζ / η) = ((c₁ - 2 * c₂ : ℤ) : ℂ) / (c₂ : ℂ) := by
    have hc2C : (c₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP.c2_ne_zero
    have hadd : ζ ^ 2 + η ^ 2 = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by
      push_cast; linear_combination hP.add_sq_eq - 2 * hP.mul_eq
    have hprod : ζ * η = (c₂ : ℂ) := hP.mul_eq
    field_simp [hζ, hη, hc2C]
    linear_combination hadd * (c₂ : ℂ) - ((c₁ - 2 * c₂ : ℤ) : ℂ) * hprod
  rw [← mul_assoc, hlead, Nat.cast_one, harg,
    Polynomial.aeval_eq_sum_range' (n := m + 1) (by omega :
      (PaperLib.Cyclotomic.twoCosMinpolyInt n).natDegree < m + 1),
    cyclotomicBinaryForm_def, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc2C : (c₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hP.c2_ne_zero
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat]
  rw [div_pow, show (c₂ : ℂ) ^ m = (c₂ : ℂ) ^ k * (c₂ : ℂ) ^ (m - k) by
    rw [← pow_add, Nat.add_sub_cancel' hkm]]
  field_simp [hc2C]
  ring

private lemma coeff_comp_neg_X_rat (p : ℚ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℚ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' generalizing k with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
  | monomial m a =>
    rw [monomial_comp, neg_pow, ← C_mul_X_pow_eq_monomial,
      show (-1 : ℚ[X]) ^ m = C ((-1 : ℚ) ^ m) by simp, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

/-- Odd-doubling symmetry of `cyclotomicBinaryForm`: for every odd $n \ge 3$ and all
$u, v \in \mathbb{Z}$, $F_{2 n}(u, v) = (-1)^{\varphi(n) / 2} F_n(-u, v)$. -/
theorem cyclotomicBinaryForm_two_mul_of_odd {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (u v : ℤ) :
    cyclotomicBinaryForm (2 * n) u v =
      (-1) ^ (n.totient / 2) * cyclotomicBinaryForm n (-u) v := by
  have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
    rcases hn_odd with ⟨r, rfl⟩; omega
  have htot : (2 * n).totient = n.totient := by
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hpsi := PaperLib.Cyclotomic.lehmerPsi_two_mul_of_odd ℚ hn_odd (by omega)
  have hdeg : (PaperLib.Cyclotomic.lehmerPsi ℤ n).natDegree = n.totient / 2 :=
    PaperLib.Cyclotomic.natDegree_lehmerPsi ℤ (by omega)
  rw [hdeg, PaperLib.Cyclotomic.lehmerPsi_def, PaperLib.Cyclotomic.lehmerPsi_def] at hpsi
  have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (C (2⁻¹ : ℚ) * X)) hpsi
  have h2C : (2 : ℚ[X]) = C (2 : ℚ) := (map_ofNat C 2).symm
  have hcancel : (2 * X : ℚ[X]).comp (C (2⁻¹ : ℚ) * X) = X := by
    rw [mul_comp, h2C, C_comp, X_comp, ← mul_assoc, ← C_mul]; norm_num
  have hcancel_neg : (2 * X : ℚ[X]).comp ((-X).comp (C (2⁻¹ : ℚ) * X)) = -X := by
    rw [neg_comp, X_comp, mul_comp, h2C, C_comp, X_comp, mul_neg, ← mul_assoc, ← C_mul]; norm_num
  have hpolyQ :
      (PaperLib.Cyclotomic.twoCosMinpolyInt (2 * n)).map (algebraMap ℤ ℚ) =
        C ((-1 : ℚ) ^ (n.totient / 2)) *
          ((PaperLib.Cyclotomic.twoCosMinpolyInt n).map (algebraMap ℤ ℚ)).comp (-X) := by
    rw [comp_assoc, hcancel, comp_X, mul_comp, C_comp, comp_assoc, comp_assoc, hcancel_neg] at hcomp
    exact hcomp
  have hcoeff : ∀ k : ℕ,
      (PaperLib.Cyclotomic.twoCosMinpolyInt (2 * n)).coeff k =
        (-1 : ℤ) ^ (n.totient / 2) *
          ((PaperLib.Cyclotomic.twoCosMinpolyInt n).coeff k * (-1 : ℤ) ^ k) := by
    intro k
    apply Int.cast_injective (α := ℚ)
    have hck := congrArg (fun p : ℚ[X] ↦ p.coeff k) hpolyQ
    rw [coeff_map, coeff_C_mul, coeff_comp_neg_X_rat, coeff_map] at hck
    simp only [eq_intCast] at hck
    push_cast; linarith [hck]
  rw [cyclotomicBinaryForm_def, cyclotomicBinaryForm_def, htot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k, neg_pow]; ring

variable (ζ η) in
/-- General Thue reduction for Lehmer pairs lacking a primitive prime divisor: if $n \ge 5$,
$n \notin \{6, 12\}$, and $\widetilde{u}_n(c_1, c_2)$ admits no primitive prime divisor, then
$u := c_1 - 2 c_2$ and $v := c_2$ are coprime, $|F_n(u, v)| \in \{1, P^+(n / \gcd(n, 3))\}$, and
in the complex regime $c_1 (c_1 - 4 c_2) < 0$ one has $|u| < 2 |v|$ and $|v| \ge 2$. -/
theorem thue_reduction_of_no_primitiveDivisor [hP : IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    Nat.Coprime (c₁ - 2 * c₂).natAbs c₂.natAbs ∧
      ((cyclotomicBinaryForm n (c₁ - 2 * c₂) c₂).natAbs = 1 ∨
        (cyclotomicBinaryForm n (c₁ - 2 * c₂) c₂).natAbs = (n / Nat.gcd n 3).maxPrimeFac) ∧
      (c₁ * (c₁ - 4 * c₂) < 0 → (c₁ - 2 * c₂).natAbs < 2 * c₂.natAbs ∧ 2 ≤ c₂.natAbs) := by
  have hcop : Nat.Coprime (c₁ - 2 * c₂).natAbs c₂.natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_nat_coprime.mpr hP.coprime_c1_c2
    exact ⟨a, b + 2 * a, by linear_combination hab⟩
  have hval :=
    natAbs_lehmerCyclotomicInt_eq_one_or_maxPrimeFac_of_no_primitiveDivisor ζ η hn5 hn6 hn12 hno
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by omega : 3 ≤ n)] at hval
  exact ⟨hcop, hval, two_le_natAbs_c2_of_mul_disc_neg (ζ := ζ) (η := η)⟩

end CyclotomicBinaryForm

/-! ### Section 2: Explicit Cubic and Quartic Cyclotomic Forms for $\varphi(n) \in \{6, 8\}$ -/

section ExplicitCubicQuarticForms

/-- Explicit cubic cyclotomic binary form $F_7(u, v) = u^3 + u^2 v - 2 u v^2 - v^3$. -/
@[expose] def cyclotomicCubicFormSeven : PaperLib.BinaryCubicForm ℤ := ⟨1, 1, -2, -1⟩

/-- Explicit cubic cyclotomic binary form $F_9(u, v) = u^3 - 3 u v^2 + v^3$. -/
@[expose] def cyclotomicCubicFormNine : PaperLib.BinaryCubicForm ℤ := ⟨1, 0, -3, 1⟩

/-- Explicit cubic cyclotomic binary form $F_{14}(u, v) = u^3 - u^2 v - 2 u v^2 + v^3$. -/
@[expose] def cyclotomicCubicFormFourteen : PaperLib.BinaryCubicForm ℤ := ⟨1, -1, -2, 1⟩

/-- Explicit cubic cyclotomic binary form $F_{18}(u, v) = u^3 - 3 u v^2 - v^3$. -/
@[expose] def cyclotomicCubicFormEighteen : PaperLib.BinaryCubicForm ℤ := ⟨1, 0, -3, -1⟩

/-- Discriminant of `cyclotomicCubicFormSeven` equals $49$. -/
@[simp] theorem disc_cyclotomicCubicFormSeven : cyclotomicCubicFormSeven.disc = 49 := by
  rw [cyclotomicCubicFormSeven, PaperLib.BinaryCubicForm.disc_def]; norm_num

/-- Discriminant of `cyclotomicCubicFormFourteen` equals $49$. -/
@[simp] theorem disc_cyclotomicCubicFormFourteen : cyclotomicCubicFormFourteen.disc = 49 := by
  rw [cyclotomicCubicFormFourteen, PaperLib.BinaryCubicForm.disc_def]; norm_num

/-- Discriminant of `cyclotomicCubicFormNine` equals $81$. -/
@[simp] theorem disc_cyclotomicCubicFormNine : cyclotomicCubicFormNine.disc = 81 := by
  rw [cyclotomicCubicFormNine, PaperLib.BinaryCubicForm.disc_def]; norm_num

/-- Discriminant of `cyclotomicCubicFormEighteen` equals $81$. -/
@[simp] theorem disc_cyclotomicCubicFormEighteen : cyclotomicCubicFormEighteen.disc = 81 := by
  rw [cyclotomicCubicFormEighteen, PaperLib.BinaryCubicForm.disc_def]; norm_num

/-- Explicit quartic cyclotomic binary form
$F_{15}(u, v) = u^4 - u^3 v - 4 u^2 v^2 + 4 u v^3 + v^4$. -/
@[expose] def cyclotomicQuarticFormFifteen : PaperLib.BinaryQuarticForm ℤ := ⟨1, -1, -4, 4, 1⟩

/-- Explicit quartic cyclotomic binary form
$F_{16}(u, v) = u^4 - 4 u^2 v^2 + 2 v^4$. -/
@[expose] def cyclotomicQuarticFormSixteen : PaperLib.BinaryQuarticForm ℤ := ⟨1, 0, -4, 0, 2⟩

/-- Explicit quartic cyclotomic binary form
$F_{20}(u, v) = u^4 - 5 u^2 v^2 + 5 v^4$. -/
@[expose] def cyclotomicQuarticFormTwenty : PaperLib.BinaryQuarticForm ℤ := ⟨1, 0, -5, 0, 5⟩

/-- Explicit quartic cyclotomic binary form
$F_{24}(u, v) = u^4 - 4 u^2 v^2 + v^4$. -/
@[expose] def cyclotomicQuarticFormTwentyFour : PaperLib.BinaryQuarticForm ℤ := ⟨1, 0, -4, 0, 1⟩

/-- Explicit quartic cyclotomic binary form
$F_{30}(u, v) = u^4 + u^3 v - 4 u^2 v^2 - 4 u v^3 + v^4$. -/
@[expose] def cyclotomicQuarticFormThirty : PaperLib.BinaryQuarticForm ℤ := ⟨1, 1, -4, -4, 1⟩

private lemma poly_X_pow_sub_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (X ^ k - 1 : ℤ[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h
  simp only [coeff_sub, coeff_X_pow, coeff_one, coeff_zero,
    show (0 : ℕ) ≠ k by omega, ite_false, ite_true] at h0
  norm_num at h0

private lemma cyclotomic_eq_of_insert {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdiv : n.divisors = insert n m.divisors) (hnm : n ∉ m.divisors) (q : ℤ[X])
    (hmul : (X ^ m - 1) * q = X ^ n - 1) : cyclotomic n ℤ = q := by
  have hn' := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (R := ℤ) (n := n) (by omega)
  have hm' := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (R := ℤ) (n := m) (by omega)
  rw [hdiv, Finset.prod_insert hnm, hm'] at hn'
  exact mul_left_cancel₀ (poly_X_pow_sub_one_ne_zero hm) (by rw [mul_comm, hn', hmul])

private lemma cyclotomic_eq_of_insert2 {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdiv : n.divisors = insert n (insert d m.divisors)) (h1 : n ∉ insert d m.divisors)
    (h2 : d ∉ m.divisors) {p q : ℤ[X]} (hd : cyclotomic d ℤ = p) (hp0 : p.coeff 0 ≠ 0)
    (hmul : (X ^ m - 1) * p * q = X ^ n - 1) : cyclotomic n ℤ = q := by
  have hn' := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (R := ℤ) (n := n) (by omega)
  have hm' := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (R := ℤ) (n := m) (by omega)
  rw [hdiv, Finset.prod_insert h1, Finset.prod_insert h2, hm', hd] at hn'
  have hfac_ne : (X ^ m - 1) * p ≠ 0 :=
    mul_ne_zero (poly_X_pow_sub_one_ne_zero hm) fun h0 ↦ hp0 (by rw [h0, coeff_zero])
  exact mul_left_cancel₀ hfac_ne (by
    calc ((X ^ m - 1) * p) * cyclotomic n ℤ = cyclotomic n ℤ * (p * (X ^ m - 1)) := by ring
      _ = X ^ n - 1 := hn'
      _ = ((X ^ m - 1) * p) * q := hmul.symm)

private lemma cyclotomic_seven_int :
    cyclotomic 7 ℤ = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  rw [@Polynomial.cyclotomic_prime ℤ _ 7 ⟨by decide⟩, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma cyclotomic_nine_int : cyclotomic 9 ℤ = X ^ 6 + X ^ 3 + 1 :=
  cyclotomic_eq_of_insert (n := 9) (m := 3) (by decide) (by decide) (by decide) (by decide) _
    (by ring)

private lemma cyclotomic_fifteen_int :
    cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 :=
  cyclotomic_eq_of_insert2 (n := 15) (m := 5) (d := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      rw [@Polynomial.cyclotomic_prime ℤ _ 3 ⟨by decide⟩, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one])
    (by simp) (by ring)

private lemma cyclotomic_sixteen_int : cyclotomic 16 ℤ = X ^ 8 + 1 :=
  cyclotomic_eq_of_insert (n := 16) (m := 8) (by decide) (by decide) (by decide) (by decide) _
    (by ring)

private lemma cyclotomic_twenty_int :
    cyclotomic 20 ℤ = X ^ 8 - X ^ 6 + X ^ 4 - X ^ 2 + 1 :=
  cyclotomic_eq_of_insert2 (n := 20) (m := 10) (d := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (cyclotomic_eq_of_insert (n := 4) (m := 2) (by decide) (by decide) (by decide) (by decide)
      (X ^ 2 + 1) (by ring))
    (by simp) (by ring)

private lemma cyclotomic_twentyFour_int : cyclotomic 24 ℤ = X ^ 8 - X ^ 4 + 1 :=
  cyclotomic_eq_of_insert2 (n := 24) (m := 12) (d := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (cyclotomic_eq_of_insert (n := 8) (m := 4) (by decide) (by decide) (by decide) (by decide)
      (X ^ 4 + 1) (by ring))
    (by simp) (by ring)

private lemma cyclotomicBinaryForm_eq_cubic_of_weilLift {n : ℕ} (hn : 2 < n)
    (htot : n.totient / 2 = 3) (F : PaperLib.BinaryCubicForm ℤ)
    (hlift : C F.a * (X ^ 2 + 1) ^ 3 + C F.b * (X ^ 2 + 1) ^ 2 * X +
      C F.c * (X ^ 2 + 1) * X ^ 2 + C F.d * X ^ 3 = cyclotomic n ℤ) (u v : ℤ) :
    cyclotomicBinaryForm n u v = F.eval u v := by
  have hP : PaperLib.Cyclotomic.twoCosMinpolyInt n = F.toPoly := by
    refine PaperLib.Cyclotomic.twoCosMinpolyInt_eq_of_weilLiftPoly_eq hn
      (htot ▸ F.natDegree_toPoly_le) ?_
    rw [htot, weilLiftPoly_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one, map_one,
      PaperLib.BinaryCubicForm.coeff_toPoly_zero, PaperLib.BinaryCubicForm.coeff_toPoly_one,
      PaperLib.BinaryCubicForm.coeff_toPoly_two, PaperLib.BinaryCubicForm.coeff_toPoly_three]
    rw [← hlift]; ring
  rw [cyclotomicBinaryForm_def, htot, hP, PaperLib.BinaryCubicForm.eval_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    PaperLib.BinaryCubicForm.coeff_toPoly_zero, PaperLib.BinaryCubicForm.coeff_toPoly_one,
    PaperLib.BinaryCubicForm.coeff_toPoly_two, PaperLib.BinaryCubicForm.coeff_toPoly_three]
  ring

private lemma cyclotomicBinaryForm_eq_quartic_of_weilLift {n : ℕ} (hn : 2 < n)
    (htot : n.totient / 2 = 4) (F : PaperLib.BinaryQuarticForm ℤ)
    (hlift : C F.a * (X ^ 2 + 1) ^ 4 + C F.b * (X ^ 2 + 1) ^ 3 * X +
      C F.c * (X ^ 2 + 1) ^ 2 * X ^ 2 + C F.d * (X ^ 2 + 1) * X ^ 3 + C F.e * X ^ 4 =
        cyclotomic n ℤ) (u v : ℤ) :
    cyclotomicBinaryForm n u v = F.eval u v := by
  have hP : PaperLib.Cyclotomic.twoCosMinpolyInt n = F.toPoly := by
    refine PaperLib.Cyclotomic.twoCosMinpolyInt_eq_of_weilLiftPoly_eq hn
      (htot ▸ F.natDegree_toPoly_le) ?_
    rw [htot, weilLiftPoly_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one, map_one,
      PaperLib.BinaryQuarticForm.coeff_toPoly_zero, PaperLib.BinaryQuarticForm.coeff_toPoly_one,
      PaperLib.BinaryQuarticForm.coeff_toPoly_two, PaperLib.BinaryQuarticForm.coeff_toPoly_three,
      PaperLib.BinaryQuarticForm.coeff_toPoly_four]
    rw [← hlift]; ring
  rw [cyclotomicBinaryForm_def, htot, hP, PaperLib.BinaryQuarticForm.eval_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    PaperLib.BinaryQuarticForm.coeff_toPoly_zero, PaperLib.BinaryQuarticForm.coeff_toPoly_one,
    PaperLib.BinaryQuarticForm.coeff_toPoly_two, PaperLib.BinaryQuarticForm.coeff_toPoly_three,
    PaperLib.BinaryQuarticForm.coeff_toPoly_four]
  ring

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Evaluation $\phi_7(c_1, c_2) = F_7(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_seven [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 7 = cyclotomicCubicFormSeven.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide)]
  exact cyclotomicBinaryForm_eq_cubic_of_weilLift (by decide) (by decide) cyclotomicCubicFormSeven
    (by rw [cyclotomic_seven_int]; simp [cyclotomicCubicFormSeven]; ring) _ _

variable (ζ η) in
/-- Evaluation $\phi_9(c_1, c_2) = F_9(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_nine [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 9 = cyclotomicCubicFormNine.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide)]
  exact cyclotomicBinaryForm_eq_cubic_of_weilLift (by decide) (by decide) cyclotomicCubicFormNine
    (by rw [cyclotomic_nine_int]; simp [cyclotomicCubicFormNine]; ring) _ _

variable (ζ η) in
/-- Evaluation $\phi_{14}(c_1, c_2) = F_{14}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_fourteen [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 14 = cyclotomicCubicFormFourteen.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide),
    show (14 : ℕ) = 2 * 7 by decide, cyclotomicBinaryForm_two_mul_of_odd (by decide) (by decide),
    cyclotomicBinaryForm_eq_cubic_of_weilLift (by decide) (by decide) cyclotomicCubicFormSeven
      (by rw [cyclotomic_seven_int]; simp [cyclotomicCubicFormSeven]; ring),
    show (7 : ℕ).totient / 2 = 3 by decide]
  simp only [cyclotomicCubicFormSeven, cyclotomicCubicFormFourteen,
    PaperLib.BinaryCubicForm.eval_mk]
  ring

variable (ζ η) in
/-- Evaluation $\phi_{18}(c_1, c_2) = F_{18}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_eighteen [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 18 = cyclotomicCubicFormEighteen.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide),
    show (18 : ℕ) = 2 * 9 by decide, cyclotomicBinaryForm_two_mul_of_odd (by decide) (by decide),
    cyclotomicBinaryForm_eq_cubic_of_weilLift (by decide) (by decide) cyclotomicCubicFormNine
      (by rw [cyclotomic_nine_int]; simp [cyclotomicCubicFormNine]; ring),
    show (9 : ℕ).totient / 2 = 3 by decide]
  simp only [cyclotomicCubicFormNine, cyclotomicCubicFormEighteen,
    PaperLib.BinaryCubicForm.eval_mk]
  ring

variable (ζ η) in
/-- Evaluation $\phi_{15}(c_1, c_2) = F_{15}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_fifteen [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 15 = cyclotomicQuarticFormFifteen.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide)]
  exact cyclotomicBinaryForm_eq_quartic_of_weilLift (by decide) (by decide)
    cyclotomicQuarticFormFifteen
    (by rw [cyclotomic_fifteen_int]; simp [cyclotomicQuarticFormFifteen]; ring) _ _

variable (ζ η) in
/-- Evaluation $\phi_{16}(c_1, c_2) = F_{16}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_sixteen [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 16 = cyclotomicQuarticFormSixteen.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide)]
  exact cyclotomicBinaryForm_eq_quartic_of_weilLift (by decide) (by decide)
    cyclotomicQuarticFormSixteen
    (by rw [cyclotomic_sixteen_int]; simp [cyclotomicQuarticFormSixteen]; ring) _ _

variable (ζ η) in
/-- Evaluation $\phi_{20}(c_1, c_2) = F_{20}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_twenty [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 20 = cyclotomicQuarticFormTwenty.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide)]
  exact cyclotomicBinaryForm_eq_quartic_of_weilLift (by decide) (by decide)
    cyclotomicQuarticFormTwenty
    (by rw [cyclotomic_twenty_int]; simp [cyclotomicQuarticFormTwenty]; ring) _ _

variable (ζ η) in
/-- Evaluation $\phi_{24}(c_1, c_2) = F_{24}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_twentyFour [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 24 = cyclotomicQuarticFormTwentyFour.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide)]
  exact cyclotomicBinaryForm_eq_quartic_of_weilLift (by decide) (by decide)
    cyclotomicQuarticFormTwentyFour
    (by rw [cyclotomic_twentyFour_int]; simp [cyclotomicQuarticFormTwentyFour]; ring) _ _

variable (ζ η) in
/-- Evaluation $\phi_{30}(c_1, c_2) = F_{30}(c_1 - 2 c_2, c_2)$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_thirty [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 30 = cyclotomicQuarticFormThirty.eval (c₁ - 2 * c₂) c₂ := by
  rw [cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide),
    show (30 : ℕ) = 2 * 15 by decide, cyclotomicBinaryForm_two_mul_of_odd (by decide) (by decide),
    cyclotomicBinaryForm_eq_quartic_of_weilLift (by decide) (by decide)
      cyclotomicQuarticFormFifteen
      (by rw [cyclotomic_fifteen_int]; simp [cyclotomicQuarticFormFifteen]; ring),
    show (15 : ℕ).totient / 2 = 4 by decide]
  simp only [cyclotomicQuarticFormFifteen, cyclotomicQuarticFormThirty,
    PaperLib.BinaryQuarticForm.eval_mk]
  ring

end ExplicitCubicQuarticForms

/-! ### Section 3: Unconditional Thue, Quartic/Elliptic, and Modular Eliminations -/

section DiophantineHelpers

private lemma nat_maxPrimeFac_two_pow {k : ℕ} (hk : 1 ≤ k) : (2 ^ k).maxPrimeFac = 2 := by
  rw [Nat.maxPrimeFac_pow (by omega)]
  exact le_antisymm
    ((Nat.maxPrimeFac_le_iff (by decide)).mpr fun q _ hqd ↦ Nat.le_of_dvd (by decide) hqd)
    (Nat.le_maxPrimeFac (by decide) Nat.prime_two dvd_rfl)

private lemma nat_sq_ne_of_between {n a k : ℕ} (h1 : a ^ 2 < k) (h2 : k < (a + 1) ^ 2) :
    n ^ 2 ≠ k := by
  intro h
  rcases le_or_gt n a with hle | hgt
  · have := Nat.pow_le_pow_left hle 2; omega
  · have := Nat.pow_le_pow_left (show a + 1 ≤ n by omega) 2; omega

private lemma nat_pow_four_ne_of_between {n a k : ℕ} (h1 : a ^ 4 < k) (h2 : k < (a + 1) ^ 4) :
    n ^ 4 ≠ k := by
  intro h
  rcases le_or_gt n a with hle | hgt
  · have := Nat.pow_le_pow_left hle 4; omega
  · have := Nat.pow_le_pow_left (show a + 1 ≤ n by omega) 4; omega

private lemma nat_eq_one_of_pow_eq_one {n k : ℕ} (hk : 1 ≤ k) (h : n ^ k = 1) : n = 1 := by
  rcases lt_trichotomy n 1 with h0 | h1 | h2
  · have hn0 : n = 0 := by omega
    rw [hn0, zero_pow (by omega)] at h; omega
  · exact h1
  · have : 2 ^ 1 ≤ n ^ k := (Nat.pow_le_pow_right (by omega) hk).trans (Nat.pow_le_pow_left h2 k)
    omega

private lemma nat_eq_of_sq_eq {n m : ℕ} (h : n ^ 2 = m ^ 2) : n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have := Nat.mul_lt_mul'' hlt hlt; simp only [← sq] at this; omega
  · exact heq
  · have := Nat.mul_lt_mul'' hgt hgt; simp only [← sq] at this; omega

private lemma nat_exists_pow_of_mul_eq_pow_of_coprime {a b c k : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (hmul : a * b = c ^ k) : ∃ x : ℕ, a = x ^ k := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, zero_pow (by omega)]⟩
  · by_cases hb : b = 0
    · exact ⟨1, by simp [show a = 1 by simpa [hb] using hcop]⟩
    · refine ⟨a.factorization.prod (fun p e ↦ p ^ (e / k)), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha]
      simp only [Finsupp.prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_mul]; congr 1
      have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hmul
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at hfac
      have hpb : b.factorization p = 0 := by
        by_contra hne
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)))
      rw [hpb, add_zero] at hfac
      rw [hfac, Nat.mul_div_cancel_left _ (by omega), mul_comm]

private lemma nat_exists_pow_pair_of_mul_eq_pow {a b c k : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (hmul : a * b = c ^ k) :
    (∃ x : ℕ, a = x ^ k) ∧ (∃ y : ℕ, b = y ^ k) :=
  ⟨nat_exists_pow_of_mul_eq_pow_of_coprime hk hcop hmul,
    nat_exists_pow_of_mul_eq_pow_of_coprime hk hcop.symm (mul_comm a b ▸ hmul)⟩

private lemma nat_odd_of_sq_eq_even_add_one {X m : ℕ} (h : X ^ 2 = 2 * m + 1) : X % 2 = 1 := by
  have : X % 2 = 0 ∨ X % 2 = 1 := by omega
  rcases this with h0 | h1
  · exfalso; have := congrArg (· % 2) h; rw [sq, Nat.mul_mod, h0] at this; omega
  · exact h1

private lemma nat_pow_four_mod_four (a : ℕ) : a ^ 4 % 4 = 0 ∨ a ^ 4 % 4 = 1 := by
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · left; obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero h0; ring_nf; omega
  · right; obtain ⟨r, rfl⟩ := Nat.odd_iff.mpr h1; ring_nf; omega

private lemma int_sq_emod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · left; obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h0; rw [hr]; ring_nf; omega
  · right; obtain ⟨r, hr⟩ := Int.odd_iff.mpr h1; rw [hr]; ring_nf; omega

/-- Unified Ljunggren obstruction: $b^4 \ne 2 k a^4 + 1$ for $a \ge 1$ and $k \in \{1, 4, 6\}$. -/
private lemma nat_pow_four_ne_two_mul_k_pow_four_add_one {a b k : ℕ} (ha : 1 ≤ a)
    (hk : k = 1 ∨ k = 4 ∨ k = 6) (heq : b ^ 4 = 2 * k * a ^ 4 + 1) : False := by
  have hb_odd : b % 2 = 1 := by
    have h2 := nat_odd_of_sq_eq_even_add_one (X := b ^ 2) (m := k * a ^ 4) (by linarith)
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h0 | h1
    · exfalso; rw [sq, Nat.mul_mod, h0] at h2; omega
    · exact h1
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
  have hfac : (b ^ 2 - 1) * (b ^ 2 + 1) = 2 * k * a ^ 4 := by
    zify [hb1]; have : (b : ℤ) ^ 4 = 2 * (k : ℤ) * (a : ℤ) ^ 4 + 1 := by exact_mod_cast heq
    linarith
  rcases Nat.odd_iff.mpr hb_odd with ⟨q, rfl⟩
  set r : ℕ := 2 * q ^ 2 + 2 * q + 1
  have hr : (2 * q + 1) ^ 2 + 1 = 2 * r := by dsimp only [r]; ring
  have hr_odd : r % 2 = 1 := by dsimp only [r]; omega
  have hk_dvd : k ∣ (2 * q + 1) ^ 2 - 1 := by
    have h4 : 4 ∣ (2 * q + 1) ^ 2 - 1 := by
      refine ⟨q * (q + 1), ?_⟩
      have : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
      omega
    rcases hk with rfl | rfl | rfl
    · exact one_dvd _
    · exact h4
    · have h3_not : ¬ 3 ∣ (2 * q + 1) ^ 2 + 1 := by
        have hsq : (2 * q + 1) ^ 2 % 3 = 0 ∨ (2 * q + 1) ^ 2 % 3 = 1 := by
          rcases (by omega : (2 * q + 1) % 3 = 0 ∨ (2 * q + 1) % 3 = 1 ∨
              (2 * q + 1) % 3 = 2) with h | h | h
          · left; rw [Nat.pow_mod, h]
          · right; rw [Nat.pow_mod, h]
          · right; rw [Nat.pow_mod, h]
        omega
      exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd (dvd_trans (by decide) h4)
        ((Nat.prime_three.dvd_mul.mp ⟨4 * a ^ 4, by linarith⟩).resolve_right h3_not)
  rcases hk_dvd with ⟨t, ht⟩
  have htr : t * r = a ^ 4 := by
    have : k * (2 * (t * r)) = k * (2 * a ^ 4) := by
      calc k * (2 * (t * r)) = (k * t) * (2 * r) := by ring
        _ = ((2 * q + 1) ^ 2 - 1) * ((2 * q + 1) ^ 2 + 1) := by rw [← ht, ← hr]
        _ = k * (2 * a ^ 4) := by linarith
    exact mul_left_cancel₀ (by omega : 2 * k ≠ 0) (by linarith)
  have hcop_tr : Nat.Coprime t r := by
    refine Nat.coprime_of_dvd fun p hp hpt hpr ↦ ?_
    have hp_sub : p ∣ (2 * q + 1) ^ 2 - 1 := ht ▸ dvd_mul_of_dvd_right hpt k
    have hp_add : p ∣ (2 * q + 1) ^ 2 + 1 := hr ▸ dvd_mul_of_dvd_right hpr 2
    have hsum : ((2 * q + 1) ^ 2 - 1) + 2 = (2 * q + 1) ^ 2 + 1 := by omega
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((Nat.dvd_add_right hp_sub).mp (hsum ▸ hp_add))
    rw [hp2] at hpr; omega
  obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_tr htr
  rcases Nat.ljunggren_sq_add_one_eq_two_mul_pow_four (by rw [hr, hc] :
      (2 * q + 1) ^ 2 + 1 = 2 * c ^ 4) with ⟨hq0, _⟩ | ⟨hq239, _⟩
  · have hkd : k * d ^ 4 = 0 := by rw [← hd, ← ht, hq0]; norm_num
    have hd0 : d = 0 := by
      by_contra h; exact pow_ne_zero 4 h (by rcases hk with rfl | rfl | rfl <;> omega)
    exact pow_ne_zero 4 (by omega : a ≠ 0) (by rw [← htr, hd, hd0]; ring)
  · have hkd4 : k * d ^ 4 = 57120 := by rw [← hd, ← ht, hq239]; norm_num
    rcases hk with rfl | rfl | rfl
    · exact nat_pow_four_ne_of_between (a := 15) (by decide) (by decide) (by omega : d ^ 4 = 57120)
    · exact nat_pow_four_ne_of_between (a := 10) (by decide) (by decide) (by omega : d ^ 4 = 14280)
    · exact nat_pow_four_ne_of_between (a := 9) (by decide) (by decide) (by omega : d ^ 4 = 9520)

/-- No natural numbers $(X, V)$ with $V \ge 1$ satisfy $X^2 = 2 V^4 + 1$. -/
private lemma nat_sq_ne_two_mul_pow_four_add_one {X V : ℕ} (hV : 1 ≤ V)
    (heq : X ^ 2 = 2 * V ^ 4 + 1) : False := by
  have hX_odd := nat_odd_of_sq_eq_even_add_one heq
  obtain ⟨k, hkX⟩ : ∃ k : ℕ, X = 2 * k + 1 := ⟨X / 2, by omega⟩
  have hk_mul : 2 * (k * (k + 1)) = V ^ 4 := by
    have : (2 * k + 1) ^ 2 = 2 * V ^ 4 + 1 := hkX ▸ heq
    nlinarith
  rcases Nat.prime_two.dvd_of_dvd_pow ⟨k * (k + 1), hk_mul.symm⟩ with ⟨w, rfl⟩
  have hw : 1 ≤ w := by omega
  have hkw : k * (k + 1) = 8 * w ^ 4 := by linarith [hk_mul]
  have hcop_k : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hcop8 : Nat.Coprime 8 (t + t + 1) := by
      simpa [show (8 : ℕ) = 2 ^ 3 by decide] using
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ t + t + 1)).pow_left 3
    have h8 : 8 ∣ (t + t) := hcop8.dvd_of_dvd_mul_right (⟨w ^ 4, hkw⟩ : 8 ∣ (t + t) * (t + t + 1))
    rcases h8 with ⟨m, hm⟩
    have hcop_m : Nat.Coprime m (t + t + 1) := by
      have h1 : Nat.Coprime (8 * m) (t + t + 1) := by rw [← hm]; exact hcop_k
      exact (Nat.coprime_mul_iff_left.mp h1).2
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_m (by nlinarith : m * (t + t + 1) = w ^ 4)
    have ha1 : 1 ≤ a := by
      by_contra h0; push Not at h0
      have ha0 : a = 0 := by omega
      rw [ha0] at ha; exact pow_ne_zero 4 (by omega : w ≠ 0) (by nlinarith)
    exact nat_pow_four_ne_two_mul_k_pow_four_add_one ha1 (Or.inr (Or.inl rfl)) (by linarith)
  · have hcop8 : Nat.Coprime 8 (2 * t + 1) := by
      simpa [show (8 : ℕ) = 2 ^ 3 by decide] using
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ 2 * t + 1)).pow_left 3
    have h8 : 8 ∣ (2 * t + 1 + 1) :=
      hcop8.dvd_of_dvd_mul_left (⟨w ^ 4, hkw⟩ : 8 ∣ (2 * t + 1) * (2 * t + 1 + 1))
    rcases h8 with ⟨m, hm⟩
    have hcop_m : Nat.Coprime (2 * t + 1) m := (Nat.coprime_mul_iff_right.mp (hm ▸ hcop_k)).2
    obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ :=
      nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_m
        (by nlinarith : (2 * t + 1) * m = w ^ 4)
    rcases nat_pow_four_mod_four b with h0 | h1 <;> omega

/-- The only natural-number solution $(Z, W)$ with $W \ge 1$ to $Z^2 = 8 W^4 + 1$ is
$(Z, W) = (3, 1)$. -/
private lemma nat_sq_eq_eight_mul_pow_four_add_one {Z W : ℕ} (hW : 1 ≤ W)
    (heq : Z ^ 2 = 8 * W ^ 4 + 1) : Z = 3 ∧ W = 1 := by
  have hZ_odd := nat_odd_of_sq_eq_even_add_one (m := 4 * W ^ 4) (by linarith)
  obtain ⟨k, hkZ⟩ : ∃ k : ℕ, Z = 2 * k + 1 := ⟨Z / 2, by omega⟩
  have hkw : k * (k + 1) = 2 * W ^ 4 := by
    have : (2 * k + 1) ^ 2 = 8 * W ^ 4 + 1 := hkZ ▸ heq; nlinarith
  have hcop_k : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨t, rfl⟩
  · exfalso
    have hcop_m : Nat.Coprime m (m + m + 1) :=
      (Nat.coprime_mul_iff_left.mp (show Nat.Coprime (2 * m) (m + m + 1) by
        rw [two_mul]; exact hcop_k)).2
    obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ :=
      nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_m (by linarith : m * (m + m + 1) = W ^ 4)
    have hb1 : 1 ≤ b := by
      by_contra h0; push Not at h0
      have hb0 : b = 0 := by omega
      rw [hb0] at hb; exact pow_ne_zero 4 (by omega : W ≠ 0) (by nlinarith)
    exact nat_pow_four_ne_two_mul_k_pow_four_add_one hb1 (Or.inl rfl) (by linarith)
  · have hcop_m : Nat.Coprime (2 * t + 1) (t + 1) :=
      (Nat.coprime_mul_iff_right.mp (show Nat.Coprime (2 * t + 1) (2 * (t + 1)) by
        rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]; exact hcop_k)).2
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_m
        (by linarith : (2 * t + 1) * (t + 1) = W ^ 4)
    obtain ⟨rfl, hb2⟩ :=
      Diophantine.PellQuarticGap.nat_pow_four_add_one_eq_two_mul_sq_iff.mp
        (by linarith : a ^ 4 + 1 = 2 * (b ^ 2) ^ 2)
    have hb1 : b = 1 := nat_eq_one_of_pow_eq_one (by omega) hb2
    subst hb1
    have hW1 : W = 1 := nat_eq_one_of_pow_eq_one (k := 4) (by omega)
      (by nlinarith [ha, hb, hkw] : W ^ 4 = 1)
    exact ⟨nat_eq_of_sq_eq (by rw [heq, hW1]; norm_num : Z ^ 2 = 3 ^ 2), hW1⟩

/-- The only natural-number solution $(X, w)$ with $w \ge 1$ to $X^2 = 48 w^4 + 1$ is
$(X, w) = (7, 1)$. -/
private lemma nat_sq_eq_48_mul_pow_four_add_one {X w : ℕ} (hw : 1 ≤ w)
    (heq : X ^ 2 = 48 * w ^ 4 + 1) : X = 7 ∧ w = 1 := by
  have hX_odd := nat_odd_of_sq_eq_even_add_one (m := 24 * w ^ 4) (by linarith)
  obtain ⟨k, hkX⟩ : ∃ k : ℕ, X = 2 * k + 1 := ⟨X / 2, by omega⟩
  have hkw : k * (k + 1) = 12 * w ^ 4 := by
    have : (2 * k + 1) ^ 2 = 48 * w ^ 4 + 1 := hkX ▸ heq; nlinarith
  have hcop_k : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  have h4_cases : 4 ∣ k ∨ 4 ∣ k + 1 := by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      have hcop4 : Nat.Coprime 4 (k + 1) := by
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ k + 1)).pow_left 2
      exact hcop4.dvd_of_dvd_mul_right (⟨3 * w ^ 4, by linarith⟩ : 4 ∣ k * (k + 1))
    · right
      have hcop4 : Nat.Coprime 4 k := by
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ k)).pow_left 2
      exact hcop4.dvd_of_dvd_mul_left (⟨3 * w ^ 4, by linarith⟩ : 4 ∣ k * (k + 1))
  have h3_cases : 3 ∣ k ∨ 3 ∣ k + 1 := Nat.prime_three.dvd_mul.mp ⟨4 * w ^ 4, by linarith⟩
  rcases h4_cases with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rcases h3_cases with h3 | h3
  · exfalso
    rcases (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd ⟨s, hs⟩ h3 with ⟨m, hm⟩
    have hm' : k = 12 * m := by linarith
    have hcop_m : Nat.Coprime m (12 * m + 1) := (Nat.coprime_mul_iff_left.mp (hm' ▸ hcop_k)).2
    have hmul : m * (12 * m + 1) = w ^ 4 := by nlinarith
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_m hmul
    have ha1 : 1 ≤ a := by
      by_contra h0; push Not at h0
      have ha0 : a = 0 := by omega
      rw [ha0] at ha; exact pow_ne_zero 4 (by omega : w ≠ 0) (by rw [← hmul, ha]; norm_num)
    exact nat_pow_four_ne_two_mul_k_pow_four_add_one ha1 (Or.inr (Or.inr rfl)) (by linarith)
  · exfalso
    rcases h3 with ⟨t, ht⟩
    have hcop_st : Nat.Coprime s t :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp
        (show Nat.Coprime (4 * s) (3 * t) by rw [← hs, ← ht]; exact hcop_k)).2).2
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_st (by nlinarith : s * t = w ^ 4)
    have hrel : 3 * b ^ 4 = 4 * a ^ 4 + 1 := by linarith
    have ha4 : a ^ 4 % 3 = 0 ∨ a ^ 4 % 3 = 1 := by
      rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h
      · left; rw [Nat.pow_mod, h]
      · right; rw [Nat.pow_mod, h]
      · right; rw [Nat.pow_mod, h]
    omega
  · rcases h3 with ⟨t, ht⟩
    have hcop_ts : Nat.Coprime t s :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp
        (show Nat.Coprime (3 * t) (4 * s) by rw [← ht, ← hs]; exact hcop_k)).2).2
    have hts_mul : t * s = w ^ 4 := by nlinarith
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_ts hts_mul
    have hb1 : 1 ≤ b := by
      by_contra h0; push Not at h0
      have hb0 : b = 0 := by omega
      rw [hb0] at hb; exact pow_ne_zero 4 (by omega : w ≠ 0) (by rw [← hts_mul, hb]; norm_num)
    have hrel : 4 * b ^ 4 = 3 * a ^ 4 + 1 := by linarith
    have hb2 : 1 ≤ 2 * b ^ 2 := by nlinarith
    have hfac : (2 * b ^ 2 - 1) * (2 * b ^ 2 + 1) = 3 * a ^ 4 := by
      zify [hb2]
      have : 4 * (b : ℤ) ^ 4 = 3 * (a : ℤ) ^ 4 + 1 := by exact_mod_cast hrel
      linarith
    have h3_not_sub : ¬ 3 ∣ (2 * b ^ 2 - 1) := by
      have hb_not3 : ¬ 3 ∣ b := fun ⟨r, hr⟩ ↦ by
        have : 4 * (3 * r) ^ 4 = 3 * a ^ 4 + 1 := hr ▸ hrel
        have : (4 * (3 * r) ^ 4) % 3 = 0 := by ring_nf; omega
        omega
      have hmod : b % 3 = 1 ∨ b % 3 = 2 := by omega
      have hsq : b ^ 2 % 3 = 1 := by
        rcases hmod with h1 | h2 <;> [rw [Nat.pow_mod, h1]; rw [Nat.pow_mod, h2]]
      omega
    rcases (Nat.prime_three.dvd_mul.mp ⟨a ^ 4, hfac⟩).resolve_left h3_not_sub with ⟨r, hr⟩
    have hmul_r : (2 * b ^ 2 - 1) * r = a ^ 4 := by
      have : (2 * b ^ 2 - 1) * (3 * r) = 3 * a ^ 4 := by rw [← hr, hfac]
      linarith
    have hcop_r : Nat.Coprime (2 * b ^ 2 - 1) r := by
      refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
      have hsum : (2 * b ^ 2 - 1) + 2 = 2 * b ^ 2 + 1 := by omega
      have hp2_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((Nat.dvd_add_right hp1).mp (hsum.symm ▸ hr ▸ dvd_mul_of_dvd_right hp2 3))
      rw [hp2_eq] at hp1; omega
    obtain ⟨c, hc⟩ := nat_exists_pow_of_mul_eq_pow_of_coprime (by omega) hcop_r hmul_r
    obtain ⟨rfl, rfl⟩ :=
      Diophantine.PellQuarticGap.nat_pow_four_add_one_eq_two_mul_sq_iff.mp
        (by omega : c ^ 4 + 1 = 2 * b ^ 2)
    have ha4 : a ^ 4 = 1 := by omega
    have hw1 : w = 1 := nat_eq_one_of_pow_eq_one (k := 4) (by omega)
      (by rw [← hts_mul, ha, hb, ha4]; norm_num)
    exact ⟨nat_eq_of_sq_eq (by rw [heq, hw1]; norm_num : X ^ 2 = 7 ^ 2), hw1⟩
  · exfalso
    rcases (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd ⟨s, hs⟩ h3 with ⟨m, hm⟩
    have hm' : k + 1 = 12 * m := by linarith
    have hcop_m : Nat.Coprime k m := (Nat.coprime_mul_iff_right.mp (hm' ▸ hcop_k)).2
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      nat_exists_pow_pair_of_mul_eq_pow (by omega) hcop_m (by nlinarith : k * m = w ^ 4)
    rcases nat_pow_four_mod_four a with h0 | h1 <;> omega

end DiophantineHelpers

section MediumIndexEliminations

variable {ζ η : ℂ} {c₁ c₂ : ℤ} {γ δ : ℂ} {P Q : ℤ}

variable (ζ η) in
/-- **Complete elimination at $n = 16$ for Lehmer pairs**: every Lehmer pair
$(\zeta, \eta, c_1, c_2)$ admits a primitive prime divisor of $\widetilde{u}_{16}(c_1, c_2)$. -/
theorem exists_primitiveDivisor_sixteen [hP : IsLehmerPair ζ η c₁ c₂] :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ 16 ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < 16 → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  have hdisc_ne : c₁ * (c₁ - 4 * c₂) ≠ 0 :=
    mul_ne_zero hP.c1_ne_zero (isLehmerPair_disc_ne_zero (ζ := ζ) (η := η))
  rcases lt_or_gt_of_ne hdisc_ne with hneg | hpos
  · by_contra hno
    obtain ⟨hcop, hval, hcx⟩ :=
      thue_reduction_of_no_primitiveDivisor ζ η (n := 16) (by decide) (by decide) (by decide) hno
    obtain ⟨_, hv2⟩ := hcx hneg
    have hmpf : (16 / Nat.gcd 16 3).maxPrimeFac = 2 := by
      rw [show 16 / Nat.gcd 16 3 = 2 ^ 4 by decide, nat_maxPrimeFac_two_pow (by decide)]
    rw [hmpf, ← cyclotomicBinaryForm_eq_lehmerCyclotomicInt ζ η (by decide),
      lehmerCyclotomicInt_sixteen ζ η] at hval
    set u : ℤ := c₁ - 2 * c₂
    set v : ℤ := c₂
    have hf16 : cyclotomicQuarticFormSixteen.eval u v = (u ^ 2 - 2 * v ^ 2) ^ 2 - 2 * v ^ 4 := by
      simp only [cyclotomicQuarticFormSixteen, PaperLib.BinaryQuarticForm.eval_mk]; ring
    rw [hf16] at hval
    rcases hval with h1 | h2
    · rcases Int.natAbs_eq_iff.mp h1 with hp1 | hm1
      · norm_num at hp1
        have hnat : (u ^ 2 - 2 * v ^ 2).natAbs ^ 2 = 2 * v.natAbs ^ 4 + 1 := by
          zify; rw [sq_abs, show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, sq_abs]; linarith
        exact nat_sq_ne_two_mul_pow_four_add_one (by omega) hnat
      · norm_num at hm1
        have hnat : (u ^ 2 - 2 * v ^ 2).natAbs ^ 2 + 1 = 2 * v.natAbs ^ 4 := by
          zify; rw [sq_abs, show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, sq_abs]; linarith
        rcases Nat.ljunggren_sq_add_one_eq_two_mul_pow_four hnat with ⟨_, hv1⟩ | ⟨hX, hv13⟩
        · omega
        · have hv2_eq : v ^ 2 = 169 := by
            have := Int.natAbs_sq v; rw [hv13] at this; norm_num at this; linarith
          rcases Int.natAbs_eq_iff.mp hX with h | h
          · norm_num at h
            exact nat_sq_ne_of_between (a := 24) (by decide) (by decide)
              (by zify; rw [sq_abs]; linarith : u.natAbs ^ 2 = 577)
          · norm_num at h
            exact nat_sq_ne_of_between (a := 9) (by decide) (by decide)
              (by zify; rw [sq_abs]; linarith : u.natAbs ^ 2 = 99)
    · rcases Int.natAbs_eq_iff.mp h2 with hp2 | hm2
      · norm_num at hp2
        rcases Int.prime_two.dvd_of_dvd_pow
          (⟨2 * u ^ 2 * v ^ 2 - v ^ 4 + 1, by linarith⟩ : (2 : ℤ) ∣ u ^ 4) with ⟨w, hw⟩
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hu0 : u = 0 := by rw [hw, hw0, mul_zero]
          rw [hu0, Int.natAbs_zero, Nat.coprime_zero_left] at hcop; omega
        have hnat : (v ^ 2 - 4 * w ^ 2).natAbs ^ 2 = 8 * w.natAbs ^ 4 + 1 := by
          zify; rw [sq_abs, show |w| ^ 4 = (|w| ^ 2) ^ 2 by ring, sq_abs]
          have h' := hp2; rw [hw] at h'; linarith
        obtain ⟨hZ, hW⟩ :=
          nat_sq_eq_eight_mul_pow_four_add_one (Int.natAbs_pos.mpr hw_ne) hnat
        have hw2 : w ^ 2 = 1 := by
          have := Int.natAbs_sq w; rw [hW] at this; norm_num at this; linarith
        rcases Int.natAbs_eq_iff.mp hZ with h | h
        · norm_num at h
          exact nat_sq_ne_of_between (a := 2) (by decide) (by decide)
            (by zify; rw [sq_abs]; linarith : v.natAbs ^ 2 = 7)
        · norm_num at h
          have h1 : v.natAbs ^ 2 = 1 := by zify; rw [sq_abs]; linarith
          have := Nat.pow_le_pow_left hv2 2; omega
      · norm_num at hm2
        rcases Int.prime_two.dvd_of_dvd_pow
          (⟨2 * u ^ 2 * v ^ 2 - v ^ 4 - 1, by linarith⟩ : (2 : ℤ) ∣ u ^ 4) with ⟨w, hw⟩
        have hrel : (v ^ 2 - 4 * w ^ 2) ^ 2 + 1 = 8 * w ^ 4 := by
          have h' := hm2; rw [hw] at h'; linarith
        rcases int_sq_emod_four (v ^ 2 - 4 * w ^ 2) with h0 | h1 <;> omega
  · have hlt : (16 / Nat.gcd 16 3).maxPrimeFac < (lehmerCyclotomicInt c₁ c₂ 16).natAbs := by
      rcases lt_or_gt_of_ne hP.c1_ne_zero with hc1_neg | hc1_pos
      · have hdisc_neg : c₁ - 4 * c₂ < 0 := by nlinarith
        have hLP' : IsLehmerPair (Complex.I * ζ) (Complex.I * η) (-c₁) (-c₂) := isLehmerPair_I_mul
        have h := @IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
          (Complex.I * ζ) (Complex.I * η) (-c₁) (-c₂) hLP'
          (by omega) (by omega) 16 (by decide)
        rwa [natAbs_lehmerCyclotomicInt_neg_neg ζ η 16] at h
      · exact IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
          (ζ := ζ) (η := η) hc1_pos (by nlinarith) (k := 16) (by decide)
    exact exists_primitiveDivisor_of_lt_maxPrimeFac_natAbs ζ η (by decide) (by decide) (by decide)
      hlt

variable (γ δ) in
/-- **Complete elimination at $n = 16$ for Lucas pairs**: every Lucas pair $(\gamma, \delta, P, Q)$
admits a Lucas primitive prime divisor of $L_{16}(P, Q)$. -/
theorem exists_isLucasPrimitiveDivisor_sixteen [h : IsLucasPair γ δ P Q] :
    ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 16 ℓ := by
  obtain ⟨ζ, η, _, hLP⟩ := h.exists_isLehmerPair
  obtain ⟨p, hp⟩ := @exists_primitiveDivisor_sixteen ζ η (P ^ 2) Q hLP
  have hp' := (@isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd ζ η (P ^ 2) Q hLP 16 p
    (by decide)).mp hp
  exact ⟨p, (isLucasPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd γ δ (by decide)).mpr hp'⟩

variable (γ δ) in
/-- **Complete classification of $8$-defective Lucas pairs**: for every Lucas pair
$(\gamma, \delta, P, Q)$ with $P > 0$, $L_8(P, Q)$ admits no Lucas primitive prime divisor if and
only if $(P, Q) = (1, 2)$ or $(P, Q) = (2, 7)$. -/
theorem not_exists_isLucasPrimitiveDivisor_eight_iff [h : IsLucasPair γ δ P Q] (hP : 0 < P) :
    (¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 8 ℓ) ↔ (P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 7) := by
  obtain ⟨ζ, η, _, hLP⟩ := h.exists_isLehmerPair
  have hphi8 : lehmerCyclotomicInt (P ^ 2) Q 8 = 2 * (Q - P ^ 2) ^ 2 - P ^ 4 := by
    rw [@lehmerCyclotomicInt_eight ζ η (P ^ 2) Q hLP]; ring
  constructor
  · intro hno
    have hdvd := natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_lucasPrimitiveDivisor
      γ δ (n := 8) (by decide) (by decide) (by decide) hno
    have hmpf : (8 / Nat.gcd 8 3).maxPrimeFac = 2 := by
      rw [show 8 / Nat.gcd 8 3 = 2 ^ 3 by decide, nat_maxPrimeFac_two_pow (by decide)]
    rw [hmpf] at hdvd
    have hcases : (lehmerCyclotomicInt (P ^ 2) Q 8).natAbs = 1 ∨
        (lehmerCyclotomicInt (P ^ 2) Q 8).natAbs = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd
    rw [hphi8] at hcases
    rcases hcases with h1 | h2
    · rcases Int.natAbs_eq_iff.mp h1 with hp1 | hm1
      · norm_num at hp1
        obtain ⟨hP1, hQ1⟩ :=
          Diophantine.PellQuarticGap.int_pow_four_add_one_eq_two_mul_sq_iff.mp
            (by linarith : P ^ 4 + 1 = 2 * (Q - P ^ 2) ^ 2)
        have hPeq : P = 1 := by omega
        subst hPeq; have := h.Q_ne_zero; left; omega
      · exfalso
        norm_num at hm1
        set p : ℕ := P.natAbs
        set y : ℕ := (Q - P ^ 2).natAbs
        have hp_pos : 1 ≤ p := Int.natAbs_pos.mpr (by omega)
        have hnat : p ^ 4 = 2 * y ^ 2 + 1 := by
          dsimp only [p, y]
          zify; rw [show |P| ^ 4 = (|P| ^ 2) ^ 2 by ring, sq_abs, sq_abs]; linarith
        have hp_odd : p % 2 = 1 := by
          have h2 := nat_odd_of_sq_eq_even_add_one (X := p ^ 2) (m := y ^ 2) (by linarith)
          rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h0 | h1
          · exfalso; rw [sq, Nat.mul_mod, h0] at h2; omega
          · exact h1
        have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_pos
        have hfac : (p ^ 2 - 1) * (p ^ 2 + 1) = 2 * y ^ 2 := by
          zify [hp2]
          have : (p : ℤ) ^ 4 = 2 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hnat
          linarith
        rcases Nat.odd_iff.mpr hp_odd with ⟨q, hq⟩
        set r : ℕ := 2 * q ^ 2 + 2 * q + 1
        have hr : p ^ 2 + 1 = 2 * r := by rw [hq]; dsimp only [r]; ring
        have hr_odd : r % 2 = 1 := by dsimp only [r]; omega
        have hmul_r : (p ^ 2 - 1) * r = y ^ 2 := by
          have : (p ^ 2 - 1) * (2 * r) = 2 * y ^ 2 := by rw [← hr, hfac]
          linarith
        have hcop_r : Nat.Coprime (p ^ 2 - 1) r := by
          refine Nat.coprime_of_dvd fun l hl hl1 hl2 ↦ ?_
          have hrel : (p ^ 2 - 1) + 2 = 2 * r := by omega
          have hl_eq : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
            ((Nat.dvd_add_right hl1).mp (hrel.symm ▸ dvd_mul_of_dvd_right hl2 2))
          rw [hl_eq] at hl2; omega
        obtain ⟨a, ha⟩ := nat_exists_pow_of_mul_eq_pow_of_coprime (by omega) hcop_r hmul_r
        have hp1 : p = 1 := by
          have hsq : a ^ 2 + 1 = p ^ 2 := by omega
          by_cases ha0 : a = 0
          · exact nat_eq_one_of_pow_eq_one (by omega) (by rw [ha0] at hsq; omega : p ^ 2 = 1)
          · exfalso
            have h2' : a ^ 2 + 1 < (a + 1) ^ 2 := by
              have : 1 ≤ a := by omega
              linarith [show (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 by ring]
            exact nat_sq_ne_of_between (by omega : a ^ 2 < a ^ 2 + 1) h2' hsq.symm
        have hPeq : P = 1 := by omega
        have hQeq : Q = 1 := by
          have := sq_eq_zero_iff.mp (by rw [hPeq] at hm1; linarith : (Q - 1) ^ 2 = 0); omega
        have hδ_ne : δ ≠ 0 := right_ne_zero_of_mul (by rw [h.mul_eq, hQeq]; norm_num)
        have hquad : (γ / δ) ^ 2 + (γ / δ) + 1 = 0 := by
          have hadd : γ + δ = 1 := by simpa [hPeq] using h.add_eq
          have hmul : γ * δ = 1 := by simpa [hQeq] using h.mul_eq
          field_simp [hδ_ne]; linear_combination (γ + δ + 1) * hadd - hmul
        exact h.not_rootOfUnity 3 (by omega) (by linear_combination (γ / δ - 1) * hquad)
    · rcases Int.natAbs_eq_iff.mp h2 with hp2 | hm2
      · norm_num at hp2
        rcases Int.prime_two.dvd_of_dvd_pow
          (⟨(Q - P ^ 2) ^ 2 - 1, by linarith⟩ : (2 : ℤ) ∣ P ^ 4) with ⟨p, rfl⟩
        have hnat : (Q - 4 * p ^ 2).natAbs ^ 2 = 8 * p.natAbs ^ 4 + 1 := by
          zify; rw [sq_abs, show |p| ^ 4 = (|p| ^ 2) ^ 2 by ring, sq_abs]; linarith
        obtain ⟨hZ, hp1⟩ :=
          nat_sq_eq_eight_mul_pow_four_add_one (Int.natAbs_pos.mpr (by omega)) hnat
        have hpeq : p = 1 := by omega
        subst hpeq
        rcases Int.natAbs_eq_iff.mp hZ with hQ7 | hQ1
        · norm_num at hQ7; right; omega
        · exfalso
          norm_num at hQ1
          have hQeq : Q = 1 := by omega
          have hsub : (γ - δ) ^ 2 = 0 := by
            have h1 : (γ - δ) ^ 2 = (γ + δ) ^ 2 - 4 * (γ * δ) := by ring
            rw [h1, h.add_eq, h.mul_eq, hQeq]; norm_num
          exact h.gamma_ne_delta (2 * 1) Q (sub_eq_zero.mp (sq_eq_zero_iff.mp hsub))
      · exfalso
        norm_num at hm2
        rcases Int.prime_two.dvd_of_dvd_pow
          (⟨(Q - P ^ 2) ^ 2 + 1, by linarith⟩ : (2 : ℤ) ∣ P ^ 4) with ⟨p, rfl⟩
        have hrel : (Q - 4 * p ^ 2) ^ 2 + 1 = 8 * p ^ 4 := by linarith
        rcases int_sq_emod_four (Q - 4 * p ^ 2) with h0 | h1 <;> omega
  · intro hPQ ⟨ℓ, hℓ⟩
    obtain ⟨hℓ_prime, hℓ_dvd, hℓ_ndvd⟩ :=
      (isLucasPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd γ δ (by decide)).mp hℓ
    rw [hphi8] at hℓ_dvd
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hℓ_dvd
      exact hℓ_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hℓ_dvd)
    · norm_num at hℓ_dvd
      have hℓ_eq : ℓ = 2 :=
        (Nat.prime_dvd_prime_iff_eq hℓ_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hℓ_dvd)
      exact hℓ_ndvd (hℓ_eq ▸ by decide)

variable (γ δ) in
/-- Contrapositive characterization of $8$-primitive Lucas pairs with $P > 0$: $L_8(P, Q)$ admits
a Lucas primitive prime divisor if and only if $(P, Q) \notin \{(1, 2), (2, 7)\}$. -/
theorem exists_isLucasPrimitiveDivisor_eight_iff [h : IsLucasPair γ δ P Q] (hP : 0 < P) :
    (∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 8 ℓ) ↔ ¬ ((P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 7)) := by
  rw [← not_exists_isLucasPrimitiveDivisor_eight_iff γ δ hP, not_not]

private lemma tzanakis_abs_eq_one_iff {x y : ℤ} :
    (x ^ 3 - 3 * x * y ^ 2 - y ^ 3).natAbs = 1 ↔
      ((x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨
        (x = 2 ∧ y = 1) ∨ (x = -3 ∧ y = 2) ∨ (x = 1 ∧ y = -3)) ∨
      ((-x = 1 ∧ -y = 0) ∨ (-x = 0 ∧ -y = -1) ∨ (-x = -1 ∧ -y = 1) ∨
        (-x = 2 ∧ -y = 1) ∨ (-x = -3 ∧ -y = 2) ∨ (-x = 1 ∧ -y = -3)) := by
  rw [Int.natAbs_eq_iff, show ((1 : ℕ) : ℤ) = 1 by rfl,
    Int.cube_sub_three_mul_mul_sq_sub_cube_eq_one_iff,
    show (x ^ 3 - 3 * x * y ^ 2 - y ^ 3 = -1 ↔ (-x) ^ 3 - 3 * (-x) * (-y) ^ 2 - (-y) ^ 3 = 1) by
      constructor <;> intro h <;> linarith,
    Int.cube_sub_three_mul_mul_sq_sub_cube_eq_one_iff]

variable (ζ η) in
/-- **Complete unit-case classification at $n = 9$**: for every Lehmer pair
$(\zeta, \eta, c_1, c_2)$ with $c_1 > 0$, $|\phi_9(c_1, c_2)| = 1$ if and only if
$(c_1, c_2) \in \{(7, 2), (7, 3)\}$. -/
theorem natAbs_lehmerCyclotomicInt_nine_eq_one_iff [hP : IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) :
    (lehmerCyclotomicInt c₁ c₂ 9).natAbs = 1 ↔ (c₁ = 7 ∧ c₂ = 2) ∨ (c₁ = 7 ∧ c₂ = 3) := by
  rw [lehmerCyclotomicInt_nine ζ η]
  have hf : cyclotomicCubicFormNine.eval (c₁ - 2 * c₂) c₂ =
      (c₁ - 2 * c₂) ^ 3 - 3 * (c₁ - 2 * c₂) * (-c₂) ^ 2 - (-c₂) ^ 3 := by
    simp only [cyclotomicCubicFormNine, PaperLib.BinaryCubicForm.eval_mk]; ring
  rw [hf, tzanakis_abs_eq_one_iff]
  have hc2_ne : c₂ ≠ 0 := hP.c2_ne_zero
  have hdisc_ne : c₁ - 4 * c₂ ≠ 0 := isLehmerPair_disc_ne_zero (ζ := ζ) (η := η)
  constructor
  · intro h
    have hfilt : (c₁ = 7 ∧ c₂ = 2) ∨ (c₁ = 7 ∧ c₂ = 3) ∨
        (c₁ = 2 ∧ c₂ = 1) ∨ (c₁ = 3 ∧ c₂ = 1) := by
      rcases h with (h | h | h | h | h | h) | (h | h | h | h | h | h) <;> omega
    rcases hfilt with h1 | h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso; have := (two_le_natAbs_c2_of_mul_disc_neg (ζ := ζ) (η := η) (c₁ := 2) (c₂ := 1)
        (by decide)).2; omega
    · exfalso; have := (two_le_natAbs_c2_of_mul_disc_neg (ζ := ζ) (η := η) (c₁ := 3) (c₂ := 1)
        (by decide)).2; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)))))

variable (ζ η) in
/-- **Complete unit-case classification at $n = 18$**: for every Lehmer pair
$(\zeta, \eta, c_1, c_2)$ with $c_1 > 0$, $|\phi_{18}(c_1, c_2)| = 1$ if and only if
$(c_1, c_2) \in \{(1, 2), (5, 3)\}$. -/
theorem natAbs_lehmerCyclotomicInt_eighteen_eq_one_iff [hP : IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) :
    (lehmerCyclotomicInt c₁ c₂ 18).natAbs = 1 ↔ (c₁ = 1 ∧ c₂ = 2) ∨ (c₁ = 5 ∧ c₂ = 3) := by
  rw [lehmerCyclotomicInt_eighteen ζ η]
  have hf : cyclotomicCubicFormEighteen.eval (c₁ - 2 * c₂) c₂ =
      (c₁ - 2 * c₂) ^ 3 - 3 * (c₁ - 2 * c₂) * c₂ ^ 2 - c₂ ^ 3 := by
    simp only [cyclotomicCubicFormEighteen, PaperLib.BinaryCubicForm.eval_mk]; ring
  rw [hf, tzanakis_abs_eq_one_iff]
  have hc2_ne : c₂ ≠ 0 := hP.c2_ne_zero
  have hdisc_ne : c₁ - 4 * c₂ ≠ 0 := isLehmerPair_disc_ne_zero (ζ := ζ) (η := η)
  constructor
  · intro h
    have hfilt : (c₁ = 1 ∧ c₂ = 2) ∨ (c₁ = 5 ∧ c₂ = 3) ∨
        (c₁ = 1 ∧ c₂ = 1) ∨ (c₁ = 2 ∧ c₂ = 1) := by
      rcases h with (h | h | h | h | h | h) | (h | h | h | h | h | h) <;> omega
    rcases hfilt with h1 | h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso; have := (two_le_natAbs_c2_of_mul_disc_neg (ζ := ζ) (η := η) (c₁ := 1) (c₂ := 1)
        (by decide)).2; omega
    · exfalso; have := (two_le_natAbs_c2_of_mul_disc_neg (ζ := ζ) (η := η) (c₁ := 2) (c₂ := 1)
        (by decide)).2; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)))))

private lemma int_pow_four_emod_five (a : ℤ) : a ^ 4 % 5 = 0 ∨ a ^ 4 % 5 = 1 := by
  have hq : a = 5 * (a / 5) + a % 5 := (Int.mul_ediv_add_emod a 5).symm
  have hmod : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h <;> [left; right; right; right; right] <;>
    (rw [h] at hq; rw [hq]; ring_nf; omega)

private lemma int_sq_emod_three (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  have hq : a = 3 * (a / 3) + a % 3 := (Int.mul_ediv_add_emod a 3).symm
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h | h | h <;> [left; right; right] <;>
    (rw [h] at hq; rw [hq]; ring_nf; omega)

variable (γ δ) in
/-- Modulo-$5$ elimination at $n = 10$ for Lucas pairs: $\phi_{10}(P^2, Q) \ne -1$ for every Lucas
pair $(\gamma, \delta, P, Q)$. (By contrast, $\phi_{10}(P^2, Q) = -5$ is attained by the defective
Lucas pairs $(5, 7)$ and $(5, 18)$.) -/
theorem lehmerCyclotomicInt_ten_ne_neg_one [h : IsLucasPair γ δ P Q] :
    lehmerCyclotomicInt (P ^ 2) Q 10 ≠ -1 := by
  obtain ⟨ζ, η, _, hLP⟩ := h.exists_isLehmerPair
  rw [@lehmerCyclotomicInt_ten ζ η (P ^ 2) Q hLP]
  intro h10
  have hrel : P ^ 4 + 5 * (Q ^ 2 - P ^ 2 * Q) = -1 := by linarith
  rcases int_pow_four_emod_five P with h0 | h1 <;> omega

variable (γ δ) in
/-- Modulo-$3$ elimination at $n = 12$ for Lucas pairs:
$\phi_{12}(P^2, Q) \notin \{-1, 2, 3, -6\}$ for every Lucas pair $(\gamma, \delta, P, Q)$. -/
theorem lehmerCyclotomicInt_twelve_mod_three_elim [h : IsLucasPair γ δ P Q] :
    lehmerCyclotomicInt (P ^ 2) Q 12 ≠ -1 ∧
      lehmerCyclotomicInt (P ^ 2) Q 12 ≠ 2 ∧
      lehmerCyclotomicInt (P ^ 2) Q 12 ≠ 3 ∧
      lehmerCyclotomicInt (P ^ 2) Q 12 ≠ -6 := by
  obtain ⟨ζ, η, _, hLP⟩ := h.exists_isLehmerPair
  rw [@lehmerCyclotomicInt_twelve ζ η (P ^ 2) Q hLP]
  have hrew : (P ^ 2) ^ 2 - 4 * P ^ 2 * Q + Q ^ 2 = (Q - 2 * P ^ 2) ^ 2 - 3 * P ^ 4 := by ring
  rw [hrew]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; rcases int_sq_emod_three (Q - 2 * P ^ 2) with h | h <;> omega
  · intro heq; rcases int_sq_emod_three (Q - 2 * P ^ 2) with h | h <;> omega
  · intro heq
    rcases Int.prime_three.dvd_of_dvd_pow
      (⟨P ^ 4 + 1, by linarith⟩ : (3 : ℤ) ∣ (Q - 2 * P ^ 2) ^ 2) with ⟨k, hk⟩
    have hrel : 3 * k ^ 2 - (P ^ 2) ^ 2 = 1 := by rw [hk] at heq; linarith
    rcases int_sq_emod_three (P ^ 2) with h | h <;> omega
  · intro heq
    rcases Int.prime_three.dvd_of_dvd_pow
      (⟨P ^ 4 - 2, by linarith⟩ : (3 : ℤ) ∣ (Q - 2 * P ^ 2) ^ 2) with ⟨k, hk⟩
    have hrel : 3 * k ^ 2 - (P ^ 2) ^ 2 = -2 := by rw [hk] at heq; linarith
    rcases int_sq_emod_three (P ^ 2) with h | h <;> omega

variable (γ δ) in
/-- Quartic classification at $n = 12$ for even $P > 0$: if $(\gamma, \delta, P, Q)$ is a Lucas
pair with $P > 0$ even and $\phi_{12}(P^2, Q) = 1$, then $(P, Q) = (2, 15)$. -/
theorem lehmerCyclotomicInt_twelve_eq_one_of_even_P [h : IsLucasPair γ δ P Q]
    (hP : 0 < P) (hPeven : Even P) (h12 : lehmerCyclotomicInt (P ^ 2) Q 12 = 1) :
    P = 2 ∧ Q = 15 := by
  obtain ⟨ζ, η, _, hLP⟩ := h.exists_isLehmerPair
  rw [@lehmerCyclotomicInt_twelve ζ η (P ^ 2) Q hLP] at h12
  rcases hPeven with ⟨w, rfl⟩
  have hnat : (Q - 2 * (w + w) ^ 2).natAbs ^ 2 = 48 * w.natAbs ^ 4 + 1 := by
    zify; rw [sq_abs, show |w| ^ 4 = (|w| ^ 2) ^ 2 by ring, sq_abs]; linarith
  obtain ⟨hX, hw1⟩ := nat_sq_eq_48_mul_pow_four_add_one (Int.natAbs_pos.mpr (by omega)) hnat
  have hweq : w = 1 := by omega
  subst hweq
  rcases Int.natAbs_eq_iff.mp hX with hQ15 | hQ1
  · norm_num at hQ15; omega
  · exfalso
    norm_num at hQ1
    have hQeq : Q = 1 := by omega
    have hsub : (γ - δ) ^ 2 = 0 := by
      have h1 : (γ - δ) ^ 2 = (γ + δ) ^ 2 - 4 * (γ * δ) := by ring
      rw [h1, h.add_eq, h.mul_eq, hQeq]; norm_num
    exact h.gamma_ne_delta (1 + 1) Q (sub_eq_zero.mp (sq_eq_zero_iff.mp hsub))

variable (ζ η) in
/-- Modulo-$5$ elimination at $n = 20$ for Lehmer pairs:
$\phi_{20}(c_1, c_2) \notin \{-1, -5\}$ for every Lehmer pair $(\zeta, \eta, c_1, c_2)$. -/
theorem lehmerCyclotomicInt_twenty_ne_neg_one_and_neg_five [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 20 ≠ -1 ∧ lehmerCyclotomicInt c₁ c₂ 20 ≠ -5 := by
  rw [lehmerCyclotomicInt_twenty ζ η]
  simp only [cyclotomicQuarticFormTwenty, PaperLib.BinaryQuarticForm.eval_mk]
  set u : ℤ := c₁ - 2 * c₂
  set v : ℤ := c₂
  refine ⟨?_, ?_⟩
  · intro heq
    have hrel : u ^ 4 + 5 * (v ^ 4 - u ^ 2 * v ^ 2) = -1 := by linarith
    rcases int_pow_four_emod_five u with h | h <;> omega
  · intro heq
    have h5prime : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_five
    rcases h5prime.dvd_of_dvd_pow
      (⟨u ^ 2 * v ^ 2 - v ^ 4 - 1, by linarith⟩ : (5 : ℤ) ∣ u ^ 4) with ⟨w, hw⟩
    have hrel : v ^ 4 + 5 * (25 * w ^ 4 - 5 * w ^ 2 * v ^ 2) = -1 := by
      rw [hw] at heq; linarith
    rcases int_pow_four_emod_five v with h | h <;> omega

variable (ζ η) in
/-- Modulo-$3$ elimination at $n = 24$ for Lehmer pairs:
$\phi_{24}(c_1, c_2) \notin \{-1, 2\}$ for every Lehmer pair $(\zeta, \eta, c_1, c_2)$. -/
theorem lehmerCyclotomicInt_twentyFour_ne_neg_one_and_two [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 24 ≠ -1 ∧ lehmerCyclotomicInt c₁ c₂ 24 ≠ 2 := by
  rw [lehmerCyclotomicInt_twentyFour ζ η]
  simp only [cyclotomicQuarticFormTwentyFour, PaperLib.BinaryQuarticForm.eval_mk]
  set u : ℤ := c₁ - 2 * c₂
  set v : ℤ := c₂
  have hrew : 1 * u ^ 4 + 0 * u ^ 3 * v + -4 * u ^ 2 * v ^ 2 + 0 * u * v ^ 3 + 1 * v ^ 4 =
      (u ^ 2 - 2 * v ^ 2) ^ 2 - 3 * v ^ 4 := by ring
  rw [hrew]
  exact ⟨fun heq ↦ by rcases int_sq_emod_three (u ^ 2 - 2 * v ^ 2) with h | h <;> omega,
    fun heq ↦ by rcases int_sq_emod_three (u ^ 2 - 2 * v ^ 2) with h | h <;> omega⟩

variable (ζ η) in
/-- Quartic classification at $n = 24$ for even $c_2$: if $(\zeta, \eta, c_1, c_2)$ is a Lehmer
pair with $c_1 > 0$, $c_2$ even, and $\phi_{24}(c_1, c_2) = 1$, then
$(c_1, c_2) \in \{(3, 2), (5, 2)\}$. -/
theorem lehmerCyclotomicInt_twentyFour_eq_one_of_even_c2 [hP : IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hc₂_even : Even c₂) (h24 : lehmerCyclotomicInt c₁ c₂ 24 = 1) :
    (c₁ = 3 ∧ c₂ = 2) ∨ (c₁ = 5 ∧ c₂ = 2) := by
  rw [lehmerCyclotomicInt_twentyFour ζ η] at h24
  simp only [cyclotomicQuarticFormTwentyFour, PaperLib.BinaryQuarticForm.eval_mk] at h24
  have hc2_ne : c₂ ≠ 0 := hP.c2_ne_zero
  rcases hc₂_even with ⟨w, rfl⟩
  set u : ℤ := c₁ - 2 * (w + w)
  have hnat : (u ^ 2 - 2 * (w + w) ^ 2).natAbs ^ 2 = 48 * w.natAbs ^ 4 + 1 := by
    zify; rw [sq_abs, show |w| ^ 4 = (|w| ^ 2) ^ 2 by ring, sq_abs]; linarith
  obtain ⟨hX, hw1⟩ := nat_sq_eq_48_mul_pow_four_add_one (Int.natAbs_pos.mpr (by omega)) hnat
  have hw2 : w ^ 2 = 1 := by
    have := Int.natAbs_sq w; rw [hw1] at this; norm_num at this; linarith
  rcases Int.natAbs_eq_iff.mp hX with h | h
  · exfalso
    norm_num at h
    exact nat_sq_ne_of_between (a := 3) (by decide) (by decide)
      (by zify; rw [sq_abs]; linarith : u.natAbs ^ 2 = 15)
  · norm_num at h
    have hu_sq : u.natAbs ^ 2 = 1 := by zify; rw [sq_abs]; linarith
    have hu_abs : u.natAbs = 1 := nat_eq_one_of_pow_eq_one (by omega) hu_sq
    have hu1 : u = 1 ∨ u = -1 := by
      rcases Int.natAbs_eq_iff.mp hu_abs with h1 | h2 <;> [left; right] <;> norm_num at * <;> omega
    have hw_cases : w = 1 ∨ w = -1 := by
      rcases Int.natAbs_eq_iff.mp hw1 with h1 | h2 <;> [left; right] <;> norm_num at * <;> omega
    rcases hw_cases with rfl | rfl <;> rcases hu1 with h' | h' <;> omega

end MediumIndexEliminations

/-! ### Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

private lemma exists_isLucasPair_complex_of_disc_neg {P Q : ℤ} (hP : P ≠ 0)
    (hcop : IsCoprime P Q) (hQ : 1 < Q.natAbs) (hdisc : P ^ 2 < 4 * Q) :
    ∃ γ δ : ℂ, IsLucasPair γ δ P Q := by
  set d : ℝ := ((4 * Q - P ^ 2 : ℤ) : ℝ)
  have hd_pos : 0 < d := by dsimp only [d]; exact_mod_cast (by omega : (0 : ℤ) < 4 * Q - P ^ 2)
  set γ : ℂ := ((P : ℝ) + Complex.I * Real.sqrt d) / 2
  set δ : ℂ := ((P : ℝ) - Complex.I * Real.sqrt d) / 2
  refine ⟨γ, δ, isLucasPair_of_one_lt_natAbs_Q
    (by dsimp only [γ, δ]; push_cast; ring) ?_ hP hcop hQ⟩
  dsimp only [γ, δ]
  have hsq : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt hd_pos.le
  calc ((P : ℂ) + Complex.I * Real.sqrt d) / 2 *
        (((P : ℂ) - Complex.I * Real.sqrt d) / 2)
      = ((P : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt d : ℂ) ^ 2) / 4 := by ring
    _ = ((P : ℂ) ^ 2 + (d : ℂ)) / 4 := by rw [Complex.I_sq, hsq]; ring
    _ = (Q : ℂ) := by dsimp only [d]; push_cast; ring

-- Witness 1 (n = 8 defective Lucas pairs): (1, 2) and (2, 7) are genuine Lucas pairs with no
-- Lucas primitive prime divisor at n = 8.
example :
    (∃ γ δ : ℂ, IsLucasPair γ δ 1 2 ∧ ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor 1 2 8 ℓ) ∧
      (∃ γ δ : ℂ, IsLucasPair γ δ 2 7 ∧ ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor 2 7 8 ℓ) := by
  obtain ⟨γ₁, δ₁, h1⟩ :=
    exists_isLucasPair_complex_of_disc_neg (P := 1) (Q := 2) (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide) (by decide)
  obtain ⟨γ₂, δ₂, h2⟩ :=
    exists_isLucasPair_complex_of_disc_neg (P := 2) (Q := 7) (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide) (by decide)
  exact ⟨⟨γ₁, δ₁, h1, (@not_exists_isLucasPrimitiveDivisor_eight_iff γ₁ δ₁ 1 2 h1
      (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨γ₂, δ₂, h2, (@not_exists_isLucasPrimitiveDivisor_eight_iff γ₂ δ₂ 2 7 h2
      (by decide)).mpr (Or.inr ⟨rfl, rfl⟩)⟩⟩

-- Witness 2 (sharpness at n = 10): (P, Q) = (5, 7) is a Lucas pair with φ_10(25, 7) = -5
-- (showing that -5 cannot be excluded in `lehmerCyclotomicInt_ten_ne_neg_one`), and L_10(5, 7)
-- has no Lucas primitive prime divisor.
example :
    ∃ γ δ : ℂ, IsLucasPair γ δ 5 7 ∧ lehmerCyclotomicInt (5 ^ 2) 7 10 = -5 ∧
      ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor 5 7 10 ℓ := by
  obtain ⟨γ, δ, hL⟩ :=
    exists_isLucasPair_complex_of_disc_neg (P := 5) (Q := 7) (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide) (by decide)
  obtain ⟨ζ, η, _, hLP⟩ := hL.exists_isLehmerPair
  have h10 : lehmerCyclotomicInt (5 ^ 2) 7 10 = -5 := by
    rw [@lehmerCyclotomicInt_ten ζ η (5 ^ 2) 7 hLP]; norm_num
  refine ⟨γ, δ, hL, h10, ?_⟩
  rintro ⟨ℓ, hℓ⟩
  obtain ⟨hℓp, hℓd, hℓnd⟩ :=
    (@isLucasPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd γ δ 5 7 hL 10 ℓ (by decide)).mp hℓ
  rw [h10] at hℓd
  have hℓeq : ℓ = 5 :=
    (Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_five).mp (Int.natCast_dvd_natCast.mp (dvd_neg.mp hℓd))
  exact hℓnd (hℓeq ▸ by decide)

-- Witness 3 (n = 12 even-P unit solution): (P, Q) = (2, 15) is a Lucas pair with φ_12(4, 15) = 1.
example : ∃ γ δ : ℂ, IsLucasPair γ δ 2 15 ∧ lehmerCyclotomicInt (2 ^ 2) 15 12 = 1 := by
  obtain ⟨γ, δ, hL⟩ :=
    exists_isLucasPair_complex_of_disc_neg (P := 2) (Q := 15) (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide) (by decide)
  obtain ⟨ζ, η, _, hLP⟩ := hL.exists_isLehmerPair
  exact ⟨γ, δ, hL, by rw [@lehmerCyclotomicInt_twelve ζ η (2 ^ 2) 15 hLP]; norm_num⟩

-- Witness 4 (n = 16 primitive divisor existence on Fibonacci): L_16(1, -1) has a primitive divisor.
example : ∃ ℓ : ℕ, IsLucasPrimitiveDivisor 1 (-1) 16 ℓ :=
  exists_isLucasPrimitiveDivisor_sixteen fibLehmerZeta fibLehmerEta

end NonVacuityAndSharpness

end PaperLib.NumberTheory.LucasLehmer
