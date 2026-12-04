/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic

import PaperLib.FieldTheory.DifferentialGalois.ElementaryExtension
import Mathlib.NumberTheory.Real.Irrational

/-!
# Kolchin's Algebraic Dependence Theorem for Exponential Elements

This module proves Kolchin's multiplicative characterization of algebraic dependence for families
of exponential elements whose logarithmic derivatives belong to a differential base field `B`,
together with an integral-domain units formulation and private separation witnesses. All results
are proved unconditionally under standard Lean axioms:

1. **Integral-domain and units formulation**:
   over a differential field `(B, D_B)` and an integral-domain differential algebra `(R, D_R)`
   extending `D_B` in which proportional derivatives `D_R x * y = x * D_R y` (`y ≠ 0`) force
   `x = algebraMap B R b * y` for some `b : B`, a finite family `f : ι → Rˣ` with
   `D_R (f i) = algebraMap B R b_i * f i` is algebraically dependent over `B` if and only if some
   nontrivial integer-exponent power product `∏ i, f i ^ a i` lies in `Set.range (algebraMap B R)`.
2. **Differential-field formulation**:
   for a differential field extension `(E, D_E)` of `(B, D_B)` whose constants lie in
   `Set.range (algebraMap B E)` and nonzero elements `f : ι → E` with logarithmic derivatives in
   `B`, algebraic dependence of `f` over `B` is equivalent to the existence of `a : ι → ℤ`,
   `a ≠ 0`, such that `∏ i, f i ^ a i ∈ Set.range (algebraMap B E)`.
3. **Private positive and hypothesis-sharpness witnesses**:
   - Over `B = RatFunc ℚ`, both the strict exponential field extension
     `(RatFunc (RatFunc ℚ), expRatFuncDerivation D_B 1)` (`f = ![X, X ^ 2]` dependent, `![X]`
     algebraically independent) and the non-field Laurent domain
     `((RatFunc ℚ)[T;T⁻¹], expLaurentDerivation D_B 1)` (`![T 1, T 2]` dependent) satisfy every
     hypothesis and illustrate both theorems.
   - Over `B = ℚ`, `E = ℝ`, with zero derivations and `f 0 = 1 + √2`, every hypothesis except
     constant exhaustion holds and `f` is algebraically dependent over `ℚ`, yet
     `(1 + √2) ^ a ∉ Set.range (algebraMap ℚ ℝ)` for every `a ≠ 0`, demonstrating sharpness of
     the constant hypothesis.

## Main results

- `PaperLib.Derivation.not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units`,
  `PaperLib.Derivation.algebraicIndependent_iff_forall_prod_zpow_notMem_range_of_units`
- `PaperLib.Derivation.not_algebraicIndependent_iff_exists_prod_zpow_mem_range`,
  `PaperLib.Derivation.algebraicIndependent_iff_forall_prod_zpow_notMem_range`

## References

- E. R. Kolchin, *Algebraic groups and algebraic dependence*, Amer. J. Math. **90** (1968),
  1151–1164, `doi:10.2307/2373294`.
- E. R. Kolchin, *Differential Algebra and Algebraic Groups*, Pure and Applied Mathematics **54**,
  Academic Press, 1973, ISBN `0-12-417650-X`.
-/

open scoped Polynomial LaurentPolynomial

namespace PaperLib.Derivation

open _root_.Derivation

public section

section Helpers

private lemma prod_zpow_mul_prod_natPow {ι R : Type*} [Fintype ι] [CommRing R]
    (f : ι → Rˣ) {a : ι → ℤ} {b c : ι → ℕ}
    (h : ∀ i : ι, a i + (b i : ℤ) = (c i : ℤ)) :
    ((∏ i : ι, f i ^ a i : Rˣ) : R) * ∏ i : ι, (f i : R) ^ b i =
      ∏ i : ι, (f i : R) ^ c i := by
  have hunit : (∏ i : ι, f i ^ a i) * (∏ i : ι, f i ^ b i) = ∏ i : ι, f i ^ c i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast (f i) (b i), ← zpow_natCast (f i) (c i), ← zpow_add, h i]
  have hcoe := congrArg (fun u : Rˣ ↦ (u : R)) hunit
  simpa only [Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val] using hcoe

private lemma zpow_notMem_range_of_pow_notMem_range {F K : Type*} [Field F] [Field K]
    (φ : F →+* K) {x : K} (hx : ∀ n : ℕ, 1 ≤ n → x ^ n ∉ Set.range φ)
    {k : ℤ} (hk : k ≠ 0) : x ^ k ∉ Set.range φ := by
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    rintro ⟨c, hc⟩
    rw [zpow_neg, zpow_natCast] at hc
    have hinv : x ^ n = φ c⁻¹ := by
      have := congrArg Inv.inv hc
      simpa only [inv_inv, map_inv₀] using this.symm
    exact hx n (by omega) ⟨c⁻¹, hinv.symm⟩
  · exact absurd rfl hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
    rw [zpow_natCast]
    exact hx n (by omega)

end Helpers

section KolchinUnits

variable {C B R : Type*} [CommSemiring C] [Field B] [CommRing R] [IsDomain R]
  [Algebra C B] [Algebra C R] [Algebra B R]

omit [IsDomain R] [Algebra C B] in
private lemma deriv_prod_pow {ι : Type*} [Fintype ι] (D_R : Derivation C R R)
    (f : ι → Rˣ) (a : ι → B) (ha : ∀ i : ι, D_R (f i : R) = algebraMap B R (a i) * (f i : R))
    (e : ι →₀ ℕ) :
    D_R (∏ i : ι, (f i : R) ^ e i) =
      algebraMap B R (∑ i : ι, (e i : B) * a i) * ∏ i : ι, (f i : R) ^ e i := by
  classical
  rw [D_R.leibniz_prod Finset.univ (fun i ↦ (f i : R) ^ e i)]
  have hterm : ∀ j ∈ Finset.univ,
      (∏ i ∈ Finset.univ.erase j, (f i : R) ^ e i) • D_R ((f j : R) ^ e j) =
        algebraMap B R ((e j : B) * a j) * ∏ i : ι, (f i : R) ^ e i := fun j hj ↦ by
    rw [smul_eq_mul, D_R.leibniz_pow]
    rcases Nat.eq_zero_or_pos (e j) with hej | hej
    · simp [hej]
    · have hpow : (f j : R) ^ (e j - 1) * (f j : R) = (f j : R) ^ e j := by
        rw [← pow_succ, Nat.sub_add_cancel hej]
      rw [ha j, smul_eq_mul, nsmul_eq_mul, ← map_natCast (algebraMap B R) (e j)]
      calc
        (∏ i ∈ Finset.univ.erase j, (f i : R) ^ e i) *
            (algebraMap B R (e j : B) *
              ((f j : R) ^ (e j - 1) * (algebraMap B R (a j) * (f j : R))))
            = algebraMap B R ((e j : B) * a j) *
                ((f j : R) ^ (e j - 1) * (f j : R) *
                  ∏ i ∈ Finset.univ.erase j, (f i : R) ^ e i) := by
              rw [map_mul]; ring
        _ = algebraMap B R ((e j : B) * a j) * ∏ i : ι, (f i : R) ^ e i := by
              rw [hpow, Finset.mul_prod_erase Finset.univ (fun i ↦ (f i : R) ^ e i) hj]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum]

omit [IsDomain R] in
private lemma aeval_monomial_units {ι : Type*} [Fintype ι] (f : ι → Rˣ)
    (e : ι →₀ ℕ) (b : B) :
    MvPolynomial.aeval (fun i : ι ↦ (f i : R)) (MvPolynomial.monomial e b) =
      algebraMap B R b * ∏ i : ι, (f i : R) ^ e i := by
  rw [MvPolynomial.aeval_monomial, e.prod_fintype _ fun _ ↦ pow_zero _]

omit [IsDomain R] in
private lemma isUnit_prod_pow {ι : Type*} [Fintype ι] (f : ι → Rˣ) (e : ι →₀ ℕ) :
    IsUnit (∏ i : ι, (f i : R) ^ e i) := by
  have hcoe : ((∏ i : ι, f i ^ e i : Rˣ) : R) = ∏ i : ι, (f i : R) ^ e i := by
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  exact hcoe ▸ Units.isUnit _

omit [IsDomain R] in
private lemma deriv_aeval_eq_aeval_dlog {ι : Type*} [Fintype ι]
    (D_B : Derivation C B B) (D_R : Derivation C R R)
    (hDB : ∀ b : B, D_R (algebraMap B R b) = algebraMap B R (D_B b))
    (f : ι → Rˣ) (a : ι → B)
    (ha : ∀ i : ι, D_R (f i : R) = algebraMap B R (a i) * (f i : R))
    (P : MvPolynomial ι B) :
    D_R (MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P) =
      MvPolynomial.aeval (fun i : ι ↦ (f i : R))
        (∑ e ∈ P.support,
          MvPolynomial.monomial e (D_B (P.coeff e) + P.coeff e * ∑ i : ι, (e i : B) * a i)) := by
  have hsum : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P =
      ∑ e ∈ P.support, algebraMap B R (P.coeff e) * ∏ i : ι, (f i : R) ^ e i := by
    conv_lhs => rw [P.as_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ aeval_monomial_units f e (P.coeff e)
  rw [hsum, map_sum, show MvPolynomial.aeval (fun i : ι ↦ (f i : R))
      (∑ e ∈ P.support,
        MvPolynomial.monomial e (D_B (P.coeff e) + P.coeff e * ∑ i : ι, (e i : B) * a i)) =
      ∑ e ∈ P.support,
        algebraMap B R (D_B (P.coeff e) + P.coeff e * ∑ i : ι, (e i : B) * a i) *
          ∏ i : ι, (f i : R) ^ e i by
    simp only [map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ aeval_monomial_units f e _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [D_R.leibniz, smul_eq_mul, smul_eq_mul, hDB (P.coeff e),
    deriv_prod_pow D_R f a ha e, map_add, map_mul]
  ring

omit [IsDomain R] in
private lemma not_algebraicIndependent_of_prod_zpow_mem_range {ι : Type*} [Fintype ι]
    (f : ι → Rˣ) {a : ι → ℤ} (ha : a ≠ 0)
    (hb : ((∏ i : ι, f i ^ a i : Rˣ) : R) ∈ Set.range (algebraMap B R)) :
    ¬ AlgebraicIndependent B (fun i : ι ↦ (f i : R)) := by
  classical
  obtain ⟨b, hb_eq⟩ := hb
  let pos : ι → ℕ := fun i ↦ (a i).toNat
  let neg : ι → ℕ := fun i ↦ (-a i).toNat
  have hsplit : ∀ i : ι, a i + (neg i : ℤ) = (pos i : ℤ) := fun i ↦ by
    dsimp only [pos, neg]; omega
  have hprod_R : algebraMap B R b * ∏ i : ι, (f i : R) ^ neg i =
      ∏ i : ι, (f i : R) ^ pos i := by
    rw [hb_eq]
    exact prod_zpow_mul_prod_natPow f hsplit
  let epos : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm pos
  let eneg : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm neg
  have he_ne : epos ≠ eneg := by
    intro heq
    have hfun : pos = neg := Finsupp.equivFunOnFinite.symm.injective heq
    apply ha; funext i
    have hpi : pos i = neg i := congrFun hfun i
    have hs := hsplit i
    simp only [Pi.zero_apply]
    omega
  let P : MvPolynomial ι B := MvPolynomial.monomial epos 1 - MvPolynomial.monomial eneg b
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial ι B ↦ p.coeff epos) h0
    simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte,
      AddMonoidAlgebra.coeff_zero] at hc
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm he_ne, sub_zero] at hc
    exact one_ne_zero hc
  have hP_aeval : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P = 0 := by
    simp only [P, map_sub, aeval_monomial_units, map_one, one_mul]
    exact sub_eq_zero.mpr (by simpa [epos, eneg] using hprod_R.symm)
  intro hind
  exact hP_ne (hind.eq_zero_of_aeval_eq_zero P hP_aeval)

/-- **Kolchin's algebraic dependence theorem for exponential units in an integral domain**:
if `(R, D_R)` is an integral-domain differential algebra extending a differential field `(B, D_B)`
such that proportional derivatives `D_R x * y = x * D_R y` (`y ≠ 0`) force
`x = algebraMap B R b * y` with `b : B`, and `f : ι → Rˣ` has logarithmic derivatives in `B`,
then `f` is algebraically dependent over `B` if and only if some nontrivial integer-exponent
product `∏ i, f i ^ a i` belongs to `Set.range (algebraMap B R)`. -/
theorem not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units
    (D_B : Derivation C B B) (D_R : Derivation C R R)
    (hDB : ∀ b : B, D_R (algebraMap B R b) = algebraMap B R (D_B b))
    (hconst : ∀ x y : R, y ≠ 0 → D_R x * y = x * D_R y → ∃ b : B, x = algebraMap B R b * y)
    {ι : Type*} [Fintype ι] (f : ι → Rˣ)
    (hf_dlog : ∀ i : ι, ∃ b : B, D_R (f i : R) = algebraMap B R b * (f i : R)) :
    ¬ AlgebraicIndependent B (fun i : ι ↦ (f i : R)) ↔
      ∃ a : ι → ℤ, a ≠ 0 ∧ ((∏ i : ι, f i ^ a i : Rˣ) : R) ∈ Set.range (algebraMap B R) := by
  classical
  refine ⟨fun hdep ↦ ?_, fun ⟨a, ha, hb⟩ ↦
    not_algebraicIndependent_of_prod_zpow_mem_range f ha hb⟩
  -- Step 1: Choose an annihilating polynomial of minimal support cardinality and normalize.
  have hnonzero_poly : ∃ P : MvPolynomial ι B,
      P ≠ 0 ∧ MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P = 0 := by
    by_contra! hall
    exact hdep (algebraicIndependent_iff.mpr fun P hP ↦ by_contra fun hne ↦ hall P hne hP)
  let S : ℕ → Prop := fun n ↦
    ∃ P : MvPolynomial ι B, P ≠ 0 ∧ MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P = 0 ∧
      P.support.card = n
  have hex : ∃ n : ℕ, S n := by
    obtain ⟨P₀, hP₀_ne, hP₀_ev⟩ := hnonzero_poly
    exact ⟨P₀.support.card, P₀, hP₀_ne, hP₀_ev, rfl⟩
  obtain ⟨P, hP_ne, hP_ev, hP_card⟩ := Nat.find_spec hex
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  have hc₀_ne : P.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
  let P₁ : MvPolynomial ι B := MvPolynomial.C (P.coeff e₀)⁻¹ * P
  have hP₁_coeff : ∀ e : ι →₀ ℕ, P₁.coeff e = (P.coeff e₀)⁻¹ * P.coeff e :=
    fun e ↦ MvPolynomial.coeff_C_mul e (P.coeff e₀)⁻¹ P
  have hP₁_coeff_e₀ : P₁.coeff e₀ = 1 := by
    rw [hP₁_coeff, inv_mul_cancel₀ hc₀_ne]
  have hP₁_supp : P₁.support = P.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, hP₁_coeff, ne_eq, mul_eq_zero,
      inv_eq_zero, hc₀_ne, false_or]
  have he₀₁ : e₀ ∈ P₁.support := hP₁_supp ▸ he₀
  have hP₁_ev : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P₁ = 0 := by
    simp only [P₁, map_mul, hP_ev, mul_zero]
  -- Step 2: Show `P₁` has at least two monomials in its support.
  have hex_e₁ : ∃ e₁ ∈ P₁.support, e₁ ≠ e₀ := by
    by_contra! hsingle
    have hsupp_eq : P₁.support = {e₀} := by
      ext e
      refine ⟨fun he ↦ Finset.mem_singleton.mpr (hsingle e he), fun he ↦ ?_⟩
      rw [Finset.mem_singleton.mp he]
      exact he₀₁
    have hP₁_eq : P₁ = MvPolynomial.monomial e₀ 1 := by
      calc
        P₁ = ∑ e ∈ P₁.support, MvPolynomial.monomial e (P₁.coeff e) := P₁.as_sum
        _ = MvPolynomial.monomial e₀ (P₁.coeff e₀) := by rw [hsupp_eq, Finset.sum_singleton]
        _ = MvPolynomial.monomial e₀ 1 := by rw [hP₁_coeff_e₀]
    have hev_unit : IsUnit (MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P₁) := by
      rw [hP₁_eq, aeval_monomial_units, map_one, one_mul]
      exact isUnit_prod_pow f e₀
    exact hev_unit.ne_zero hP₁_ev
  obtain ⟨e₁, he₁, he₁_ne⟩ := hex_e₁
  -- Step 3: Differentiate the relation and use minimality to eliminate `e₀`.
  choose a ha using hf_dlog
  let L : (ι →₀ ℕ) → B := fun e ↦ ∑ i : ι, (e i : B) * a i
  let Q : MvPolynomial ι B :=
    ∑ e ∈ P₁.support, MvPolynomial.monomial e (D_B (P₁.coeff e) + P₁.coeff e * L e)
  have hQ_coeff : ∀ e : ι →₀ ℕ,
      Q.coeff e = if e ∈ P₁.support then D_B (P₁.coeff e) + P₁.coeff e * L e else 0 :=
    fun e ↦ by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
  have hQ_ev : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) Q = 0 := by
    have hD_sum := deriv_aeval_eq_aeval_dlog D_B D_R hDB f a ha P₁
    rw [hP₁_ev, map_zero] at hD_sum
    exact hD_sum.symm
  let Q' : MvPolynomial ι B := Q - MvPolynomial.C (L e₀) * P₁
  have hQ'_ev : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) Q' = 0 := by
    simp only [Q', map_sub, map_mul, hQ_ev, hP₁_ev, mul_zero, sub_zero]
  have hQ'_coeff_e₀ : Q'.coeff e₀ = 0 := by
    simp only [Q', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hQ_coeff e₀, hP₁_coeff_e₀,
      D_B.map_one_eq_zero, zero_add, one_mul, mul_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he₀₁ h, sub_self]
  have hQ'_supp : Q'.support ⊆ P₁.support.erase e₀ := by
    intro e he
    rw [MvPolynomial.mem_support_iff] at he
    refine Finset.mem_erase.mpr ⟨fun heq ↦ he (heq ▸ hQ'_coeff_e₀), ?_⟩
    by_contra hnot
    have hP₁0 : P₁.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
    have hQ0 : Q.coeff e = 0 := by rw [hQ_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact he (by simp [Q', MvPolynomial.coeff_C_mul, hQ0, hP₁0])
  have hQ'_lt : Q'.support.card < P.support.card := by
    rw [← hP₁_supp]
    exact lt_of_le_of_lt (Finset.card_le_card hQ'_supp) (Finset.card_erase_lt_of_mem he₀₁)
  have hQ'_zero : Q' = 0 := by
    by_contra hQ'_ne
    exact absurd (hP_card ▸ hQ'_lt) (not_lt.mpr (Nat.find_min' hex ⟨Q', hQ'_ne, hQ'_ev, rfl⟩))
  -- Step 4: Equate logarithmic derivatives of `u` and `v` and apply `hconst`.
  let b : B := P₁.coeff e₁
  have hb_ne : b ≠ 0 := MvPolynomial.mem_support_iff.mp he₁
  have hb_rel : D_B b + b * L e₁ = L e₀ * b := by
    have hc₁ := congrArg (fun p : MvPolynomial ι B ↦ p.coeff e₁) hQ'_zero
    simp only [Q', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hQ_coeff e₁,
      AddMonoidAlgebra.coeff_zero] at hc₁
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he₁ h] at hc₁
    exact sub_eq_zero.mp hc₁
  let u : R := ∏ i : ι, (f i : R) ^ e₀ i
  let v : R := algebraMap B R b * ∏ i : ι, (f i : R) ^ e₁ i
  have hv_ne : v ≠ 0 :=
    (((IsUnit.mk0 b hb_ne).map (algebraMap B R)).mul (isUnit_prod_pow f e₁)).ne_zero
  have hDu : D_R u = algebraMap B R (L e₀) * u := deriv_prod_pow D_R f a ha e₀
  have hDv : D_R v = algebraMap B R (L e₀) * v := by
    dsimp only [v]
    rw [D_R.leibniz, smul_eq_mul, smul_eq_mul, hDB b, deriv_prod_pow D_R f a ha e₁]
    calc
      algebraMap B R b * (algebraMap B R (L e₁) * ∏ i : ι, (f i : R) ^ e₁ i) +
          (∏ i : ι, (f i : R) ^ e₁ i) * algebraMap B R (D_B b)
          = algebraMap B R (D_B b + b * L e₁) * ∏ i : ι, (f i : R) ^ e₁ i := by
            rw [map_add, map_mul]; ring
      _ = algebraMap B R (L e₀ * b) * ∏ i : ι, (f i : R) ^ e₁ i := by rw [hb_rel]
      _ = algebraMap B R (L e₀) * (algebraMap B R b * ∏ i : ι, (f i : R) ^ e₁ i) := by
            rw [map_mul, mul_assoc]
  have hprop : D_R u * v = u * D_R v := by
    rw [hDu, hDv]; ring
  obtain ⟨c, hc⟩ := hconst u v hv_ne hprop
  -- Step 5: Cancel `∏ i, f i ^ e₁ i` to obtain a nontrivial relation in `range (algebraMap B R)`.
  let exp : ι → ℤ := fun i ↦ (e₀ i : ℤ) - (e₁ i : ℤ)
  have hexp_ne : exp ≠ 0 := by
    intro h0
    apply he₁_ne
    ext i
    have hi := congrFun h0 i
    dsimp only [exp, Pi.zero_apply] at hi
    omega
  refine ⟨exp, hexp_ne, ⟨c * b, ?_⟩⟩
  have hmul_prod : ((∏ i : ι, f i ^ exp i : Rˣ) : R) * (∏ i : ι, (f i : R) ^ e₁ i) =
      algebraMap B R (c * b) * ∏ i : ι, (f i : R) ^ e₁ i := by
    have hsplit : ∀ i : ι, exp i + (e₁ i : ℤ) = (e₀ i : ℤ) := fun i ↦ by
      dsimp only [exp]; omega
    calc
      ((∏ i : ι, f i ^ exp i : Rˣ) : R) * ∏ i : ι, (f i : R) ^ e₁ i = u :=
        prod_zpow_mul_prod_natPow f hsplit
      _ = algebraMap B R c * v := hc
      _ = algebraMap B R (c * b) * ∏ i : ι, (f i : R) ^ e₁ i := by
            dsimp only [v]; rw [map_mul, mul_assoc]
  exact (mul_right_cancel₀ (isUnit_prod_pow f e₁).ne_zero hmul_prod).symm

/-- Contrapositive form of
`PaperLib.Derivation.not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units`,
characterizing algebraic independence of exponential units in an integral domain via
non-containment of nontrivial integer-exponent products in `B`. -/
theorem algebraicIndependent_iff_forall_prod_zpow_notMem_range_of_units
    (D_B : Derivation C B B) (D_R : Derivation C R R)
    (hDB : ∀ b : B, D_R (algebraMap B R b) = algebraMap B R (D_B b))
    (hconst : ∀ x y : R, y ≠ 0 → D_R x * y = x * D_R y → ∃ b : B, x = algebraMap B R b * y)
    {ι : Type*} [Fintype ι] (f : ι → Rˣ)
    (hf_dlog : ∀ i : ι, ∃ b : B, D_R (f i : R) = algebraMap B R b * (f i : R)) :
    AlgebraicIndependent B (fun i : ι ↦ (f i : R)) ↔
      ∀ a : ι → ℤ, a ≠ 0 → ((∏ i : ι, f i ^ a i : Rˣ) : R) ∉ Set.range (algebraMap B R) := by
  rw [← not_iff_not, not_forall]
  push Not
  exact not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units
    D_B D_R hDB hconst f hf_dlog

end KolchinUnits

section KolchinField

variable {C B E : Type*} [CommSemiring C] [Field B] [Field E]
  [Algebra C B] [Algebra C E] [Algebra B E]

/-- **Kolchin's algebraic dependence theorem for exponential elements in differential fields**:
if `(E, D_E)` is a differential field extension of `(B, D_B)` with no new constants outside
`Set.range (algebraMap B E)`, and `f : ι → E` is a finite family of nonzero elements whose
logarithmic derivatives lie in `B`, then `f` is algebraically dependent over `B` if and only if
some nontrivial integer-exponent power product `∏ i, f i ^ a i` belongs to
`Set.range (algebraMap B E)`. -/
theorem not_algebraicIndependent_iff_exists_prod_zpow_mem_range
    (D_B : Derivation C B B) (D_E : Derivation C E E)
    (hDB : ∀ b : B, D_E (algebraMap B E b) = algebraMap B E (D_B b))
    (hconst : ∀ x : E, D_E x = 0 → x ∈ Set.range (algebraMap B E))
    {ι : Type*} [Fintype ι] (f : ι → E) (hf_ne : ∀ i : ι, f i ≠ 0)
    (hf_dlog : ∀ i : ι, ∃ b : B, D_E (f i) = algebraMap B E b * f i) :
    ¬ AlgebraicIndependent B f ↔
      ∃ a : ι → ℤ, a ≠ 0 ∧ (∏ i : ι, f i ^ a i) ∈ Set.range (algebraMap B E) := by
  let u : ι → Eˣ := fun i ↦ Units.mk0 (f i) (hf_ne i)
  have hu_val : (fun i : ι ↦ (u i : E)) = f := rfl
  have hconst_units : ∀ x y : E, y ≠ 0 → D_E x * y = x * D_E y →
      ∃ b : B, x = algebraMap B E b * y := fun x y hy hxy ↦ by
    have hmul := congrArg D_E (div_mul_cancel₀ x hy)
    rw [D_E.leibniz, smul_eq_mul, smul_eq_mul] at hmul
    have hzero : y * y * D_E (x / y) = 0 := by
      calc
        y * y * D_E (x / y) =
            y * ((x / y) * D_E y + y * D_E (x / y)) - (y * (x / y)) * D_E y := by ring
        _ = y * D_E x - x * D_E y := by rw [← hmul, mul_div_cancel₀ x hy]
        _ = 0 := sub_eq_zero.mpr (by linear_combination hxy)
    have hdiv0 : D_E (x / y) = 0 := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hy hy)
    obtain ⟨b, hb⟩ := hconst (x / y) hdiv0
    exact ⟨b, (div_eq_iff hy).mp hb.symm⟩
  have hmain := not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units
    D_B D_E hDB hconst_units u hf_dlog
  rw [hu_val] at hmain
  have hprod_eq : ∀ a : ι → ℤ, ((∏ i : ι, u i ^ a i : Eˣ) : E) = ∏ i : ι, f i ^ a i := fun a ↦ by
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0, u]
  refine hmain.trans ⟨?_, ?_⟩ <;> rintro ⟨a, ha, hb⟩ <;> refine ⟨a, ha, ?_⟩
  · rwa [hprod_eq] at hb
  · rwa [← hprod_eq] at hb

/-- Contrapositive form of
`PaperLib.Derivation.not_algebraicIndependent_iff_exists_prod_zpow_mem_range`, characterizing
algebraic independence of nonzero exponential elements over a differential base field `B` via
non-containment of nontrivial integer-exponent products in `B`. -/
theorem algebraicIndependent_iff_forall_prod_zpow_notMem_range
    (D_B : Derivation C B B) (D_E : Derivation C E E)
    (hDB : ∀ b : B, D_E (algebraMap B E b) = algebraMap B E (D_B b))
    (hconst : ∀ x : E, D_E x = 0 → x ∈ Set.range (algebraMap B E))
    {ι : Type*} [Fintype ι] (f : ι → E) (hf_ne : ∀ i : ι, f i ≠ 0)
    (hf_dlog : ∀ i : ι, ∃ b : B, D_E (f i) = algebraMap B E b * f i) :
    AlgebraicIndependent B f ↔
      ∀ a : ι → ℤ, a ≠ 0 → (∏ i : ι, f i ^ a i) ∉ Set.range (algebraMap B E) := by
  rw [← not_iff_not, not_forall]
  push Not
  exact not_algebraicIndependent_iff_exists_prod_zpow_mem_range
    D_B D_E hDB hconst f hf_ne hf_dlog

end KolchinField

section Witnesses

private lemma expRatFunc_const_mem_range (z : RatFunc (RatFunc ℚ))
    (hz : expRatFuncDerivation
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
      (1 : RatFunc ℚ) z = 0) :
    z ∈ Set.range (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))) := by
  let D₀ :=
    ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
      (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
  have hno_log : ∀ m : ℕ, 1 ≤ m → ∀ f : RatFunc ℚ, f ≠ 0 → D₀ f + (m : RatFunc ℚ) * 1 * f ≠ 0 :=
    fun m hm f hf ↦ ratFunc_exp_one_no_log_deriv m hm f hf
  obtain ⟨c₀, _, hc₀⟩ := expRatFunc_no_new_constants D₀ 1 hno_log (mem_constantSubfield_iff.mpr hz)
  exact ⟨c₀, hc₀⟩

private lemma laurentToRatFunc_injective (F : Type*) [Field F] :
    Function.Injective (laurentToRatFunc F) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq0 : algebraMap F[X] (RatFunc F) q = 0 := by
    rw [← laurentToRatFunc_toLaurent, hq, map_mul, hp, zero_mul]
  have hq_zero : q = 0 := (IsFractionRing.injective F[X] (RatFunc F)) (hq0.trans (map_zero _).symm)
  rw [hq_zero, map_zero] at hq
  exact (mul_eq_zero.mp hq.symm).resolve_right
    (by rw [← LaurentPolynomial.genericUnit_zpow_val (A := F) n]; exact Units.ne_zero _)

private lemma ratFunc_X_zpow_notMem_range (F : Type*) [Field F] {n : ℤ} (hn : n ≠ 0) :
    (RatFunc.X : RatFunc F) ^ n ∉ Set.range (algebraMap F (RatFunc F)) := by
  refine zpow_notMem_range_of_pow_notMem_range (algebraMap F (RatFunc F)) (fun m hm ⟨d,
    heq⟩ ↦ ?_) hn
  have hpoly : algebraMap F[X] (RatFunc F) (Polynomial.X ^ m) =
      algebraMap F[X] (RatFunc F) (Polynomial.C d) := by
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using heq.symm
  have hp := (IsFractionRing.injective F[X] (RatFunc F)) hpoly
  have hcm := congrArg (fun p : F[X] ↦ p.coeff m) hp
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, show m ≠ 0 by omega] at hcm

/- Positive witness over `RatFunc ℚ`: in the strict exponential field extension
`(RatFunc (RatFunc ℚ), expRatFuncDerivation D_B 1)` over `(RatFunc ℚ, D_B)`,
`f = ![RatFunc.X, RatFunc.X ^ 2]` satisfies all hypotheses of Kolchin's theorem and is
algebraically dependent over `RatFunc ℚ`, yielding a nontrivial integer-exponent product in
`Set.range (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)))`. -/
private theorem not_algebraicIndependent_expRatFunc_X_X_sq :
    let D_B :=
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
    let D_E := expRatFuncDerivation D_B (1 : RatFunc ℚ)
    let f : Fin 2 → RatFunc (RatFunc ℚ) := ![RatFunc.X, RatFunc.X ^ 2]
    (∀ b : RatFunc ℚ, D_E (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) b) =
        algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) (D_B b)) ∧
      (∀ x : RatFunc (RatFunc ℚ), D_E x = 0 →
        x ∈ Set.range (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)))) ∧
      (∀ i : Fin 2, f i ≠ 0) ∧
      (∀ i : Fin 2, ∃ b : RatFunc ℚ, D_E (f i) =
        algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) b * f i) ∧
      ¬ AlgebraicIndependent (RatFunc ℚ) f ∧
      ∃ a : Fin 2 → ℤ, a ≠ 0 ∧
        (∏ i : Fin 2, f i ^ a i) ∈
          Set.range (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))) := by
  intro D_B D_E f
  have hDB : ∀ b : RatFunc ℚ, D_E (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) b) =
      algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) (D_B b) :=
    expRatFuncDerivation_extends D_B 1
  have hconst : ∀ x : RatFunc (RatFunc ℚ), D_E x = 0 →
      x ∈ Set.range (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))) :=
    expRatFunc_const_mem_range
  have hf_ne : ∀ i : Fin 2, f i ≠ 0 := by
    intro i; fin_cases i <;> simp [f, RatFunc.X_ne_zero]
  have hf_dlog : ∀ i : Fin 2, ∃ b : RatFunc ℚ, D_E (f i) =
      algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) b * f i := by
    intro i
    fin_cases i
    · exact ⟨1, by simp [f, D_E]⟩
    · refine ⟨2, ?_⟩
      change D_E (RatFunc.X ^ 2) = algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) 2 * RatFunc.X ^ 2
      rw [D_E.leibniz_pow, expRatFuncDerivation_X, map_one, one_mul, smul_eq_mul, nsmul_eq_mul,
        ← map_natCast (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))) 2]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have h_ex : ∃ a : Fin 2 → ℤ, a ≠ 0 ∧
      (∏ i : Fin 2, f i ^ a i) ∈ Set.range (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))) := by
    refine ⟨![2, -1], ?_, ⟨1, ?_⟩⟩
    · intro h0; have h := congrFun h0 0; simp at h
    · rw [Fin.prod_univ_two]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_one, zpow_two,
        ← sq, map_one]
      exact (mul_inv_cancel₀ (pow_ne_zero 2 (RatFunc.X_ne_zero (K := RatFunc ℚ)))).symm
  have hdep : ¬ AlgebraicIndependent (RatFunc ℚ) f :=
    (not_algebraicIndependent_iff_exists_prod_zpow_mem_range
      D_B D_E hDB hconst f hf_ne hf_dlog).mpr h_ex
  exact ⟨hDB, hconst, hf_ne, hf_dlog, hdep, h_ex⟩

/- Positive independence witness over `RatFunc ℚ`: applying
`PaperLib.Derivation.algebraicIndependent_iff_forall_prod_zpow_notMem_range` to
`![(RatFunc.X : RatFunc (RatFunc ℚ))]` under `expRatFuncDerivation D_B 1` proves that
`RatFunc.X` is algebraically independent (transcendental) over `RatFunc ℚ`. -/
private theorem algebraicIndependent_expRatFunc_X :
    AlgebraicIndependent (RatFunc ℚ) (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc (RatFunc ℚ))) := by
  let D_B :=
    ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
      (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
  let D_E := expRatFuncDerivation D_B (1 : RatFunc ℚ)
  refine (algebraicIndependent_iff_forall_prod_zpow_notMem_range D_B D_E
    (expRatFuncDerivation_extends D_B 1) expRatFunc_const_mem_range
    (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc (RatFunc ℚ))) (fun _ ↦ RatFunc.X_ne_zero)
    (fun _ ↦ ⟨1, by simp [D_E]⟩)).mpr fun a ha ↦ ?_
  have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
  rw [Fin.prod_univ_one]
  exact ratFunc_X_zpow_notMem_range (RatFunc ℚ) ha0

/- Positive integral-domain units witness over `(RatFunc ℚ)[T;T⁻¹]` (a non-field domain):
under `expLaurentDerivation D_B 1`, the unit family `![T 1, T 2]` satisfies every hypothesis of
`PaperLib.Derivation.not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units` and is
algebraically dependent over `RatFunc ℚ`. -/
private theorem not_algebraicIndependent_expLaurent_units :
    let D_B :=
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
    let D_R := expLaurentDerivation D_B (1 : RatFunc ℚ)
    let u : (RatFunc ℚ)[T;T⁻¹]ˣ := LaurentPolynomial.genericUnit (RatFunc ℚ)
    let f : Fin 2 → (RatFunc ℚ)[T;T⁻¹]ˣ := ![u, u ^ 2]
    (∀ b : RatFunc ℚ, D_R (algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b) =
        algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] (D_B b)) ∧
      (∀ x y : (RatFunc ℚ)[T;T⁻¹], y ≠ 0 → D_R x * y = x * D_R y →
        ∃ b : RatFunc ℚ, x = algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b * y) ∧
      (∀ i : Fin 2, ∃ b : RatFunc ℚ, D_R (f i : (RatFunc ℚ)[T;T⁻¹]) =
        algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b * (f i : (RatFunc ℚ)[T;T⁻¹])) ∧
      ¬ AlgebraicIndependent (RatFunc ℚ) (fun i : Fin 2 ↦ (f i : (RatFunc ℚ)[T;T⁻¹])) := by
  intro D_B D_R u f
  have hDB : ∀ b : RatFunc ℚ, D_R (algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b) =
      algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] (D_B b) := fun b ↦ by
    change expLaurentDerivation D_B 1 (LaurentPolynomial.C b) = LaurentPolynomial.C (D_B b)
    exact expLaurentDerivation_C D_B 1 b
  have hconst : ∀ x y : (RatFunc ℚ)[T;T⁻¹], y ≠ 0 → D_R x * y = x * D_R y →
      ∃ b : RatFunc ℚ, x = algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b * y := by
    intro x y hy hxy
    let ι := laurentToRatFunc (RatFunc ℚ)
    have hι_inj := laurentToRatFunc_injective (RatFunc ℚ)
    have hιy : ι y ≠ 0 := fun h0 ↦ hy (hι_inj (h0.trans (map_zero ι).symm))
    have hdiv0 : expRatFuncDerivation D_B 1 (ι x / ι y) = 0 := by
      rw [(expRatFuncDerivation D_B 1).leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hcomm : ι y * expRatFuncDerivation D_B 1 (ι x) -
          ι x * expRatFuncDerivation D_B 1 (ι y) = 0 := by
        rw [expRatFuncDerivation_laurentToRatFunc, expRatFuncDerivation_laurentToRatFunc,
          ← map_mul, ← map_mul, ← map_sub]
        have hsub : y * D_R x - x * D_R y = 0 := sub_eq_zero.mpr (by linear_combination hxy)
        rw [hsub, map_zero]
      rw [hcomm, mul_zero]
    obtain ⟨b, hb⟩ := expRatFunc_const_mem_range (ι x / ι y) hdiv0
    refine ⟨b, hι_inj ?_⟩
    rw [map_mul, show ι (algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b) =
        algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) b by exact laurentToRatFunc_C b,
      hb, div_mul_cancel₀ _ hιy]
  have hf_dlog : ∀ i : Fin 2, ∃ b : RatFunc ℚ, D_R (f i : (RatFunc ℚ)[T;T⁻¹]) =
      algebraMap (RatFunc ℚ) (RatFunc ℚ)[T;T⁻¹] b * (f i : (RatFunc ℚ)[T;T⁻¹]) := by
    intro i
    have hu_coe : (u : (RatFunc ℚ)[T;T⁻¹]) = LaurentPolynomial.T 1 :=
      LaurentPolynomial.genericUnit_val (RatFunc ℚ)
    fin_cases i
    · refine ⟨1, ?_⟩
      change D_R (u : (RatFunc ℚ)[T;T⁻¹]) = LaurentPolynomial.C 1 * (u : (RatFunc ℚ)[T;T⁻¹])
      rw [hu_coe, show D_R = expLaurentDerivation D_B 1 from rfl, expLaurentDerivation_T]
      simp
    · refine ⟨2, ?_⟩
      change D_R ((u ^ 2 : (RatFunc ℚ)[T;T⁻¹]ˣ) : (RatFunc ℚ)[T;T⁻¹]) =
        LaurentPolynomial.C 2 * ((u ^ 2 : (RatFunc ℚ)[T;T⁻¹]ˣ) : (RatFunc ℚ)[T;T⁻¹])
      rw [← zpow_natCast u 2, LaurentPolynomial.genericUnit_zpow_val,
        show D_R = expLaurentDerivation D_B 1 from rfl, expLaurentDerivation_T]
      simp
  have hdep : ¬ AlgebraicIndependent (RatFunc ℚ) (fun i : Fin 2 ↦ (f i : (RatFunc ℚ)[T;T⁻¹])) := by
    refine (not_algebraicIndependent_iff_exists_prod_zpow_mem_range_of_units
      D_B D_R hDB hconst f hf_dlog).mpr ⟨![2, -1], ?_, ⟨1, ?_⟩⟩
    · intro h0; have h := congrFun h0 0; simp at h
    · rw [Fin.prod_univ_two]
      simp [f]
  exact ⟨hDB, hconst, hf_dlog, hdep⟩

private lemma one_add_sqrt_two_pow_form :
    ∀ n : ℕ, 1 ≤ n →
      ∃ x y : ℕ, 1 ≤ y ∧ (1 + Real.sqrt 2) ^ n = (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, 1, le_rfl, by simp⟩
    · obtain ⟨x, y, hy, ih_eq⟩ := ih hm
      refine ⟨x + 2 * y, x + y, by omega, ?_⟩
      rw [pow_succ, ih_eq]
      push_cast
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (y : ℝ) * hsq

private lemma one_add_sqrt_two_zpow_notMem_rat {k : ℤ} (hk : k ≠ 0) :
    (1 + Real.sqrt 2) ^ k ∉ Set.range (algebraMap ℚ ℝ) := by
  refine zpow_notMem_range_of_pow_notMem_range (algebraMap ℚ ℝ) (fun n hn ⟨q, hq⟩ ↦ ?_) hk
  obtain ⟨x, y, hy, hform⟩ := one_add_sqrt_two_pow_form n hn
  have hsqrt_rat : Real.sqrt 2 = algebraMap ℚ ℝ ((q - (x : ℚ)) / (y : ℚ)) := by
    have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq' : (q : ℝ) = (x : ℝ) + (y : ℝ) * Real.sqrt 2 := hq.trans hform
    have hsub : (y : ℝ) * Real.sqrt 2 = (q : ℝ) - (x : ℝ) := by linear_combination -hq'
    change Real.sqrt 2 = (((q - (x : ℚ)) / (y : ℚ) : ℚ) : ℝ)
    push_cast
    exact (eq_div_iff hy0).mpr (by rw [mul_comm]; exact hsub)
  exact irrational_sqrt_two ⟨(q - x) / y, hsqrt_rat.symm⟩

/- Hypothesis-sharpness counterexample showing the constant hypothesis `hconst` cannot be
dropped from `PaperLib.Derivation.not_algebraicIndependent_iff_exists_prod_zpow_mem_range`: taking
`B = ℚ`, `E = ℝ`, zero derivations `D_B = 0`, `D_E = 0`, and `f = ![1 + √2]`, every hypothesis
except `hconst` holds and `f` is algebraically dependent over `ℚ`, yet `(1 + √2) ^ a ∉ ℚ` for all
nonzero `a : ℤ`. -/
private theorem not_algebraicIndependent_one_add_sqrt_two_and_zpow_notMem :
    let D_B : Derivation ℚ ℚ ℚ := 0
    let D_E : Derivation ℚ ℝ ℝ := 0
    let f : Fin 1 → ℝ := ![1 + Real.sqrt 2]
    (∀ b : ℚ, D_E (algebraMap ℚ ℝ b) = algebraMap ℚ ℝ (D_B b)) ∧
      (∀ i : Fin 1, f i ≠ 0) ∧
      (∀ i : Fin 1, ∃ b : ℚ, D_E (f i) = algebraMap ℚ ℝ b * f i) ∧
      ¬ AlgebraicIndependent ℚ f ∧
      ∀ a : Fin 1 → ℤ, a ≠ 0 → (∏ i : Fin 1, f i ^ a i) ∉ Set.range (algebraMap ℚ ℝ) := by
  intro D_B D_E f
  have hDB : ∀ b : ℚ, D_E (algebraMap ℚ ℝ b) = algebraMap ℚ ℝ (D_B b) := fun b ↦ by
    simp [D_B, D_E]
  have hf_ne : ∀ i : Fin 1, f i ≠ 0 := fun i ↦ by
    have h0 : 0 < 1 + Real.sqrt 2 := by positivity
    fin_cases i; exact h0.ne'
  have hf_dlog : ∀ i : Fin 1, ∃ b : ℚ, D_E (f i) = algebraMap ℚ ℝ b * f i := fun _ ↦
    ⟨0, by simp [D_E]⟩
  have hdep : ¬ AlgebraicIndependent ℚ f := by
    intro hind
    let P : MvPolynomial (Fin 1) ℚ :=
      MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X 0 - 1
    have hP_ev : MvPolynomial.aeval f P = 0 := by
      simp only [P, map_sub, map_pow, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_one]
      change (1 + Real.sqrt 2) ^ 2 - (algebraMap ℚ ℝ 2) * (1 + Real.sqrt 2) - 1 = 0
      have h2 : algebraMap ℚ ℝ 2 = (2 : ℝ) := rfl
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [h2]
      linear_combination hsq
    have hP_zero := hind.eq_zero_of_aeval_eq_zero P hP_ev
    have hP_cc := congrArg MvPolynomial.constantCoeff hP_zero
    simp [P] at hP_cc
  have hnot : ∀ a : Fin 1 → ℤ, a ≠ 0 →
      (∏ i : Fin 1, f i ^ a i) ∉ Set.range (algebraMap ℚ ℝ) := by
    intro a ha
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
    rw [Fin.prod_univ_one]
    exact one_add_sqrt_two_zpow_notMem_rat ha0
  exact ⟨hDB, hf_ne, hf_dlog, hdep, hnot⟩

end Witnesses

end

end PaperLib.Derivation
