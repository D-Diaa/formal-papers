module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.Even
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
public import TauCeti.NumberTheory.DirichletCharacter.LValues
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.Data.ZMod.Count

/-!
# Dirichlet L-Values at Non-Positive Integers and Generalized Bernoulli Rationality

This module develops Washington's Theorem 4.2 evaluating complex Dirichlet `L`-functions and the
Riemann zeta function at all non-positive integers in terms of generalized Bernoulli numbers,
together with Gross's rationality and imaginary-quadratic nonvanishing theorems for the unitary
reductive-motive special-value family and explicit Gaussian, Eisenstein, and real-quadratic
special-value tables.

## Main declarations

* Washington's Theorem 4.2 & level change: `generalizedBernoulli_one_changeLevel`,
  `LFunction_zero_eq_neg_generalizedBernoulli_one`,
  `LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div`,
  `LFunction_neg_nat_eq_neg_generalizedBernoulli_div`,
  `riemannZeta_one_sub_nat_eq_neg_bernoulli_div`, `generalizedBernoulli_changeLevel`.
* Parity vanishing & primitive nonvanishing: `generalizedBernoulli_two_mul_eq_zero_of_odd`,
  `LFunction_one_sub_two_mul_eq_zero_of_odd`,
  `generalizedBernoulli_two_mul_add_one_eq_zero_of_even_of_ne_one`,
  `LFunction_one_sub_two_mul_add_one_eq_zero_of_even_of_ne_one`,
  `LFunction_one_sub_two_mul_add_one_ne_zero_of_isPrimitive_odd`,
  `generalizedBernoulli_two_mul_add_one_ne_zero_of_isPrimitive_odd`,
  `LFunction_one_sub_two_mul_ne_zero_of_isPrimitive_even`,
  `generalizedBernoulli_two_mul_ne_zero_of_isPrimitive_even`.
* Gross's unitary motive family & rationality: `primUnitaryLValueNeg`, `primUnitaryBernoulliRat`,
  `LFunction_ringHomComp_rat_one_sub_nat`,
  `primUnitaryLValueNeg_eq_algebraMap_primUnitaryBernoulliRat`,
  `prod_Icc_primUnitaryLValueNeg_eq_algebraMap`,
  `primUnitaryLValueNeg_ne_zero_of_isPrimitive_odd`,
  `prod_Icc_primUnitaryBernoulliRat_ne_zero_of_isPrimitive_odd`,
  `prod_Icc_primUnitaryLValueNeg_ne_zero_of_isPrimitive_odd`,
  `prod_Icc_primUnitaryLValueNeg_eq_zero_of_even_of_ne_one`.
* Quadratic characters & special-value tables: `chiNegThree`, `chiNegThreeComplex`,
  `chiNegFour`, `chiNegFourComplex`, `chiPosFive`, `chiPosFiveComplex`, `chiPosEight`,
  `chiPosEightComplex`, `imprimitiveChiNegFourModTwenty`, together with their `IsQuadratic`, `Odd`,
  `Even`, `IsPrimitive`, generalized Bernoulli, and `L`-value evaluations.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics,
  Vol. 83, Springer (1997), Chapter 4, Theorem 4.2.
* B. H. Gross, *On the motive of a reductive group*, Invent. Math. **130** (1997), 287–313, §§4–5.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

open Complex Finset
open scoped Real

/-! ### Part 1: Level-Change Euler Factors in Degree One and Washington's Theorem 4.2 -/

section WashingtonTheorem

private lemma natCast_ne_zero_of_algebra_rat {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {m : ℕ} (hm : m ≠ 0) : (m : R) ≠ 0 := by
  have hm_rat : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmul : (m : R) * algebraMap ℚ R (m : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) m, ← map_mul, mul_inv_cancel₀ hm_rat, map_one]
  intro hzero
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one hmul

private lemma odd_ne_one_of_algebra_rat {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {N : ℕ} {χ : DirichletCharacter R N} (hodd : χ.Odd) : χ ≠ 1 := by
  intro h1
  have he : χ (-1) = 1 := by
    rw [h1]
    exact DirichletCharacter.even_one
  have ho : χ (-1) = -1 := hodd
  have htwo : ((2 : ℕ) : R) = 0 := by
    push_cast
    linear_combination ho - he
  exact natCast_ne_zero_of_algebra_rat (by decide : 2 ≠ 0) htwo

private lemma apply_prime_eq_zero_of_dvd {R : Type*} [CommMonoidWithZero R] {M p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (χ : DirichletCharacter R M) : χ p = 0 := by
  refine MulChar.map_nonunit χ ?_
  rw [ZMod.isUnit_iff_coprime]
  exact hp.coprime_iff_not_dvd.not.mpr (not_not.mpr hpM)

private lemma prod_primeFactors_one_sub_eq_one {R : Type*} [CommRing R] {M : ℕ}
    (χ : DirichletCharacter R M) :
    ∏ p ∈ M.primeFactors, (1 - χ p) = 1 := by
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [apply_prime_eq_zero_of_dvd (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp) χ, sub_zero]

private lemma changeLevel_mul_prime_sub_eq_zero {R : Type*} [CommRing R] {L p a : ℕ}
    (hp : p.Prime) (hpa : ¬ p ∣ a) (ψ : DirichletCharacter R L) :
    ψ a - DirichletCharacter.changeLevel (dvd_mul_right L p) ψ a = 0 := by
  have hcop_p : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
  by_cases haL : a.Coprime L
  · rw [DirichletCharacter.changeLevel_natCast_of_coprime (dvd_mul_right L p) ψ
      (haL.mul_right hcop_p), sub_self]
  · have haLp : ¬ a.Coprime (L * p) := fun h ↦ haL (h.coprime_dvd_right (dvd_mul_right L p))
    have h1 : ψ a = 0 := MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime])
    have h2 : DirichletCharacter.changeLevel (dvd_mul_right L p) ψ a = 0 :=
      MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
    rw [h1, h2, sub_self]

private lemma generalizedBernoulli_one_changeLevel_mul_prime {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] {L p : ℕ} [NeZero L] (hp : p.Prime) {ψ : DirichletCharacter R L} (hψ : ψ ≠ 1) :
    have : NeZero (L * p) := ⟨mul_ne_zero (NeZero.ne L) hp.ne_zero⟩
    (DirichletCharacter.changeLevel (dvd_mul_right L p) ψ).generalizedBernoulli 1 =
      ψ.generalizedBernoulli 1 * (1 - ψ p) := by
  have instLp : NeZero (L * p) := ⟨mul_ne_zero (NeZero.ne L) hp.ne_zero⟩
  set hLp : L ∣ L * p := dvd_mul_right L p
  set ξ : DirichletCharacter R (L * p) := DirichletCharacter.changeLevel hLp ψ
  have hξ : ξ ≠ 1 := fun h1 ↦ hψ ((DirichletCharacter.changeLevel_eq_one_iff hLp).mp h1)
  have hsum_ξ : ((L * p : ℕ) : R) * ξ.generalizedBernoulli 1 =
      ∑ a ∈ Finset.range (L * p), ξ a * (a : R) := by
    rw [DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hξ,
      ← ZMod.sum_val_eq_sum_range (fun a ↦ ξ a * (a : R))]
    simp
  have hsum_ψ : ((L * p : ℕ) : R) * ψ.generalizedBernoulli 1 =
      ∑ a ∈ Finset.range (L * p), ψ a * (a : R) := by
    rw [DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_dvd hLp hψ,
      ← ZMod.sum_val_eq_sum_range (fun a ↦ ψ a * (a : R))]
  have hsum_L : (L : R) * ψ.generalizedBernoulli 1 = ∑ b ∈ Finset.range L, ψ b * (b : R) := by
    rw [DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hψ,
      ← ZMod.sum_val_eq_sum_range (fun b ↦ ψ b * (b : R))]
    simp
  have hfilter_eq : (Finset.range (L * p)).filter (p ∣ ·) = (Finset.range L).image (p * ·) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have hp0 : 0 < p := hp.pos
    constructor
    · rintro ⟨halt, b, rfl⟩
      exact ⟨b, by nlinarith, rfl⟩
    · rintro ⟨b, hblt, rfl⟩
      exact ⟨by nlinarith, b, rfl⟩
  have hdiff : ((L * p : ℕ) : R) * ψ.generalizedBernoulli 1 -
      ((L * p : ℕ) : R) * ξ.generalizedBernoulli 1 =
      ((L * p : ℕ) : R) * ψ p * ψ.generalizedBernoulli 1 := by
    rw [hsum_ψ, hsum_ξ, ← Finset.sum_sub_distrib]
    have hsub_congr : ∑ a ∈ Finset.range (L * p), (ψ a * (a : R) - ξ a * (a : R)) =
        ∑ a ∈ (Finset.range (L * p)).filter (p ∣ ·), (ψ a - ξ a) * (a : R) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← sub_mul]
      by_cases hpa : p ∣ a
      · rw [ite_eq_left hpa]
      · rw [ite_eq_right hpa, changeLevel_mul_prime_sub_eq_zero hp hpa ψ, zero_mul]
    rw [hsub_congr, hfilter_eq, Finset.sum_image fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h]
    have hterm (b : ℕ) : (ψ (p * b : ℕ) - ξ (p * b : ℕ)) * ((p * b : ℕ) : R) =
        (p : R) * ψ p * (ψ b * (b : R)) := by
      have hz : ξ ((p * b : ℕ) : ZMod (L * p)) = 0 := by
        refine MulChar.map_nonunit ξ ?_
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have hd : p ∣ Nat.gcd (p * b) (L * p) :=
          Nat.dvd_gcd (dvd_mul_right p b) (dvd_mul_left p L)
        rw [hcop.gcd_eq_one] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
      rw [hz, sub_zero, Nat.cast_mul, map_mul, Nat.cast_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← hsum_L, Nat.cast_mul]
    ring
  apply mul_left_cancel₀ (natCast_ne_zero_of_algebra_rat (NeZero.ne (L * p)))
  linear_combination -hdiff

private lemma generalizedBernoulli_one_changeLevel_aux {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] {M : ℕ} [NeZero M] {χ : DirichletCharacter R M} (hχ : χ ≠ 1) (k : ℕ) :
    ∀ (N : ℕ) [NeZero N] (hMN : M ∣ N), N = M * k →
      (DirichletCharacter.changeLevel hMN χ).generalizedBernoulli 1 =
        χ.generalizedBernoulli 1 * ∏ p ∈ N.primeFactors, (1 - χ p) := by
  refine Nat.strongRecOn k fun k ih N _ hMN hN ↦ ?_
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hN ▸ NeZero.ne N)
  rcases eq_or_ne k 1 with rfl | hk1
  · have hNM : N = M := by omega
    subst hNM
    rw [DirichletCharacter.changeLevel_self, prod_primeFactors_one_sub_eq_one χ, mul_one]
  · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hk1
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hk0
    have hmk : m < p * m := by
      calc
        m = 1 * m := (one_mul m).symm
        _ < p * m := mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
    set L : ℕ := M * m
    have instL : NeZero L := ⟨mul_ne_zero (NeZero.ne M) hm0⟩
    have hML : M ∣ L := dvd_mul_right M m
    have ihL : (DirichletCharacter.changeLevel hML χ).generalizedBernoulli 1 =
        χ.generalizedBernoulli 1 * ∏ q ∈ L.primeFactors, (1 - χ q) :=
      ih m hmk L hML rfl
    set ψ : DirichletCharacter R L := DirichletCharacter.changeLevel hML χ
    have hψ : ψ ≠ 1 := fun h1 ↦ hχ ((DirichletCharacter.changeLevel_eq_one_iff hML).mp h1)
    have hNLp : N = L * p := by
      rw [hN]
      dsimp only [L]
      ring
    subst hNLp
    have hpf : (L * p).primeFactors = insert p L.primeFactors := by
      rw [Nat.primeFactors_mul (NeZero.ne L) hp.ne_zero, hp.primeFactors]
      ext q
      simp
    have hprod_rel : (∏ q ∈ L.primeFactors, (1 - χ q)) * (1 - ψ p) =
        ∏ q ∈ (L * p).primeFactors, (1 - χ q) := by
      rw [hpf]
      by_cases hpL : p ∈ L.primeFactors
      · rw [Finset.insert_eq_of_mem hpL,
          apply_prime_eq_zero_of_dvd hp (Nat.dvd_of_mem_primeFactors hpL) ψ, sub_zero, mul_one]
      · have hp_cop : p.Coprime L := hp.coprime_iff_not_dvd.mpr fun hd ↦
          hpL (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne L⟩)
        rw [Finset.prod_insert hpL, DirichletCharacter.changeLevel_natCast_of_coprime hML χ hp_cop,
          mul_comm]
    have htr : DirichletCharacter.changeLevel hMN χ =
        DirichletCharacter.changeLevel (dvd_mul_right L p) ψ :=
      DirichletCharacter.changeLevel_trans χ hML (dvd_mul_right L p)
    rw [htr, generalizedBernoulli_one_changeLevel_mul_prime (L := L) hp hψ, ihL, mul_assoc,
      hprod_rel]

/-- Level-change Euler-factor formula for the first generalized Bernoulli number
(\label{lem:hl-bernoulli-one-change-level}): lifting a nonprincipal Dirichlet character `χ` modulo
`M` to `M ∣ N` multiplies `B_{1,χ}` by `∏_{p ∣ N} (1 - χ(p))`. -/
theorem generalizedBernoulli_one_changeLevel {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N) {χ : DirichletCharacter R M} (hχ : χ ≠ 1) :
    (DirichletCharacter.changeLevel hMN χ).generalizedBernoulli 1 =
      χ.generalizedBernoulli 1 * ∏ p ∈ N.primeFactors, (1 - χ p) := by
  have ⟨k, hk⟩ := hMN
  exact generalizedBernoulli_one_changeLevel_aux hχ k N hMN hk

private lemma LFunction_zero_of_isPrimitive_odd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 = -χ.generalizedBernoulli 1 := by
  have hχ1 : χ ≠ 1 := odd_ne_one_of_algebra_rat hodd
  have hN1 : N ≠ 1 := fun h ↦ hχ1 (χ.level_one' h)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_odd : χ⁻¹.Odd := by
    rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]
  have hL0 : χ.LFunction 0 = χ.completedLFunction 0 := by
    rw [χ.LFunction_eq_completed_div_gammaFactor 0 (.inr hN1), hodd.gammaFactor_def 0, zero_add,
      Complex.Gammaℝ_one, div_one]
  have hfe : χ.completedLFunction 0 =
      (N : ℂ) ^ ((1 : ℂ) - 1 / 2) * χ.rootNumber * χ⁻¹.completedLFunction 1 := by
    simpa only [sub_self] using hprim.completedLFunction_one_sub 1
  have hgamma2 : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by ring, show (2 : ℂ) / 2 = 1 by ring,
      cpow_neg_one, Complex.Gamma_one, mul_one]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcomp1 : χ⁻¹.completedLFunction 1 = χ⁻¹.LFunction 1 * (Real.pi : ℂ)⁻¹ := by
    have hdiv := χ⁻¹.LFunction_eq_completed_div_gammaFactor 1 (.inl one_ne_zero)
    rw [hinv_odd.gammaFactor_def 1, show (1 : ℂ) + 1 = 2 by ring, hgamma2] at hdiv
    exact ((eq_div_iff (inv_ne_zero hpi_ne)).mp hdiv).symm
  have hcot := χ⁻¹.two_mul_LFunction_one_eq_sum_mul_cot hinv_odd
  have hsum := hprim.sum_inv_mul_pi_mul_cot (dvd_refl N) hχ1
  simp only [ZMod.natCast_zmod_val] at hsum
  simp_rw [div_mul_eq_mul_div] at hcot
  rw [← Finset.sum_div, hsum] at hcot
  have hL1 : χ⁻¹.LFunction 1 =
      (Real.pi : ℂ) * I / (N : ℂ) * gaussSum χ⁻¹ ZMod.stdAddChar * χ.generalizedBernoulli 1 := by
    apply mul_left_cancel₀ two_ne_zero
    rw [hcot, mul_div_cancel_left₀ _ hN_ne]
    ring
  have hroot : (N : ℂ) ^ ((1 : ℂ) - 1 / 2) * χ.rootNumber = gaussSum χ ZMod.stdAddChar / I := by
    have hN_half_ne : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro hz
      exact hN_ne ((cpow_eq_zero_iff (N : ℂ) (1 / 2 : ℂ)).mp hz).1
    rw [DirichletCharacter.rootNumber, ite_eq_right hodd.not_even, pow_one,
      show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]
    field_simp [hN_half_ne, I_ne_zero]
  have hgprod :=
    DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hprim
      (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card, hodd] at hgprod
  rw [hL0, hfe, hroot, hcomp1, hL1]
  calc
    gaussSum χ ZMod.stdAddChar / I *
        ((Real.pi : ℂ) * I / (N : ℂ) * gaussSum χ⁻¹ ZMod.stdAddChar *
          χ.generalizedBernoulli 1 * (Real.pi : ℂ)⁻¹) =
      (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) *
        ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) * (I / I) / (N : ℂ) * χ.generalizedBernoulli 1 := by
      ring
    _ = -χ.generalizedBernoulli 1 := by
      rw [hgprod, mul_inv_cancel₀ hpi_ne, div_self I_ne_zero]
      field_simp [hN_ne]

/-- Exact evaluation of any complex Dirichlet `L`-function at `s = 0`
(\label{thm:hl-washington-dirichlet-neg-values}): `L(0, χ) = -B_{1,χ}` for every `N ≥ 1` and every
Dirichlet character `χ` modulo `N`. -/
theorem LFunction_zero_eq_neg_generalizedBernoulli_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    χ.LFunction 0 = -χ.generalizedBernoulli 1 := by
  rcases χ.even_or_odd with heven | hodd
  · rw [DirichletCharacter.LFunction, ZMod.LFunction_apply_zero_of_even heven.to_fun]
    rcases eq_or_ne N 1 with rfl | hN1
    · rw [χ.level_one, DirichletCharacter.generalizedBernoulli_modOne, _root_.bernoulli'_one,
        Subsingleton.elim (0 : ZMod 1) 1, map_one]
      norm_num
    · have hB0 : χ.generalizedBernoulli 1 = 0 :=
        DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (.inr hN1)
          (by rw [heven, pow_one, neg_neg])
      rw [χ.map_zero' hN1, hB0]
      ring
  · set f : ℕ := χ.conductor
    have instf : NeZero f := ⟨χ.conductor_ne_zero⟩
    set χ₀ : DirichletCharacter ℂ f := χ.primitiveCharacter
    have hrel : DirichletCharacter.changeLevel χ.conductor_dvd_level χ₀ = χ :=
      χ.changeLevel_primitiveCharacter
    have hodd₀ : χ₀.Odd := by
      refine χ₀.even_or_odd.resolve_left fun he₀ ↦ ?_
      have heχ : χ.Even := by
        rw [← hrel, DirichletCharacter.even_changeLevel_iff]
        exact he₀
      have h1 : χ (-1) = 1 := heχ
      have h2 : χ (-1) = -1 := hodd
      rw [h1] at h2
      norm_num at h2
    have hχ₀_ne : χ₀ ≠ 1 := odd_ne_one_of_algebra_rat hodd₀
    rw [← hrel]
    rw [DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ₀ (.inr zero_ne_one)]
    rw [LFunction_zero_of_isPrimitive_odd χ.primitiveCharacter_isPrimitive hodd₀]
    rw [generalizedBernoulli_one_changeLevel χ.conductor_dvd_level hχ₀_ne]
    simp only [neg_zero, cpow_zero, mul_one, neg_mul]
    rfl

private lemma LFunction_one_sub_nat_of_two_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {j : ℕ} (hj : 2 ≤ j) :
    χ.LFunction (1 - (j : ℂ)) = -χ.generalizedBernoulli j / (j : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk0 : k ≠ 0 := by omega
  have h1sub : (1 : ℂ) - ((k + 1 : ℕ) : ℂ) = -(k : ℂ) := by
    push_cast
    ring
  rw [h1sub, DirichletCharacter.LFunction, ZMod.LFunction]
  have hpow : (N : ℂ) ^ (-(-(k : ℂ))) = (N : ℂ) ^ (k + 1 - 1) := by
    rw [neg_neg, cpow_natCast, Nat.add_sub_cancel]
  rw [hpow, DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ hj]
  have hterm (a : ZMod N) :
      HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) (-(k : ℂ)) =
        -1 / ((k + 1 : ℕ) : ℂ) *
          algebraMap ℚ ℂ ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (N : ℚ))) := by
    have hx_mem : ((a.val : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr
        (Nat.cast_le.mpr a.val_lt.le)⟩
    rw [ZMod.toAddCircle_apply, HurwitzZeta.hurwitzZeta_neg_nat hk0 hx_mem]
    have hcast_arg : (((a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        algebraMap ℚ ℂ ((a.val : ℚ) / (N : ℚ)) := by
      rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
      push_cast
      rfl
    rw [hcast_arg, Polynomial.eval_map_apply, Nat.cast_add, Nat.cast_one]
  simp_rw [hterm]
  have hsum_pull : ∑ a : ZMod N, χ a * (-1 / ((k + 1 : ℕ) : ℂ) *
        algebraMap ℚ ℂ ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (N : ℚ)))) =
      (-1 / ((k + 1 : ℕ) : ℂ)) * ∑ a : ZMod N, χ a *
        algebraMap ℚ ℂ ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (N : ℚ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum_pull]
  ring

/-- **Washington's Theorem 4.2** (\label{thm:hl-washington-dirichlet-neg-values}): for every
modulus `N ≥ 1`, every complex Dirichlet character `χ` modulo `N`, and every `j ≥ 1`,
`L(1 - j, χ) = -B_{j,χ} / j`. -/
theorem LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {j : ℕ} (hj : 1 ≤ j) :
    χ.LFunction (1 - (j : ℂ)) = -χ.generalizedBernoulli j / (j : ℂ) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp only [Nat.cast_one, sub_self, div_one]
    exact LFunction_zero_eq_neg_generalizedBernoulli_one χ
  · exact LFunction_one_sub_nat_of_two_le χ hj2

/-- Negatively-indexed form of Washington's Theorem 4.2
(\label{thm:hl-washington-dirichlet-neg-values}): `L(-k, χ) = -B_{k+1,χ} / (k + 1)` for all `k`. -/
theorem LFunction_neg_nat_eq_neg_generalizedBernoulli_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) :
    χ.LFunction (-(k : ℂ)) = -χ.generalizedBernoulli (k + 1) / ((k : ℂ) + 1) := by
  have harg : (-(k : ℂ)) = 1 - ((k + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [harg, LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div χ (by omega : 1 ≤ k + 1),
    Nat.cast_add, Nat.cast_one]

/-- Specialization of Washington's Theorem 4.2 to `riemannZeta`
(\label{thm:hl-washington-dirichlet-neg-values}): `ζ(1 - j) = -B_j^+ / j` for all `j ≥ 1`. -/
theorem riemannZeta_one_sub_nat_eq_neg_bernoulli_div {j : ℕ} (hj : 1 ≤ j) :
    riemannZeta (1 - (j : ℂ)) = -(_root_.bernoulli' j : ℂ) / (j : ℂ) := by
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
  rw [LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div 1 hj]
  rw [DirichletCharacter.generalizedBernoulli_modOne]
  simp

/-- Level-change Euler-factor identity for generalized Bernoulli numbers in all degrees `j ≥ 1`
(\label{thm:hl-washington-dirichlet-neg-values}). -/
theorem generalizedBernoulli_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {j : ℕ} (hj : 1 ≤ j) :
    (DirichletCharacter.changeLevel hMN χ).generalizedBernoulli j =
      χ.generalizedBernoulli j *
        ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (j - 1)) := by
  have hs_ne : (1 - (j : ℂ)) ≠ 1 := by
    intro h
    exact (Nat.cast_ne_zero.mpr (by omega : j ≠ 0)) (by linear_combination -h)
  have hL := DirichletCharacter.LFunction_changeLevel hMN χ (.inr hs_ne)
  rw [LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div _ hj] at hL
  rw [LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div χ hj] at hL
  have hprod_eq : (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-(1 - (j : ℂ))))) =
      ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (j - 1)) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hexp : -(1 - (j : ℂ)) = ((j - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub hj, Nat.cast_one]
      ring
    rw [hexp, cpow_natCast]
  rw [hprod_eq] at hL
  have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ (inv_ne_zero (neg_ne_zero.mpr hj_ne))
  calc
    (DirichletCharacter.changeLevel hMN χ).generalizedBernoulli j * (-(j : ℂ))⁻¹ =
        -(DirichletCharacter.changeLevel hMN χ).generalizedBernoulli j / (j : ℂ) := by
      field_simp [hj_ne]
    _ = (-χ.generalizedBernoulli j / (j : ℂ)) *
          ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (j - 1)) := hL
    _ = χ.generalizedBernoulli j *
          (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (j - 1))) * (-(j : ℂ))⁻¹ := by
      field_simp [hj_ne]

end WashingtonTheorem

/-! ### Part 2: Parity Vanishing, Trivial Zeros, and Primitive Nonvanishing -/

section ParityAndNonvanishing

/-- For an odd Dirichlet character `χ`, `B_{2m,χ} = 0` for all `m : ℕ`
(\label{cor:hl-parity-trivial-zeros}). -/
theorem generalizedBernoulli_two_mul_eq_zero_of_odd {R : Type*} [CommRing R] [Algebra ℚ R]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter R N} (hodd : χ.Odd) (m : ℕ) :
    χ.generalizedBernoulli (2 * m) = 0 := by
  refine DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg
    (.inl (by omega)) ?_
  rw [hodd, pow_mul, neg_one_sq, one_pow]

/-- Trivial zeros of an odd Dirichlet character at negative odd integers
(\label{cor:hl-parity-trivial-zeros}): `L(1 - 2m, χ) = 0` for every `m ≥ 1`. -/
theorem LFunction_one_sub_two_mul_eq_zero_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hodd : χ.Odd) {m : ℕ} (hm : 1 ≤ m) :
    χ.LFunction (1 - 2 * (m : ℂ)) = 0 := by
  have hcast : (1 : ℂ) - 2 * (m : ℂ) = 1 - ((2 * m : ℕ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div χ (by omega)]
  rw [generalizedBernoulli_two_mul_eq_zero_of_odd hodd m, neg_zero, zero_div]

/-- For an even Dirichlet character `χ` at modulus `N ≠ 1`, `B_{2m+1,χ} = 0` for every `m : ℕ`
(\label{cor:hl-parity-trivial-zeros}). -/
theorem generalizedBernoulli_two_mul_add_one_eq_zero_of_even_of_ne_one {R : Type*} [CommRing R]
    [Algebra ℚ R] {N : ℕ} [NeZero N] (hN : N ≠ 1) {χ : DirichletCharacter R N} (heven : χ.Even)
    (m : ℕ) :
    χ.generalizedBernoulli (2 * m + 1) = 0 := by
  refine DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (.inr hN) ?_
  rw [heven, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_neg]

/-- Trivial zeros (including `s = 0`) of an even Dirichlet character at modulus `N ≠ 1`
(\label{cor:hl-parity-trivial-zeros}): `L(1 - (2m + 1), χ) = 0` for every `m : ℕ`. -/
theorem LFunction_one_sub_two_mul_add_one_eq_zero_of_even_of_ne_one {N : ℕ} [NeZero N]
    (hN : N ≠ 1) {χ : DirichletCharacter ℂ N} (heven : χ.Even) (m : ℕ) :
    χ.LFunction (1 - (2 * (m : ℂ) + 1)) = 0 := by
  have hcast : (1 : ℂ) - (2 * (m : ℂ) + 1) = 1 - ((2 * m + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast, LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div χ (by omega)]
  rw [generalizedBernoulli_two_mul_add_one_eq_zero_of_even_of_ne_one hN heven m, neg_zero, zero_div]

private lemma rootNumber_ne_zero_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) : χ.rootNumber ≠ 0 := by
  classical
  have hg : gaussSum χ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim (ZMod.isPrimitive_stdAddChar N)
  have hI : I ^ (if χ.Even then 0 else 1) ≠ 0 := pow_ne_zero _ I_ne_zero
  have hN_half : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro hz
    exact (Nat.cast_ne_zero.mpr (NeZero.ne N)) ((cpow_eq_zero_iff (N : ℂ) (1 / 2 : ℂ)).mp hz).1
  rw [DirichletCharacter.rootNumber]
  exact div_ne_zero (div_ne_zero hg hI) hN_half

private lemma odd_int_ne_neg_two_mul_nat (k n : ℕ) : (1 : ℂ) - 2 * (k : ℂ) ≠ -(2 * (n : ℂ)) := by
  intro h
  have hint : ((1 - 2 * (k : ℤ) : ℤ) : ℂ) = ((-(2 * (n : ℤ)) : ℤ) : ℂ) := by
    push_cast
    exact h
  have heq : (1 : ℤ) - 2 * (k : ℤ) = -(2 * (n : ℤ)) := Int.cast_injective hint
  omega

/-- Nonvanishing of `L(1 - (2m + 1), χ) = L(-2m, χ)` for a primitive odd Dirichlet character at
every `m ≥ 0` (\label{cor:hl-parity-trivial-zeros}). -/
theorem LFunction_one_sub_two_mul_add_one_ne_zero_of_isPrimitive_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (m : ℕ) :
    χ.LFunction (1 - (2 * (m : ℂ) + 1)) ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, mul_zero, zero_add, sub_self]
    rw [LFunction_zero_eq_neg_generalizedBernoulli_one χ, neg_ne_zero]
    exact χ.generalizedBernoulli_one_ne_zero hprim hodd
  · set s : ℂ := 2 * (m : ℂ) + 1
    have hN1 : N ≠ 1 := fun h1 ↦ odd_ne_one_of_algebra_rat hodd (χ.level_one' h1)
    have hs_ne_one : s ≠ 1 := by
      intro hs1
      have hm_zero : (m : ℂ) = 0 := by linear_combination hs1 / 2
      exact hm0 (Nat.cast_eq_zero.mp hm_zero)
    have hs_re : 1 ≤ s.re := by
      have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      simp only [s, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero, one_re]
      linarith
    have hcomp_inv : χ⁻¹.completedLFunction s ≠ 0 :=
      DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inr hs_ne_one) hs_re
    have hN_pow : (N : ℂ) ^ (s - 1 / 2) ≠ 0 := fun hz ↦
      (Nat.cast_ne_zero.mpr (NeZero.ne N)) ((cpow_eq_zero_iff (N : ℂ) (s - 1 / 2)).mp hz).1
    have hcomp_lhs : χ.completedLFunction (1 - s) ≠ 0 := by
      rw [hprim.completedLFunction_one_sub s]
      exact mul_ne_zero (mul_ne_zero hN_pow (rootNumber_ne_zero_of_isPrimitive hprim)) hcomp_inv
    have hgamma_ne : DirichletCharacter.gammaFactor χ (1 - s) ≠ 0 := by
      intro hg0
      rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd] at hg0
      rcases hg0 with ⟨n, hn⟩
      have h1 : (1 - s) + 1 = (1 : ℂ) - 2 * (m : ℂ) := by
        dsimp only [s]
        ring
      rw [h1] at hn
      exact odd_int_ne_neg_two_mul_nat m n hn
    rw [χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inr hN1)]
    exact div_ne_zero hcomp_lhs hgamma_ne

/-- Nonvanishing of `B_{2m+1,χ}` for a primitive odd Dirichlet character at every `m ≥ 0`
(\label{cor:hl-parity-trivial-zeros}). -/
theorem generalizedBernoulli_two_mul_add_one_ne_zero_of_isPrimitive_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (m : ℕ) :
    χ.generalizedBernoulli (2 * m + 1) ≠ 0 := by
  intro hB0
  have hL := LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div χ (j := 2 * m + 1) (by omega)
  rw [hB0, neg_zero, zero_div] at hL
  have hcast : (1 : ℂ) - ((2 * m + 1 : ℕ) : ℂ) = 1 - (2 * (m : ℂ) + 1) := by
    push_cast
    ring
  rw [hcast] at hL
  exact LFunction_one_sub_two_mul_add_one_ne_zero_of_isPrimitive_odd hprim hodd m hL

/-- Nonvanishing of `L(1 - 2m, χ)` for a primitive even Dirichlet character at every `m ≥ 1`
(\label{cor:hl-parity-trivial-zeros}). -/
theorem LFunction_one_sub_two_mul_ne_zero_of_isPrimitive_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (heven : χ.Even) {m : ℕ} (hm : 1 ≤ m) :
    χ.LFunction (1 - 2 * (m : ℂ)) ≠ 0 := by
  set s : ℂ := 2 * (m : ℂ)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs_re : 1 ≤ s.re := by
    simp only [s, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
    linarith
  have hs_ne_one : s ≠ 1 := by
    intro hs1
    have hre := congrArg Complex.re hs1
    simp only [s, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re] at hre
    linarith
  have h1s_ne_zero : (1 : ℂ) - s ≠ 0 := fun h0 ↦ hs_ne_one (by linear_combination -h0)
  have hcomp_inv : χ⁻¹.completedLFunction s ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inr hs_ne_one) hs_re
  have hN_pow : (N : ℂ) ^ (s - 1 / 2) ≠ 0 := fun hz ↦
    (Nat.cast_ne_zero.mpr (NeZero.ne N)) ((cpow_eq_zero_iff (N : ℂ) (s - 1 / 2)).mp hz).1
  have hcomp_lhs : χ.completedLFunction (1 - s) ≠ 0 := by
    rw [hprim.completedLFunction_one_sub s]
    exact mul_ne_zero (mul_ne_zero hN_pow (rootNumber_ne_zero_of_isPrimitive hprim)) hcomp_inv
  have hgamma_ne : DirichletCharacter.gammaFactor χ (1 - s) ≠ 0 := by
    intro hg0
    rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_even heven] at hg0
    rcases hg0 with ⟨n, hn⟩
    exact odd_int_ne_neg_two_mul_nat m n hn
  rw [χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl h1s_ne_zero)]
  exact div_ne_zero hcomp_lhs hgamma_ne

/-- Nonvanishing of `B_{2m,χ}` for a primitive even Dirichlet character at every `m ≥ 1`
(\label{cor:hl-parity-trivial-zeros}). -/
theorem generalizedBernoulli_two_mul_ne_zero_of_isPrimitive_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (heven : χ.Even) {m : ℕ} (hm : 1 ≤ m) :
    χ.generalizedBernoulli (2 * m) ≠ 0 := by
  intro hB0
  have hL := LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div χ (j := 2 * m) (by omega)
  rw [hB0, neg_zero, zero_div] at hL
  have hcast : (1 : ℂ) - ((2 * m : ℕ) : ℂ) = 1 - 2 * (m : ℂ) := by
    push_cast
    rfl
  rw [hcast] at hL
  exact LFunction_one_sub_two_mul_ne_zero_of_isPrimitive_even hprim heven hm hL

end ParityAndNonvanishing

/-! ### Part 3: Gross's Primitive Unitary Motive L-Family and Rationality -/

section GrossUnitaryRationality

/-- Gross's `j`-th primitive unitary special-value factor `L(1 - j, χ_E^j)` for a rational-valued
Dirichlet character `χE` modulo `D` (\label{def:hl-prim-unitary-family}). -/
noncomputable def primUnitaryLValueNeg {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D)
    (j : ℕ) : ℂ :=
  if Even j then riemannZeta (1 - (j : ℂ))
  else DirichletCharacter.LFunction (χE.ringHomComp (algebraMap ℚ ℂ)) (1 - (j : ℂ))

/-- Even-degree simplification of `primUnitaryLValueNeg` (\label{def:hl-prim-unitary-family}). -/
@[simp] theorem primUnitaryLValueNeg_of_even {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D)
    {j : ℕ} (hj : Even j) : primUnitaryLValueNeg χE j = riemannZeta (1 - (j : ℂ)) := by
  rw [primUnitaryLValueNeg, ite_eq_left hj]

/-- Odd-degree simplification of `primUnitaryLValueNeg` (\label{def:hl-prim-unitary-family}). -/
@[simp] theorem primUnitaryLValueNeg_of_odd {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D)
    {j : ℕ} (hj : Odd j) : primUnitaryLValueNeg χE j =
      DirichletCharacter.LFunction (χE.ringHomComp (algebraMap ℚ ℂ)) (1 - (j : ℂ)) := by
  rw [primUnitaryLValueNeg, ite_eq_right (Nat.not_even_iff_odd.mpr hj)]

/-- Rational Bernoulli companion `-B_{j, χ_E^j} / j` to `primUnitaryLValueNeg`
(\label{def:hl-prim-unitary-family}). -/
noncomputable def primUnitaryBernoulliRat {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D)
    (j : ℕ) : ℚ :=
  if Even j then -_root_.bernoulli' j / (j : ℚ)
  else -χE.generalizedBernoulli j / (j : ℚ)

/-- Even-degree simplification of `primUnitaryBernoulliRat` (\label{def:hl-prim-unitary-family}). -/
@[simp] theorem primUnitaryBernoulliRat_of_even {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D)
    {j : ℕ} (hj : Even j) : primUnitaryBernoulliRat χE j = -_root_.bernoulli' j / (j : ℚ) := by
  rw [primUnitaryBernoulliRat, ite_eq_left hj]

/-- Odd-degree simplification of `primUnitaryBernoulliRat` (\label{def:hl-prim-unitary-family}). -/
@[simp] theorem primUnitaryBernoulliRat_of_odd {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D)
    {j : ℕ} (hj : Odd j) :
    primUnitaryBernoulliRat χE j = -χE.generalizedBernoulli j / (j : ℚ) := by
  rw [primUnitaryBernoulliRat, ite_eq_right (Nat.not_even_iff_odd.mpr hj)]

/-- Rationality of `L(1 - j, χ_ℂ)` for any rational-valued Dirichlet character `χℚ` modulo `N` and
every `j ≥ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem LFunction_ringHomComp_rat_one_sub_nat {N : ℕ} [NeZero N] (χℚ : DirichletCharacter ℚ N)
    {j : ℕ} (hj : 1 ≤ j) :
    DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) (1 - (j : ℂ)) =
      algebraMap ℚ ℂ (-χℚ.generalizedBernoulli j / (j : ℚ)) := by
  rw [LFunction_one_sub_nat_eq_neg_generalizedBernoulli_div _ hj]
  have hmap : algebraMap ℚ ℂ (χℚ.generalizedBernoulli j) =
      DirichletCharacter.generalizedBernoulli (χℚ.ringHomComp (algebraMap ℚ ℂ)) j :=
    DirichletCharacter.map_generalizedBernoulli χℚ (Algebra.ofId ℚ ℂ) j
  rw [← hmap, map_div₀, map_neg, map_natCast]

/-- Gross's rationality identity `primUnitaryLValueNeg χE j = algebraMap ℚ ℂ
(primUnitaryBernoulliRat χE j)` for every `j ≥ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem primUnitaryLValueNeg_eq_algebraMap_primUnitaryBernoulliRat {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) {j : ℕ} (hj : 1 ≤ j) :
    primUnitaryLValueNeg χE j = algebraMap ℚ ℂ (primUnitaryBernoulliRat χE j) := by
  by_cases hpar : Even j
  · rw [primUnitaryLValueNeg_of_even χE hpar, primUnitaryBernoulliRat_of_even χE hpar]
    rw [riemannZeta_one_sub_nat_eq_neg_bernoulli_div hj, map_div₀, map_neg, map_natCast]
    simp
  · have hodd_j : Odd j := Nat.not_even_iff_odd.mp hpar
    rw [primUnitaryLValueNeg_of_odd χE hodd_j, primUnitaryBernoulliRat_of_odd χE hodd_j]
    exact LFunction_ringHomComp_rat_one_sub_nat χE hj

/-- Rationality of the rank-`n` unitary motive `L`-product `∏_{j=1}^n L(1 - j, χ_E^j)`
(\label{thm:hl-gross-unitary-rationality}). -/
theorem prod_Icc_primUnitaryLValueNeg_eq_algebraMap {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryLValueNeg χE j =
      algebraMap ℚ ℂ (∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χE j) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact primUnitaryLValueNeg_eq_algebraMap_primUnitaryBernoulliRat χE (Finset.mem_Icc.mp hj).1

/-- Imaginary-quadratic nonvanishing of `primUnitaryLValueNeg χE j` for a primitive odd character
`χE` and every `j ≥ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem primUnitaryLValueNeg_ne_zero_of_isPrimitive_odd {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hodd : χE.Odd) {j : ℕ} (hj : 1 ≤ j) :
    primUnitaryLValueNeg χE j ≠ 0 := by
  rcases j.even_or_odd with heven_j | hodd_j
  · rw [primUnitaryLValueNeg_of_even χE heven_j]
    obtain ⟨m, rfl⟩ := heven_j.exists_two_nsmul
    rw [two_nsmul] at hj ⊢
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
    have hcast : (1 : ℂ) - ((m + m : ℕ) : ℂ) = 1 - 2 * (m : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact LFunction_one_sub_two_mul_ne_zero_of_isPrimitive_even
      DirichletCharacter.isPrimitive_one_level_one DirichletCharacter.even_one (by omega)
  · rw [primUnitaryLValueNeg_of_odd χE hodd_j]
    obtain ⟨m, rfl⟩ := hodd_j
    set χC : DirichletCharacter ℂ D := χE.ringHomComp (algebraMap ℚ ℂ)
    have hprim_c : χC.IsPrimitive :=
      (DirichletCharacter.isPrimitive_ringHomComp_iff χE (algebraMap ℚ ℂ)
        (RingHom.injective (algebraMap ℚ ℂ))).mpr hprim
    have hodd_c : χC.Odd := by
      change (χE.ringHomComp (algebraMap ℚ ℂ)) (-1) = -1
      rw [MulChar.ringHomComp_apply, hodd, map_neg, map_one]
    have hcast : (1 : ℂ) - ((2 * m + 1 : ℕ) : ℂ) = 1 - (2 * (m : ℂ) + 1) := by
      push_cast
      ring
    rw [hcast]
    exact LFunction_one_sub_two_mul_add_one_ne_zero_of_isPrimitive_odd hprim_c hodd_c m

/-- Imaginary-quadratic nonvanishing of `primUnitaryBernoulliRat χE j` for a primitive odd
character `χE` and every `j ≥ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem primUnitaryBernoulliRat_ne_zero_of_isPrimitive_odd {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hodd : χE.Odd) {j : ℕ} (hj : 1 ≤ j) :
    primUnitaryBernoulliRat χE j ≠ 0 := by
  intro hzero
  have hL := primUnitaryLValueNeg_eq_algebraMap_primUnitaryBernoulliRat χE hj
  rw [hzero, map_zero] at hL
  exact primUnitaryLValueNeg_ne_zero_of_isPrimitive_odd hprim hodd hj hL

/-- Nonvanishing of the rational rank-`n` unitary `L`-product for a primitive odd character `χE`
(\label{thm:hl-gross-unitary-rationality}). -/
theorem prod_Icc_primUnitaryBernoulliRat_ne_zero_of_isPrimitive_odd {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hodd : χE.Odd) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χE j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj ↦
    primUnitaryBernoulliRat_ne_zero_of_isPrimitive_odd hprim hodd (Finset.mem_Icc.mp hj).1

/-- Nonvanishing of the complex rank-`n` unitary `L`-product for a primitive odd character `χE`
(\label{thm:hl-gross-unitary-rationality}). -/
theorem prod_Icc_primUnitaryLValueNeg_ne_zero_of_isPrimitive_odd {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hodd : χE.Odd) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryLValueNeg χE j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj ↦
    primUnitaryLValueNeg_ne_zero_of_isPrimitive_odd hprim hodd (Finset.mem_Icc.mp hj).1

/-- Real-quadratic parity vanishing of every odd-degree rational unitary factor when `χF` is even
at modulus `D ≠ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem primUnitaryBernoulliRat_two_mul_add_one_eq_zero_of_even_of_ne_one {D : ℕ} [NeZero D]
    (hD : D ≠ 1) {χF : DirichletCharacter ℚ D} (heven : χF.Even) (m : ℕ) :
    primUnitaryBernoulliRat χF (2 * m + 1) = 0 := by
  rw [primUnitaryBernoulliRat_of_odd χF ⟨m, rfl⟩]
  rw [generalizedBernoulli_two_mul_add_one_eq_zero_of_even_of_ne_one hD heven m, neg_zero, zero_div]

/-- Real-quadratic parity vanishing of every odd-degree complex unitary factor when `χF` is even
at modulus `D ≠ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem primUnitaryLValueNeg_two_mul_add_one_eq_zero_of_even_of_ne_one {D : ℕ} [NeZero D]
    (hD : D ≠ 1) {χF : DirichletCharacter ℚ D} (heven : χF.Even) (m : ℕ) :
    primUnitaryLValueNeg χF (2 * m + 1) = 0 := by
  rw [primUnitaryLValueNeg_eq_algebraMap_primUnitaryBernoulliRat χF (by omega)]
  rw [primUnitaryBernoulliRat_two_mul_add_one_eq_zero_of_even_of_ne_one hD heven m, map_zero]

/-- Identical vanishing of the rational rank-`n` unitary `L`-product (`n ≥ 1`) for any even
character `χF` at modulus `D ≠ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem prod_Icc_primUnitaryBernoulliRat_eq_zero_of_even_of_ne_one {D : ℕ} [NeZero D] (hD : D ≠ 1)
    {χF : DirichletCharacter ℚ D} (heven : χF.Even) {n : ℕ} (hn : 1 ≤ n) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χF j = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) ?_
  simpa using primUnitaryBernoulliRat_two_mul_add_one_eq_zero_of_even_of_ne_one hD heven 0

/-- Identical vanishing of the complex rank-`n` unitary `L`-product (`n ≥ 1`) for any even
character `χF` at modulus `D ≠ 1` (\label{thm:hl-gross-unitary-rationality}). -/
theorem prod_Icc_primUnitaryLValueNeg_eq_zero_of_even_of_ne_one {D : ℕ} [NeZero D] (hD : D ≠ 1)
    {χF : DirichletCharacter ℚ D} (heven : χF.Even) {n : ℕ} (hn : 1 ≤ n) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryLValueNeg χF j = 0 := by
  rw [prod_Icc_primUnitaryLValueNeg_eq_algebraMap,
    prod_Icc_primUnitaryBernoulliRat_eq_zero_of_even_of_ne_one hD heven hn, map_zero]

end GrossUnitaryRationality

/-! ### Part 4: Canonical Quadratic Characters (`χ_{-3}`, `χ_{-4}`, `χ_5`, `χ_8`) -/

section ConcreteQuadraticCharacters

/-- Eisenstein primitive odd quadratic character `χ_{-3} : DirichletCharacter ℚ 3`
(\label{def:hl-dnv-concrete-quadratic-chars}). -/
def chiNegThree : DirichletCharacter ℚ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℚ)

/-- Complex lift of `χ_{-3}` (\label{def:hl-dnv-concrete-quadratic-chars}). -/
noncomputable def chiNegThreeComplex : DirichletCharacter ℂ 3 :=
  chiNegThree.ringHomComp (algebraMap ℚ ℂ)

@[local simp] private lemma chiNegThree_apply_zero : chiNegThree 0 = 0 := by simp [chiNegThree]

@[local simp] private lemma chiNegThree_apply_one : chiNegThree 1 = 1 := by simp [chiNegThree]

@[local simp] private lemma chiNegThree_apply_two : chiNegThree 2 = -1 := by
  rw [chiNegThree, MulChar.ringHomComp_apply,
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide : ¬ IsSquare (2 : ZMod 3))]
  simp

/-- `chiNegThree` is quadratic (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isQuadratic_chiNegThree : chiNegThree.IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod 3)).comp (Int.castRingHom ℚ)

/-- `chiNegThree` is odd (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem odd_chiNegThree : chiNegThree.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 3) = 2 by decide]
  exact chiNegThree_apply_two

/-- `chiNegThree` is primitive (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isPrimitive_chiNegThree : chiNegThree.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hcond := DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℚ) (p := 3)
    (by norm_num) (by decide) (dvd_refl 3)
  rwa [DirichletCharacter.changeLevel_self] at hcond

/-- `chiNegThreeComplex` is quadratic (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isQuadratic_chiNegThreeComplex : chiNegThreeComplex.IsQuadratic :=
  isQuadratic_chiNegThree.comp (algebraMap ℚ ℂ)

/-- `chiNegThreeComplex` is odd (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem odd_chiNegThreeComplex : chiNegThreeComplex.Odd := by
  change (chiNegThree.ringHomComp (algebraMap ℚ ℂ)) (-1) = -1
  rw [MulChar.ringHomComp_apply, odd_chiNegThree, map_neg, map_one]

/-- `chiNegThreeComplex` is primitive (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isPrimitive_chiNegThreeComplex : chiNegThreeComplex.IsPrimitive :=
  (DirichletCharacter.isPrimitive_ringHomComp_iff chiNegThree (algebraMap ℚ ℂ)
    (RingHom.injective (algebraMap ℚ ℂ))).mpr isPrimitive_chiNegThree

/-- Gaussian primitive odd quadratic character `χ_{-4} : DirichletCharacter ℚ 4`
(\label{def:hl-dnv-concrete-quadratic-chars}). -/
def chiNegFour : DirichletCharacter ℚ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℚ)

/-- Complex lift of `χ_{-4}` (\label{def:hl-dnv-concrete-quadratic-chars}). -/
noncomputable def chiNegFourComplex : DirichletCharacter ℂ 4 :=
  chiNegFour.ringHomComp (algebraMap ℚ ℂ)

@[local simp] private lemma chiNegFour_apply_zero : chiNegFour 0 = 0 := by
  simp [chiNegFour, show ZMod.χ₄ 0 = 0 from rfl]

@[local simp] private lemma chiNegFour_apply_one : chiNegFour 1 = 1 := by
  simp [chiNegFour, show ZMod.χ₄ 1 = 1 from rfl]

@[local simp] private lemma chiNegFour_apply_two : chiNegFour 2 = 0 := by
  simp [chiNegFour, show ZMod.χ₄ 2 = 0 from rfl]

@[local simp] private lemma chiNegFour_apply_three : chiNegFour 3 = -1 := by
  simp [chiNegFour, show ZMod.χ₄ 3 = -1 from rfl]

/-- `chiNegFour` is quadratic (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isQuadratic_chiNegFour : chiNegFour.IsQuadratic :=
  ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℚ)

/-- `chiNegFour` is odd (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem odd_chiNegFour : chiNegFour.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 4) = 3 by decide]
  exact chiNegFour_apply_three

/-- `chiNegFour` is primitive (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isPrimitive_chiNegFour : chiNegFour.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three chiNegFour ?_
  have h1 : chiNegFour (1 : ℤ) = 1 := chiNegFour_apply_one
  have h3 : chiNegFour (3 : ℤ) = -1 := chiNegFour_apply_three
  rw [h1, h3]
  norm_num

/-- `chiNegFourComplex` is quadratic (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isQuadratic_chiNegFourComplex : chiNegFourComplex.IsQuadratic :=
  isQuadratic_chiNegFour.comp (algebraMap ℚ ℂ)

/-- `chiNegFourComplex` is odd (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem odd_chiNegFourComplex : chiNegFourComplex.Odd := by
  change (chiNegFour.ringHomComp (algebraMap ℚ ℂ)) (-1) = -1
  rw [MulChar.ringHomComp_apply, odd_chiNegFour, map_neg, map_one]

/-- `chiNegFourComplex` is primitive (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isPrimitive_chiNegFourComplex : chiNegFourComplex.IsPrimitive :=
  (DirichletCharacter.isPrimitive_ringHomComp_iff chiNegFour (algebraMap ℚ ℂ)
    (RingHom.injective (algebraMap ℚ ℂ))).mpr isPrimitive_chiNegFour

/-- Real-quadratic primitive even character `χ_5 : DirichletCharacter ℚ 5`
(\label{def:hl-dnv-concrete-quadratic-chars}). -/
def chiPosFive : DirichletCharacter ℚ 5 :=
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℚ)

/-- Complex lift of `χ_5` (\label{def:hl-dnv-concrete-quadratic-chars}). -/
noncomputable def chiPosFiveComplex : DirichletCharacter ℂ 5 :=
  chiPosFive.ringHomComp (algebraMap ℚ ℂ)

@[local simp] private lemma chiPosFive_apply_zero : chiPosFive 0 = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp [chiPosFive]

@[local simp] private lemma chiPosFive_apply_one : chiPosFive 1 = 1 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp [chiPosFive]

@[local simp] private lemma chiPosFive_apply_two : chiPosFive 2 = -1 := by
  have hnsq : ¬ IsSquare (2 : ZMod 5) := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [chiPosFive, MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
  simp

@[local simp] private lemma chiPosFive_apply_three : chiPosFive 3 = -1 := by
  have hnsq : ¬ IsSquare (3 : ZMod 5) := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [chiPosFive, MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
  simp

@[local simp] private lemma chiPosFive_apply_four : chiPosFive 4 = 1 := by
  have hsq : IsSquare (4 : ZMod 5) := ⟨2, by decide⟩
  have hne4 : (4 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [chiPosFive, MulChar.ringHomComp_apply, (quadraticChar_one_iff_isSquare hne4).mpr hsq]
  simp

/-- `chiPosFive` is quadratic (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isQuadratic_chiPosFive : chiPosFive.IsQuadratic := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (quadraticChar_isQuadratic (ZMod 5)).comp (Int.castRingHom ℚ)

/-- `chiPosFive` is even (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem even_chiPosFive : chiPosFive.Even := by
  rw [DirichletCharacter.Even, show (-1 : ZMod 5) = 4 by decide]
  exact chiPosFive_apply_four

/-- `chiPosFive` is primitive (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isPrimitive_chiPosFive : chiPosFive.IsPrimitive := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hcond := DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℚ) (p := 5)
    (by norm_num) (by decide) (dvd_refl 5)
  rwa [DirichletCharacter.changeLevel_self] at hcond

/-- Real-quadratic primitive even character `χ_8 : DirichletCharacter ℚ 8`
(\label{def:hl-dnv-concrete-quadratic-chars}). -/
def chiPosEight : DirichletCharacter ℚ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℚ)

/-- Complex lift of `χ_8` (\label{def:hl-dnv-concrete-quadratic-chars}). -/
noncomputable def chiPosEightComplex : DirichletCharacter ℂ 8 :=
  chiPosEight.ringHomComp (algebraMap ℚ ℂ)

/-- `chiPosEight` is quadratic (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isQuadratic_chiPosEight : chiPosEight.IsQuadratic :=
  ZMod.isQuadratic_χ₈.comp (Int.castRingHom ℚ)

/-- `chiPosEight` is even (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem even_chiPosEight : chiPosEight.Even := by
  rw [DirichletCharacter.Even, show (-1 : ZMod 8) = 7 by decide]
  simp [chiPosEight, show ZMod.χ₈ 7 = 1 from rfl]

/-- `chiPosEight` is primitive (\label{def:hl-dnv-concrete-quadratic-chars}). -/
theorem isPrimitive_chiPosEight : chiPosEight.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  refine DirichletCharacter.conductor_eq_eight_of_apply_one_ne_apply_five chiPosEight ?_
  have hc1 : chiPosEight (1 : ℤ) = 1 := by simp [chiPosEight, show ZMod.χ₈ 1 = 1 from rfl]
  have hc5 : chiPosEight (5 : ℤ) = -1 := by simp [chiPosEight, show ZMod.χ₈ 5 = -1 from rfl]
  rw [hc1, hc5]
  norm_num

end ConcreteQuadraticCharacters

/-! ### Part 5: Explicit Special-Value Tables and Sharpness Witnesses -/

section ExplicitSpecialValueTables

/-- Exact value `B_1^+ = 1 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem bernoulli'_one_eq : _root_.bernoulli' 1 = 1 / 2 := _root_.bernoulli'_one

/-- Exact value `B_2^+ = 1 / 6` (\label{prop:hl-explicit-special-value-tables}). -/
theorem bernoulli'_two_eq : _root_.bernoulli' 2 = 1 / 6 := _root_.bernoulli'_two

/-- Exact value `B_4^+ = -1 / 30` (\label{prop:hl-explicit-special-value-tables}). -/
theorem bernoulli'_four_eq : _root_.bernoulli' 4 = -1 / 30 := _root_.bernoulli'_four

private lemma bernoulli'_five_eq_zero : _root_.bernoulli' 5 = 0 :=
  _root_.bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)

/-- Exact value `B_6^+ = 1 / 42` (\label{prop:hl-explicit-special-value-tables}). -/
theorem bernoulli'_six_eq : _root_.bernoulli' 6 = 1 / 42 := by
  have hrec := _root_.sum_bernoulli' 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrec
  rw [show Nat.choose 7 0 = 1 by decide, show Nat.choose 7 1 = 7 by decide,
    show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide,
    show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide,
    show Nat.choose 7 6 = 7 by decide, _root_.bernoulli'_zero, _root_.bernoulli'_one,
    _root_.bernoulli'_two, _root_.bernoulli'_three, _root_.bernoulli'_four,
    bernoulli'_five_eq_zero] at hrec
  norm_num at hrec
  linarith

private lemma riemannZeta_eval_of_bernoulli {j : ℕ} (hj : 1 ≤ j) {s : ℂ} (hs : s = 1 - (j : ℂ)) :
    riemannZeta s = -(_root_.bernoulli' j : ℂ) / (j : ℂ) := by
  rw [hs, riemannZeta_one_sub_nat_eq_neg_bernoulli_div hj]

/-- Exact value `ζ(0) = -1 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem riemannZeta_zero_eq : riemannZeta 0 = -1 / 2 := by
  rw [riemannZeta_eval_of_bernoulli (j := 1) le_rfl (by norm_num), _root_.bernoulli'_one]
  norm_num

/-- Exact value `ζ(-1) = -1 / 12` (\label{prop:hl-explicit-special-value-tables}). -/
theorem riemannZeta_neg_one_eq : riemannZeta (-1) = -1 / 12 := by
  rw [riemannZeta_eval_of_bernoulli (j := 2) (by decide) (by norm_num), _root_.bernoulli'_two]
  norm_num

/-- Trivial zero `ζ(-2) = 0` (\label{prop:hl-explicit-special-value-tables}). -/
theorem riemannZeta_neg_two_eq : riemannZeta (-2) = 0 := by
  rw [riemannZeta_eval_of_bernoulli (j := 3) (by decide) (by norm_num), _root_.bernoulli'_three]
  norm_num

/-- Exact value `ζ(-3) = 1 / 120` (\label{prop:hl-explicit-special-value-tables}). -/
theorem riemannZeta_neg_three_eq : riemannZeta (-3) = 1 / 120 := by
  rw [riemannZeta_eval_of_bernoulli (j := 4) (by decide) (by norm_num), _root_.bernoulli'_four]
  norm_num

/-- Trivial zero `ζ(-4) = 0` (\label{prop:hl-explicit-special-value-tables}). -/
theorem riemannZeta_neg_four_eq : riemannZeta (-4) = 0 := by
  rw [riemannZeta_eval_of_bernoulli (j := 5) (by decide) (by norm_num), bernoulli'_five_eq_zero]
  norm_num

/-- Exact value `ζ(-5) = -1 / 252` (\label{prop:hl-explicit-special-value-tables}). -/
theorem riemannZeta_neg_five_eq : riemannZeta (-5) = -1 / 252 := by
  rw [riemannZeta_eval_of_bernoulli (j := 6) (by decide) (by norm_num), bernoulli'_six_eq]
  norm_num

private lemma bernoulli_poly_two_eval (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two, show Nat.choose 2 0 = 1 by decide,
    show Nat.choose 2 1 = 2 by decide, show Nat.choose 2 2 = 1 by decide]
  push_cast
  ring

private lemma bernoulli_poly_three_eval (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two,
    _root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), _root_.bernoulli'_three,
    show Nat.choose 3 0 = 1 by decide, show Nat.choose 3 1 = 3 by decide,
    show Nat.choose 3 2 = 3 by decide, show Nat.choose 3 3 = 1 by decide]
  push_cast
  ring

private lemma bernoulli_poly_five_eval (x : ℚ) :
    (Polynomial.bernoulli 5).eval x = x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two,
    _root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), _root_.bernoulli'_three,
    _root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), _root_.bernoulli'_four,
    _root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 5 ≠ 1), bernoulli'_five_eq_zero,
    show Nat.choose 5 0 = 1 by decide, show Nat.choose 5 1 = 5 by decide,
    show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
    show Nat.choose 5 4 = 5 by decide, show Nat.choose 5 5 = 1 by decide]
  push_cast
  ring

private lemma generalizedBernoulli_rat_eq_sum_range {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℚ N) {k : ℕ} (hk : 2 ≤ k) :
    χ.generalizedBernoulli k =
      (N : ℚ) ^ (k - 1) *
        ∑ i ∈ Finset.range N, χ i * (Polynomial.bernoulli k).eval ((i : ℚ) / (N : ℚ)) := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ hk]
  congr 1
  rw [← ZMod.sum_val_eq_sum_range
    (fun i ↦ χ i * (Polynomial.bernoulli k).eval ((i : ℚ) / (N : ℚ)))]
  simp

private lemma generalizedBernoulli_one_rat_eq_sum_range {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℚ N} (hχ : χ ≠ 1) :
    χ.generalizedBernoulli 1 = ∑ i ∈ Finset.range N, χ i * ((i : ℚ) / (N : ℚ)) := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hχ,
    ← ZMod.sum_val_eq_sum_range (fun i ↦ χ i * ((i : ℚ) / (N : ℚ)))]
  simp

private lemma LFunction_lift_eval {N : ℕ} [NeZero N] (χ : DirichletCharacter ℚ N)
    {j : ℕ} (hj : 1 ≤ j) {s : ℂ} (hs : s = 1 - (j : ℂ)) {q : ℚ}
    (hB : χ.generalizedBernoulli j = q) :
    DirichletCharacter.LFunction (χ.ringHomComp (algebraMap ℚ ℂ)) s =
      algebraMap ℚ ℂ (-q / (j : ℚ)) := by
  rw [hs, LFunction_ringHomComp_rat_one_sub_nat χ hj, hB]

/-- Exact value `B_{1, χ_{-4}} = -1 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFour_generalizedBernoulli_one : chiNegFour.generalizedBernoulli 1 = -1 / 2 := by
  rw [generalizedBernoulli_one_rat_eq_sum_range (odd_ne_one_of_algebra_rat odd_chiNegFour)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiNegFour_apply_zero, chiNegFour_apply_one, chiNegFour_apply_two,
    chiNegFour_apply_three]
  norm_num

/-- Parity vanishing `B_{2, χ_{-4}} = 0` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFour_generalizedBernoulli_two : chiNegFour.generalizedBernoulli 2 = 0 :=
  generalizedBernoulli_two_mul_eq_zero_of_odd odd_chiNegFour 1

/-- Exact value `B_{3, χ_{-4}} = 3 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFour_generalizedBernoulli_three : chiNegFour.generalizedBernoulli 3 = 3 / 2 := by
  rw [generalizedBernoulli_rat_eq_sum_range chiNegFour (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiNegFour_apply_zero, chiNegFour_apply_one, chiNegFour_apply_two,
    chiNegFour_apply_three, bernoulli_poly_three_eval]
  norm_num

/-- Exact value `B_{5, χ_{-4}} = -25 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFour_generalizedBernoulli_five : chiNegFour.generalizedBernoulli 5 = -25 / 2 := by
  rw [generalizedBernoulli_rat_eq_sum_range chiNegFour (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiNegFour_apply_zero, chiNegFour_apply_one, chiNegFour_apply_two,
    chiNegFour_apply_three, bernoulli_poly_five_eval]
  norm_num

/-- Exact value `L(0, χ_{-4}) = 1 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFourComplex_LFunction_zero : chiNegFourComplex.LFunction 0 = 1 / 2 := by
  rw [chiNegFourComplex, LFunction_lift_eval chiNegFour (j := 1) le_rfl (by norm_num)
    chiNegFour_generalizedBernoulli_one]
  norm_num

/-- Trivial zero `L(-1, χ_{-4}) = 0` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFourComplex_LFunction_neg_one : chiNegFourComplex.LFunction (-1) = 0 := by
  have h := LFunction_one_sub_two_mul_eq_zero_of_odd odd_chiNegFourComplex (m := 1) le_rfl
  norm_num at h
  exact h

/-- Exact value `L(-2, χ_{-4}) = -1 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFourComplex_LFunction_neg_two : chiNegFourComplex.LFunction (-2) = -1 / 2 := by
  rw [chiNegFourComplex, LFunction_lift_eval chiNegFour (j := 3) (by decide) (by norm_num)
    chiNegFour_generalizedBernoulli_three]
  norm_num

/-- Exact value `L(-4, χ_{-4}) = 5 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegFourComplex_LFunction_neg_four : chiNegFourComplex.LFunction (-4) = 5 / 2 := by
  rw [chiNegFourComplex, LFunction_lift_eval chiNegFour (j := 5) (by decide) (by norm_num)
    chiNegFour_generalizedBernoulli_five]
  norm_num

/-- Rank-`1` Gaussian product `1 / 2` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegFour_one :
    ∏ j ∈ Finset.Icc 1 1, primUnitaryBernoulliRat chiNegFour j = 1 / 2 := by
  rw [Finset.Icc_self, Finset.prod_singleton, primUnitaryBernoulliRat_of_odd chiNegFour odd_one,
    chiNegFour_generalizedBernoulli_one]
  norm_num

/-- Rank-`2` Gaussian product `-1 / 24` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegFour_two :
    ∏ j ∈ Finset.Icc 1 2, primUnitaryBernoulliRat chiNegFour j = -1 / 24 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), show 1 + 1 = 2 from rfl,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_one,
    primUnitaryBernoulliRat_of_even chiNegFour (j := 2) even_two, _root_.bernoulli'_two]
  norm_num

/-- Rank-`3` Gaussian product `1 / 48` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegFour_three :
    ∏ j ∈ Finset.Icc 1 3, primUnitaryBernoulliRat chiNegFour j = 1 / 48 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 3), show 2 + 1 = 3 from rfl,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_two,
    primUnitaryBernoulliRat_of_odd chiNegFour (j := 3) (by decide),
    chiNegFour_generalizedBernoulli_three]
  norm_num

/-- Rank-`4` Gaussian product `1 / 5760` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegFour_four :
    ∏ j ∈ Finset.Icc 1 4, primUnitaryBernoulliRat chiNegFour j = 1 / 5760 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4), show 3 + 1 = 4 from rfl,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_three,
    primUnitaryBernoulliRat_of_even chiNegFour (j := 4) (by decide), _root_.bernoulli'_four]
  norm_num

/-- Exact value `B_{1, χ_{-3}} = -1 / 3` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThree_generalizedBernoulli_one : chiNegThree.generalizedBernoulli 1 = -1 / 3 := by
  rw [generalizedBernoulli_one_rat_eq_sum_range (odd_ne_one_of_algebra_rat odd_chiNegThree)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiNegThree_apply_zero, chiNegThree_apply_one, chiNegThree_apply_two]
  norm_num

/-- Parity vanishing `B_{2, χ_{-3}} = 0` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThree_generalizedBernoulli_two : chiNegThree.generalizedBernoulli 2 = 0 :=
  generalizedBernoulli_two_mul_eq_zero_of_odd odd_chiNegThree 1

/-- Exact value `B_{3, χ_{-3}} = 2 / 3` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThree_generalizedBernoulli_three : chiNegThree.generalizedBernoulli 3 = 2 / 3 := by
  rw [generalizedBernoulli_rat_eq_sum_range chiNegThree (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiNegThree_apply_zero, chiNegThree_apply_one, chiNegThree_apply_two,
    bernoulli_poly_three_eval]
  norm_num

/-- Exact value `B_{5, χ_{-3}} = -10 / 3` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThree_generalizedBernoulli_five : chiNegThree.generalizedBernoulli 5 = -10 / 3 := by
  rw [generalizedBernoulli_rat_eq_sum_range chiNegThree (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiNegThree_apply_zero, chiNegThree_apply_one, chiNegThree_apply_two,
    bernoulli_poly_five_eval]
  norm_num

/-- Exact value `L(0, χ_{-3}) = 1 / 3` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThreeComplex_LFunction_zero : chiNegThreeComplex.LFunction 0 = 1 / 3 := by
  rw [chiNegThreeComplex, LFunction_lift_eval chiNegThree (j := 1) le_rfl (by norm_num)
    chiNegThree_generalizedBernoulli_one]
  norm_num

/-- Trivial zero `L(-1, χ_{-3}) = 0` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThreeComplex_LFunction_neg_one : chiNegThreeComplex.LFunction (-1) = 0 := by
  have h := LFunction_one_sub_two_mul_eq_zero_of_odd odd_chiNegThreeComplex (m := 1) le_rfl
  norm_num at h
  exact h

/-- Exact value `L(-2, χ_{-3}) = -2 / 9` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThreeComplex_LFunction_neg_two : chiNegThreeComplex.LFunction (-2) = -2 / 9 := by
  rw [chiNegThreeComplex, LFunction_lift_eval chiNegThree (j := 3) (by decide) (by norm_num)
    chiNegThree_generalizedBernoulli_three]
  norm_num

/-- Exact value `L(-4, χ_{-3}) = 2 / 3` (\label{prop:hl-explicit-special-value-tables}). -/
theorem chiNegThreeComplex_LFunction_neg_four : chiNegThreeComplex.LFunction (-4) = 2 / 3 := by
  rw [chiNegThreeComplex, LFunction_lift_eval chiNegThree (j := 5) (by decide) (by norm_num)
    chiNegThree_generalizedBernoulli_five]
  norm_num

/-- Rank-`1` Eisenstein product `1 / 3` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegThree_one :
    ∏ j ∈ Finset.Icc 1 1, primUnitaryBernoulliRat chiNegThree j = 1 / 3 := by
  rw [Finset.Icc_self, Finset.prod_singleton, primUnitaryBernoulliRat_of_odd chiNegThree odd_one,
    chiNegThree_generalizedBernoulli_one]
  norm_num

/-- Rank-`2` Eisenstein product `-1 / 36` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegThree_two :
    ∏ j ∈ Finset.Icc 1 2, primUnitaryBernoulliRat chiNegThree j = -1 / 36 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), show 1 + 1 = 2 from rfl,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_one,
    primUnitaryBernoulliRat_of_even chiNegThree (j := 2) even_two, _root_.bernoulli'_two]
  norm_num

/-- Rank-`3` Eisenstein product `1 / 162` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegThree_three :
    ∏ j ∈ Finset.Icc 1 3, primUnitaryBernoulliRat chiNegThree j = 1 / 162 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 3), show 2 + 1 = 3 from rfl,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_two,
    primUnitaryBernoulliRat_of_odd chiNegThree (j := 3) (by decide),
    chiNegThree_generalizedBernoulli_three]
  norm_num

/-- Rank-`4` Eisenstein product `1 / 19440` (\label{prop:hl-explicit-special-value-tables}). -/
theorem prod_Icc_primUnitaryBernoulliRat_chiNegThree_four :
    ∏ j ∈ Finset.Icc 1 4, primUnitaryBernoulliRat chiNegThree j = 1 / 19440 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4), show 3 + 1 = 4 from rfl,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_three,
    primUnitaryBernoulliRat_of_even chiNegThree (j := 4) (by decide), _root_.bernoulli'_four]
  norm_num

/-- Sharpness witness for `ℚ(√5)`: `L(1 - (2m + 1), χ_5) = 0` for all `m ≥ 0`
(\label{prop:hl-explicit-special-value-tables}). -/
theorem chiPosFiveComplex_LFunction_one_sub_two_mul_add_one (m : ℕ) :
    chiPosFiveComplex.LFunction (1 - (2 * (m : ℂ) + 1)) = 0 := by
  have heven_c : chiPosFiveComplex.Even := by
    change (chiPosFive.ringHomComp (algebraMap ℚ ℂ)) (-1) = 1
    rw [MulChar.ringHomComp_apply, even_chiPosFive, map_one]
  exact LFunction_one_sub_two_mul_add_one_eq_zero_of_even_of_ne_one (by decide : 5 ≠ 1) heven_c m

/-- Sharpness witness for `ℚ(√2)`: `L(1 - (2m + 1), χ_8) = 0` for all `m ≥ 0`
(\label{prop:hl-explicit-special-value-tables}). -/
theorem chiPosEightComplex_LFunction_one_sub_two_mul_add_one (m : ℕ) :
    chiPosEightComplex.LFunction (1 - (2 * (m : ℂ) + 1)) = 0 := by
  have heven_c : chiPosEightComplex.Even := by
    change (chiPosEight.ringHomComp (algebraMap ℚ ℂ)) (-1) = 1
    rw [MulChar.ringHomComp_apply, even_chiPosEight, map_one]
  exact LFunction_one_sub_two_mul_add_one_eq_zero_of_even_of_ne_one (by decide : 8 ≠ 1) heven_c m

/-- Exact nonvanishing even-weight Bernoulli number `B_{2, χ_5} = 4 / 5`
(\label{prop:hl-explicit-special-value-tables}). -/
theorem chiPosFive_generalizedBernoulli_two : chiPosFive.generalizedBernoulli 2 = 4 / 5 := by
  rw [generalizedBernoulli_rat_eq_sum_range chiPosFive (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, chiPosFive_apply_zero, chiPosFive_apply_one, chiPosFive_apply_two,
    chiPosFive_apply_three, chiPosFive_apply_four, bernoulli_poly_two_eval]
  norm_num

/-- Exact nonvanishing value `L(-1, χ_5) = -2 / 5`
(\label{prop:hl-explicit-special-value-tables}). -/
theorem chiPosFiveComplex_LFunction_neg_one : chiPosFiveComplex.LFunction (-1) = -2 / 5 := by
  rw [chiPosFiveComplex, LFunction_lift_eval chiPosFive (j := 2) (by decide) (by norm_num)
    chiPosFive_generalizedBernoulli_two]
  norm_num

/-- Imprimitive odd character modulo `20` induced by `χ_{-4}` along `4 ∣ 20`
(\label{prop:hl-explicit-special-value-tables}). -/
noncomputable def imprimitiveChiNegFourModTwenty : DirichletCharacter ℚ 20 :=
  DirichletCharacter.changeLevel (by decide : 4 ∣ 20) chiNegFour

/-- `imprimitiveChiNegFourModTwenty` is odd, yet imprimitive
(\label{prop:hl-explicit-special-value-tables}). -/
theorem odd_imprimitiveChiNegFourModTwenty : imprimitiveChiNegFourModTwenty.Odd := by
  rw [DirichletCharacter.Odd, imprimitiveChiNegFourModTwenty,
    DirichletCharacter.changeLevel_apply_neg_one]
  exact odd_chiNegFour

/-- Sharpness of primitivity at `j = 1`: `imprimitiveChiNegFourModTwenty.generalizedBernoulli 1 = 0`
(\label{prop:hl-explicit-special-value-tables}). -/
theorem imprimitiveChiNegFourModTwenty_generalizedBernoulli_one :
    imprimitiveChiNegFourModTwenty.generalizedBernoulli 1 = 0 := by
  have hne : chiNegFour ≠ 1 := odd_ne_one_of_algebra_rat odd_chiNegFour
  rw [imprimitiveChiNegFourModTwenty,
    generalizedBernoulli_one_changeLevel (by decide : 4 ∣ 20) hne]
  have h5_mem : (5 : ℕ) ∈ (20 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hfactor0 : (1 : ℚ) - chiNegFour (5 : ℕ) = 0 := by
    rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, chiNegFour_apply_one, sub_self]
  rw [Finset.prod_eq_zero h5_mem hfactor0, mul_zero]

/-- Sharpness of primitivity for `L(0, χ) ≠ 0`: `L(0, imprimitiveChiNegFourModTwenty) = 0`
(\label{prop:hl-explicit-special-value-tables}). -/
theorem imprimitiveChiNegFourModTwentyComplex_LFunction_zero :
    DirichletCharacter.LFunction
      (imprimitiveChiNegFourModTwenty.ringHomComp (algebraMap ℚ ℂ)) 0 = 0 := by
  rw [LFunction_lift_eval imprimitiveChiNegFourModTwenty (j := 1) le_rfl (by norm_num)
    imprimitiveChiNegFourModTwenty_generalizedBernoulli_one]
  norm_num

end ExplicitSpecialValueTables
end NumberTheory.HermitianLattices
