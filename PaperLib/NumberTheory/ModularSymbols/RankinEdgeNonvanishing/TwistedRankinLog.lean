module

public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.NumberTheory.ModularForms.SymmetricPower
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.LSeries.Positivity
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Twisted Newform Nebentypus Relations and Auxiliary Rankin Log-L Nonnegativity

This module formalizes character-twisted unitarily normalized Satake parameters for holomorphic
modular newforms, the $\chi^2$ conjugate-twist recovery identity
$(f_0 \otimes \chi)^\rho \otimes \chi^2 = f_0 \otimes \chi$ for newforms $f_0$ of trivial
nebentypus, and unconditional nonnegativity of three auxiliary prime-power logarithmic-$L$
coefficient sequences (`auxLandauLogCoeff`, `auxSquaredRankinLogCoeff`, and
`auxTwoFourOneTwoLogCoeff`) attached to any newform $f$ and vertical shift $t \in \mathbb{R}$
without assuming the Ramanujan–Petersson–Deligne bound. Under `HasDeligneGoodPrimeBound`, all
three sequences are `LSeriesSummable` on $\mathrm{Re}(s) > 1$, satisfy real-axis positivity on
$\sigma > 1$, and decompose into constituent logarithmic-$L$ Dirichlet series. Explicit
evaluations on Ramanujan's discriminant newform $\Delta$ and its quadratic twist modulo $4$ are
paired with a sharpness counterexample at trace $z = -1/4$.

## Blueprint anchors

- Subsection (`\label{subsec:ms-ren-twisted-rankin-log}`):
  - `\label{prop:ms-ren-petersson-satake-symm}`: `norm_dirichletLift_of_coprime`,
    `conj_dirichletLift`, `conj_symmPowerCoeff_one_eq`, `conj_unitarySatakeParameters`,
    `conj_symmPowerLogDerivCoeff_one`, `conj_symmPowerCoeff_one_of_coprime`,
    `map_conj_unitarySatakeParameters_of_coprime`, `conj_symmPowerLogDerivCoeff_one_prime_pow`.
  - `\label{thm:ms-ren-chi-sq-duality}`: `primitiveTwist_dirichletLift_of_coprime`,
    `primitiveTwist_symmPowerCoeff_one_prime`, `primitiveTwist_unitarySatakeParameters`,
    `primitiveTwist_symmPowerLogDerivCoeff_one_prime_pow`,
    `norm_primitiveTwist_symmPowerLogDerivCoeff_one_prime_pow`, `primitiveTwistLevel_conj_eq`,
    `coe_conj_primitiveTwist`, `primitiveTwistLevel_inv_of_χ_eq_one`,
    `coe_conj_primitiveTwist_of_χ_eq_one`, `primitiveTwist_conj_symmPowerCoeff_one_eq`,
    `primitiveTwist_conj_sq_symmPowerCoeff_one_prime`,
    `primitiveTwist_conj_sq_unitarySatakeParameters`, `primitiveTwistLevel_conj_sq_of_χ_eq_one`,
    `coe_primitiveTwist_conj_sq_of_χ_eq_one`.
  - `\label{def:ms-ren-aux-log-coeffs}`: `shiftedPrimePowTerm`, `auxLandauLogCoeff`,
    `auxSquaredRankinLogCoeff`, `auxTwoFourOneTwoLogCoeff`.
  - `\label{thm:ms-ren-unconditional-nonneg}`: `norm_shiftedPrimePowTerm`, `auxLandauLogCoeff_zero`,
    `auxLandauLogCoeff_one`, `auxLandauLogCoeff_eq_zero_of_not_isPrimePow`,
    `auxLandauLogCoeff_prime_pow`, `re_auxLandauLogCoeff_prime_pow`, `auxLandauLogCoeff_nonneg`,
    `auxSquaredRankinLogCoeff_zero`, `auxSquaredRankinLogCoeff_one`,
    `auxSquaredRankinLogCoeff_eq_zero_of_not_isPrimePow`, `auxSquaredRankinLogCoeff_prime_pow`,
    `re_auxSquaredRankinLogCoeff_prime_pow_eq_sq`,
    `one_div_two_mul_le_re_auxSquaredRankinLogCoeff_prime_pow`,
    `one_half_le_re_auxSquaredRankinLogCoeff_prime`, `auxSquaredRankinLogCoeff_pos_of_prime`,
    `auxSquaredRankinLogCoeff_nonneg`, `auxLandauLogCoeff_le_auxSquaredRankinLogCoeff`.
  - `\label{thm:ms-ren-two-four-one-two}`: `norm_sq_one_add_of_unit_symm`,
    `auxTwoFourOneTwoLogCoeff_zero`, `auxTwoFourOneTwoLogCoeff_one`,
    `auxTwoFourOneTwoLogCoeff_eq_zero_of_not_isPrimePow`,
    `auxTwoFourOneTwoLogCoeff_prime_pow_of_not_coprime`,
    `auxTwoFourOneTwoLogCoeff_prime_pow_of_coprime`,
    `re_auxTwoFourOneTwoLogCoeff_prime_pow_of_eq_pair`, `auxTwoFourOneTwoLogCoeff_nonneg`.
  - `\label{def:ms-ren-constituent-log-coeffs}`: `zetaLogCoeff`, `symmOneLogCoeff`,
    `rankinNormSqLogCoeff`.
  - `\label{thm:ms-ren-deligne-summability}`: `norm_symmPowerLogDerivCoeff_one_le_two`,
    `norm_auxLandauLogCoeff_le`, `norm_auxSquaredRankinLogCoeff_le`,
    `norm_auxTwoFourOneTwoLogCoeff_le`, `LSeriesSummable_auxLandauLogCoeff`,
    `LSeriesSummable_auxSquaredRankinLogCoeff`, `LSeriesSummable_auxTwoFourOneTwoLogCoeff`,
    `LSeriesSummable_zetaLogCoeff`, `LSeriesSummable_symmOneLogCoeff`,
    `LSeriesSummable_rankinNormSqLogCoeff`, `deriv_LSeries_symmOneLogCoeff_eq_logDeriv`,
    `LSeries_auxLandauLogCoeff_nonneg`, `LSeries_auxSquaredRankinLogCoeff_nonneg`,
    `LSeries_auxSquaredRankinLogCoeff_pos`, `LSeries_auxTwoFourOneTwoLogCoeff_nonneg`,
    `LSeries_auxLandauLogCoeff_eq`, `LSeries_auxSquaredRankinLogCoeff_eq`,
    `re_LSeries_symmOneLogCoeff_bound`.
  - `\label{prop:ms-ren-discriminant-twist}`: `discriminantNewform`, `discriminantNewform_χ`,
    `qExpansion_coeff_discriminantNewform`, `modFourQuadChar`,
    `discriminantNewform_symmPowerCoeff_two`, `discriminantNewform_auxLandauLogCoeff_two`,
    `discriminantNewform_auxSquaredRankinLogCoeff_two`,
    `discriminantNewform_auxTwoFourOneTwoLogCoeff_two`,
    `primitiveTwist_discriminantNewform_symmPowerCoeff_three`,
    `primitiveTwist_conj_sq_discriminantNewform_three`.
  - `\label{prop:ms-ren-sharpness-unzeta}`: `unzetaSquaredRankinTerm`,
    `unzetaSquaredRankinTerm_neg_one_fourth`, `exists_unitary_satake_pair_unzeta_neg`.

## References

- R. A. Rankin, *Proc. Cambridge Philos. Soc.* **35** (1939), 357–372.
- A. O. L. Atkin and W.-C. W. Li, *Invent. Math.* **48** (1978), 221–243.
- H. Iwaniec, *Topics in Classical Automorphic Forms*, GSM **17**, AMS, 1997, Ch. 5 & Ch. 13.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.zeta ComplexOrder MatrixGroups ModularForm

namespace ModularSymbols.RankinEdge.TwistedLog

/-! ### 1. Petersson Adjoint Symmetry and the `χ²` Conjugate-Twist Identity -/

section TwistedSatake

variable {N M : ℕ} [NeZero N] {k : ℤ}

private lemma norm_dirichletCharacter_of_coprime {Q : ℕ} (ψ : DirichletCharacter ℂ Q)
    {n : ℕ} (hnQ : n.Coprime Q) : ‖ψ n‖ = 1 := by
  rw [← ZMod.coe_unitOfCoprime n hnQ]
  exact DirichletCharacter.unit_norm_eq_one ψ (ZMod.unitOfCoprime n hnQ)

private lemma dirichletCharacter_ne_zero_of_coprime {Q : ℕ} (ψ : DirichletCharacter ℂ Q)
    {n : ℕ} (hnQ : n.Coprime Q) : ψ n ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_dirichletCharacter_of_coprime ψ hnQ).trans_ne one_ne_zero)

private lemma conj_dirichletCharacter_apply {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (n : ℕ) :
    starRingEnd ℂ (ψ n) = ψ⁻¹ n := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hn : n.Coprime Q
  · exact (Complex.inv_eq_conj (norm_dirichletCharacter_of_coprime ψ hn)).symm
  · have hz : ψ (n : ZMod Q) = 0 := MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime])
    simp [hz]

private lemma unitsMap_unitOfCoprime {A B : ℕ} (hAB : A ∣ B) (n : ℕ) (hnB : n.Coprime B) :
    ZMod.unitsMap hAB (ZMod.unitOfCoprime n hnB) =
      ZMod.unitOfCoprime n (hnB.coprime_dvd_right hAB) := by
  apply Units.ext
  simp

private lemma dvd_mul_mul_left_level (N M : ℕ) : N ∣ N * M * M := ⟨M * M, mul_assoc N M M⟩

private lemma dvd_mul_mul_right_level (N M : ℕ) : M ∣ N * M * M := ⟨N * M, by ring⟩

private lemma primitiveTwistLevel_dvd_std [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) : f.primitiveTwistLevel χ ∣ N * M * M :=
  f.primitiveTwistLevel_dvd χ (dvd_mul_right (N * M) M) (Dvd.intro_left N (mul_assoc N M M).symm)

private lemma coprime_primitiveTwistLevel [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) {n : ℕ} (hnN : n.Coprime N) (hnM : n.Coprime M) :
    n.Coprime (f.primitiveTwistLevel χ) :=
  ((hnN.mul_right hnM).mul_right hnM).coprime_dvd_right (primitiveTwistLevel_dvd_std f χ)

private lemma symmPowerLogDerivCoeff_one_of_eq_pair (f : Newform N k) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) {α β : ℂ} (hpair : f.unitarySatakeParameters p = {α, β}) :
    f.symmPowerLogDerivCoeff 1 (p ^ m) = α ^ m + β ^ m := by
  rw [f.symmPowerLogDerivCoeff_of_eq_pair 1 hp hm hpair, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

private lemma sum_pow_eq_of_pair_eq {α β γ δ : ℂ}
    (h : ({α, β} : Multiset ℂ) = {γ, δ}) (m : ℕ) : α ^ m + β ^ m = γ ^ m + δ ^ m := by
  simpa [Multiset.insert_eq_cons] using congrArg (fun s : Multiset ℂ ↦ (s.map (· ^ m)).sum) h

/-- At any index `n` coprime to `N`, `f.dirichletLift n` lies on the unit circle. -/
theorem norm_dirichletLift_of_coprime (f : Newform N k) {n : ℕ} (hnN : n.Coprime N) :
    ‖f.dirichletLift n‖ = 1 :=
  norm_dirichletCharacter_of_coprime f.dirichletLift hnN

/-- Complex conjugation on `f.dirichletLift` agrees with `f.conj.dirichletLift` and inversion. -/
theorem conj_dirichletLift (f : Newform N k) (n : ℕ) :
    starRingEnd ℂ (f.dirichletLift n) = f.conj.dirichletLift n ∧
      f.conj.dirichletLift n = (f.dirichletLift n)⁻¹ := by
  rw [f.dirichletLift_conj]
  exact ⟨conj_dirichletCharacter_apply f.dirichletLift n, MulChar.inv_apply_eq_inv' _ _⟩

/-- The `Sym¹` Dirichlet coefficients of `f.conj` are the complex conjugates of those of `f`. -/
@[scoped simp]
theorem conj_symmPowerCoeff_one_eq (f : Newform N k) (n : ℕ) :
    f.conj.symmPowerCoeff 1 n = starRingEnd ℂ (f.symmPowerCoeff 1 n) := by
  rw [f.conj.symmPowerCoeff_one_eq_unitary, f.symmPowerCoeff_one_eq_unitary, f.qExpansion_conj,
    PowerSeries.coeff_map, map_div₀, Complex.conj_ofReal]

/-- At `p ≠ 0`, the unitary Satake parameters of `f.conj` are the conjugates of those of `f`. -/
theorem conj_unitarySatakeParameters (f : Newform N k) {p : ℕ} (hp : p ≠ 0) :
    f.conj.unitarySatakeParameters p = (f.unitarySatakeParameters p).map (starRingEnd ℂ) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  obtain ⟨hsum, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp).mp hpair
  rw [hpair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    ← Multiset.insert_eq_cons, f.conj.unitarySatakeParameters_eq_pair_iff hp]
  exact ⟨by rw [← map_add, hsum, f.qExpansion_conj, PowerSeries.coeff_map, map_div₀,
      Complex.conj_ofReal], by rw [← map_mul, hprod, (conj_dirichletLift f p).1]⟩

/-- The `Sym¹` log-derivative coefficients of `f.conj` are the conjugates of those of `f`. -/
@[scoped simp]
theorem conj_symmPowerLogDerivCoeff_one (f : Newform N k) (n : ℕ) :
    f.conj.symmPowerLogDerivCoeff 1 n = starRingEnd ℂ (f.symmPowerLogDerivCoeff 1 n) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    have hcp : f.conj.unitarySatakeParameters p = {starRingEnd ℂ α, starRingEnd ℂ β} := by
      rw [conj_unitarySatakeParameters f hp.ne_zero, hpair, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons]
    rw [symmPowerLogDerivCoeff_one_of_eq_pair f.conj hp hm hcp,
      symmPowerLogDerivCoeff_one_of_eq_pair f hp hm hpair, map_add, map_pow, map_pow]
  · rw [f.conj.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow 1 hn,
      f.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow 1 hn, map_zero]

/-- Good-prime Petersson adjoint identity on `Sym¹` Dirichlet coefficients. -/
theorem conj_symmPowerCoeff_one_of_coprime (f : Newform N k) {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) :
    starRingEnd ℂ (f.symmPowerCoeff 1 p) = (f.dirichletLift p)⁻¹ * f.symmPowerCoeff 1 p := by
  have hne := dirichletCharacter_ne_zero_of_coprime f.dirichletLift hpN
  have hap := (eq_inv_mul_iff_mul_eq₀ hne).mpr
    (f.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN).symm
  rw [f.symmPowerCoeff_one_eq_unitary, map_div₀, Complex.conj_ofReal, hap, mul_div_assoc]

/-- At good primes, conjugating `f.unitarySatakeParameters p` scales by `(f.dirichletLift p)⁻¹`
without assuming Deligne's bound. -/
theorem map_conj_unitarySatakeParameters_of_coprime (f : Newform N k) {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) :
    (f.unitarySatakeParameters p).map (starRingEnd ℂ) =
      (f.unitarySatakeParameters p).map ((f.dirichletLift p)⁻¹ * ·) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  obtain ⟨hsum, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
  have hne := dirichletCharacter_ne_zero_of_coprime f.dirichletLift hpN
  rw [← conj_unitarySatakeParameters f hp.ne_zero, hpair, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons,
    f.conj.unitarySatakeParameters_eq_pair_iff hp.ne_zero]
  refine ⟨by rw [← mul_add, hsum, ← f.symmPowerCoeff_one_eq_unitary,
      ← conj_symmPowerCoeff_one_of_coprime f hp hpN, ← conj_symmPowerCoeff_one_eq,
      f.conj.symmPowerCoeff_one_eq_unitary], ?_⟩
  calc
    ((f.dirichletLift p)⁻¹ * α) * ((f.dirichletLift p)⁻¹ * β)
      = (f.dirichletLift p)⁻¹ ^ 2 * (α * β) := by ring
    _ = (f.dirichletLift p)⁻¹ ^ 2 * f.dirichletLift p := by rw [hprod]
    _ = (f.dirichletLift p)⁻¹ := by field_simp [hne]
    _ = f.conj.dirichletLift p := ((conj_dirichletLift f p).2).symm

/-- Good-prime Petersson adjoint identity on prime-power `Sym¹` log-derivative coefficients. -/
theorem conj_symmPowerLogDerivCoeff_one_prime_pow (f : Newform N k) {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) (m : ℕ) :
    starRingEnd ℂ (f.symmPowerLogDerivCoeff 1 (p ^ m)) =
      (f.dirichletLift p)⁻¹ ^ m * f.symmPowerLogDerivCoeff 1 (p ^ m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    have hmult := map_conj_unitarySatakeParameters_of_coprime f hp hpN
    rw [hpair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons,
      ← Multiset.insert_eq_cons] at hmult
    rw [symmPowerLogDerivCoeff_one_of_eq_pair f hp hm hpair, map_add, map_pow, map_pow,
      sum_pow_eq_of_pair_eq hmult m, mul_pow, mul_pow, ← mul_add]

/-- At good `n`, `(f.primitiveTwist χ).dirichletLift n = f.dirichletLift n * χ n ^ 2`. -/
theorem primitiveTwist_dirichletLift_of_coprime [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) {n : ℕ} (hnN : n.Coprime N) (hnM : n.Coprime M) :
    (f.primitiveTwist χ).dirichletLift n = f.dirichletLift n * χ n ^ 2 := by
  let L := N * M * M
  have : NeZero L := ⟨by simp [L, NeZero.ne N, NeZero.ne M]⟩
  have hRL : f.primitiveTwistLevel χ ∣ L := primitiveTwistLevel_dvd_std f χ
  have hnL : n.Coprime L := (hnN.mul_right hnM).mul_right hnM
  have hcomp := congrArg (fun φ : (ZMod L)ˣ →* ℂˣ ↦ ((φ (ZMod.unitOfCoprime n hnL) : ℂˣ) : ℂ))
    (f.primitiveTwist_χ_comp_unitsMap χ hRL (dvd_mul_mul_left_level N M)
      (dvd_mul_mul_right_level N M))
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, unitsMap_unitOfCoprime] at hcomp
  rw [(f.primitiveTwist χ).dirichletLift_apply_of_coprime (hnL.coprime_dvd_right hRL), hcomp,
    f.dirichletLift_apply_of_coprime hnN, MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime]

/-- Good-prime `Sym¹` twist relation `(f.primitiveTwist χ).symmPowerCoeff 1 p =
χ p * f.symmPowerCoeff 1 p`. -/
theorem primitiveTwist_symmPowerCoeff_one_prime [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) :
    (f.primitiveTwist χ).symmPowerCoeff 1 p = χ p * f.symmPowerCoeff 1 p := by
  rw [(f.primitiveTwist χ).symmPowerCoeff_one_eq_unitary, f.symmPowerCoeff_one_eq_unitary,
    f.qExpansion_coeff_primitiveTwist χ hp hpN hpM, mul_div_assoc]

/-- Good-prime unitary Satake twist relation on `unitarySatakeParameters`. -/
theorem primitiveTwist_unitarySatakeParameters [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) :
    (f.primitiveTwist χ).unitarySatakeParameters p =
      (f.unitarySatakeParameters p).map (χ p * ·) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  obtain ⟨hsum, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
  rw [hpair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    ← Multiset.insert_eq_cons, (f.primitiveTwist χ).unitarySatakeParameters_eq_pair_iff hp.ne_zero]
  refine ⟨by rw [← mul_add, hsum, f.qExpansion_coeff_primitiveTwist χ hp hpN hpM, mul_div_assoc],
    ?_⟩
  rw [show (χ p * α) * (χ p * β) = (α * β) * χ p ^ 2 by ring, hprod,
    primitiveTwist_dirichletLift_of_coprime f χ hpN hpM]

/-- Good-prime prime-power log-derivative twist relation for `1 ≤ m`. -/
theorem primitiveTwist_symmPowerLogDerivCoeff_one_prime_pow [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) {p m : ℕ} (hp : p.Prime) (hpN : p.Coprime N)
    (hpM : p.Coprime M) (hm : 1 ≤ m) :
    (f.primitiveTwist χ).symmPowerLogDerivCoeff 1 (p ^ m) =
      χ p ^ m * f.symmPowerLogDerivCoeff 1 (p ^ m) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  have ht_pair : (f.primitiveTwist χ).unitarySatakeParameters p = {χ p * α, χ p * β} := by
    rw [primitiveTwist_unitarySatakeParameters f χ hp hpN hpM, hpair, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons]
  rw [symmPowerLogDerivCoeff_one_of_eq_pair (f.primitiveTwist χ) hp hm ht_pair,
    symmPowerLogDerivCoeff_one_of_eq_pair f hp hm hpair, mul_pow, mul_pow, ← mul_add]

/-- Good-prime twist norm invariance for `symmPowerLogDerivCoeff 1 (p ^ m)`. -/
theorem norm_primitiveTwist_symmPowerLogDerivCoeff_one_prime_pow [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) {p m : ℕ} (hp : p.Prime) (hpN : p.Coprime N)
    (hpM : p.Coprime M) (hm : 1 ≤ m) :
    ‖(f.primitiveTwist χ).symmPowerLogDerivCoeff 1 (p ^ m)‖ =
      ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ := by
  rw [primitiveTwist_symmPowerLogDerivCoeff_one_prime_pow f χ hp hpN hpM hm, norm_mul, norm_pow,
    norm_dirichletCharacter_of_coprime χ hpM, one_pow, one_mul]

private theorem level_and_coe_conj_primitiveTwist [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) :
    f.primitiveTwistLevel χ = f.conj.primitiveTwistLevel χ⁻¹ ∧
      ⇑(f.primitiveTwist χ).conj.toCuspForm = ⇑(f.conj.primitiveTwist χ⁻¹).toCuspForm := by
  let L := N * M * M
  have : NeZero L := ⟨by simp [L, NeZero.ne N, NeZero.ne M]⟩
  have hRL := primitiveTwistLevel_dvd_std f χ
  have hNL := dvd_mul_mul_left_level N M
  have hML := dvd_mul_mul_right_level N M
  refine f.conj.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist χ⁻¹
    (f.primitiveTwist χ).conj hRL hNL hML ?_ (S := ∅) fun p hp hpL _ ↦ ?_
  · ext u
    have hu := congrArg (fun φ : (ZMod L)ˣ →* ℂˣ ↦ (((φ u)⁻¹ : ℂˣ) : ℂ))
      (f.primitiveTwist_χ_comp_unitsMap χ hRL hNL hML)
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.pow_apply,
      Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom]
      at hu
    simp only [Newform.χ_conj, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MonoidHom.pow_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      MulChar.coe_toUnitHom, MulChar.inv_apply_eq_inv', hu, mul_inv_rev, inv_pow]
    ring
  · rw [(f.primitiveTwist χ).qExpansion_conj, PowerSeries.coeff_map,
      f.qExpansion_coeff_primitiveTwist χ hp (hpL.coprime_dvd_right hNL)
        (hpL.coprime_dvd_right hML),
      map_mul, conj_dirichletCharacter_apply, f.qExpansion_conj, PowerSeries.coeff_map]

/-- Conjugating `f.primitiveTwist χ` preserves level against `f.conj.primitiveTwist χ⁻¹`. -/
theorem primitiveTwistLevel_conj_eq [NeZero M] (f : Newform N k) (χ : DirichletCharacter ℂ M) :
    f.primitiveTwistLevel χ = f.conj.primitiveTwistLevel χ⁻¹ :=
  (level_and_coe_conj_primitiveTwist f χ).1

/-- Conjugating `f.primitiveTwist χ` agrees on `ℍ` with `f.conj.primitiveTwist χ⁻¹`. -/
theorem coe_conj_primitiveTwist [NeZero M] (f : Newform N k) (χ : DirichletCharacter ℂ M) :
    ⇑(f.primitiveTwist χ).conj.toCuspForm = ⇑(f.conj.primitiveTwist χ⁻¹).toCuspForm :=
  (level_and_coe_conj_primitiveTwist f χ).2

/-- When `f₀.χ = 1`, twisting by `χ⁻¹` has the same primitive-twist level as twisting by `χ`. -/
theorem primitiveTwistLevel_inv_of_χ_eq_one [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) : f₀.primitiveTwistLevel χ⁻¹ = f₀.primitiveTwistLevel χ := by
  have h := (primitiveTwistLevel_conj_eq f₀ χ).symm
  rwa [f₀.conj_eq_self_of_χ_eq_one hf₀] at h

/-- When `f₀.χ = 1`, `(f₀.primitiveTwist χ).conj` agrees on `ℍ` with `f₀.primitiveTwist χ⁻¹`. -/
theorem coe_conj_primitiveTwist_of_χ_eq_one [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) :
    ⇑(f₀.primitiveTwist χ).conj.toCuspForm = ⇑(f₀.primitiveTwist χ⁻¹).toCuspForm := by
  have h := coe_conj_primitiveTwist f₀ χ
  rwa [f₀.conj_eq_self_of_χ_eq_one hf₀] at h

/-- For `f₀.χ = 1` and `f = f₀.primitiveTwist χ`, at good primes `f.conj.symmPowerCoeff 1 p =
conj (f.symmPowerCoeff 1 p) = (χ p)⁻¹ ^ 2 * f.symmPowerCoeff 1 p`. -/
theorem primitiveTwist_conj_symmPowerCoeff_one_eq [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) :
    (f₀.primitiveTwist χ).conj.symmPowerCoeff 1 p =
        starRingEnd ℂ ((f₀.primitiveTwist χ).symmPowerCoeff 1 p) ∧
      starRingEnd ℂ ((f₀.primitiveTwist χ).symmPowerCoeff 1 p) =
        (χ p)⁻¹ ^ 2 * (f₀.primitiveTwist χ).symmPowerCoeff 1 p := by
  refine ⟨conj_symmPowerCoeff_one_eq (f₀.primitiveTwist χ) p, ?_⟩
  rw [conj_symmPowerCoeff_one_of_coprime (f₀.primitiveTwist χ) hp
      (coprime_primitiveTwistLevel f₀ χ hpN hpM),
    primitiveTwist_dirichletLift_of_coprime f₀ χ hpN hpM, f₀.dirichletLift_apply_of_coprime hpN,
    hf₀, MonoidHom.one_apply, Units.val_one, one_mul, inv_pow]

/-- **The `χ²` Conjugate-Twist Identity (`Sym¹` coefficients)**: when `f₀.χ = 1` and
`f = f₀.primitiveTwist χ`, twisting `f.conj` by `χ ^ 2` recovers `f.symmPowerCoeff 1 p`. -/
theorem primitiveTwist_conj_sq_symmPowerCoeff_one_prime [NeZero M] (f₀ : Newform N k)
    (hf₀ : f₀.χ = 1) (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) (hpM : p.Coprime M) :
    (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).symmPowerCoeff 1 p =
      (f₀.primitiveTwist χ).symmPowerCoeff 1 p := by
  have hne := dirichletCharacter_ne_zero_of_coprime χ hpM
  have hconj := primitiveTwist_conj_symmPowerCoeff_one_eq f₀ hf₀ χ hp hpN hpM
  have hsq_apply : (χ ^ 2) p = χ p ^ 2 := by rw [sq, sq, MulChar.coeToFun_mul, Pi.mul_apply]
  rw [primitiveTwist_symmPowerCoeff_one_prime (f₀.primitiveTwist χ).conj (χ ^ 2) hp
    (coprime_primitiveTwistLevel f₀ χ hpN hpM) hpM, hsq_apply, hconj.1, hconj.2]
  field_simp [hne]

/-- **The `χ²` Conjugate-Twist Identity (unitary Satake multisets)**: when `f₀.χ = 1` and
`f = f₀.primitiveTwist χ`, twisting `f.conj` by `χ ^ 2` recovers `f.unitarySatakeParameters p`. -/
theorem primitiveTwist_conj_sq_unitarySatakeParameters [NeZero M] (f₀ : Newform N k)
    (hf₀ : f₀.χ = 1) (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) (hpM : p.Coprime M) :
    (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).unitarySatakeParameters p =
      (f₀.primitiveTwist χ).unitarySatakeParameters p := by
  let f := f₀.primitiveTwist χ
  have hpR := coprime_primitiveTwistLevel f₀ χ hpN hpM
  have hne := dirichletCharacter_ne_zero_of_coprime χ hpM
  have hf_lift : f.dirichletLift p = χ p ^ 2 := by
    rw [primitiveTwist_dirichletLift_of_coprime f₀ χ hpN hpM,
      f₀.dirichletLift_apply_of_coprime hpN, hf₀, MonoidHom.one_apply, Units.val_one, one_mul]
  have hsq_apply : (χ ^ 2) p = χ p ^ 2 := by rw [sq, sq, MulChar.coeToFun_mul, Pi.mul_apply]
  rw [primitiveTwist_unitarySatakeParameters f.conj (χ ^ 2) hp hpR hpM,
    conj_unitarySatakeParameters f hp.ne_zero, map_conj_unitarySatakeParameters_of_coprime f hp hpR,
    hf_lift, hsq_apply, Multiset.map_map]
  have hid : ((χ p ^ 2 * ·) ∘ ((χ p ^ 2)⁻¹ * ·) : ℂ → ℂ) = id := by
    ext x
    dsimp
    field_simp [hne]
  rw [hid, Multiset.map_id]

private theorem level_and_coe_primitiveTwist_conj_sq_of_χ_eq_one [NeZero M] (f₀ : Newform N k)
    (hf₀ : f₀.χ = 1) (χ : DirichletCharacter ℂ M) :
    f₀.primitiveTwistLevel χ = ((f₀.primitiveTwist χ).conj).primitiveTwistLevel (χ ^ 2) ∧
      ⇑(f₀.primitiveTwist χ).toCuspForm =
        ⇑(((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).toCuspForm := by
  let L := N * M * M
  have : NeZero L := ⟨by simp [L, NeZero.ne N, NeZero.ne M]⟩
  have hRL := primitiveTwistLevel_dvd_std f₀ χ
  have hNL := dvd_mul_mul_left_level N M
  have hML := dvd_mul_mul_right_level N M
  refine ((f₀.primitiveTwist χ).conj).level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    (χ ^ 2) (f₀.primitiveTwist χ) hRL hRL hML ?_ (S := ∅) fun p hp hpL _ ↦ ?_
  · ext u
    have hu := congrArg (fun φ : (ZMod L)ˣ →* ℂˣ ↦ ((φ u : ℂˣ) : ℂ))
      (f₀.primitiveTwist_χ_comp_unitsMap χ hRL hNL hML)
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.pow_apply,
      Units.val_mul, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom] at hu
    rw [hf₀, MonoidHom.one_apply, Units.val_one, one_mul] at hu
    have hne_u : χ ((ZMod.unitsMap hML u : (ZMod M)ˣ) : ZMod M) ≠ 0 := by
      rw [← MulChar.coe_toUnitHom]
      exact Units.ne_zero _
    simp only [Newform.χ_conj, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MonoidHom.pow_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      MulChar.coe_toUnitHom, hu]
    rw [show (χ ^ 2) ((ZMod.unitsMap hML u : (ZMod M)ˣ) : ZMod M) =
      χ ((ZMod.unitsMap hML u : (ZMod M)ˣ) : ZMod M) ^ 2 by
      rw [sq, sq, MulChar.coeToFun_mul, Pi.mul_apply]]
    field_simp [hne_u]
  · have hpN := hpL.coprime_dvd_right hNL
    have hpM := hpL.coprime_dvd_right hML
    have hne := dirichletCharacter_ne_zero_of_coprime χ hpM
    have hc_ne : (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    have hconj := primitiveTwist_conj_symmPowerCoeff_one_eq f₀ hf₀ χ hp hpN hpM
    have h1 := hconj.1.trans hconj.2
    rw [(f₀.primitiveTwist χ).conj.symmPowerCoeff_one_eq_unitary,
      (f₀.primitiveTwist χ).symmPowerCoeff_one_eq_unitary] at h1
    have hcoeff_conj : (qExpansion 1 (f₀.primitiveTwist χ).conj.toCuspForm).coeff p =
        (χ p)⁻¹ ^ 2 * (qExpansion 1 (f₀.primitiveTwist χ).toCuspForm).coeff p := by
      field_simp [hc_ne] at h1 ⊢
      exact h1
    rw [hcoeff_conj, show (χ ^ 2) p = χ p ^ 2 by rw [sq, sq, MulChar.coeToFun_mul, Pi.mul_apply]]
    field_simp [hne]

/-- Global level recovery for the `χ²` conjugate-twist identity when `f₀.χ = 1`. -/
theorem primitiveTwistLevel_conj_sq_of_χ_eq_one [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) :
    ((f₀.primitiveTwist χ).conj).primitiveTwistLevel (χ ^ 2) = f₀.primitiveTwistLevel χ :=
  (level_and_coe_primitiveTwist_conj_sq_of_χ_eq_one f₀ hf₀ χ).1.symm

/-- Global cusp-form recovery on `ℍ` for the `χ²` conjugate-twist identity when `f₀.χ = 1`. -/
theorem coe_primitiveTwist_conj_sq_of_χ_eq_one [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) :
    ⇑(((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).toCuspForm =
      ⇑(f₀.primitiveTwist χ).toCuspForm :=
  (level_and_coe_primitiveTwist_conj_sq_of_χ_eq_one f₀ hf₀ χ).2.symm

end TwistedSatake

/-! ### 2. Auxiliary Rankin–Landau and Squared-Rankin Prime-Power Log-L Sequences -/

section AuxRankinSequences

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Vertically shifted prime-power `Sym¹` trace
`z_f(p, m, t) := p ^ (-(I * t * m)) * f.symmPowerLogDerivCoeff 1 (p ^ m)`. -/
noncomputable def shiftedPrimePowTerm (f : Newform N k) (t : ℝ) (p m : ℕ) : ℂ :=
  (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) * f.symmPowerLogDerivCoeff 1 (p ^ m)

private lemma norm_natCast_cpow_neg_imag_eq_one {p : ℕ} (hp : 0 < p) (x : ℝ) :
    ‖(p : ℂ) ^ (-(I * (x : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp, show (-(I * (x : ℂ))).re = 0 by simp, Real.rpow_zero]

private lemma norm_natCast_cpow_neg_imag_mul_eq_one {p : ℕ} (hp : 0 < p) (t : ℝ) (m : ℕ) :
    ‖(p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ)))‖ = 1 := by
  have hexp : (-(I * (t : ℂ) * (m : ℂ))) = -(I * ((t * (m : ℝ) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hexp]
  exact norm_natCast_cpow_neg_imag_eq_one hp (t * m)

/-- Unimodularity of the vertical shift on `shiftedPrimePowTerm`. -/
theorem norm_shiftedPrimePowTerm (f : Newform N k) (t : ℝ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ‖shiftedPrimePowTerm f t p m‖ = ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ := by
  rw [shiftedPrimePowTerm, norm_mul, norm_natCast_cpow_neg_imag_mul_eq_one hp t m, one_mul]

/-- The **4-factor Rankin–Landau prime-power log-L sequence**: `(1 + 2 * Re z_f + ‖Λ_f‖ ^ 2) / m`
at `n = p ^ m` (`1 ≤ m`) and `0` otherwise. -/
noncomputable def auxLandauLogCoeff (f : Newform N k) (t : ℝ) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    let p := n.minFac
    let m := n.factorization p
    (((1 + 2 * (shiftedPrimePowTerm f t p m).re +
      ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / (m : ℝ) : ℝ) : ℂ)
  else 0

/-- The **strict squared-Rankin `1-2-2` prime-power log-L sequence**:
`(1 + 2 * Re z_f + 2 * ‖Λ_f‖ ^ 2) / m` at `n = p ^ m` (`1 ≤ m`) and `0` otherwise. -/
noncomputable def auxSquaredRankinLogCoeff (f : Newform N k) (t : ℝ) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    let p := n.minFac
    let m := n.factorization p
    (((1 + 2 * (shiftedPrimePowTerm f t p m).re +
      2 * ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / (m : ℝ) : ℝ) : ℂ)
  else 0

/-- The **good-prime `2-4-1-2` Satake log-L sequence**: supported on prime powers `n = p ^ m`
with `p.Coprime N`, and `0` otherwise. -/
noncomputable def auxTwoFourOneTwoLogCoeff (f : Newform N k) (t : ℝ) (n : ℕ) : ℂ :=
  if IsPrimePow n ∧ n.minFac.Coprime N then
    let p := n.minFac
    let m := n.factorization p
    (((2 + 4 * (shiftedPrimePowTerm f t p m).re + ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 +
      2 * ((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) * (f.dirichletLift p) ^ m).re) /
      (m : ℝ) : ℝ) : ℂ)
  else 0

/-- At `n = 0`, `auxLandauLogCoeff` vanishes. -/
@[simp]
theorem auxLandauLogCoeff_zero (f : Newform N k) (t : ℝ) : auxLandauLogCoeff f t 0 = 0 := by
  simp [auxLandauLogCoeff, not_isPrimePow_zero]

/-- At `n = 1`, `auxLandauLogCoeff` vanishes. -/
@[simp]
theorem auxLandauLogCoeff_one (f : Newform N k) (t : ℝ) : auxLandauLogCoeff f t 1 = 0 := by
  simp [auxLandauLogCoeff, not_isPrimePow_one]

/-- Off prime powers, `auxLandauLogCoeff` vanishes. -/
theorem auxLandauLogCoeff_eq_zero_of_not_isPrimePow (f : Newform N k) (t : ℝ) {n : ℕ}
    (hn : ¬ IsPrimePow n) : auxLandauLogCoeff f t n = 0 := by
  simp [auxLandauLogCoeff, hn]

/-- Evaluation of `auxLandauLogCoeff` at `p ^ m` (`p.Prime`, `1 ≤ m`). -/
theorem auxLandauLogCoeff_prime_pow (f : Newform N k) (t : ℝ) {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) :
    auxLandauLogCoeff f t (p ^ m) =
      (((1 + 2 * ((p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) *
        f.symmPowerLogDerivCoeff 1 (p ^ m)).re +
        ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / (m : ℝ) : ℝ) : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  simp [auxLandauLogCoeff, hp.isPrimePow.pow hm0, hp.pow_minFac hm0, hp.factorization_pow,
    shiftedPrimePowTerm]

private lemma norm_one_add_sq_eq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, zero_add]
  ring

/-- Unconditional square identity `(auxLandauLogCoeff f t (p ^ m)).re = ‖1 + z_f‖ ^ 2 / m`. -/
theorem re_auxLandauLogCoeff_prime_pow (f : Newform N k) (t : ℝ) {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) :
    (auxLandauLogCoeff f t (p ^ m)).re = ‖1 + shiftedPrimePowTerm f t p m‖ ^ 2 / (m : ℝ) := by
  rw [auxLandauLogCoeff_prime_pow f t hp hm, ofReal_re, ← shiftedPrimePowTerm,
    ← norm_shiftedPrimePowTerm f t hp.pos m, norm_one_add_sq_eq]

/-- Unconditional nonnegativity `0 ≤ auxLandauLogCoeff f t n` for all `n : ℕ`. -/
theorem auxLandauLogCoeff_nonneg (f : Newform N k) (t : ℝ) (n : ℕ) :
    0 ≤ auxLandauLogCoeff f t n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hre := re_auxLandauLogCoeff_prime_pow f t hp hm
    rw [auxLandauLogCoeff_prime_pow f t hp hm] at hre ⊢
    rw [ofReal_re] at hre
    rw [Complex.zero_le_real, hre]
    positivity
  · rw [auxLandauLogCoeff_eq_zero_of_not_isPrimePow f t hn]

/-- At `n = 0`, `auxSquaredRankinLogCoeff` vanishes. -/
@[simp]
theorem auxSquaredRankinLogCoeff_zero (f : Newform N k) (t : ℝ) :
    auxSquaredRankinLogCoeff f t 0 = 0 := by
  simp [auxSquaredRankinLogCoeff, not_isPrimePow_zero]

/-- At `n = 1`, `auxSquaredRankinLogCoeff` vanishes. -/
@[simp]
theorem auxSquaredRankinLogCoeff_one (f : Newform N k) (t : ℝ) :
    auxSquaredRankinLogCoeff f t 1 = 0 := by
  simp [auxSquaredRankinLogCoeff, not_isPrimePow_one]

/-- Off prime powers, `auxSquaredRankinLogCoeff` vanishes. -/
theorem auxSquaredRankinLogCoeff_eq_zero_of_not_isPrimePow (f : Newform N k) (t : ℝ) {n : ℕ}
    (hn : ¬ IsPrimePow n) : auxSquaredRankinLogCoeff f t n = 0 := by
  simp [auxSquaredRankinLogCoeff, hn]

/-- Evaluation of `auxSquaredRankinLogCoeff` at `p ^ m` (`p.Prime`, `1 ≤ m`). -/
theorem auxSquaredRankinLogCoeff_prime_pow (f : Newform N k) (t : ℝ) {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) :
    auxSquaredRankinLogCoeff f t (p ^ m) =
      (((1 + 2 * ((p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) *
        f.symmPowerLogDerivCoeff 1 (p ^ m)).re +
        2 * ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / (m : ℝ) : ℝ) : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  simp [auxSquaredRankinLogCoeff, hp.isPrimePow.pow hm0, hp.pow_minFac hm0,
    hp.factorization_pow, shiftedPrimePowTerm]

private lemma complete_sq_one_two_two (z : ℂ) :
    1 + 2 * z.re + 2 * ‖z‖ ^ 2 = 1 / 2 + 2 * ‖z + 1 / 2‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, add_im, inv_im, im_ofNat, neg_zero,
    zero_div, add_zero]
  ring

/-- Completing-the-square identity for `auxSquaredRankinLogCoeff` at `p ^ m`. -/
theorem re_auxSquaredRankinLogCoeff_prime_pow_eq_sq (f : Newform N k) (t : ℝ) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    (auxSquaredRankinLogCoeff f t (p ^ m)).re =
      (1 / 2 + 2 * ‖shiftedPrimePowTerm f t p m + 1 / 2‖ ^ 2) / (m : ℝ) := by
  rw [auxSquaredRankinLogCoeff_prime_pow f t hp hm, ofReal_re, ← shiftedPrimePowTerm,
    ← norm_shiftedPrimePowTerm f t hp.pos m, complete_sq_one_two_two]

/-- Strict prime-power floor `1 / (2 * m) ≤ (auxSquaredRankinLogCoeff f t (p ^ m)).re`. -/
theorem one_div_two_mul_le_re_auxSquaredRankinLogCoeff_prime_pow (f : Newform N k) (t : ℝ)
    {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    1 / (2 * (m : ℝ)) ≤ (auxSquaredRankinLogCoeff f t (p ^ m)).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [re_auxSquaredRankinLogCoeff_prime_pow_eq_sq f t hp hm,
    show (1 : ℝ) / (2 * (m : ℝ)) = (1 / 2) / (m : ℝ) by ring]
  exact div_le_div_of_nonneg_right
    (by linarith [sq_nonneg ‖shiftedPrimePowTerm f t p m + 1 / 2‖]) hm_pos.le

/-- At every prime `p`, `1 / 2 ≤ (auxSquaredRankinLogCoeff f t p).re` unconditionally. -/
theorem one_half_le_re_auxSquaredRankinLogCoeff_prime (f : Newform N k) (t : ℝ) {p : ℕ}
    (hp : p.Prime) : 1 / 2 ≤ (auxSquaredRankinLogCoeff f t p).re := by
  simpa using one_div_two_mul_le_re_auxSquaredRankinLogCoeff_prime_pow f t hp (le_refl 1)

/-- At every prime `p`, `0 < auxSquaredRankinLogCoeff f t p` strictly in `ComplexOrder`. -/
theorem auxSquaredRankinLogCoeff_pos_of_prime (f : Newform N k) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    0 < auxSquaredRankinLogCoeff f t p := by
  have h12 := one_half_le_re_auxSquaredRankinLogCoeff_prime f t hp
  rw [ ← pow_one p, auxSquaredRankinLogCoeff_prime_pow f t hp (le_refl 1)] at h12 ⊢
  rw [ofReal_re] at h12
  exact Complex.zero_lt_real.mpr (by linarith)

/-- Unconditional global nonnegativity `0 ≤ auxSquaredRankinLogCoeff f t n` for all `n : ℕ`. -/
theorem auxSquaredRankinLogCoeff_nonneg (f : Newform N k) (t : ℝ) (n : ℕ) :
    0 ≤ auxSquaredRankinLogCoeff f t n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hlow := one_div_two_mul_le_re_auxSquaredRankinLogCoeff_prime_pow f t hp hm
    have hm_pos : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
    rw [auxSquaredRankinLogCoeff_prime_pow f t hp hm] at hlow ⊢
    rw [ofReal_re] at hlow
    exact Complex.zero_le_real.mpr (hm_pos.trans hlow)
  · rw [auxSquaredRankinLogCoeff_eq_zero_of_not_isPrimePow f t hn]

/-- Pointwise dominance `auxLandauLogCoeff f t n ≤ auxSquaredRankinLogCoeff f t n`. -/
theorem auxLandauLogCoeff_le_auxSquaredRankinLogCoeff (f : Newform N k) (t : ℝ) (n : ℕ) :
    auxLandauLogCoeff f t n ≤ auxSquaredRankinLogCoeff f t n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [auxLandauLogCoeff_prime_pow f t hp hm, auxSquaredRankinLogCoeff_prime_pow f t hp hm,
      Complex.real_le_real]
    gcongr
    linarith [sq_nonneg ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖]
  · rw [auxLandauLogCoeff_eq_zero_of_not_isPrimePow f t hn,
      auxSquaredRankinLogCoeff_eq_zero_of_not_isPrimePow f t hn]

/-! ### 3. Unconditional Satake Square Identity for the Good-Prime `2-4-1-2` Sequence -/

/-- Unit-symmetric quadratic norm identity: for `‖v‖ = 1` and `v * conj z = z`,
`‖1 + z + v‖ ^ 2 = 2 + 4 * z.re + ‖z‖ ^ 2 + 2 * v.re`. -/
theorem norm_sq_one_add_of_unit_symm {z v : ℂ} (hv : ‖v‖ = 1) (hvz : v * starRingEnd ℂ z = z) :
    ‖1 + z + v‖ ^ 2 = 2 + 4 * z.re + ‖z‖ ^ 2 + 2 * v.re := by
  have hvv : v * starRingEnd ℂ v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, one_pow, Complex.ofReal_one]
  have hzv : z * starRingEnd ℂ v = starRingEnd ℂ z := by
    simpa only [map_mul, Complex.conj_conj, mul_comm] using congrArg (starRingEnd ℂ) hvz
  have hnorm1 : (‖1 + z + v‖ : ℂ) ^ 2 = (1 + z + v) * starRingEnd ℂ (1 + z + v) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hnormz : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hrez : 2 * (z + starRingEnd ℂ z) = 4 * (z.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have hrev : v + starRingEnd ℂ v = 2 * (v.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  apply Complex.ofReal_inj.mp
  push_cast
  rw [hnorm1, map_add, map_add, map_one]
  linear_combination hvv + hvz + hzv - hnormz + hrez + hrev

/-- At `n = 0`, `auxTwoFourOneTwoLogCoeff` vanishes. -/
@[simp]
theorem auxTwoFourOneTwoLogCoeff_zero (f : Newform N k) (t : ℝ) :
    auxTwoFourOneTwoLogCoeff f t 0 = 0 := by
  simp [auxTwoFourOneTwoLogCoeff, not_isPrimePow_zero]

/-- At `n = 1`, `auxTwoFourOneTwoLogCoeff` vanishes. -/
@[simp]
theorem auxTwoFourOneTwoLogCoeff_one (f : Newform N k) (t : ℝ) :
    auxTwoFourOneTwoLogCoeff f t 1 = 0 := by
  simp [auxTwoFourOneTwoLogCoeff, not_isPrimePow_one]

/-- Off prime powers, `auxTwoFourOneTwoLogCoeff` vanishes. -/
theorem auxTwoFourOneTwoLogCoeff_eq_zero_of_not_isPrimePow (f : Newform N k) (t : ℝ) {n : ℕ}
    (hn : ¬ IsPrimePow n) : auxTwoFourOneTwoLogCoeff f t n = 0 := by
  simp [auxTwoFourOneTwoLogCoeff, hn]

/-- At bad prime powers (`¬ p.Coprime N`), `auxTwoFourOneTwoLogCoeff` vanishes. -/
theorem auxTwoFourOneTwoLogCoeff_prime_pow_of_not_coprime (f : Newform N k) (t : ℝ) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hpN : ¬ p.Coprime N) :
    auxTwoFourOneTwoLogCoeff f t (p ^ m) = 0 := by
  have hm0 : m ≠ 0 := by omega
  simp [auxTwoFourOneTwoLogCoeff, hp.isPrimePow.pow hm0, hp.pow_minFac hm0, hpN]

/-- Evaluation of `auxTwoFourOneTwoLogCoeff` at a good prime power `p ^ m`. -/
theorem auxTwoFourOneTwoLogCoeff_prime_pow_of_coprime (f : Newform N k) (t : ℝ) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hpN : p.Coprime N) :
    auxTwoFourOneTwoLogCoeff f t (p ^ m) =
      (((2 + 4 * (shiftedPrimePowTerm f t p m).re + ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 +
        2 * ((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) * (f.dirichletLift p) ^ m).re) /
        (m : ℝ) : ℝ) : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  simp [auxTwoFourOneTwoLogCoeff, hp.isPrimePow.pow hm0, hp.pow_minFac hm0,
    hp.factorization_pow, hpN]

private lemma natCast_cpow_neg_I_mul_pow {p : ℕ} (hp : p ≠ 0) (t : ℝ) (m : ℕ) :
    ((p : ℂ) ^ (-I * (t : ℂ))) ^ m = (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma natCast_cpow_neg_I_mul_sq {p : ℕ} (hp : p ≠ 0) (t : ℝ) (m : ℕ) :
    ((p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ)))) ^ 2 = (p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Unconditional Satake factorization of `auxTwoFourOneTwoLogCoeff` (without Deligne)**. -/
theorem re_auxTwoFourOneTwoLogCoeff_prime_pow_of_eq_pair (f : Newform N k) (t : ℝ) {p m : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N) (hm : 1 ≤ m) {α β : ℂ}
    (hpair : f.unitarySatakeParameters p = {α, β}) :
    (auxTwoFourOneTwoLogCoeff f t (p ^ m)).re =
      ‖(1 + ((p : ℂ) ^ (-I * (t : ℂ)) * α) ^ m) *
        (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * β) ^ m)‖ ^ 2 / (m : ℝ) := by
  let Q : ℂ := (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ)))
  let z : ℂ := shiftedPrimePowTerm f t p m
  let v : ℂ := (p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) * (f.dirichletLift p) ^ m
  have hQ2 : Q ^ 2 = (p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) :=
    natCast_cpow_neg_I_mul_sq hp.ne_zero t m
  have hQ_norm : ‖Q‖ = 1 := norm_natCast_cpow_neg_imag_mul_eq_one hp.pos t m
  have hQ_ne : Q ≠ 0 := norm_ne_zero_iff.mp (hQ_norm.trans_ne one_ne_zero)
  have hu_ne := dirichletCharacter_ne_zero_of_coprime f.dirichletLift hpN
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    rw [← hQ2, norm_mul, norm_pow, norm_pow, hQ_norm, norm_dirichletLift_of_coprime f hpN,
      one_pow, one_pow, mul_one]
  have hvz : v * starRingEnd ℂ z = z := by
    dsimp [v, z]
    rw [shiftedPrimePowTerm, ← hQ2, map_mul, (Complex.inv_eq_conj hQ_norm).symm,
      conj_symmPowerLogDerivCoeff_one_prime_pow f hp hpN m, inv_pow]
    change (Q ^ 2 * (f.dirichletLift p) ^ m) *
      (Q⁻¹ * (((f.dirichletLift p) ^ m)⁻¹ * f.symmPowerLogDerivCoeff 1 (p ^ m))) =
      Q * f.symmPowerLogDerivCoeff 1 (p ^ m)
    field_simp [hQ_ne, hu_ne]
  have hfac : (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * α) ^ m) *
      (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * β) ^ m) = 1 + z + v := by
    rw [mul_pow, mul_pow, show ((p : ℂ) ^ (-I * (t : ℂ))) ^ m = Q from
      natCast_cpow_neg_I_mul_pow hp.ne_zero t m,
      show (1 + Q * α ^ m) * (1 + Q * β ^ m) = 1 + Q * (α ^ m + β ^ m) + Q ^ 2 * (α * β) ^ m by
        ring,
      (symmPowerLogDerivCoeff_one_of_eq_pair f hp hm hpair).symm,
      ((f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair).2, hQ2]
    rfl
  rw [auxTwoFourOneTwoLogCoeff_prime_pow_of_coprime f t hp hm hpN, ofReal_re, hfac,
    norm_sq_one_add_of_unit_symm hv_norm hvz, norm_shiftedPrimePowTerm f t hp.pos m]

/-- Unconditional global nonnegativity `0 ≤ auxTwoFourOneTwoLogCoeff f t n` for all `n : ℕ`. -/
theorem auxTwoFourOneTwoLogCoeff_nonneg (f : Newform N k) (t : ℝ) (n : ℕ) :
    0 ≤ auxTwoFourOneTwoLogCoeff f t n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    by_cases hpN : p.Coprime N
    · obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
      have hre := re_auxTwoFourOneTwoLogCoeff_prime_pow_of_eq_pair f t hp hpN hm hpair
      rw [auxTwoFourOneTwoLogCoeff_prime_pow_of_coprime f t hp hm hpN] at hre ⊢
      rw [ofReal_re] at hre
      rw [Complex.zero_le_real, hre]
      positivity
    · rw [auxTwoFourOneTwoLogCoeff_prime_pow_of_not_coprime f t hp hm hpN]
  · rw [auxTwoFourOneTwoLogCoeff_eq_zero_of_not_isPrimePow f t hn]

end AuxRankinSequences

/-! ### 4. Deligne-Regime Summability and Real-Axis `LSeries` Decompositions on `1 < s.re` -/

section DeligneSummability

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Prime-power logarithmic Dirichlet coefficient sequence of `ζ(s)` (`1 / m` at `p ^ m`). -/
noncomputable def zetaLogCoeff (n : ℕ) : ℂ :=
  if IsPrimePow n then (((1 / (n.factorization n.minFac : ℝ)) : ℝ) : ℂ) else 0

/-- Prime-power logarithmic Dirichlet coefficient sequence of `L(s, Sym¹ f)`. -/
noncomputable def symmOneLogCoeff (f : Newform N k) (n : ℕ) : ℂ :=
  if IsPrimePow n then f.symmPowerLogDerivCoeff 1 n / (n.factorization n.minFac : ℂ) else 0

/-- Prime-power Rankin norm-square logarithmic Dirichlet coefficient sequence. -/
noncomputable def rankinNormSqLogCoeff (f : Newform N k) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    (((‖f.symmPowerLogDerivCoeff 1 n‖ ^ 2 / (n.factorization n.minFac : ℝ)) : ℝ) : ℂ)
  else 0

private lemma LSeriesSummable_of_norm_le_const {a : ℕ → ℂ} {C : ℝ} (ha : ∀ n : ℕ, ‖a n‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a s := by
  have hzeta := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).norm.mul_left C
  refine .of_norm (hzeta.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right (fun h ↦ (hn h).elim),
      ite_eq_right (fun h ↦ (hn h).elim)]
    simp only [ArithmeticFunction.zeta_apply, hn, ↓reduceIte, Nat.cast_one, norm_one]
    rw [mul_one_div]
    gcongr
    exact ha n

/-- Under `HasDeligneGoodPrimeBound`, `‖f.symmPowerLogDerivCoeff 1 n‖ ≤ 2` for all `n : ℕ`. -/
theorem norm_symmPowerLogDerivCoeff_one_le_two (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (n : ℕ) :
    ‖f.symmPowerLogDerivCoeff 1 n‖ ≤ 2 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    have hα : ‖α‖ ≤ 1 := f.norm_mem_unitarySatakeParameters_le_one hD hp
      (hpair ▸ Multiset.mem_cons_self α {β})
    have hβ : ‖β‖ ≤ 1 := f.norm_mem_unitarySatakeParameters_le_one hD hp
      (hpair ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self β))
    have hαm := (norm_pow_le α m).trans (pow_le_one₀ (norm_nonneg α) hα)
    have hβm := (norm_pow_le β m).trans (pow_le_one₀ (norm_nonneg β) hβ)
    rw [symmPowerLogDerivCoeff_one_of_eq_pair f hp hm hpair]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [f.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow 1 hn, norm_zero]
    norm_num

/-- Under `HasDeligneGoodPrimeBound`, `‖auxLandauLogCoeff f t n‖ ≤ 9` for all `n : ℕ`. -/
theorem norm_auxLandauLogCoeff_le (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) (n : ℕ) :
    ‖auxLandauLogCoeff f t n‖ ≤ 9 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1z : ‖1 + shiftedPrimePowTerm f t p m‖ ≤ 3 := by
      have htri := norm_add_le (1 : ℂ) (shiftedPrimePowTerm f t p m)
      rw [norm_one, norm_shiftedPrimePowTerm f t hp.pos m] at htri
      linarith [norm_symmPowerLogDerivCoeff_one_le_two f hD (p ^ m)]
    have hre := re_auxLandauLogCoeff_prime_pow f t hp hm
    rw [Complex.eq_coe_norm_of_nonneg (auxLandauLogCoeff_nonneg f t (p ^ m)), ofReal_re] at hre
    rw [hre]
    exact (div_le_self (by positivity) hm1).trans
      (by nlinarith [norm_nonneg (1 + shiftedPrimePowTerm f t p m)])
  · rw [auxLandauLogCoeff_eq_zero_of_not_isPrimePow f t hn, norm_zero]
    norm_num

/-- Under `HasDeligneGoodPrimeBound`, `‖auxSquaredRankinLogCoeff f t n‖ ≤ 13` for all `n : ℕ`. -/
theorem norm_auxSquaredRankinLogCoeff_le (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) (n : ℕ) :
    ‖auxSquaredRankinLogCoeff f t n‖ ≤ 13 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hΛ := norm_symmPowerLogDerivCoeff_one_le_two f hD (p ^ m)
    have hre_z : ((p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) *
        f.symmPowerLogDerivCoeff 1 (p ^ m)).re ≤ 2 :=
      (Complex.re_le_norm _).trans ((norm_shiftedPrimePowTerm f t hp.pos m).trans_le hΛ)
    have hnn := auxSquaredRankinLogCoeff_nonneg f t (p ^ m)
    rw [auxSquaredRankinLogCoeff_prime_pow f t hp hm] at hnn ⊢
    rw [Complex.zero_le_real] at hnn
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact (div_le_div_of_nonneg_right (b := 13)
      (by nlinarith [norm_nonneg (f.symmPowerLogDerivCoeff 1 (p ^ m))]) (by positivity)).trans
      (div_le_self (by norm_num) hm1)
  · rw [auxSquaredRankinLogCoeff_eq_zero_of_not_isPrimePow f t hn, norm_zero]
    norm_num

/-- Under `HasDeligneGoodPrimeBound`, `‖auxTwoFourOneTwoLogCoeff f t n‖ ≤ 16` for all `n : ℕ`. -/
theorem norm_auxTwoFourOneTwoLogCoeff_le (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) (n : ℕ) :
    ‖auxTwoFourOneTwoLogCoeff f t n‖ ≤ 16 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    by_cases hpN : p.Coprime N
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
      have hq : ‖(p : ℂ) ^ (-I * (t : ℂ))‖ = 1 := by
        rw [show (-I * (t : ℂ)) = -(I * (t : ℂ)) by ring]
        exact norm_natCast_cpow_neg_imag_eq_one hp.pos t
      have hfac_le (γ : ℂ) (hγ : ‖γ‖ ≤ 1) : ‖1 + ((p : ℂ) ^ (-I * (t : ℂ)) * γ) ^ m‖ ≤ 2 := by
        have htri := (norm_add_le (1 : ℂ) (((p : ℂ) ^ (-I * (t : ℂ)) * γ) ^ m)).trans
          (add_le_add_right (norm_pow_le _ _) _)
        rw [norm_one, norm_mul, hq, one_mul] at htri
        linarith [pow_le_one₀ (n := m) (norm_nonneg γ) hγ]
      have hf1 := hfac_le α (f.norm_mem_unitarySatakeParameters_le_one hD hp
        (hpair ▸ Multiset.mem_cons_self α {β}))
      have hf2 := hfac_le β (f.norm_mem_unitarySatakeParameters_le_one hD hp
        (hpair ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self β)))
      have hprod4 : ‖(1 + ((p : ℂ) ^ (-I * (t : ℂ)) * α) ^ m) *
          (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * β) ^ m)‖ ≤ 4 := by
        rw [norm_mul]
        nlinarith [norm_nonneg (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * α) ^ m),
          norm_nonneg (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * β) ^ m)]
      have hre := re_auxTwoFourOneTwoLogCoeff_prime_pow_of_eq_pair f t hp hpN hm hpair
      rw [Complex.eq_coe_norm_of_nonneg (auxTwoFourOneTwoLogCoeff_nonneg f t (p ^ m)),
        ofReal_re] at hre
      rw [hre]
      exact (div_le_self (by positivity) hm1).trans (by
        nlinarith [norm_nonneg ((1 + ((p : ℂ) ^ (-I * (t : ℂ)) * α) ^ m) *
          (1 + ((p : ℂ) ^ (-I * (t : ℂ)) * β) ^ m))])
    · rw [auxTwoFourOneTwoLogCoeff_prime_pow_of_not_coprime f t hp hm hpN, norm_zero]
      norm_num
  · rw [auxTwoFourOneTwoLogCoeff_eq_zero_of_not_isPrimePow f t hn, norm_zero]
    norm_num

/-- Under `HasDeligneGoodPrimeBound`, `auxLandauLogCoeff f t` is `LSeriesSummable` on `1 < s.re`. -/
theorem LSeriesSummable_auxLandauLogCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (auxLandauLogCoeff f t) s :=
  LSeriesSummable_of_norm_le_const (norm_auxLandauLogCoeff_le f hD t) hs

/-- Under `HasDeligneGoodPrimeBound`, `auxSquaredRankinLogCoeff f t` is `LSeriesSummable` on
`1 < s.re`. -/
theorem LSeriesSummable_auxSquaredRankinLogCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (auxSquaredRankinLogCoeff f t) s :=
  LSeriesSummable_of_norm_le_const (norm_auxSquaredRankinLogCoeff_le f hD t) hs

/-- Under `HasDeligneGoodPrimeBound`, `auxTwoFourOneTwoLogCoeff f t` is `LSeriesSummable` on
`1 < s.re`. -/
theorem LSeriesSummable_auxTwoFourOneTwoLogCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (auxTwoFourOneTwoLogCoeff f t) s :=
  LSeriesSummable_of_norm_le_const (norm_auxTwoFourOneTwoLogCoeff_le f hD t) hs

/-- `zetaLogCoeff` is unconditionally `LSeriesSummable` on `1 < s.re`. -/
theorem LSeriesSummable_zetaLogCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable zetaLogCoeff s := by
  refine LSeriesSummable_of_norm_le_const (C := 1) (fun n ↦ ?_) hs
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simp only [zetaLogCoeff, hn, ↓reduceIte, hp.pow_minFac hm0, hp.factorization_pow,
      Finsupp.single_eq_same, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hm1 (by positivity)
  · simp [zetaLogCoeff, hn]

/-- Under `HasDeligneGoodPrimeBound`, `symmOneLogCoeff f` is `LSeriesSummable` on `1 < s.re`. -/
theorem LSeriesSummable_symmOneLogCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (symmOneLogCoeff f) s := by
  refine LSeriesSummable_of_norm_le_const (C := 2) (fun n ↦ ?_) hs
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simp only [symmOneLogCoeff, hn, ↓reduceIte, hp.pow_minFac hm0, hp.factorization_pow,
      Finsupp.single_eq_same, norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hm1).trans
      (norm_symmPowerLogDerivCoeff_one_le_two f hD (p ^ m))
  · simp [symmOneLogCoeff, hn]

/-- Under `HasDeligneGoodPrimeBound`, `rankinNormSqLogCoeff f` is `LSeriesSummable` on
`1 < s.re`. -/
theorem LSeriesSummable_rankinNormSqLogCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (rankinNormSqLogCoeff f) s := by
  refine LSeriesSummable_of_norm_le_const (C := 4) (fun n ↦ ?_) hs
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hΛ := norm_symmPowerLogDerivCoeff_one_le_two f hD (p ^ m)
    simp only [rankinNormSqLogCoeff, hn, ↓reduceIte, hp.pow_minFac hm0, hp.factorization_pow,
      Finsupp.single_eq_same, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hm1).trans
      (by nlinarith [norm_nonneg (f.symmPowerLogDerivCoeff 1 (p ^ m))])
  · simp [rankinNormSqLogCoeff, hn]

/-- Differentiating `LSeries (symmOneLogCoeff f)` on `1 < s.re` yields
`logDeriv (LSeries (f.symmPowerCoeff 1)) s`. -/
theorem deriv_LSeries_symmOneLogCoeff_eq_logDeriv (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) {s : ℂ} (hs : 1 < s.re) :
    deriv (LSeries (symmOneLogCoeff f)) s = logDeriv (LSeries (f.symmPowerCoeff 1)) s := by
  have habsc : LSeries.abscissaOfAbsConv (symmOneLogCoeff f) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_symmOneLogCoeff f hD (by simpa using hy)
  have hlog : LSeries (LSeries.logMul (symmOneLogCoeff f)) s =
      LSeries (fun n ↦ f.symmPowerLogDerivCoeff 1 n * ArithmeticFunction.vonMangoldt n) s := by
    refine LSeries_congr (fun {n} _ ↦ ?_) s
    by_cases hn : IsPrimePow n
    · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      have hm0 : m ≠ 0 := by omega
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      rw [LSeries.logMul, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      simp only [symmOneLogCoeff, hn, ↓reduceIte, hp.pow_minFac hm0, hp.factorization_pow,
        Finsupp.single_eq_same, ArithmeticFunction.vonMangoldt_apply_pow hm0,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      field_simp [hmC]
    · simp [LSeries.logMul, symmOneLogCoeff, hn,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  rw [LSeries_deriv (habsc.trans_lt (by exact_mod_cast hs)), hlog,
    ← f.neg_logDeriv_LSeries_symmPowerCoeff_eq hD 1 hs, neg_neg]

/-- Real-axis nonnegativity `0 ≤ LSeries (auxLandauLogCoeff f t) σ` for every `σ : ℝ`. -/
theorem LSeries_auxLandauLogCoeff_nonneg (f : Newform N k) (t σ : ℝ) :
    0 ≤ LSeries (auxLandauLogCoeff f t) (σ : ℂ) := by
  rw [TauCeti.LSeries.LSeries_eq_ofReal_tsum_norm_of_nonneg (auxLandauLogCoeff_nonneg f t) σ]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- Real-axis nonnegativity `0 ≤ LSeries (auxSquaredRankinLogCoeff f t) σ` for every `σ : ℝ`. -/
theorem LSeries_auxSquaredRankinLogCoeff_nonneg (f : Newform N k) (t σ : ℝ) :
    0 ≤ LSeries (auxSquaredRankinLogCoeff f t) (σ : ℂ) := by
  rw [TauCeti.LSeries.LSeries_eq_ofReal_tsum_norm_of_nonneg
    (auxSquaredRankinLogCoeff_nonneg f t) σ]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- Under `HasDeligneGoodPrimeBound`, `0 < LSeries (auxSquaredRankinLogCoeff f t) σ` on `1 < σ`. -/
theorem LSeries_auxSquaredRankinLogCoeff_pos (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    0 < LSeries (auxSquaredRankinLogCoeff f t) (σ : ℂ) :=
  TauCeti.LSeries.positive_of_exists_pos_of_summable (auxSquaredRankinLogCoeff_nonneg f t)
    ⟨2, two_ne_zero, auxSquaredRankinLogCoeff_pos_of_prime f t Nat.prime_two⟩
    (LSeriesSummable_auxSquaredRankinLogCoeff f hD t (by simpa using hσ))

/-- Real-axis nonnegativity `0 ≤ LSeries (auxTwoFourOneTwoLogCoeff f t) σ` for every `σ : ℝ`. -/
theorem LSeries_auxTwoFourOneTwoLogCoeff_nonneg (f : Newform N k) (t σ : ℝ) :
    0 ≤ LSeries (auxTwoFourOneTwoLogCoeff f t) (σ : ℂ) := by
  rw [TauCeti.LSeries.LSeries_eq_ofReal_tsum_norm_of_nonneg
    (auxTwoFourOneTwoLogCoeff_nonneg f t) σ]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun _ ↦ norm_nonneg _)

private lemma hasDeligneGoodPrimeBound_conj (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) :
    ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.conj.toCuspForm).coeff n) k := by
  rw [ModularForm.hasDeligneGoodPrimeBound_iff]
  intro p hp hpN
  rw [f.qExpansion_conj, PowerSeries.coeff_map, norm_conj]
  exact (ModularForm.hasDeligneGoodPrimeBound_iff _ _ _).mp hD p hp hpN

private lemma natCast_pow_cpow_add {p m : ℕ} (hp : p ≠ 0) (z w : ℂ) :
    ((p ^ m : ℕ) : ℂ) ^ (z + w) = ((p ^ m : ℕ) : ℂ) ^ z * (p : ℂ) ^ (w * (m : ℂ)) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpmC : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp)
  rw [Complex.cpow_add _ _ hpmC]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hpmC, Complex.cpow_def_of_ne_zero hpC, ← Complex.natCast_log,
    ← Complex.natCast_log, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

private lemma term_symmOneLogCoeff_shift_add_conj (f : Newform N k) (t σ : ℝ) (n : ℕ) :
    LSeries.term (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ)) n +
        LSeries.term (symmOneLogCoeff f.conj) ((σ : ℂ) - I * (t : ℂ)) n =
      if IsPrimePow n then
        (((2 * (shiftedPrimePowTerm f t n.minFac (n.factorization n.minFac)).re /
          (n.factorization n.minFac : ℝ)) : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)
      else 0 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    have hcpow_pos := natCast_pow_cpow_add (m := m) hp.ne_zero (σ : ℂ) (I * (t : ℂ))
    have hcpow_neg : ((p ^ m : ℕ) : ℂ) ^ ((σ : ℂ) - I * (t : ℂ)) =
        ((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) * (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) := by
      rw [sub_eq_add_neg, natCast_pow_cpow_add hp.ne_zero, neg_mul]
    have hconj_z : starRingEnd ℂ (shiftedPrimePowTerm f t p m) =
        ((p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))))⁻¹ * f.conj.symmPowerLogDerivCoeff 1 (p ^ m) := by
      rw [shiftedPrimePowTerm, map_mul,
        ← Complex.inv_eq_conj (norm_natCast_cpow_neg_imag_mul_eq_one hp.pos t m),
        conj_symmPowerLogDerivCoeff_one]
    simp only [LSeries.term_of_ne_zero (pow_ne_zero m hp.ne_zero), symmOneLogCoeff, hn, ↓reduceIte,
      hp.pow_minFac hm0, hp.factorization_pow, Finsupp.single_eq_same, hcpow_pos, hcpow_neg]
    have hterm1 : (f.symmPowerLogDerivCoeff 1 (p ^ m) / (m : ℂ)) /
        (((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) * (p : ℂ) ^ (I * (t : ℂ) * (m : ℂ))) =
        (shiftedPrimePowTerm f t p m / (m : ℂ)) / ((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv _ ((p : ℂ) ^ (I * (t : ℂ) * (m : ℂ))),
        ← Complex.cpow_neg, shiftedPrimePowTerm]
      ring
    have hterm2 : (f.conj.symmPowerLogDerivCoeff 1 (p ^ m) / (m : ℂ)) /
        (((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) * (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ)))) =
        (starRingEnd ℂ (shiftedPrimePowTerm f t p m) / (m : ℂ)) / ((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv _ ((p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ)))), hconj_z]
      ring
    rw [hterm1, hterm2, ← add_div, ← add_div, Complex.add_conj]
    push_cast
    rfl
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [not_isPrimePow_zero]
    · simp [LSeries.term_of_ne_zero hn0, symmOneLogCoeff, hn]

/-- **Real-axis `LSeries` decomposition of `auxLandauLogCoeff`** on `1 < σ`. -/
theorem LSeries_auxLandauLogCoeff_eq (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    LSeries (auxLandauLogCoeff f t) (σ : ℂ) =
      LSeries zetaLogCoeff (σ : ℂ) + LSeries (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ)) +
        LSeries (symmOneLogCoeff f.conj) ((σ : ℂ) - I * (t : ℂ)) +
        LSeries (rankinNormSqLogCoeff f) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hS_zeta : Summable (LSeries.term zetaLogCoeff (σ : ℂ)) := LSeriesSummable_zetaLogCoeff hs0
  have hS_f : Summable (LSeries.term (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))) :=
    LSeriesSummable_symmOneLogCoeff f hD (by simpa using hσ)
  have hS_fc : Summable (LSeries.term (symmOneLogCoeff f.conj) ((σ : ℂ) - I * (t : ℂ))) :=
    LSeriesSummable_symmOneLogCoeff f.conj (hasDeligneGoodPrimeBound_conj f hD) (by simpa using hσ)
  have hS_r : Summable (LSeries.term (rankinNormSqLogCoeff f) (σ : ℂ)) :=
    LSeriesSummable_rankinNormSqLogCoeff f hD hs0
  rw [LSeries, LSeries, LSeries, LSeries, LSeries, ← hS_zeta.tsum_add hS_f,
    ← (hS_zeta.add hS_f).tsum_add hS_fc, ← ((hS_zeta.add hS_f).add hS_fc).tsum_add hS_r]
  refine tsum_congr fun n ↦ ?_
  have hmid := term_symmOneLogCoeff_shift_add_conj f t σ n
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    rw [add_assoc (LSeries.term zetaLogCoeff (σ : ℂ) (p ^ m)), hmid]
    simp only [LSeries.term_of_ne_zero (pow_ne_zero m hp.ne_zero),
      auxLandauLogCoeff_prime_pow f t hp hm, zetaLogCoeff, rankinNormSqLogCoeff, hn, ↓reduceIte,
      hp.pow_minFac hm0, hp.factorization_pow, Finsupp.single_eq_same, shiftedPrimePowTerm]
    push_cast
    ring
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [add_assoc (LSeries.term zetaLogCoeff (σ : ℂ) n), hmid]
      simp [LSeries.term_of_ne_zero hn0, auxLandauLogCoeff, zetaLogCoeff, rankinNormSqLogCoeff, hn]

/-- **Real-axis `LSeries` decomposition of `auxSquaredRankinLogCoeff`** on `1 < σ`. -/
theorem LSeries_auxSquaredRankinLogCoeff_eq (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    LSeries (auxSquaredRankinLogCoeff f t) (σ : ℂ) =
      LSeries zetaLogCoeff (σ : ℂ) + LSeries (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ)) +
        LSeries (symmOneLogCoeff f.conj) ((σ : ℂ) - I * (t : ℂ)) +
        2 * LSeries (rankinNormSqLogCoeff f) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hS_lan : Summable (LSeries.term (auxLandauLogCoeff f t) (σ : ℂ)) :=
    LSeriesSummable_auxLandauLogCoeff f hD t hs0
  have hS_r : Summable (LSeries.term (rankinNormSqLogCoeff f) (σ : ℂ)) :=
    LSeriesSummable_rankinNormSqLogCoeff f hD hs0
  have hsplit : LSeries (auxSquaredRankinLogCoeff f t) (σ : ℂ) =
      LSeries (auxLandauLogCoeff f t) (σ : ℂ) + LSeries (rankinNormSqLogCoeff f) (σ : ℂ) := by
    rw [LSeries, LSeries, LSeries, ← hS_lan.tsum_add hS_r]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : IsPrimePow n
    · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      have hm0 : m ≠ 0 := by omega
      simp only [LSeries.term_of_ne_zero (pow_ne_zero m hp.ne_zero),
        auxSquaredRankinLogCoeff_prime_pow f t hp hm, auxLandauLogCoeff_prime_pow f t hp hm,
        rankinNormSqLogCoeff, hn, ↓reduceIte, hp.pow_minFac hm0, hp.factorization_pow,
        Finsupp.single_eq_same]
      push_cast
      ring
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [LSeries.term_of_ne_zero hn0, auxSquaredRankinLogCoeff, auxLandauLogCoeff,
          rankinNormSqLogCoeff, hn]
  rw [hsplit, LSeries_auxLandauLogCoeff_eq f hD t hσ]
  ring

/-- Fundamental `1-2-2` real-part Rankin–Edge inequality on `1 < σ`. -/
theorem re_LSeries_symmOneLogCoeff_bound (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries zetaLogCoeff (σ : ℂ)).re +
      2 * (LSeries (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))).re +
      2 * (LSeries (rankinNormSqLogCoeff f) (σ : ℂ)).re := by
  have hnn : 0 ≤ (LSeries (auxSquaredRankinLogCoeff f t) (σ : ℂ)).re :=
    (Complex.nonneg_iff.mp (LSeries_auxSquaredRankinLogCoeff_nonneg f t σ)).1
  have hstar : star (symmOneLogCoeff f) = symmOneLogCoeff f.conj := by
    ext n
    simp only [Pi.star_apply, Complex.star_def, symmOneLogCoeff]
    split_ifs with hn
    · rw [map_div₀, map_natCast, conj_symmPowerLogDerivCoeff_one]
    · simp
  have hconj_L : LSeries (symmOneLogCoeff f.conj) ((σ : ℂ) - I * (t : ℂ)) =
      starRingEnd ℂ (LSeries (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))) := by
    rw [← hstar, show (σ : ℂ) - I * (t : ℂ) = starRingEnd ℂ ((σ : ℂ) + I * (t : ℂ)) by
      simp [sub_eq_add_neg]]
    simpa only [Complex.star_def] using
      TauCeti.LSeries.LSeries_star (symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))
  rw [LSeries_auxSquaredRankinLogCoeff_eq f hD t hσ, hconj_L] at hnn
  simpa only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, conj_re, two_mul,
    add_assoc] using hnn

end DeligneSummability

/-! ### 5. Concrete Evaluations on `Δ` Twists and Sharpness of the `+1` (`ζ(s)`) Term -/

section ConcreteAndSharpness

/-- Ramanujan's level-`1` weight-`12` modular discriminant bundled as a normalized newform. -/
noncomputable def discriminantNewform : Newform 1 12 where
  toEigenformAwayFromLevel := TauCeti.discriminantEigenform.toEigenformAwayFromLevel
  isNew := by
    rw [TauCeti.cuspFormsNew_one]
    exact Submodule.mem_top
  isNorm := by simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- `discriminantNewform` has trivial nebentypus. -/
@[simp]
theorem discriminantNewform_χ : discriminantNewform.χ = 1 := by
  simp [discriminantNewform]

/-- The `n`-th Fourier coefficient of `discriminantNewform` equals `ModularForm.ramanujanTau n`. -/
@[simp]
theorem qExpansion_coeff_discriminantNewform (n : ℕ) :
    (qExpansion 1 discriminantNewform.toCuspForm).coeff n = (ModularForm.ramanujanTau n : ℂ) := by
  simp [discriminantNewform]

/-- The odd primitive quadratic Dirichlet character `χ₄` modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`). -/
def modFourQuadChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma two_rpow_eleven_div_two : (2 : ℝ) ^ (((12 : ℝ) - 1) / 2) = 32 * Real.sqrt 2 := by
  rw [show ((12 : ℝ) - 1) / 2 = (5 : ℕ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add two_pos,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  norm_num

/-- At `p = 2`, `discriminantNewform.symmPowerCoeff 1 2 = -3 * √2 / 8`. -/
theorem discriminantNewform_symmPowerCoeff_two :
    discriminantNewform.symmPowerCoeff 1 2 = ((-3 * Real.sqrt 2 / 8 : ℝ) : ℂ) := by
  rw [discriminantNewform.symmPowerCoeff_one_eq_unitary 2, qExpansion_coeff_discriminantNewform,
    ModularForm.ramanujanTau_two]
  simp only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, two_rpow_eleven_div_two]
  rw [show (-(24 : ℂ)) = ((-24 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
  congr 1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hne]
  linear_combination 96 * hsq

private lemma discriminantNewform_logDeriv_two :
    discriminantNewform.symmPowerLogDerivCoeff 1 2 = ((-3 * Real.sqrt 2 / 8 : ℝ) : ℂ) := by
  obtain ⟨α, β, hpair⟩ := discriminantNewform.exists_unitarySatakeParameters_eq_pair 2
  have hsum := ((discriminantNewform.unitarySatakeParameters_eq_pair_iff two_ne_zero).mp hpair).1
  rw [← discriminantNewform.symmPowerCoeff_one_eq_unitary 2,
    discriminantNewform_symmPowerCoeff_two] at hsum
  simpa [pow_one, hsum] using
    symmPowerLogDerivCoeff_one_of_eq_pair discriminantNewform Nat.prime_two (le_refl 1) hpair

/-- Closed-form evaluation `auxLandauLogCoeff discriminantNewform 0 2 = (41 - 24√2) / 32`. -/
theorem discriminantNewform_auxLandauLogCoeff_two :
    auxLandauLogCoeff discriminantNewform 0 2 = (((41 - 24 * Real.sqrt 2) / 32 : ℝ) : ℂ) := by
  have h := auxLandauLogCoeff_prime_pow discriminantNewform 0 Nat.prime_two (le_refl 1)
  simp only [pow_one, ofReal_zero, mul_zero, zero_mul, neg_zero, cpow_zero, one_mul,
    Nat.cast_one, div_one, discriminantNewform_logDeriv_two, ofReal_re, Complex.norm_real] at h
  rw [h, Real.norm_eq_abs, sq_abs]
  congr 1
  linear_combination (9 : ℝ) / 64 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Closed-form evaluation `auxSquaredRankinLogCoeff discriminantNewform 0 2 = (25 - 12√2) / 16`. -/
theorem discriminantNewform_auxSquaredRankinLogCoeff_two :
    auxSquaredRankinLogCoeff discriminantNewform 0 2 =
      (((25 - 12 * Real.sqrt 2) / 16 : ℝ) : ℂ) := by
  have h := auxSquaredRankinLogCoeff_prime_pow discriminantNewform 0 Nat.prime_two (le_refl 1)
  simp only [pow_one, ofReal_zero, mul_zero, zero_mul, neg_zero, cpow_zero, one_mul,
    Nat.cast_one, div_one, discriminantNewform_logDeriv_two, ofReal_re, Complex.norm_real] at h
  rw [h, Real.norm_eq_abs, sq_abs]
  congr 1
  linear_combination (9 : ℝ) / 32 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Closed-form evaluation `auxTwoFourOneTwoLogCoeff discriminantNewform 0 2 = (137 - 48√2) / 32`.
-/
theorem discriminantNewform_auxTwoFourOneTwoLogCoeff_two :
    auxTwoFourOneTwoLogCoeff discriminantNewform 0 2 =
      (((137 - 48 * Real.sqrt 2) / 32 : ℝ) : ℂ) := by
  have hcop : (2 : ℕ).Coprime 1 := Nat.coprime_one_right 2
  have hlift : discriminantNewform.dirichletLift (2 : ℕ) = 1 := by
    rw [discriminantNewform.dirichletLift_apply_of_coprime hcop, discriminantNewform_χ,
      MonoidHom.one_apply, Units.val_one]
  have h := auxTwoFourOneTwoLogCoeff_prime_pow_of_coprime discriminantNewform 0 Nat.prime_two
    (le_refl 1) hcop
  simp only [pow_one, shiftedPrimePowTerm, ofReal_zero, mul_zero, zero_mul, neg_zero, cpow_zero,
    one_mul, Nat.cast_one, div_one, hlift, one_re, discriminantNewform_logDeriv_two, ofReal_re,
    Complex.norm_real] at h
  rw [h, Real.norm_eq_abs, sq_abs]
  congr 1
  linear_combination (9 : ℝ) / 64 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Twisting `discriminantNewform` by `modFourQuadChar` negates `symmPowerCoeff 1 3`. -/
theorem primitiveTwist_discriminantNewform_symmPowerCoeff_three :
    (discriminantNewform.primitiveTwist modFourQuadChar).symmPowerCoeff 1 3 =
      -discriminantNewform.symmPowerCoeff 1 3 := by
  have hχ3 : modFourQuadChar (3 : ℕ) = -1 := by
    change (Int.castRingHom ℂ) (ZMod.χ₄ (3 : ZMod 4)) = -1
    rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide, map_neg, map_one]
  rw [primitiveTwist_symmPowerCoeff_one_prime discriminantNewform modFourQuadChar Nat.prime_three
    (Nat.coprime_one_right 3) (by decide), hχ3, neg_one_mul]

/-- Concrete `χ²` conjugate-twist recovery for `discriminantNewform.primitiveTwist modFourQuadChar`
at `p = 3`. -/
theorem primitiveTwist_conj_sq_discriminantNewform_three :
    (((discriminantNewform.primitiveTwist modFourQuadChar).conj).primitiveTwist
      (modFourQuadChar ^ 2)).symmPowerCoeff 1 3 =
      (discriminantNewform.primitiveTwist modFourQuadChar).symmPowerCoeff 1 3 :=
  primitiveTwist_conj_sq_symmPowerCoeff_one_prime discriminantNewform discriminantNewform_χ
    modFourQuadChar Nat.prime_three (Nat.coprime_one_right 3) (by decide)

/-- Unnormalized prime-level expression `2 * z.re + 2 * ‖z‖ ^ 2` omitting `+1` (`ζ(s)`). -/
noncomputable def unzetaSquaredRankinTerm (z : ℂ) : ℝ := 2 * z.re + 2 * ‖z‖ ^ 2

/-- Sharpness evaluation: at `z = -1 / 4`, `unzetaSquaredRankinTerm (-1 / 4) = -3 / 8 < 0`. -/
theorem unzetaSquaredRankinTerm_neg_one_fourth :
    unzetaSquaredRankinTerm (-1 / 4 : ℂ) = -3 / 8 ∧
      unzetaSquaredRankinTerm (-1 / 4 : ℂ) < 0 := by
  have hval : unzetaSquaredRankinTerm (-1 / 4 : ℂ) = -3 / 8 := by
    unfold unzetaSquaredRankinTerm
    rw [show ‖(-1 / 4 : ℂ)‖ = 1 / 4 by norm_num, show (-1 / 4 : ℂ).re = -1 / 4 by norm_num]
    norm_num
  exact ⟨hval, by linarith⟩

/-- **Sharpness counterexample (`z = -1 / 4`)**: unit-circle Satake roots `α, β` with `‖α‖ = 1`,
`‖β‖ = 1`, `α * β = 1`, and `α + β = -1 / 4` yield negative prime coefficients when `+1` (`ζ(s)`)
is dropped. -/
theorem exists_unitary_satake_pair_unzeta_neg :
    ∃ α β : ℂ,
      ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ α * β = 1 ∧ α + β = (-1 / 4 : ℂ) ∧
      unzetaSquaredRankinTerm (α + β) < 0 ∧
      2 * (α + β).re + ‖α + β‖ ^ 2 < 0 := by
  let α : ℂ := (-1 / 8 : ℝ) + I * (Real.sqrt 63 / 8 : ℝ)
  let β : ℂ := (-1 / 8 : ℝ) - I * (Real.sqrt 63 / 8 : ℝ)
  have hsq63 : Real.sqrt 63 ^ 2 = 63 := Real.sq_sqrt (by norm_num)
  have hnorm_α : ‖α‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [α, add_re, ofReal_re, mul_re, Complex.I_re, ofReal_im, Complex.I_im, mul_zero,
      sub_zero, add_im, mul_im, one_mul, zero_add]
    rw [← sq, ← sq, div_pow, hsq63]
    norm_num
  have hnorm_β : ‖β‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [β, sub_re, ofReal_re, mul_re, Complex.I_re, ofReal_im, Complex.I_im, mul_zero,
      zero_mul, sub_zero, sub_im, mul_im, one_mul, zero_add, zero_sub]
    rw [← sq, ← sq, neg_sq, div_pow, div_pow, hsq63]
    norm_num
  have hprod : α * β = 1 := by
    have h1 : ((-1 / 8 : ℝ) ^ 2 + (Real.sqrt 63 / 8) ^ 2 : ℝ) = 1 := by
      rw [div_pow, div_pow, hsq63]
      norm_num
    calc
      α * β = (((-1 / 8 : ℝ) ^ 2 + (Real.sqrt 63 / 8) ^ 2 : ℝ) : ℂ) := by
        dsimp [α, β]
        push_cast
        linear_combination -(Real.sqrt 63 / 8 : ℂ) ^ 2 * Complex.I_sq
      _ = 1 := by rw [h1, Complex.ofReal_one]
  have hsum : α + β = (-1 / 4 : ℂ) := by
    dsimp [α, β]
    push_cast
    ring
  refine ⟨α, β, hnorm_α, hnorm_β, hprod, hsum, ?_, ?_⟩
  · rw [hsum]
    exact unzetaSquaredRankinTerm_neg_one_fourth.2
  · rw [hsum, show ‖(-1 / 4 : ℂ)‖ = 1 / 4 by norm_num, show (-1 / 4 : ℂ).re = -1 / 4 by norm_num]
    norm_num

end ConcreteAndSharpness

end ModularSymbols.RankinEdge.TwistedLog

end
