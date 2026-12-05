module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Character

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Miyake Eisenstein Series of Level `D` and Nebentypus `ε^n`

This module constructs the Miyake Eisenstein series $E_r \in M_n(\Gamma_0(D), \varepsilon^n)$ for
odd squarefree $D \equiv 3 \pmod 4$, divisors $r \mid D$, and integer weights $n \ge 3$, and proves
exact formulas for their constant, even-weight positive, odd-weight positive, and prime
($p \equiv 1 \pmod D$) Fourier coefficients.

## Main declarations

- `UnitaryShimura.oddJacobiChar`, `UnitaryShimura.oddJacobiChar_isPrimitive`,
  `UnitaryShimura.gaussSum_oddJacobiChar`: quadratic Jacobi Dirichlet character modulo an odd
  modulus, primitivity for squarefree moduli, and exact Gauss sum evaluation.
- `UnitaryShimura.miyakeChar`, `UnitaryShimura.changeLevel_miyakeChar_mul`,
  `UnitaryShimura.miyakeChar_parity`: parity-dependent character $\varepsilon_m^n$, level
  factorization, and sign compatibility for $D \equiv 3 \pmod 4$.
- `UnitaryShimura.eulerDeletedLValue`, `UnitaryShimura.eulerDeletedLValue_ne_zero`: Euler-deleted
  Dirichlet $L$-value $L_D(n, \varepsilon^n)$ and its nonvanishing for $n \ge 2$.
- `UnitaryShimura.miyakeEisenstein`, `UnitaryShimura.miyakeEisenstein_mem_modFormCharSpace`:
  the Miyake Eisenstein series $E_r$ and its membership in $M_n(\Gamma_0(D), \varepsilon^n)$.
- `UnitaryShimura.miyakeEisenstein_coeff_zero`, `UnitaryShimura.miyakeEisenstein_coeff_pos_even`,
  `UnitaryShimura.miyakeEisenstein_coeff_pos_odd`, `UnitaryShimura.miyakePrimeFactorA`,
  `UnitaryShimura.miyakePrimeFactorB`, `UnitaryShimura.miyakeEisenstein_coeff_prime_modEq_one`:
  exact Fourier coefficients of $E_r$ and prime-coefficient factorization for $p \equiv 1 \pmod D$.
-/

public section
noncomputable section

open Complex Matrix.SpecialLinearGroup
open scoped ArithmeticFunction.Moebius ModularForm Real

namespace UnitaryShimura

/-- For an odd natural number `m`, the quadratic Dirichlet character `a ↦ (a / m)` modulo `m`. -/
def oddJacobiChar (m : ℕ) (hm : Odd m) : DirichletCharacter ℂ m :=
  have : NeZero m := ⟨hm.pos.ne'⟩
  { toFun := fun x ↦ (jacobiSym x.val m : ℂ)
    map_one' := by
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · have : Fact (1 < m) := ⟨by have := hm.pos; omega⟩
        rw [ZMod.val_one, Nat.cast_one, jacobiSym.one_left, Int.cast_one]
    map_mul' := fun x y ↦ by
      have hmod : jacobiSym ((x * y).val : ℤ) m = jacobiSym ((x.val : ℤ) * (y.val : ℤ)) m := by
        rw [ZMod.val_mul, Int.natCast_emod, Int.natCast_mul]; exact (jacobiSym.mod_left _ _).symm
      rw [hmod, jacobiSym.mul_left, Int.cast_mul]
    map_nonunit' := fun x hx ↦ by
      rw [Int.cast_eq_zero, jacobiSym.eq_zero_iff]; refine ⟨hm.pos.ne', fun h ↦ hx ?_⟩
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
      exact_mod_cast h }

@[simp] theorem oddJacobiChar_intCast {m : ℕ} (hm : Odd m) (a : ℤ) :
    oddJacobiChar m hm (a : ZMod m) = (jacobiSym a m : ℂ) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  change (jacobiSym ((a : ZMod m).val : ℤ) m : ℂ) = (jacobiSym a m : ℂ)
  congr 1; exact jacobiSym.mod_left' <| (ZMod.intCast_eq_intCast_iff _ _ _).mp
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val] : (((a : ZMod m).val : ℤ) : ZMod m) = a)

@[simp] theorem oddJacobiChar_natCast {m : ℕ} (hm : Odd m) (a : ℕ) :
    oddJacobiChar m hm (a : ZMod m) = (jacobiSym a m : ℂ) := by
  simpa using oddJacobiChar_intCast hm (a : ℤ)

/-- For every odd `m`, `oddJacobiChar m hm` is a quadratic character. -/
theorem oddJacobiChar_isQuadratic {m : ℕ} (hm : Odd m) : (oddJacobiChar m hm).IsQuadratic := by
  intro x; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [oddJacobiChar_intCast hm]; rcases jacobiSym.trichotomy a m with h | h | h <;> simp [h]

@[simp] theorem oddJacobiChar_inv {m : ℕ} (hm : Odd m) :
    (oddJacobiChar m hm)⁻¹ = oddJacobiChar m hm := (oddJacobiChar_isQuadratic hm).inv

/-- Evaluation of `oddJacobiChar m hm` at `-1` via the supplementary character `χ₄`. -/
theorem oddJacobiChar_neg_one {m : ℕ} (hm : Odd m) :
    oddJacobiChar m hm (-1) = (ZMod.χ₄ m : ℂ) := by
  rw [← Int.cast_one (R := ZMod m), ← Int.cast_neg, oddJacobiChar_intCast hm,
    jacobiSym.at_neg_one hm]

/-- For odd squarefree `m`, `oddJacobiChar m hm` is primitive modulo `m`. -/
theorem oddJacobiChar_isPrimitive {m : ℕ} (hm : Odd m) (hsf : Squarefree m) :
    (oddJacobiChar m hm).IsPrimitive := by
  have hmod : TauCeti.Multiquadratic.oddPrimeDiscriminant m ≡ 1 [ZMOD 4] :=
    TauCeti.Multiquadratic.oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hm
  have hfund : (TauCeti.Multiquadratic.oddPrimeDiscriminant m).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr <| Or.inl ⟨hmod.eq.trans (by norm_num),
      TauCeti.Multiquadratic.squarefree_oddPrimeDiscriminant_iff.mpr hsf⟩
  have hprim := TauCeti.isPrimitive_kroneckerChar_of_isFundamentalDiscr (R := ℂ) hfund
  have habs := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs m
  have hcond : ∀ {k : ℕ} (hk : k = m) (χ : DirichletCharacter ℂ k),
      χ.IsPrimitive → (∀ a : ℤ, χ a = oddJacobiChar m hm a) → (oddJacobiChar m hm).IsPrimitive := by
    intro k hk χ hχ ha; subst hk
    exact (MulChar.ext' fun x ↦ by obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x; exact ha a) ▸ hχ
  refine hcond habs (TauCeti.kroneckerChar ℂ (TauCeti.Multiquadratic.oddPrimeDiscriminant m)
    hfund.modEq_four hfund.ne_zero) hprim fun a ↦ ?_
  rw [TauCeti.kroneckerChar_intCast, TauCeti.kroneckerSym_eq_jacobiSym_natAbs hmod, habs,
    oddJacobiChar_intCast hm]

/-- Exact Gauss sum of `oddJacobiChar m hm` for odd squarefree `m`. -/
theorem gaussSum_oddJacobiChar {m : ℕ} [NeZero m] (hm : Odd m) (hsf : Squarefree m) :
    gaussSum (oddJacobiChar m hm) ZMod.stdAddChar =
      (TauCeti.Multiquadratic.oddPrimeDiscriminant m : ℂ) ^ (1 / 2 : ℂ) := by
  have hsum : ∑ x : ZMod m, oddJacobiChar m hm x * ZMod.stdAddChar x =
      ∑ x : ZMod m, (jacobiSym x.val m : ℂ) * ZMod.stdAddChar x :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [show oddJacobiChar m hm x = (jacobiSym x.val m : ℂ) by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact oddJacobiChar_natCast hm x.val]
  rw [gaussSum, hsum, ZMod.sum_jacobiSym_mul_stdAddChar_of_squarefree hm hsf,
    ZMod.quadGaussSum_one_of_odd_eq_oddPrimeDiscriminant_cpow hm]

/-- The parity-dependent character `ε_m^n` modulo `m`: `1` for even `n`, `oddJacobiChar` for odd. -/
def miyakeChar (m n : ℕ) (hm : Odd m) : DirichletCharacter ℂ m :=
  if Even n then 1 else oddJacobiChar m hm

theorem miyakeChar_def (m n : ℕ) (hm : Odd m) :
    miyakeChar m n hm = if Even n then 1 else oddJacobiChar m hm := by rfl

/-- For even `n`, `miyakeChar m n hm` is the trivial Dirichlet character modulo `m`. -/
theorem miyakeChar_of_even {m n : ℕ} (hm : Odd m) (hn : Even n) :
    miyakeChar m n hm = 1 := ite_eq_left hn

/-- For odd `n`, `miyakeChar m n hm` equals `oddJacobiChar m hm`. -/
theorem miyakeChar_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    miyakeChar m n hm = oddJacobiChar m hm := ite_eq_right (Nat.not_even_iff_odd.mpr hn)

/-- Identification of `miyakeChar m n hm` with the `n`-th power `(oddJacobiChar m hm) ^ n`. -/
theorem miyakeChar_eq_pow {m n : ℕ} (hm : Odd m) :
    miyakeChar m n hm = (oddJacobiChar m hm) ^ n := by
  have hsq : (oddJacobiChar m hm) ^ 2 = 1 := by
    refine MulChar.ext fun x ↦ ?_; rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
    have hne : oddJacobiChar m hm (x : ZMod m) ≠ 0 := fun h0 ↦ by
      have h1 : oddJacobiChar m hm (x : ZMod m) * oddJacobiChar m hm ((x⁻¹ : (ZMod m)ˣ) : ZMod m) =
          1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rcases oddJacobiChar_isQuadratic hm (x : ZMod m) with h0 | h1 | h1
    · exact absurd h0 hne
    · simp [h1]
    · simp [h1]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [miyakeChar_of_even hm ⟨k, rfl⟩, ← two_mul, pow_mul, hsq, one_pow]
  · rw [miyakeChar_of_odd hm ⟨k, rfl⟩, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

@[simp] theorem miyakeChar_inv {m n : ℕ} (hm : Odd m) :
    (miyakeChar m n hm)⁻¹ = miyakeChar m n hm := by
  rcases Nat.even_or_odd n with h | h <;> simp [miyakeChar_of_even, miyakeChar_of_odd, h]

/-- Product of `miyakeChar r n` and `miyakeChar (D / r) n` lifted to `D` is `miyakeChar D n`. -/
theorem changeLevel_miyakeChar_mul {D r n : ℕ} (hD_odd : Odd D) (hr : r ∣ D) :
    have hr_odd : Odd r := hD_odd.of_dvd_nat hr
    have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
    (miyakeChar r n hr_odd).changeLevel hr *
      (miyakeChar (D / r) n hr'_odd).changeLevel (Nat.div_dvd_of_dvd hr) =
        miyakeChar D n hD_odd := by
  intro hr_odd hr'_odd; have : NeZero D := ⟨hD_odd.pos.ne'⟩
  have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩; have : NeZero r := ⟨hr_odd.pos.ne'⟩
  rcases Nat.even_or_odd n with hn | hn
  · simp [miyakeChar_of_even, hn]
  · simp only [miyakeChar_of_odd _ hn]; refine MulChar.ext fun u ↦ ?_
    have hv_cop : (u : ZMod D).val.Coprime D := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
    have h1 : (u : ZMod D) = (((u : ZMod D).val : ℕ) : ZMod D) := (ZMod.natCast_zmod_val _).symm
    rw [MulChar.mul_apply, h1, DirichletCharacter.changeLevel_natCast_of_coprime hr _ hv_cop,
      DirichletCharacter.changeLevel_natCast_of_coprime (Nat.div_dvd_of_dvd hr) _ hv_cop,
      oddJacobiChar_natCast hr_odd, oddJacobiChar_natCast hr'_odd, oddJacobiChar_natCast hD_odd,
      ← Int.cast_mul, ← jacobiSym.mul_right, Nat.mul_div_cancel' hr]

/-- The Euler-deleted Dirichlet `L`-value `L_D(n, ε^n)` at integer `n ≥ 2`. -/
def eulerDeletedLValue (D n : ℕ) (hD_odd : Odd D) : ℂ :=
  have : NeZero D := ⟨hD_odd.pos.ne'⟩; (miyakeChar D n hD_odd).LFunction (n : ℂ)

theorem eulerDeletedLValue_def (D n : ℕ) (hD_odd : Odd D) :
    have : NeZero D := ⟨hD_odd.pos.ne'⟩
    eulerDeletedLValue D n hD_odd = (miyakeChar D n hD_odd).LFunction (n : ℂ) := by rfl

/-- Nonvanishing of the Euler-deleted Dirichlet `L`-value `L_D(n, ε^n)` for `n ≥ 2`. -/
theorem eulerDeletedLValue_ne_zero {D n : ℕ} (hD_odd : Odd D) (hn : 2 ≤ n) :
    eulerDeletedLValue D n hD_odd ≠ 0 := by
  have : NeZero D := ⟨hD_odd.pos.ne'⟩; rw [eulerDeletedLValue_def]
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _
    (Or.inr (by norm_cast; omega)) (by simp only [natCast_re, Nat.one_le_cast]; omega)

/-- The parity condition `ε_r^n(-1) * ε_{r'}^n(-1) = (-1)^n` for `D ≡ 3 [MOD 4]` and `r ∣ D`. -/
theorem miyakeChar_parity {D r n : ℕ} (hD4 : D % 4 = 3) (hr : r ∣ D) :
    have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
    have hr_odd : Odd r := hD_odd.of_dvd_nat hr
    have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
    miyakeChar r n hr_odd (-1) * miyakeChar (D / r) n hr'_odd (-1) = (-1 : ℂ) ^ n := by
  intro hD_odd hr_odd hr'_odd
  rcases Nat.even_or_odd n with hn | hn
  · rw [miyakeChar_of_even hr_odd hn, miyakeChar_of_even hr'_odd hn,
      MulChar.one_apply isUnit_one.neg, MulChar.one_apply isUnit_one.neg, mul_one, hn.neg_one_pow]
  · rw [miyakeChar_of_odd hr_odd hn, miyakeChar_of_odd hr'_odd hn,
      oddJacobiChar_neg_one hr_odd, oddJacobiChar_neg_one hr'_odd, hn.neg_one_pow,
      ← Int.cast_mul, ← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hr,
      ZMod.χ₄_nat_three_mod_four hD4]; norm_num

private lemma tsum_int_miyakeChar_eq_two_mul_L {D n : ℕ} (hD_odd : Odd D)
    (hD4 : D % 4 = 3) (hn : 2 ≤ n) :
    ∑' d : ℤ, (miyakeChar D n hD_odd)⁻¹ (d : ZMod D) * (d : ℂ) ^ (-(n : ℤ)) =
      2 * eulerDeletedLValue D n hD_odd := by
  have : NeZero D := ⟨hD_odd.pos.ne'⟩
  have hpar : miyakeChar D n hD_odd (-1) = (-1 : ℂ) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [miyakeChar_of_even hD_odd h, MulChar.one_apply isUnit_one.neg, h.neg_one_pow]
    · rw [miyakeChar_of_odd hD_odd h, oddJacobiChar_neg_one hD_odd, h.neg_one_pow,
        ZMod.χ₄_nat_three_mod_four hD4]; norm_num
  rw [miyakeChar_inv, eulerDeletedLValue_def, DirichletCharacter.LFunction_eq_LSeries _
      (by simp only [natCast_re, Nat.one_lt_cast]; omega), LSeries]
  have heven : Function.Even (fun d : ℤ ↦ miyakeChar D n hD_odd (d : ZMod D) *
      (d : ℂ) ^ (-(n : ℤ))) := fun d ↦ by
    dsimp only; rw [Int.cast_neg, ← neg_one_mul (d : ZMod D), map_mul, hpar, Int.cast_neg,
      neg_eq_neg_one_mul (d : ℂ), mul_zpow, _root_.zpow_neg, zpow_natCast, _root_.zpow_neg,
      zpow_natCast, ← inv_pow, inv_neg_one]
    have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (miyakeChar D n hD_odd (d : ZMod D) * ((d : ℂ) ^ n)⁻¹) * hsq
  have hterm (m : ℕ) : miyakeChar D n hD_odd (m : ZMod D) * (m : ℂ) ^ (-(n : ℤ)) =
      LSeries.term (fun k ↦ miyakeChar D n hD_odd k) (n : ℂ) m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term, _root_.zero_zpow _ (by omega : -(n : ℤ) ≠ 0)]
    · simp [LSeries.term, hm, div_eq_mul_inv, _root_.zpow_neg, zpow_natCast, Complex.cpow_natCast]
  have hsumm_nat := ((miyakeChar D n hD_odd).LSeriesSummable_of_one_lt_re (s := (n : ℂ))
    (by simp only [natCast_re, Nat.one_lt_cast]; omega)).congr fun m ↦ (hterm m).symm
  have hsumm_nat' : Summable (fun m : ℕ ↦ miyakeChar D n hD_odd ((m : ℤ) : ZMod D) *
      ((m : ℤ) : ℂ) ^ (-(n : ℤ))) := hsumm_nat.congr fun _ ↦ by simp
  have hsumm_int : Summable (fun d : ℤ ↦ miyakeChar D n hD_odd (d : ZMod D) *
      (d : ℂ) ^ (-(n : ℤ))) :=
    .of_nat_of_neg hsumm_nat' (hsumm_nat'.congr fun m ↦ by simpa using (heven (m : ℤ)).symm)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsumm_int,
    show ((0 : ℤ) : ℂ) ^ (-(n : ℤ)) = 0 by
      rw [Int.cast_zero, _root_.zero_zpow _ (by omega : -(n : ℤ) ≠ 0)],
    mul_zero, zero_add, nsmul_eq_mul, Nat.cast_ofNat]; congr 1
  have hpnat : ∑' m : ℕ+, miyakeChar D n hD_odd ((m : ℕ) : ZMod D) * ((m : ℕ) : ℂ) ^ (-(n : ℤ)) =
      ∑' m : ℕ, miyakeChar D n hD_odd (m : ZMod D) * (m : ℂ) ^ (-(n : ℤ)) := by
    rw [hsumm_nat.tsum_eq_zero_add,
      show ((0 : ℕ) : ℂ) ^ (-(n : ℤ)) = 0 by
        rw [Nat.cast_zero, _root_.zero_zpow _ (by omega : -(n : ℤ) ≠ 0)], mul_zero, zero_add]
    exact (tsum_congr fun c : ℕ+ ↦ by simp [Equiv.pnatEquivNat]).trans (Equiv.pnatEquivNat.tsum_eq
      (fun k : ℕ ↦ miyakeChar D n hD_odd ((k + 1 : ℕ) : ZMod D) * ((k + 1 : ℕ) : ℂ) ^ (-(n : ℤ))))
  simpa only [Int.cast_natCast] using hpnat.trans (tsum_congr hterm)

private lemma dft_one_eq_sum_moebius_aux (m : ℕ) : ∀ (N : ℕ) [NeZero N], Squarefree N →
    ZMod.dft (⇑(1 : DirichletCharacter ℂ N)) (-(m : ZMod N)) =
      ∑ d ∈ (Nat.gcd m N).divisors, (d : ℂ) * (μ (N / d) : ℂ) := by
  have hdft_eq (q : ℕ) [NeZero q] :
      ZMod.dft (⇑(1 : DirichletCharacter ℂ q)) (-(m : ZMod q)) =
        ∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x * ZMod.stdAddChar ((m : ZMod q) * x) := by
    rw [ZMod.dft_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [smul_eq_mul, mul_comm (ZMod.stdAddChar _), mul_neg, neg_neg, mul_comm x]
  have hprime {p : ℕ} (hp : p.Prime) : have : NeZero p := ⟨hp.ne_zero⟩
      ZMod.dft (⇑(1 : DirichletCharacter ℂ p)) (-(m : ZMod p)) =
        if p ∣ m then (p : ℂ) - 1 else -1 := by
    intro _; have : Fact p.Prime := ⟨hp⟩; rw [hdft_eq p]
    have h1 (x : ZMod p) : (1 : DirichletCharacter ℂ p) x * ZMod.stdAddChar ((m : ZMod p) * x) =
        if x = 0 then 0 else ZMod.stdAddChar ((m : ZMod p) * x) := by
      by_cases hx : x = 0
      · subst hx; simp [(1 : DirichletCharacter ℂ p).map_zero' hp.ne_one]
      · simp [hx, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    simp_rw [h1]
    have hfull : ∑ x : ZMod p, ZMod.stdAddChar ((m : ZMod p) * x) =
        if p ∣ m then (p : ℂ) else 0 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm],
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
      by_cases h : p ∣ m <;>
        simp [h, (ZMod.natCast_eq_zero_iff m p).mpr, mt (ZMod.natCast_eq_zero_iff m p).mp]
    have hsplit : ∑ x : ZMod p, (if x = 0 then (0 : ℂ) else ZMod.stdAddChar ((m : ZMod p) * x)) +
        1 = ∑ x : ZMod p, ZMod.stdAddChar ((m : ZMod p) * x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [↓reduceIte, zero_add, mul_zero, AddChar.map_zero_eq_one]; rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
    rw [hfull] at hsplit; split_ifs at hsplit ⊢ <;> linear_combination hsplit
  have hmul {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b) :
      ZMod.dft (⇑(1 : DirichletCharacter ℂ (a * b))) (-(m : ZMod (a * b))) =
        ZMod.dft (⇑(1 : DirichletCharacter ℂ a)) (-(m : ZMod a)) *
          ZMod.dft (⇑(1 : DirichletCharacter ℂ b)) (-(m : ZMod b)) := by
    rw [hdft_eq (a * b), hdft_eq a, hdft_eq b, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← (ZMod.bijective_crtCrossMap hcop).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcrt_fst (z : ZMod (a * b)) :
        (ZMod.chineseRemainder hcop z).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) z := by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z; simp
    have hcrt_snd (z : ZMod (a * b)) :
        (ZMod.chineseRemainder hcop z).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) z := by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z; simp
    have hunit : IsUnit (ZMod.crtCrossMap a b p) ↔ IsUnit p.1 ∧ IsUnit p.2 := by
      rw [← MulEquiv.isUnit_map (f := (ZMod.chineseRemainder hcop).toMulEquiv), Prod.isUnit_iff,
        RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, hcrt_fst, hcrt_snd,
        ZMod.castHom_fst_crtCrossMap, ZMod.castHom_snd_crtCrossMap, IsUnit.mul_iff, IsUnit.mul_iff]
      simp [(ZMod.isUnit_iff_coprime b a).mpr hcop.symm, (ZMod.isUnit_iff_coprime a b).mpr hcop]
    have hchar : (1 : DirichletCharacter ℂ (a * b)) (ZMod.crtCrossMap a b p) =
        (1 : DirichletCharacter ℂ a) p.1 * (1 : DirichletCharacter ℂ b) p.2 := by
      by_cases h : IsUnit p.1 ∧ IsUnit p.2
      · rw [MulChar.one_apply (hunit.mpr h), MulChar.one_apply h.1, MulChar.one_apply h.2, mul_one]
      · rw [MulChar.map_nonunit _ (mt hunit.mp h)]
        rcases not_and_or.mp h with h1 | h2
        · rw [MulChar.map_nonunit _ h1, zero_mul]
        · rw [MulChar.map_nonunit _ h2, mul_zero]
    have hstd : ZMod.stdAddChar ((m : ZMod (a * b)) * ZMod.crtCrossMap a b p) =
        ZMod.stdAddChar ((m : ZMod a) * p.1) * ZMod.stdAddChar ((m : ZMod b) * p.2) := by
      rw [show (m : ZMod (a * b)) * ZMod.crtCrossMap a b p =
          ZMod.crtCrossMap a b ((m : ZMod a) * p.1, (m : ZMod b) * p.2) by
        apply (ZMod.chineseRemainder hcop).injective; apply Prod.ext
        · rw [hcrt_fst, hcrt_fst, map_mul, map_natCast, ZMod.castHom_fst_crtCrossMap,
            ZMod.castHom_fst_crtCrossMap]; ring
        · rw [hcrt_snd, hcrt_snd, map_mul, map_natCast, ZMod.castHom_snd_crtCrossMap,
            ZMod.castHom_snd_crtCrossMap]; ring, ZMod.stdAddChar_crtCrossMap]
    rw [hchar, hstd]; ring
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hNe hN
    rcases eq_or_ne N 1 with rfl | hN1
    · have h1 : (1 : DirichletCharacter ℂ 1) 0 = 1 := by
        rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
      rw [hdft_eq 1, Finset.sum_eq_single (0 : ZMod 1)
        (fun x _ hx ↦ absurd (Subsingleton.elim x 0) hx) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [h1, mul_zero, AddChar.map_zero_eq_one, mul_one, Nat.gcd_one_right,
        Nat.divisors_one, Finset.sum_singleton, Nat.div_one, Nat.cast_one,
        ArithmeticFunction.moebius_apply_one, Int.cast_one]
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN1
      set q := N / p; have hpq : p * q = N := Nat.mul_div_cancel' hpN
      have hcop : Nat.Coprime p q := (Nat.squarefree_mul_iff.mp (hpq ▸ hN)).1
      have hq_sf : Squarefree q := (Nat.squarefree_mul_iff.mp (hpq ▸ hN)).2.2
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp.pos
      have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero q := ⟨hq_pos.ne'⟩
      have hrhs_mul : ∑ d ∈ (Nat.gcd m (p * q)).divisors, (d : ℂ) * (μ ((p * q) / d) : ℂ) =
          (if p ∣ m then (p : ℂ) - 1 else -1) *
          (∑ d₂ ∈ (Nat.gcd m q).divisors, (d₂ : ℂ) * (μ (q / d₂) : ℂ)) := by
        have hmu_p (d₂ : ℕ) (hd₂ : d₂ ∈ (Nat.gcd m q).divisors) :
            μ (p * (q / d₂)) = -μ (q / d₂) := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
              (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd
                ((Nat.mem_divisors.mp hd₂).1.trans (Nat.gcd_dvd_right m q)))),
            ArithmeticFunction.moebius_apply_prime hp]; ring
        by_cases hpm : p ∣ m
        · simp only [hpm, ↓reduceIte]
          have hgcd_eq : Nat.gcd m (p * q) = p * Nat.gcd m q := by
            obtain ⟨m', rfl⟩ := hpm; rw [Nat.gcd_mul_left]; congr 1
            exact (hcop.gcd_mul_left_cancel m').symm
          have hdiv_eq : (p * Nat.gcd m q).divisors =
              (Nat.gcd m q).divisors ∪ (Nat.gcd m q).divisors.image (p * ·) := by
            ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hd, hne⟩; by_cases hpd : p ∣ d
              · obtain ⟨d₂, rfl⟩ := hpd
                exact Or.inr ⟨d₂, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hd,
                  right_ne_zero_of_mul hne⟩, rfl⟩
              · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd,
                  right_ne_zero_of_mul hne⟩
            · rintro (⟨hd, hne⟩ | ⟨d₂, ⟨hd₂, hne⟩, rfl⟩)
              · exact ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero hne⟩
              · exact ⟨mul_dvd_mul_left p hd₂, mul_ne_zero hp.ne_zero hne⟩
          have hdisj : Disjoint (Nat.gcd m q).divisors ((Nat.gcd m q).divisors.image (p * ·)) := by
            rw [Finset.disjoint_left]; intro d hd him
            obtain ⟨d₂, -, rfl⟩ := Finset.mem_image.mp him
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_of_mul_right_dvd
              ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right m q))))
          rw [hgcd_eq, hdiv_eq, Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h),
            show ∑ d ∈ (Nat.gcd m q).divisors, (d : ℂ) * (μ (p * q / d) : ℂ) =
                -∑ d ∈ (Nat.gcd m q).divisors, (d : ℂ) * (μ (q / d) : ℂ) by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun d hd ↦ by
                rw [Nat.mul_div_assoc p ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right m q)),
                  hmu_p d hd, Int.cast_neg]; ring,
            show ∑ d ∈ (Nat.gcd m q).divisors, ((p * d : ℕ) : ℂ) * (μ (p * q / (p * d)) : ℂ) =
                (p : ℂ) * ∑ d ∈ (Nat.gcd m q).divisors, (d : ℂ) * (μ (q / d) : ℂ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by
                rw [Nat.mul_div_mul_left q d hp.pos, Nat.cast_mul]; ring]; ring
        · simp only [hpm, ↓reduceIte]
          rw [show Nat.gcd m (p * q) = Nat.gcd m q by
            rw [Nat.gcd_comm, (hp.coprime_iff_not_dvd.mpr hpm).gcd_mul_left_cancel q, Nat.gcd_comm],
            neg_one_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun d hd ↦ by
            rw [Nat.mul_div_assoc p ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right m q)),
              hmu_p d hd, Int.cast_neg]; ring
      have hih := ih q (Nat.div_lt_self (NeZero.pos N) hp.one_lt) hq_sf
      have hN_eq : ∀ (K : ℕ) [NeZero K], K = p * q →
          ZMod.dft (⇑(1 : DirichletCharacter ℂ K)) (-(m : ZMod K)) =
            ∑ d ∈ (Nat.gcd m K).divisors, (d : ℂ) * (μ (K / d) : ℂ) := by
        intro K _ hK; subst hK; rw [hmul hcop, hprime hp, hih, hrhs_mul]
      exact hN_eq N hpq.symm

/-- The Miyake Eisenstein series `E_r ∈ M_n(Γ_0(D), ε^n)` for odd `D ≡ 3 [MOD 4]`, `r ∣ D`, and
`n ≥ 3`, built from `TauCeti.EisensteinSeries.charEisensteinSeriesMF`. -/
def miyakeEisenstein (D r n : ℕ) (hD4 : D % 4 = 3) (hr : r ∣ D) (hn : 3 ≤ n) :
    ModularForm ((CongruenceSubgroup.Gamma1 D).map (mapGL ℝ)) (n : ℤ) :=
  have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
  have : NeZero D := ⟨hD_odd.pos.ne'⟩
  have hr_odd : Odd r := hD_odd.of_dvd_nat hr
  have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  let c : ℂ := miyakeChar r n hr_odd (D / r : ℕ) *
    ((r : ℂ) ^ (-(n : ℂ) / 2)) / (2 * eulerDeletedLValue D n hD_odd)
  c • TauCeti.EisensteinSeries.charEisensteinSeriesMF (N := D)
    (miyakeChar r n hr_odd) (miyakeChar (D / r) n hr'_odd)
    (by exact_mod_cast hn) (by rw [Nat.mul_div_cancel' hr])

/-- Nebentypus membership of `miyakeEisenstein`: `E_r ∈ M_n(Γ_0(D), ε^n)`. -/
theorem miyakeEisenstein_mem_modFormCharSpace {D r n : ℕ} (hD4 : D % 4 = 3) (hr : r ∣ D)
    (hn : 3 ≤ n) :
    have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
    have : NeZero D := ⟨hD_odd.pos.ne'⟩
    miyakeEisenstein D r n hD4 hr hn ∈
      TauCeti.modFormCharSpace (n : ℤ) (miyakeChar D n hD_odd).toUnitHom := by
  intro hD_odd _
  have hr_odd : Odd r := hD_odd.of_dvd_nat hr
  have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  have hbase := TauCeti.EisensteinSeries.charEisensteinSeriesMF_mem_modFormCharSpace (N := D)
    (k := (n : ℤ)) (miyakeChar r n hr_odd) (miyakeChar (D / r) n hr'_odd)
    (by exact_mod_cast hn) (by rw [Nat.mul_div_cancel' hr])
  rw [changeLevel_miyakeChar_mul hD_odd hr] at hbase
  exact (TauCeti.modFormCharSpace (n : ℤ) _).smul_mem _ hbase

private lemma miyake_qExp_coeff {D r n : ℕ} (hD4 : D % 4 = 3) (hr : r ∣ D) (hn : 3 ≤ n) (m : ℕ) :
    have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
    have : NeZero D := ⟨hD_odd.pos.ne'⟩
    have hr_odd : Odd r := hD_odd.of_dvd_nat hr
    have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
    (UpperHalfPlane.qExpansion 1 (miyakeEisenstein D r n hD4 hr hn)).coeff m =
      (miyakeChar r n hr_odd (D / r : ℕ) * ((r : ℂ) ^ (-(n : ℂ) / 2)) /
        (2 * eulerDeletedLValue D n hD_odd)) *
      (UpperHalfPlane.qExpansion 1 (TauCeti.EisensteinSeries.charEisensteinSeriesMF (N := D)
        (k := (n : ℤ)) (miyakeChar r n hr_odd) (miyakeChar (D / r) n hr'_odd)
        (by exact_mod_cast hn) (by rw [Nat.mul_div_cancel' hr]))).coeff m := by
  intro hD_odd _ _ _
  rw [miyakeEisenstein, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map D),
    PowerSeries.coeff_smul, smul_eq_mul]

/-- Constant Fourier coefficient of `miyakeEisenstein`: equals `1` if `r = 1` and `0` otherwise. -/
theorem miyakeEisenstein_coeff_zero {D r n : ℕ} (hD4 : D % 4 = 3) (hr : r ∣ D) (hn : 3 ≤ n) :
    (UpperHalfPlane.qExpansion 1 (miyakeEisenstein D r n hD4 hr hn)).coeff 0 =
      if r = 1 then 1 else 0 := by
  have hD_odd : Odd D := Nat.odd_iff.mpr (by omega); have : NeZero D := ⟨hD_odd.pos.ne'⟩
  have hr_odd : Odd r := hD_odd.of_dvd_nat hr
  have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩
  rw [miyake_qExp_coeff hD4 hr hn 0,
    TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff
      (miyakeChar r n hr_odd) (miyakeChar (D / r) n hr'_odd) (by exact_mod_cast hn)
      (by rw [Nat.mul_div_cancel' hr]) (miyakeChar_parity hD4 hr) 0]
  simp only [↓reduceIte]
  by_cases hr1 : r = 1
  · subst hr1; simp only [↓reduceIte, Nat.cast_one, Complex.one_cpow, mul_one]
    have hχ1 : miyakeChar 1 n hr_odd (D / 1 : ℕ) = 1 := by
      rw [Subsingleton.elim ((D / 1 : ℕ) : ZMod 1) 1, map_one]
    have hχ0 : miyakeChar 1 n hr_odd 0 = 1 := by rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
    have htsum : ∑' d : ℤ, (miyakeChar (D / 1) n hr'_odd)⁻¹ (d : ZMod (D / 1)) *
        (d : ℂ) ^ (-(n : ℤ)) = 2 * eulerDeletedLValue D n hD_odd := by
      have heq : ∀ (K : ℕ) (hK : Odd K), K = D →
          ∑' d : ℤ, (miyakeChar K n hK)⁻¹ (d : ZMod K) * (d : ℂ) ^ (-(n : ℤ)) =
            2 * eulerDeletedLValue D n hD_odd := by
        intro K hK hKD; subst hKD
        exact tsum_int_miyakeChar_eq_two_mul_L (D := K) (n := n) hK hD4 (by omega)
      exact heq (D / 1) hr'_odd (Nat.div_one D)
    have hL0 : eulerDeletedLValue D n hD_odd ≠ 0 := eulerDeletedLValue_ne_zero hD_odd (by omega)
    rw [hχ1, hχ0, one_mul, one_div, htsum]; field_simp [hL0]
  · simp only [hr1, ↓reduceIte]; rw [(miyakeChar r n hr_odd).map_zero' hr1, zero_mul, mul_zero]

private lemma coprime_div_of_squarefree {D r : ℕ} (hD_sf : Squarefree D) (hr : r ∣ D) :
    Nat.Coprime (D / r) r := ((Nat.squarefree_mul_iff.mp (by rwa [Nat.mul_div_cancel' hr])).1).symm

private lemma miyake_scale_identity {D r n : ℕ} (hD_odd : Odd D) (hr : r ∣ D) (hn : 3 ≤ n) :
    ((r : ℂ) ^ (-(n : ℂ) / 2) / (2 * eulerDeletedLValue D n hD_odd)) *
      (2 * (-2 * Real.pi * I) ^ n / (((n - 1).factorial : ℂ) * ((D / r : ℕ) : ℂ) ^ n)) =
    (r : ℂ) ^ ((n : ℂ) / 2) * (-2 * Real.pi * I) ^ n /
      ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd) := by
  have hr_odd := hD_odd.of_dvd_nat hr; have hr'_odd := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_odd.pos.ne'
  have hpow : (r : ℂ) ^ (-(n : ℂ) / 2) / ((D / r : ℕ) : ℂ) ^ n =
      (r : ℂ) ^ ((n : ℂ) / 2) / (D : ℂ) ^ n := by
    rw [Nat.cast_div hr hr0, div_pow, div_div_eq_mul_div, ← Complex.cpow_natCast,
      ← Complex.cpow_add _ _ hr0]; congr 2; ring
  have hL0 : eulerDeletedLValue D n hD_odd ≠ 0 := eulerDeletedLValue_ne_zero hD_odd (by omega)
  have hf0 : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr'0 : ((D / r : ℕ) : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hr'_odd.pos.ne')
  have hD0 : (D : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hD_odd.pos.ne')
  rw [show Complex.Gamma (n : ℂ) = ((n - 1).factorial : ℂ) by
    rw [show (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 by exact_mod_cast (Nat.sub_add_cancel (by omega)).symm,
      Complex.Gamma_nat_eq_factorial]]
  calc _ = ((r : ℂ) ^ (-(n : ℂ) / 2) / ((D / r : ℕ) : ℂ) ^ n) *
            ((-2 * Real.pi * I) ^ n /
              (((n - 1).factorial : ℂ) * eulerDeletedLValue D n hD_odd)) := by
          field_simp [hL0, hf0, hr'0]
    _ = ((r : ℂ) ^ ((n : ℂ) / 2) / (D : ℂ) ^ n) *
          ((-2 * Real.pi * I) ^ n /
            (((n - 1).factorial : ℂ) * eulerDeletedLValue D n hD_odd)) := by rw [hpow]
    _ = _ := by field_simp [hD0, hf0, hL0]

/-- Even-weight positive Fourier coefficients of `miyakeEisenstein` for squarefree `D ≡ 3 [MOD 4]`,
`r ∣ D`, `n ≥ 3` even, and `m > 0`. -/
theorem miyakeEisenstein_coeff_pos_even {D r n : ℕ} (hD4 : D % 4 = 3) (hD_sf : Squarefree D)
    (hr : r ∣ D) (hn : 3 ≤ n) (heven : Even n) {m : ℕ} (hm : 0 < m) :
    have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
    (UpperHalfPlane.qExpansion 1 (miyakeEisenstein D r n hD4 hr hn)).coeff m =
      ((r : ℂ) ^ ((n : ℂ) / 2) * (-2 * Real.pi * I) ^ n /
          ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd)) *
        ∑ c ∈ m.divisors.filter (fun c ↦ Nat.Coprime (m / c) r),
          (c : ℂ) ^ (n - 1) *
            ∑ d ∈ (Nat.gcd c (D / r)).divisors, (d : ℂ) * (μ ((D / r) / d) : ℂ) := by
  intro hD_odd; have : NeZero D := ⟨hD_odd.pos.ne'⟩; have hr_odd := hD_odd.of_dvd_nat hr
  have hr'_odd := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩
  rw [miyake_qExp_coeff hD4 hr hn m,
    TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff (miyakeChar r n hr_odd)
      (miyakeChar (D / r) n hr'_odd) (by exact_mod_cast hn) (by rw [Nat.mul_div_cancel' hr])
      (miyakeChar_parity hD4 hr) m]
  simp only [hm.ne', ↓reduceIte, miyakeChar_of_even _ heven, inv_one]
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (coprime_div_of_squarefree hD_sf hr)),
    one_mul, ← mul_assoc, miyake_scale_identity hD_odd hr hn]; congr 1
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a c ↦
    (1 : DirichletCharacter ℂ r) (a : ZMod r) *
      ZMod.dft (⇑(1 : DirichletCharacter ℂ (D / r))) (-(c : ZMod (D / r))) * (c : ℂ) ^ (n - 1))]
  have hr'_sf : Squarefree (D / r) := hD_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hr)
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnc ↦ by
    have hncop : ¬ Nat.Coprime (m / c) r := fun h ↦ hnc (Finset.mem_filter.mpr ⟨hc, h⟩)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hncop),
      zero_mul, zero_mul]).symm.trans <| Finset.sum_congr rfl fun c hc ↦ by
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Finset.mem_filter.mp hc).2),
      one_mul, dft_one_eq_sum_moebius_aux c (D / r) hr'_sf, mul_comm]

/-- Odd-weight positive Fourier coefficients of `miyakeEisenstein` for squarefree `D ≡ 3 [MOD 4]`,
`r ∣ D`, `n ≥ 3` odd, and `m > 0`. -/
theorem miyakeEisenstein_coeff_pos_odd {D r n : ℕ} (hD4 : D % 4 = 3) (hD_sf : Squarefree D)
    (hr : r ∣ D) (hn : 3 ≤ n) (hodd : Odd n) {m : ℕ} (hm : 0 < m) :
    have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
    have hr_odd : Odd r := hD_odd.of_dvd_nat hr
    have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
    have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩
    (UpperHalfPlane.qExpansion 1 (miyakeEisenstein D r n hD4 hr hn)).coeff m =
      oddJacobiChar r hr_odd (D / r : ℕ) *
        ((r : ℂ) ^ ((n : ℂ) / 2) * (-2 * Real.pi * I) ^ n *
            gaussSum (oddJacobiChar (D / r) hr'_odd) ZMod.stdAddChar /
          ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd)) *
        ∑ c ∈ m.divisors.filter (fun c ↦ Nat.Coprime (m / c) r),
          oddJacobiChar r hr_odd (m / c : ℕ) * oddJacobiChar (D / r) hr'_odd (c : ℕ) *
            (c : ℂ) ^ (n - 1) := by
  intro hD_odd hr_odd hr'_odd _; have : NeZero D := ⟨hD_odd.pos.ne'⟩
  have hprim : (miyakeChar (D / r) n hr'_odd).IsPrimitive := by
    rw [miyakeChar_of_odd hr'_odd hodd]
    exact oddJacobiChar_isPrimitive hr'_odd (hD_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hr))
  rw [miyake_qExp_coeff hD4 hr hn m,
    TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff_of_isPrimitive
      (miyakeChar r n hr_odd) (miyakeChar (D / r) n hr'_odd) (by exact_mod_cast hn)
      (by rw [Nat.mul_div_cancel' hr]) (miyakeChar_parity hD4 hr) hprim hm.ne']
  simp only [miyakeChar_of_odd _ hodd, oddJacobiChar_inv]
  rw [← mul_assoc, show (oddJacobiChar r hr_odd (D / r : ℕ) * (r : ℂ) ^ (-(n : ℂ) / 2) /
        (2 * eulerDeletedLValue D n hD_odd)) *
      (2 * (-2 * Real.pi * I) ^ n / (((n - 1).factorial : ℂ) * ((D / r : ℕ) : ℂ) ^ n) *
        gaussSum (oddJacobiChar (D / r) hr'_odd) ZMod.stdAddChar) =
      oddJacobiChar r hr_odd (D / r : ℕ) *
        ((r : ℂ) ^ ((n : ℂ) / 2) * (-2 * Real.pi * I) ^ n *
            gaussSum (oddJacobiChar (D / r) hr'_odd) ZMod.stdAddChar /
          ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd)) by
    linear_combination oddJacobiChar r hr_odd (D / r : ℕ) *
      gaussSum (oddJacobiChar (D / r) hr'_odd) ZMod.stdAddChar * miyake_scale_identity hD_odd hr hn]
  congr 1; rw [DirichletCharacter.twistedDivisorSum_apply]
  symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnc ↦ by
    have hncop : ¬ Nat.Coprime (m / c) r := fun h ↦ hnc (Finset.mem_filter.mpr ⟨hc, h⟩)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hncop), zero_mul, zero_mul]

/-- The common factor `a` in `e_r(p) = a * b_r * (p^{n-1} + 1)`. -/
def miyakePrimeFactorA (D n : ℕ) (hD_odd : Odd D) : ℂ :=
  have : NeZero D := ⟨hD_odd.pos.ne'⟩
  if Even n then (-2 * Real.pi * I) ^ n * (μ D : ℂ) /
    ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd)
  else (-2 * Real.pi * I) ^ n * gaussSum (oddJacobiChar D hD_odd) ZMod.stdAddChar /
    ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd)

/-- Defining formula for `UnitaryShimura.miyakePrimeFactorA`. -/
theorem miyakePrimeFactorA_def (D n : ℕ) (hD_odd : Odd D) :
    have : NeZero D := ⟨hD_odd.pos.ne'⟩
    miyakePrimeFactorA D n hD_odd =
      if Even n then (-2 * Real.pi * I) ^ n * (μ D : ℂ) /
        ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd)
      else (-2 * Real.pi * I) ^ n * gaussSum (oddJacobiChar D hD_odd) ZMod.stdAddChar /
        ((D : ℂ) ^ n * Complex.Gamma (n : ℂ) * eulerDeletedLValue D n hD_odd) := by
  intro _; rw [miyakePrimeFactorA]

/-- The divisor-dependent factor `b_r` in `e_r(p) = a * b_r * (p^{n-1} + 1)`. -/
def miyakePrimeFactorB (D r n : ℕ) (hD_odd : Odd D) (hr : r ∣ D) : ℂ :=
  have : NeZero D := ⟨hD_odd.pos.ne'⟩; have hr_odd : Odd r := hD_odd.of_dvd_nat hr
  have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩
  if Even n then (r : ℂ) ^ ((n : ℂ) / 2) * (μ r : ℂ)
  else (r : ℂ) ^ ((n : ℂ) / 2) * oddJacobiChar r hr_odd (D / r : ℕ) *
    gaussSum (oddJacobiChar (D / r) hr'_odd) ZMod.stdAddChar /
      gaussSum (oddJacobiChar D hD_odd) ZMod.stdAddChar

/-- Defining formula for `UnitaryShimura.miyakePrimeFactorB`. -/
theorem miyakePrimeFactorB_def (D r n : ℕ) (hD_odd : Odd D) (hr : r ∣ D) :
    have : NeZero D := ⟨hD_odd.pos.ne'⟩
    have hr_odd : Odd r := hD_odd.of_dvd_nat hr
    have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
    have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩
    miyakePrimeFactorB D r n hD_odd hr =
      if Even n then (r : ℂ) ^ ((n : ℂ) / 2) * (μ r : ℂ)
      else (r : ℂ) ^ ((n : ℂ) / 2) * oddJacobiChar r hr_odd (D / r : ℕ) *
        gaussSum (oddJacobiChar (D / r) hr'_odd) ZMod.stdAddChar /
          gaussSum (oddJacobiChar D hD_odd) ZMod.stdAddChar := by
  intro _ _ _ _; rw [miyakePrimeFactorB]

/-- Prime coefficient factorization: for odd squarefree `D ≡ 3 [MOD 4]`, `r ∣ D`, `n ≥ 3`, and
every prime `p ≡ 1 [MOD D]`, the `p`-th Fourier coefficient of `E_r` equals
`miyakePrimeFactorA * miyakePrimeFactorB * (p^{n-1} + 1)`. -/
theorem miyakeEisenstein_coeff_prime_modEq_one {D r n p : ℕ} (hD4 : D % 4 = 3)
    (hD_sf : Squarefree D) (hr : r ∣ D) (hn : 3 ≤ n) (hp : p.Prime) (hp1 : p ≡ 1 [MOD D]) :
    have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
    (UpperHalfPlane.qExpansion 1 (miyakeEisenstein D r n hD4 hr hn)).coeff p =
      miyakePrimeFactorA D n hD_odd * miyakePrimeFactorB D r n hD_odd hr *
        ((p : ℂ) ^ (n - 1) + 1) := by
  intro hD_odd; have : NeZero D := ⟨hD_odd.pos.ne'⟩; have hr_odd : Odd r := hD_odd.of_dvd_nat hr
  have hr'_odd : Odd (D / r) := hD_odd.of_dvd_nat (Nat.div_dvd_of_dvd hr)
  have : NeZero (D / r) := ⟨hr'_odd.pos.ne'⟩
  have hpcopD : p.Coprime D := by
    rw [← ZMod.isUnit_iff_coprime, show (p : ZMod D) = 1 by
      rw [← Nat.cast_one (R := ZMod D), ZMod.natCast_eq_natCast_iff]; exact hp1]; exact isUnit_one
  have hdiv_filt : p.divisors.filter (fun c ↦ Nat.Coprime (p / c) r) = {1, p} := by
    rw [hp.divisors]; ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ h.elim
      (fun h1 ↦ ⟨Or.inl h1, by simpa [h1] using hpcopD.coprime_dvd_right hr⟩)
      (fun hp' ↦ ⟨Or.inr hp', by simp [hp', hp.pos]⟩)⟩
  rcases Nat.even_or_odd n with heven | hodd
  · rw [miyakeEisenstein_coeff_pos_even hD4 hD_sf hr hn heven hp.pos, hdiv_filt,
      Finset.sum_pair hp.one_lt.ne, Nat.gcd_one_left,
      (hpcopD.coprime_dvd_right (Nat.div_dvd_of_dvd hr)).gcd_eq_one, Nat.divisors_one,
      Finset.sum_singleton, Nat.div_one, Nat.cast_one, one_pow, one_mul, one_mul]
    simp only [miyakePrimeFactorA, miyakePrimeFactorB, heven, ↓reduceIte]
    have hmu : (μ D : ℂ) * (μ r : ℂ) = (μ (D / r) : ℂ) := by
      have hmul : μ D = μ r * μ (D / r) := by
        have h1 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (coprime_div_of_squarefree hD_sf hr).symm
        rwa [Nat.mul_div_cancel' hr] at h1
      have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hD_sf.squarefree_of_dvd hr)
      exact_mod_cast (show μ D * μ r = μ (D / r) by rw [hmul]; linear_combination μ (D / r) * hsq)
    rw [show (μ (D / r) : ℂ) + (p : ℂ) ^ (n - 1) * (μ (D / r) : ℂ) =
      (μ (D / r) : ℂ) * ((p : ℂ) ^ (n - 1) + 1) by ring, ← hmu]; ring
  · rw [miyakeEisenstein_coeff_pos_odd hD4 hD_sf hr hn hodd hp.pos, hdiv_filt,
      Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos]
    simp only [miyakePrimeFactorA, miyakePrimeFactorB, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
    have hp1_r : (p : ZMod r) = 1 := by
      rw [← Nat.cast_one (R := ZMod r), ZMod.natCast_eq_natCast_iff]; exact hp1.of_dvd hr
    have hp1_r' : (p : ZMod (D / r)) = 1 := by
      rw [← Nat.cast_one (R := ZMod (D / r)), ZMod.natCast_eq_natCast_iff]
      exact hp1.of_dvd (Nat.div_dvd_of_dvd hr)
    have hτD := DirichletCharacter.gaussSum_ne_zero_of_isPrimitive
      (oddJacobiChar_isPrimitive hD_odd hD_sf) (ZMod.isPrimitive_stdAddChar D)
    simp only [hp1_r, hp1_r', Nat.cast_one, map_one, one_mul, one_pow]; field_simp [hτD]; ring

/-- Concrete witness for the constant Fourier coefficient of `miyakeEisenstein` at `D = 3`,
`r = 1`, `n = 4`. -/
theorem miyakeEisenstein_coeff_zero_witness :
    (UpperHalfPlane.qExpansion 1
      (miyakeEisenstein 3 1 4 (by decide) (one_dvd 3) (by decide))).coeff 0 = 1 := by
  rw [miyakeEisenstein_coeff_zero]; simp

end UnitaryShimura
