module

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import PaperLib.NumberTheory.Supercongruence.Wolstenholme

/-!
# Fermat-Quotient Lehmer Congruences, Morley's Congruence, and Central Factorial Supercongruences

This module establishes the Fermat-quotient and twelfth-power forms of Lehmer's congruence,
Morley's central binomial congruence modulo $p^3$, and Zudilin's modulo-$p^4$ central factorial
ratio supercongruence:

1. **Lehmer's Fermat-quotient and twelfth-power congruences**
   (`NumberTheory.fermatQuotientRat`, `NumberTheory.fermatQuotientRat_coe_padic`,
   `NumberTheory.fermatQuotientRat_two_modEq_harmonic`,
   `NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient`,
   `NumberTheory.two_pow_twelve_half_modEq_harmonic`): connecting $H_{(p-1)/2}$ modulo $p^2$ with
   the rational and $p$-adic Fermat quotient $Q_p(2) = (2^{p-1} - 1)/p$, and proving
   $2^{12n} = 2^{6(p-1)} \equiv 1 - 3p H_n + \frac{9}{2} p^2 H_n^2 \pmod{p^3}$.
2. **Morley's congruence** (`NumberTheory.morley_central_choose_modEq` and
   `NumberTheory.morley_central_choose_three`): for primes $p \ge 5$,
   $(-1)^{(p-1)/2} \binom{p-1}{(p-1)/2} \equiv 4^{p-1} \pmod{p^3}$, with sharpness at $p = 3$.
3. **Central factorial ratio supercongruences**
   (`NumberTheory.six_mul_add_one_factorial_div_eq_prod`,
   `NumberTheory.six_mul_add_one_factorial_div_modEq_harmonic`,
   `NumberTheory.six_mul_add_one_factorial_div_modEq`,
   `NumberTheory.three_prime_sub_two_factorial_div_modEq`): for primes $p \ge 5$ and
   $n = (p - 1)/2$, $\frac{(6n+1)!}{(3n)!\,n!^3} \equiv p \cdot 2^{12n} \pmod{p^4}$, equivalently
   $2^{-6(p-1)} \frac{(3p-2)!}{(\frac{3(p-1)}{2})!\,(\frac{p-1}{2})!^3} \equiv p \pmod{p^4}$.

## Main declarations

- `NumberTheory.fermatQuotientRat`, `NumberTheory.fermatQuotientRat_coe_padic`,
  `NumberTheory.fermatQuotientRat_two_modEq_harmonic`,
  `NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient`,
  `NumberTheory.two_pow_twelve_half_modEq_harmonic`: Fermat-quotient and twelfth-power Lehmer
  congruences.
- `NumberTheory.morley_central_choose_modEq`, `NumberTheory.morley_central_choose_three`: Morley's
  congruence modulo $p^3$ for $p \ge 5$ and sharp $p = 3$ boundary.
- `NumberTheory.six_mul_add_one_factorial_div_modEq_harmonic`,
  `NumberTheory.six_mul_add_one_factorial_div_modEq`,
  `NumberTheory.three_prime_sub_two_factorial_div_modEq`: modulo-$p^4$ central factorial ratio
  supercongruences.
-/

@[expose] public section

namespace NumberTheory

/-! ### Fermat-Quotient and Twelfth-Power Lehmer Congruences and Morley's Congruence -/

/-- The rational Fermat quotient $Q_p(a) = \frac{a^{p - 1} - 1}{p} \in \mathbb{Q}$. -/
def fermatQuotientRat (p : ℕ) (a : ℤ) : ℚ :=
  ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ)

/-- Definitional unfolding of `NumberTheory.fermatQuotientRat`. -/
theorem fermatQuotientRat_def (p : ℕ) (a : ℤ) :
    fermatQuotientRat p a = ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ) :=
  rfl

/-- Simp evaluation of `NumberTheory.fermatQuotientRat`. -/
@[simp, grind =]
theorem fermatQuotientRat_apply (p : ℕ) (a : ℤ) :
    fermatQuotientRat p a = ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ) :=
  rfl

/-- Bridge between `NumberTheory.fermatQuotientRat` and the $p$-adic Fermat quotient
`PadicInt.fermatQuotient` inside $\mathbb{Q}_p$. -/
theorem fermatQuotientRat_coe_padic {p : ℕ} [hp : Fact p.Prime] {a : ℤ} (u : ℤ_[p]ˣ)
    (hu : (u : ℤ_[p]) = (a : ℤ_[p])) :
    ((PadicInt.fermatQuotient u : ℤ_[p]) : ℚ_[p]) = (fermatQuotientRat p a : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp0
  have hZ := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (PadicInt.mul_fermatQuotient u)
  rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_sub, PadicInt.coe_pow, hu,
    PadicInt.coe_intCast, PadicInt.coe_one] at hZ
  rw [hZ, fermatQuotientRat_def, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_intCast,
    Rat.cast_one, Rat.cast_natCast, mul_div_cancel₀ _ hp0]

/-- **Lehmer's Fermat-quotient congruence**: for every odd prime $p > 2$ and $n = (p - 1) / 2$,
$$Q_p(2) \equiv -\frac{1}{2} H_n + \frac{1}{8} p H_n^2 \pmod{p^2}.$$ -/
theorem fermatQuotientRat_two_modEq_harmonic {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 2) (fermatQuotientRat p 2)
      (-(1 / 2 : ℚ) * harmonic ((p - 1) / 2) +
        (1 / 8 : ℚ) * (p : ℚ) * harmonic ((p - 1) / 2) ^ 2) := by
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hQInt : Rat.IsModIntegral (p ^ 2) (fermatQuotientRat p 2) := by
    have hFermat : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
      have hZMod : ((2 : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
        intro h0
        have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
        have := Nat.le_of_dvd (by omega) hDvd; omega)
      rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
      push_cast; rw [hZMod, sub_self]
    obtain ⟨q, hq⟩ := hFermat
    have hEq : fermatQuotientRat p 2 = (q : ℚ) := by
      rw [fermatQuotientRat_def]
      have hQCast : (((2 : ℤ) : ℚ) ^ (p - 1) - 1) = (p : ℚ) * (q : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) hq
        push_cast at this ⊢
        exact this
      rw [hQCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    rw [hEq]
    exact Rat.isModIntegral_intCast (p ^ 2) q
  have hRHSInt : Rat.IsModIntegral (p ^ 2)
      (-(1 / 2 : ℚ) * harmonic ((p - 1) / 2) +
        (1 / 8 : ℚ) * (p : ℚ) * harmonic ((p - 1) / 2) ^ 2) := by
    have hHn : Rat.IsModIntegral (p ^ 2) (harmonic ((p - 1) / 2)) :=
      (isModIntegral_harmonic_of_lt hp.out (by omega)).pow_right 2
    have hHalf : Rat.IsModIntegral (p ^ 2) (-(1 / 2 : ℚ)) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 2) (k := 1) (-1) (hCop2.pow_right 2)).congr
        (by norm_num)
    have hEighth : Rat.IsModIntegral (p ^ 2) (1 / 8 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 2) (k := 3) 1 (hCop2.pow_right 2)).congr
        (by norm_num)
    exact (hHalf.mul hHn).add ((hEighth.mul (Rat.isModIntegral_natCast _ p)).mul (hHn.pow 2))
  refine Rat.QModEq.cancel_natCast_modulus hp.out.ne_zero hQInt hRHSInt ?_
  have hpQ : (p : ℚ) * fermatQuotientRat p 2 = (2 : ℚ) ^ (p - 1) - 1 := by
    rw [fermatQuotientRat_def]; push_cast
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [show p * p ^ 2 = p ^ 3 by ring]
  exact ((two_pow_pred_prime_modEq_harmonic hp2).sub (Rat.QModEq.refl (p ^ 3) 1)).congr
    hpQ.symm (by ring)

/-- **Lehmer's inverted harmonic congruence**: for every odd prime $p > 2$ and $n = (p - 1) / 2$,
$$H_n \equiv -2 Q_p(2) + p Q_p(2)^2 \pmod{p^2}.$$ -/
theorem harmonic_half_pred_prime_modEq_fermatQuotient {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 2) (harmonic ((p - 1) / 2))
      (-2 * fermatQuotientRat p 2 + (p : ℚ) * fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  set Q := fermatQuotientRat p 2
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hQMod2 := fermatQuotientRat_two_modEq_harmonic hp2
  have hHnInt : Rat.IsModIntegral p (harmonic n) :=
    isModIntegral_harmonic_of_lt hp.out (by omega)
  have hHalfNegP : Rat.IsModIntegral p (-(1 / 2 : ℚ)) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-1) hCop2).congr (by norm_num)
  have hEighthP : Rat.IsModIntegral p (1 / 8 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 3) 1 hCop2).congr (by norm_num)
  have hQMod1 : Rat.QModEq p Q (-(1 / 2 : ℚ) * harmonic n) := by
    refine (hQMod2.of_dvd (dvd_pow_self p two_ne_zero)).trans ?_
    have hTail : Rat.QModEq p ((p : ℚ) ^ 1 * ((1 / 8 : ℚ) * harmonic n ^ 2)) 0 := by
      have hT1 := Rat.qModEq_mul_prime_pow_zero (p := p) (hEighthP.mul (hHnInt.pow 2))
        (k := 1) (m := 1) (le_refl 1)
      rwa [pow_one] at hT1
    exact ((Rat.QModEq.refl p (-(1 / 2 : ℚ) * harmonic n)).add hTail).congr (by ring) (by ring)
  have hQIntP : Rat.IsModIntegral p Q := hQMod1.isModIntegral_left (hHalfNegP.mul hHnInt)
  have hQSqMod1 : Rat.QModEq p (Q ^ 2) ((1 / 4 : ℚ) * harmonic n ^ 2) :=
    (hQMod1.pow hQIntP 2).congr rfl (by ring)
  have hpQSq : Rat.QModEq (p ^ 2) ((p : ℚ) * Q ^ 2) ((1 / 4 : ℚ) * (p : ℚ) * harmonic n ^ 2) := by
    have hQSq1 : Rat.QModEq (p ^ 1) (Q ^ 2) ((1 / 4 : ℚ) * harmonic n ^ 2) := by rwa [pow_one]
    exact (hQSq1.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)).congr (by ring) (by ring)
  have hNeg2Q := hQMod2.mul_left ((Rat.isModIntegral_natCast (p ^ 2) 2).neg)
  exact ((hNeg2Q.add hpQSq).congr (by ring) (by dsimp only [n]; ring)).symm


/-- Squaring helper for $2^{p - 1}$ modulo $p^3$: for every odd prime $p > 2$ and
$n = (p - 1) / 2$,
$$4^{p - 1} = (2^{p - 1})^2 \equiv 1 - p H_n + \frac{1}{2} p^2 H_n^2 \pmod{p^3}.$$ -/
theorem four_pow_pred_prime_modEq_harmonic {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 3) ((4 : ℚ) ^ (p - 1))
      (1 - (p : ℚ) * harmonic ((p - 1) / 2) +
        (1 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic ((p - 1) / 2) ^ 2) := by
  set H := harmonic ((p - 1) / 2)
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have h2Int : Rat.IsModIntegral (p ^ 3) (2 : ℚ) :=
    (Rat.isModIntegral_natCast (p ^ 3) 2).congr (by norm_num)
  have hBaseInt : Rat.IsModIntegral (p ^ 3) ((2 : ℚ) ^ (p - 1)) := h2Int.pow (p - 1)
  rw [show ((4 : ℚ) ^ (p - 1)) = ((2 : ℚ) ^ (p - 1)) ^ 2 by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]
  refine ((two_pow_pred_prime_modEq_harmonic hp2).pow hBaseInt 2).trans ?_
  have hHnInt : Rat.IsModIntegral p H := isModIntegral_harmonic_of_lt hp.out (by omega)
  have hNegEighth : Rat.IsModIntegral p (-(1 / 8 : ℚ)) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 3) (-1) hCop2).congr (by norm_num)
  have hSixtyFourth : Rat.IsModIntegral p (1 / 64 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 6) 1 hCop2).congr (by norm_num)
  have hR2Int : Rat.IsModIntegral p
      (-(1 / 8 : ℚ) * H ^ 3 + (1 / 64 : ℚ) * (p : ℚ) * H ^ 4) :=
    (hNegEighth.mul (hHnInt.pow 3)).add
      ((hSixtyFourth.mul (Rat.isModIntegral_natCast p p)).mul (hHnInt.pow 4))
  exact ((Rat.QModEq.refl (p ^ 3) (1 - (p : ℚ) * H + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * H ^ 2)).add
    (Rat.qModEq_mul_prime_pow_zero hR2Int (le_refl 3))).congr (by ring) (by ring)

/-- **Lehmer's twelfth-power congruence**: for every odd prime $p > 2$ and $n = (p - 1) / 2$,
$$2^{12n} = 2^{6(p - 1)} \equiv 1 - 3p H_n + \frac{9}{2} p^2 H_n^2 \pmod{p^3}.$$ -/
theorem two_pow_twelve_half_modEq_harmonic {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 3) ((2 : ℚ) ^ (12 * ((p - 1) / 2)))
      (1 - 3 * (p : ℚ) * harmonic ((p - 1) / 2) +
        (9 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic ((p - 1) / 2) ^ 2) := by
  set n := (p - 1) / 2
  set H := harmonic n
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have h4Pow : ((2 : ℚ) ^ (12 * n)) = ((4 : ℚ) ^ (p - 1)) ^ 3 := by
    have hExp : 12 * n = 2 * (p - 1) * 3 := by omega
    rw [hExp, pow_mul, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num]
  rw [h4Pow]
  have h4Int : Rat.IsModIntegral (p ^ 3) ((4 : ℚ) ^ (p - 1)) :=
    ((Rat.isModIntegral_natCast (p ^ 3) 4).congr (by norm_num)).pow (p - 1)
  refine ((four_pow_pred_prime_modEq_harmonic hp2).pow h4Int 3).trans ?_
  have hHnInt : Rat.IsModIntegral p H := isModIntegral_harmonic_of_lt hp.out (by omega)
  have h94 : Rat.IsModIntegral p (9 / 4 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 2) 9 hCop2).congr (by norm_num)
  have h34 : Rat.IsModIntegral p (3 / 4 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 2) 3 hCop2).congr (by norm_num)
  have h18 : Rat.IsModIntegral p (1 / 8 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 3) 1 hCop2).congr (by norm_num)
  have t1 : Rat.IsModIntegral p ((-4 : ℚ) * H ^ 3) :=
    ((Rat.isModIntegral_intCast p (-4)).congr (by norm_num)).mul (hHnInt.pow 3)
  have t2 : Rat.IsModIntegral p ((9 / 4 : ℚ) * (p : ℚ) * H ^ 4) :=
    (h94.mul (Rat.isModIntegral_natCast p p)).mul (hHnInt.pow 4)
  have t3 : Rat.IsModIntegral p ((3 / 4 : ℚ) * (p : ℚ) ^ 2 * H ^ 5) :=
    (h34.mul ((Rat.isModIntegral_natCast p p).pow 2)).mul (hHnInt.pow 5)
  have t4 : Rat.IsModIntegral p ((1 / 8 : ℚ) * (p : ℚ) ^ 3 * H ^ 6) :=
    (h18.mul ((Rat.isModIntegral_natCast p p).pow 3)).mul (hHnInt.pow 6)
  have hR3Int : Rat.IsModIntegral p
      ((((-4 : ℚ) * H ^ 3 + (9 / 4 : ℚ) * (p : ℚ) * H ^ 4) -
        (3 / 4 : ℚ) * (p : ℚ) ^ 2 * H ^ 5) + (1 / 8 : ℚ) * (p : ℚ) ^ 3 * H ^ 6) :=
    ((t1.add t2).sub t3).add t4
  exact ((Rat.QModEq.refl (p ^ 3)
    (1 - 3 * (p : ℚ) * H + (9 / 2 : ℚ) * (p : ℚ) ^ 2 * H ^ 2)).add
    (Rat.qModEq_mul_prime_pow_zero hR3Int (le_refl 3))).congr (by ring) (by ring)

/-- **Morley's congruence**: for any prime $p \ge 5$,
$$(-1)^{(p - 1)/2} \binom{p - 1}{(p - 1)/2} \equiv 4^{p - 1} \pmod{p^3}.$$ -/
theorem morley_central_choose_modEq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ ((p - 1) / 2) * (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ))
      ((4 : ℚ) ^ (p - 1)) := by
  set n := (p - 1) / 2
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  rw [choose_sub_one_eq_neg_one_pow_mul_prod (N := p) (r := n) (by omega)]
  have hSignSq : (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n *
      ∏ j ∈ Finset.range n, (1 - (p : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹)) =
      ∏ j ∈ Finset.range n, (1 + (p : ℚ) * (-(((j + 1 : ℕ) : ℚ)⁻¹))) := by
    rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow,
      one_mul]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hSignSq]
  have haInt : ∀ j ∈ Finset.range n, Rat.IsModIntegral p (-(((j + 1 : ℕ) : ℚ)⁻¹)) := by
    intro j hj
    have hjLt : j + 1 < p := by have := Finset.mem_range.mp hj; omega
    have hCop : (j + 1).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm
    exact (((Rat.isModIntegral_one p).div_natCast (by omega) hCop).congr (one_div _)).neg
  have hProd := Rat.qModEq_prod_one_add_mul_prime_cube hCop2 (Finset.range n) _ haInt
  have hSum1 : (∑ j ∈ Finset.range n, -(((j + 1 : ℕ) : ℚ)⁻¹)) = -harmonic n := by
    unfold harmonic; rw [Finset.sum_neg_distrib]
  have hSum2 : (∑ j ∈ Finset.range n, (-(((j + 1 : ℕ) : ℚ)⁻¹)) ^ 2) = quadraticHarmonic n := by
    rw [quadraticHarmonic_def]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hSum1, hSum2] at hProd
  have hHalf3 : Rat.IsModIntegral (p ^ 3) (1 / 2 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p ^ 3) (k := 1) 1 (hCop2.pow_right 3)).congr (by norm_num)
  have hQuad0 : Rat.QModEq (p ^ 3) ((1 / 2 : ℚ) * (p : ℚ) ^ 2 * quadraticHarmonic n) 0 := by
    have hQH1 : Rat.QModEq (p ^ 1) (quadraticHarmonic n) 0 :=
      (quadraticHarmonic_half_pred_prime_modEq_zero hp5).of_dvd ⟨1, by ring⟩
    have hScaled := hQH1.mul_prime_pow_modulus (k := 2) (m := 1) (le_refl 1)
    exact (hScaled.mul_left hHalf3).congr (by ring) (by ring)
  have hLHS : Rat.QModEq (p ^ 3)
      (∏ j ∈ Finset.range n, (1 + (p : ℚ) * (-(((j + 1 : ℕ) : ℚ)⁻¹))))
      (1 - (p : ℚ) * harmonic n + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2) :=
    hProd.trans (((Rat.QModEq.refl (p ^ 3)
      (1 - (p : ℚ) * harmonic n + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2)).sub
      hQuad0).congr (by ring) (by ring))
  exact hLHS.trans (four_pow_pred_prime_modEq_harmonic (p := p) (by omega)).symm

/-- Sharpness of Morley's prime threshold $p \ge 5$: at $p = 3$, Morley's congruence holds modulo
$3^2 = 9$ (`-2 ≡ 16 (mod 9)`), while failing modulo $3^3 = 27$. -/
theorem morley_central_choose_three :
    Rat.QModEq (3 ^ 2)
        ((-1 : ℚ) ^ ((3 - 1) / 2) * (((3 - 1).choose ((3 - 1) / 2) : ℕ) : ℚ))
        ((4 : ℚ) ^ (3 - 1)) ∧
      ¬ Rat.QModEq (3 ^ 3)
        ((-1 : ℚ) ^ ((3 - 1) / 2) * (((3 - 1).choose ((3 - 1) / 2) : ℕ) : ℚ))
        ((4 : ℚ) ^ (3 - 1)) := by
  have hChoose : (3 - 1).choose ((3 - 1) / 2) = 2 := by decide
  rw [hChoose]
  norm_num [Rat.qModEq_iff]

/-! ### Central Factorial Ratio Supercongruences Modulo $p^4$ -/

/-- Descending factorial ratio identity $M! / (M - k)! = \prod_{i=0}^{k-1} (M - i)$ in
$\mathbb{Q}$ for $k \le M$. -/
theorem factorial_div_sub_eq_prod_range (M k : ℕ) (hk : k ≤ M) :
    ((M.factorial : ℚ) / ((M - k).factorial : ℚ)) =
      ∏ i ∈ Finset.range k, ((M : ℚ) - (i : ℚ)) := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, Finset.prod_range_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))]
  | succ k ih =>
    have hSplit : (M - k).factorial = (M - k) * (M - (k + 1)).factorial := by
      rcases h : M - k with _ | t
      · omega
      · rw [show M - (k + 1) = t by omega, Nat.factorial_succ]
    rw [Finset.prod_range_succ, ← ih (by omega), hSplit, Nat.cast_mul]
    have hSubNe : ((M - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hFacNe : ((M - (k + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hSubNe, hFacNe]
    rw [Nat.cast_sub (by omega)]

/-- Ascending factorial ratio identity $(M + k)! / M! = \prod_{i=0}^{k-1} (M + i + 1)$ in
$\mathbb{Q}$. -/
theorem factorial_add_div_eq_prod_range (M k : ℕ) :
    (((M + k).factorial : ℚ) / (M.factorial : ℚ)) =
      ∏ i ∈ Finset.range k, ((M : ℚ) + (i + 1 : ℕ)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Finset.prod_range_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))]
  | succ k ih =>
    rw [Nat.add_succ, Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih]
    have hFacNe : (M.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hFacNe]
    push_cast
    ring

/-- Exact rational product decomposition of $\frac{(6n + 1)!}{(3n)!\,n!^3}$ for $P = 2n + 1$:
$$\frac{(6n + 1)!}{(3n)!\,n!^3}
  = P \left(\prod_{i=0}^{n-1} \Bigl(1 - \frac{4 P^2}{(i + 1)^2}\Bigr)\right)
      \left(\prod_{i=0}^{n-1} \Bigl(1 - \frac{3 P}{i + 1}\Bigr)\right).$$ -/
theorem six_mul_add_one_factorial_div_eq_prod (n : ℕ) :
    (((6 * n + 1).factorial : ℚ) / (((3 * n).factorial : ℚ) * (n.factorial : ℚ) ^ 3)) =
      ((2 * n + 1 : ℕ) : ℚ) *
        (∏ i ∈ Finset.range n, (1 - 4 * ((2 * n + 1 : ℕ) : ℚ) ^ 2 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) *
        (∏ i ∈ Finset.range n, (1 - 3 * ((2 * n + 1 : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹)) := by
  set P : ℚ := ((2 * n + 1 : ℕ) : ℚ)
  have h1 := factorial_div_sub_eq_prod_range (4 * n + 1) n (by omega)
  rw [show 4 * n + 1 - n = 3 * n + 1 by omega] at h1
  have h2 := factorial_add_div_eq_prod_range (4 * n + 2) n
  rw [show 4 * n + 2 + n = 5 * n + 2 by omega] at h2
  have h3 := factorial_div_sub_eq_prod_range (6 * n + 2) n (by omega)
  rw [show 6 * n + 2 - n = 5 * n + 2 by omega] at h3
  have hFacN := factorial_add_div_eq_prod_range 0 n
  rw [zero_add, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero] at hFacN
  have hTop : ((6 * n + 2).factorial : ℚ) = ((6 * n + 2 : ℕ) : ℚ) * ((6 * n + 1).factorial : ℚ) :=
    by exact_mod_cast Nat.factorial_succ (6 * n + 1)
  have hBot : ((3 * n + 1).factorial : ℚ) = ((3 * n + 1 : ℕ) : ℚ) * ((3 * n).factorial : ℚ) :=
    by exact_mod_cast Nat.factorial_succ (3 * n)
  have hMid : ((4 * n + 2).factorial : ℚ) = ((4 * n + 2 : ℕ) : ℚ) * ((4 * n + 1).factorial : ℚ) :=
    by exact_mod_cast Nat.factorial_succ (4 * n + 1)
  have hRatio62 : (((6 * n + 1).factorial : ℚ) / ((3 * n).factorial : ℚ)) =
      P * ((((4 * n + 1).factorial : ℚ) / ((3 * n + 1).factorial : ℚ)) *
        (((5 * n + 2).factorial : ℚ) / ((4 * n + 2).factorial : ℚ)) *
        (((6 * n + 2).factorial : ℚ) / ((5 * n + 2).factorial : ℚ))) := by
    have f30 : ((3 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have f31 : ((3 * n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have f41 : ((4 * n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have f42 : ((4 * n + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have f52 : ((5 * n + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h62 : ((6 * n + 2 : ℕ) : ℚ) = 2 * ((3 * n + 1 : ℕ) : ℚ) := by push_cast; ring
    have h42 : ((4 * n + 2 : ℕ) : ℚ) = 2 * P := by simp only [P]; push_cast; ring
    field_simp [f30, f31, f41, f42, f52]
    rw [hTop, hBot, hMid, h62, h42]
    ring
  have hDivCube : (((6 * n + 1).factorial : ℚ) /
      (((3 * n).factorial : ℚ) * (n.factorial : ℚ) ^ 3)) =
      (((6 * n + 1).factorial : ℚ) / ((3 * n).factorial : ℚ)) / (n.factorial : ℚ) ^ 3 :=
    (div_div _ _ _).symm
  rw [hDivCube, hRatio62, h1, h2, h3, hFacN, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, mul_div_assoc]
  have hDenNe : (∏ x ∈ Finset.range n, ((0 : ℚ) + ((x + 1 : ℕ) : ℚ)) ^ 3) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ pow_ne_zero 3 (by positivity)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  rw [div_eq_iff hDenNe, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi0 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [P]
  push_cast
  field_simp [hi0]
  ring

/-- Harmonic expansion of the central factorial ratio modulo $p^4$: for a prime $p \ge 5$ and
$n = (p - 1) / 2$,
$$\frac{(6n + 1)!}{(3n)!\,n!^3} \equiv p \left(1 - 3p H_n + \frac{9}{2} p^2 H_n^2\right)
  \pmod{p^4}.$$ -/
theorem six_mul_add_one_factorial_div_modEq_harmonic {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ 4)
      ((((6 * ((p - 1) / 2) + 1).factorial : ℕ) : ℚ) /
        ((((3 * ((p - 1) / 2)).factorial : ℕ) : ℚ) *
          ((((p - 1) / 2).factorial : ℕ) : ℚ) ^ 3))
      ((p : ℚ) * (1 - 3 * (p : ℚ) * harmonic ((p - 1) / 2) +
        (9 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic ((p - 1) / 2) ^ 2)) := by
  set n := (p - 1) / 2
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hP : 2 * n + 1 = p := by omega
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  rw [six_mul_add_one_factorial_div_eq_prod n, hP, mul_assoc]
  have hFactor1 : Rat.QModEq (p ^ 3)
      (∏ i ∈ Finset.range n, (1 - 4 * (p : ℚ) ^ 2 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) 1 := by
    have hRewrite : (∏ i ∈ Finset.range n, (1 - 4 * (p : ℚ) ^ 2 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) =
        ∏ i ∈ Finset.range n, (1 + ((p ^ 2 : ℕ) : ℚ) * (-4 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) := by
      refine Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hRewrite]
    have haInt : ∀ i ∈ Finset.range n,
        Rat.IsModIntegral (p ^ 2) (-4 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) := by
      intro i hi
      have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
      have hCop : ((i + 1) ^ 2).Coprime (p ^ 2) :=
        (((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2).pow_right 2
      refine ((Rat.isModIntegral_intCast (p ^ 2) (-4)).congr (by norm_num)).mul ?_
      rw [show ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = (1 : ℚ) / (((i + 1) ^ 2 : ℕ) : ℚ) by push_cast; ring]
      exact (Rat.isModIntegral_one (p ^ 2)).div_natCast (pow_ne_zero 2 (by omega)) hCop
    have hSqMod := (Rat.qModEq_prod_one_add_mul_prime_sq (Finset.range n) _ haInt).of_dvd
      (d := p ^ 3) ⟨p, by ring⟩
    refine hSqMod.trans ?_
    have hSumEq : (∑ i ∈ Finset.range n, (-4 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) =
        -4 * quadraticHarmonic n := by
      rw [quadraticHarmonic_def, Finset.mul_sum]
    rw [hSumEq]
    have hQuad0 : Rat.QModEq (p ^ 3) (((p ^ 2 : ℕ) : ℚ) * (-4 * quadraticHarmonic n)) 0 := by
      have hScaled := (pow_one p ▸ quadraticHarmonic_half_pred_prime_modEq_zero hp5
        |>.mul_prime_pow_modulus (k := 2) (m := 1) (le_refl 1))
      have hInt4 : Rat.IsModIntegral (p ^ 3) (-4 : ℚ) :=
        (Rat.isModIntegral_intCast (p ^ 3) (-4)).congr (by norm_num)
      exact (hScaled.mul_left hInt4).congr (by dsimp only [n]; push_cast; ring) (by ring)
    exact ((Rat.QModEq.refl (p ^ 3) 1).add hQuad0).congr rfl (by ring)
  have hFactor2 : Rat.QModEq (p ^ 3)
      (∏ i ∈ Finset.range n, (1 - 3 * (p : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹))
      (1 - 3 * (p : ℚ) * harmonic n + (9 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2) := by
    have hRewrite : (∏ i ∈ Finset.range n, (1 - 3 * (p : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹)) =
        ∏ i ∈ Finset.range n, (1 + (p : ℚ) * (-3 * ((i + 1 : ℕ) : ℚ)⁻¹)) := by
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hRewrite]
    have haInt : ∀ i ∈ Finset.range n, Rat.IsModIntegral p (-3 * ((i + 1 : ℕ) : ℚ)⁻¹) := by
      intro i hi
      have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
      have hCop : (i + 1).Coprime p :=
        (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := Nat.le_of_dvd (by omega) hd; omega).symm
      have hc : Rat.IsModIntegral p (-3 : ℚ) :=
        (Rat.isModIntegral_intCast p (-3)).congr (by norm_num)
      exact hc.mul (((Rat.isModIntegral_one p).div_natCast (by omega) hCop).congr (one_div _))
    have hCube := Rat.qModEq_prod_one_add_mul_prime_cube hCop2 (Finset.range n) _ haInt
    have hSum1 : (∑ i ∈ Finset.range n, (-3 * ((i + 1 : ℕ) : ℚ)⁻¹)) = -3 * harmonic n := by
      unfold harmonic; rw [Finset.mul_sum]
    have hSum2 : (∑ i ∈ Finset.range n, (-3 * ((i + 1 : ℕ) : ℚ)⁻¹) ^ 2) =
        9 * quadraticHarmonic n := by
      rw [quadraticHarmonic_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hSum1, hSum2] at hCube
    refine hCube.trans ?_
    have hInt92 : Rat.IsModIntegral (p ^ 3) (9 / 2 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 3) (k := 1) 9 (hCop2.pow_right 3)).congr
        (by norm_num)
    have hQuad0 : Rat.QModEq (p ^ 3) ((9 / 2 : ℚ) * (p : ℚ) ^ 2 * quadraticHarmonic n) 0 := by
      have hScaled := (pow_one p ▸ quadraticHarmonic_half_pred_prime_modEq_zero hp5
        |>.mul_prime_pow_modulus (k := 2) (m := 1) (le_refl 1))
      exact (hScaled.mul_left hInt92).congr (by dsimp only [n]; ring) (by ring)
    exact ((Rat.QModEq.refl (p ^ 3)
      (1 - 3 * (p : ℚ) * harmonic n + (9 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2)).sub
      hQuad0).congr (by ring) (by ring)
  have hF1Int : Rat.IsModIntegral (p ^ 3)
      (∏ i ∈ Finset.range n, (1 - 4 * (p : ℚ) ^ 2 * (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) :=
    hFactor1.isModIntegral_left (Rat.isModIntegral_one (p ^ 3))
  have hRHSInt : Rat.IsModIntegral (p ^ 3)
      (1 - 3 * (p : ℚ) * harmonic n + (9 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2) := by
    have hHn : Rat.IsModIntegral (p ^ 3) (harmonic n) :=
      (isModIntegral_harmonic_of_lt hp.out (by omega)).pow_right 3
    have h92 : Rat.IsModIntegral (p ^ 3) (9 / 2 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 3) (k := 1) 9 (hCop2.pow_right 3)).congr
        (by norm_num)
    have h3 : Rat.IsModIntegral (p ^ 3) (3 : ℚ) :=
      (Rat.isModIntegral_natCast (p ^ 3) 3).congr (by norm_num)
    exact ((Rat.isModIntegral_one _).sub
      ((h3.mul (Rat.isModIntegral_natCast _ p)).mul hHn)).add
      ((h92.mul ((Rat.isModIntegral_natCast _ p).pow 2)).mul (hHn.pow 2))
  have hProdMod := (hFactor1.mul hF1Int hRHSInt hFactor2).congr rfl (one_mul _)
  exact (hProdMod.mul_prime_pow_modulus (k := 1) (m := 3) (by omega)).congr
    (by ring) (by dsimp only [n]; ring)

/-- **Central factorial ratio supercongruence**: for any prime $p \ge 5$ and $n = (p - 1) / 2$,
$$\frac{(6n + 1)!}{(3n)!\,n!^3} \equiv p \cdot 2^{12n} \pmod{p^4}.$$ -/
theorem six_mul_add_one_factorial_div_modEq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ 4)
      ((((6 * ((p - 1) / 2) + 1).factorial : ℕ) : ℚ) /
        ((((3 * ((p - 1) / 2)).factorial : ℕ) : ℚ) *
          ((((p - 1) / 2).factorial : ℕ) : ℚ) ^ 3))
      ((p : ℚ) * (2 : ℚ) ^ (12 * ((p - 1) / 2))) := by
  refine (six_mul_add_one_factorial_div_modEq_harmonic hp5).trans ?_
  exact ((two_pow_twelve_half_modEq_harmonic (p := p) (by omega)).symm.mul_prime_pow_modulus
    (k := 1) (m := 3) (by omega)).congr (by ring) (by ring)

/-- Normalized form of the central factorial ratio supercongruence: for any prime $p \ge 5$,
$$2^{-6(p - 1)} \frac{(3p - 2)!}{\bigl(\frac{3(p - 1)}{2}\bigr)!\,\bigl(\frac{p - 1}{2}\bigr)!^3}
  \equiv p \pmod{p^4}.$$ -/
theorem three_prime_sub_two_factorial_div_modEq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ 4)
      (((2 : ℚ) ^ (6 * (p - 1)))⁻¹ *
        ((((3 * p - 2).factorial : ℕ) : ℚ) /
          ((((3 * (p - 1) / 2).factorial : ℕ) : ℚ) *
            ((((p - 1) / 2).factorial : ℕ) : ℚ) ^ 3)))
      (p : ℚ) := by
  set n := (p - 1) / 2
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have h6n : 3 * p - 2 = 6 * n + 1 := by omega
  have h3n : 3 * (p - 1) / 2 = 3 * n := by omega
  have h12n : 6 * (p - 1) = 12 * n := by omega
  rw [h6n, h3n, h12n]
  have hCop2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hInvInt : Rat.IsModIntegral (p ^ 4) (((2 : ℚ) ^ (12 * n))⁻¹) :=
    (Rat.isModIntegral_div_two_pow (M := p ^ 4) (k := 12 * n) 1 (hCop2.pow_right 4)).congr
      (by push_cast; exact one_div _)
  have hMul := (six_mul_add_one_factorial_div_modEq hp5).mul_left hInvInt
  have hPowNe : ((2 : ℚ) ^ (12 * n)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hMul.congr rfl (by dsimp only [n] at hPowNe ⊢; field_simp [hPowNe])

end NumberTheory
