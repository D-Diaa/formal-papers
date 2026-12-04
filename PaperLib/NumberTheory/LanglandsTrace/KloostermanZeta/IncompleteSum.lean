module

public import PaperLib.NumberTheory.LanglandsTrace.KloostermanZeta.Sharpness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Squarefree Composite Weil Bounds and Incomplete Modular Inverse Sums

Squarefree composite Weil Kloosterman bounds via Chinese-remainder squared-inverse twists,
Pólya–Vinogradov completion bounds for incomplete modular inverse sums, and `[Nontrivial]`
witnesses for `AddChar.SatisfiesDeligneHyperKloostermanBound`:

- Prime-modulus and squarefree composite Weil bounds
  $\|S(u, v; c)\| \le \tau(c)\,\sqrt{c}\,\sqrt{\gcd(|u|, |v|, c)}$ conditional on
  `AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar` at prime divisors.
- Incomplete modular inverse sums `ZMod.incompleteInverseSum`, discrete interval Fourier
  coefficients `ZMod.intervalFourierCoeff`, the discrete Fourier–Kloosterman completion identity
  `ZMod.incompleteInverseSum_eq_fourier_sum`, and the Pólya–Vinogradov bound
  $\|S_{\mathrm{inv}}(p; a, M, H)\| \le H / p + 2\sqrt{p}(1 + \log p)$.
- Positive and negative `[Nontrivial]` witnesses on `ZMod 3`.

## Main declarations

- `Int.norm_kloostermanSum_prime_le_two_mul_sqrt_of_not_dvd`, `Int.norm_kloostermanSum_prime_le`,
  `Int.norm_kloostermanSum_le_card_divisors_mul_sqrt_of_squarefree`.
- `ZMod.incompleteInverseSum`, `ZMod.intervalFourierCoeff`,
  `ZMod.incompleteInverseSum_eq_fourier_sum`,
  `ZMod.norm_incompleteInverseSum_le_of_satisfiesDeligne`.
- `AddChar.satisfiesDeligneHyperKloostermanBound_two_zmod_three`,
  `AddChar.not_satisfiesDeligneHyperKloostermanBound_zero_zmod_three`.
-/

public section

open Complex Finset

/-! ### 1. Squarefree composite Weil bound for integer Kloosterman sums -/

namespace Int

private lemma kloostermanSum_prime_of_dvd_right {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (hv : (p : ℤ) ∣ v) : kloostermanSum u v p = -1 := by
  have hpnd : ¬ p ∣ u.natAbs := fun h ↦ hu (Int.natCast_dvd.mpr h)
  rw [kloostermanSum_congr Int.ModEq.rfl (Int.modEq_zero_iff_dvd.mpr hv)]
  simpa [pow_one, pow_zero, hpnd] using kloostermanSum_zero_right_prime_pow_eq hp le_rfl u

/-- Prime-modulus non-degenerate Weil bound $\|S(u, v; p)\| \le 2\sqrt{p}$ when $p \nmid u$ or
$p \nmid v$ and $(\mathbb{F}_p, 2, \psi_p)$ satisfies Deligne's bound. -/
theorem norm_kloostermanSum_prime_le_two_mul_sqrt_of_not_dvd (p : ℕ) [Fact p.Prime]
    (hWeil : AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar) {u v : ℤ}
    (huv : ¬ (p : ℤ) ∣ u ∨ ¬ (p : ℤ) ∣ v) :
    ‖kloostermanSum u v p‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_lt.le)
  by_cases hu : (p : ℤ) ∣ u
  · rw [kloostermanSum_comm,
      kloostermanSum_prime_of_dvd_right hp (huv.resolve_left (not_not.mpr hu)) hu,
      norm_neg, norm_one]; linarith
  · by_cases hv : (p : ℤ) ∣ v
    · rw [kloostermanSum_prime_of_dvd_right hp hu hv, norm_neg, norm_one]; linarith
    · let u₀ : (ZMod p)ˣ := Units.mk0 (u : ZMod p) fun h0 ↦
        hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0)
      let v₀ : (ZMod p)ˣ := Units.mk0 (v : ZMod p) fun h0 ↦
        hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h0)
      have heq : kloostermanSum u v p =
          AddChar.hyperKloostermanSum ZMod.stdAddChar 2 (u₀ * v₀) := by
        rw [← ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum p u v,
          show (u : ZMod p) = (u₀ : ZMod p) from rfl, show (v : ZMod p) = (v₀ : ZMod p) from rfl,
          AddChar.kloostermanSum_unit_left, AddChar.hyperKloostermanSum_two, Units.val_mul]
      rw [heq]; rw [AddChar.satisfiesDeligneHyperKloostermanBound_iff] at hWeil
      have hbound := hWeil (u₀ * v₀)
      rwa [ZMod.card p, Nat.cast_ofNat, show (p : ℝ) ^ ((2 - 1 : ℝ) / 2) = Real.sqrt (p : ℝ) by
        rw [Real.sqrt_eq_rpow]; congr 1; norm_num] at hbound

/-- Full prime-modulus Weil bound $\|S(u, v; p)\| \le 2\sqrt{p}\sqrt{\gcd(|u|, |v|, p)}$. -/
theorem norm_kloostermanSum_prime_le (p : ℕ) [Fact p.Prime]
    (hWeil : AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar)
    (u v : ℤ) :
    ‖kloostermanSum u v p‖ ≤
      2 * Real.sqrt (p : ℝ) * Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs p) : ℝ) := by
  have hp : p.Prime := Fact.out
  by_cases huv : ¬ (p : ℤ) ∣ u ∨ ¬ (p : ℤ) ∣ v
  · have hgcd_pos : 1 ≤ Nat.gcd u.natAbs (Nat.gcd v.natAbs p) :=
      Nat.pos_of_ne_zero fun h0 ↦
        hp.ne_zero (Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp h0).2).2
    exact (norm_kloostermanSum_prime_le_two_mul_sqrt_of_not_dvd p hWeil huv).trans
      ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
        (Real.one_le_sqrt.mpr (by exact_mod_cast hgcd_pos)) (by positivity)))
  · push Not at huv; obtain ⟨hu, hv⟩ := huv
    have htot := norm_kloostermanSum_le_totient u v p
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at htot
    rw [Nat.gcd_eq_right (Int.natCast_dvd.mp hv), Nat.gcd_eq_right (Int.natCast_dvd.mp hu),
      mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg p)]
    linarith [show (0 : ℝ) < p by exact_mod_cast hp.pos]

private lemma gcd_mul_sq_of_modEq_one {m c : ℕ} {mbar : ℤ}
    (h : (m : ℤ) * mbar ≡ 1 [ZMOD (c : ℤ)]) (u v : ℤ) :
    Nat.gcd u.natAbs (Nat.gcd (v * mbar ^ 2).natAbs c) = Nat.gcd u.natAbs (Nat.gcd v.natAbs c) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hcop : mbar.natAbs.Coprime c := by
    simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp (⟨m, -k, by linarith⟩ : IsCoprime mbar c)
  rw [Int.natAbs_mul, Int.natAbs_pow, mul_comm v.natAbs,
    (hcop.pow_left 2).gcd_mul_left_cancel v.natAbs]

/-- **Squarefree Composite Weil Bound**: if $c$ is squarefree and every prime divisor $p \mid c$
satisfies `AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar`, then
$\|S(u, v; c)\| \le \tau(c)\,\sqrt{c}\,\sqrt{\gcd(|u|, |v|, c)}$ for all $u, v \in \mathbb{Z}$. -/
theorem norm_kloostermanSum_le_card_divisors_mul_sqrt_of_squarefree {c : ℕ} (hc : Squarefree c)
    (hWeil : ∀ (p : ℕ) [Fact p.Prime], p ∣ c →
      AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar)
    (u v : ℤ) :
    ‖kloostermanSum u v c‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (c : ℝ) *
        Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs c) : ℝ) := by
  induction c using Nat.strongRecOn generalizing u v with
  | ind c ih =>
    by_cases hc1 : c = 1
    · subst hc1; simpa using norm_kloostermanSum_le u v 1
    · set p := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc1
      let hpFact : Fact p.Prime := ⟨hp⟩
      obtain ⟨d, hd_eq⟩ := Nat.minFac_dvd c
      have hd_sf : Squarefree d := hc.squarefree_of_dvd ⟨p, by rw [hd_eq, mul_comm]⟩
      have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦
        hp.not_isUnit (hc p ⟨k, by rw [hd_eq, hk, mul_assoc]⟩)
      have hd_lt : d < c := by nlinarith [Nat.pos_of_ne_zero hd_sf.ne_zero, hp.two_le]
      have h₁ : (d : ℤ) * Nat.gcdA d p ≡ 1 [ZMOD (p : ℤ)] := by
        simpa [hcop.symm.gcd_eq_one] using Int.gcd_a_modEq d p
      have h₂ : (p : ℤ) * Nat.gcdA p d ≡ 1 [ZMOD (d : ℤ)] := by
        simpa [hcop.gcd_eq_one] using Int.gcd_a_modEq p d
      have hgcd_mul : Nat.gcd u.natAbs (Nat.gcd v.natAbs (p * d)) =
          Nat.gcd u.natAbs (Nat.gcd v.natAbs p) * Nat.gcd u.natAbs (Nat.gcd v.natAbs d) := by
        rw [← Nat.gcd_assoc, ← Nat.gcd_assoc, ← Nat.gcd_assoc]
        exact Nat.Coprime.gcd_mul (u.natAbs.gcd v.natAbs) hcop
      have hmaj_mul :
          ((p * d).divisors.card : ℝ) * Real.sqrt ((p * d : ℕ) : ℝ) *
              Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs (p * d)) : ℝ) =
            ((p.divisors.card : ℝ) * Real.sqrt (p : ℝ) *
                Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs p) : ℝ)) *
              ((d.divisors.card : ℝ) * Real.sqrt (d : ℝ) *
                Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs d) : ℝ)) := by
        rw [hcop.card_divisors_mul, hgcd_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      rw [hd_eq, kloostermanSum_mul_of_coprime_sq hcop h₁ h₂ u v, norm_mul, hmaj_mul]
      have hbp := norm_kloostermanSum_prime_le p (hWeil p (hd_eq ▸ dvd_mul_right p d))
        u (v * (Nat.gcdA d p) ^ 2)
      have hbd := ih d hd_lt hd_sf (fun q _ hqd ↦ hWeil q (hqd.trans (hd_eq ▸ dvd_mul_left d p)))
        u (v * (Nat.gcdA p d) ^ 2)
      rw [gcd_mul_sq_of_modEq_one h₁] at hbp; rw [gcd_mul_sq_of_modEq_one h₂] at hbd
      rw [show (p.divisors.card : ℝ) = 2 by rw [hp.divisors, card_pair hp.one_lt.ne]; norm_num]
      exact mul_le_mul hbp hbd (norm_nonneg _) (by positivity)

end Int

/-! ### 2. Incomplete modular inverse sums and Pólya–Vinogradov completion bound -/

namespace ZMod

/-- Incomplete modular inverse sum
$S_{\mathrm{inv}}(p; a, M, H) = \sum_{M + 1 \le x \le M + H,\, p \nmid x} \psi_p(a x^{-1})$. -/
noncomputable def incompleteInverseSum (p : ℕ) [NeZero p] (a M : ℤ) (H : ℕ) : ℂ :=
  ∑ x ∈ (Icc (M + 1) (M + (H : ℤ))).filter (fun x : ℤ ↦ ¬ (p : ℤ) ∣ x),
    ZMod.stdAddChar ((a : ZMod p) * (x : ZMod p)⁻¹)

/-- Defining sum expansion for `ZMod.incompleteInverseSum`. -/
theorem incompleteInverseSum_def (p : ℕ) [NeZero p] (a M : ℤ) (H : ℕ) :
    incompleteInverseSum p a M H =
      ∑ x ∈ (Icc (M + 1) (M + (H : ℤ))).filter (fun x : ℤ ↦ ¬ (p : ℤ) ∣ x),
        ZMod.stdAddChar ((a : ZMod p) * (x : ZMod p)⁻¹) := by rfl

/-- The empty-interval incomplete modular inverse sum ($H = 0$) vanishes. -/
@[simp, grind =]
theorem incompleteInverseSum_zero (p : ℕ) [NeZero p] (a M : ℤ) :
    incompleteInverseSum p a M 0 = 0 := by simp [incompleteInverseSum_def]

/-- Discrete Fourier coefficient $\widehat{\mathbf{1}}_{M, H}(h) = \sum_{y=M+1}^{M+H} \psi_p(-h y)$
of the interval $[M + 1, M + H]$ modulo $p \ge 1$. -/
noncomputable def intervalFourierCoeff (p : ℕ) [NeZero p] (M : ℤ) (H : ℕ) (h : ZMod p) : ℂ :=
  ∑ y ∈ Icc (M + 1) (M + (H : ℤ)), ZMod.stdAddChar (-(h * (y : ZMod p)))

/-- Defining sum expansion for `ZMod.intervalFourierCoeff`. -/
theorem intervalFourierCoeff_def (p : ℕ) [NeZero p] (M : ℤ) (H : ℕ) (h : ZMod p) :
    intervalFourierCoeff p M H h =
      ∑ y ∈ Icc (M + 1) (M + (H : ℤ)), ZMod.stdAddChar (-(h * (y : ZMod p))) := by rfl

/-- Zero-frequency evaluation $\widehat{\mathbf{1}}_{M, H}(0) = H$ of
`ZMod.intervalFourierCoeff`. -/
@[simp, grind =]
theorem intervalFourierCoeff_zero (p : ℕ) [NeZero p] (M : ℤ) (H : ℕ) :
    intervalFourierCoeff p M H 0 = (H : ℂ) := by
  rw [intervalFourierCoeff_def]
  have hcard : #(Icc (M + 1) (M + (H : ℤ))) = H := by rw [Int.card_Icc]; omega
  simp [hcard]

/-- The discrete Fourier coefficient of an empty interval ($H = 0$) vanishes. -/
@[simp, grind =]
theorem intervalFourierCoeff_zero_length (p : ℕ) [NeZero p] (M : ℤ) (h : ZMod p) :
    intervalFourierCoeff p M 0 h = 0 := by simp [intervalFourierCoeff_def]

private lemma sum_kloostermanSum_mul_stdAddChar_eq (p : ℕ) [Fact p.Prime] (a y : ℤ) :
    (∑ h : ZMod p, ZMod.stdAddChar (-(h * (y : ZMod p))) *
        AddChar.kloostermanSum ZMod.stdAddChar h (a : ZMod p)) =
      if (p : ℤ) ∣ y then 0 else (p : ℂ) * ZMod.stdAddChar ((a : ZMod p) * (y : ZMod p)⁻¹) := by
  have horth : ∀ z : ZMod p,
      (∑ h : ZMod p, ZMod.stdAddChar (h * z)) = if z = 0 then (p : ℂ) else 0 := fun z ↦ by
    simp_rw [← stdExpChar_eq_stdAddChar p, mul_comm _ z]; exact sum_stdExpChar_mul p z
  have hswap : (∑ h : ZMod p, ZMod.stdAddChar (-(h * (y : ZMod p))) *
        AddChar.kloostermanSum ZMod.stdAddChar h (a : ZMod p)) =
      ∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((a : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
        ∑ h : ZMod p, ZMod.stdAddChar (h * ((u : ZMod p) - (y : ZMod p))) := by
    simp only [AddChar.kloostermanSum_def]; simp_rw [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun h _ ↦ by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  rw [hswap]; simp_rw [horth]
  by_cases hy : (p : ℤ) ∣ y
  · rw [ite_eq_left hy, (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hy]
    simp only [sub_zero, Units.ne_zero, ↓reduceIte, mul_zero, sum_const_zero]
  · rw [ite_eq_right hy]
    let u₀ : (ZMod p)ˣ := Units.mk0 (y : ZMod p) fun h0 ↦
      hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0)
    rw [sum_eq_single u₀]
    · have hsub : (u₀ : ZMod p) - (y : ZMod p) = 0 := sub_self _
      have hinv : ((u₀⁻¹ : (ZMod p)ˣ) : ZMod p) = (y : ZMod p)⁻¹ := Units.val_inv_eq_inv_val u₀
      rw [hsub, ite_eq_left rfl, hinv, mul_comm]
    · intro u _ hu
      have hne : (u : ZMod p) - (y : ZMod p) ≠ 0 := fun h0 ↦ hu (Units.ext (sub_eq_zero.mp h0))
      rw [ite_eq_right hne, mul_zero]
    · intro hu; exact False.elim (hu (mem_univ u₀))

/-- **Discrete Fourier–Kloosterman Completion Identity**: for any prime $p$, $a, M \in \mathbb{Z}$,
and $H \in \mathbb{N}$,
$S_{\mathrm{inv}}(p; a, M, H) = \frac{1}{p} \sum_{h \in \mathbb{Z}/p\mathbb{Z}}
\widehat{\mathbf{1}}_{M, H}(h)\,K(\psi_p; h, a)$. -/
theorem incompleteInverseSum_eq_fourier_sum (p : ℕ) [Fact p.Prime] (a M : ℤ) (H : ℕ) :
    incompleteInverseSum p a M H =
      (1 / (p : ℂ)) * ∑ h : ZMod p,
        intervalFourierCoeff p M H h * AddChar.kloostermanSum ZMod.stdAddChar h (a : ZMod p) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  suffices hmul : (p : ℂ) * incompleteInverseSum p a M H =
      ∑ h : ZMod p, intervalFourierCoeff p M H h *
        AddChar.kloostermanSum ZMod.stdAddChar h (a : ZMod p) by
    rw [← hmul, ← mul_assoc, one_div_mul_cancel hp_ne, one_mul]
  rw [incompleteInverseSum_def]; simp_rw [intervalFourierCoeff_def, sum_mul]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_kloostermanSum_mul_stdAddChar_eq p a y]
  by_cases hy : (p : ℤ) ∣ y
  · rw [ite_eq_right (not_not.mpr hy), ite_eq_left hy, mul_zero]
  · rw [ite_eq_left hy, ite_eq_right hy]

private lemma norm_intervalFourierCoeff_le_inv_sin {p h : ℕ} [NeZero p] (hh1 : 1 ≤ h)
    (hhp : h ≤ p - 1) (M : ℤ) (H : ℕ) :
    ‖intervalFourierCoeff p M H (h : ZMod p)‖ ≤ (Real.sin (Real.pi * (h : ℝ) / p))⁻¹ := by
  have hp2 : 2 ≤ p := by have := NeZero.ne p; omega
  have hθ_pos : 0 < Real.pi * (h : ℝ) / p := by
    have : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
    have : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ_lt : Real.pi * (h : ℝ) / p < Real.pi := by
    have hhp_lt : (h : ℝ) < p := by exact_mod_cast (by omega : h < p)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi * (h : ℝ) / p) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  let ζ : ℂ := ZMod.stdAddChar (-(h : ZMod p))
  have hnorm1 : ∀ x : ZMod p, ‖ZMod.stdAddChar x‖ = 1 := fun x ↦ by
    rw [← stdExpChar_eq_stdAddChar p x, norm_stdExpChar]
  have hreindex : intervalFourierCoeff p M H (h : ZMod p) =
      ZMod.stdAddChar (-((h : ZMod p) * ((M + 1 : ℤ) : ZMod p))) * ∑ k ∈ range H, ζ ^ k := by
    rw [intervalFourierCoeff_def, mul_sum]
    refine (sum_nbij (fun k : ℕ ↦ M + 1 + (k : ℤ))
      (fun k hk ↦ by rw [mem_range] at hk; rw [mem_Icc]; omega)
      (fun k₁ _ k₂ _ heq ↦ by dsimp only at heq; omega)
      (fun y hy ↦ by
        rw [mem_coe, mem_Icc] at hy
        exact ⟨(y - (M + 1)).toNat, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩)
      fun k _ ↦ ?_).symm
    dsimp only [ζ]; rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1; push_cast; ring
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    dsimp only [ζ] at h1; rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have hdvd : p ∣ h :=
      (ZMod.natCast_eq_zero_iff h p).mp (neg_eq_zero.mp (ZMod.injective_stdAddChar h1))
    have := Nat.le_of_dvd hh1 hdvd; omega
  have hdenom : ‖ζ - 1‖ = 2 * Real.sin (Real.pi * (h : ℝ) / p) := by
    have hstar : ζ = star (ZMod.stdAddChar (h : ZMod p)) := by
      dsimp only [ζ]
      rw [← stdExpChar_eq_stdAddChar p, ← stdExpChar_eq_stdAddChar p, star_stdExpChar]
    have hexp : ZMod.stdAddChar (h : ZMod p) =
        exp (I * ((2 * (Real.pi * (h : ℝ) / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast h, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hstar, ← star_one, ← star_sub, norm_star, hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑h / ↑p) / 2 = Real.pi * ↑h / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  rw [hreindex, norm_mul, hnorm1, one_mul, geom_sum_eq hζ_ne, norm_div, hdenom]
  have hnum : ‖ζ ^ H - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by
    dsimp only [ζ]; rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

private lemma sum_Icc_inv_sin_le {p : ℕ} (hp2 : 2 ≤ p) :
    ∑ h ∈ Icc 1 (p - 1), (Real.sin (Real.pi * (h : ℝ) / p))⁻¹ ≤
      (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsplit : Icc 1 (p - 1) = Icc 1 (p / 2) ∪ Icc (p / 2 + 1) (p - 1) := by
    ext h; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (p / 2)) (Icc (p / 2 + 1) (p - 1)) :=
    Finset.disjoint_left.mpr fun h h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
  have hup : ∑ h ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * (h : ℝ) / p))⁻¹ ≤
      ∑ b ∈ Icc 1 (p / 2), (Real.sin (Real.pi * (b : ℝ) / p))⁻¹ := by
    have hbij : ∑ h ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * (h : ℝ) / p))⁻¹ =
        ∑ b ∈ Icc 1 (p - 1 - p / 2), (Real.sin (Real.pi * (b : ℝ) / p))⁻¹ :=
      Finset.sum_nbij (p - ·) (fun h hh ↦ by simp only [mem_Icc] at hh ⊢; omega)
        (fun h₁ hh₁ h₂ hh₂ hEq ↦ by simp only [mem_coe, mem_Icc] at hh₁ hh₂; dsimp at hEq; omega)
        (fun b hb ↦ ⟨p - b, by simp only [mem_coe, mem_Icc] at hb ⊢; omega, by
          simp only [mem_coe, mem_Icc] at hb; dsimp; omega⟩)
        fun h hh ↦ by
          simp only [mem_Icc] at hh
          rw [show Real.pi * ((p - h : ℕ) : ℝ) / p = Real.pi - Real.pi * (h : ℝ) / p by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [mem_Icc] at hb ⊢; omega) fun b hb _ ↦ ?_
    simp only [mem_Icc] at hb
    have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])))
  have hjord : ∑ h ∈ Icc 1 (p / 2), (Real.sin (Real.pi * (h : ℝ) / p))⁻¹ ≤
      ∑ h ∈ Icc 1 (p / 2), (p : ℝ) / (2 * (h : ℝ)) := sum_le_sum fun h hh ↦ by
    simp only [mem_Icc] at hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    have h2hp : 2 * (h : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * h ≤ p)
    have hx2 : Real.pi * (h : ℝ) / p ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    have hs : 2 * (h : ℝ) / p ≤ Real.sin (Real.pi * (h : ℝ) / p) := by
      linarith [Real.mul_le_sin (by positivity) hx2,
        show 2 / Real.pi * (Real.pi * (h : ℝ) / p) = 2 * (h : ℝ) / p by
          field_simp [Real.pi_ne_zero]]
    simpa only [inv_div] using inv_anti₀ (by positivity) hs
  have hp2_ge1 : 1 ≤ p / 2 := by omega
  have hlog_le : Real.log ((p / 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hp2_ge1) (by exact_mod_cast Nat.div_le_self p 2)
  have hharm : ∑ h ∈ Icc 1 (p / 2), (h : ℝ)⁻¹ ≤ 1 + Real.log ((p / 2 : ℕ) : ℝ) := by
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log (p / 2)
  calc ∑ h ∈ Icc 1 (p - 1), (Real.sin (Real.pi * (h : ℝ) / p))⁻¹
    _ = (∑ h ∈ Icc 1 (p / 2), _) + ∑ h ∈ Icc (p / 2 + 1) (p - 1), _ := by
        rw [hsplit, sum_union hdisj]
    _ ≤ 2 * ∑ h ∈ Icc 1 (p / 2), (p : ℝ) / (2 * (h : ℝ)) := by linarith
    _ = (p : ℝ) * ∑ h ∈ Icc 1 (p / 2), (h : ℝ)⁻¹ := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (p : ℝ) * (1 + Real.log ((p / 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm hp_pos.le
    _ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := by gcongr

private lemma sum_zmod_eq_zero_add_sum_Icc {α : Type*} [AddCommMonoid α] (p : ℕ) [NeZero p]
    (f : ZMod p → α) : (∑ h : ZMod p, f h) = f 0 + ∑ k ∈ Icc 1 (p - 1), f (k : ZMod p) := by
  have hbij : (∑ h : ZMod p, f h) = ∑ k ∈ range p, f (k : ZMod p) :=
    sum_bij (fun h _ ↦ h.val) (fun h _ ↦ mem_range.mpr (ZMod.val_lt h))
      (fun _ _ _ _ heq ↦ ZMod.val_injective p heq)
      (fun k hk ↦ ⟨(k : ZMod p), mem_univ _,
        by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hk)]⟩)
      (fun h _ ↦ by rw [ZMod.natCast_zmod_val])
  have hrange : range p = insert 0 (Icc 1 (p - 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; have := NeZero.pos p; omega
  rw [hbij, hrange, sum_insert (by simp), Nat.cast_zero]

/-- **Pólya–Vinogradov Completion Bound for Incomplete Modular Inverse Sums**: for a prime $p$
satisfying `AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar`, any
$a \in \mathbb{Z}$ with $p \nmid a$, $M \in \mathbb{Z}$, and $H \in \mathbb{N}$,
$\|S_{\mathrm{inv}}(p; a, M, H)\| \le \frac{H}{p} + 2\sqrt{p}(1 + \log p)$. -/
theorem norm_incompleteInverseSum_le_of_satisfiesDeligne (p : ℕ) [Fact p.Prime]
    (hWeil : AddChar.SatisfiesDeligneHyperKloostermanBound (ZMod p) 2 ZMod.stdAddChar) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (M : ℤ) (H : ℕ) :
    ‖incompleteInverseSum p a M H‖ ≤
      (H : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha_ne : (a : ZMod p) ≠ 0 := fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have h0 : ‖intervalFourierCoeff p M H 0 *
      AddChar.kloostermanSum ZMod.stdAddChar (0 : ZMod p) (a : ZMod p)‖ = (H : ℝ) := by
    rw [intervalFourierCoeff_zero, AddChar.kloostermanSum_zero_left
      (AddChar.IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p)) ha_ne,
      mul_neg_one, norm_neg, Complex.norm_natCast]
  have htail : ‖∑ h ∈ Icc 1 (p - 1), intervalFourierCoeff p M H (h : ZMod p) *
        AddChar.kloostermanSum ZMod.stdAddChar (h : ZMod p) (a : ZMod p)‖ ≤
      ((p : ℝ) * (1 + Real.log (p : ℝ))) * (2 * Real.sqrt (p : ℝ)) := by
    calc ‖∑ h ∈ Icc 1 (p - 1), intervalFourierCoeff p M H (h : ZMod p) *
            AddChar.kloostermanSum ZMod.stdAddChar (h : ZMod p) (a : ZMod p)‖
      _ ≤ ∑ h ∈ Icc 1 (p - 1),
            (Real.sin (Real.pi * (h : ℝ) / p))⁻¹ * (2 * Real.sqrt (p : ℝ)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun h hh ↦ ?_)
          rw [norm_mul]
          have hh_mem := mem_Icc.mp hh
          have hinv := norm_intervalFourierCoeff_le_inv_sin hh_mem.1 hh_mem.2 M H
          have hkl_le : ‖AddChar.kloostermanSum ZMod.stdAddChar (h : ZMod p) (a : ZMod p)‖ ≤
              2 * Real.sqrt (p : ℝ) := by
            rw [show AddChar.kloostermanSum ZMod.stdAddChar (h : ZMod p) (a : ZMod p) =
              Int.kloostermanSum (h : ℤ) a p by
                simpa using ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum p (h : ℤ) a]
            exact Int.norm_kloostermanSum_prime_le_two_mul_sqrt_of_not_dvd p hWeil (Or.inr ha)
          exact mul_le_mul hinv hkl_le (norm_nonneg _) ((norm_nonneg _).trans hinv)
      _ = (∑ h ∈ Icc 1 (p - 1), (Real.sin (Real.pi * (h : ℝ) / p))⁻¹) *
            (2 * Real.sqrt (p : ℝ)) := (sum_mul _ _ _).symm
      _ ≤ ((p : ℝ) * (1 + Real.log (p : ℝ))) * (2 * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_Icc_inv_sin_le hp.two_le) (by positivity)
  rw [incompleteInverseSum_eq_fourier_sum p a M H, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, sum_zmod_eq_zero_add_sum_Icc p]
  calc 1 / (p : ℝ) * ‖intervalFourierCoeff p M H 0 *
          AddChar.kloostermanSum ZMod.stdAddChar 0 (a : ZMod p) +
        ∑ h ∈ Icc 1 (p - 1), intervalFourierCoeff p M H (h : ZMod p) *
          AddChar.kloostermanSum ZMod.stdAddChar (h : ZMod p) (a : ZMod p)‖
    _ ≤ 1 / (p : ℝ) *
          ((H : ℝ) + ((p : ℝ) * (1 + Real.log (p : ℝ))) * (2 * Real.sqrt (p : ℝ))) :=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by linarith [h0, htail])) (by positivity)
    _ = (H : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
        field_simp [hp_pos.ne']

end ZMod

/-! ### 3. `[Nontrivial]` witnesses for `AddChar.SatisfiesDeligneHyperKloostermanBound` -/

namespace AddChar

/-- Positive `[Nontrivial]` witness: on `ZMod 3`, $(E, 2, \psi_3)$ satisfies
`AddChar.SatisfiesDeligneHyperKloostermanBound`, activating the composite Weil bound at $c = 3$
and the Pólya–Vinogradov inverse bound at $p = 3$. -/
theorem satisfiesDeligneHyperKloostermanBound_two_zmod_three :
    ∃ _ : Fact (Nat.Prime 3),
      Nontrivial (ZMod 3) ∧
        SatisfiesDeligneHyperKloostermanBound (ZMod 3) 2 ZMod.stdAddChar ∧
        (∀ u v : ℤ,
          ‖Int.kloostermanSum u v 3‖ ≤
            2 * Real.sqrt 3 * Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs 3) : ℝ)) ∧
        (∀ M : ℤ, ∀ H : ℕ,
          ‖ZMod.incompleteInverseSum 3 1 M H‖ ≤
            (H : ℝ) / 3 + 2 * Real.sqrt 3 * (1 + Real.log 3)) := by
  let hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdel : SatisfiesDeligneHyperKloostermanBound (ZMod 3) 2 ZMod.stdAddChar := by
    rw [satisfiesDeligneHyperKloostermanBound_iff]; intro a
    rw [hyperKloostermanSum_two, ZMod.card 3]; push_cast
    rw [show (3 : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt 3 by
      rw [Real.sqrt_eq_rpow]; congr 1; norm_num]
    have htri := norm_kloostermanSum_le_card_units (ZMod.stdAddChar (N := 3)) 1 (a : ZMod 3)
    rw [show Fintype.card (ZMod 3)ˣ = 2 by decide, Nat.cast_ofNat] at htri
    linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
  refine ⟨hp, inferInstance, hdel, Int.norm_kloostermanSum_prime_le 3 hdel, fun M H ↦ ?_⟩
  simpa using ZMod.norm_incompleteInverseSum_le_of_satisfiesDeligne 3 hdel
    (by decide : ¬ (3 : ℤ) ∣ 1) M H

/-- Negative `[Nontrivial]` witness: on `ZMod 3`, $(E, 0, \psi_3)$ violates
`AddChar.SatisfiesDeligneHyperKloostermanBound` because $\mathrm{Kl}_0(\psi_3; 1) = 1 > 0$. -/
theorem not_satisfiesDeligneHyperKloostermanBound_zero_zmod_three :
    ∃ _ : Fact (Nat.Prime 3),
      Nontrivial (ZMod 3) ∧
        ¬ SatisfiesDeligneHyperKloostermanBound (ZMod 3) 0 ZMod.stdAddChar := by
  let hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨hp, inferInstance, fun h ↦ ?_⟩
  rw [satisfiesDeligneHyperKloostermanBound_iff] at h
  have h1 := h 1
  rw [hyperKloostermanSum_zero, ite_eq_left rfl, norm_one, Nat.cast_zero, zero_mul] at h1
  linarith

end AddChar

end
