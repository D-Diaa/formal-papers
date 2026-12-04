module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import PaperLib.NumberTheory.ExponentialSum.PerelmuterSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Normalized Complete Modular Power Sums, CRT Multiplicativity, and Hua's Bound

This module develops the arithmetic and analytic theory of normalized complete modular power sums
$G_k(q, a) := q^{-1} S_k(q, a) = q^{-1} \sum_{r=1}^q e(a r^k / q)$ and generalized
Waring--Ramanujan sums $A_c(q, N)$ under standard Lean axioms: basic API and `ZMod` identification,
CRT
multiplicativity and reality, sharp prime Gauss-sum bounds via
`ZMod.norm_sum_mulChar_mul_stdAddChar_eq_sqrt`, unramified and ramified prime-power reductions,
Hua's global bound $|G_k(q, a)| \le C_{k, \varepsilon} q^{\varepsilon - 1/k}$, and concrete
witnesses.

## Main declarations

- `CircleMethod.gaussPowerSum`, `CircleMethod.gaussPowerSum_def`,
  `CircleMethod.completeModSum_one_mod`, `CircleMethod.gaussPowerSum_zero_mod`,
  `CircleMethod.gaussPowerSum_one_mod`, `CircleMethod.gaussPowerSum_zero_num`,
  `CircleMethod.norm_gaussPowerSum_le_one`, `CircleMethod.gaussPowerSum_add_mul`,
  `CircleMethod.star_gaussPowerSum`, `CircleMethod.gaussPowerSum_neg`,
  `CircleMethod.completeModSum_eq_sum_zmod`, `CircleMethod.gaussPowerSum_mul_cancel`,
  `CircleMethod.gaussPowerSum_mul_pow_of_coprime`.
- `CircleMethod.completeModSum_mul_of_coprime`, `CircleMethod.gaussPowerSum_mul_of_coprime`,
  `CircleMethod.genWaringRamanujanSum`, `CircleMethod.genWaringRamanujanSum_one`,
  `CircleMethod.genWaringRamanujanSum_mul_of_coprime`,
  `CircleMethod.genWaringRamanujanSum_im_eq_zero`.
- `CircleMethod.norm_completeModSum_prime_le`, `CircleMethod.norm_gaussPowerSum_prime_le`.
- `CircleMethod.completeModSum_prime_pow_of_not_dvd_of_le`,
  `CircleMethod.gaussPowerSum_prime_pow_reduction_of_not_dvd`,
  `CircleMethod.norm_gaussPowerSum_prime_pow_le_rpow_of_not_dvd`,
  `CircleMethod.norm_gaussPowerSum_prime_pow_mul_add_one_le_of_not_dvd`,
  `CircleMethod.norm_gaussPowerSum_prime_pow_le_of_not_dvd`,
  `CircleMethod.gaussPowerSum_prime_pow_reduction`,
  `CircleMethod.norm_gaussPowerSum_prime_pow_le`.
- `CircleMethod.exists_norm_gaussPowerSum_le`, `CircleMethod.gaussPowerSum_two_one_one`,
  `CircleMethod.completeModSum_two_three_one`, `CircleMethod.norm_completeModSum_two_three_one`,
  `CircleMethod.norm_gaussPowerSum_two_three_one`.
-/

public section

namespace CircleMethod

/-! ### 1. Normalized complete modular power sums and `ZMod` identification -/

/-- Normalized complete modular power sum
$G_k(q, a) = q^{-1} S_k(q, a) = q^{-1} \sum_{r=1}^q e(a r^k / q)$. -/
noncomputable def gaussPowerSum (k q : ℕ) (a : ℤ) : ℂ := (q : ℂ)⁻¹ * completeModSum k q a

/-- Definitional equality for `CircleMethod.gaussPowerSum`. -/
theorem gaussPowerSum_def (k q : ℕ) (a : ℤ) :
    gaussPowerSum k q a = (q : ℂ)⁻¹ * completeModSum k q a := by rfl

/-- At modulus $q = 1$, `CircleMethod.completeModSum` equals $1$. -/
@[simp, grind =] theorem completeModSum_one_mod (k : ℕ) (a : ℤ) :
    completeModSum k 1 a = 1 := by simp [completeModSum_def]

/-- At modulus $q = 0$, `CircleMethod.gaussPowerSum` vanishes. -/
@[simp, grind =] theorem gaussPowerSum_zero_mod (k : ℕ) (a : ℤ) :
    gaussPowerSum k 0 a = 0 := by simp [gaussPowerSum_def]

/-- At modulus $q = 1$, `CircleMethod.gaussPowerSum` equals $1$. -/
@[simp, grind =] theorem gaussPowerSum_one_mod (k : ℕ) (a : ℤ) :
    gaussPowerSum k 1 a = 1 := by simp [gaussPowerSum_def]

/-- At numerator $a = 0$, `CircleMethod.gaussPowerSum k q 0` equals $0$ when $q = 0$ and $1$
otherwise. -/
@[simp, grind =] theorem gaussPowerSum_zero_num (k q : ℕ) :
    gaussPowerSum k q 0 = if q = 0 then 0 else 1 := by
  rw [gaussPowerSum_def, completeModSum_zero_num]; by_cases hq : q = 0 <;> simp [hq]

/-- Trivial triangle-inequality bound $|G_k(q, a)| \le 1$. -/
theorem norm_gaussPowerSum_le_one (k q : ℕ) (a : ℤ) : ‖gaussPowerSum k q a‖ ≤ 1 := by
  rw [gaussPowerSum_def, norm_mul, norm_inv, Complex.norm_natCast]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    exact (mul_le_mul_of_nonneg_left (norm_completeModSum_le k q a) (by positivity)).trans_eq
      (inv_mul_cancel₀ hq_pos.ne')

/-- Periodicity of `CircleMethod.completeModSum` in the numerator modulo $q$. -/
theorem completeModSum_add_mul (k q : ℕ) (a m : ℤ) :
    completeModSum k q (a + m * q) = completeModSum k q a := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    simp only [completeModSum_def]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [show ((a + m * q : ℤ) : ℝ) * (r : ℝ) ^ k / (q : ℝ) =
          (a : ℝ) * (r : ℝ) ^ k / (q : ℝ) + ((m * (r : ℤ) ^ k : ℤ) : ℝ) by
        push_cast; field_simp [hqR], stdExp_add_intCast]

/-- Periodicity of `CircleMethod.gaussPowerSum` in the numerator modulo $q$. -/
theorem gaussPowerSum_add_mul (k q : ℕ) (a m : ℤ) :
    gaussPowerSum k q (a + m * q) = gaussPowerSum k q a := by
  rw [gaussPowerSum_def, gaussPowerSum_def, completeModSum_add_mul]

/-- Complex conjugation of `CircleMethod.completeModSum` negates the numerator. -/
theorem star_completeModSum (k q : ℕ) (a : ℤ) :
    star (completeModSum k q a) = completeModSum k q (-a) := by
  simp only [completeModSum_def, star_sum, star_stdExp]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; ring

/-- Complex conjugation of `CircleMethod.gaussPowerSum` negates the numerator. -/
theorem star_gaussPowerSum (k q : ℕ) (a : ℤ) :
    star (gaussPowerSum k q a) = gaussPowerSum k q (-a) := by
  rw [gaussPowerSum_def, gaussPowerSum_def, star_mul', star_completeModSum, star_inv₀,
    Complex.star_def, Complex.conj_natCast]

/-- Negating the numerator conjugates `CircleMethod.gaussPowerSum`. -/
theorem gaussPowerSum_neg (k q : ℕ) (a : ℤ) :
    gaussPowerSum k q (-a) = star (gaussPowerSum k q a) := (star_gaussPowerSum k q a).symm

/-- Congruence invariance of `CircleMethod.completeModSum` in the numerator modulo $q$. -/
theorem completeModSum_congr {k q : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (q : ℤ)]) :
    completeModSum k q a = completeModSum k q b := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h.symm
  rw [show a = b + m * q by linarith, completeModSum_add_mul]

/-- Congruence invariance of `CircleMethod.gaussPowerSum` in the numerator modulo $q$. -/
theorem gaussPowerSum_congr {k q : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (q : ℤ)]) :
    gaussPowerSum k q a = gaussPowerSum k q b := by
  rw [gaussPowerSum_def, gaussPowerSum_def, completeModSum_congr h]

private lemma completeModSum_eq_sum_range (k q : ℕ) (a : ℤ) :
    completeModSum k q a = ∑ r ∈ Finset.range q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [completeModSum_def,
      show Finset.Icc 1 q = insert q (Finset.Ico 1 q) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      show Finset.range q = insert 0 (Finset.Ico 1 q) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    congr 1; rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hpow : (q : ℝ) ^ k / (q : ℝ) = ((q ^ (k - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← pow_sub_one_mul hk (q : ℝ),
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hq)]
      rw [Nat.cast_zero, zero_pow hk, mul_zero, zero_div, stdExp_zero,
        show (a : ℝ) * (q : ℝ) ^ k / (q : ℝ) = ((a * (q ^ (k - 1) : ℕ) : ℤ) : ℝ) by
          rw [mul_div_assoc, hpow]; push_cast; ring, stdExp_intCast]

/-- Identification of `CircleMethod.completeModSum` with the additive-character sum
$\sum_{r \in \mathbb{Z}/q\mathbb{Z}} e_q(a r^k)$ over `ZMod q`. -/
theorem completeModSum_eq_sum_zmod (k q : ℕ) [NeZero q] (a : ℤ) :
    completeModSum k q a = ∑ r : ZMod q, (ZMod.stdAddChar ((a : ZMod q) * r ^ k) : ℂ) := by
  rw [completeModSum_eq_sum_range]
  refine Finset.sum_nbij (fun r : ℕ ↦ (r : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have h1 := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at h1
  · exact fun r _ ↦ ⟨r.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt r)),
      ZMod.natCast_zmod_val r⟩
  · intro r _
    rw [show (a : ℝ) * (r : ℝ) ^ k / (q : ℝ) = (((a * (r : ℤ) ^ k : ℤ) : ℝ) / (q : ℝ)) by
      push_cast; ring, stdExp_div_eq_stdAddChar]
    push_cast; rfl

private lemma sum_range_mul_blocks (g q : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range (g * q), f m =
      ∑ u ∈ Finset.range g, ∑ r ∈ Finset.range q, f (u * q + r) := by
  induction g with
  | zero => simp
  | succ g ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma stdExp_mul_pow_add_mul_div (k : ℕ) {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (u r : ℕ) :
    stdExp ((a : ℝ) * ((u * q + r : ℕ) : ℝ) ^ k / (q : ℝ)) =
      stdExp ((a : ℝ) * (r : ℝ) ^ k / (q : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  rw [show (a : ℝ) * ((u * q + r : ℕ) : ℝ) ^ k / (q : ℝ) =
      (((a * ((u * q + r : ℕ) : ℤ) ^ k : ℤ) : ℝ) / (q : ℝ)) by push_cast; ring,
    show (a : ℝ) * (r : ℝ) ^ k / (q : ℝ) = (((a * (r : ℤ) ^ k : ℤ) : ℝ) / (q : ℝ)) by
      push_cast; ring, stdExp_div_eq_stdAddChar, stdExp_div_eq_stdAddChar]
  congr 1; push_cast; simp

/-- Scaling both the modulus and numerator by a positive factor $g$ multiplies
`CircleMethod.completeModSum` by $g$. -/
theorem completeModSum_mul_cancel (k : ℕ) {g q : ℕ} (hg : 1 ≤ g) (hq : 1 ≤ q) (a : ℤ) :
    completeModSum k (g * q) ((g : ℤ) * a) = (g : ℂ) * completeModSum k q a := by
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [completeModSum_eq_sum_range, sum_range_mul_blocks, completeModSum_eq_sum_range,
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [show (((g : ℤ) * a : ℤ) : ℝ) * ((u * q + r : ℕ) : ℝ) ^ k / ((g * q : ℕ) : ℝ) =
          (a : ℝ) * ((u * q + r : ℕ) : ℝ) ^ k / (q : ℝ) by push_cast; field_simp [hgR],
        stdExp_mul_pow_add_mul_div k hq a u r],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Cancellation of a positive common factor $g$ from numerator and modulus in
`CircleMethod.gaussPowerSum`. -/
theorem gaussPowerSum_mul_cancel (k : ℕ) {g q : ℕ} (hg : 1 ≤ g) (hq : 1 ≤ q) (a : ℤ) :
    gaussPowerSum k (g * q) ((g : ℤ) * a) = gaussPowerSum k q a := by
  have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gaussPowerSum_def, gaussPowerSum_def, completeModSum_mul_cancel k hg hq a,
    Nat.cast_mul, mul_inv, mul_comm (g : ℂ)⁻¹ (q : ℂ)⁻¹, mul_assoc, ← mul_assoc (g : ℂ)⁻¹,
    inv_mul_cancel₀ hgC, one_mul]

/-- Multiplying the numerator by a $k$-th power coprime to the modulus leaves
`CircleMethod.completeModSum` invariant. -/
theorem completeModSum_mul_pow_of_coprime (k : ℕ) {q m : ℕ} (hq : 1 ≤ q)
    (hm : Nat.Coprime m q) (a : ℤ) :
    completeModSum k q (a * (m : ℤ) ^ k) = completeModSum k q a := by
  have : NeZero q := ⟨by omega⟩
  rw [completeModSum_eq_sum_zmod, completeModSum_eq_sum_zmod]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m q).mpr hm
  let e : ZMod q ≃ ZMod q :=
    ⟨fun r ↦ (u : ZMod q) * r, fun r ↦ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * r,
      fun r ↦ by simp [← mul_assoc], fun r ↦ by simp [← mul_assoc]⟩
  exact Fintype.sum_equiv e _ _ fun r ↦ by
    congr 1; push_cast; dsimp [e]; rw [← hu, mul_pow]; ring

/-- Multiplying the numerator by a $k$-th power coprime to the modulus leaves
`CircleMethod.gaussPowerSum` invariant. -/
theorem gaussPowerSum_mul_pow_of_coprime (k : ℕ) {q m : ℕ} (hq : 1 ≤ q)
    (hm : Nat.Coprime m q) (a : ℤ) :
    gaussPowerSum k q (a * (m : ℤ) ^ k) = gaussPowerSum k q a := by
  rw [gaussPowerSum_def, gaussPowerSum_def, completeModSum_mul_pow_of_coprime k hq hm a]

/-! ### 2. CRT multiplicativity and generalized Waring--Ramanujan sums -/

private lemma add_mul_pow_modEq_mul {k : ℕ} (hk : 1 ≤ k) (q₁ q₂ r₁ r₂ : ℕ) :
    (r₁ * q₂ + r₂ * q₁) ^ k ≡ (r₁ * q₂) ^ k + (r₂ * q₁) ^ k [MOD q₁ * q₂] := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_id, Nat.succ_eq_add_one, Nat.sub_zero, Nat.sub_self, pow_zero,
    Nat.choose_zero_right, Nat.choose_self, one_mul, mul_one]
  obtain ⟨t, ht⟩ : q₁ * q₂ ∣ ∑ x ∈ Finset.range k',
      (r₁ * q₂) ^ (x + 1) * (r₂ * q₁) ^ (k' + 1 - (x + 1)) * (k' + 1).choose (x + 1) :=
    Finset.dvd_sum fun x hx ↦ by
      have := Finset.mem_range.mp hx; rw [mul_comm q₁ q₂]
      exact (mul_dvd_mul (dvd_pow (dvd_mul_left q₂ r₁) (by omega))
        (dvd_pow (dvd_mul_left q₁ r₂) (by omega))).mul_right _
  rw [ht, show q₁ * q₂ * t + (r₂ * q₁) ^ (k' + 1) + (r₁ * q₂) ^ (k' + 1) =
    ((r₁ * q₂) ^ (k' + 1) + (r₂ * q₁) ^ (k' + 1)) + q₁ * q₂ * t by ring,
    Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma zmod_crt_mix_inj {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂) :
    Function.Injective fun p : ZMod q₁ × ZMod q₂ ↦
      ((p.1.val * q₂ + p.2.val * q₁ : ℕ) : ZMod (q₁ * q₂)) := by
  intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ heq
  have h1 := congrArg (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) heq
  have h2 := congrArg (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) heq
  simp only [map_natCast] at h1 h2
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
    add_zero, zero_add] at h1 h2
  exact Prod.ext (((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).mul_right_cancel h1)
    (((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).mul_right_cancel h2)

/-- CRT multiplicativity for `CircleMethod.completeModSum`: for $k \ge 1$ and coprime
$q_1, q_2 \ge 1$,
$S_k(q_1 q_2, a) = S_k(q_1, a q_2^{k-1})\, S_k(q_2, a q_1^{k-1})$. -/
theorem completeModSum_mul_of_coprime {k q₁ q₂ : ℕ} (hk : 1 ≤ k) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (a : ℤ) :
    completeModSum k (q₁ * q₂) a =
      completeModSum k q₁ (a * (q₂ : ℤ) ^ (k - 1)) *
        completeModSum k q₂ (a * (q₁ : ℤ) ^ (k - 1)) := by
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  have hq₁R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₂R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : ZMod q₁ × ZMod q₂ → ZMod (q₁ * q₂) :=
    fun p ↦ ((p.1.val * q₂ + p.2.val * q₁ : ℕ) : ZMod (q₁ * q₂))
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨zmod_crt_mix_inj hcop, by simp [Fintype.card_prod]⟩
  rw [completeModSum_eq_sum_zmod, completeModSum_eq_sum_zmod, completeModSum_eq_sum_zmod,
    ← Fintype.sum_bijective φ hφ_bij _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hpow : (((r₁.val * q₂ + r₂.val * q₁ : ℕ) ^ k : ℕ) : ZMod (q₁ * q₂)) =
      (((r₁.val * q₂) ^ k + (r₂.val * q₁) ^ k : ℕ) : ZMod (q₁ * q₂)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (add_mul_pow_modEq_mul hk q₁ q₂ r₁.val r₂.val)
  have hlhs : (ZMod.stdAddChar ((a : ZMod (q₁ * q₂)) * (φ (r₁, r₂)) ^ k) : ℂ) =
      stdExp (((a * (((r₁.val * q₂) ^ k + (r₂.val * q₁) ^ k : ℕ) : ℤ) : ℤ) : ℝ) /
        ((q₁ * q₂ : ℕ) : ℝ)) := by
    rw [stdExp_div_eq_stdAddChar]
    congr 1; simp only [φ, Int.cast_mul, Int.cast_natCast, ← Nat.cast_pow, hpow]
  rw [hlhs, show (((a * (((r₁.val * q₂) ^ k + (r₂.val * q₁) ^ k : ℕ) : ℤ) : ℤ) : ℝ) /
        ((q₁ * q₂ : ℕ) : ℝ)) =
      (((a * (q₂ : ℤ) ^ (k - 1) * (r₁.val : ℤ) ^ k : ℤ) : ℝ) / (q₁ : ℝ)) +
      (((a * (q₁ : ℤ) ^ (k - 1) * (r₂.val : ℤ) ^ k : ℤ) : ℝ) / (q₂ : ℝ)) by
    push_cast
    rw [mul_pow, mul_pow, ← pow_sub_one_mul (by omega : k ≠ 0) (q₂ : ℝ),
      ← pow_sub_one_mul (by omega : k ≠ 0) (q₁ : ℝ)]
    field_simp [hq₁R, hq₂R],
    stdExp_add, stdExp_div_eq_stdAddChar, stdExp_div_eq_stdAddChar]
  congr 1 <;> (congr 1; push_cast; simp [mul_assoc])

/-- CRT multiplicativity for `CircleMethod.gaussPowerSum`: for $k \ge 1$ and coprime
$q_1, q_2 \ge 1$,
$G_k(q_1 q_2, a) = G_k(q_1, a q_2^{k-1})\, G_k(q_2, a q_1^{k-1})$. -/
theorem gaussPowerSum_mul_of_coprime {k q₁ q₂ : ℕ} (hk : 1 ≤ k) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (a : ℤ) :
    gaussPowerSum k (q₁ * q₂) a =
      gaussPowerSum k q₁ (a * (q₂ : ℤ) ^ (k - 1)) *
        gaussPowerSum k q₂ (a * (q₁ : ℤ) ^ (k - 1)) := by
  rw [gaussPowerSum_def, gaussPowerSum_def, gaussPowerSum_def,
    completeModSum_mul_of_coprime hk hq₁ hq₂ hcop a, Nat.cast_mul, mul_inv]; ring

/-- Generalized Waring--Ramanujan sum
$A_c(q, N) = \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
  \left(\prod_{i=1}^d G_k(q, c_i a)\right) e(-N a / q)$. -/
noncomputable def genWaringRamanujanSum {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
    (∏ i, gaussPowerSum k q ((c i : ℤ) * a)) * stdExp (-((N : ℝ) * a / q))

/-- Definitional equality for `CircleMethod.genWaringRamanujanSum`. -/
theorem genWaringRamanujanSum_def {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) :
    genWaringRamanujanSum c k q N =
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        (∏ i, gaussPowerSum k q ((c i : ℤ) * a)) * stdExp (-((N : ℝ) * a / q)) := by rfl

/-- At modulus $q = 0$, the generalized Waring--Ramanujan sum vanishes. -/
@[simp, grind =] theorem genWaringRamanujanSum_zero_mod {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) :
    genWaringRamanujanSum c k 0 N = 0 := by simp [genWaringRamanujanSum_def]

/-- At modulus $q = 1$, the generalized Waring--Ramanujan sum equals $1$. -/
@[simp, grind =] theorem genWaringRamanujanSum_one {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) :
    genWaringRamanujanSum c k 1 N = 1 := by
  rw [genWaringRamanujanSum_def, show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by
    ext a; simp, Finset.sum_singleton]
  simp only [gaussPowerSum_one_mod, Finset.prod_const_one, one_mul, Nat.cast_one, mul_one, div_one]
  rw [show -((N : ℝ)) = ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring, stdExp_intCast]

private lemma stdExp_neg_mul_div_eq_stdAddChar {q : ℕ} [NeZero q] (N a : ℕ) :
    stdExp (-((N : ℝ) * (a : ℝ) / (q : ℝ))) =
      (ZMod.stdAddChar (-(N : ZMod q) * (a : ZMod q)) : ℂ) := by
  rw [show -((N : ℝ) * (a : ℝ) / (q : ℝ)) = (((-(N * a : ℤ) : ℤ) : ℝ) / (q : ℝ)) by
    push_cast; ring, stdExp_div_eq_stdAddChar]
  congr 1; push_cast; ring

private lemma coprime_unit_val {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    Nat.Coprime (u : ZMod q).val q :=
  (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)

private lemma genWaringRamanujanSum_eq_sum_units {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) [NeZero q] :
    genWaringRamanujanSum c k q N =
      ∑ u : (ZMod q)ˣ,
        (∏ i, gaussPowerSum k q ((c i : ℤ) * ((u : ZMod q).val : ℤ))) *
          (ZMod.stdAddChar (-(N : ZMod q) * (u : ZMod q)) : ℂ) := by
  by_cases hq1 : q = 1
  · subst hq1; simp [Subsingleton.elim (-(N : ZMod 1)) 0]
  · have hq2 : 2 ≤ q := by have := NeZero.ne q; omega
    rw [genWaringRamanujanSum_def]
    refine Finset.sum_nbij'
      (fun a ↦ if h : Nat.Coprime a q then ((ZMod.isUnit_iff_coprime a q).mpr h).unit else 1)
      (fun u ↦ (u : ZMod q).val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro u _
      have hcop := coprime_unit_val u; have hlt := ZMod.val_lt (u : ZMod q)
      have hne0 : (u : ZMod q).val ≠ 0 := fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [dite_eq_left_of_eq_true (eq_true ha.2), IsUnit.unit_spec, ZMod.val_natCast]
      have hlt : a < q := lt_of_le_of_ne ha.1.2 fun heq ↦ by
        rw [heq, Nat.coprime_self] at ha; omega
      exact Nat.mod_eq_of_lt hlt
    · intro u _; rw [dite_eq_left_of_eq_true (eq_true (coprime_unit_val u))]
      ext; simp
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [dite_eq_left_of_eq_true (eq_true ha.2), IsUnit.unit_spec,
        stdExp_neg_mul_div_eq_stdAddChar]
      have hcast : ((((a : ZMod q).val : ℕ) : ℤ)) ≡ (a : ℤ) [ZMOD (q : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ gaussPowerSum_congr ((Int.ModEq.refl _).mul hcast.symm)

/-- CRT multiplicativity of the generalized Waring--Ramanujan sum: for $k \ge 1$ and coprime
$q_1, q_2 \ge 1$, $A_c(q_1 q_2, N) = A_c(q_1, N)\, A_c(q_2, N)$. -/
theorem genWaringRamanujanSum_mul_of_coprime {d : ℕ} (c : Fin d → ℕ) {k q₁ q₂ : ℕ}
    (hk : 1 ≤ k) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) (N : ℕ) :
    genWaringRamanujanSum c k (q₁ * q₂) N =
      genWaringRamanujanSum c k q₁ N * genWaringRamanujanSum c k q₂ N := by
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  have hq₁R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₂R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ_unit : ∀ p : (ZMod q₁)ˣ × (ZMod q₂)ˣ,
      IsUnit (((p.1 : ZMod q₁).val * q₂ + (p.2 : ZMod q₂).val * q₁ : ℕ) : ZMod (q₁ * q₂)) :=
    fun ⟨u₁, u₂⟩ ↦ (ZMod.isUnit_iff_coprime _ (q₁ * q₂)).mpr (Nat.Coprime.mul_right
      (by rw [Nat.coprime_add_mul_right_left]; exact (coprime_unit_val u₁).mul_left hcop.symm)
      (by rw [add_comm, Nat.coprime_add_mul_right_left]; exact (coprime_unit_val u₂).mul_left hcop))
  let ψ : (ZMod q₁)ˣ × (ZMod q₂)ˣ → (ZMod (q₁ * q₂))ˣ := fun p ↦ (hφ_unit p).unit
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ heq ↦ by
        have h := zmod_crt_mix_inj hcop (a₁ := ((u₁ : ZMod q₁), (u₂ : ZMod q₂)))
          (a₂ := ((v₁ : ZMod q₁), (v₂ : ZMod q₂))) (congrArg Units.val heq)
        exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h)),
      by rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
        ZMod.card_units_eq_totient, Nat.totient_mul hcop]⟩
  rw [genWaringRamanujanSum_eq_sum_units, genWaringRamanujanSum_eq_sum_units,
    genWaringRamanujanSum_eq_sum_units, ← Fintype.sum_bijective ψ hψ_bij _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  set a₁ : ℕ := (u₁ : ZMod q₁).val; set a₂ : ℕ := (u₂ : ZMod q₂).val
  set a : ℕ := a₁ * q₂ + a₂ * q₁
  have hmod_a : (((ψ (u₁, u₂) : ZMod (q₁ * q₂)).val : ℤ)) ≡
      (a : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp [ψ, a, a₁, a₂]
  have hprod : (∏ i, gaussPowerSum k (q₁ * q₂) ((c i : ℤ) * ((ψ (u₁, u₂) : ZMod (q₁ * q₂)).val))) =
      (∏ i, gaussPowerSum k q₁ ((c i : ℤ) * a₁)) *
        (∏ i, gaussPowerSum k q₂ ((c i : ℤ) * a₂)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gaussPowerSum_congr ((Int.ModEq.refl _).mul hmod_a),
      gaussPowerSum_mul_of_coprime hk hq₁ hq₂ hcop]
    congr 1
    · rw [gaussPowerSum_congr (a := (c i : ℤ) * a * (q₂ : ℤ) ^ (k - 1))
        (b := ((c i : ℤ) * a₁) * (q₂ : ℤ) ^ k) (Int.modEq_iff_dvd.mpr
          ⟨-((c i : ℤ) * a₂ * (q₂ : ℤ) ^ (k - 1)), by
            dsimp [a]; rw [← pow_sub_one_mul (by omega : k ≠ 0) (q₂ : ℤ)]; ring⟩),
        gaussPowerSum_mul_pow_of_coprime k hq₁ hcop.symm]
    · rw [gaussPowerSum_congr (a := (c i : ℤ) * a * (q₁ : ℤ) ^ (k - 1))
        (b := ((c i : ℤ) * a₂) * (q₁ : ℤ) ^ k) (Int.modEq_iff_dvd.mpr
          ⟨-((c i : ℤ) * a₁ * (q₁ : ℤ) ^ (k - 1)), by
            dsimp [a]; rw [← pow_sub_one_mul (by omega : k ≠ 0) (q₁ : ℤ)]; ring⟩),
        gaussPowerSum_mul_pow_of_coprime k hq₂ hcop]
  have hexp : (ZMod.stdAddChar (-(N : ZMod (q₁ * q₂)) * (ψ (u₁, u₂) : ZMod (q₁ * q₂))) : ℂ) =
      (ZMod.stdAddChar (-(N : ZMod q₁) * (u₁ : ZMod q₁)) : ℂ) *
        (ZMod.stdAddChar (-(N : ZMod q₂) * (u₂ : ZMod q₂)) : ℂ) := by
    rw [show (ψ (u₁, u₂) : ZMod (q₁ * q₂)) = (a : ZMod (q₁ * q₂)) by simp [ψ, a, a₁, a₂],
      ← stdExp_neg_mul_div_eq_stdAddChar, ← ZMod.natCast_zmod_val (u₁ : ZMod q₁),
      ← ZMod.natCast_zmod_val (u₂ : ZMod q₂), ← stdExp_neg_mul_div_eq_stdAddChar,
      ← stdExp_neg_mul_div_eq_stdAddChar, ← stdExp_add]
    congr 1; dsimp [a, a₁, a₂]; push_cast; field_simp [hq₁R, hq₂R]; ring
  rw [hprod, hexp]; ring

/-- Every generalized Waring--Ramanujan sum `CircleMethod.genWaringRamanujanSum` is real-valued. -/
theorem genWaringRamanujanSum_im_eq_zero {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) :
    (genWaringRamanujanSum c k q N).im = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have : NeZero q := ⟨hq⟩
    refine Complex.conj_eq_iff_im.mp ?_
    change star (genWaringRamanujanSum c k q N) = genWaringRamanujanSum c k q N
    rw [genWaringRamanujanSum_eq_sum_units]
    have hstar : star (∑ u : (ZMod q)ˣ,
        (∏ i, gaussPowerSum k q ((c i : ℤ) * ((u : ZMod q).val : ℤ))) *
          (ZMod.stdAddChar (-(N : ZMod q) * (u : ZMod q)) : ℂ)) =
        ∑ u : (ZMod q)ˣ,
          (∏ i, gaussPowerSum k q
            ((c i : ℤ) * ((((-1 : (ZMod q)ˣ) * u : (ZMod q)ˣ) : ZMod q).val : ℤ))) *
            (ZMod.stdAddChar (-(N : ZMod q) *
              (((-1 : (ZMod q)ˣ) * u : (ZMod q)ˣ) : ZMod q)) : ℂ) := by
      simp only [Complex.star_def, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hneg : ((((-1 : (ZMod q)ˣ) * u : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡
          -((u : ZMod q).val : ℤ) [ZMOD (q : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        change star (gaussPowerSum k q _) = _; rw [star_gaussPowerSum]
        exact gaussPowerSum_congr
          (by simpa [mul_neg] using (Int.ModEq.refl (c i : ℤ)).mul hneg.symm)
      · change star (ZMod.stdAddChar (-(N : ZMod q) * (u : ZMod q)) : ℂ) = _
        rw [← ZMod.natCast_zmod_val (u : ZMod q), ← stdExp_neg_mul_div_eq_stdAddChar, star_stdExp,
          show -(-((N : ℝ) * ((u : ZMod q).val : ℝ) / (q : ℝ))) =
            ((((N : ℤ) * ((u : ZMod q).val : ℤ) : ℤ) : ℝ) / (q : ℝ)) by push_cast; ring,
          stdExp_div_eq_stdAddChar]
        congr 1; push_cast; simp
    rw [hstar]
    exact Fintype.sum_bijective (fun u : (ZMod q)ˣ ↦ (-1 : (ZMod q)ˣ) * u)
      (Equiv.mulLeft (-1 : (ZMod q)ˣ)).bijective _ _ fun _ ↦ rfl

/-! ### 3. Prime Gauss-sum bound -/

private lemma card_pow_eq_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [DecidableEq G] (k : ℕ) (y : G) :
    (Finset.univ.filter fun x : G ↦ x ^ k = y).card =
      if y ^ (Fintype.card G / Nat.gcd k (Fintype.card G)) = 1 then
        Nat.gcd k (Fintype.card G)
      else 0 := by
  set N := Fintype.card G; set d := Nat.gcd k N
  have hN : Nat.card G = N := Nat.card_eq_fintype_card
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right k N)
  have hker_card : (Finset.univ.filter fun x : G ↦ x ^ k = 1).card = d := by
    have hc := IsCyclic.card_powMonoidHom_ker (G := G) k
    rw [hN, Nat.gcd_comm, Nat.card_eq_fintype_card] at hc
    exact (Fintype.card_subtype _).symm.trans hc
  have hrange : (powMonoidHom k : G →* G).range = (powMonoidHom (N / d) : G →* G).ker := by
    refine Subgroup.eq_of_le_of_card_ge (fun z ⟨x, hx⟩ ↦ ?_) ?_
    · change z ^ (N / d) = 1; obtain ⟨k', hk'⟩ := Nat.gcd_dvd_left k N
      rw [← hx]; change (x ^ k) ^ (N / d) = 1
      have hexp : k * (N / d) = N * k' := by
        calc k * (N / d) = d * (N / d) * k' := by rw [hk']; ring
          _ = N * k' := by rw [hmul]
      rw [← pow_mul, hexp, pow_mul, pow_card_eq_one, one_pow]
    · have hr := IsCyclic.card_powMonoidHom_range (G := G) k
      have hk := IsCyclic.card_powMonoidHom_ker (G := G) (N / d)
      rw [hN, Nat.gcd_comm] at hr
      rw [hN, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k N))] at hk; rw [hr, hk]
  split_ifs with hy
  · obtain ⟨x₀, hx₀⟩ : y ∈ (powMonoidHom k : G →* G).range := by rw [hrange]; exact hy
    change x₀ ^ k = y at hx₀
    rw [show (Finset.univ.filter fun x : G ↦ x ^ k = y) =
        (Finset.univ.filter fun w : G ↦ w ^ k = 1).image (x₀ * ·) by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨x₀⁻¹ * x, by rw [mul_pow, inv_pow, hx₀, h, inv_mul_cancel],
        mul_inv_cancel_left x₀ x⟩, fun ⟨w, hw, h⟩ ↦ h ▸ by rw [mul_pow, hx₀, hw, mul_one]⟩,
      Finset.card_image_of_injective _ (mul_right_injective x₀), hker_card]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine fun x _ hxk ↦ hy ?_
    change y ∈ (powMonoidHom (N / d) : G →* G).ker; rw [← hrange]; exact ⟨x, hxk⟩

private lemma mulChar_eq_one_iff_pow_div_eq_one {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (u : (ZMod p)ˣ) :
    χ (u : ZMod p) = 1 ↔ u ^ ((p - 1) / orderOf χ) = 1 := by
  set d := orderOf χ
  have hχ_pow : χ ^ (p - 1) = 1 := by
    ext v; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
    have hv : v ^ (p - 1) = 1 := by
      have h := pow_card_eq_one (x := v); rwa [Fintype.card_units, ZMod.card] at h
    rw [show (v : ZMod p) ^ (p - 1) = 1 by rw [← Units.val_pow_eq_pow_val, hv, Units.val_one],
      map_one]
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hχ_pow
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hdiv_pos : 0 < (p - 1) / d :=
    Nat.div_pos (Nat.le_of_dvd hp1_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hp1_pos)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ZMod.card]
  have hex_nat : ∀ v : (ZMod p)ˣ, ∃ r : ℕ, g ^ r = v := fun v ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
    exact ⟨(m % (orderOf g : ℤ)).toNat, by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m
        (by exact_mod_cast (orderOf_pos g).ne')), zpow_mod_orderOf]⟩
  obtain ⟨m, rfl⟩ := hex_nat u
  have hχg_ord : orderOf (χ.toUnitHom g) = d := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one <| Units.ext <| by
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
      have h1 := congrArg (fun ψ : MulChar (ZMod p) ℂ ↦ ψ g) (pow_orderOf_eq_one χ)
      rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h1)
    (orderOf_dvd_of_pow_eq_one <| MulChar.ext fun v ↦ by
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]; obtain ⟨r, rfl⟩ := hex_nat v
      have h1 := congrArg Units.val (pow_orderOf_eq_one (χ.toUnitHom g))
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at h1
      rw [Units.val_pow_eq_pow_val, map_pow, ← pow_mul, mul_comm, pow_mul, h1, one_pow])
  have hL : χ ((g ^ m : (ZMod p)ˣ) : ZMod p) = 1 ↔ d ∣ m := by
    rw [show (χ ((g ^ m : (ZMod p)ˣ) : ZMod p) = 1) ↔ (χ.toUnitHom g) ^ m = 1 by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val,
        map_pow, MulChar.coe_toUnitHom], ← orderOf_dvd_iff_pow_eq_one, hχg_ord]
  have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hR : (g ^ m) ^ ((p - 1) / d) = 1 ↔ d ∣ m := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg_ord]
    exact ⟨fun h ↦ (Nat.mul_dvd_mul_iff_right hdiv_pos).mp (by rwa [hmul]),
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, mul_assoc, mul_comm t, ← mul_assoc, hmul]⟩⟩
  exact hL.trans hR.symm

private lemma sum_units_eq_sum_erase_zero {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ u : (ZMod p)ˣ, f (u : ZMod p) = ∑ x ∈ Finset.univ.erase (0 : ZMod p), f x :=
  Finset.sum_nbij' (fun u : (ZMod p)ˣ ↦ (u : ZMod p))
    (fun x : ZMod p ↦ if hx : x = 0 then 1 else Units.mk0 x hx)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ by simp [u.ne_zero])
    (fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]) (fun _ _ ↦ rfl)

/-- Sharp prime Gauss-sum bound: for prime $p$, $k \ge 2$, and $a \in \mathbb{Z}$ with $p \nmid a$,
$|S_k(p, a)| \le (k - 1)\sqrt{p}$. -/
theorem norm_completeModSum_prime_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖completeModSum k p a‖ ≤ ((k - 1 : ℕ) : ℝ) * Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set d := Nat.gcd k (p - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k (Nat.sub_pos_of_lt hp.one_lt)
  have hd_dvd : d ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]; exact Nat.gcd_dvd_right k (p - 1)
  obtain ⟨χ, hχ_ord⟩ :=
    MulChar.exists_mulChar_orderOf (ZMod p) hd_dvd (Complex.isPrimitiveRoot_exp d hd_pos.ne')
  have hfiber : ∀ y : (ZMod p)ˣ,
      ((Finset.univ.filter fun x : (ZMod p)ˣ ↦ x ^ k = y).card : ℂ) =
        ∑ j ∈ Finset.range d, (χ ^ j) (y : ZMod p) := fun y ↦ by
    have hcard := card_pow_eq_of_isCyclic (G := (ZMod p)ˣ) k y
    rw [Fintype.card_units, ZMod.card] at hcard
    rw [hcard, show k.gcd (p - 1) = d from rfl]; simp_rw [MulChar.pow_apply_coe]
    split_ifs with h1 <;> rw [← hχ_ord, ← mulChar_eq_one_iff_pow_div_eq_one χ y] at h1
    · simp [h1]
    · rw [Nat.cast_zero]
      have hwd : (χ (y : ZMod p)) ^ d = 1 := by
        rw [← MulChar.pow_apply_coe, ← hχ_ord, pow_orderOf_eq_one, MulChar.one_apply_coe]
      have hgeom := geom_sum_mul (χ (y : ZMod p)) d
      rw [hwd, sub_self, mul_eq_zero] at hgeom
      exact (hgeom.resolve_right (sub_ne_zero.mpr h1)).symm
  have hsum_eq : completeModSum k p a =
      ∑ j ∈ Finset.Ico 1 d, ∑ y : ZMod p, (χ ^ j) y * (ZMod.stdAddChar ((a : ZMod p) * y) : ℂ) := by
    rw [completeModSum_eq_sum_zmod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      zero_pow (by omega : k ≠ 0), mul_zero, AddChar.map_zero_eq_one,
      ← sum_units_eq_sum_erase_zero (fun x : ZMod p ↦ (ZMod.stdAddChar ((a : ZMod p) * x ^ k) : ℂ)),
      ← Finset.sum_fiberwise_of_maps_to (g := fun x : (ZMod p)ˣ ↦ x ^ k)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_congr rfl (fun x hx ↦ by
          rw [← Units.val_pow_eq_pow_val, (Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]]
    simp_rw [hfiber, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), ← add_assoc]
    have htriv : 1 + ∑ y : (ZMod p)ˣ, (χ ^ 0) (y : ZMod p) *
        (ZMod.stdAddChar ((a : ZMod p) * (y : ZMod p)) : ℂ) = 0 := by
      have hfull : (∑ y : ZMod p, (ZMod.stdAddChar ((a : ZMod p) * y) : ℂ)) = 0 := by
        simpa [AddChar.mulShift_apply, mul_comm] using
          AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha0)
      rw [← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        mul_zero, AddChar.map_zero_eq_one,
        ← sum_units_eq_sum_erase_zero (fun y : ZMod p ↦ (ZMod.stdAddChar ((a : ZMod p) * y) : ℂ))]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ by simp [pow_zero, MulChar.one_apply_coe]
    rw [htriv, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        MulChar.map_zero, zero_mul, zero_add,
        ← sum_units_eq_sum_erase_zero (fun y : ZMod p ↦
          (χ ^ j) y * (ZMod.stdAddChar ((a : ZMod p) * y) : ℂ))]
  rw [hsum_eq]
  calc
    ‖∑ j ∈ Finset.Ico 1 d,
        ∑ y : ZMod p, (χ ^ j) y * (ZMod.stdAddChar ((a : ZMod p) * y) : ℂ)‖
      ≤ ∑ j ∈ Finset.Ico 1 d,
          ‖∑ y : ZMod p, (χ ^ j) y * (ZMod.stdAddChar ((a : ZMod p) * y) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.Ico 1 d, Real.sqrt p := Finset.sum_congr rfl fun j hj ↦
        ZMod.norm_sum_mulChar_mul_stdAddChar_eq_sqrt (fun h1 ↦ by
          have ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
          have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1); omega) ha0
    _ = ((d - 1 : ℕ) : ℝ) * Real.sqrt p := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ((k - 1 : ℕ) : ℝ) * Real.sqrt p :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le_sub_right (Nat.gcd_le_left (p - 1) (by omega)) 1)
          (Real.sqrt_nonneg p)

/-- Sharp normalized prime Gauss-sum bound: for prime $p$, $k \ge 2$, and $a \in \mathbb{Z}$ with
$p \nmid a$, $|G_k(p, a)| \le (k - 1) p^{-1/2}$. -/
theorem norm_gaussPowerSum_prime_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖gaussPowerSum k p a‖ ≤ ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [gaussPowerSum_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (p : ℝ)⁻¹ * ‖completeModSum k p a‖
      ≤ (p : ℝ)⁻¹ * (((k - 1 : ℕ) : ℝ) * Real.sqrt p) :=
        mul_le_mul_of_nonneg_left (norm_completeModSum_prime_le hp hk ha) (by positivity)
    _ = ((k - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹ * Real.sqrt p) := by ring
    _ = ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
        congr 1; norm_num

/-! ### 4. Prime-power reduction and sharp bounds -/

private lemma prime_pow_dvd_choose_mul_pow {p k l s j : ℕ} (hp : p.Prime)
    (hl : s + k.factorization p + 1 = l) (hj2 : 2 ≤ j) (hjk : j ≤ k)
    (hcond : (¬ p ∣ k ∧ 2 ≤ l) ∨ 2 ≤ s) :
    p ^ l ∣ k.choose j * (p ^ s) ^ j := by
  rcases hcond with ⟨hpk, hl2⟩ | hs2
  · have hτ0 : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpk
    have hs1 : s + 1 = l := by omega
    rw [← pow_mul]; exact dvd_mul_of_dvd_right (pow_dvd_pow p (by nlinarith)) _
  · set τ := k.factorization p; set v := j.factorization p; set j' := ordCompl[p] j
    have hj0 : j ≠ 0 := by omega
    have hj_eq : p ^ v * j' = j := Nat.ordProj_mul_ordCompl_eq_self j p
    have hv_le : v + 1 ≤ j := by
      have h1 : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
      have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
      have h3 : p ^ v ≤ j := Nat.ordProj_le p hj0; omega
    have hchoose_id : k.choose j * j = k * (k - 1).choose (j - 1) := by
      have h2 := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
      rw [show k - 1 + 1 = k by omega, show j - 1 + 1 = j by omega] at h2; exact h2.symm
    have hdvd_full : p ^ v * p ^ l ∣ p ^ v * (j' * (k.choose j * (p ^ s) ^ j)) := by
      have hmul_eq : p ^ v * (j' * (k.choose j * (p ^ s) ^ j)) =
          k * (k - 1).choose (j - 1) * p ^ (s * j) :=
        calc p ^ v * (j' * (k.choose j * (p ^ s) ^ j))
            = (k.choose j * (p ^ v * j')) * (p ^ s) ^ j := by ring
          _ = k * (k - 1).choose (j - 1) * p ^ (s * j) := by rw [hj_eq, hchoose_id, ← pow_mul]
      rw [hmul_eq, ← pow_add]
      exact (pow_dvd_pow p (by nlinarith : v + l ≤ τ + s * j)).trans
        (by rw [pow_add]; exact mul_dvd_mul ((Nat.ordProj_dvd k p).mul_right _) dvd_rfl)
    exact ((Nat.coprime_ordCompl hp hj0).pow_left l).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp hdvd_full)

private lemma sum_not_dvd_prime_pow_eq_zero {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hcond : (¬ p ∣ k ∧ 2 ≤ l) ∨ k.factorization p + 3 ≤ l) :
    ∑ x ∈ (Finset.range (p ^ l)).filter (fun x ↦ ¬ p ∣ x),
      stdExp ((a : ℝ) * (x : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) = 0 := by
  set τ := k.factorization p
  have hl_ge : τ + 2 ≤ l := by
    rcases hcond with ⟨hpk, hl2⟩ | hl3
    · have : τ = 0 := Nat.factorization_eq_zero_of_not_dvd hpk; omega
    · omega
  set s := l - τ - 1
  have hs1 : 1 ≤ s := by omega
  have hsl : s + (τ + 1) = l := by omega
  have hcond_s : (¬ p ∣ k ∧ 2 ≤ l) ∨ 2 ≤ s := hcond.imp id fun hl3 ↦ by omega
  have hsplit : ∑ x ∈ (Finset.range (p ^ l)).filter (fun x ↦ ¬ p ∣ x),
      stdExp ((a : ℝ) * (x : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) =
      ∑ y ∈ (Finset.range (p ^ s)).filter (fun y ↦ ¬ p ∣ y),
        ∑ z ∈ Finset.range (p ^ (τ + 1)),
          stdExp ((a : ℝ) * ((z * p ^ s + y : ℕ) : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) := by
    rw [Finset.sum_filter, show p ^ l = p ^ (τ + 1) * p ^ s by rw [← pow_add, add_comm, hsl],
      sum_range_mul_blocks, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdvd_iff : ∀ z, p ∣ z * p ^ s + y ↔ p ∣ y := fun z ↦
      Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) z)
    by_cases hy : p ∣ y <;> simp [hy, hdvd_iff]
  rw [hsplit]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hy_not_dvd : ¬ p ∣ y := (Finset.mem_filter.mp hy).2
  set k' := ordCompl[p] k
  have hk_eq : p ^ τ * k' = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hk'_not_dvd : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp (by omega)
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hterm : ∀ z ∈ Finset.range (p ^ (τ + 1)),
      stdExp ((a : ℝ) * ((z * p ^ s + y : ℕ) : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) =
        stdExp ((a : ℝ) * (y : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) *
          (stdExp (((a * (k' : ℤ) * (y : ℤ) ^ (k - 1) : ℤ) : ℝ) / (p : ℝ))) ^ z := by
    intro z _
    have hbinom : ∃ t : ℕ, (z * p ^ s + y) ^ k =
        y ^ k + k * y ^ (k - 1) * (p ^ s * z) + p ^ l * t := by
      rw [add_pow, show Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.cast_id, Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, pow_one,
        Nat.choose_one_right]
      obtain ⟨t, ht⟩ : p ^ l ∣ ∑ j ∈ Finset.Icc 2 k, (z * p ^ s) ^ j * y ^ (k - j) * k.choose j :=
        Finset.dvd_sum fun j hj ↦ by
          have ⟨hj2, hjk⟩ := Finset.mem_Icc.mp hj
          rw [mul_pow, show z ^ j * (p ^ s) ^ j * y ^ (k - j) * k.choose j =
            (z ^ j * y ^ (k - j)) * (k.choose j * (p ^ s) ^ j) by ring]
          exact dvd_mul_of_dvd_right (prime_pow_dvd_choose_mul_pow hp (by omega) hj2 hjk hcond_s) _
      exact ⟨t, by rw [ht]; ring⟩
    obtain ⟨t, ht⟩ := hbinom
    have hpl_split : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ τ * (p : ℝ) ^ s * (p : ℝ) := by
      exact_mod_cast (show p ^ l = p ^ τ * p ^ s * p by
        rw [← pow_add, ← pow_succ, show τ + s + 1 = l by omega])
    have hkR : (k : ℝ) = (p : ℝ) ^ τ * (k' : ℝ) := by exact_mod_cast hk_eq.symm
    have hpowR : ((z * p ^ s + y : ℕ) : ℝ) ^ k =
        (y : ℝ) ^ k + (k : ℝ) * (y : ℝ) ^ (k - 1) * ((p : ℝ) ^ s * (z : ℝ)) +
          ((p ^ l : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast ht
    rw [show (a : ℝ) * ((z * p ^ s + y : ℕ) : ℝ) ^ k / ((p ^ l : ℕ) : ℝ) =
        ((a : ℝ) * (y : ℝ) ^ k / ((p ^ l : ℕ) : ℝ) +
          (z : ℝ) * (((a * (k' : ℤ) * (y : ℤ) ^ (k - 1) : ℤ) : ℝ) / (p : ℝ))) +
          ((a * (t : ℤ) : ℤ) : ℝ) by
      rw [hpowR, hpl_split, hkR]
      have hpτ : (p : ℝ) ^ τ ≠ 0 := pow_ne_zero τ hpR
      have hps : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s hpR
      push_cast; field_simp [hpR, hpτ, hps],
      stdExp_add_intCast, stdExp_add, stdExp_nat_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  set m : ℤ := a * (k' : ℤ) * (y : ℤ) ^ (k - 1)
  have hm_not_dvd : ¬ (p : ℤ) ∣ m := fun hdvd ↦ by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd hdvd with h1 | h2
    · rcases hpZ.dvd_or_dvd h1 with ha' | hk'
      · exact ha ha'
      · exact hk'_not_dvd (Int.natCast_dvd_natCast.mp hk')
    · exact hy_not_dvd (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h2))
  have hw_ne : stdExp ((m : ℝ) / (p : ℝ)) ≠ 1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [stdExp_div_eq_stdAddChar]
    intro h1; rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    exact hm_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp (ZMod.injective_stdAddChar h1))
  have hw_pow : (stdExp ((m : ℝ) / (p : ℝ))) ^ (p ^ (τ + 1)) = 1 := by
    rw [← stdExp_nat_mul, show ((p ^ (τ + 1) : ℕ) : ℝ) * ((m : ℝ) / (p : ℝ)) =
        (((p ^ τ : ℕ) : ℤ) * m : ℤ) by rw [pow_succ]; push_cast; field_simp [hpR], stdExp_intCast]
  have hgeom := geom_sum_mul (stdExp ((m : ℝ) / (p : ℝ))) (p ^ (τ + 1))
  rw [hw_pow, sub_self, mul_eq_zero] at hgeom
  rw [hgeom.resolve_right (sub_ne_zero.mpr hw_ne), mul_zero]

private lemma filter_dvd_range_prime_pow {p l : ℕ} (hp : p.Prime) (hl1 : 1 ≤ l) :
    (Finset.range (p ^ l)).filter (fun x ↦ p ∣ x) =
      (Finset.range (p ^ (l - 1))).image (fun u ↦ p * u) := by
  have hpl : p ^ l = p * p ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl1]
  ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, ⟨u, rfl⟩⟩; exact ⟨u, by rw [hpl] at hx; exact Nat.lt_of_mul_lt_mul_left hx, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by rw [hpl]; exact Nat.mul_lt_mul_of_pos_left hu hp.pos, dvd_mul_right p u⟩

private lemma sum_dvd_prime_pow_of_le {p k l : ℕ} (hp : p.Prime) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (a : ℤ) :
    ∑ x ∈ (Finset.range (p ^ l)).filter (fun x ↦ p ∣ x),
      stdExp ((a : ℝ) * (x : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) = (p : ℂ) ^ (l - 1) := by
  rw [filter_dvd_range_prime_pow hp hl1,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h),
    Finset.sum_congr rfl fun u _ ↦ by
      have hpk : (p : ℝ) ^ k = (p : ℝ) ^ l * (p : ℝ) ^ (k - l) := by
        rw [← pow_add, Nat.add_sub_of_le hlk]
      have hplR : (p : ℝ) ^ l ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [show (a : ℝ) * ((p * u : ℕ) : ℝ) ^ k / ((p ^ l : ℕ) : ℝ) =
          ((a * (p ^ (k - l) : ℕ) * (u ^ k : ℕ) : ℤ) : ℝ) by
        push_cast; rw [mul_pow, hpk]; field_simp [hplR], stdExp_intCast],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]

private lemma sum_dvd_prime_pow_of_lt {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hl : k < l)
    (a : ℤ) :
    ∑ x ∈ (Finset.range (p ^ l)).filter (fun x ↦ p ∣ x),
      stdExp ((a : ℝ) * (x : ℝ) ^ k / ((p ^ l : ℕ) : ℝ)) =
      (p : ℂ) ^ (k - 1) * completeModSum k (p ^ (l - k)) a := by
  rw [filter_dvd_range_prime_pow hp (by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h),
    show p ^ (l - 1) = p ^ (k - 1) * p ^ (l - k) by
      rw [← pow_add, show k - 1 + (l - k) = l - 1 by omega],
    sum_range_mul_blocks, completeModSum_eq_sum_range]
  have hpkR : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpl_split : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ k * ((p ^ (l - k) : ℕ) : ℝ) := by
    exact_mod_cast (show p ^ l = p ^ k * p ^ (l - k) by rw [← pow_add, Nat.add_sub_of_le hl.le])
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [show (a : ℝ) * ((p * (u * p ^ (l - k) + r) : ℕ) : ℝ) ^ k / ((p ^ l : ℕ) : ℝ) =
          (a : ℝ) * ((u * p ^ (l - k) + r : ℕ) : ℝ) ^ k / ((p ^ (l - k) : ℕ) : ℝ) by
        rw [Nat.cast_mul, mul_pow, hpl_split]; field_simp [hpkR],
        stdExp_mul_pow_add_mul_div k (pow_pos hp.pos _) a u r],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]

/-- Exact evaluation of `CircleMethod.completeModSum` at unramified prime powers $p^l$ with
$2 \le l \le k$: $S_k(p^l, a) = p^{l - 1}$. -/
theorem completeModSum_prime_pow_of_not_dvd_of_le {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl2 : 2 ≤ l) (hlk : l ≤ k) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    completeModSum k (p ^ l) a = (p : ℂ) ^ (l - 1) := by
  rw [completeModSum_eq_sum_range, ← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ p ∣ x),
    sum_dvd_prime_pow_of_le hp (by omega) hlk a,
    sum_not_dvd_prime_pow_eq_zero hp hk ha (Or.inl ⟨hpk, hl2⟩), add_zero]

/-- Exact evaluation of `CircleMethod.gaussPowerSum` at unramified prime powers $p^l$ with
$2 \le l \le k$: $G_k(p^l, a) = p^{-1}$. -/
theorem gaussPowerSum_prime_pow_of_not_dvd_of_le {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl2 : 2 ≤ l) (hlk : l ≤ k) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    gaussPowerSum k (p ^ l) a = (p : ℂ)⁻¹ := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [gaussPowerSum_def, completeModSum_prime_pow_of_not_dvd_of_le hp hk hpk hl2 hlk ha,
    Nat.cast_pow, show (p : ℂ) ^ l = (p : ℂ) * (p : ℂ) ^ (l - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  field_simp [hpC]

/-- Exact modulus of `CircleMethod.gaussPowerSum` at unramified prime powers $p^l$ with
$2 \le l \le k$: $|G_k(p^l, a)| = p^{-1}$. -/
theorem norm_gaussPowerSum_prime_pow_of_not_dvd_of_le {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl2 : 2 ≤ l) (hlk : l ≤ k) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖gaussPowerSum k (p ^ l) a‖ = (p : ℝ)⁻¹ := by
  rw [gaussPowerSum_prime_pow_of_not_dvd_of_le hp hk hpk hl2 hlk ha, norm_inv, Complex.norm_natCast]

/-- Unramified prime-power reduction for `CircleMethod.completeModSum`: when $p \nmid k$ and
$k < l$, $S_k(p^l, a) = p^{k - 1} S_k(p^{l - k}, a)$. -/
theorem completeModSum_prime_pow_reduction_of_not_dvd {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl : k < l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    completeModSum k (p ^ l) a = (p : ℂ) ^ (k - 1) * completeModSum k (p ^ (l - k)) a := by
  rw [completeModSum_eq_sum_range, ← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ p ∣ x),
    sum_dvd_prime_pow_of_lt hp (by omega) hl a,
    sum_not_dvd_prime_pow_eq_zero hp hk ha (Or.inl ⟨hpk, by omega⟩), add_zero]

private lemma gaussPowerSum_prime_pow_reduction_of_complete {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hl : k < l) (a : ℤ)
    (hred : completeModSum k (p ^ l) a = (p : ℂ) ^ (k - 1) * completeModSum k (p ^ (l - k)) a) :
    gaussPowerSum k (p ^ l) a = (p : ℂ)⁻¹ * gaussPowerSum k (p ^ (l - k)) a := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk1 : (p : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hpC
  rw [gaussPowerSum_def, gaussPowerSum_def, hred,
    show ((p ^ l : ℕ) : ℂ) = (p : ℂ) * (p : ℂ) ^ (k - 1) * ((p ^ (l - k) : ℕ) : ℂ) by
      exact_mod_cast (show p ^ l = p * p ^ (k - 1) * p ^ (l - k) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_add, Nat.add_sub_of_le hl.le]),
    mul_inv, mul_inv]
  field_simp [hpC, hpk1]

/-- Unramified prime-power reduction for `CircleMethod.gaussPowerSum`: when $p \nmid k$ and
$k < l$, $G_k(p^l, a) = p^{-1} G_k(p^{l - k}, a)$. -/
theorem gaussPowerSum_prime_pow_reduction_of_not_dvd {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl : k < l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    gaussPowerSum k (p ^ l) a = (p : ℂ)⁻¹ * gaussPowerSum k (p ^ (l - k)) a :=
  gaussPowerSum_prime_pow_reduction_of_complete hp hk hl a
    (completeModSum_prime_pow_reduction_of_not_dvd hp hk hpk hl ha)

private lemma inv_mul_prime_pow_rpow {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hl : k ≤ l) :
    (p : ℝ)⁻¹ * ((p ^ (l - k) : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) =
      ((p ^ l : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast (p : ℝ),
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg_one (p : ℝ),
    ← Real.rpow_add hp_pos]
  congr 1; rw [Nat.cast_sub hl]; field_simp [hk_ne]; ring

/-- Refined constant-`1` unramified prime-power bound when $l \ge 2$ and $l \not\equiv 1 \pmod{k}$:
$|G_k(p^l, a)| \le (p^l)^{-1/k}$. -/
theorem norm_gaussPowerSum_prime_pow_le_rpow_of_not_dvd {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl : 2 ≤ l) (hmod : l % k ≠ 1) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖gaussPowerSum k (p ^ l) a‖ ≤ ((p ^ l : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hlk : l ≤ k
    · rw [norm_gaussPowerSum_prime_pow_of_not_dvd_of_le hp hk hpk hl hlk ha]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by linarith),
        ← Real.rpow_neg_one (p : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      have hdiv : (l : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hlk)
      nlinarith [show (l : ℝ) * -(1 / (k : ℝ)) = -((l : ℝ) / (k : ℝ)) by ring]
    · push Not at hlk
      have hmod' : (l - k) % k ≠ 1 := by
        rwa [← Nat.add_mod_right (l - k) k, Nat.sub_add_cancel hlk.le]
      have hl'2 : 2 ≤ l - k := by
        by_contra hlt; have heq1 : l - k = 1 := by omega
        rw [heq1, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod'; exact hmod' rfl
      rw [gaussPowerSum_prime_pow_reduction_of_not_dvd hp hk hpk hlk ha, norm_mul, norm_inv,
        Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (ih (l - k) (by omega) hl'2 hmod') (by positivity)).trans_eq
        (inv_mul_prime_pow_rpow hp (by omega) hlk.le)

/-- Refined unramified prime-power bound at exponents $l = m k + 1$:
$|G_k(p^{m k + 1}, a)| \le (k - 1) p^{-(m + 1/2)}$. -/
theorem norm_gaussPowerSum_prime_pow_mul_add_one_le_of_not_dvd {p k : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) (hpk : ¬ p ∣ k) (m : ℕ) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖gaussPowerSum k (p ^ (m * k + 1)) a‖ ≤
      ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-((m : ℝ) + 1 / 2)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  induction m with
  | zero => simpa using norm_gaussPowerSum_prime_le hp hk ha
  | succ m ih =>
    have hlt : k < (m + 1) * k + 1 := by nlinarith
    have hsub : (m + 1) * k + 1 - k = m * k + 1 := by rw [Nat.succ_mul]; omega
    rw [gaussPowerSum_prime_pow_reduction_of_not_dvd hp hk hpk hlt ha, hsub, norm_mul, norm_inv,
      Complex.norm_natCast]
    calc
      (p : ℝ)⁻¹ * ‖gaussPowerSum k (p ^ (m * k + 1)) a‖
        ≤ (p : ℝ)⁻¹ * (((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-((m : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((k - 1 : ℕ) : ℝ) * ((p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (-((m : ℝ) + 1 / 2))) := by
          rw [Real.rpow_neg_one]; ring
      _ = ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) + 1 / 2)) := by
          rw [← Real.rpow_add hp_pos]; congr 2; push_cast; ring

/-- Uniform unramified prime-power bound: for prime $p \nmid k$, $k \ge 2$, $l \ge 1$, and
$p \nmid a$, $|G_k(p^l, a)| \le k (p^l)^{-1/k}$. -/
theorem norm_gaussPowerSum_prime_pow_le_of_not_dvd {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : ¬ p ∣ k) (hl : 1 ≤ l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖gaussPowerSum k (p ^ l) a‖ ≤ (k : ℝ) * ((p ^ l : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hmod : l % k = 1
  · have hl_eq : l = (l / k) * k + 1 := by
      have hdiv := Nat.div_add_mod l k; rw [hmod] at hdiv; linarith
    rw [hl_eq]
    calc
      ‖gaussPowerSum k (p ^ ((l / k) * k + 1)) a‖
        ≤ ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(((l / k : ℕ) : ℝ) + 1 / 2)) :=
          norm_gaussPowerSum_prime_pow_mul_add_one_le_of_not_dvd hp hk hpk (l / k) ha
      _ ≤ (k : ℝ) * ((p ^ ((l / k) * k + 1) : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by linarith)]
          refine mul_le_mul (by exact_mod_cast Nat.sub_le k 1)
            (Real.rpow_le_rpow_of_exponent_le hp1 ?_) (by positivity) (by positivity)
          have h12 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hk_pos two_pos, one_mul, one_mul]; exact_mod_cast hk
          rw [show ((((l / k) * k + 1 : ℕ) : ℝ)) * -(1 / (k : ℝ)) =
            -(((l / k : ℕ) : ℝ) + 1 / (k : ℝ)) by push_cast; field_simp [hk_pos.ne']]; linarith
  · have hl2 : 2 ≤ l := by
      by_contra hlt; have heq1 : l = 1 := by omega
      rw [heq1, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod; exact hmod rfl
    exact (norm_gaussPowerSum_prime_pow_le_rpow_of_not_dvd hp hk hpk hl2 hmod ha).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (by omega)))

/-- General prime-power reduction for `CircleMethod.completeModSum` (covering ramified primes
$p \mid k$): for $l \ge \max(k + 1, v_p(k) + 3)$,
$S_k(p^l, a) = p^{k - 1} S_k(p^{l - k}, a)$. -/
theorem completeModSum_prime_pow_reduction {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hl : max (k + 1) (k.factorization p + 3) ≤ l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    completeModSum k (p ^ l) a = (p : ℂ) ^ (k - 1) * completeModSum k (p ^ (l - k)) a := by
  have hlk : k < l := by have := le_of_max_le_left hl; omega
  rw [completeModSum_eq_sum_range, ← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ p ∣ x),
    sum_dvd_prime_pow_of_lt hp (by omega) hlk a,
    sum_not_dvd_prime_pow_eq_zero hp hk ha (Or.inr (le_of_max_le_right hl)), add_zero]

/-- General prime-power reduction for `CircleMethod.gaussPowerSum` (covering ramified primes
$p \mid k$): for $l \ge \max(k + 1, v_p(k) + 3)$,
$G_k(p^l, a) = p^{-1} G_k(p^{l - k}, a)$. -/
theorem gaussPowerSum_prime_pow_reduction {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hl : max (k + 1) (k.factorization p + 3) ≤ l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    gaussPowerSum k (p ^ l) a = (p : ℂ)⁻¹ * gaussPowerSum k (p ^ (l - k)) a :=
  gaussPowerSum_prime_pow_reduction_of_complete hp hk
    (by have := le_of_max_le_left hl; omega) a (completeModSum_prime_pow_reduction hp hk hl ha)

/-- Uniform prime-power bound for all primes $p$ (both unramified and ramified), all $k \ge 2$,
all $l \ge 1$, and $p \nmid a$:
$|G_k(p^l, a)| \le (\text{if } p \mid k \text{ then } k^2 \text{ else } k)\, (p^l)^{-1/k}$. -/
theorem norm_gaussPowerSum_prime_pow_le {p k l : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hl : 1 ≤ l)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖gaussPowerSum k (p ^ l) a‖ ≤
      (if p ∣ k then (k : ℝ) ^ 2 else (k : ℝ)) * ((p ^ l : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) := by
  by_cases hpk : p ∣ k
  · simp only [hpk, ↓reduceIte]
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      by_cases hle : l ≤ k + 1
      · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
        have hpk_le : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hpk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hrpow_pos : 0 < ((p ^ l : ℕ) : ℝ) ^ (1 / (k : ℝ)) :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos l)) _
        have hrpow_le : ((p ^ l : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ (k : ℝ) ^ 2 := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le]
          have hexp : (l : ℝ) * (1 / (k : ℝ)) ≤ 2 := by
            rw [mul_one_div, div_le_iff₀ hk_pos]; exact_mod_cast (by omega : l ≤ 2 * k)
          calc
            (p : ℝ) ^ ((l : ℝ) * (1 / (k : ℝ)))
              ≤ (p : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 hexp
            _ = (p : ℝ) ^ (2 : ℕ) := Real.rpow_two (p : ℝ)
            _ ≤ (k : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hp_pos.le hpk_le 2
        exact (norm_gaussPowerSum_le_one k (p ^ l) a).trans
          (by rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div hrpow_pos]
              exact hrpow_le)
      · push Not at hle
        have hτ_lt : k.factorization p < k := Nat.factorization_lt p (by omega)
        rw [gaussPowerSum_prime_pow_reduction hp hk (max_le (by omega) (by omega)) ha,
          norm_mul, norm_inv, Complex.norm_natCast]
        have hih := ih (l - k) (by omega) (by omega)
        exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq
          (by rw [← mul_assoc, mul_comm (p : ℝ)⁻¹ _, mul_assoc,
            inv_mul_prime_pow_rpow hp (by omega) (by omega)])
  · simp only [hpk, ↓reduceIte]
    exact norm_gaussPowerSum_prime_pow_le_of_not_dvd hp hk hpk hl ha

/-! ### 5. Hua's global bound and concrete non-vacuity witnesses -/

private lemma norm_gaussPowerSum_le_prod_primeFactors {k : ℕ} (hk : 2 ≤ k) :
    ∀ {q : ℕ}, 1 ≤ q → ∀ a : ℤ, IsCoprime a (q : ℤ) →
      ‖gaussPowerSum k q a‖ ≤
        ∏ p ∈ q.primeFactors,
          (if p ∣ k then (k : ℝ) ^ 2 else (k : ℝ)) *
            ((p ^ q.factorization p : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a hcop
    by_cases hq1 : q = 1
    · subst hq1; simp
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      set l := q.factorization p
      have hl1 : 1 ≤ l := (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
      set q₁ := ordProj[p] q; set q₂ := ordCompl[p] q
      have hq_mul : q₁ * q₂ = q := Nat.ordProj_mul_ordCompl_eq_self q p
      have hq₁_ge : 2 ≤ q₁ := hp.two_le.trans (Nat.le_self_pow (by omega) p)
      have hq₂_pos : 1 ≤ q₂ := Nat.ordCompl_pos p (by omega)
      have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_ordCompl hp (by omega)).pow_left l
      have ha₁ : ¬ (p : ℤ) ∣ a * (q₂ : ℤ) ^ (k - 1) := fun hdvd ↦ by
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd hdvd with hpa | hpq2
        · exact hpZ.not_isUnit (hcop.isUnit_of_dvd' hpa (Int.natCast_dvd_natCast.mpr hp_dvd))
        · exact Nat.not_dvd_ordCompl hp (by omega)
            (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hpq2))
      have ha₂ : IsCoprime (a * (q₁ : ℤ) ^ (k - 1)) (q₂ : ℤ) :=
        ((by rwa [← Nat.cast_mul, hq_mul] : IsCoprime a ((q₁ : ℤ) * (q₂ : ℤ))).of_mul_right_right
          ).mul_left (Nat.isCoprime_iff_coprime.mpr hcop_q).pow_left
      have hpf : q.primeFactors = insert p q₂.primeFactors := by
        ext r; rw [Finset.mem_insert, Nat.mem_primeFactors_of_ne_zero (by omega),
          Nat.mem_primeFactors_of_ne_zero (by omega), ← hq_mul]
        refine ⟨fun ⟨hr, hrd⟩ ↦ (hr.dvd_mul.mp hrd).imp
          (fun h1 ↦ (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1))
          (fun h2 ↦ ⟨hr, h2⟩), ?_⟩
        rintro (rfl | ⟨hr, h2⟩)
        · exact ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q₂⟩
        · exact ⟨hr, dvd_mul_of_dvd_right h2 q₁⟩
      have hp_not_mem : p ∉ q₂.primeFactors := fun h ↦
        Nat.not_dvd_ordCompl hp (by omega) ((Nat.mem_primeFactors_of_ne_zero (by omega)).mp h).2
      rw [← hq_mul, gaussPowerSum_mul_of_coprime (by omega) (by omega) hq₂_pos hcop_q a,
        norm_mul, hq_mul, hpf, Finset.prod_insert hp_not_mem]
      have hprod_eq :
          (∏ r ∈ q₂.primeFactors, (if r ∣ k then (k : ℝ) ^ 2 else (k : ℝ)) *
            ((r ^ q₂.factorization r : ℕ) : ℝ) ^ (-(1 / (k : ℝ)))) =
          ∏ r ∈ q₂.primeFactors, (if r ∣ k then (k : ℝ) ^ 2 else (k : ℝ)) *
            ((r ^ q.factorization r : ℕ) : ℝ) ^ (-(1 / (k : ℝ))) :=
        Finset.prod_congr rfl fun r hr ↦ by
          have hrp : r ≠ p := fun h ↦ hp_not_mem (h ▸ hr)
          rw [Nat.factorization_ordCompl q p, Finsupp.erase_ne hrp]
      rw [← hprod_eq]
      exact mul_le_mul (norm_gaussPowerSum_prime_pow_le hp hk hl1 ha₁)
        (ih q₂ (by nlinarith) hq₂_pos (a * (q₁ : ℤ) ^ (k - 1)) ha₂) (norm_nonneg _) (by positivity)

/-- **Hua's complete exponential sum bound** (standard Lean axioms): for every degree $k \ge 2$ and
  every
$\varepsilon > 0$, there exists a constant $C > 0$ such that
$|G_k(q, a)| \le C q^{\varepsilon - 1/k}$ for all $q \ge 1$ and all $a \in \mathbb{Z}$ with
$\gcd(a, q) = 1$. -/
theorem exists_norm_gaussPowerSum_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) (a : ℤ), 1 ≤ q → IsCoprime a (q : ℤ) →
      ‖gaussPowerSum k q a‖ ≤ C * (q : ℝ) ^ (ε - 1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hεk : 0 < ε / (k : ℝ) := div_pos hε hk_pos
  set D : ℝ := Nat.divisorRpowBoundConst (ε / (k : ℝ))
  have hD_pos : 0 < D := Nat.divisorRpowBoundConst_pos hεk
  refine ⟨(k : ℝ) ^ k.primeFactors.card * D ^ k, mul_pos (pow_pos hk_pos _) (pow_pos hD_pos _),
    fun q a hq hcop ↦ ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsplit_prod :
      (∏ p ∈ q.primeFactors, (if p ∣ k then (k : ℝ) ^ 2 else (k : ℝ)) *
        ((p ^ q.factorization p : ℕ) : ℝ) ^ (-(1 / (k : ℝ)))) =
      (∏ p ∈ q.primeFactors, (if p ∣ k then (k : ℝ) else 1)) *
        (k : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (-(1 / (k : ℝ))) := by
    rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity),
      ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hq0]
    congr 1
    rw [show (k : ℝ) ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (k : ℝ) by
      rw [Finset.prod_const], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hram : (∏ p ∈ q.primeFactors, (if p ∣ k then (k : ℝ) else 1)) ≤
      (k : ℝ) ^ k.primeFactors.card := by
    rw [← Finset.prod_filter]
    have hsub : q.primeFactors.filter (· ∣ k) ⊆ k.primeFactors := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr
        ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2⟩
    simpa [Finset.prod_const] using Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun _ ↦ (k : ℝ))
      hsub (fun _ _ ↦ hk_pos.le) (fun _ _ _ ↦ Nat.one_le_cast.mpr (by omega))
  have hunram : (k : ℝ) ^ q.primeFactors.card ≤ D ^ k * (q : ℝ) ^ ε := by
    have hk_two : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have hdiv_le : ((2 : ℝ) ^ q.primeFactors.card) ≤ D * (q : ℝ) ^ (ε / (k : ℝ)) :=
      (by exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hq0 :
        (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ)).trans
        (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hεk q)
    calc (k : ℝ) ^ q.primeFactors.card
        ≤ ((2 : ℝ) ^ k) ^ q.primeFactors.card := pow_le_pow_left₀ hk_pos.le hk_two _
      _ = ((2 : ℝ) ^ q.primeFactors.card) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (D * (q : ℝ) ^ (ε / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hdiv_le k
      _ = D ^ k * (q : ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (ε / (k : ℝ))),
            ← Real.rpow_mul hq_pos.le, div_mul_cancel₀ ε hk_pos.ne']
  calc ‖gaussPowerSum k q a‖
      ≤ (∏ p ∈ q.primeFactors, (if p ∣ k then (k : ℝ) else 1)) *
          (k : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (-(1 / (k : ℝ))) :=
        (norm_gaussPowerSum_le_prod_primeFactors hk hq a hcop).trans_eq hsplit_prod
    _ ≤ ((k : ℝ) ^ k.primeFactors.card * (D ^ k * (q : ℝ) ^ ε)) * (q : ℝ) ^ (-(1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hram hunram (by positivity) (by positivity)) (by positivity)
    _ = ((k : ℝ) ^ k.primeFactors.card * D ^ k) * (q : ℝ) ^ (ε - 1 / (k : ℝ)) := by
        rw [show ((k : ℝ) ^ k.primeFactors.card * (D ^ k * (q : ℝ) ^ ε)) *
              (q : ℝ) ^ (-(1 / (k : ℝ))) =
            ((k : ℝ) ^ k.primeFactors.card * D ^ k) * ((q : ℝ) ^ ε * (q : ℝ) ^ (-(1 / (k : ℝ)))) by
              ring, ← Real.rpow_add hq_pos, sub_eq_add_neg]

/-- Concrete non-vacuity witness: $G_2(1, 1) = 1$. -/
theorem gaussPowerSum_two_one_one : gaussPowerSum 2 1 1 = 1 := by simp

/-- Concrete evaluation witness: $S_2(3, 1) = i\sqrt{3}$. -/
theorem completeModSum_two_three_one : completeModSum 2 3 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [completeModSum_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Int.cast_one, one_mul,
    Nat.cast_one, one_pow, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ 2 / 3 = 1 / 3 + ((1 : ℤ) : ℝ) by norm_num, stdExp_add_intCast,
    show (3 : ℝ) ^ 2 / 3 = ((3 : ℤ) : ℝ) by norm_num, stdExp_intCast,
    show stdExp (1 / 3) = -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I by
      rw [stdExp_def, show (2 * (Real.pi : ℂ) * Complex.I * ((1 / 3 : ℝ) : ℂ)) =
          ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring]
  ring

/-- Concrete sharpness witness: $|S_2(3, 1)| = \sqrt{3}$, attaining
`CircleMethod.norm_completeModSum_prime_le` with equality at $k = 2, p = 3, a = 1$. -/
theorem norm_completeModSum_two_three_one : ‖completeModSum 2 3 1‖ = Real.sqrt 3 := by
  rw [completeModSum_two_three_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3)]

/-- Concrete sharpness witness: $|G_2(3, 1)| = 3^{-1/2}$, attaining
`CircleMethod.norm_gaussPowerSum_prime_le` with equality at $k = 2, p = 3, a = 1$. -/
theorem norm_gaussPowerSum_two_three_one :
    ‖gaussPowerSum 2 3 1‖ = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [gaussPowerSum_def, norm_mul, norm_inv, Complex.norm_natCast, Nat.cast_ofNat,
    norm_completeModSum_two_three_one, Real.sqrt_eq_rpow, ← Real.rpow_neg_one (3 : ℝ),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1; norm_num

end CircleMethod
