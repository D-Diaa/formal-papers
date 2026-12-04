module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Quadratic Weyl Differencing and Bilinear Dispersion Estimates

This module establishes the divisor-moment, 1-step quadratic Weyl-differencing, arithmetic
progression, and bilinear dispersion inequalities underlying Hua's quadratic prime exponential
sum estimate (`PaperLib.NumberTheory.Analytic.PrimeSquareSum`):

- Higher-moment divisor bounds (`CircleMethod.sum_Icc_inv_le_one_add_log`,
  `CircleMethod.sum_Icc_card_divisors_pow_le`) bounding $\sum_{1 \le n \le Y} d(n)^r$ by
  $Y (1 + \log Y)^{2^r - 1}$.
- 1-step Weyl differencing (`CircleMethod.norm_sum_Ioc_quad_stdExp_sq_le`) and rational
  progression bounds (`CircleMethod.huaTypeIError`, `CircleMethod.norm_quad_progression_le_of_rat`,
  `CircleMethod.norm_quad_log_progression_le_of_rat`) for Type I Vaughan sums.
- Difference-of-squares divisor-fiber counting (`CircleMethod.sum_Icc_pair_expSumCap_mul_le`) and
  dyadic Type II bilinear dispersion (`CircleMethod.sum_Ioc_vaughanWeightB_sq_le`,
  `CircleMethod.sum_Ioc_norm_sq_inner_quad_le`, `CircleMethod.dyadic_pair_cap_bound`) over reduced
  rational frequencies.

## Main declarations

- `CircleMethod.sum_Icc_inv_le_one_add_log`, `CircleMethod.sum_Icc_card_divisors_pow_le`:
  harmonic and higher-moment divisor-sum bounds.
- `CircleMethod.norm_sum_Ioc_quad_stdExp_sq_le`: 1-step Weyl differencing for quadratic
  exponential sums with arbitrary linear shifts.
- `CircleMethod.huaTypeIError`, `CircleMethod.norm_quad_progression_le_of_rat`,
  `CircleMethod.norm_quad_log_progression_le_of_rat`: Vaughan Type I quadratic progression bounds.
- `CircleMethod.sum_Icc_pair_expSumCap_mul_le`, `CircleMethod.sum_Ioc_vaughanWeightB_sq_le`,
  `CircleMethod.sum_Ioc_norm_sq_inner_quad_le`, `CircleMethod.dyadic_pair_cap_bound`: Vaughan
  Type II quadratic pair dispersion and dyadic block bounds.
-/

public section

namespace CircleMethod

/-! ### Higher-moment divisor bounds -/

private lemma card_divisors_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  open scoped Pointwise in
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private lemma sum_Icc_sum_divisorsAntidiagonal {M : ℝ} (hM : 0 ≤ M) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊M⌋₊, ∑ k ∈ Finset.Icc 1 ⌊M / d⌋₊, g d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨⟨_, hnM⟩, hdk, hn0⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hdM : d ≤ ⌊M⌋₊ := (hdk ▸ Nat.le_mul_of_pos_right d hk0).trans hnM
    have hkM : k ≤ ⌊M / d⌋₊ := Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr
      ((by exact_mod_cast hdk : (d : ℝ) * k = n).symm ▸
        (Nat.cast_le.mpr hnM).trans (Nat.floor_le hM)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdM⟩, Finset.mem_Icc.mpr ⟨hk0, hkM⟩⟩
  · rintro ⟨d, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hq.1.1 hq.2.1
    have hdkM : d * k ≤ ⌊M⌋₊ := Nat.le_floor (by
      rw [Nat.cast_mul]
      exact (le_div_iff₀' (Nat.cast_pos.mpr hq.1.1)).mp
        ((Nat.cast_le.mpr hq.2.2).trans (Nat.floor_le (div_nonneg hM (Nat.cast_nonneg d)))))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdkM⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hdk_pos⟩⟩
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨d, k⟩ _; rfl

private lemma card_divisors_eq_card_antidiagonal (n : ℕ) :
    n.divisors.card = n.divisorsAntidiagonal.card := by
  rw [← Nat.map_div_left_divisors, Finset.card_map]

/-- Upper bound $\sum_{1 \le k \le Y} k^{-1} \le 1 + \log Y$ for $Y \ge 1$. -/
theorem sum_Icc_inv_le_one_add_log {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ)⁻¹ ≤ 1 + Real.log Y := by
  have hfl : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr hY
  have hsum : ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ)⁻¹ = (harmonic ⌊Y⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [hsum]
  exact (harmonic_le_one_add_log ⌊Y⌋₊).trans
    (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hfl) (Nat.floor_le (by positivity))) 1)

private lemma sum_Icc_card_divisors_succ_mul_le (r : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → w (a * b) ≤ w a * w b) :
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ (r + 1) * w n ≤
      ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r * w d *
        ∑ k ∈ Finset.Icc 1 ⌊Y / d⌋₊, (k.divisors.card : ℝ) ^ r * w k := by
  calc ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ (r + 1) * w n
      = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ∑ _x ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ r * w n :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [card_divisors_eq_card_antidiagonal, Finset.sum_const, nsmul_eq_mul, pow_succ']
          ring
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ x ∈ n.divisorsAntidiagonal,
          ((x.1.divisors.card : ℝ) ^ r * w x.1) * ((x.2.divisors.card : ℝ) ^ r * w x.2) := by
        refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun x hx ↦ ?_
        obtain ⟨hmul_n, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have h1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hmul_n.symm ▸ hn0))
        have h2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmul_n.symm ▸ hn0))
        have hc : (n.divisors.card : ℝ) ^ r ≤
            (x.1.divisors.card : ℝ) ^ r * (x.2.divisors.card : ℝ) ^ r := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by rw [← hmul_n, ← Nat.cast_mul]
                exact Nat.cast_le.mpr (card_divisors_mul_le x.1 x.2)) r
        have hw' : w n ≤ w x.1 * w x.2 := hmul_n ▸ hmul x.1 x.2 h1 h2
        calc (n.divisors.card : ℝ) ^ r * w n
            ≤ ((x.1.divisors.card : ℝ) ^ r * (x.2.divisors.card : ℝ) ^ r) * (w x.1 * w x.2) :=
              mul_le_mul hc hw' (hw n) (by positivity)
          _ = ((x.1.divisors.card : ℝ) ^ r * w x.1) * ((x.2.divisors.card : ℝ) ^ r * w x.2) := by
              ring
    _ = ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r * w d *
          ∑ k ∈ Finset.Icc 1 ⌊Y / d⌋₊, (k.divisors.card : ℝ) ^ r * w k := by
        have hanti := sum_Icc_sum_divisorsAntidiagonal hY
          (fun d k ↦ ((d.divisors.card : ℝ) ^ r * w d) * ((k.divisors.card : ℝ) ^ r * w k))
        exact hanti.trans (Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm)

private lemma sum_Icc_card_divisors_pow_div_le :
    ∀ r : ℕ, ∀ {Y : ℝ}, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ r / (n : ℝ) ≤ (1 + Real.log Y) ^ (2 ^ r)
  | 0, Y, hY => by
      simpa only [pow_zero, div_eq_mul_inv, one_mul, pow_one] using sum_Icc_inv_le_one_add_log hY
  | r + 1, Y, hY => by
      have hY0 : 0 ≤ Y := zero_le_one.trans hY
      have ih := sum_Icc_card_divisors_pow_div_le r hY
      have hsucc := sum_Icc_card_divisors_succ_mul_le r hY0 (fun n ↦ (n : ℝ)⁻¹)
        (fun n ↦ by positivity) fun a b _ _ ↦ by rw [Nat.cast_mul, mul_inv]
      simp_rw [← div_eq_mul_inv] at hsucc
      have hsub : ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ((d.divisors.card : ℝ) ^ r / d) *
            ∑ k ∈ Finset.Icc 1 ⌊Y / d⌋₊, (k.divisors.card : ℝ) ^ r / k ≤
          (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r / d) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono
            (div_le_self hY0 (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1))))
            fun _ _ _ ↦ by positivity) (by positivity)
      have hpow : (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r / d) ^ 2 ≤
          (1 + Real.log Y) ^ (2 ^ (r + 1)) := by
        calc _ ≤ ((1 + Real.log Y) ^ (2 ^ r)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) ih 2
          _ = (1 + Real.log Y) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]
      exact hsucc.trans (hsub.trans hpow)

/-- Higher-moment divisor-sum bound $\sum_{1 \le n \le Y} d(n)^r \le Y (1 + \log Y)^{2^r - 1}$
for $Y \ge 1$. -/
theorem sum_Icc_card_divisors_pow_le :
    ∀ r : ℕ, ∀ {Y : ℝ}, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ r ≤ Y * (1 + Real.log Y) ^ (2 ^ r - 1)
  | 0, Y, hY => by
      have hfl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (zero_le_one.trans hY)
      simp only [pow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        mul_one, tsub_self]
      linarith
  | r + 1, Y, hY => by
      have hY0 : 0 ≤ Y := zero_le_one.trans hY
      have hsucc := sum_Icc_card_divisors_succ_mul_le r hY0 (fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num)
      simp_rw [mul_one] at hsucc
      have hinner : ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r *
            ∑ k ∈ Finset.Icc 1 ⌊Y / d⌋₊, (k.divisors.card : ℝ) ^ r ≤
          Y * (1 + Real.log Y) ^ (2 ^ r - 1) *
            ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r / d := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hYd1 : 1 ≤ Y / d := (one_le_div (Nat.cast_pos.mpr hd1)).mpr
          ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hY0))
        have hYd_le : Y / d ≤ Y := div_le_self hY0 (Nat.one_le_cast.mpr hd1)
        have hlog : 1 + Real.log (Y / d) ≤ 1 + Real.log Y :=
          add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hYd1) hYd_le) 1
        have hlog_nn : 0 ≤ 1 + Real.log (Y / d) := add_nonneg zero_le_one (Real.log_nonneg hYd1)
        calc (d.divisors.card : ℝ) ^ r * ∑ k ∈ Finset.Icc 1 ⌊Y / d⌋₊, (k.divisors.card : ℝ) ^ r
            ≤ (d.divisors.card : ℝ) ^ r * ((Y / d) * (1 + Real.log Y) ^ (2 ^ r - 1)) :=
              mul_le_mul_of_nonneg_left ((sum_Icc_card_divisors_pow_le r hYd1).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog (2 ^ r - 1))
                  (by positivity))) (by positivity)
          _ = Y * (1 + Real.log Y) ^ (2 ^ r - 1) * ((d.divisors.card : ℝ) ^ r / d) := by ring
      have hdiv_le : Y * (1 + Real.log Y) ^ (2 ^ r - 1) *
            ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d.divisors.card : ℝ) ^ r / d ≤
          Y * (1 + Real.log Y) ^ (2 ^ (r + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hexp : (2 ^ r - 1) + 2 ^ r = 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
        calc _ ≤ Y * (1 + Real.log Y) ^ (2 ^ r - 1) * (1 + Real.log Y) ^ (2 ^ r) :=
              mul_le_mul_of_nonneg_left (sum_Icc_card_divisors_pow_div_le r hY)
                (mul_nonneg hY0 (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hY)) _))
          _ = Y * (1 + Real.log Y) ^ (2 ^ (r + 1) - 1) := by rw [mul_assoc, ← pow_add, hexp]
      exact hsucc.trans (hinner.trans hdiv_le)

/-! ### 1-step Weyl differencing for quadratic sums -/

private lemma norm_sum_Ioc_nat_stdExp_le_expSumCap (a b : ℕ) {Y : ℝ}
    (hY : 0 ≤ Y) (hab : (b : ℝ) - (a : ℝ) ≤ Y) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc a b, stdExp ((k : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
  by_cases hle : a ≤ b
  · have hbij : ∑ k ∈ Finset.Ioc a b, stdExp ((k : ℝ) * β) =
        ∑ z ∈ Finset.Ioc (a : ℤ) (b : ℤ), stdExp ((z : ℝ) * β) :=
      Finset.sum_nbij (Nat.cast : ℕ → ℤ)
        (fun k hk ↦ by rw [Finset.mem_Ioc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun z hz ↦ by
          rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hz
          exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
            Int.toNat_of_nonneg (by omega)⟩)
        (fun k _ ↦ by simp)
    rw [hbij]
    refine (norm_sum_Ioc_stdExp_le_expSumCap (Int.ofNat_le.mpr hle) β).trans ?_
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact Real.expSumCap_mono_left hab β
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg hY β

/-- **1-Step Quadratic Weyl Differencing**: for any interval $(A, B] \cap \mathbb{N}$ of length
$M = B - A$ and any $\alpha, \beta \in \mathbb{R}$,
$\bigl|\sum_{A < k \le B} e(k^2 \alpha + k \beta)\bigr|^2 \le M + 2 \sum_{1 \le h \le M}
\mathrm{expSumCap}(M, 2 h \alpha)$, uniformly in $\beta$. -/
theorem norm_sum_Ioc_quad_stdExp_sq_le (A B : ℕ) (α β : ℝ) :
    ‖∑ k ∈ Finset.Ioc A B, stdExp ((k : ℝ) ^ 2 * α + (k : ℝ) * β)‖ ^ 2 ≤
      ((B - A : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Icc 1 (B - A), Real.expSumCap ((B - A : ℕ) : ℝ) (2 * (h : ℝ) * α) := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hAB), Finset.sum_empty, norm_zero,
      Nat.sub_eq_zero_of_le hAB]
    simp
  · set M : ℕ := B - A
    set S : Finset ℕ := Finset.Ioc A B
    set g : ℕ → ℂ := fun k ↦ stdExp ((k : ℝ) ^ 2 * α + (k : ℝ) * β)
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hsq_re : ‖∑ k ∈ S, g k‖ ^ 2 = ∑ p ∈ S ×ˢ S, (g p.1 * star (g p.2)).re := by
      have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hre, Finset.sum_mul, star_sum, Complex.re_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
    set P_diag := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ p.1 = p.2
    set P_lt := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ p.2 < p.1
    set P_gt := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ p.1 < p.2
    have hpart : S ×ˢ S = P_diag ∪ (P_lt ∪ P_gt) := by
      ext ⟨k₁, k₂⟩
      simp only [P_diag, P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro hk
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨hk, hlt⟩)
        · exact Or.inl ⟨hk, rfl⟩
        · exact Or.inr (Or.inl ⟨hk, hgt⟩)
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj1 : Disjoint P_diag (P_lt ∪ P_gt) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [P_diag, P_lt, P_gt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2; omega
    have hdiag : ∑ p ∈ P_diag, (g p.1 * star (g p.2)).re ≤ (M : ℝ) := by
      have h1 : ∀ p ∈ P_diag, (g p.1 * star (g p.2)).re = 1 := fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2]
        simp [g, star_stdExp, ← stdExp_add]
      have hcard : P_diag.card ≤ M := by
        have hsub : P_diag ⊆ S.image (fun k ↦ (k, k)) := fun ⟨k₁, k₂⟩ hp ↦ by
          simp only [P_diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
          exact ⟨k₁, hp.1.1, Prod.ext rfl hp.2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Nat.card_Ioc A B))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr hcard
    have hgt_eq : ∑ p ∈ P_gt, (g p.1 * star (g p.2)).re =
        ∑ p ∈ P_lt, (g p.1 * star (g p.2)).re := by
      refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        rw [Set.mem_image]
        simp only [Finset.mem_coe, P_lt, P_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      · intro p _
        rw [← Complex.conj_re (g p.1 * star (g p.2)), map_mul, Complex.star_def,
          Complex.conj_conj, mul_comm]
    have hlt_eq : ∑ p ∈ P_lt, (g p.1 * star (g p.2)).re =
        ∑ h ∈ Finset.Icc 1 M,
          (g h * ∑ k ∈ Finset.Ioc A (B - h), stdExp ((k : ℝ) * (2 * (h : ℝ) * α))).re := by
      have hbij : ∑ p ∈ P_lt, (g p.1 * star (g p.2)).re =
          ∑ x ∈ (Finset.Icc 1 M).sigma (fun h ↦ Finset.Ioc A (B - h)),
            (g x.1 * stdExp ((x.2 : ℝ) * (2 * (x.1 : ℝ) * α))).re := by
        refine Finset.sum_nbij' (fun p ↦ ⟨p.1 - p.2, p.2⟩) (fun x ↦ (x.2 + x.1, x.2))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨k₁, k₂⟩ hp
          simp only [P_lt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
            Finset.mem_sigma, Finset.mem_Icc, M] at hp ⊢; omega
        · rintro ⟨h, k⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, P_lt, S, Finset.mem_filter,
            Finset.mem_product, M] at hx ⊢; omega
        · rintro ⟨k₁, k₂⟩ hp
          simp only [P_lt, Finset.mem_filter] at hp
          exact Prod.ext (by dsimp; omega) rfl
        · rintro ⟨h, k⟩ _; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · rintro ⟨k₁, k₂⟩ hp
          simp only [P_lt, Finset.mem_filter] at hp
          dsimp only [g]; rw [star_stdExp, ← stdExp_add, ← stdExp_add]; congr 2
          rw [Nat.cast_sub hp.2.le]; ring
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
    have hlt_le : ∑ h ∈ Finset.Icc 1 M,
          (g h * ∑ k ∈ Finset.Ioc A (B - h), stdExp ((k : ℝ) * (2 * (h : ℝ) * α))).re ≤
        ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (M : ℝ) (2 * (h : ℝ) * α) := by
      refine Finset.sum_le_sum fun h _ ↦ (Complex.re_le_norm _).trans ?_
      rw [norm_mul, show ‖g h‖ = 1 from norm_stdExp _, one_mul]
      refine norm_sum_Ioc_nat_stdExp_le_expSumCap A (B - h) hM_nn ?_ _
      rcases le_or_gt A (B - h) with hle | hgt
      · rw [← Nat.cast_sub hle]; exact Nat.cast_le.mpr (by dsimp [M]; omega)
      · linarith [show ((B - h : ℕ) : ℝ) - (A : ℝ) ≤ 0 from
          sub_nonpos.mpr (Nat.cast_le.mpr hgt.le)]
    rw [hsq_re, hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hgt_eq, hlt_eq]
    linarith

private lemma exists_rat_mul_reduced (m q : ℕ) (a : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) :
    ∃ (q' : ℕ) (a' : ℤ), 1 ≤ q' ∧ q' ≤ q ∧ q ≤ m * q' ∧ IsCoprime a' (q' : ℤ) ∧
      (m : ℝ) * ((a : ℝ) / q) = (a' : ℝ) / q' := by
  set g : ℕ := Nat.gcd m q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q hm
  set q' : ℕ := q / g
  set c : ℕ := m / g
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right m q)) hg_pos
  have hqg : q = g * q' := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right m q)).symm
  have hmg : m = g * c := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left m q)).symm
  have hcop_aq' : IsCoprime a (q' : ℤ) := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u, v * (g : ℤ), ?_⟩
    rw [show (q : ℤ) = (g : ℤ) * (q' : ℤ) by exact_mod_cast hqg] at huv
    linarith
  have hcop_ca : IsCoprime ((c : ℤ) * a) (q' : ℤ) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using Nat.coprime_div_gcd_div_gcd hg_pos)).mul_left
      hcop_aq'
  refine ⟨q', (c : ℤ) * a, hq'_pos, Nat.div_le_self q g, ?_, hcop_ca, ?_⟩
  · rw [hqg]; exact Nat.mul_le_mul_right q' (Nat.le_of_dvd hm (Nat.gcd_dvd_left m q))
  · have hg0 : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
    have hq'0 : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq'_pos).ne'
    have hqgR : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hqg
    have hmgR : (m : ℝ) = (g : ℝ) * (c : ℝ) := by exact_mod_cast hmg
    push_cast; rw [hqgR, hmgR]; field_simp

/-! ### Vaughan Type I progression estimates for quadratic sums -/

private noncomputable def huaTypeIMajorant (M q : ℕ) : ℝ :=
  (M : ℝ) ^ 2 / (q : ℝ) + (M : ℝ) * (1 + Real.log q) + (q : ℝ) * (1 + Real.log q)

private lemma huaTypeIMajorant_nonneg (M : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ huaTypeIMajorant M q := by
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  dsimp only [huaTypeIMajorant]
  positivity

private lemma huaTypeIMajorant_mono_left {M₁ M₂ q : ℕ} (hM : M₁ ≤ M₂) (hq : 1 ≤ q) :
    huaTypeIMajorant M₁ q ≤ huaTypeIMajorant M₂ q := by
  have hlog : 0 ≤ 1 + Real.log (q : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq))
  have hM : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
  dsimp only [huaTypeIMajorant]
  gcongr

private lemma norm_sum_Ioc_quad_stdExp_sq_le_majorant (A B : ℕ) {q : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc A B, stdExp ((k : ℝ) ^ 2 * ((a : ℝ) / q) + (k : ℝ) * β)‖ ^ 2 ≤
      64 * huaTypeIMajorant (B - A) q := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hAB), Finset.sum_empty, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num) (huaTypeIMajorant_nonneg _ hq)
  · set M : ℕ := B - A
    have hM_pos : 1 ≤ M := by omega
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hweyl := norm_sum_Ioc_quad_stdExp_sq_le A B ((a : ℝ) / q) β
    obtain ⟨q', a', hq'_pos, hq'_le_q, hq_le_2q', hcop', hfrac⟩ :=
      exists_rat_mul_reduced 2 q a (by decide) hq hcop
    have hsum_cap := sum_Icc_expSumCap_const_le (q := q') (M := M) (a := a')
      (α := (a' : ℝ) / q') (Y := (M : ℝ)) hq'_pos hM_pos hM_nn hcop' (by simp)
    have hrew :
        ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (M : ℝ) (2 * (h : ℝ) * ((a : ℝ) / q)) =
        ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (M : ℝ) ((h : ℝ) * ((a' : ℝ) / q')) := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 1
      rw [← show (2 : ℝ) * ((a : ℝ) / q) = (a' : ℝ) / q' by simpa using hfrac]
      ring
    have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq'_posR : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
    have hq_2q' : (q : ℝ) ≤ 2 * (q' : ℝ) := by exact_mod_cast hq_le_2q'
    have hq'q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'_le_q
    have hlogq : 1 ≤ 1 + Real.log (q : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hq)]
    have hfac1 : 3 * (M : ℝ) / (q' : ℝ) + 1 ≤ 6 * (M : ℝ) / (q : ℝ) + 2 := by
      have hdiv : 3 * (M : ℝ) / (q' : ℝ) ≤ 6 * (M : ℝ) / (q : ℝ) := by
        rw [div_le_div_iff₀ hq'_posR hq_posR]
        nlinarith [hM_nn, hq_2q']
      linarith
    have hfac2 : 2 * (M : ℝ) + 4 * (q' : ℝ) * (1 + Real.log (q' : ℝ)) ≤
        2 * (M : ℝ) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have hlog : Real.log (q' : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hq'_posR hq'q
      have hlogq'_nn : 0 ≤ 1 + Real.log (q' : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq'_pos))
      gcongr
    have hexp :
        (M : ℝ) + 2 * (6 * (M : ℝ) / q + 2) * (2 * (M : ℝ) + 4 * (q : ℝ) * (1 + Real.log q)) =
          24 * ((M : ℝ) ^ 2 / q) + (48 * (1 + Real.log q) + 9) * (M : ℝ) +
            16 * (q : ℝ) * (1 + Real.log q) := by
      have hq_ne : (q : ℝ) ≠ 0 := hq_posR.ne'
      field_simp; ring
    have h12 :
        (M : ℝ) +
            2 * ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (M : ℝ) (2 * (h : ℝ) * ((a : ℝ) / q)) ≤
          24 * ((M : ℝ) ^ 2 / q) + (48 * (1 + Real.log q) + 9) * (M : ℝ) +
            16 * (q : ℝ) * (1 + Real.log q) := by
      rw [hrew, ← hexp]
      have hprod := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      linarith [hsum_cap.trans hprod]
    refine hweyl.trans (h12.trans ?_)
    dsimp only [huaTypeIMajorant]
    have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by linarith
    nlinarith [div_nonneg (sq_nonneg (M : ℝ)) hq_posR.le,
      mul_nonneg hM_nn hlogq_nn, mul_nonneg hq_posR.le hlogq_nn,
      mul_le_mul_of_nonneg_left hlogq hM_nn]

private lemma norm_sum_Icc_quad_stdExp_sq_le_majorant (M : ℕ) {q : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 M, stdExp ((k : ℝ) ^ 2 * ((a : ℝ) / q) + (k : ℝ) * β)‖ ^ 2 ≤
      64 * huaTypeIMajorant M q := by
  have hIcc : Finset.Icc 1 M = Finset.Ioc 0 M := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc]
  simpa only [Nat.sub_zero] using norm_sum_Ioc_quad_stdExp_sq_le_majorant 0 M hq hcop β

private lemma norm_sum_Icc_log_mul_quad_stdExp_sq_le_majorant (M : ℕ) {q : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 M,
        (Real.log k : ℂ) * stdExp ((k : ℝ) ^ 2 * ((a : ℝ) / q) + (k : ℝ) * β)‖ ^ 2 ≤
      64 * (Real.log (max 1 M)) ^ 2 * huaTypeIMajorant M q := by
  by_cases hM : M ≤ 1
  · have hsum0 :
        ∑ k ∈ Finset.Icc 1 M,
          (Real.log k : ℂ) * stdExp ((k : ℝ) ^ 2 * ((a : ℝ) / q) + (k : ℝ) * β) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : k = 1 := by omega
      subst hk1; simp
    rw [hsum0, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (huaTypeIMajorant_nonneg M hq)
  · have hM1 : 1 ≤ M := by omega
    let efn : ℕ → ℂ := fun k ↦ stdExp ((k : ℝ) ^ 2 * ((a : ℝ) / q) + (k : ℝ) * β)
    have htele : ∀ k (hk : 1 ≤ k),
        ∑ j ∈ Finset.Ico 1 k, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) = Real.log k := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
        rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1, ih h1]
        ring
    have hrewrite :
        ∑ k ∈ Finset.Icc 1 M, (Real.log k : ℂ) * efn k =
          ∑ j ∈ Finset.Ico 1 M,
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
              ∑ k ∈ Finset.Icc (j + 1) M, efn k := by
      have hterm : ∀ k ∈ Finset.Icc 1 M,
          (Real.log k : ℂ) * efn k =
            ∑ j ∈ Finset.Ico 1 M,
              if j < k then ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * efn k else 0 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Ico 1 M).filter (· < k) = Finset.Ico 1 k := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt, ← Finset.sum_mul, ← Complex.ofReal_sum, htele k hk.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 M).filter (j < ·) = Finset.Icc (j + 1) M := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Finset.mul_sum]
    have hteleM := htele M hM1
    set B : ℝ := 64 * huaTypeIMajorant M q
    have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (huaTypeIMajorant_nonneg M hq)
    have hinner : ∀ j ∈ Finset.Ico 1 M, ‖∑ k ∈ Finset.Icc (j + 1) M, efn k‖ ≤ Real.sqrt B := by
      intro j _
      have hIcc : Finset.Icc (j + 1) M = Finset.Ioc j M := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hIcc]
      have hmaj := norm_sum_Ioc_quad_stdExp_sq_le_majorant j M hq hcop β
      have hmono := huaTypeIMajorant_mono_left (Nat.sub_le M j) hq
      exact Real.le_sqrt_of_sq_le (hmaj.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))
    have hnorm_le : ‖∑ k ∈ Finset.Icc 1 M, (Real.log k : ℂ) * efn k‖ ≤
        Real.log (max (1 : ℝ) M) * Real.sqrt B := by
      rw [hrewrite]
      calc ‖∑ j ∈ Finset.Ico 1 M,
              ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
                ∑ k ∈ Finset.Icc (j + 1) M, efn k‖
          ≤ ∑ j ∈ Finset.Ico 1 M,
              ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
                ∑ k ∈ Finset.Icc (j + 1) M, efn k‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico 1 M,
              (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) * Real.sqrt B := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j :=
              sub_nonneg.mpr
                (Real.log_le_log (Nat.cast_pos.mpr hj.1) (by exact_mod_cast Nat.le_succ j))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hinner j (Finset.mem_Ico.mpr hj)) hdiff_nn
        _ = Real.log M * Real.sqrt B := by rw [← Finset.sum_mul, hteleM]
        _ = Real.log (max (1 : ℝ) M) * Real.sqrt B := by
            rw [max_eq_right (Nat.one_le_cast.mpr hM1)]
    calc ‖∑ k ∈ Finset.Icc 1 M, (Real.log k : ℂ) * efn k‖ ^ 2
        ≤ (Real.log (max (1 : ℝ) M) * Real.sqrt B) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = 64 * (Real.log (max (1 : ℝ) M)) ^ 2 * huaTypeIMajorant M q := by
          rw [mul_pow, Real.sq_sqrt hB_nn]; dsimp [B]; ring

/-- Relative quadratic Weyl-differencing error factor
$d^4 / q + d^3 (1 + 2 \log N) / N + d^4 q (1 + 2 \log N) / N^2$ for progression step $d$. -/
noncomputable def huaTypeIError (N : ℝ) (d q : ℕ) : ℝ :=
  (d : ℝ) ^ 4 / q + (d : ℝ) ^ 3 * (1 + 2 * Real.log N) / N +
    (d : ℝ) ^ 4 * (q : ℝ) * (1 + 2 * Real.log N) / N ^ 2

/-- Definitional equality for `CircleMethod.huaTypeIError`. -/
theorem huaTypeIError_def (N : ℝ) (d q : ℕ) :
    huaTypeIError N d q =
      (d : ℝ) ^ 4 / q + (d : ℝ) ^ 3 * (1 + 2 * Real.log N) / N +
        (d : ℝ) ^ 4 * (q : ℝ) * (1 + 2 * Real.log N) / N ^ 2 := by
  rfl

/-- Nonnegativity of `CircleMethod.huaTypeIError` for $N \ge 1$. -/
theorem huaTypeIError_nonneg {N : ℝ} {d q : ℕ} (hN : 1 ≤ N) :
    0 ≤ huaTypeIError N d q := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  dsimp only [huaTypeIError]
  positivity

private lemma huaTypeIMajorant_reduced_le {N : ℝ} {d q q' : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqN : (q : ℝ) ≤ N ^ 2)
    (hq'_le : q' ≤ q) (hq_le : q ≤ d ^ 2 * q') :
    huaTypeIMajorant ⌊N / d⌋₊ q' ≤ (N / d) ^ 2 * huaTypeIError N d q := by
  have hN_pos : 0 < N := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'
  have hM_le : (⌊N / d⌋₊ : ℝ) ≤ N / d := Nat.floor_le (div_nonneg hN_pos.le hd_pos.le)
  have hq'_leR : (q' : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq'_le
  have hq_leR : (q : ℝ) ≤ (d : ℝ) ^ 2 * (q' : ℝ) := by exact_mod_cast hq_le
  have hlogq : 1 + Real.log (q' : ℝ) ≤ 1 + 2 * Real.log N := by
    have h1 : Real.log (q' : ℝ) ≤ Real.log (N ^ 2) := Real.log_le_log hq'_pos (hq'_leR.trans hqN)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogq_nn : 0 ≤ 1 + Real.log (q' : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq'))
  have hlogN_pos : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogN_nn : 0 ≤ 1 + 2 * Real.log N := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have h1d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have h1 : (⌊N / d⌋₊ : ℝ) ^ 2 / q' ≤ (N / d) ^ 2 * ((d : ℝ) ^ 4 / q) := by
    have hdiv1 : (⌊N / d⌋₊ : ℝ) ^ 2 / q' ≤ (N / d) ^ 2 / q' :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2) hq'_pos.le
    have hdiv2 : 1 / (q' : ℝ) ≤ (d : ℝ) ^ 4 / (q : ℝ) := by
      rw [div_le_div_iff₀ hq'_pos hq_pos]
      have hd24 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by nlinarith [sq_nonneg (d : ℝ)]
      nlinarith
    calc (⌊N / d⌋₊ : ℝ) ^ 2 / q'
        ≤ (N / d) ^ 2 / q' := hdiv1
      _ = (N / d) ^ 2 * (1 / q') := by rw [mul_one_div]
      _ ≤ (N / d) ^ 2 * ((d : ℝ) ^ 4 / q) := mul_le_mul_of_nonneg_left hdiv2 (sq_nonneg _)
  have h2 : (⌊N / d⌋₊ : ℝ) * (1 + Real.log q') ≤
      (N / d) ^ 2 * ((d : ℝ) ^ 3 * (1 + 2 * Real.log N) / N) := by
    have hmul1 : (⌊N / d⌋₊ : ℝ) * (1 + Real.log q') ≤ (N / d) * (1 + 2 * Real.log N) :=
      mul_le_mul hM_le hlogq hlogq_nn (div_nonneg hN_pos.le hd_pos.le)
    have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have heq2 : (N / d) * (1 + 2 * Real.log N) =
        (N / d) ^ 2 * ((d : ℝ) * (1 + 2 * Real.log N) / N) := by field_simp
    refine hmul1.trans (heq2.trans_le ?_)
    gcongr
  have h3 : (q' : ℝ) * (1 + Real.log q') ≤
      (N / d) ^ 2 * ((d : ℝ) ^ 4 * (q : ℝ) * (1 + 2 * Real.log N) / N ^ 2) := by
    have hmul1 : (q' : ℝ) * (1 + Real.log q') ≤ (q : ℝ) * (1 + 2 * Real.log N) :=
      mul_le_mul hq'_leR hlogq hlogq_nn hq_pos.le
    have hd24 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by nlinarith [sq_nonneg (d : ℝ)]
    have heq3 : (q : ℝ) * (1 + 2 * Real.log N) =
        (N / d) ^ 2 * ((d : ℝ) ^ 2 * (q : ℝ) * (1 + 2 * Real.log N) / N ^ 2) := by field_simp
    refine hmul1.trans (heq3.trans_le ?_)
    gcongr
  dsimp only [huaTypeIMajorant, huaTypeIError]
  linarith

/-- Unweighted quadratic progression bound at rational frequency $a / q$. -/
theorem norm_quad_progression_le_of_rat (N : ℝ) {d q : ℕ} {a : ℤ} (hN : 2 ≤ N)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N ^ 2)
    (hcop : IsCoprime a (q : ℤ)) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
        stdExp (((d * k : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((d * k : ℕ) : ℝ) * β)‖ ≤
      8 * (N / d) * Real.sqrt (huaTypeIError N d q) := by
  obtain ⟨q', a', hq'_pos, hq'_le_q, hq_le_d2q', hcop', hfrac⟩ :=
    exists_rat_mul_reduced (d ^ 2) q a (Nat.one_le_pow 2 d hd) hq hcop
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
        stdExp (((d * k : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((d * k : ℕ) : ℝ) * β) =
      ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
        stdExp ((k : ℝ) ^ 2 * ((a' : ℝ) / q') + (k : ℝ) * ((d : ℝ) * β)) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg stdExp ?_
    have hfrac' : (d : ℝ) ^ 2 * ((a : ℝ) / q) = (a' : ℝ) / q' := by simpa using hfrac
    push_cast
    calc ((d : ℝ) * k) ^ 2 * ((a : ℝ) / q) + (d : ℝ) * k * β
        = (k : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((a : ℝ) / q)) + (k : ℝ) * ((d : ℝ) * β) := by ring
      _ = (k : ℝ) ^ 2 * ((a' : ℝ) / q') + (k : ℝ) * ((d : ℝ) * β) := by rw [hfrac']
  rw [hsum_eq]
  have hmaj := norm_sum_Icc_quad_stdExp_sq_le_majorant ⌊N / d⌋₊ hq'_pos hcop' ((d : ℝ) * β)
  have hm := huaTypeIMajorant_reduced_le hN hd hq hq'_pos hqN hq'_le_q hq_le_d2q'
  have hE_nn : 0 ≤ huaTypeIError N d q := huaTypeIError_nonneg (by linarith)
  have hsq : ‖∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
      stdExp ((k : ℝ) ^ 2 * ((a' : ℝ) / q') + (k : ℝ) * ((d : ℝ) * β))‖ ^ 2 ≤
      (8 * (N / d) * Real.sqrt (huaTypeIError N d q)) ^ 2 := by
    calc _ ≤ 64 * huaTypeIMajorant ⌊N / d⌋₊ q' := hmaj
      _ ≤ 64 * ((N / d) ^ 2 * huaTypeIError N d q) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = (8 * (N / d) * Real.sqrt (huaTypeIError N d q)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hE_nn]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Logarithmically weighted quadratic progression bound at rational frequency $a / q$. -/
theorem norm_quad_log_progression_le_of_rat (N : ℝ) {d q : ℕ} {a : ℤ} (hN : 2 ≤ N)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N ^ 2)
    (hcop : IsCoprime a (q : ℤ)) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
        (Real.log k : ℂ) *
          stdExp (((d * k : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((d * k : ℕ) : ℝ) * β)‖ ≤
      8 * (Real.log N) * (N / d) * Real.sqrt (huaTypeIError N d q) := by
  obtain ⟨q', a', hq'_pos, hq'_le_q, hq_le_d2q', hcop', hfrac⟩ :=
    exists_rat_mul_reduced (d ^ 2) q a (Nat.one_le_pow 2 d hd) hq hcop
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (Real.log k : ℂ) *
        stdExp (((d * k : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((d * k : ℕ) : ℝ) * β) =
      ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (Real.log k : ℂ) *
        stdExp ((k : ℝ) ^ 2 * ((a' : ℝ) / q') + (k : ℝ) * ((d : ℝ) * β)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    have hfrac' : (d : ℝ) ^ 2 * ((a : ℝ) / q) = (a' : ℝ) / q' := by simpa using hfrac
    push_cast
    calc ((d : ℝ) * k) ^ 2 * ((a : ℝ) / q) + (d : ℝ) * k * β
        = (k : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((a : ℝ) / q)) + (k : ℝ) * ((d : ℝ) * β) := by ring
      _ = (k : ℝ) ^ 2 * ((a' : ℝ) / q') + (k : ℝ) * ((d : ℝ) * β) := by rw [hfrac']
  rw [hsum_eq]
  have hmaj := norm_sum_Icc_log_mul_quad_stdExp_sq_le_majorant ⌊N / d⌋₊ hq'_pos hcop' ((d : ℝ) * β)
  have hm := huaTypeIMajorant_reduced_le hN hd hq hq'_pos hqN hq'_le_q hq_le_d2q'
  have hN_pos : 0 < N := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogM_le : Real.log (max (1 : ℝ) ⌊N / d⌋₊) ≤ Real.log N := by
    have hM_le_N : (⌊N / d⌋₊ : ℝ) ≤ N :=
      (Nat.floor_le (div_nonneg hN_pos.le hd_pos.le)).trans
        (div_le_self hN_pos.le (Nat.one_le_cast.mpr hd))
    exact Real.log_le_log (by positivity) (max_le (by linarith) hM_le_N)
  have hlogM_nn : 0 ≤ Real.log (max (1 : ℝ) ⌊N / d⌋₊) := Real.log_nonneg (le_max_left 1 _)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hE_nn : 0 ≤ huaTypeIError N d q := huaTypeIError_nonneg (by linarith)
  have hhua_nn : 0 ≤ huaTypeIMajorant ⌊N / d⌋₊ q' := huaTypeIMajorant_nonneg _ hq'_pos
  have hsq : ‖∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (Real.log k : ℂ) *
      stdExp ((k : ℝ) ^ 2 * ((a' : ℝ) / q') + (k : ℝ) * ((d : ℝ) * β))‖ ^ 2 ≤
      (8 * (Real.log N) * (N / d) * Real.sqrt (huaTypeIError N d q)) ^ 2 := by
    have hlog_sq : (Real.log (max (1 : ℝ) ⌊N / d⌋₊)) ^ 2 ≤ (Real.log N) ^ 2 :=
      pow_le_pow_left₀ hlogM_nn hlogM_le 2
    calc _ ≤ 64 * (Real.log (max (1 : ℝ) ⌊N / d⌋₊)) ^ 2 * huaTypeIMajorant ⌊N / d⌋₊ q' := hmaj
      _ ≤ 64 * (Real.log N) ^ 2 * ((N / d) ^ 2 * huaTypeIError N d q) := by gcongr
      _ = (8 * Real.log N * (N / d) * Real.sqrt (huaTypeIError N d q)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hE_nn]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-! ### Type II bilinear dispersion for quadratic sums -/

private lemma card_sub_add_ordered_fiber_le (K₀ j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter
        fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j).card ≤
      j.divisors.card ^ 2 := by
  set S_lt := (Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter
    fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j
  have hinj : Set.MapsTo (fun p : ℕ × ℕ ↦ (p.1 - p.2, p.1 + p.2)) (S_lt : Set (ℕ × ℕ))
      ((j.divisors ×ˢ j.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp
    simp only [Finset.mem_coe, S_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have hp21 : p.2 < p.1 := hp.2.1
    have hdvd : ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j := hp.2.2
    have hnat : ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2) = (((p.1 - p.2) * (p.1 + p.2) : ℕ) : ℤ) := by
      push_cast [hp21.le]; ring
    rw [hnat, Int.natAbs_natCast] at hdvd
    have hj0 : j ≠ 0 := Nat.ne_of_gt hj
    exact ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hdvd, hj0⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hdvd, hj0⟩⟩
  have hinj_map : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 - p.2, p.1 + p.2)) S_lt := by
    intro p hp q hq heq
    have h1 : p.1 - p.2 = q.1 - q.2 := congrArg Prod.fst heq
    have h2 : p.1 + p.2 = q.1 + q.2 := congrArg Prod.snd heq
    simp only [Finset.mem_coe, S_lt, Finset.mem_filter] at hp hq
    ext <;> omega
  exact (Finset.card_le_card_of_injOn (fun p ↦ (p.1 - p.2, p.1 + p.2)) hinj hinj_map).trans_eq
    (by rw [Finset.card_product, sq])

private lemma card_sub_add_fiber_le (K₀ j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter
        fun p : ℕ × ℕ ↦ p.1 ≠ p.2 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j).card : ℝ) ≤
      2 * (j.divisors.card : ℝ) ^ 2 := by
  classical
  set S := (Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter
    fun p : ℕ × ℕ ↦ p.1 ≠ p.2 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j
  set S_lt := (Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter
    fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j
  set S_gt := (Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter
    fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j
  have hunion : S = S_lt ∪ S_gt := by
    ext p
    simp only [S, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp1, hne, hd⟩
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact Or.inr ⟨hp1, h12, hd⟩
      · exact Or.inl ⟨hp1, h21, hd⟩
    · rintro (⟨hp1, h21, hd⟩ | ⟨hp1, h12, hd⟩)
      · exact ⟨hp1, h21.ne', hd⟩
      · exact ⟨hp1, h12.ne, hd⟩
  have hswap_dvd : ∀ a b : ℕ,
      ((b : ℤ) ^ 2 - (a : ℤ) ^ 2).natAbs = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2).natAbs := fun a b ↦ by
    rw [← Int.natAbs_neg, neg_sub]
  have hgt_eq : S_gt.card = S_lt.card := by
    refine Finset.card_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, S_gt, S_lt, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, (hswap_dvd p.1 p.2).symm ▸ hp.2.2⟩
    · intro p _ q _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      rw [Set.mem_image]
      simp only [Finset.mem_coe, S_lt, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp
      refine ⟨(p.2, p.1), Finset.mem_coe.mpr ?_, rfl⟩
      simp only [S_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, (hswap_dvd p.1 p.2).symm ▸ hp.2.2⟩
  have hle : S.card ≤ S_lt.card + S_gt.card := hunion ▸ Finset.card_union_le _ _
  have hlt : S_lt.card ≤ j.divisors.card ^ 2 := card_sub_add_ordered_fiber_le K₀ j hj
  have hnat : S.card ≤ 2 * j.divisors.card ^ 2 := by omega
  exact_mod_cast hnat

private lemma sum_Icc_card_divisors_sq_mul_expSumCap_le {J : ℕ} {M : ℝ} (hJ : 1 ≤ J) (hM : 0 ≤ M)
    {q : ℕ} {a : ℤ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) :
    ∑ j ∈ Finset.Icc 1 J,
        (j.divisors.card : ℝ) ^ 2 * Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q)) ≤
      Real.sqrt ((J : ℝ) * (1 + Real.log J) ^ 15) *
        Real.sqrt (M * ((3 * (J : ℝ) / q + 1) * (2 * M + 4 * (q : ℝ) * (1 + Real.log q)))) := by
  have hcs :
      ∑ j ∈ Finset.Icc 1 J,
          (j.divisors.card : ℝ) ^ 2 * Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q)) ≤
        Real.sqrt (∑ j ∈ Finset.Icc 1 J, ((j.divisors.card : ℝ) ^ 2) ^ 2) *
          Real.sqrt (∑ j ∈ Finset.Icc 1 J, (Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q))) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 J)
      (fun j ↦ (j.divisors.card : ℝ) ^ 2) (fun j ↦ Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q)))
    have hsq_r : (∑ j ∈ Finset.Icc 1 J,
        (j.divisors.card : ℝ) ^ 2 * Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q))) ^ 2 ≤
        (Real.sqrt (∑ j ∈ Finset.Icc 1 J, ((j.divisors.card : ℝ) ^ 2) ^ 2) *
          Real.sqrt (∑ j ∈ Finset.Icc 1 J,
            (Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q))) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_r
  have h1 : ∑ j ∈ Finset.Icc 1 J, ((j.divisors.card : ℝ) ^ 2) ^ 2 ≤
      (J : ℝ) * (1 + Real.log J) ^ 15 := by
    have hpow4 : ∑ j ∈ Finset.Icc 1 J, (j.divisors.card : ℝ) ^ 4 ≤
        (J : ℝ) * (1 + Real.log J) ^ 15 := by
      have hJ1 : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
      have hfl : ⌊(J : ℝ)⌋₊ = J := Nat.floor_natCast J
      simpa only [hfl, show (2 ^ 4 - 1 : ℕ) = 15 by norm_num] using
        sum_Icc_card_divisors_pow_le 4 hJ1
    exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans hpow4
  have h2 : ∑ j ∈ Finset.Icc 1 J, (Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q))) ^ 2 ≤
      M * ((3 * (J : ℝ) / q + 1) * (2 * M + 4 * (q : ℝ) * (1 + Real.log q))) := by
    have hsq_le : ∑ j ∈ Finset.Icc 1 J, (Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q))) ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 J, M * Real.expSumCap M ((j : ℝ) * ((a : ℝ) / q)) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Real.expSumCap_le_left M _) (Real.expSumCap_nonneg hM _)
    rw [← Finset.mul_sum] at hsq_le
    have hrec := sum_Icc_expSumCap_const_le hq hJ hM hcop
      (by simp : |((a : ℝ) / q) - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    exact hsq_le.trans (mul_le_mul_of_nonneg_left hrec hM)
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sum_offDiag_expSumCap_le (K₀ M_nat : ℕ) {M : ℝ} (hM_nn : 0 ≤ M)
    {q q' : ℕ} {a a' : ℤ}
    (hfrac' : (2 : ℝ) * ((a : ℝ) / q) = (a' : ℝ) / q') :
    ∑ p ∈ (Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀).filter (fun p : ℕ × ℕ ↦ p.1 ≠ p.2),
        ∑ h ∈ Finset.Icc 1 M_nat,
          Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q)) ≤
      2 * ∑ j ∈ Finset.Icc 1 (K₀ ^ 2 * M_nat),
        (j.divisors.card : ℝ) ^ 2 * Real.expSumCap M ((j : ℝ) * ((a' : ℝ) / q')) := by
  set P := Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀
  set P_off := P.filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2
  set J₀ : ℕ := K₀ ^ 2 * M_nat
  have hdiff_pos : ∀ p ∈ P_off, 1 ≤ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs := by
    intro p hp
    refine Int.natAbs_pos.mpr fun heq ↦ (Finset.mem_filter.mp hp).2 ?_
    have hsq : ((p.1 : ℕ) : ℝ) ^ 2 = ((p.2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast sub_eq_zero.mp heq
    have h12 : (p.1 : ℝ) = (p.2 : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ p.1 from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ p.2 from Nat.cast_nonneg _]
    exact_mod_cast h12
  have hmap_idx : ∀ p ∈ P_off, ∀ h ∈ Finset.Icc 1 M_nat,
      ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs * h ∈ Finset.Icc 1 J₀ := by
    intro p hp h hh
    have hdp := hdiff_pos p hp
    simp only [P_off, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hh
    have hdiff_le : ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ≤ K₀ ^ 2 := by
      have hbound : |((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2)| ≤ (K₀ : ℤ) ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [show (1 : ℤ) ≤ p.1 from by exact_mod_cast hp.1.1.1,
          show (1 : ℤ) ≤ p.2 from by exact_mod_cast hp.1.2.1,
          show (p.1 : ℤ) ≤ K₀ from by exact_mod_cast hp.1.1.2,
          show (p.2 : ℤ) ≤ K₀ from by exact_mod_cast hp.1.2.2]
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact_mod_cast hbound
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hdp hh.1, Nat.mul_le_mul hdiff_le hh.2⟩
  have hrew : ∀ p ∈ P_off, ∀ h ∈ Finset.Icc 1 M_nat,
      Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q)) =
      Real.expSumCap M
        (((((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs * h : ℕ) : ℝ) * ((a' : ℝ) / q')) := by
    intro p _ h _
    set z : ℤ := (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2
    have hz_def : (z : ℝ) = (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 := by dsimp [z]; push_cast; ring
    rcases le_or_gt 0 z with hz | hz
    · have hz_eq : (z.natAbs : ℝ) = (z : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
          abs_of_nonneg (by exact_mod_cast hz)]
      congr 1; rw [Nat.cast_mul, hz_eq, hz_def, ← hfrac']; ring
    · have hz_eq : (z.natAbs : ℝ) = -(z : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
          abs_of_neg (by exact_mod_cast hz)]
      rw [← Real.expSumCap_neg_right]; congr 1; rw [Nat.cast_mul, hz_eq, hz_def, ← hfrac']; ring
  rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun h hh ↦ hrew p hp h hh,
    ← Finset.sum_product']
  set idx : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ ((x.1.1 : ℤ) ^ 2 - (x.1.2 : ℤ) ^ 2).natAbs * x.2
  have hmaps : ∀ x ∈ P_off ×ˢ Finset.Icc 1 M_nat, idx x ∈ Finset.Icc 1 J₀ := fun x hx ↦
    hmap_idx x.1 (Finset.mem_product.mp hx).1 x.2 (Finset.mem_product.mp hx).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  set F_j := (P_off ×ˢ Finset.Icc 1 M_nat).filter (fun x ↦ idx x = j)
  have hF_const : ∑ x ∈ F_j, Real.expSumCap M ((idx x : ℝ) * ((a' : ℝ) / q')) =
      (F_j.card : ℝ) * Real.expSumCap M ((j : ℝ) * ((a' : ℝ) / q')) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hF_const]
  have hF_card : (F_j.card : ℝ) ≤ 2 * (j.divisors.card : ℝ) ^ 2 := by
    have hinj_fst : Set.InjOn Prod.fst (F_j : Set ((ℕ × ℕ) × ℕ)) := by
      intro x hx y hy heq
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hidx_eq : idx x = idx y := hx'.2.trans hy'.2.symm
      have hd_pos := hdiff_pos x.1 (Finset.mem_product.mp hx'.1).1
      have hx2_eq : x.2 = y.2 := by
        dsimp [idx] at hidx_eq; rw [heq] at hidx_eq
        exact Nat.eq_of_mul_eq_mul_left (by rwa [← heq]) hidx_eq
      exact Prod.ext heq hx2_eq
    have hmaps_fst : Set.MapsTo Prod.fst (F_j : Set ((ℕ × ℕ) × ℕ))
        ((P.filter fun p : ℕ × ℕ ↦
          p.1 ≠ p.2 ∧ ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs ∣ j : Finset (ℕ × ℕ)) :
          Set (ℕ × ℕ)) := by
      intro x hx
      simp only [Finset.mem_coe, F_j, Finset.mem_filter, Finset.mem_product, P_off, P] at hx ⊢
      exact ⟨hx.1.1.1, hx.1.1.2, ⟨x.2, hx.2.symm⟩⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card_of_injOn Prod.fst hmaps_fst hinj_fst)).trans
      (card_sub_add_fiber_le K₀ j (Finset.mem_Icc.mp hj).1)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hF_card (Real.expSumCap_nonneg hM_nn _)

/-- **Type II Quadratic Pair Dispersion Bound**: bounds the diagonal plus off-diagonal Weyl-cap
sum over $(p_1, p_2) \in \{1, \dots, K_0\}^2$ at reduced rational frequency $a / q$. -/
theorem sum_Icc_pair_expSumCap_mul_le (K₀ M_nat : ℕ) {M : ℝ} (hM : (M_nat : ℝ) ≤ M)
    (hK₀ : 1 ≤ K₀) (hM_pos : 1 ≤ M_nat) {q : ℕ} {a : ℤ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) :
    ∑ p ∈ Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀,
        (if p.1 = p.2 then M ^ 2
         else M + 2 * ∑ h ∈ Finset.Icc 1 M_nat,
           Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) ≤
      (K₀ : ℝ) * M ^ 2 + (K₀ : ℝ) ^ 2 * M +
        4 * Real.sqrt ((2 * (K₀ : ℝ) ^ 2 * M_nat) *
            (1 + Real.log (2 * (K₀ : ℝ) ^ 2 * M_nat)) ^ 15) *
          Real.sqrt (M * ((3 * (2 * (K₀ : ℝ) ^ 2 * M_nat) / q + 1) *
            (2 * M + 4 * (q : ℝ) * (1 + Real.log q)))) := by
  have hM_nn : 0 ≤ M := (Nat.cast_nonneg M_nat).trans hM
  set P := Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀
  set P_diag := P.filter fun p : ℕ × ℕ ↦ p.1 = p.2
  set P_off := P.filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2
  have hsplit : P = P_diag ∪ P_off := by
    ext p; simp only [P, P_diag, P_off, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint P_diag P_off := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiag_sum : ∑ p ∈ P_diag,
      (if p.1 = p.2 then M ^ 2 else M + 2 * ∑ h ∈ Finset.Icc 1 M_nat,
        Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) ≤
      (K₀ : ℝ) * M ^ 2 := by
    have hsub : P_diag ⊆ (Finset.Icc 1 K₀).image (fun k ↦ (k, k)) := fun ⟨k₁, k₂⟩ hp ↦ by
      simp only [P_diag, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
      exact ⟨k₁, hp.1.1, Prod.ext rfl hp.2⟩
    have hcard : P_diag.card ≤ K₀ := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (by simp))
    have hcongr : ∑ p ∈ P_diag,
        (if p.1 = p.2 then M ^ 2 else M + 2 * ∑ h ∈ Finset.Icc 1 M_nat,
          Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) =
        ∑ _p ∈ P_diag, M ^ 2 :=
      Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg M)
  have hoff_eq : ∑ p ∈ P_off,
      (if p.1 = p.2 then M ^ 2 else M + 2 * ∑ h ∈ Finset.Icc 1 M_nat,
        Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) =
      (P_off.card : ℝ) * M + 2 * ∑ p ∈ P_off, ∑ h ∈ Finset.Icc 1 M_nat,
        Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q)) := by
    have hcongr : ∑ p ∈ P_off,
        (if p.1 = p.2 then M ^ 2 else M + 2 * ∑ h ∈ Finset.Icc 1 M_nat,
          Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) =
        ∑ p ∈ P_off, (M + 2 * ∑ h ∈ Finset.Icc 1 M_nat,
          Real.expSumCap M (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) :=
      Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hP_off_card : (P_off.card : ℝ) ≤ (K₀ : ℝ) ^ 2 := by
    have hsub : P_off.card ≤ K₀ ^ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by simp [P, Finset.card_product, sq])
    exact_mod_cast hsub
  obtain ⟨q', a', hq'_pos, hq'_le_q, hq_le_2q', hcop_a2, hfrac⟩ :=
    exists_rat_mul_reduced 2 q a (by decide) hq hcop
  have hfrac' : (2 : ℝ) * ((a : ℝ) / q) = (a' : ℝ) / q' := by simpa using hfrac
  set J₀ : ℕ := K₀ ^ 2 * M_nat
  set J : ℕ := 2 * J₀
  have hJ₀_pos : 1 ≤ J₀ := Nat.mul_pos (pow_pos hK₀ 2) hM_pos
  have hfib := sum_offDiag_expSumCap_le K₀ M_nat hM_nn hfrac'
  have hdisp := sum_Icc_card_divisors_sq_mul_expSumCap_le hJ₀_pos hM_nn hq'_pos hcop_a2
  have hJ₀_le_J : (J₀ : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr (by dsimp [J]; omega)
  have hq'_le_qR : (q' : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq'_le_q
  have hq_le_2q'R : (q : ℝ) ≤ 2 * (q' : ℝ) := by exact_mod_cast hq_le_2q'
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq'_posR : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
  have hlogJ₀_nn : 0 ≤ 1 + Real.log (J₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hJ₀_pos))
  have hlogJ₀ : 1 + Real.log (J₀ : ℝ) ≤ 1 + Real.log (J : ℝ) :=
    add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hJ₀_pos) hJ₀_le_J) 1
  have hsqrt1 : Real.sqrt ((J₀ : ℝ) * (1 + Real.log J₀) ^ 15) ≤
      Real.sqrt ((J : ℝ) * (1 + Real.log J) ^ 15) :=
    Real.sqrt_le_sqrt (mul_le_mul hJ₀_le_J (pow_le_pow_left₀ hlogJ₀_nn hlogJ₀ 15)
      (by positivity) (by positivity))
  have hfac1 : 3 * (J₀ : ℝ) / (q' : ℝ) + 1 ≤ 3 * (J : ℝ) / (q : ℝ) + 1 := by
    have hdiv : 3 * (J₀ : ℝ) / (q' : ℝ) ≤ 3 * (J : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ hq'_posR hq_posR]
      have hJ₀J : (J : ℝ) = 2 * (J₀ : ℝ) := by dsimp [J]; push_cast; ring
      nlinarith [show (0 : ℝ) ≤ (J₀ : ℝ) from Nat.cast_nonneg J₀]
    linarith
  have hlogq'_nn : 0 ≤ 1 + Real.log (q' : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq'_pos))
  have hfac2 : 2 * M + 4 * (q' : ℝ) * (1 + Real.log q') ≤
      2 * M + 4 * (q : ℝ) * (1 + Real.log q) := by
    have hmul : (q' : ℝ) * (1 + Real.log q') ≤ (q : ℝ) * (1 + Real.log q) :=
      mul_le_mul hq'_le_qR (add_le_add_right (Real.log_le_log hq'_posR hq'_le_qR) 1)
        hlogq'_nn hq_posR.le
    linarith
  have hsqrt2 :
      Real.sqrt (M * ((3 * (J₀ : ℝ) / q' + 1) * (2 * M + 4 * (q' : ℝ) * (1 + Real.log q')))) ≤
      Real.sqrt (M * ((3 * (J : ℝ) / q + 1) * (2 * M + 4 * (q : ℝ) * (1 + Real.log q)))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) hM_nn)
  have hJR_eq : (J : ℝ) = 2 * (K₀ : ℝ) ^ 2 * M_nat := by dsimp [J, J₀]; push_cast; ring
  rw [hsplit, Finset.sum_union hdisj, hoff_eq, ← hJR_eq]
  have hmul := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hPM : (P_off.card : ℝ) * M ≤ (K₀ : ℝ) ^ 2 * M :=
    mul_le_mul_of_nonneg_right hP_off_card hM_nn
  linarith [hfib, hdisp, hmul]

/-- Elementary rational bounds $1/2 < \log 2 < 1$. -/
theorem half_lt_log_two_and_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hlt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by positivity)).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  rw [Real.exp_neg] at hexp_neg
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp_neg (mul_pos (two_pos : (0 : ℝ) < 2) hpos)
    have hcan : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      field_simp [hpos.ne']
    linarith
  exact ⟨(Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_half, hlt1⟩

/-- Second-moment bound for the Type II Vaughan weight `vaughanWeightB` on a dyadic block
$(M, M'] \subseteq [1, 2M]$. -/
theorem sum_Ioc_vaughanWeightB_sq_le {V M M' N : ℝ}
    (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N) (hM' : M' ≤ 2 * M) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤
      16 * M * (1 + Real.log N) ^ 3 := by
  have hM_fl : 1 ≤ ⌊M⌋₊ := Nat.floor_pos.mpr hM1
  have hsub : Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨le_trans hM_fl hm.1.le, hm.2.trans (Nat.floor_mono hM')⟩
  have h2M1 : 1 ≤ 2 * M := by linarith
  have hlog2M : 1 + Real.log (2 * M) ≤ 2 * (1 + Real.log N) := by
    have h1 : Real.log (2 * M) ≤ Real.log 2 + Real.log N :=
      (Real.log_le_log (by positivity) (by linarith)).trans_eq
        (Real.log_mul two_ne_zero (by positivity))
    linarith [half_lt_log_two_and_lt_one.2, Real.log_nonneg (by linarith : 1 ≤ N)]
  calc ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ 2) :=
        (Finset.sum_le_sum fun m _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (ArithmeticFunction.abs_vaughanWeightB_le_card_divisors V m) 2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
    _ ≤ (2 * M) * (1 + Real.log (2 * M)) ^ 3 := ArithmeticFunction.sum_Icc_card_divisors_sq_le h2M1
    _ ≤ (2 * M) * (2 * (1 + Real.log N)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (add_nonneg zero_le_one (Real.log_nonneg h2M1)) hlog2M 3) (by positivity)
    _ = 16 * M * (1 + Real.log N) ^ 3 := by ring

private lemma sum_Ioc_norm_sq_inner_quad_rew {N U M M' α β : ℝ}
    (hU1 : 1 ≤ U) (hM1 : 1 ≤ M) (hN : 0 ≤ N) :
    let I_m := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
    let J_r := Finset.Ioc ⌊U⌋₊ ⌊N / M⌋₊
    ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
        (ArithmeticFunction.vonMangoldt r : ℂ) *
          stdExp (((m * r : ℕ) : ℝ) ^ 2 * α + ((m * r : ℕ) : ℝ) * β)‖ ^ 2 =
      ∑ p ∈ J_r ×ˢ J_r, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (p.1 : ℝ)⌋₊ ⌊N / (p.2 : ℝ)⌋₊)),
          stdExp ((m : ℝ) ^ 2 * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) +
            (m : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))).re := by
  intro I_m J_r
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hU_fl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU1
  have hM_fl : 1 ≤ ⌊M⌋₊ := Nat.floor_pos.mpr hM1
  have hfilt_eq : ∀ m ∈ I_m,
      ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) *
          stdExp (((m * r : ℕ) : ℝ) ^ 2 * α + ((m * r : ℕ) : ℝ) * β) =
        ∑ r ∈ J_r, if m ≤ ⌊N / (r : ℝ)⌋₊ then (ArithmeticFunction.vonMangoldt r : ℂ) *
          stdExp (((m * r : ℕ) : ℝ) ^ 2 * α + ((m * r : ℕ) : ℝ) * β) else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext r; simp only [J_r, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro ⟨hrU, hrm⟩
        have hr_pos : 0 < r := lt_of_lt_of_le hU_fl hrU.le
        have hm_pos : 0 < m := lt_of_lt_of_le hM_fl (Finset.mem_Ioc.mp hm).1.le
        have hmrN : (m : ℝ) * (r : ℝ) ≤ N := (le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mp
          ((Nat.cast_le.mpr hrm).trans (Nat.floor_le (div_nonneg hN (Nat.cast_nonneg m))))
        have hm_ge_M : M ≤ (m : ℝ) :=
          (Nat.lt_floor_add_one M).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp hm).1)
        exact ⟨⟨hrU, Nat.le_floor ((le_div_iff₀ hM_pos).mpr
          ((mul_le_mul_of_nonneg_left hm_ge_M (Nat.cast_nonneg r)).trans (by linarith)))⟩,
          Nat.le_floor ((le_div_iff₀ (Nat.cast_pos.mpr hr_pos)).mpr hmrN)⟩
      · intro ⟨⟨hrU, _⟩, hmNr⟩
        have hr_pos : 0 < r := lt_of_lt_of_le hU_fl hrU.le
        have hm_pos : 0 < m := lt_of_lt_of_le hM_fl (Finset.mem_Ioc.mp hm).1.le
        have hmrN : (m : ℝ) * (r : ℝ) ≤ N := (le_div_iff₀ (Nat.cast_pos.mpr hr_pos)).mp
          ((Nat.cast_le.mpr hmNr).trans (Nat.floor_le (div_nonneg hN (Nat.cast_nonneg r))))
        exact ⟨hrU, Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mpr hmrN)⟩)
      fun _ _ ↦ rfl
  have hsq_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hterm : ∀ m ∈ I_m,
      ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) *
          stdExp (((m * r : ℕ) : ℝ) ^ 2 * α + ((m * r : ℕ) : ℝ) * β)‖ ^ 2 =
        ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r,
          if m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊ then
            ArithmeticFunction.vonMangoldt r₁ * ArithmeticFunction.vonMangoldt r₂ *
              (stdExp ((m : ℝ) ^ 2 * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) * α) +
                (m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * β))).re else 0 := by
    intro m hm
    rw [hfilt_eq m hm, hsq_re, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    by_cases h1 : m ≤ ⌊N / (r₁ : ℝ)⌋₊ <;> by_cases h2 : m ≤ ⌊N / (r₂ : ℝ)⌋₊
    · have hconj : star (ArithmeticFunction.vonMangoldt r₂ : ℂ) =
          (ArithmeticFunction.vonMangoldt r₂ : ℂ) := Complex.conj_ofReal _
      simp only [h1, h2, and_self, ↓reduceIte, star_mul', hconj, star_stdExp]
      have hexp :
          ((ArithmeticFunction.vonMangoldt r₁ : ℂ) *
              stdExp (((m * r₁ : ℕ) : ℝ) ^ 2 * α + ((m * r₁ : ℕ) : ℝ) * β)) *
            ((ArithmeticFunction.vonMangoldt r₂ : ℂ) *
              stdExp (-(((m * r₂ : ℕ) : ℝ) ^ 2 * α + ((m * r₂ : ℕ) : ℝ) * β))) =
          ((ArithmeticFunction.vonMangoldt r₁ * ArithmeticFunction.vonMangoldt r₂ : ℝ) : ℂ) *
            stdExp ((m : ℝ) ^ 2 * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) * α) +
              (m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * β)) := by
        have hl : ∀ a b c d : ℂ, (a * c) * (b * d) = (a * b) * (c * d) := fun _ _ _ _ ↦ by ring
        rw [hl, ← stdExp_add]
        congr 1
        · push_cast; ring
        · congr 1; push_cast; ring
      rw [hexp, Complex.re_ofReal_mul]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hcomm : ∀ r₁ ∈ J_r,
      ∑ m ∈ I_m, ∑ r₂ ∈ J_r, (if m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊ then
          ArithmeticFunction.vonMangoldt r₁ * ArithmeticFunction.vonMangoldt r₂ *
            (stdExp ((m : ℝ) ^ 2 * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) * α) +
              (m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * β))).re else 0) =
        ∑ r₂ ∈ J_r, ArithmeticFunction.vonMangoldt r₁ * ArithmeticFunction.vonMangoldt r₂ *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
            stdExp ((m : ℝ) ^ 2 * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) * α) +
              (m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * β))).re := by
    intro r₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt_m : I_m.filter (fun m : ℕ ↦ m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊) =
        Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)) := by
      ext m; simp only [I_m, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; tauto
    rw [hfilt_m, ← Finset.mul_sum, ← Complex.re_sum]
  rw [Finset.sum_congr rfl hcomm, ← Finset.sum_product']

/-- **Dyadic Bilinear Inner-Square Reduction**: expanding the inner quadratic sum over
$r_1, r_2 \in (U, N/M]$, applying Cauchy–Schwarz against $\Lambda(r_1)\Lambda(r_2)$, and applying
1-step Weyl differencing in $m \in (M, M']$ bounds the mean square over $m$ by the $\ell^2$ norm
of $\Lambda$ times the square root of the off-diagonal `Real.expSumCap` pair sum. -/
theorem sum_Ioc_norm_sq_inner_quad_le {N U M M' β : ℝ} {q : ℕ} {a : ℤ}
    (hU1 : 1 ≤ U) (hM1 : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN : 0 ≤ N)
    (h2M_le : (⌊2 * M⌋₊ : ℝ) ≤ 2 * M) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
          (ArithmeticFunction.vonMangoldt r : ℂ) *
            stdExp (((m * r : ℕ) : ℝ) ^ 2 * ((a : ℝ) / q) + ((m * r : ℕ) : ℝ) * β)‖ ^ 2 ≤
      (∑ r ∈ Finset.Icc 1 ⌊N / M⌋₊, (ArithmeticFunction.vonMangoldt r) ^ 2) *
        Real.sqrt (∑ p ∈ Finset.Icc 1 ⌊N / M⌋₊ ×ˢ Finset.Icc 1 ⌊N / M⌋₊,
          (if p.1 = p.2 then (2 * M) ^ 2
           else 2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊2 * M⌋₊, Real.expSumCap (2 * M)
             (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q)))) := by
  set K₀ : ℕ := ⌊N / M⌋₊
  set J_r := Finset.Ioc ⌊U⌋₊ K₀
  set α : ℝ := (a : ℝ) / q
  have hU_fl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU1
  have hJ_sub : J_r ⊆ Finset.Icc 1 K₀ := fun r hr ↦
    Finset.mem_Icc.mpr ⟨le_trans hU_fl (Finset.mem_Ioc.mp hr).1.le, (Finset.mem_Ioc.mp hr).2⟩
  rw [sum_Ioc_norm_sq_inner_quad_rew hU1 hM1 hN]
  set P := Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀
  have hP_sub : J_r ×ˢ J_r ⊆ P := Finset.product_subset_product hJ_sub hJ_sub
  set g : ℕ × ℕ → ℝ := fun p ↦ if p.1 = p.2 then (2 * M) ^ 2
    else 2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊2 * M⌋₊, Real.expSumCap (2 * M)
      (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * α)
  have h2M_nn : 0 ≤ 2 * M := by positivity
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦ by
    dsimp [g]; split_ifs
    · positivity
    · exact add_nonneg h2M_nn (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦
        Real.expSumCap_nonneg h2M_nn _))
  have hinner_sq : ∀ p ∈ P,
      ((∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (p.1 : ℝ)⌋₊ ⌊N / (p.2 : ℝ)⌋₊)),
          stdExp ((m : ℝ) ^ 2 * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) +
            (m : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))).re) ^ 2 ≤ g p := by
    intro p _
    set B : ℕ := min ⌊M'⌋₊ (min ⌊N / (p.1 : ℝ)⌋₊ ⌊N / (p.2 : ℝ)⌋₊)
    set S_p := ∑ m ∈ Finset.Ioc ⌊M⌋₊ B,
      stdExp ((m : ℝ) ^ 2 * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) +
        (m : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))
    have hre_sq : (S_p.re) ^ 2 ≤ ‖S_p‖ ^ 2 := by
      rw [← sq_abs S_p.re]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm S_p) 2
    have hB_le : B - ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := by
      have hB1 : B ≤ ⌊2 * M⌋₊ := (min_le_left _ _).trans (Nat.floor_mono hM'); omega
    have hB_real : ((B - ⌊M⌋₊ : ℕ) : ℝ) ≤ 2 * M := (Nat.cast_le.mpr hB_le).trans h2M_le
    dsimp [g]; split_ifs
    · have htriv : ‖S_p‖ ≤ 2 * M :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_stdExp _).le)).trans
          (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]; exact hB_real)
      exact hre_sq.trans (pow_le_pow_left₀ (norm_nonneg _) htriv 2)
    · have hweyl := norm_sum_Ioc_quad_stdExp_sq_le ⌊M⌋₊ B
        (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) (((p.1 : ℝ) - (p.2 : ℝ)) * β)
      have hcap_sub :
          ∑ h ∈ Finset.Icc 1 (B - ⌊M⌋₊), Real.expSumCap ((B - ⌊M⌋₊ : ℕ) : ℝ)
            (2 * (h : ℝ) * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α)) ≤
          ∑ h ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            Real.expSumCap (2 * M) (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * α) :=
        (Finset.sum_le_sum fun h _ ↦ by
          rw [show 2 * (h : ℝ) * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) =
            2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * α by ring]
          exact Real.expSumCap_mono_left hB_real _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hB_le)
            fun _ _ _ ↦ Real.expSumCap_nonneg h2M_nn _)
      exact hre_sq.trans (hweyl.trans (by linarith))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (J_r ×ˢ J_r)
    (fun p ↦ ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2)
    (fun p ↦ (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (p.1 : ℝ)⌋₊ ⌊N / (p.2 : ℝ)⌋₊)),
      stdExp ((m : ℝ) ^ 2 * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) +
        (m : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))).re)
  have hP_prod : ∑ p ∈ J_r ×ˢ J_r,
      (ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) ^ 2 ≤
      (∑ r ∈ Finset.Icc 1 K₀, (ArithmeticFunction.vonMangoldt r) ^ 2) ^ 2 := by
    calc _ ≤ ∑ p ∈ P,
            (ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ r₁ ∈ Finset.Icc 1 K₀, ∑ r₂ ∈ Finset.Icc 1 K₀,
            (ArithmeticFunction.vonMangoldt r₁ * ArithmeticFunction.vonMangoldt r₂) ^ 2 := by
          dsimp [P]; exact Finset.sum_product _ _ _
      _ = (∑ r ∈ Finset.Icc 1 K₀, (ArithmeticFunction.vonMangoldt r) ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r₁ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  have hg_sum : ∑ p ∈ J_r ×ˢ J_r,
      ((∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (p.1 : ℝ)⌋₊ ⌊N / (p.2 : ℝ)⌋₊)),
        stdExp ((m : ℝ) ^ 2 * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) +
          (m : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))).re) ^ 2 ≤ ∑ p ∈ P, g p :=
    (Finset.sum_le_sum fun p hp ↦ hinner_sq p (hP_sub hp)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun p _ _ ↦ hg_nn p)
  have hsq_le :
      (∑ p ∈ J_r ×ˢ J_r, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (p.1 : ℝ)⌋₊ ⌊N / (p.2 : ℝ)⌋₊)),
            stdExp ((m : ℝ) ^ 2 * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * α) +
              (m : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))).re) ^ 2 ≤
      ((∑ r ∈ Finset.Icc 1 K₀, (ArithmeticFunction.vonMangoldt r) ^ 2) *
        Real.sqrt (∑ p ∈ P, g p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun p _ ↦ hg_nn p)]
    exact hcs.trans (mul_le_mul hP_prod hg_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _))
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.sqrt_nonneg _)) hsq_le

/-- **Dyadic Pair Dispersion Cap**: quantitative logarithmic-saving bound on the off-diagonal
`Real.expSumCap` sum across $p \in [1, K_0]^2$ for $L^K \le \min(M, 2 K_0)$ and
$L^{8K + 2m + 8} \le q \le N^2 / L^{8K + 2m + 8}$. -/
theorem dyadic_pair_cap_bound {N M L : ℝ} {K m K₀ M_nat q : ℕ} {a : ℤ}
    (hN_pos : 0 < N) (hL4 : 4 ≤ L) (hq_pos : (0 : ℝ) < q) (hM_lo : L ^ K ≤ M)
    (hK₀_pos : 1 ≤ K₀) (hMnat_pos : 1 ≤ M_nat) (hK₀_le : (K₀ : ℝ) ≤ N / M)
    (hN_le_2K₀M : N ≤ 2 * (K₀ : ℝ) * M) (hK₀_ge : L ^ K ≤ 2 * (K₀ : ℝ))
    (hMnat_le : (M_nat : ℝ) ≤ 2 * M) (hq_lo : L ^ (8 * K + 2 * m + 8) ≤ (q : ℝ))
    (hq_hi : (q : ℝ) * L ^ (8 * K + 2 * m + 8) ≤ N ^ 2) (hL_eq : L = Real.log N)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) :
    ∑ p ∈ Finset.Icc 1 K₀ ×ˢ Finset.Icc 1 K₀,
        (if p.1 = p.2 then (2 * M) ^ 2
         else 2 * M + 2 * ∑ h ∈ Finset.Icc 1 M_nat, Real.expSumCap (2 * M)
           (2 * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (h : ℝ) * ((a : ℝ) / q))) ≤
      200000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
  have hpair_cap := sum_Icc_pair_expSumCap_mul_le K₀ M_nat hMnat_le hK₀_pos hMnat_pos hq1 hcop
  set J : ℝ := 2 * (K₀ : ℝ) ^ 2 * M_nat
  have hJ_le : J ≤ 4 * (K₀ : ℝ) ^ 2 * M := by
    dsimp [J]; have : 0 ≤ (K₀ : ℝ) ^ 2 := sq_nonneg _; nlinarith
  have hK₀M_le : (K₀ : ℝ) * M ≤ N :=
    (mul_le_mul_of_nonneg_right hK₀_le hM_pos.le).trans_eq (div_mul_cancel₀ N hM_pos.ne')
  have hJ_le_4N2 : J ≤ 4 * N ^ 2 := by
    have hM1 : 1 ≤ M := (one_le_pow₀ (by linarith)).trans hM_lo
    calc J ≤ 4 * ((K₀ : ℝ) * M) * (K₀ : ℝ) := by
          have : 0 ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀; nlinarith [hJ_le]
      _ ≤ 4 * N * (N / M) := by gcongr
      _ ≤ 4 * N * N := by gcongr; exact div_le_self hN_pos.le hM1
      _ = 4 * N ^ 2 := by ring
  have hJ_ge1 : 1 ≤ J := by
    dsimp [J]; nlinarith [show (1 : ℝ) ≤ K₀ from Nat.one_le_cast.mpr hK₀_pos,
      show (1 : ℝ) ≤ M_nat from Nat.one_le_cast.mpr hMnat_pos]
  have hlogJ : 1 + Real.log J ≤ 3 * L := by
    have h1 : Real.log J ≤ Real.log (4 * N ^ 2) := Real.log_le_log (by positivity) hJ_le_4N2
    have h2 : Real.log (4 * N ^ 2) = 2 * Real.log 2 + 2 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hL_eq,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [half_lt_log_two_and_lt_one.2]
  have hlogq : 1 + Real.log (q : ℝ) ≤ 3 * L := by
    have hqN2 : (q : ℝ) ≤ N ^ 2 := by
      have : 1 ≤ L ^ (8 * K + 2 * m + 8) := one_le_pow₀ (by linarith)
      nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
    have h1 : Real.log (q : ℝ) ≤ Real.log (N ^ 2) := Real.log_le_log hq_pos hqN2
    rw [Real.log_pow] at h1; push_cast at h1; rw [← hL_eq] at h1; linarith
  have hq_le_KM : (q : ℝ) ≤ 4 * (K₀ : ℝ) ^ 2 * M ^ 2 / L ^ (8 * K + 2 * m + 8) :=
    (le_div_iff₀ (by positivity)).mpr (hq_hi.trans
      ((pow_le_pow_left₀ hN_pos.le hN_le_2K₀M 2).trans_eq (by ring)))
  have hprod_in : (2 * M) * ((3 * J / q + 1) * (2 * (2 * M) + 4 * (q : ℝ) * (1 + Real.log q))) ≤
      5000 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by
    have h3J : 3 * J / q ≤ 12 * (K₀ : ℝ) ^ 2 * M / q :=
      div_le_div_of_nonneg_right (by linarith [hJ_le]) hq_pos.le
    have h4q : 4 * (q : ℝ) * (1 + Real.log q) ≤ 12 * (q : ℝ) * L := by
      calc 4 * (q : ℝ) * (1 + Real.log q) ≤ 4 * (q : ℝ) * (3 * L) := by gcongr
        _ = 12 * (q : ℝ) * L := by ring
    have hexp : (2 * M) * ((12 * (K₀ : ℝ) ^ 2 * M / q + 1) * (4 * M + 12 * (q : ℝ) * L)) =
        96 * (K₀ : ℝ) ^ 2 * M ^ 3 / q + 288 * (K₀ : ℝ) ^ 2 * M ^ 2 * L +
          8 * M ^ 2 + 24 * M * (q : ℝ) * L := by
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'; field_simp; ring
    have ha : 96 * (K₀ : ℝ) ^ 2 * M ^ 3 / q ≤ 96 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by
      have hqK : L ^ K ≤ (q : ℝ) :=
        (pow_le_pow_right₀ (by linarith) (by omega : K ≤ 8 * K + 2 * m + 8)).trans hq_lo
      have hdiv1 : 1 / (q : ℝ) ≤ L / L ^ K :=
        (one_div_le_one_div_of_le (by positivity) hqK).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      calc 96 * (K₀ : ℝ) ^ 2 * M ^ 3 / q = (96 * (K₀ : ℝ) ^ 2 * M ^ 3) * (1 / q) := by ring
        _ ≤ (96 * (K₀ : ℝ) ^ 2 * M ^ 3) * (L / L ^ K) :=
            mul_le_mul_of_nonneg_left hdiv1 (by positivity)
        _ = 96 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by ring
    have hb : 288 * (K₀ : ℝ) ^ 2 * M ^ 2 * L ≤ 288 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by
      rw [show 288 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) =
        (288 * (K₀ : ℝ) ^ 2 * M ^ 3 * L) / L ^ K by ring, le_div_iff₀ (by positivity)]
      calc 288 * (K₀ : ℝ) ^ 2 * M ^ 2 * L * L ^ K ≤ 288 * (K₀ : ℝ) ^ 2 * M ^ 2 * L * M := by gcongr
        _ = 288 * (K₀ : ℝ) ^ 2 * M ^ 3 * L := by ring
    have hc : 8 * M ^ 2 ≤ 32 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by
      rw [show 32 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) =
        (32 * (K₀ : ℝ) ^ 2 * M ^ 3 * L) / L ^ K by ring, le_div_iff₀ (by positivity)]
      have h1K : 1 ≤ (K₀ : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ K₀ from Nat.one_le_cast.mpr hK₀_pos]
      calc 8 * M ^ 2 * L ^ K ≤ 8 * M ^ 2 * M := by gcongr
        _ = 8 * 1 * M ^ 3 * 1 := by ring
        _ ≤ 8 * (K₀ : ℝ) ^ 2 * M ^ 3 * L := by gcongr; linarith
        _ ≤ 32 * (K₀ : ℝ) ^ 2 * M ^ 3 * L := by
            nlinarith [show 0 ≤ (K₀ : ℝ) ^ 2 * M ^ 3 * L by positivity]
    have hd : 24 * M * (q : ℝ) * L ≤ 96 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by
      have hq' : (q : ℝ) ≤ 4 * (K₀ : ℝ) ^ 2 * M ^ 2 / L ^ K := hq_le_KM.trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega)))
      calc 24 * M * (q : ℝ) * L ≤ 24 * M * (4 * (K₀ : ℝ) ^ 2 * M ^ 2 / L ^ K) * L := by gcongr
        _ = 96 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K) := by ring
    have hmul_eq : (2 * M) * ((3 * J / q + 1) * (2 * (2 * M) + 4 * (q : ℝ) * (1 + Real.log q))) ≤
        (2 * M) * ((12 * (K₀ : ℝ) ^ 2 * M / q + 1) * (4 * M + 12 * (q : ℝ) * L)) := by
      rw [show 2 * (2 * M) = 4 * M by ring]; gcongr
    rw [hexp] at hmul_eq
    set X := (K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K
    have hX : 0 ≤ X := by positivity
    linarith
  have hsqrt_pair :
      4 * Real.sqrt (J * (1 + Real.log J) ^ 15) *
        Real.sqrt ((2 * M) * ((3 * J / q + 1) * (2 * (2 * M) + 4 * (q : ℝ) * (1 + Real.log q)))) ≤
      100000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2)) := by
    have hlogJ_nn : 0 ≤ 1 + Real.log J := add_nonneg zero_le_one (Real.log_nonneg hJ_ge1)
    have hA : J * (1 + Real.log J) ^ 15 ≤ 4 * (K₀ : ℝ) ^ 2 * M * (3 * L) ^ 15 :=
      mul_le_mul hJ_le (pow_le_pow_left₀ hlogJ_nn hlogJ 15) (by positivity) (by positivity)
    have hLK_half : (L ^ (K / 2)) ^ 2 ≤ L ^ K := by
      rw [← pow_mul, mul_comm (K / 2) 2]; exact pow_le_pow_right₀ (by linarith) (by omega)
    have hAB : (J * (1 + Real.log J) ^ 15) *
        ((2 * M) * ((3 * J / q + 1) * (2 * (2 * M) + 4 * (q : ℝ) * (1 + Real.log q)))) ≤
        (25000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2))) ^ 2 := by
      calc _ ≤ (4 * (K₀ : ℝ) ^ 2 * M * (3 * L) ^ 15) *
              (5000 * ((K₀ : ℝ) ^ 2 * M ^ 3 * L / L ^ K)) :=
            mul_le_mul hA hprod_in (by positivity) (by positivity)
        _ = (20000 * 3 ^ 15) * (K₀ : ℝ) ^ 4 * M ^ 4 * L ^ 16 / L ^ K := by ring
        _ ≤ (20000 * 3 ^ 15) * (K₀ : ℝ) ^ 4 * M ^ 4 * L ^ 16 / (L ^ (K / 2)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hLK_half
        _ ≤ (25000000000 ^ 2) * (K₀ : ℝ) ^ 4 * M ^ 4 * L ^ 16 / (L ^ (K / 2)) ^ 2 := by
            gcongr; norm_num
        _ = (25000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2))) ^ 2 := by ring
    have hmul_sq : Real.sqrt (J * (1 + Real.log J) ^ 15) *
        Real.sqrt ((2 * M) * ((3 * J / q + 1) * (2 * (2 * M) + 4 * (q : ℝ) * (1 + Real.log q)))) ≤
        25000000000 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hAB⟩
    linarith
  have hfirst2 : (K₀ : ℝ) * (2 * M) ^ 2 + (K₀ : ℝ) ^ 2 * (2 * M) ≤
      10 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2)) := by
    have hLK_half : L ^ (K / 2) ≤ L ^ K := pow_le_pow_right₀ (by linarith) (Nat.div_le_self K 2)
    have ht1 : (K₀ : ℝ) * (2 * M) ^ 2 ≤ 8 * ((K₀ : ℝ) ^ 2 * M ^ 2 / L ^ (K / 2)) := by
      rw [show 8 * ((K₀ : ℝ) ^ 2 * M ^ 2 / L ^ (K / 2)) = (8 * (K₀ : ℝ) ^ 2 * M ^ 2) / L ^ (K / 2)
        by ring, le_div_iff₀ (by positivity)]
      calc (K₀ : ℝ) * (2 * M) ^ 2 * L ^ (K / 2) ≤ (K₀ : ℝ) * (2 * M) ^ 2 * L ^ K := by gcongr
        _ ≤ (K₀ : ℝ) * (2 * M) ^ 2 * (2 * (K₀ : ℝ)) := by gcongr
        _ = 8 * (K₀ : ℝ) ^ 2 * M ^ 2 := by ring
    have ht2 : (K₀ : ℝ) ^ 2 * (2 * M) ≤ 2 * ((K₀ : ℝ) ^ 2 * M ^ 2 / L ^ (K / 2)) := by
      rw [show 2 * ((K₀ : ℝ) ^ 2 * M ^ 2 / L ^ (K / 2)) = (2 * (K₀ : ℝ) ^ 2 * M ^ 2) / L ^ (K / 2)
        by ring, le_div_iff₀ (by positivity)]
      calc (K₀ : ℝ) ^ 2 * (2 * M) * L ^ (K / 2) ≤ (K₀ : ℝ) ^ 2 * (2 * M) * L ^ K := by gcongr
        _ ≤ (K₀ : ℝ) ^ 2 * (2 * M) * M := by gcongr
        _ = 2 * (K₀ : ℝ) ^ 2 * M ^ 2 := by ring
    have h1L8 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ (by linarith)
    have hnum : (K₀ : ℝ) ^ 2 * M ^ 2 ≤ (K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 :=
      le_mul_of_one_le_right (by positivity) h1L8
    calc (K₀ : ℝ) * (2 * M) ^ 2 + (K₀ : ℝ) ^ 2 * (2 * M)
        ≤ 10 * ((K₀ : ℝ) ^ 2 * M ^ 2 / L ^ (K / 2)) := by linarith
      _ ≤ 10 * ((K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity)) (by norm_num)
  have hnn : 0 ≤ (K₀ : ℝ) ^ 2 * M ^ 2 * L ^ 8 / L ^ (K / 2) := by positivity
  change _ ≤ (K₀ : ℝ) * (2 * M) ^ 2 + (K₀ : ℝ) ^ 2 * (2 * M) +
    4 * Real.sqrt (J * (1 + Real.log J) ^ 15) *
      Real.sqrt ((2 * M) * ((3 * J / q + 1) * (2 * (2 * M) + 4 * (q : ℝ) * (1 + Real.log q))))
    at hpair_cap
  linarith [hpair_cap, hfirst2, hsqrt_pair]

end CircleMethod
