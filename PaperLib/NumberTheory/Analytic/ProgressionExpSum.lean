module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.VaughanIdentity

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Exponential Sums Along Arithmetic Progressions and Type I Vaughan Bounds

This module formalizes arithmetic-progression prime exponential sums, scaled rational-approximation
transfer, congruence-restricted geometric and logarithmic exponential-sum caps, and generic Type I
Vaughan bounds along arithmetic progressions, proved entirely under standard Lean axioms.

## Main declarations

- `CircleMethod.primeAPExpSum`: arithmetic-progression prime exponential sum
  $\sum_{1 \le n \le x,\, n \equiv c \pmod d} \Lambda(n)\,e(n\theta)$.
- `CircleMethod.primeAPExpSum_def`, `CircleMethod.primeAPExpSum_of_lt_one`,
  `CircleMethod.primeAPExpSum_zero_freq`, `CircleMethod.primeAPExpSum_periodic`,
  `CircleMethod.continuous_primeAPExpSum`, `CircleMethod.norm_primeAPExpSum_triv`,
  `CircleMethod.norm_primeAPExpSum_triv_div`: basic properties and trivial bounds.
- `CircleMethod.sum_Icc_zero_vonMangoldt_ap_mul_stdExp_eq`,
  `CircleMethod.norm_sum_Icc_vonMangoldt_ap_sub_le`: shift identities along $d m + c$.
- `CircleMethod.exists_coprime_rat_approx_mul_of_sq`: scaled Dirichlet approximation transfer.
- `CircleMethod.norm_sum_Ioc_modEq_linear_stdExp_le`,
  `CircleMethod.norm_sum_Ioc_mul_modEq_stdExp_le`, `CircleMethod.norm_sum_Ioc_modEq_stdExp_le`,
  `CircleMethod.norm_sum_Icc_modEq_log_mul_stdExp_le`: congruence-restricted exponential-sum caps.
- `CircleMethod.norm_vaughanSumTypeIOne_ap_le`, `CircleMethod.norm_vaughanSumTypeITwo_ap_le`:
  generic Type I Vaughan bounds in arithmetic progressions.
-/

public section

namespace CircleMethod

/-! ### 1. Arithmetic-progression prime exponential sum and shift identities -/

/-- Prime exponential sum $\sum_{1 \le n \le x,\, n \equiv c \pmod d} \Lambda(n)\,e(n\theta)$
restricted to the congruence class $c \pmod d$. -/
noncomputable def primeAPExpSum (x : ℝ) (d : ℕ) (c : ℤ) (θ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)]),
    (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ)

/-- Definitional equality for `CircleMethod.primeAPExpSum`. -/
theorem primeAPExpSum_def (x : ℝ) (d : ℕ) (c : ℤ) (θ : ℝ) :
    primeAPExpSum x d c θ =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)]),
        (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ) := by
  rfl

/-- When $x < 1$, the summation range of `CircleMethod.primeAPExpSum x d c θ` is empty and the
sum vanishes. -/
@[simp, grind =]
theorem primeAPExpSum_of_lt_one {x : ℝ} (hx : x < 1) (d : ℕ) (c : ℤ) (θ : ℝ) :
    primeAPExpSum x d c θ = 0 := by
  rw [primeAPExpSum_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- At frequency $\theta = 0$, `CircleMethod.primeAPExpSum x d c 0` reduces to the unweighted von
Mangoldt sum along $n \equiv c \pmod d$. -/
@[simp, grind =]
theorem primeAPExpSum_zero_freq (x : ℝ) (d : ℕ) (c : ℤ) :
    primeAPExpSum x d c 0 =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)]),
        (ArithmeticFunction.vonMangoldt n : ℂ) := by
  simp [primeAPExpSum_def]

/-- The arithmetic-progression prime exponential sum `CircleMethod.primeAPExpSum x d c` is
$1$-periodic in $\theta$. -/
theorem primeAPExpSum_periodic (x : ℝ) (d : ℕ) (c : ℤ) :
    Function.Periodic (primeAPExpSum x d c) 1 := fun θ ↦ by
  simp only [primeAPExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (θ + 1) = (n : ℝ) * θ + (n : ℤ) by push_cast; ring, stdExp_add_intCast]

/-- Continuity of `CircleMethod.primeAPExpSum x d c` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_primeAPExpSum (x : ℝ) (d : ℕ) (c : ℤ) :
    Continuous (primeAPExpSum x d c) := by
  rw [show primeAPExpSum x d c =
      fun θ ↦ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)]),
        (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ)
    from funext (primeAPExpSum_def x d c)]
  fun_prop

/-- Trivial upper bound $\bigl|S(x; d, c, \theta)\bigr| \le x \log x$ for all $x \ge 1$. -/
theorem norm_primeAPExpSum_triv {x : ℝ} (hx : 1 ≤ x) (d : ℕ) (c : ℤ) (θ : ℝ) :
    ‖primeAPExpSum x d c θ‖ ≤ x * Real.log x := by
  rw [primeAPExpSum_def]
  calc ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)]),
          (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ)‖
      ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)]),
          ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
        rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ x * Real.log x := ArithmeticFunction.sum_Icc_vonMangoldt_le hx

/-- Progression-density trivial bound $\bigl|S(x; d, c, \theta)\bigr| \le (x / d + 1)\,\log x$
for all $x \ge 1$ and $d \ge 1$. -/
theorem norm_primeAPExpSum_triv_div {x : ℝ} (hx : 1 ≤ x) {d : ℕ} (hd : 1 ≤ d)
    (c : ℤ) (θ : ℝ) :
    ‖primeAPExpSum x d c θ‖ ≤ (x / (d : ℝ) + 1) * Real.log x := by
  set S : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ c [ZMOD (d : ℤ)])
  have hinj : Set.InjOn (fun n : ℕ ↦ (n - 1) / d) S := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    dsimp only at heq
    have hmod : ((n₁ - 1 : ℕ) : ℤ) ≡ ((n₂ - 1 : ℕ) : ℤ) [ZMOD (d : ℤ)] := by
      rw [Nat.cast_sub hn₁.1.1, Nat.cast_sub hn₂.1.1]
      exact (hn₁.2.trans hn₂.2.symm).sub_right 1
    have hrem : (n₁ - 1) % d = (n₂ - 1) % d := Int.natCast_modEq_iff.mp hmod
    have hsub : n₁ - 1 = n₂ - 1 := by
      rw [← Nat.div_add_mod (n₁ - 1) d, ← Nat.div_add_mod (n₂ - 1) d, heq, hrem]
    omega
  have hcard : S.card ≤ ⌊x⌋₊ / d + 1 := by
    have himg : S.image (fun n : ℕ ↦ (n - 1) / d) ⊆ Finset.range (⌊x⌋₊ / d + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans_eq (Finset.card_range _)
  have hcardR : (S.card : ℝ) ≤ x / (d : ℝ) + 1 := by
    have hdiv : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / (d : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
      ((show ((⌊x⌋₊ / d : ℕ) : ℝ) * d ≤ ⌊x⌋₊ by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d).trans
        (Nat.floor_le (zero_le_one.trans hx)))
    linarith [show (S.card : ℝ) ≤ ((⌊x⌋₊ / d : ℕ) : ℝ) + 1 by exact_mod_cast hcard]
  rw [primeAPExpSum_def]
  calc ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ)‖
      ≤ ∑ _n ∈ S, Real.log x := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr hn.1.1)
            ((Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (zero_le_one.trans hx))))
    _ = (S.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x / (d : ℝ) + 1) * Real.log x := mul_le_mul_of_nonneg_right hcardR (Real.log_nonneg hx)

/-- Exact shift relation connecting $\sum_{0 \le m \le M} \Lambda(d m + c)\,e(m \theta)$ with
`CircleMethod.primeAPExpSum ((d * M + c : ℕ) : ℝ) d (c : ℤ) (θ / d)` for $0 \le c < d$. -/
theorem sum_Icc_zero_vonMangoldt_ap_mul_stdExp_eq {d c : ℕ} (hcd : c < d) (M : ℕ) (θ : ℝ) :
    ∑ m ∈ Finset.Icc 0 M, (ArithmeticFunction.vonMangoldt (d * m + c) : ℂ) *
        stdExp ((m : ℝ) * θ) =
      stdExp (-((c : ℝ) * (θ / d))) *
        primeAPExpSum ((d * M + c : ℕ) : ℝ) d (c : ℤ) (θ / d) := by
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le c) hcd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [primeAPExpSum_def, Nat.floor_natCast, Finset.mul_sum]
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have hIcc0 : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc0, Finset.sum_insert (by simp)]
    simp only [mul_zero, add_zero, ArithmeticFunction.map_zero, Complex.ofReal_zero,
      zero_mul, zero_add, Nat.cast_zero, neg_zero, stdExp_zero, one_mul]
    refine Finset.sum_nbij (fun m ↦ d * m) ?_ (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h)
      ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hd_pos hm.1, Nat.mul_le_mul_left d hm.2⟩,
        Int.modEq_zero_iff_dvd.mpr ⟨(m : ℤ), by push_cast; ring⟩⟩
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases Int.modEq_zero_iff_dvd.mp hn.2 with ⟨t, ht⟩
      have ht_pos : 0 < t := by
        have : (0 : ℤ) < n := by exact_mod_cast hn.1.1
        have : (0 : ℤ) < d := by exact_mod_cast hd_pos
        nlinarith
      have hmul : d * t.toNat = n := by zify; rw [Int.toNat_of_nonneg (by omega)]; exact ht.symm
      exact ⟨t.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨by omega, Nat.le_of_mul_le_mul_left (hmul.symm ▸ hn.1.2) hd_pos⟩), hmul⟩
    · intro m _; congr 1; push_cast
      rw [show (d : ℝ) * (m : ℝ) * (θ / (d : ℝ)) = (m : ℝ) * θ by field_simp [hd_ne]]
  · refine Finset.sum_nbij (fun m ↦ d * m + c) ?_
      (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos (by dsimp only at h; omega)) ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by nlinarith⟩, Int.modEq_iff_dvd.mpr ⟨-(m : ℤ), by push_cast; ring⟩⟩
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases Int.modEq_iff_dvd.mp hn.2.symm with ⟨t, ht⟩
      have ht_nn : 0 ≤ t := by
        have : (0 : ℤ) < n := by exact_mod_cast hn.1.1
        have : (c : ℤ) < d := by exact_mod_cast hcd
        have : (0 : ℤ) < d := by exact_mod_cast hd_pos
        nlinarith
      have hmul : d * t.toNat + c = n := by zify; rw [Int.toNat_of_nonneg ht_nn]; linarith
      exact ⟨t.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨Nat.zero_le _, Nat.le_of_mul_le_mul_left (by omega : d * t.toNat ≤ d * M) hd_pos⟩), hmul⟩
    · intro m _; rw [mul_left_comm]; congr 1; rw [← stdExp_add]; congr 1
      push_cast; field_simp [hd_ne]; ring

/-- Shifted arithmetic-progression prime sum over $1 \le m \le M$: for $0 \le c < d$ and $M \ge 0$,
$\sum_{1 \le m \le M} \Lambda(d m + c)\,e(m \theta)$ differs from
$e(-c \theta / d) S(d M + c; d, c, \theta / d)$ by at most $\log d$. -/
theorem norm_sum_Icc_vonMangoldt_ap_sub_le {d c : ℕ} (hcd : c < d) (M : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt (d * m + c) : ℂ) *
        stdExp ((m : ℝ) * θ) -
      stdExp (-((c : ℝ) * (θ / d))) *
        primeAPExpSum ((d * M + c : ℕ) : ℝ) d (c : ℤ) (θ / d)‖ ≤ Real.log d := by
  rw [← sum_Icc_zero_vonMangoldt_ap_mul_stdExp_eq hcd M θ]
  have hIcc0 : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc0, Finset.sum_insert (by simp)]
  simp only [mul_zero, zero_add, Nat.cast_zero, zero_mul, stdExp_zero, mul_one]
  rw [add_comm (ArithmeticFunction.vonMangoldt c : ℂ), sub_add_cancel_left, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg d
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hc_pos) (Nat.cast_le.mpr hcd.le))

/-! ### 2. Scaled rational approximation and congruence-restricted exponential sums -/

/-- Scaled rational approximation transfer: given a reduced approximation
$|\theta - a / q| \le q^{-2}$ with $q \ge 1$ and an integer multiplier $D \ge 1$, there exists a
reduced fraction $b / r$ with $q / (2 D) \le r \le 2 q$ and $|D \theta - b / r| \le r^{-2}$. -/
theorem exists_coprime_rat_approx_mul_of_sq {θ : ℝ} {a : ℤ} {q D : ℕ}
    (hq : 1 ≤ q) (hD : 1 ≤ D) (hcop : IsCoprime a (q : ℤ))
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∃ (b : ℤ) (r : ℕ), 1 ≤ r ∧ IsCoprime b (r : ℤ) ∧
      (q : ℝ) / (2 * (D : ℝ)) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * (q : ℝ) ∧
      |(D : ℝ) * θ - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 := by
  obtain ⟨u, hu_approx, hu_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le ((D : ℝ) * θ) (by omega : 0 < 2 * q)
  set b : ℤ := u.num; set r : ℕ := u.den
  have hr_pos : 1 ≤ r := u.pos
  have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hbr : IsCoprime b (r : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast r ▸ u.reduced)
  have hr_le : (r : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hu_den
  have happrox_2qr : |(D : ℝ) * θ - (b : ℝ) / r| ≤ 1 / (2 * (q : ℝ) * r) := by
    rw [show (b : ℝ) / r = (u : ℝ) by exact_mod_cast Rat.num_div_den u]
    refine hu_approx.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [show ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) by push_cast; ring]; nlinarith
  have happrox_sq : |(D : ℝ) * θ - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 :=
    happrox_2qr.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  refine ⟨b, r, hr_pos, hbr, ?_, hr_le, happrox_sq⟩
  set N : ℤ := (D : ℤ) * a * r - b * q
  by_cases hN : N = 0
  · have hmul_eq : (D : ℤ) * a * r = b * q := sub_eq_zero.mp hN
    have hq_dvd_Dr : (q : ℤ) ∣ ((D * r : ℕ) : ℤ) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨b, by push_cast; linarith⟩
    have hq_leR : (q : ℝ) ≤ (D : ℝ) * r := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hD hr_pos) (Int.ofNat_dvd.mp hq_dvd_Dr)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  · have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
    have hfrac : (D : ℝ) * ((a : ℝ) / q) - (b : ℝ) / r = (N : ℝ) / ((q : ℝ) * r) := by
      dsimp [N]; field_simp; push_cast; ring
    have hlb : 1 / ((q : ℝ) * r) ≤ |(D : ℝ) * ((a : ℝ) / q) - (b : ℝ) / r| := by
      rw [hfrac, abs_div, abs_of_pos (mul_pos hq_posR hr_posR)]
      exact div_le_div_of_nonneg_right hN_ge1 (mul_pos hq_posR hr_posR).le
    have htri : |(D : ℝ) * ((a : ℝ) / q) - (b : ℝ) / r| ≤
        (D : ℝ) / (q : ℝ) ^ 2 + 1 / (2 * (q : ℝ) * r) := by
      rw [show (D : ℝ) * ((a : ℝ) / q) - (b : ℝ) / r =
          -((D : ℝ) * (θ - (a : ℝ) / q)) + ((D : ℝ) * θ - (b : ℝ) / r) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ happrox_2qr)
      rw [abs_neg, abs_mul, abs_of_pos hD_posR]
      calc (D : ℝ) * |θ - (a : ℝ) / q|
          ≤ (D : ℝ) * (1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hθ hD_posR.le
        _ = (D : ℝ) / (q : ℝ) ^ 2 := by ring
    have hsub : 1 / (2 * (q : ℝ) * r) ≤ (D : ℝ) / (q : ℝ) ^ 2 := by
      have : 1 / ((q : ℝ) * r) - 1 / (2 * (q : ℝ) * r) = 1 / (2 * (q : ℝ) * r) := by
        field_simp; ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hsub
    rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma expSumCap_add_one_le {Y : ℝ} (β : ℝ) :
    Real.expSumCap (Y + 1) β ≤ 1 + Real.expSumCap Y β := by
  by_cases h : Real.distInt β = 0
  · simp [Real.expSumCap_of_distInt_eq_zero h, add_comm]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h)
    rw [Real.expSumCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos]
    rcases le_total Y (Real.distInt β)⁻¹ with hle | hle
    · rw [min_eq_left hle]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hle]; exact (min_le_right _ _).trans (by linarith)

/-- Geometric-progression bound along an arithmetic progression: for $A \le B$, $d \ge 1$,
any residue $k_0 \in \mathbb{Z}$, and any frequency $\beta \in \mathbb{R}$,
$\bigl|\sum_{A < k \le B,\, k \equiv k_0 \pmod d} e(k\beta)\bigr| \le
1 + \kappa((B - A) / d, d\beta)$. -/
theorem norm_sum_Ioc_modEq_linear_stdExp_le {A B d : ℕ} (hAB : A ≤ B) (hd : 1 ≤ d)
    (k₀ : ℤ) (β : ℝ) :
    ‖∑ k ∈ (Finset.Ioc A B).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (d : ℤ)]),
        stdExp ((k : ℝ) * β)‖ ≤
      1 + Real.expSumCap (((B - A : ℕ) : ℝ) / (d : ℝ)) ((d : ℝ) * β) := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set j₁ : ℤ := ((A : ℤ) - k₀) / (d : ℤ)
  set j₂ : ℤ := ((B : ℤ) - k₀) / (d : ℤ)
  have hj₁₂ : j₁ ≤ j₂ := Int.ediv_le_ediv hdZ (by omega)
  have hmodA := Int.mul_ediv_add_emod ((A : ℤ) - k₀) (d : ℤ)
  have hremA_nn : 0 ≤ ((A : ℤ) - k₀) % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
  have hremA_lt : ((A : ℤ) - k₀) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
  have hsum_eq :
      ∑ k ∈ (Finset.Ioc A B).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (d : ℤ)]),
          stdExp ((k : ℝ) * β) =
        stdExp ((k₀ : ℝ) * β) * ∑ j ∈ Finset.Ioc j₁ j₂, stdExp ((j : ℝ) * ((d : ℝ) * β)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k : ℕ ↦ ((k : ℤ) - k₀) / (d : ℤ))
      (fun j : ℤ ↦ (k₀ + j * (d : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      rcases hk.2.symm.dvd with ⟨j, hj⟩
      rw [Finset.mem_Ioc, hj, Int.mul_ediv_cancel_left j hdZ.ne']
      exact ⟨by nlinarith, (Int.le_ediv_iff_mul_le hdZ).mpr (by linarith)⟩
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      have hlo : (A : ℤ) < k₀ + j * (d : ℤ) := by nlinarith
      have hhi : k₀ + j * (d : ℤ) ≤ (B : ℤ) := by
        linarith [(Int.le_ediv_iff_mul_le hdZ).mp hj.2]
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; exact Int.modEq_iff_dvd.mpr ⟨-j, by ring⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      rcases hk.2.symm.dvd with ⟨j, hj⟩
      rw [hj, Int.mul_ediv_cancel_left j hdZ.ne', mul_comm j (d : ℤ)]; omega
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      rw [Int.toNat_of_nonneg (by nlinarith), add_sub_cancel_left, Int.mul_ediv_cancel j hdZ.ne']
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      rcases hk.2.symm.dvd with ⟨j, hj⟩
      rw [hj, Int.mul_ediv_cancel_left j hdZ.ne', ← stdExp_add]; congr 1
      have hkR : (k : ℝ) = (k₀ : ℝ) + (d : ℝ) * (j : ℝ) := by
        exact_mod_cast (show (k : ℤ) = k₀ + (d : ℤ) * j by linarith)
      rw [hkR]; ring
  have hlen : ((j₂ - j₁ : ℤ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (d : ℝ) + 1 := by
    have hmodB := Int.mul_ediv_add_emod ((B : ℤ) - k₀) (d : ℤ)
    have hremB_nn : 0 ≤ ((B : ℤ) - k₀) % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
    have hR : (d : ℝ) * ((j₂ - j₁ : ℤ) : ℝ) ≤ ((B - A : ℕ) : ℝ) + (d : ℝ) := by
      exact_mod_cast (show (d : ℤ) * (j₂ - j₁) ≤ ((B - A : ℕ) : ℤ) + (d : ℤ) by
        rw [Nat.cast_sub hAB]; dsimp only [j₁, j₂]; nlinarith)
    rw [show ((B - A : ℕ) : ℝ) / (d : ℝ) + 1 = (((B - A : ℕ) : ℝ) + (d : ℝ)) / (d : ℝ) by
      field_simp, le_div_iff₀ hdR]
    linarith
  rw [hsum_eq, norm_mul, norm_stdExp, one_mul]
  exact (norm_sum_Ioc_stdExp_le_expSumCap hj₁₂ ((d : ℝ) * β)).trans
    ((Real.expSumCap_mono_left hlen _).trans (expSumCap_add_one_le _))

/-- Congruence-restricted linear exponential-sum bound at an arbitrary frequency $\beta$:
for $A \le B$, $d \ge 1$, $\gcd(c, d) = 1$, and any multiplier $m \in \mathbb{N}$,
$\bigl|\sum_{A < k \le B,\, m k \equiv c \pmod d} e(k \beta)\bigr| \le
1 + \kappa((B - A) / d, d \beta)$. -/
theorem norm_sum_Ioc_mul_modEq_stdExp_le {A B d m : ℕ} (hAB : A ≤ B) (hd : 1 ≤ d)
    {c : ℤ} (hcd : IsCoprime c (d : ℤ)) (β : ℝ) :
    ‖∑ k ∈ (Finset.Ioc A B).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]),
        stdExp ((k : ℝ) * β)‖ ≤
      1 + Real.expSumCap (((B - A : ℕ) : ℝ) / (d : ℝ)) ((d : ℝ) * β) := by
  by_cases hcop : Nat.Coprime m d
  · have hcopZ : IsCoprime (m : ℤ) (d : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    rcases hcopZ with ⟨u, v, huv⟩
    have hfilt : (Finset.Ioc A B).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]) =
        (Finset.Ioc A B).filter (fun k : ℕ ↦ (k : ℤ) ≡ u * c [ZMOD (d : ℤ)]) := by
      ext k; simp only [Finset.mem_filter, Int.modEq_iff_dvd, Nat.cast_mul, and_congr_right_iff]
      intro _
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨u * t - v * k, by linear_combination u * ht + (k : ℤ) * huv⟩,
        fun ⟨t, ht⟩ ↦ ⟨(m : ℤ) * t + v * c, by linear_combination (m : ℤ) * ht - c * huv⟩⟩
    rw [hfilt]
    exact norm_sum_Ioc_modEq_linear_stdExp_le hAB hd (u * c) β
  · have hempty : (Finset.Ioc A B).filter
        (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      rcases Int.modEq_iff_dvd.mp hk with ⟨t, ht⟩
      rcases hcd with ⟨u, v, huv⟩
      have hcopZ : IsCoprime (m : ℤ) (d : ℤ) :=
        ⟨u * (k : ℤ), v + u * t, by push_cast at ht; linear_combination huv - u * ht⟩
      exact hcop (by simpa using Int.isCoprime_iff_nat_coprime.mp hcopZ)
    rw [hempty, Finset.sum_empty, norm_zero]
    linarith [Real.expSumCap_nonneg
      (div_nonneg (Nat.cast_nonneg (B - A)) (Nat.cast_nonneg d)) ((d : ℝ) * β)]

/-- Congruence-restricted linear exponential-sum bound: for $A \le B$, $d \ge 1$,
$\gcd(c, d) = 1$, and any multiplier $m \in \mathbb{N}$,
$\bigl|\sum_{A < k \le B,\, m k \equiv c \pmod d} e(m k \theta)\bigr| \le
1 + \kappa((B - A) / d, m d \theta)$. -/
theorem norm_sum_Ioc_modEq_stdExp_le {A B d m : ℕ} (hAB : A ≤ B) (hd : 1 ≤ d)
    {c : ℤ} (hcd : IsCoprime c (d : ℤ)) (θ : ℝ) :
    ‖∑ k ∈ (Finset.Ioc A B).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]),
        stdExp (((m * k : ℕ) : ℝ) * θ)‖ ≤
      1 + Real.expSumCap (((B - A : ℕ) : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ) := by
  have hrew : ∑ k ∈ (Finset.Ioc A B).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]),
        stdExp (((m * k : ℕ) : ℝ) * θ) =
      ∑ k ∈ (Finset.Ioc A B).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]),
        stdExp ((k : ℝ) * ((m : ℝ) * θ)) :=
    Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
  rw [hrew, show (m : ℝ) * (d : ℝ) * θ = (d : ℝ) * ((m : ℝ) * θ) by ring]
  exact norm_sum_Ioc_mul_modEq_stdExp_le hAB hd hcd ((m : ℝ) * θ)

private lemma sum_Ico_log_succ_sub_ap (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) = Real.log k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1, ih h1]; ring

/-- Congruence-restricted logarithmic exponential-sum bound: for $K \ge 1$, $d \ge 1$,
$\gcd(c, d) = 1$, and $m \in \mathbb{N}$,
$\bigl|\sum_{1 \le k \le K,\, m k \equiv c \pmod d} (\log k)\,e(m k \theta)\bigr| \le
2 \log K \cdot (1 + \kappa(K / d, m d \theta))$. -/
theorem norm_sum_Icc_modEq_log_mul_stdExp_le {K d m : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d)
    {c : ℤ} (hcd : IsCoprime c (d : ℤ)) (θ : ℝ) :
    ‖∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]),
        (Real.log k : ℂ) * stdExp (((m * k : ℕ) : ℝ) * θ)‖ ≤
      2 * Real.log K * (1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ)) := by
  let P : ℕ → Prop := fun k ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]
  have hrewrite :
      ∑ k ∈ (Finset.Icc 1 K).filter P, (Real.log k : ℂ) * stdExp (((m * k : ℕ) : ℝ) * θ) =
        ∑ j ∈ Finset.Ico 1 K,
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
            ∑ k ∈ (Finset.Ioc j K).filter P, stdExp (((m * k : ℕ) : ℝ) * θ) := by
    have hterm : ∀ k ∈ (Finset.Icc 1 K).filter P,
        (Real.log k : ℂ) * stdExp (((m * k : ℕ) : ℝ) * θ) =
          ∑ j ∈ Finset.Ico 1 K,
            if j < k then ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
                stdExp (((m * k : ℕ) : ℝ) * θ) else 0 := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [← Finset.sum_filter, show (Finset.Ico 1 K).filter (· < k) = Finset.Ico 1 k by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        ← Finset.sum_mul, ← Complex.ofReal_sum, sum_Ico_log_succ_sub_ap k hk.1.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨⟨_, h2⟩, hP⟩, hjk⟩ ↦ ⟨⟨hjk, h2⟩, hP⟩,
      fun ⟨⟨hjk, h2⟩, hP⟩ ↦ ⟨⟨⟨by omega, h2⟩, hP⟩, hjk⟩⟩
  have hcap_nn : 0 ≤ 1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ) := by
    linarith [Real.expSumCap_nonneg (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg d))
      ((m : ℝ) * (d : ℝ) * θ)]
  have h1 : ‖∑ j ∈ Finset.Ico 1 K,
        ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
          ∑ k ∈ (Finset.Ioc j K).filter P, stdExp (((m * k : ℕ) : ℝ) * θ)‖ ≤
      Real.log K * (1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ)) := by
    calc ‖∑ j ∈ Finset.Ico 1 K,
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
              ∑ k ∈ (Finset.Ioc j K).filter P, stdExp (((m * k : ℕ) : ℝ) * θ)‖
        ≤ ∑ j ∈ Finset.Ico 1 K, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) *
            (1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [Finset.mem_Ico] at hj
          have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j :=
            sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hj.1)
              (by exact_mod_cast Nat.le_succ j))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          refine mul_le_mul_of_nonneg_left ((norm_sum_Ioc_modEq_stdExp_le (m := m) hj.2.le hd
            hcd θ).trans (add_le_add_right (Real.expSumCap_mono_left
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le K j)
                (Nat.cast_nonneg d)) _) 1)) hdiff_nn
      _ = Real.log K * (1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ)) := by
          rw [← Finset.sum_mul, sum_Ico_log_succ_sub_ap K hK]
  rw [hrewrite]; nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hK)]

/-! ### 3. Generic Type I Vaughan bounds in arithmetic progressions -/

private lemma sum_Icc_one_add_expSumCap_div_le {x α : ℝ} {M d r : ℕ} {b : ℤ}
    (hM : 1 ≤ M) (hMx : (M : ℝ) ≤ x) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hbr : IsCoprime b (r : ℤ)) (hα : |α - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * α)) ≤
      25 * (1 + Real.log x) * (1 + Real.log r) *
        (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ)) := by
  have hx1 : 1 ≤ x := (Nat.one_le_cast.mpr hM).trans hMx
  have hLx : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
  have hLr : 1 ≤ 1 + Real.log r := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hr)]
  have hL_prod : 1 ≤ (1 + Real.log x) * (1 + Real.log r) := by nlinarith
  have hxd_nn : 0 ≤ x / ((d : ℝ) * (r : ℝ)) := by positivity
  by_cases hxd : 1 ≤ x / (d : ℝ)
  · have hsum_cap := sum_Icc_expSumCap_div_le hr hM hxd hbr hα
    have hlogM : 1 + Real.log M ≤ 1 + Real.log x :=
      add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hM) hMx) 1
    have hsum1 : ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) = (M : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, hsum1]
    have hcap2 : ∑ m ∈ Finset.Icc 1 M, Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * α) ≤
        (20 * (x / ((d : ℝ) * (r : ℝ))) + 24 * (M : ℝ) + 14 * (r : ℝ)) *
          (1 + Real.log x) * (1 + Real.log r) := by
      refine hsum_cap.trans ?_
      rw [show 20 * (x / (d : ℝ)) / (r : ℝ) = 20 * (x / ((d : ℝ) * (r : ℝ))) by ring]; gcongr
    have hM_mul : (M : ℝ) ≤ (M : ℝ) * ((1 + Real.log x) * (1 + Real.log r)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg M) hL_prod
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  · push Not at hxd
    have hsum2 : ∑ m ∈ Finset.Icc 1 M, (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * α)) ≤
        2 * (M : ℝ) := by
      calc ∑ m ∈ Finset.Icc 1 M, (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * α))
          ≤ ∑ _m ∈ Finset.Icc 1 M, (2 : ℝ) := Finset.sum_le_sum fun m hm ↦ by
            have hle1 : (x / (d : ℝ)) / (m : ℝ) ≤ 1 :=
              (div_le_self (by positivity) (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1)).trans
                hxd.le
            linarith [Real.expSumCap_le_left ((x / (d : ℝ)) / m) ((m : ℝ) * α)]
        _ = 2 * (M : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    have hM_mul : (M : ℝ) ≤ (1 + Real.log x) * (1 + Real.log r) *
        (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ)) := by
      have hle : (M : ℝ) ≤ x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) r]
      exact hle.trans (le_mul_of_one_le_left (by positivity) hL_prod)
    nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- Generic first Type I Vaughan bound in arithmetic progressions: for $U, V \ge 1$, $x \ge 2$
with $U V \le x$, $d \ge 1$ with $\gcd(c, d) = 1$, and a reduced approximation
$|d\theta - b / r| \le r^{-2}$ with $r \ge 1$,
$\bigl|S_{\mathrm{I},1}(U, V, x; \mathbf{1}_{\equiv c \pmod d}\,e(\cdot\,\theta))\bigr| \le
25\,(1 + \log x)^2 (1 + \log r)\,(x / (d r) + U V + r)$. -/
theorem norm_vaughanSumTypeIOne_ap_le {U V x θ : ℝ} {d r : ℕ} {c b : ℤ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 2 ≤ x) (hUV : U * V ≤ x)
    (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ))
    (hr : 1 ≤ r) (hbr : IsCoprime b (r : ℤ))
    (hθ : |(d : ℝ) * θ - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖ArithmeticFunction.vaughanSumTypeIOne U V x
        (fun n ↦ if (n : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp ((n : ℝ) * θ) else 0)‖ ≤
      25 * (1 + Real.log x) ^ 2 * (1 + Real.log r) *
        (x / ((d : ℝ) * (r : ℝ)) + U * V + (r : ℝ)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  set M : ℕ := ⌊U * V⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr (by nlinarith)
  have hM_UV : (M : ℝ) ≤ U * V := Nat.floor_le (by positivity)
  have hMx : (M : ℝ) ≤ x := hM_UV.trans hUV
  rw [ArithmeticFunction.vaughanSumTypeIOne_eq_sum_mul]
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      ‖(ArithmeticFunction.vaughanWeightA U V m : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / m⌋₊,
            (if ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * k : ℕ) : ℝ) * θ)
              else 0)‖ ≤
        Real.log x * (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ))) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hw : ‖(ArithmeticFunction.vaughanWeightA U V m : ℂ)‖ ≤ Real.log x := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (ArithmeticFunction.abs_vaughanWeightA_le_log U V hm.1).trans
        (Real.log_le_log (Nat.cast_pos.mpr hm.1) ((Nat.cast_le.mpr hm.2).trans hMx))
    rw [← Finset.sum_filter,
      show Finset.Icc 1 ⌊x / m⌋₊ = Finset.Ioc 0 ⌊x / m⌋₊ by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega, norm_mul]
    have hcap_le :
        Real.expSumCap (((⌊x / m⌋₊ - 0 : ℕ) : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ) ≤
          Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ)) := by
      rw [Nat.sub_zero, mul_assoc, div_right_comm]
      exact Real.expSumCap_mono_left (div_le_div_of_nonneg_right
        (Nat.floor_le (div_nonneg hx0 (Nat.cast_nonneg m))) (Nat.cast_nonneg d)) _
    exact mul_le_mul hw ((norm_sum_Ioc_modEq_stdExp_le (m := m) (Nat.zero_le _) hd hcd θ).trans
      (by linarith)) (norm_nonneg _) (Real.log_nonneg hx1)
  have hsum := sum_Icc_one_add_expSumCap_div_le hM hMx hd hr hbr hθ
  have hLr_nn : 0 ≤ 1 + Real.log r :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hr))
  have hLx_nn : 0 ≤ 1 + Real.log x := add_nonneg zero_le_one (Real.log_nonneg hx1)
  calc ‖∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vaughanWeightA U V m : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / m⌋₊,
            (if ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * k : ℕ) : ℝ) * θ)
              else 0)‖
      ≤ Real.log x * ∑ m ∈ Finset.Icc 1 M,
          (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ))) := by
        rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    _ ≤ (1 + Real.log x) * (25 * (1 + Real.log x) * (1 + Real.log r) *
          (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ))) :=
        mul_le_mul (by linarith) hsum (Finset.sum_nonneg fun m _ ↦ by
          linarith [Real.expSumCap_nonneg
            (div_nonneg (div_nonneg hx0 (Nat.cast_nonneg d)) (Nat.cast_nonneg m))
            ((m : ℝ) * ((d : ℝ) * θ))]) hLx_nn
    _ ≤ 25 * (1 + Real.log x) ^ 2 * (1 + Real.log r) *
          (x / ((d : ℝ) * (r : ℝ)) + U * V + (r : ℝ)) := by
        rw [show (1 + Real.log x) * (25 * (1 + Real.log x) * (1 + Real.log r) *
            (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ))) =
          25 * (1 + Real.log x) ^ 2 * (1 + Real.log r) *
            (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ)) by ring]
        gcongr

/-- Generic second Type I Vaughan bound in arithmetic progressions: for $V \ge 1$, $x \ge 2$ with
$V \le x$, $d \ge 1$ with $\gcd(c, d) = 1$, and a reduced approximation
$|d\theta - b / r| \le r^{-2}$ with $r \ge 1$,
$\bigl|S_{\mathrm{I},2}(V, x; \mathbf{1}_{\equiv c \pmod d}\,e(\cdot\,\theta))\bigr| \le
50\,(1 + \log x)^2 (1 + \log r)\,(x / (d r) + V + r)$. -/
theorem norm_vaughanSumTypeITwo_ap_le {V x θ : ℝ} {d r : ℕ} {c b : ℤ}
    (hV : 1 ≤ V) (hx : 2 ≤ x) (hVx : V ≤ x)
    (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ))
    (hr : 1 ≤ r) (hbr : IsCoprime b (r : ℤ))
    (hθ : |(d : ℝ) * θ - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖ArithmeticFunction.vaughanSumTypeITwo V x
        (fun n ↦ if (n : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp ((n : ℝ) * θ) else 0)‖ ≤
      50 * (1 + Real.log x) ^ 2 * (1 + Real.log r) *
        (x / ((d : ℝ) * (r : ℝ)) + V + (r : ℝ)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  set M : ℕ := ⌊V⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr hV
  have hM_V : (M : ℝ) ≤ V := Nat.floor_le (by positivity)
  have hMx : (M : ℝ) ≤ x := hM_V.trans hVx
  rw [ArithmeticFunction.vaughanSumTypeITwo_eq_sum_mul]
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      ‖(ArithmeticFunction.moebius m : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / m⌋₊,
            (Real.log k : ℂ) *
              (if ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * k : ℕ) : ℝ) * θ)
                else 0)‖ ≤
        2 * Real.log x *
          (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ))) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
    set K : ℕ := ⌊x / m⌋₊
    have hK1 : 1 ≤ K := Nat.floor_pos.mpr ((one_le_div hm_pos).mpr ((Nat.cast_le.mpr hm.2).trans
      hMx))
    have hKx : (K : ℝ) ≤ x :=
      (Nat.floor_le (div_nonneg hx0 hm_pos.le)).trans (div_le_self hx0 (Nat.one_le_cast.mpr hm.1))
    have hmoeb : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hfilt_eq :
        ∑ k ∈ Finset.Icc 1 K, (Real.log k : ℂ) *
            (if ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * k : ℕ) : ℝ) * θ)
              else 0) =
          ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]),
            (Real.log k : ℂ) * stdExp (((m * k : ℕ) : ℝ) * θ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
    rw [hfilt_eq, norm_mul]
    have hcap_le :
        Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ) ≤
          Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ)) := by
      rw [mul_assoc, div_right_comm]
      exact Real.expSumCap_mono_left (div_le_div_of_nonneg_right
        (Nat.floor_le (div_nonneg hx0 hm_pos.le)) (Nat.cast_nonneg d)) _
    have hcap_nn : 0 ≤ 1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ) := by
      linarith [Real.expSumCap_nonneg
        (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg d)) ((m : ℝ) * (d : ℝ) * θ)]
    have hstep : 2 * Real.log K *
          (1 + Real.expSumCap ((K : ℝ) / (d : ℝ)) ((m : ℝ) * (d : ℝ) * θ)) ≤
        2 * Real.log x *
          (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ))) :=
      mul_le_mul (by linarith [Real.log_le_log (Nat.cast_pos.mpr hK1) hKx]) (by linarith)
        hcap_nn (by linarith [Real.log_nonneg hx1])
    simpa only [one_mul] using mul_le_mul hmoeb
      ((norm_sum_Icc_modEq_log_mul_stdExp_le (m := m) hK1 hd hcd θ).trans hstep)
      (norm_nonneg _) zero_le_one
  have hsum := sum_Icc_one_add_expSumCap_div_le hM hMx hd hr hbr hθ
  have hLr_nn : 0 ≤ 1 + Real.log r :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hr))
  have hLx_nn : 0 ≤ 1 + Real.log x := add_nonneg zero_le_one (Real.log_nonneg hx1)
  calc ‖∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius m : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / m⌋₊,
            (Real.log k : ℂ) *
              (if ((m * k : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * k : ℕ) : ℝ) * θ)
                else 0)‖
      ≤ (2 * Real.log x) * ∑ m ∈ Finset.Icc 1 M,
          (1 + Real.expSumCap ((x / (d : ℝ)) / m) ((m : ℝ) * ((d : ℝ) * θ))) := by
        rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    _ ≤ (2 * (1 + Real.log x)) * (25 * (1 + Real.log x) * (1 + Real.log r) *
          (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ))) :=
        mul_le_mul (by linarith) hsum (Finset.sum_nonneg fun m _ ↦ by
          linarith [Real.expSumCap_nonneg
            (div_nonneg (div_nonneg hx0 (Nat.cast_nonneg d)) (Nat.cast_nonneg m))
            ((m : ℝ) * ((d : ℝ) * θ))]) (by positivity)
    _ ≤ 50 * (1 + Real.log x) ^ 2 * (1 + Real.log r) *
          (x / ((d : ℝ) * (r : ℝ)) + V + (r : ℝ)) := by
        rw [show (2 * (1 + Real.log x)) * (25 * (1 + Real.log x) * (1 + Real.log r) *
            (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ))) =
          50 * (1 + Real.log x) ^ 2 * (1 + Real.log r) *
            (x / ((d : ℝ) * (r : ℝ)) + (M : ℝ) + (r : ℝ)) by ring]
        gcongr

end CircleMethod
