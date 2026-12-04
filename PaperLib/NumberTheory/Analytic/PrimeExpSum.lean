module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.Analytic.VaughanIdentity

/-!
# Vinogradov's Prime Exponential Sum Estimate and Minor-Arc Cancellation

This module formalizes the prime-power exponential sum
$S(N; \alpha) = \sum_{1 \le n \le N} \Lambda(n)\,e(n\alpha)$ together with Vinogradov's explicit
rational-approximation bound and unconditional minor-arc cancellation via Vaughan's convolution
identity:

- **Prime exponential sum (`CircleMethod.primeExpSum`)**: summatory exponential twist of
  `ArithmeticFunction.vonMangoldt` against `CircleMethod.stdExp`, with boundary vanishing for
  $N < 1$ (`CircleMethod.primeExpSum_of_lt_one`), zero-frequency reduction
  (`CircleMethod.primeExpSum_zero_freq`), $1$-periodicity (`CircleMethod.primeExpSum_periodic`),
  and continuity (`CircleMethod.continuous_primeExpSum`).
- **Vinogradov's rational-approximation estimate**
  (`CircleMethod.norm_primeExpSum_le_of_rat_approx`): for $N \ge 2$, $\gcd(a, q) = 1$, and
  $|\alpha - a/q| \le q^{-2}$, decomposing at $U = V = N^{2/5}$ via Vaughan's identity bounds the
  short piece $S_0$, both Type I divisor progression sums $S_{\mathrm{I},1}, S_{\mathrm{I},2}$, and
  the Cauchy--Schwarz dyadic Type II bilinear sum $S_{\mathrm{II}}$ by
  $75\,(1 + \log N)^4\,(N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2})$.
- **Minor-arc cancellation (`CircleMethod.norm_primeExpSum_le_of_mem_minorArcs`)**: combining
  Dirichlet rational approximation on `CircleMethod.minorArcs Q K` with Vinogradov's rational
  estimate yields unconditional minor-arc saving whenever $Q \ge 1$ and $K > 2Q$, accompanied by a
  concrete non-vacuity witness (`CircleMethod.exists_mem_minorArcs_norm_primeExpSum_le`).

## Main declarations

- `CircleMethod.primeExpSum`: exponential sum $\sum_{1 \le n \le N} \Lambda(n)\,e(n\alpha)$.
- `CircleMethod.primeExpSum_of_lt_one`, `CircleMethod.primeExpSum_zero_freq`,
  `CircleMethod.primeExpSum_periodic`, `CircleMethod.continuous_primeExpSum`: vanishing below $1$,
  evaluation at $\alpha = 0$, $1$-periodicity, and continuity of `CircleMethod.primeExpSum`.
- `CircleMethod.norm_primeExpSum_le_of_rat_approx`: Vinogradov's prime exponential sum bound under
  a reduced rational approximation $|\alpha - a/q| \le q^{-2}$.
- `CircleMethod.norm_primeExpSum_le_of_mem_minorArcs`: minor-arc cancellation bound for
  `CircleMethod.primeExpSum` on `CircleMethod.minorArcs Q K`.
- `CircleMethod.exists_mem_minorArcs_norm_primeExpSum_le`: non-vacuity witness exhibiting concrete
  minor-arc parameters $(N, Q, K, \alpha) = (2, 1, 3, 1/2)$ with nonzero prime exponential sum.
-/

public section

namespace CircleMethod

/-! ### Prime exponential sum and basic analytical properties -/

/-- Prime exponential sum $\sum_{1 \le n \le N} \Lambda(n)\,e(n\alpha)$ weighted by the von
Mangoldt function `ArithmeticFunction.vonMangoldt` against the standard $1$-periodic additive
character `CircleMethod.stdExp`. -/
noncomputable def primeExpSum (N : ℝ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α)

/-- Definitional equality for `CircleMethod.primeExpSum`. -/
theorem primeExpSum_def (N : ℝ) (α : ℝ) :
    primeExpSum N α =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α) := by
  rfl

/-- When $N < 1$, the summation range of `CircleMethod.primeExpSum N α` is empty and the sum
vanishes. -/
@[simp, grind =]
theorem primeExpSum_of_lt_one {N : ℝ} (hN : N < 1) (α : ℝ) : primeExpSum N α = 0 := by
  rw [primeExpSum_def, Nat.floor_eq_zero.mpr hN]
  simp

/-- At frequency $\alpha = 0$, `CircleMethod.primeExpSum N 0` reduces to the unweighted summatory
von Mangoldt sum $\sum_{1 \le n \le N} \Lambda(n)$. -/
@[simp, grind =]
theorem primeExpSum_zero_freq (N : ℝ) :
    primeExpSum N 0 = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) := by
  simp [primeExpSum_def]

/-- The prime exponential sum `CircleMethod.primeExpSum N` is $1$-periodic in $\alpha$. -/
theorem primeExpSum_periodic (N : ℝ) : Function.Periodic (primeExpSum N) 1 := by
  intro α
  simp only [primeExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = n * α + (n : ℤ) by push_cast; ring, stdExp_add_intCast]

/-- Continuity of `CircleMethod.primeExpSum N` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_primeExpSum (N : ℝ) : Continuous (primeExpSum N) := by
  rw [show primeExpSum N =
      fun α ↦ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α)
    from funext (primeExpSum_def N)]
  fun_prop

/-! ### Elementary logarithmic, power, and finite-sum estimates -/

private noncomputable def vinogradovMainTerm (N : ℝ) (q : ℕ) : ℝ :=
  N * (q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (4 / 5 : ℝ) + N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)

private lemma vinogradovMainTerm_nonneg {N : ℝ} (hN : 0 ≤ N) (q : ℕ) :
    0 ≤ vinogradovMainTerm N q := by
  dsimp only [vinogradovMainTerm]
  positivity

private lemma half_lt_log_two_and_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp1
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

private lemma rpow_half_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [← Real.rpow_add hpos]
    norm_num

private lemma rpow_two_fifths_mul_self {N : ℝ} (hN : 0 < N) :
    N ^ (2 / 5 : ℝ) * N ^ (2 / 5 : ℝ) = N ^ (4 / 5 : ℝ) := by
  rw [← Real.rpow_add hN]
  norm_num

private lemma div_rpow_two_fifths {N : ℝ} (hN : 0 < N) :
    N / N ^ (2 / 5 : ℝ) = N ^ (3 / 5 : ℝ) := by
  refine (div_eq_iff (by positivity)).mpr ?_
  rw [← Real.rpow_add hN]
  norm_num

private lemma sq_div_rpow_two_fifths {N : ℝ} (hN : 0 < N) :
    N ^ 2 / N ^ (2 / 5 : ℝ) = N ^ (8 / 5 : ℝ) := by
  refine (div_eq_iff (by positivity)).mpr ?_
  rw [← Real.rpow_add hN, ← Real.rpow_natCast]
  norm_num

private lemma mul_rpow_three_fifths {N : ℝ} (hN : 0 < N) :
    N * N ^ (3 / 5 : ℝ) = N ^ (8 / 5 : ℝ) := by
  nth_rw 1 [← Real.rpow_one N]
  rw [← Real.rpow_add hN]
  norm_num

private lemma inv_le_rpow_neg_half {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ)⁻¹ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) (by norm_num)

private lemma natCast_le_rpow_half_mul {N : ℝ} {q : ℕ} (hqN : (q : ℝ) ≤ N) :
    (q : ℝ) ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (q : ℝ)
      = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := (rpow_half_mul_self hq0).symm
    _ ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq0 hqN (by norm_num)) (by positivity)

private lemma sq_sum_le_vinogradovMainTerm_sq {N : ℝ} {q : ℕ} (hN : 0 < N) :
    N ^ 2 / (q : ℝ) + N ^ (8 / 5 : ℝ) + N * (q : ℝ) ≤ (vinogradovMainTerm N q) ^ 2 := by
  dsimp only [vinogradovMainTerm]
  set X₁ : ℝ := N * (q : ℝ) ^ (-(1 / 2 : ℝ))
  set X₂ : ℝ := N ^ (4 / 5 : ℝ)
  set X₃ : ℝ := N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
  have hX₁_nn : 0 ≤ X₁ := by positivity
  have hX₂_nn : 0 ≤ X₂ := by positivity
  have hX₃_nn : 0 ≤ X₃ := by positivity
  have hX₁_sq : X₁ ^ 2 = N ^ 2 / q := by
    dsimp [X₁]
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hX₂_sq : X₂ ^ 2 = N ^ (8 / 5 : ℝ) := by
    dsimp [X₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hX₃_sq : X₃ ^ 2 = N * q := by
    dsimp [X₃]
    rw [mul_pow, sq (N ^ (1 / 2 : ℝ)), sq ((q : ℝ) ^ (1 / 2 : ℝ)),
      rpow_half_mul_self hN.le, rpow_half_mul_self (Nat.cast_nonneg q)]
  rw [← hX₁_sq, ← hX₂_sq, ← hX₃_sq]
  nlinarith

private lemma norm_sum_Ioc_nat_stdExp_le_expSumCap (a b : ℕ) {Y : ℝ}
    (hY : 0 ≤ Y) (hab : (b : ℝ) - (a : ℝ) ≤ Y) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc a b, stdExp ((k : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
  by_cases hle : a ≤ b
  · have hbij : ∑ k ∈ Finset.Ioc a b, stdExp ((k : ℝ) * β) =
        ∑ z ∈ Finset.Ioc (a : ℤ) (b : ℤ), stdExp ((z : ℝ) * β) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk ⊢; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro k _; simp
    rw [hbij]
    refine (norm_sum_Ioc_stdExp_le_expSumCap (Int.ofNat_le.mpr hle) β).trans ?_
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact Real.expSumCap_mono_left hab β
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg hY β

private lemma norm_sum_Icc_vonMangoldt_stdExp_le {X : ℝ} (hX : 1 ≤ X) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α)‖ ≤
      X * Real.log X := by
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ X * Real.log X := ArithmeticFunction.sum_Icc_vonMangoldt_le hX

/-! ### Vaughan short-range and Type I progression estimates -/

private lemma norm_vaughanSumZero_stdExp_le {N α : ℝ} (hN : 2 ≤ N) :
    ‖ArithmeticFunction.vaughanSumZero (N ^ (2 / 5 : ℝ)) N (fun n ↦ stdExp (n * α))‖ ≤
      (1 + Real.log N) ^ 4 * N ^ (4 / 5 : ℝ) := by
  set U : ℝ := N ^ (2 / 5 : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
  have hUN : U ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
  have hU_le45 : U ≤ N ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 5 : ℝ) ≤ 4 / 5)
  have hL1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have hlogU_le : Real.log U ≤ (1 + Real.log N) ^ 4 := by
    have hlogU_eq : Real.log U = (2 / 5 : ℝ) * Real.log N := Real.log_rpow hN_pos _
    linarith [Real.log_nonneg hN1, le_self_pow₀ hL1 (by norm_num : 4 ≠ 0)]
  rw [ArithmeticFunction.vaughanSumZero_eq_sum_mul, min_eq_right hUN]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp (n * α)‖
      ≤ U * Real.log U := norm_sum_Icc_vonMangoldt_stdExp_le hU1 α
    _ ≤ N ^ (4 / 5 : ℝ) * (1 + Real.log N) ^ 4 :=
        mul_le_mul hU_le45 hlogU_le (Real.log_nonneg hU1) (by positivity)
    _ = (1 + Real.log N) ^ 4 * N ^ (4 / 5 : ℝ) := mul_comm _ _

private lemma norm_sum_Icc_weighted_typeI_le {N α : ℝ} {q M : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ N ^ (4 / 5 : ℝ))
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hc : ∀ m ∈ Finset.Icc 1 M, ‖c m‖ ≤ Real.log N * Real.expSumCap (N / m) ((m : ℝ) * α)) :
    ‖∑ m ∈ Finset.Icc 1 M, c m‖ ≤ 24 * (1 + Real.log N) ^ 4 * vinogradovMainTerm N q := by
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogN_sq : Real.log N ≤ (1 + Real.log N) ^ 2 := by nlinarith
  have hdiv := sum_Icc_expSumCap_div_le hq hM hN1 hcop hα
  have hterm1 : 20 * N / (q : ℝ) ≤ 24 * (N * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [div_eq_mul_inv, mul_assoc]
    have hinv := mul_le_mul_of_nonneg_left (inv_le_rpow_neg_half hq) hN_pos.le
    linarith [show 0 ≤ N * (q : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
  have hterm3 : 14 * (q : ℝ) ≤ 24 * (N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    linarith [natCast_le_rpow_half_mul hqN,
      show 0 ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hmain : 20 * N / (q : ℝ) + 24 * (M : ℝ) + 14 * (q : ℝ) ≤
      24 * vinogradovMainTerm N q := by dsimp only [vinogradovMainTerm]; linarith
  have hlogM : 1 + Real.log M ≤ 1 + Real.log N := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hM) hMN
    rw [Real.log_rpow hN_pos] at h1
    linarith
  have hlogq : 1 + Real.log q ≤ 1 + Real.log N := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hqN]
  have hlogM_nn : 0 ≤ 1 + Real.log M :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hM))
  have hlogq_nn : 0 ≤ 1 + Real.log q :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq))
  have hT_nn := vinogradovMainTerm_nonneg hN_pos.le q
  have hcap_le : ∑ m ∈ Finset.Icc 1 M, Real.expSumCap (N / m) ((m : ℝ) * α) ≤
      24 * (1 + Real.log N) ^ 2 * vinogradovMainTerm N q := by
    refine hdiv.trans ?_
    calc (20 * N / (q : ℝ) + 24 * (M : ℝ) + 14 * (q : ℝ)) * (1 + Real.log M) * (1 + Real.log q)
        ≤ (24 * vinogradovMainTerm N q) * (1 + Real.log N) * (1 + Real.log N) := by gcongr
      _ = 24 * (1 + Real.log N) ^ 2 * vinogradovMainTerm N q := by ring
  calc ‖∑ m ∈ Finset.Icc 1 M, c m‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖c m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M, Real.log N * Real.expSumCap (N / m) ((m : ℝ) * α) :=
        Finset.sum_le_sum hc
    _ = Real.log N * ∑ m ∈ Finset.Icc 1 M, Real.expSumCap (N / m) ((m : ℝ) * α) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + Real.log N) ^ 2 * (24 * (1 + Real.log N) ^ 2 * vinogradovMainTerm N q) :=
        mul_le_mul hlogN_sq hcap_le
          (Finset.sum_nonneg fun m _ ↦
            Real.expSumCap_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg m)) _)
          (by positivity)
    _ = 24 * (1 + Real.log N) ^ 4 * vinogradovMainTerm N q := by ring

private lemma norm_vaughanSumTypeIOne_stdExp_le {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖ArithmeticFunction.vaughanSumTypeIOne (N ^ (2 / 5 : ℝ)) (N ^ (2 / 5 : ℝ)) N
        (fun n ↦ stdExp (n * α))‖ ≤
      24 * (1 + Real.log N) ^ 4 * vinogradovMainTerm N q := by
  set U : ℝ := N ^ (2 / 5 : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  set M₁ : ℕ := ⌊N ^ (4 / 5 : ℝ)⌋₊
  have hM₁_pos : 1 ≤ M₁ := Nat.floor_pos.mpr (Real.one_le_rpow hN1 (by norm_num))
  have hM₁_le : (M₁ : ℝ) ≤ N ^ (4 / 5 : ℝ) := Nat.floor_le (by positivity)
  rw [ArithmeticFunction.vaughanSumTypeIOne_eq_sum_mul, rpow_two_fifths_mul_self hN_pos]
  refine norm_sum_Icc_weighted_typeI_le hN hq hqN hM₁_pos hM₁_le hcop hα fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  have hdN : (d : ℝ) ≤ N :=
    (Nat.cast_le.mpr hd.2).trans (hM₁_le.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4 / 5 : ℝ) ≤ 1)))
  have hw : ‖(ArithmeticFunction.vaughanWeightA U U d : ℂ)‖ ≤ Real.log N := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (ArithmeticFunction.abs_vaughanWeightA_le_log U U hd.1).trans
      (Real.log_le_log (Nat.cast_pos.mpr hd.1) hdN)
  have hIcc : Finset.Icc 1 ⌊N / d⌋₊ = Finset.Ioc 0 ⌊N / d⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hrew : ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, stdExp (((d * k : ℕ) : ℝ) * α) =
      ∑ k ∈ Finset.Ioc 0 ⌊N / d⌋₊, stdExp ((k : ℝ) * ((d : ℝ) * α)) := by
    rw [hIcc]; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring_nf
  have hinner : ‖∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, stdExp (((d * k : ℕ) : ℝ) * α)‖ ≤
      Real.expSumCap (N / d) ((d : ℝ) * α) := by
    rw [hrew]
    refine norm_sum_Ioc_nat_stdExp_le_expSumCap 0 ⌊N / d⌋₊ (by positivity) ?_ _
    simpa using Nat.floor_le (div_nonneg hN_pos.le (Nat.cast_nonneg d))
  rw [norm_mul]
  exact mul_le_mul hw hinner (norm_nonneg _) (Real.log_nonneg hN1)

private lemma norm_vaughanSumTypeITwo_stdExp_le {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖ArithmeticFunction.vaughanSumTypeITwo (N ^ (2 / 5 : ℝ)) N (fun n ↦ stdExp (n * α))‖ ≤
      24 * (1 + Real.log N) ^ 4 * vinogradovMainTerm N q := by
  set U : ℝ := N ^ (2 / 5 : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
  set M₂ : ℕ := ⌊U⌋₊
  have hM₂_pos : 1 ≤ M₂ := Nat.floor_pos.mpr hU1
  have hM₂_U : (M₂ : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hM₂_45 : (M₂ : ℝ) ≤ N ^ (4 / 5 : ℝ) :=
    hM₂_U.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 5 : ℝ) ≤ 4 / 5))
  have hUN : U ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
  rw [ArithmeticFunction.vaughanSumTypeITwo_eq_sum_mul]
  refine norm_sum_Icc_weighted_typeI_le hN hq hqN hM₂_pos hM₂_45 hcop hα fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
  have hmN : (m : ℝ) ≤ N := (Nat.cast_le.mpr hm.2).trans (hM₂_U.trans hUN)
  have hNm1 : 1 ≤ N / (m : ℝ) := (one_le_div hm_pos).mpr hmN
  have hNm_le : N / (m : ℝ) ≤ N := div_le_self hN_pos.le (Nat.one_le_cast.mpr hm.1)
  have hmoeb : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hrew : ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, (Real.log k : ℂ) * stdExp (((m * k : ℕ) : ℝ) * α) =
      ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, (Real.log k : ℂ) * stdExp ((k : ℝ) * ((m : ℝ) * α)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring_nf
  have hinner : ‖∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊,
        (Real.log k : ℂ) * stdExp (((m * k : ℕ) : ℝ) * α)‖ ≤
      Real.log N * Real.expSumCap (N / m) ((m : ℝ) * α) := by
    rw [hrew]
    exact (norm_sum_Icc_log_mul_stdExp_le hNm1 ((m : ℝ) * α)).trans
      (mul_le_mul_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hNm1) hNm_le)
        (Real.expSumCap_nonneg (zero_le_one.trans hNm1) _))
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul hmoeb hinner (norm_nonneg _) zero_le_one

/-! ### Vaughan Type II dyadic Cauchy--Schwarz dispersion estimates -/

private lemma sum_Icc_sum_Icc_mul_expSumCap_sub_le (R : ℕ) (f : ℕ → ℝ) {Y : ℝ}
    (hY : 0 ≤ Y) (α : ℝ) :
    ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R,
        f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
      (∑ r ∈ Finset.Icc 1 R, f r ^ 2) *
        (Y + 2 * ∑ h ∈ Finset.Icc 1 R, Real.expSumCap Y ((h : ℝ) * α)) := by
  set S : Finset ℕ := Finset.Icc 1 R
  have hrow : ∀ r₁ ∈ S,
      ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α) := by
    intro r₁ hr₁
    rw [Finset.mem_Icc] at hr₁
    have hpart : S = Finset.Ico 1 r₁ ∪ ({r₁} ∪ Finset.Ioc r₁ R) := by
      ext r₂
      simp only [S, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hdisj₁ : Disjoint (Finset.Ico 1 r₁) ({r₁} ∪ Finset.Ioc r₁ R) := by
      rw [Finset.disjoint_left]
      intro r₂ ha hb
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at ha hb
      omega
    have hdisj₂ : Disjoint ({r₁} : Finset ℕ) (Finset.Ioc r₁ R) := by simp
    conv_lhs =>
      rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, Finset.sum_singleton]
    have hdiag : Real.expSumCap Y (((r₁ : ℝ) - (r₁ : ℝ)) * α) = Y := by simp
    have hleft : ∑ r₂ ∈ Finset.Ico 1 r₁, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α) := by
      have hbij : ∑ r₂ ∈ Finset.Ico 1 r₁, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) =
          ∑ h ∈ Finset.Icc 1 (r₁ - 1), Real.expSumCap Y ((h : ℝ) * α) := by
        refine Finset.sum_nbij (fun r₂ ↦ r₁ - r₂) ?_ ?_ ?_ ?_
        · intro r₂ hr₂; rw [Finset.mem_Ico] at hr₂; rw [Finset.mem_Icc]; omega
        · intro a ha b hb heq; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at heq; omega
        · intro h hh
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Icc] at hh
          exact ⟨r₁ - h, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by omega⟩
        · intro r₂ hr₂; rw [Finset.mem_Ico] at hr₂; rw [Nat.cast_sub hr₂.2.le]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun h _ _ ↦ Real.expSumCap_nonneg hY _)
    have hright : ∑ r₂ ∈ Finset.Ioc r₁ R, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α) := by
      have hbij : ∑ r₂ ∈ Finset.Ioc r₁ R, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) =
          ∑ h ∈ Finset.Icc 1 (R - r₁), Real.expSumCap Y ((h : ℝ) * α) := by
        refine Finset.sum_nbij (fun r₂ ↦ r₂ - r₁) ?_ ?_ ?_ ?_
        · intro r₂ hr₂; rw [Finset.mem_Ioc] at hr₂; rw [Finset.mem_Icc]; omega
        · intro a ha b hb heq; rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp at heq; omega
        · intro h hh
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Icc] at hh
          exact ⟨r₁ + h, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by omega⟩
        · intro r₂ hr₂
          rw [Finset.mem_Ioc] at hr₂
          rw [show ((r₁ : ℝ) - (r₂ : ℝ)) * α = -((((r₂ - r₁ : ℕ) : ℝ)) * α) by
            rw [Nat.cast_sub hr₂.1.le]; ring, Real.expSumCap_neg_right]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun h _ _ ↦ Real.expSumCap_nonneg hY _)
    linarith
  have hamgm : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
        f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
      ∑ r₁ ∈ S, f r₁ ^ 2 * ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
    have hstep : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          ((1 / 2 : ℝ) * f r₁ ^ 2 + (1 / 2 : ℝ) * f r₂ ^ 2) *
            Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
      refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.expSumCap_nonneg hY _)
      nlinarith [sq_nonneg (f r₁ - f r₂)]
    have hsymm : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          (1 / 2 : ℝ) * f r₂ ^ 2 * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) =
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          (1 / 2 : ℝ) * f r₁ ^ 2 * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [show ((r₁ : ℝ) - (r₂ : ℝ)) * α = -(((r₂ : ℝ) - (r₁ : ℝ)) * α) by ring,
        Real.expSumCap_neg_right]
    refine hstep.trans_eq ?_
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsymm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  calc ∑ r₁ ∈ S, ∑ r₂ ∈ S, f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α)
      ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := hamgm
    _ ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * (Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α)) :=
        Finset.sum_le_sum fun r₁ hr₁ ↦ mul_le_mul_of_nonneg_left (hrow r₁ hr₁) (sq_nonneg _)
    _ = (∑ r ∈ S, f r ^ 2) * (Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α)) :=
        (Finset.sum_mul _ _ _).symm

private lemma sum_Ioc_norm_sq_inner_stdExp_le {U M M' N α : ℝ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN : 0 ≤ N) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
          (ArithmeticFunction.vonMangoldt r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 ≤
      (∑ r ∈ Finset.Icc 1 ⌊N / M⌋₊, (ArithmeticFunction.vonMangoldt r) ^ 2) *
        (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊N / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) := by
  let Λ : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set J_r : Finset ℕ := Finset.Ioc ⌊U⌋₊ ⌊N / M⌋₊
  have hU_fl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU
  have hfilt_eq : ∀ m ∈ I_m,
      Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊ = J_r.filter (fun r : ℕ ↦ m ≤ ⌊N / (r : ℝ)⌋₊) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm_gt : M < (m : ℝ) := (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast hm.1)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    have hm_pos : (0 : ℝ) < m := hM_pos.trans hm_gt
    ext r
    simp only [J_r, Finset.mem_Ioc, Finset.mem_filter]
    constructor
    · rintro ⟨hrU, hrm⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (r : ℝ) * (m : ℝ) ≤ N :=
        (le_div_iff₀ hm_pos).mp
          ((Nat.cast_le.mpr hrm).trans (Nat.floor_le (div_nonneg hN hm_pos.le)))
      exact ⟨⟨hrU, hrm.trans (Nat.floor_mono (div_le_div_of_nonneg_left hN hM_pos hm_gt.le))⟩,
        Nat.le_floor ((le_div_iff₀ hr_pos).mpr (by linarith))⟩
    · rintro ⟨⟨hrU, _⟩, hm_le⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (m : ℝ) * (r : ℝ) ≤ N :=
        (le_div_iff₀ hr_pos).mp
          ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le (div_nonneg hN hr_pos.le)))
      exact ⟨hrU, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by linarith))⟩
  have hsq_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrewrite :
      ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (Λ r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 =
        ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, Λ r₁ * Λ r₂ *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
            stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re := by
    have hterm : ∀ m ∈ I_m,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (Λ r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 =
          ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r,
            if m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊ then
              Λ r₁ * Λ r₂ * (stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re
            else 0 := by
      intro m hm
      rw [hfilt_eq m hm, hsq_re, Finset.sum_filter, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      by_cases h1 : m ≤ ⌊N / (r₁ : ℝ)⌋₊ <;> by_cases h2 : m ≤ ⌊N / (r₂ : ℝ)⌋₊
      · have hstar_real : star (Λ r₂ : ℂ) = (Λ r₂ : ℂ) := Complex.conj_ofReal _
        simp only [h1, h2, and_self, ↓reduceIte, star_mul', hstar_real, star_stdExp]
        have hexp :
            ((Λ r₁ : ℂ) * stdExp (((m * r₁ : ℕ) : ℝ) * α)) *
              ((Λ r₂ : ℂ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * α))) =
            ((Λ r₁ * Λ r₂ : ℝ) : ℂ) * stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α)) := by
          calc ((Λ r₁ : ℂ) * stdExp (((m * r₁ : ℕ) : ℝ) * α)) *
                ((Λ r₂ : ℂ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * α)))
              = ((Λ r₁ * Λ r₂ : ℝ) : ℂ) *
                  (stdExp (((m * r₁ : ℕ) : ℝ) * α) * stdExp (-(((m * r₂ : ℕ) : ℝ) * α))) := by
                push_cast; ring
            _ = ((Λ r₁ * Λ r₂ : ℝ) : ℂ) * stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α)) := by
                rw [← stdExp_add]; congr 2; push_cast; ring
        rw [hexp, Complex.re_ofReal_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt_m : I_m.filter (fun m : ℕ ↦ m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊) =
        Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)) := by
      ext m; simp only [I_m, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; tauto
    rw [hfilt_m, ← Finset.mul_sum, ← Complex.re_sum]
  change ∑ m ∈ I_m,
    ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (Λ r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 ≤ _
  rw [hrewrite]
  have h2M_nn : 0 ≤ 2 * M := by positivity
  have hΛ_nn : ∀ r, 0 ≤ Λ r := fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hinner_cap : ∀ r₁ ∈ J_r, ∀ r₂ ∈ J_r,
      (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
          stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re ≤
        Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
    intro r₁ _ r₂ _
    set B : ℕ := min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)
    have hB_le : (B : ℝ) - (⌊M⌋₊ : ℝ) ≤ 2 * M := by
      have h1 : (B : ℝ) ≤ 2 * M :=
        (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.floor_mono hM'))).trans
          (Nat.floor_le h2M_nn)
      linarith [Nat.lt_floor_add_one M]
    exact (Complex.re_le_norm _).trans
      (norm_sum_Ioc_nat_stdExp_le_expSumCap ⌊M⌋₊ B h2M_nn hB_le _)
  have hsub_J : J_r ⊆ Finset.Icc 1 ⌊N / M⌋₊ := fun r hr ↦
    Finset.mem_Icc.mpr ⟨hU_fl.trans (Finset.mem_Ioc.mp hr).1.le, (Finset.mem_Ioc.mp hr).2⟩
  calc ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, Λ r₁ * Λ r₂ *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
            stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re
      ≤ ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, Λ r₁ * Λ r₂ *
          Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) :=
        Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦
          mul_le_mul_of_nonneg_left (hinner_cap r₁ hr₁ r₂ hr₂) (mul_nonneg (hΛ_nn r₁) (hΛ_nn r₂))
    _ ≤ ∑ r₁ ∈ Finset.Icc 1 ⌊N / M⌋₊, ∑ r₂ ∈ Finset.Icc 1 ⌊N / M⌋₊,
          Λ r₁ * Λ r₂ * Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
        refine (Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub_J
          fun r₂ _ _ ↦ mul_nonneg (mul_nonneg (hΛ_nn r₁) (hΛ_nn r₂))
            (Real.expSumCap_nonneg h2M_nn _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun r₁ _ _ ↦
          Finset.sum_nonneg fun r₂ _ ↦ mul_nonneg (mul_nonneg (hΛ_nn r₁) (hΛ_nn r₂))
            (Real.expSumCap_nonneg h2M_nn _)
    _ ≤ (∑ r ∈ Finset.Icc 1 ⌊N / M⌋₊, (Λ r) ^ 2) *
          (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊N / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) :=
        sum_Icc_sum_Icc_mul_expSumCap_sub_le ⌊N / M⌋₊ Λ h2M_nn α

private lemma sum_Ioc_vaughanWeightB_sq_le {V M M' N : ℝ}
    (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N) (hM' : M' ≤ 2 * M) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤
      16 * M * (1 + Real.log N) ^ 3 := by
  have hM_fl : 1 ≤ ⌊M⌋₊ := Nat.floor_pos.mpr hM1
  have hsub : Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hM_fl.trans hm.1.le, hm.2.trans (Nat.floor_mono hM')⟩
  have h2M_ge1 : 1 ≤ 2 * M := by linarith
  have hlog2M : 1 + Real.log (2 * M) ≤ 2 * (1 + Real.log N) := by
    have h1 : Real.log (2 * M) ≤ Real.log 2 + Real.log N :=
      (Real.log_le_log (by positivity) (by linarith)).trans_eq
        (Real.log_mul two_ne_zero (by positivity))
    linarith [half_lt_log_two_and_lt_one.2, Real.log_nonneg (by linarith : 1 ≤ N)]
  have hlog2M_nn : 0 ≤ 1 + Real.log (2 * M) :=
    add_nonneg zero_le_one (Real.log_nonneg h2M_ge1)
  calc ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2
      ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, ((m.divisors.card : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (ArithmeticFunction.abs_vaughanWeightB_le_card_divisors V m) 2
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ sq_nonneg _
    _ ≤ (2 * M) * (1 + Real.log (2 * M)) ^ 3 :=
        ArithmeticFunction.sum_Icc_card_divisors_sq_le h2M_ge1
    _ ≤ (2 * M) * (2 * (1 + Real.log N)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M 3) (by positivity)
    _ = 16 * M * (1 + Real.log N) ^ 3 := by ring

private lemma norm_dyadic_block_typeII_le {N M α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hM_lo : N ^ (2 / 5 : ℝ) ≤ M) (hM_hi : M < N / N ^ (2 / 5 : ℝ)) :
    ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊min (2 * M) (N / N ^ (2 / 5 : ℝ))⌋₊,
        (ArithmeticFunction.vaughanWeightB (N ^ (2 / 5 : ℝ)) m : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊N ^ (2 / 5 : ℝ)⌋₊ ⌊N / m⌋₊,
            (ArithmeticFunction.vonMangoldt r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ≤
      24 * (1 + Real.log N) ^ 3 * vinogradovMainTerm N q := by
  set U : ℝ := N ^ (2 / 5 : ℝ)
  set M' : ℝ := min (2 * M) (N / U)
  set L : ℝ := 1 + Real.log N
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set S_m : ℕ → ℂ := fun m ↦ ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
    (ArithmeticFunction.vonMangoldt r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
  have hM1 : 1 ≤ M := hU1.trans hM_lo
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hM_35 : M ≤ N ^ (3 / 5 : ℝ) := (div_rpow_two_fifths hN_pos ▸ hM_hi).le
  have hMN : M ≤ N := hM_35.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 / 5 : ℝ) ≤ 1))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set B : ℝ := ‖∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m : ℂ) * S_m m‖
  have hB_cs : B ^ 2 ≤
      (∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m) ^ 2) * ∑ m ∈ I_m, ‖S_m m‖ ^ 2 := by
    have htri : B ≤ ∑ m ∈ I_m, |ArithmeticFunction.vaughanWeightB U m| * ‖S_m m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I_m
      (fun m ↦ |ArithmeticFunction.vaughanWeightB U m|) (fun m ↦ ‖S_m m‖)
  have hfac1 : ∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m) ^ 2 ≤ 16 * M * L ^ 3 :=
    sum_Ioc_vaughanWeightB_sq_le hN hM1 hMN (min_le_left _ _)
  have hNM_gtU : U < N / M := by
    have hmul : M * U < N := (lt_div_iff₀ (zero_lt_one.trans_le hU1)).mp hM_hi
    exact (lt_div_iff₀ hM_pos).mpr (by linarith)
  have hNM_ge1 : 1 ≤ N / M := hU1.trans hNM_gtU.le
  set R : ℕ := ⌊N / M⌋₊
  have hR_pos : 1 ≤ R := Nat.floor_pos.mpr hNM_ge1
  have hR_le : (R : ℝ) ≤ N / M := Nat.floor_le (by positivity)
  have hvon_sq : ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.vonMangoldt r) ^ 2 ≤
      (N / M) * L ^ 2 := by
    have hlog_le : Real.log (N / M) ≤ L := by
      have h1 := Real.log_le_log (zero_lt_one.trans_le hNM_ge1) (div_le_self hN_pos.le hM1)
      dsimp [L]; linarith
    exact (ArithmeticFunction.sum_Icc_vonMangoldt_sq_le hNM_ge1).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hNM_ge1) hlog_le 2) (by positivity))
  have hcap_sum : 2 * M + 2 * ∑ h ∈ Finset.Icc 1 R, Real.expSumCap (2 * M) ((h : ℝ) * α) ≤
      24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L := by
    have hconst := sum_Icc_expSumCap_const_le hq hR_pos (by positivity : 0 ≤ 2 * M) hcop hα
    have hlogq : 1 + Real.log q ≤ L := by
      dsimp [L]; linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hqN]
    have hstep : ∑ h ∈ Finset.Icc 1 R, Real.expSumCap (2 * M) ((h : ℝ) * α) ≤
        (3 * (N / M) / q + 1) * (4 * M + 4 * q * L) := by
      refine hconst.trans (mul_le_mul (by gcongr) ?_ (by positivity) (by positivity))
      nlinarith [hq_pos]
    have hexpand : 2 * M + 2 * ((3 * (N / M) / q + 1) * (4 * M + 4 * q * L)) =
        24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp; ring
    linarith
  have hfac2 : ∑ m ∈ I_m, ‖S_m m‖ ^ 2 ≤
      ((N / M) * L ^ 2) * (24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L) := by
    refine (sum_Ioc_norm_sq_inner_stdExp_le hU1 hM1 (min_le_left _ _) hN_pos.le).trans ?_
    exact mul_le_mul hvon_sq hcap_sum
      (add_nonneg (by positivity)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦
          Real.expSumCap_nonneg (by positivity) _)))
      (by positivity)
  have hB_sq_544 : B ^ 2 ≤ 544 * L ^ 6 * (N ^ 2 / q + N ^ (8 / 5 : ℝ) + N * q) := by
    have hprod : B ^ 2 ≤
        (16 * M * L ^ 3) * (((N / M) * L ^ 2) *
          (24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L)) :=
      hB_cs.trans (mul_le_mul hfac1 hfac2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hsimp : (16 * M * L ^ 3) * (((N / M) * L ^ 2) *
          (24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L)) =
        384 * L ^ 5 * (N ^ 2 / q) + 384 * L ^ 6 * (N ^ 2 / M) +
          160 * L ^ 5 * (N * M) + 128 * L ^ 6 * (N * q) := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp; ring
    rw [hsimp] at hprod
    have hL56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have hN2M : N ^ 2 / M ≤ N ^ (8 / 5 : ℝ) :=
      (div_le_div_of_nonneg_left (sq_nonneg N) (zero_lt_one.trans_le hU1) hM_lo).trans_eq
        (sq_div_rpow_two_fifths hN_pos)
    have hNM_85 : N * M ≤ N ^ (8 / 5 : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_35 hN_pos.le).trans_eq (mul_rpow_three_fifths hN_pos)
    have h1 : 384 * L ^ 5 * (N ^ 2 / q) ≤ 384 * L ^ 6 * (N ^ 2 / q) := by gcongr
    have h2 : 384 * L ^ 6 * (N ^ 2 / M) ≤ 384 * L ^ 6 * N ^ (8 / 5 : ℝ) := by gcongr
    have h3 : 160 * L ^ 5 * (N * M) ≤ 160 * L ^ 6 * N ^ (8 / 5 : ℝ) :=
      ( (by gcongr : 160 * L ^ 5 * (N * M) ≤ 160 * L ^ 6 * (N * M)) ).trans (by gcongr)
    linarith [show 0 ≤ L ^ 6 * (N * q) by positivity, show 0 ≤ L ^ 6 * (N ^ 2 / q) by positivity]
  have hT_nn : 0 ≤ vinogradovMainTerm N q := vinogradovMainTerm_nonneg hN_pos.le q
  have hRHS_nn : 0 ≤ 24 * L ^ 3 * vinogradovMainTerm N q := by positivity
  have hB_sq_le : B ^ 2 ≤ (24 * L ^ 3 * vinogradovMainTerm N q) ^ 2 := by
    have hT_sq := sq_sum_le_vinogradovMainTerm_sq (q := q) hN_pos
    calc B ^ 2
        ≤ 544 * L ^ 6 * (N ^ 2 / q + N ^ (8 / 5 : ℝ) + N * q) := hB_sq_544
      _ ≤ 544 * L ^ 6 * (vinogradovMainTerm N q) ^ 2 := by gcongr
      _ ≤ 576 * L ^ 6 * (vinogradovMainTerm N q) ^ 2 := by
          nlinarith [show 0 ≤ L ^ 6 * (vinogradovMainTerm N q) ^ 2 by positivity]
      _ = (24 * L ^ 3 * vinogradovMainTerm N q) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m : ℂ) * S_m m)]

private lemma sum_Ioc_eq_sum_range_Ioc {E : Type*} [AddCommMonoid E]
    (a : ℕ → ℕ) (J : ℕ) (hmono : ∀ j < J, a j ≤ a (j + 1)) (g : ℕ → E) :
    ∑ m ∈ Finset.Ioc (a 0) (a J), g m =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (a j) (a (j + 1)), g m := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h0J : a 0 ≤ a J := by
      clear ih
      induction J with
      | zero => exact le_rfl
      | succ k ihk => exact (ihk fun j hj ↦ hmono j (by omega)).trans (hmono k (by omega))
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ hmono j (by omega)),
      ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc h0J (hmono J (by omega))]

private lemma norm_vaughanSumTypeII_stdExp_le {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖ArithmeticFunction.vaughanSumTypeII (N ^ (2 / 5 : ℝ)) (N ^ (2 / 5 : ℝ)) N
        (fun n ↦ stdExp (n * α))‖ ≤
      24 * (1 + Real.log N) ^ 4 * vinogradovMainTerm N q := by
  set U : ℝ := N ^ (2 / 5 : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN_gt1 : 1 < N := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  set J : ℕ := ⌊Real.log N / (5 * Real.log 2)⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j * U) (N / U)⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦
    Nat.floor_mono (min_le_min_right _
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))
  have hbnd0 : bnd 0 = ⌊U⌋₊ := by
    have hU_lt_NU : U < N / U := by
      rw [div_rpow_two_fifths hN_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by norm_num)
    simp only [bnd, pow_zero, one_mul, min_eq_left hU_lt_NU.le]
  have hbndJ : bnd J = ⌊N / U⌋₊ := by
    have hlt_J : Real.log N / (5 * Real.log 2) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : (1 / 5 : ℝ) * Real.log N < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right hlt_J (mul_pos (by norm_num : (0 : ℝ) < 5) hlog2_pos)
      rw [div_mul_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 5) hlog2_pos).ne'] at hmul
      linarith
    have hrpow_lt : N ^ (1 / 5 : ℝ) < (2 : ℝ) ^ J := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlog_lt
    have hNU_le : N / U ≤ (2 : ℝ) ^ J * U := by
      have hNU_eq : N / U = N ^ (1 / 5 : ℝ) * U := by
        rw [div_rpow_two_fifths hN_pos]; dsimp [U]; rw [← Real.rpow_add hN_pos]; norm_num
      rw [hNU_eq]
      exact mul_le_mul_of_nonneg_right hrpow_lt.le (by positivity)
    simp only [bnd, min_eq_right hNU_le]
  have hJ_le : (J : ℝ) ≤ 1 + Real.log N := by
    have hfl := Nat.floor_le (div_nonneg hlogN_pos.le (by positivity : 0 ≤ 5 * Real.log 2))
    have hdiv_le : Real.log N / (5 * Real.log 2) ≤ Real.log N :=
      div_le_self hlogN_pos.le (by linarith)
    dsimp [J]; push_cast; linarith
  have hT_nn := vinogradovMainTerm_nonneg hN_pos.le q
  set F : ℕ → ℂ := fun m ↦ (ArithmeticFunction.vaughanWeightB U m : ℂ) *
    ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
      (ArithmeticFunction.vonMangoldt r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)
  have hsplit := sum_Ioc_eq_sum_range_Ioc bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit
  rw [ArithmeticFunction.vaughanSumTypeII_eq_sum_mul]
  change ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊N / U⌋₊, F m‖ ≤ _
  rw [hsplit]
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ ≤
        24 * (1 + Real.log N) ^ 3 * vinogradovMainTerm N q := by
    intro j _
    set M : ℝ := (2 : ℝ) ^ j * U
    by_cases hM_lt : M < N / U
    · have hbnd_j : bnd j = ⌊M⌋₊ := by simp only [bnd, M, min_eq_left hM_lt.le]
      have hbnd_succ : bnd (j + 1) = ⌊min (2 * M) (N / U)⌋₊ := by
        simp only [bnd, M, pow_succ', mul_assoc]
      have hM_lo : U ≤ M := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
      rw [hbnd_j, hbnd_succ]
      exact norm_dyadic_block_typeII_le hN hq hqN hcop hα hM_lo hM_lt
    · push Not at hM_lt
      have hM_succ : N / U ≤ (2 : ℝ) ^ (j + 1) * U :=
        hM_lt.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity))
      have heq : bnd j = bnd (j + 1) := by
        simp only [bnd, M] at hM_lt ⊢
        rw [min_eq_right hM_lt, min_eq_right hM_succ]
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      positivity
  calc ‖∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖
      ≤ ∑ j ∈ Finset.range J, ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (24 * (1 + Real.log N) ^ 3 * vinogradovMainTerm N q) :=
        Finset.sum_le_sum hblock
    _ = (J : ℝ) * (24 * (1 + Real.log N) ^ 3 * vinogradovMainTerm N q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + Real.log N) * (24 * (1 + Real.log N) ^ 3 * vinogradovMainTerm N q) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 24 * (1 + Real.log N) ^ 4 * vinogradovMainTerm N q := by ring

/-! ### Vinogradov's prime exponential sum estimate and minor-arc bound -/

/-- **Vinogradov's Prime Exponential Sum Estimate**: for $N \ge 2$, any integer $q \ge 1$ and
coprime integer $a \in \mathbb{Z}$, and any $\alpha \in \mathbb{R}$ satisfying
$|\alpha - a/q| \le q^{-2}$, the prime exponential sum satisfies
$\bigl|\sum_{1 \le n \le N} \Lambda(n)\,e(n\alpha)\bigr| \le
75\,(1 + \log N)^4\,(N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2})$. -/
theorem norm_primeExpSum_le_of_rat_approx {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖primeExpSum N α‖ ≤
      75 * (1 + Real.log N) ^ 4 *
        (N * (q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (4 / 5 : ℝ) +
          N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL1 : 1 ≤ 1 + Real.log N := by linarith
  have hpos1 : 0 ≤ (1 + Real.log N) ^ 4 * (N * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by positivity
  have hpos2 : 0 ≤ (1 + Real.log N) ^ 4 * N ^ (4 / 5 : ℝ) := by positivity
  have hpos3 : 0 ≤ (1 + Real.log N) ^ 4 * (N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    positivity
  rcases lt_or_ge N (q : ℝ) with hNq | hqN
  · rw [primeExpSum_def]
    have htriv := norm_sum_Icc_vonMangoldt_stdExp_le hN1 α
    have hN_le : N ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      calc N = N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := (rpow_half_mul_self hN_pos.le).symm
        _ ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hNq.le (by norm_num))
              (by positivity)
    have hlog_le : Real.log N ≤ (1 + Real.log N) ^ 4 := by
      linarith [le_self_pow₀ hL1 (by norm_num : 4 ≠ 0)]
    have hprod : N * Real.log N ≤
        (N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (1 + Real.log N) ^ 4 :=
      mul_le_mul hN_le hlog_le hlogN_nn (by positivity)
    linarith
  · set U : ℝ := N ^ (2 / 5 : ℝ)
    have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
    set f : ℕ → ℂ := fun n ↦ stdExp (n * α)
    have hv := ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan hU1 hU1 hN1 f
    rw [primeExpSum_def]
    change ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤ _
    rw [hv]
    set z₀ : ℂ := ArithmeticFunction.vaughanSumZero U N f
    set z₁ : ℂ := ArithmeticFunction.vaughanSumTypeIOne U U N f
    set z₂ : ℂ := ArithmeticFunction.vaughanSumTypeITwo U N f
    set z₃ : ℂ := ArithmeticFunction.vaughanSumTypeII U U N f
    have htri : ‖z₀ - z₁ + z₂ + z₃‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
      linarith [norm_add_le (z₀ - z₁ + z₂) z₃, norm_add_le (z₀ - z₁) z₂, norm_sub_le z₀ z₁]
    have h0 := norm_vaughanSumZero_stdExp_le (α := α) hN
    have hI1 := norm_vaughanSumTypeIOne_stdExp_le hN hq hqN hcop hα
    have hI2 := norm_vaughanSumTypeITwo_stdExp_le hN hq hqN hcop hα
    have hII := norm_vaughanSumTypeII_stdExp_le hN hq hqN hcop hα
    dsimp only [vinogradovMainTerm] at hI1 hI2 hII
    linarith

/-- **Vinogradov's Minor-Arc Cancellation Bound**: for $N \ge 2$, $Q \ge 1$, $K > 2Q$, and any
frequency $\alpha \in \mathfrak{m}(Q, K)$ in `CircleMethod.minorArcs Q K`,
$\bigl|\sum_{1 \le n \le N} \Lambda(n)\,e(n\alpha)\bigr| \le
75\,(1 + \log N)^4\,(N Q^{-1/2} + N^{4/5} + N^{1/2} K^{1/2})$. -/
theorem norm_primeExpSum_le_of_mem_minorArcs {N K α : ℝ} {Q : ℕ}
    (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hK : 2 * (Q : ℝ) < K) (hα : α ∈ minorArcs Q K) :
    ‖primeExpSum N α‖ ≤
      75 * (1 + Real.log N) ^ 4 *
        (N * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (4 / 5 : ℝ) +
          N ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) := by
  obtain ⟨q, a, hcop, hQq, hqK, happrox⟩ := exists_rat_approx_of_mem_minorArcs hQ hK hα
  have hq : 1 ≤ q := hQ.trans hQq.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα_q : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hqK hq_pos.le
  have hrat := norm_primeExpSum_le_of_rat_approx hN hq hcop hα_q
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hqQ_rpow : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hQ_pos (Nat.cast_le.mpr hQq.le) (by norm_num)
  have hqK_rpow : (q : ℝ) ^ (1 / 2 : ℝ) ≤ K ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q) hqK (by norm_num)
  have hN_nn : 0 ≤ N := by positivity
  have hL_nn : 0 ≤ 75 * (1 + Real.log N) ^ 4 := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    positivity
  refine hrat.trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
  gcongr

/-- Non-vacuity witness: the parameters $(N, Q, K, \alpha) = (2, 1, 3, 1/2)$ satisfy
$2 \le N$, $1 \le Q$, $2Q < K$, and $\alpha \in \mathfrak{m}(Q, K)$ with strictly positive prime
exponential sum modulus `0 < ‖primeExpSum N α‖`, realizing the minor-arc cancellation bound of
`CircleMethod.norm_primeExpSum_le_of_mem_minorArcs`. -/
theorem exists_mem_minorArcs_norm_primeExpSum_le :
    ∃ (N : ℝ) (Q : ℕ) (K α : ℝ),
      2 ≤ N ∧ 1 ≤ Q ∧ 2 * (Q : ℝ) < K ∧ α ∈ minorArcs Q K ∧
        0 < ‖primeExpSum N α‖ ∧
        ‖primeExpSum N α‖ ≤
          75 * (1 + Real.log N) ^ 4 *
            (N * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (4 / 5 : ℝ) +
              N ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) := by
  have hmem : (1 / 2 : ℝ) ∈ minorArcs 1 3 := half_mem_minorArcs_one (by norm_num)
  have hval : primeExpSum 2 (1 / 2) = (Real.log 2 : ℂ) := by
    rw [primeExpSum_def]
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    have hset : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hfl, hset, Finset.sum_pair (by decide), ArithmeticFunction.vonMangoldt_apply_one,
      Complex.ofReal_zero, zero_mul, zero_add,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, stdExp_one, mul_one]
    norm_num
  have hpos : 0 < ‖primeExpSum 2 (1 / 2)‖ := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos one_lt_two)]
    exact Real.log_pos one_lt_two
  exact ⟨2, 1, 3, 1 / 2, le_rfl, le_rfl, by norm_num, hmem, hpos,
    norm_primeExpSum_le_of_mem_minorArcs le_rfl le_rfl (by norm_num) hmem⟩

end CircleMethod
