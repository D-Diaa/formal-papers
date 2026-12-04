module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum

/-!
# Vaughan's Identity and Bilinear Exponential-Sum Dispersion for Möbius

This module isolates Vaughan's algebraic identity for the Möbius function and the dyadic
Cauchy--Schwarz Type I and Type II dispersion estimates used in Davenport's minor-arc regime:

- **Vaughan decomposition of the Möbius function (`ArithmeticFunction.moebius_eq_vaughan_decomp`)**:
  in `ArithmeticFunction ℝ`, $\mu = 2 M_U - (M_U * M_U) * \mathbf{1} + R_U * b_U$ for every $U$.
- **Vaughan bilinear exponential-sum bound
  (`ArithmeticFunction.norm_sum_moebius_stdExp_vaughan_le`)**: for $x \ge 2$, $1 \le q \le x$,
  $(a, q) = 1$, and $|\alpha - a / q| \le q^{-2}$, bounds
  $\bigl\|\sum_{1 \le n \le x} \mu(n)\,e(n\alpha)\bigr\| \le
    146 (1 + \log x)^4 (x q^{-1/2} + x^{7/8} + x^{1/2} q^{1/2})$.

## Main declarations

- `ArithmeticFunction.moebius_eq_vaughan_decomp`
- `ArithmeticFunction.norm_sum_moebius_stdExp_vaughan_le`
-/

@[expose] public section

open Complex Finset Real
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-! ### Vaughan decomposition of the Möbius function -/

/-- Vaughan's algebraic identity for the Möbius function in `ArithmeticFunction ℝ`:
$\mu = 2 M_U - (M_U * M_U) * \mathbf{1} + R_U * b_U$ for every real cutoff $U \in \mathbb{R}$,
where $M_U$ is `moebiusTrunc U`, $R_U = \mu - M_U$ is `moebiusRem U`, and
$b_U = \mathbf{1} * R_U$ is `vaughanWeightB U`. -/
theorem moebius_eq_vaughan_decomp (U : ℝ) :
    (moebius : ArithmeticFunction ℝ) =
      2 • moebiusTrunc U - (moebiusTrunc U * moebiusTrunc U) * (zeta : ArithmeticFunction ℝ) +
        moebiusRem U * vaughanWeightB U := by
  have hzeta_moeb : (zeta : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ) = 1 :=
    coe_zeta_mul_coe_moebius
  rw [vaughanWeightB_def, moebiusRem_def, two_nsmul]
  linear_combination -((moebius : ArithmeticFunction ℝ) - 2 * moebiusTrunc U) * hzeta_moeb

/-! ### Elementary logarithmic, power, and finite-sum utilities -/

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

private lemma rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma div_rpow_quarter {x : ℝ} (hx : 0 < x) :
    x / x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
  refine (div_eq_iff (by positivity)).mpr ?_
  rw [← Real.rpow_add hx]
  norm_num

private lemma sq_div_rpow_quarter {x : ℝ} (hx : 0 < x) :
    x ^ 2 / x ^ (1 / 4 : ℝ) = x ^ (7 / 4 : ℝ) := by
  refine (div_eq_iff (by positivity)).mpr ?_
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  norm_num

private lemma mul_rpow_three_quarters {x : ℝ} (hx : 0 < x) :
    x * x ^ (3 / 4 : ℝ) = x ^ (7 / 4 : ℝ) := by
  nth_rw 1 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  norm_num

private lemma rpow_seven_eighths_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (7 / 8 : ℝ)) ^ 2 = x ^ (7 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma inv_le_rpow_neg_half {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ)⁻¹ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) (by norm_num)

private lemma natCast_le_rpow_half_mul {x : ℝ} {q : ℕ} (hqx : (q : ℝ) ≤ x) :
    (q : ℝ) ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc
    (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := (rpow_half_mul_self hq0).symm
    _ ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq0 hqx (by norm_num)) (by positivity)

private noncomputable def davenportMainTerm (x : ℝ) (q : ℕ) : ℝ :=
  x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (7 / 8 : ℝ) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)

private lemma davenportMainTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    0 ≤ davenportMainTerm x q := by
  dsimp only [davenportMainTerm]
  positivity

private lemma sq_sum_le_davenportMainTerm_sq {x : ℝ} {q : ℕ} (hx : 0 ≤ x) :
    x ^ 2 / (q : ℝ) + x ^ (7 / 4 : ℝ) + x * (q : ℝ) ≤ (davenportMainTerm x q) ^ 2 := by
  dsimp only [davenportMainTerm]
  set X₁ : ℝ := x * (q : ℝ) ^ (-(1 / 2 : ℝ))
  set X₂ : ℝ := x ^ (7 / 8 : ℝ)
  set X₃ : ℝ := x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
  have hX₁_nn : 0 ≤ X₁ := by positivity
  have hX₂_nn : 0 ≤ X₂ := by positivity
  have hX₃_nn : 0 ≤ X₃ := by positivity
  have hX₁_sq : X₁ ^ 2 = x ^ 2 / q := by
    dsimp [X₁]
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hX₂_sq : X₂ ^ 2 = x ^ (7 / 4 : ℝ) := rpow_seven_eighths_sq hx
  have hX₃_sq : X₃ ^ 2 = x * q := by
    dsimp [X₃]
    rw [mul_pow, sq (x ^ (1 / 2 : ℝ)), sq ((q : ℝ) ^ (1 / 2 : ℝ)),
      rpow_half_mul_self hx, rpow_half_mul_self (Nat.cast_nonneg q)]
  rw [← hX₁_sq, ← hX₂_sq, ← hX₃_sq]
  nlinarith

private lemma norm_sum_Ioc_nat_stdExp_le_expSumCap (a b : ℕ) {Y : ℝ}
    (hY : 0 ≤ Y) (hab : (b : ℝ) - (a : ℝ) ≤ Y) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc a b, CircleMethod.stdExp ((k : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
  by_cases hle : a ≤ b
  · have hbij : ∑ k ∈ Finset.Ioc a b, CircleMethod.stdExp ((k : ℝ) * β) =
        ∑ z ∈ Finset.Ioc (a : ℤ) (b : ℤ), CircleMethod.stdExp ((z : ℝ) * β) := by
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
    refine (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Int.ofNat_le.mpr hle) β).trans ?_
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact Real.expSumCap_mono_left hab β
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg hY β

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

private lemma sum_Icc_sum_divisorsAntidiagonal {M : Type*} [AddCommMonoid M]
    {X : ℝ} (hX : 0 ≤ X) (g : ℕ → ℕ → M) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ y ∈ n.divisorsAntidiagonal, g y.1 y.2 =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 ⌊X / d⌋₊, g d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨⟨_, hnX⟩, hdk, hn0⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hdX : d ≤ ⌊X⌋₊ := (hdk ▸ Nat.le_mul_of_pos_right d hk0).trans hnX
    have hkX : k ≤ ⌊X / d⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr ?_)
      calc
        (d : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast hdk
        _ ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr hnX
        _ ≤ X := Nat.floor_le hX
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdX⟩, Finset.mem_Icc.mpr ⟨hk0, hkX⟩⟩
  · rintro ⟨d, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, hk1, hkX⟩
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdkX : d * k ≤ ⌊X⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      refine (le_div_iff₀' (Nat.cast_pos.mpr hd1)).mp ?_
      exact (Nat.cast_le.mpr hkX).trans (Nat.floor_le (div_nonneg hX (Nat.cast_nonneg d)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdkX⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hdk_pos⟩⟩
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨d, k⟩ _
    rfl
  · rintro ⟨n, d, k⟩ _
    rfl

private lemma sum_Icc_conv_mul_eq {x : ℝ} (hx : 0 ≤ x)
    (u v : ArithmeticFunction ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((u * v) n : ℝ) : ℂ) * f n =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (u d : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, (v k : ℂ) * f (d * k) := by
  calc
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((u * v) n : ℝ) : ℂ) * f n
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ∑ y ∈ n.divisorsAntidiagonal, (u y.1 : ℂ) * ((v y.2 : ℂ) * f (y.1 * y.2)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Complex.ofReal_mul, mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hy).1]
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊,
          (u d : ℂ) * ((v k : ℂ) * f (d * k)) :=
        sum_Icc_sum_divisorsAntidiagonal hx (fun d k ↦ (u d : ℂ) * ((v k : ℂ) * f (d * k)))
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (u d : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, (v k : ℂ) * f (d * k) := by
        refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm

private lemma two_nsmul_moebiusTrunc_apply (U : ℝ) (n : ℕ) :
    (2 • moebiusTrunc U) n = 2 * moebiusTrunc U n := by
  rw [two_nsmul, add_apply, two_mul]


private lemma norm_sum_two_smul_moebiusTrunc_le {x : ℝ} (hx : 2 ≤ x) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (((2 • moebiusTrunc (x ^ (1 / 4 : ℝ))) n : ℝ) : ℂ) *
          CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      2 * x ^ (1 / 4 : ℝ) := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  have hU_nn : 0 ≤ U := by positivity
  have hU_le : U ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hsub : Finset.Icc 1 ⌊U⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hU_le)
  have hrew : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        (((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) := by
    refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hn hnot
    have hn_gt : ⌊U⌋₊ < n := lt_of_not_ge (fun h ↦ hnot ⟨hn.1, h⟩)
    have hnU : ¬ (n : ℝ) ≤ U :=
      not_le.mpr ((Nat.lt_floor_add_one U).trans_le (by exact_mod_cast hn_gt))
    rw [two_nsmul_moebiusTrunc_apply, moebiusTrunc_apply, ite_eq_right hnU, mul_zero,
      Complex.ofReal_zero, zero_mul]
  rw [hrew]
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        (((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
          ‖(((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊U⌋₊, (2 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one,
          two_nsmul_moebiusTrunc_apply, abs_mul, abs_of_pos two_pos, moebiusTrunc_apply]
        split_ifs
        · have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
          linarith
        · norm_num
    _ = 2 * (⌊U⌋₊ : ℝ) := by simp [mul_comm]
    _ ≤ 2 * U := mul_le_mul_of_nonneg_left (Nat.floor_le hU_nn) zero_le_two

private lemma moebiusTrunc_sq_eq_zero_of_gt {U : ℝ} (hU : 0 ≤ U) {d : ℕ} (hd : U ^ 2 < (d : ℝ)) :
    (moebiusTrunc U * moebiusTrunc U) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [moebiusTrunc_apply, moebiusTrunc_apply]
  split_ifs with h1 h2
  · exfalso
    have hmul : (d : ℝ) = (y.1 : ℝ) * (y.2 : ℝ) := by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hy).1.symm
    have hle : (y.1 : ℝ) * (y.2 : ℝ) ≤ U * U :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) hU
    linarith [sq U]
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

private lemma abs_moebiusTrunc_sq_le_card_divisors (U : ℝ) (d : ℕ) :
    |(moebiusTrunc U * moebiusTrunc U) d| ≤ (d.divisors.card : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc
    |∑ y ∈ d.divisorsAntidiagonal, moebiusTrunc U y.1 * moebiusTrunc U y.2|
      ≤ ∑ y ∈ d.divisorsAntidiagonal, |moebiusTrunc U y.1 * moebiusTrunc U y.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ d.divisorsAntidiagonal, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ by
        rw [abs_mul]
        have hb : ∀ k : ℕ, |moebiusTrunc U k| ≤ 1 := fun k ↦ by
          rw [moebiusTrunc_apply]
          split_ifs
          · exact_mod_cast abs_moebius_le_one (n := k)
          · norm_num
        exact (mul_le_mul (hb y.1) (hb y.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = (d.divisorsAntidiagonal.card : ℝ) := by simp
    _ = (d.divisors.card : ℝ) := by
        rw [← Nat.map_div_left_divisors, Finset.card_map]

private lemma typeI_conv_zeta_eq {x : ℝ} (hx : 2 ≤ x) (α : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((((moebiusTrunc (x ^ (1 / 4 : ℝ)) * moebiusTrunc (x ^ (1 / 4 : ℝ))) *
          (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
          CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ d ∈ Finset.Ioc 0 ⌊x ^ (1 / 2 : ℝ)⌋₊,
        ((moebiusTrunc (x ^ (1 / 4 : ℝ)) * moebiusTrunc (x ^ (1 / 4 : ℝ))) d : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α) := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  rw [sum_Icc_conv_mul_eq hx0]
  have hinner : ∀ d : ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊,
          ((zeta : ArithmeticFunction ℝ) k : ℂ) * CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α)) =
        ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α) := fun d ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [natCoe_apply, zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1), Nat.cast_one,
        Complex.ofReal_one, one_mul]
  simp_rw [hinner]
  have hle : ⌊x ^ (1 / 2 : ℝ)⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_mono (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hIoc : Finset.Ioc 0 ⌊x ^ (1 / 2 : ℝ)⌋₊ = Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ)⌋₊ := by
    ext d; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hd hnot
  have hgt : ⌊x ^ (1 / 2 : ℝ)⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
  have hd_gt : U ^ 2 < (d : ℝ) := by
    rw [rpow_quarter_sq hx0]
    exact (Nat.lt_floor_add_one (x ^ (1 / 2 : ℝ))).trans_le (by exact_mod_cast hgt)
  rw [moebiusTrunc_sq_eq_zero_of_gt (by positivity) hd_gt, Complex.ofReal_zero, zero_mul]

private lemma norm_dyadic_block_typeI_le {x D α : ℝ} {q : ℕ} {a : ℤ}
    (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hD_lo : 1 / 2 ≤ D) (hD_hi : D < x ^ (1 / 2 : ℝ)) :
    ‖∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊min (2 * D) (x ^ (1 / 2 : ℝ))⌋₊,
        ((moebiusTrunc (x ^ (1 / 4 : ℝ)) * moebiusTrunc (x ^ (1 / 4 : ℝ))) d : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α)‖ ≤
      40 * (1 + Real.log x) ^ 3 * davenportMainTerm x q := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  set M' : ℝ := min (2 * D) (x ^ (1 / 2 : ℝ))
  set I_d : Finset ℕ := Finset.Ioc ⌊D⌋₊ ⌊M'⌋₊
  set L : ℝ := 1 + Real.log x
  have hx_pos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hD_pos : 0 < D := by linarith
  have h2D1 : 1 ≤ 2 * D := by linarith
  have hx_half1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM'_ge1 : 1 ≤ M' := le_min h2D1 hx_half1
  set M : ℕ := ⌊M'⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hM'_ge1
  have hM_le_2D : (M : ℝ) ≤ 2 * D := (Nat.floor_le (by positivity)).trans (min_le_left _ _)
  have hM_le_2x : (M : ℝ) ≤ 2 * x := by
    have hxh : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hlog2x : 1 + Real.log (2 * x) ≤ 2 * L := by
    have h1 : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul two_ne_zero hx_pos.ne'
    dsimp [L]
    linarith [half_lt_log_two_and_lt_one.2]
  have hI_sub_2D : I_d ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := fun d hd ↦ by
    rw [Finset.mem_Ioc] at hd
    exact Finset.mem_Icc.mpr ⟨by omega,
      hd.2.trans (Nat.floor_mono (min_le_left _ _))⟩
  have hI_sub_M : I_d ⊆ Finset.Icc 1 M := fun d hd ↦ by
    rw [Finset.mem_Ioc] at hd
    exact Finset.mem_Icc.mpr ⟨by omega, hd.2⟩
  set B : ℝ := ‖∑ d ∈ I_d, ((moebiusTrunc U * moebiusTrunc U) d : ℂ) *
    ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α)‖
  have hinner_cap : ∀ d : ℕ,
      ‖∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α)‖ ≤
        Real.expSumCap (x / d) ((d : ℝ) * α) := fun d ↦ by
    have hIcc : Finset.Icc 1 ⌊x / d⌋₊ = Finset.Ioc 0 ⌊x / d⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hrew : ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α) =
        ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, CircleMethod.stdExp ((k : ℝ) * ((d : ℝ) * α)) := by
      rw [hIcc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring_nf
    rw [hrew]
    refine norm_sum_Ioc_nat_stdExp_le_expSumCap 0 ⌊x / d⌋₊
      (div_nonneg hx_pos.le (Nat.cast_nonneg d)) ?_ _
    simpa using Nat.floor_le (div_nonneg hx_pos.le (Nat.cast_nonneg d))
  have hB_tri : B ≤ ∑ d ∈ I_d, (d.divisors.card : ℝ) * Real.expSumCap (x / d) ((d : ℝ) * α) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_moebiusTrunc_sq_le_card_divisors U d) (hinner_cap d)
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hB_cs : B ^ 2 ≤
      (∑ d ∈ I_d, ((d.divisors.card : ℝ) ^ 2)) *
        ∑ d ∈ I_d, (Real.expSumCap (x / d) ((d : ℝ) * α)) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hB_tri 2).trans ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq I_d (fun d ↦ (d.divisors.card : ℝ))
      (fun d ↦ Real.expSumCap (x / d) ((d : ℝ) * α))
  have hfac1 : ∑ d ∈ I_d, ((d.divisors.card : ℝ) ^ 2) ≤ 16 * D * L ^ 3 := by
    have hlog2D : 1 + Real.log (2 * D) ≤ 2 * L := by
      have hx_half_le : x ^ (1 / 2 : ℝ) ≤ x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have h2Dx : 2 * D ≤ 2 * x := by linarith [hD_hi, hx_half_le]
      exact (add_le_add_right (Real.log_le_log (by positivity) h2Dx) 1).trans hlog2x
    calc
      ∑ d ∈ I_d, ((d.divisors.card : ℝ) ^ 2)
        ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * D⌋₊, ((d.divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_sub_2D fun _ _ _ ↦ sq_nonneg _
      _ ≤ (2 * D) * (1 + Real.log (2 * D)) ^ 3 := sum_Icc_card_divisors_sq_le h2D1
      _ ≤ (2 * D) * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg h2D1)) hlog2D 3)
          (by positivity)
      _ = 16 * D * L ^ 3 := by ring
  have hsum_sq_cap : ∑ d ∈ I_d, (Real.expSumCap (x / d) ((d : ℝ) * α)) ^ 2 ≤
      (x / D) * ∑ d ∈ Finset.Icc 1 M, Real.expSumCap (x / d) ((d : ℝ) * α) := by
    have hpt : ∀ d ∈ I_d,
        (Real.expSumCap (x / d) ((d : ℝ) * α)) ^ 2 ≤
          (x / D) * Real.expSumCap (x / d) ((d : ℝ) * α) := by
      intro d hd
      rw [Finset.mem_Ioc] at hd
      have hd_gt : D < (d : ℝ) := (Nat.lt_floor_add_one D).trans_le (by exact_mod_cast hd.1)
      have hcap_le : Real.expSumCap (x / d) ((d : ℝ) * α) ≤ x / D :=
        (Real.expSumCap_le_left (x / d) _).trans
          (div_le_div_of_nonneg_left hx_pos.le hD_pos hd_gt.le)
      rw [sq]
      exact mul_le_mul_of_nonneg_right hcap_le
        (Real.expSumCap_nonneg (div_nonneg hx_pos.le (Nat.cast_nonneg d)) _)
    calc
      ∑ d ∈ I_d, (Real.expSumCap (x / d) ((d : ℝ) * α)) ^ 2
        ≤ ∑ d ∈ I_d, (x / D) * Real.expSumCap (x / d) ((d : ℝ) * α) := Finset.sum_le_sum hpt
      _ = (x / D) * ∑ d ∈ I_d, Real.expSumCap (x / d) ((d : ℝ) * α) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (x / D) * ∑ d ∈ Finset.Icc 1 M, Real.expSumCap (x / d) ((d : ℝ) * α) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hx_pos.le hD_pos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg hI_sub_M fun d _ _ ↦
            Real.expSumCap_nonneg (div_nonneg hx_pos.le (Nat.cast_nonneg d)) _
  have hdiv_cap := CircleMethod.sum_Icc_expSumCap_div_le hq hM1 hx1 hcop hα
  have hlogM : 1 + Real.log M ≤ 2 * L :=
    (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hM1) hM_le_2x) 1).trans hlog2x
  have hlogq : 1 + Real.log q ≤ L := by
    dsimp [L]; linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hqx]
  have hM_lt : 24 * (M : ℝ) ≤ 48 * x ^ (1 / 2 : ℝ) := by linarith
  have hdiv_cap2 : ∑ d ∈ Finset.Icc 1 M, Real.expSumCap (x / d) ((d : ℝ) * α) ≤
      2 * L ^ 2 * (20 * x / q + 48 * x ^ (1 / 2 : ℝ) + 14 * q) := by
    refine hdiv_cap.trans ?_
    have hlogM_nn : 0 ≤ 1 + Real.log M :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hM1))
    have hlogq_nn : 0 ≤ 1 + Real.log q :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq))
    calc
      (20 * x / q + 24 * (M : ℝ) + 14 * q) * (1 + Real.log M) * (1 + Real.log q)
        ≤ (20 * x / q + 48 * x ^ (1 / 2 : ℝ) + 14 * q) * (2 * L) * L := by gcongr
      _ = 2 * L ^ 2 * (20 * x / q + 48 * x ^ (1 / 2 : ℝ) + 14 * q) := by ring
  have hB_sq_le : B ^ 2 ≤ (40 * L ^ 3 * davenportMainTerm x q) ^ 2 := by
    have hfac2 : ∑ d ∈ I_d, (Real.expSumCap (x / d) ((d : ℝ) * α)) ^ 2 ≤
        (x / D) * (2 * L ^ 2 * (20 * x / q + 48 * x ^ (1 / 2 : ℝ) + 14 * q)) :=
      hsum_sq_cap.trans (mul_le_mul_of_nonneg_left hdiv_cap2 (by positivity))
    have hprod : B ^ 2 ≤
        (16 * D * L ^ 3) *
          ((x / D) * (2 * L ^ 2 * (20 * x / q + 48 * x ^ (1 / 2 : ℝ) + 14 * q))) :=
      hB_cs.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity))
    have hsimp : (16 * D * L ^ 3) *
          ((x / D) * (2 * L ^ 2 * (20 * x / q + 48 * x ^ (1 / 2 : ℝ) + 14 * q))) =
        32 * L ^ 5 * (20 * (x ^ 2 / q) + 48 * (x * x ^ (1 / 2 : ℝ)) + 14 * (x * q)) := by
      field_simp [hD_pos.ne']
      ring
    rw [hsimp] at hprod
    have hL56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have hx32_le : x * x ^ (1 / 2 : ℝ) ≤ x ^ (7 / 4 : ℝ) := by
      have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      calc
        x * x ^ (1 / 2 : ℝ) ≤ x * x ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 hx_pos.le
        _ = x ^ (7 / 4 : ℝ) := mul_rpow_three_quarters hx_pos
    have hterm_nn : 0 ≤ 20 * (x ^ 2 / q) + 48 * (x * x ^ (1 / 2 : ℝ)) + 14 * (x * q) := by
      positivity
    have hpoly : 32 * L ^ 5 * (20 * (x ^ 2 / q) + 48 * (x * x ^ (1 / 2 : ℝ)) + 14 * (x * q)) ≤
        1536 * L ^ 6 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q) := by
      calc
        32 * L ^ 5 * (20 * (x ^ 2 / q) + 48 * (x * x ^ (1 / 2 : ℝ)) + 14 * (x * q))
          ≤ 32 * L ^ 6 * (48 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q)) := by
            refine mul_le_mul (by gcongr) ?_ hterm_nn (by positivity)
            linarith [show 0 ≤ x ^ 2 / (q : ℝ) by positivity, show 0 ≤ x * (q : ℝ) by positivity]
        _ = 1536 * L ^ 6 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q) := by ring
    have hT_sq := sq_sum_le_davenportMainTerm_sq (q := q) hx_pos.le
    calc
      B ^ 2 ≤ 1536 * L ^ 6 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q) := hprod.trans hpoly
      _ ≤ 1536 * L ^ 6 * (davenportMainTerm x q) ^ 2 := by gcongr
      _ ≤ 1600 * L ^ 6 * (davenportMainTerm x q) ^ 2 := by
          gcongr
          norm_num
      _ = (40 * L ^ 3 * davenportMainTerm x q) ^ 2 := by ring
  have hRHS_nn : 0 ≤ 40 * L ^ 3 * davenportMainTerm x q := by
    have := davenportMainTerm_nonneg hx_pos.le q
    positivity
  exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn hB_sq_le

private lemma norm_typeI_sum_le {x α : ℝ} {q : ℕ} {a : ℤ}
    (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((((moebiusTrunc (x ^ (1 / 4 : ℝ)) * moebiusTrunc (x ^ (1 / 4 : ℝ))) *
          (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
          CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      120 * (1 + Real.log x) ^ 4 * davenportMainTerm x q := by
  have hx_pos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set J : ℕ := ⌊Real.log (2 * x) / Real.log 2⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j / 2) (x ^ (1 / 2 : ℝ))⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦
    Nat.floor_mono (min_le_min_right _ (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) zero_le_two))
  have hbnd0 : bnd 0 = 0 := by
    have hhalf_le : (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_rpow hx1 (by norm_num))
    simp only [bnd, pow_zero, min_eq_left hhalf_le]
    norm_num
  have hbndJ : bnd J = ⌊x ^ (1 / 2 : ℝ)⌋₊ := by
    have hlt_J : Real.log (2 * x) / Real.log 2 < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log (2 * x) < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlog2_pos).mp hlt_J
    have h2x_lt : 2 * x < (2 : ℝ) ^ J :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    have hxh_le : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hxh_2J : x ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ J / 2 := by linarith
    simp only [bnd, min_eq_right hxh_2J]
  have hJ_le : (J : ℝ) ≤ 3 * (1 + Real.log x) := by
    have hfl := Nat.floor_le
      (div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2 * x)) hlog2_pos.le)
    have hlog2x : Real.log (2 * x) ≤ 1 + Real.log x := by
      rw [Real.log_mul two_ne_zero hx_pos.ne']
      linarith [half_lt_log_two_and_lt_one.2]
    have hdiv_le : Real.log (2 * x) / Real.log 2 ≤ 2 * (1 + Real.log x) := by
      have h1 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [Real.log_nonneg hx1]
    have h1L : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
    dsimp [J]; push_cast; linarith
  set F : ℕ → ℂ := fun d ↦
    ((moebiusTrunc (x ^ (1 / 4 : ℝ)) * moebiusTrunc (x ^ (1 / 4 : ℝ))) d : ℂ) *
      ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α)
  rw [typeI_conv_zeta_eq hx α]
  have hsplit := sum_Ioc_eq_sum_range_Ioc bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit
  change ‖∑ d ∈ Finset.Ioc 0 ⌊x ^ (1 / 2 : ℝ)⌋₊, F d‖ ≤ _
  rw [hsplit]
  have hT_nn := davenportMainTerm_nonneg hx_pos.le q
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ d ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F d‖ ≤
        40 * (1 + Real.log x) ^ 3 * davenportMainTerm x q := by
    intro j _
    set D : ℝ := (2 : ℝ) ^ j / 2
    have hD_lo : 1 / 2 ≤ D := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      dsimp [D]; linarith
    by_cases hD_lt : D < x ^ (1 / 2 : ℝ)
    · have hbnd_j : bnd j = ⌊D⌋₊ := by simp only [bnd, D, min_eq_left hD_lt.le]
      have hbnd_succ : bnd (j + 1) = ⌊min (2 * D) (x ^ (1 / 2 : ℝ))⌋₊ := by
        simp only [bnd, D]
        congr 2
        ring
      rw [hbnd_j, hbnd_succ]
      exact norm_dyadic_block_typeI_le hx hq hqx hcop hα hD_lo hD_lt
    · push Not at hD_lt
      have hD_succ : x ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) / 2 := by
        have h1 : D ≤ (2 : ℝ) ^ (j + 1) / 2 := by
          dsimp [D]
          rw [pow_succ']
          linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
        exact hD_lt.trans h1
      have heq : bnd j = bnd (j + 1) := by
        simp only [bnd, D] at hD_lt ⊢
        rw [min_eq_right hD_lt, min_eq_right hD_succ]
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      have : 0 ≤ Real.log x := Real.log_nonneg hx1
      positivity
  calc
    ‖∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F d‖
      ≤ ∑ j ∈ Finset.range J, ‖∑ d ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F d‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (40 * (1 + Real.log x) ^ 3 * davenportMainTerm x q) :=
        Finset.sum_le_sum hblock
    _ = (J : ℝ) * (40 * (1 + Real.log x) ^ 3 * davenportMainTerm x q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * (1 + Real.log x)) * (40 * (1 + Real.log x) ^ 3 * davenportMainTerm x q) :=
        mul_le_mul_of_nonneg_right hJ_le (by
          have : 0 ≤ Real.log x := Real.log_nonneg hx1; positivity)
    _ = 120 * (1 + Real.log x) ^ 4 * davenportMainTerm x q := by ring

private lemma typeII_conv_eq {x : ℝ} (hx : 2 ≤ x) (α : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (((moebiusRem (x ^ (1 / 4 : ℝ)) * vaughanWeightB (x ^ (1 / 4 : ℝ))) n : ℝ) : ℂ) *
          CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ m ∈ Finset.Ioc ⌊x ^ (1 / 4 : ℝ)⌋₊ ⌊x / x ^ (1 / 4 : ℝ)⌋₊,
        (vaughanWeightB (x ^ (1 / 4 : ℝ)) m : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊x ^ (1 / 4 : ℝ)⌋₊ ⌊x / m⌋₊,
            (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α) := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  have hUfl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU1
  rw [mul_comm (moebiusRem U) (vaughanWeightB U), sum_Icc_conv_mul_eq hx0]
  have hinner : ∀ m : ℕ,
      (∑ r ∈ Finset.Icc 1 ⌊x / m⌋₊,
          (moebiusRem U r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)) =
        ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
          (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α) := fun m ↦ by
    have hsub : Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊ ⊆ Finset.Icc 1 ⌊x / m⌋₊ := fun r hr ↦ by
      rw [Finset.mem_Ioc] at hr
      exact Finset.mem_Icc.mpr ⟨hUfl.trans hr.1.le, hr.2⟩
    refine (Finset.sum_subset hsub fun r hr hnot ↦ ?_).symm.trans ?_
    · rw [Finset.mem_Icc] at hr
      rw [Finset.mem_Ioc] at hnot
      have hrU : r ≤ ⌊U⌋₊ := le_of_not_gt (fun h ↦ hnot ⟨h, hr.2⟩)
      have hle : ¬ U < (r : ℝ) := not_lt.mpr ((Nat.cast_le.mpr hrU).trans (Nat.floor_le hU0))
      rw [moebiusRem_apply, ite_eq_right hle, Complex.ofReal_zero, zero_mul]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ioc] at hr
      have hgt : U < (r : ℝ) := (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast hr.1)
      rw [moebiusRem_apply, ite_eq_left hgt, Complex.ofReal_intCast]
  simp_rw [hinner]
  have houter : Finset.Ioc ⌊U⌋₊ ⌊x / U⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hUfl.trans hm.1.le,
      hm.2.trans (Nat.floor_mono (div_le_self hx0 hU1))⟩
  refine (Finset.sum_subset houter fun m hm hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_Ioc] at hnot
  rcases le_or_gt m ⌊U⌋₊ with hmU | hmU
  · have hle : (m : ℝ) ≤ U := (Nat.cast_le.mpr hmU).trans (Nat.floor_le hU0)
    rw [vaughanWeightB_eq_zero_of_le hle, Complex.ofReal_zero, zero_mul]
  · have hmxU : ⌊x / U⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hmU, h⟩)
    have hgt : x / U < (m : ℝ) :=
      (Nat.lt_floor_add_one (x / U)).trans_le (by exact_mod_cast hmxU)
    have hx_lt : x < (m : ℝ) * U := (div_lt_iff₀ (zero_lt_one.trans_le hU1)).mp hgt
    have hxm_lt : x / (m : ℝ) < U := (div_lt_iff₀' (Nat.cast_pos.mpr hm.1)).mpr hx_lt
    have hfl_le : ⌊x / m⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hxm_lt.le
    rw [Finset.Ioc_eq_empty_of_le hfl_le, Finset.sum_empty, mul_zero]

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
  calc
    ∑ r₁ ∈ S, ∑ r₂ ∈ S, f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α)
      ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := hamgm
    _ ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * (Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α)) :=
        Finset.sum_le_sum fun r₁ hr₁ ↦ mul_le_mul_of_nonneg_left (hrow r₁ hr₁) (sq_nonneg _)
    _ = (∑ r ∈ S, f r ^ 2) * (Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α)) :=
        (Finset.sum_mul _ _ _).symm

private lemma sum_Ioc_norm_sq_inner_moebius_le {U M M' x α : ℝ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hx : 0 ≤ x) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
          (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 ≤
      (x / M) *
        (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊x / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) := by
  let μ_abs : ℕ → ℝ := fun r ↦ |(moebius r : ℝ)|
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set J_r : Finset ℕ := Finset.Ioc ⌊U⌋₊ ⌊x / M⌋₊
  have hU_fl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hfilt_eq : ∀ m ∈ I_m,
      Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊ = J_r.filter (fun r : ℕ ↦ m ≤ ⌊x / (r : ℝ)⌋₊) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm_gt : M < (m : ℝ) := (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast hm.1)
    have hm_pos : (0 : ℝ) < m := hM_pos.trans hm_gt
    ext r
    simp only [J_r, Finset.mem_Ioc, Finset.mem_filter]
    constructor
    · rintro ⟨hrU, hrm⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (r : ℝ) * (m : ℝ) ≤ x :=
        (le_div_iff₀ hm_pos).mp
          ((Nat.cast_le.mpr hrm).trans (Nat.floor_le (div_nonneg hx hm_pos.le)))
      exact ⟨⟨hrU, hrm.trans (Nat.floor_mono (div_le_div_of_nonneg_left hx hM_pos hm_gt.le))⟩,
        Nat.le_floor ((le_div_iff₀ hr_pos).mpr (by linarith))⟩
    · rintro ⟨⟨hrU, _⟩, hm_le⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (m : ℝ) * (r : ℝ) ≤ x :=
        (le_div_iff₀ hr_pos).mp
          ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le (div_nonneg hx hr_pos.le)))
      exact ⟨hrU, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by linarith))⟩
  have hsq_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrewrite :
      ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
          (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 =
        ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, (moebius r₁ : ℝ) * (moebius r₂ : ℝ) *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊x / (r₁ : ℝ)⌋₊ ⌊x / (r₂ : ℝ)⌋₊)),
            CircleMethod.stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re := by
    have hterm : ∀ m ∈ I_m,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
            (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 =
          ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r,
            if m ≤ ⌊x / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊x / (r₂ : ℝ)⌋₊ then
              (moebius r₁ : ℝ) * (moebius r₂ : ℝ) *
                (CircleMethod.stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re
            else 0 := by
      intro m hm
      rw [hfilt_eq m hm, hsq_re, Finset.sum_filter, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      by_cases h1 : m ≤ ⌊x / (r₁ : ℝ)⌋₊ <;> by_cases h2 : m ≤ ⌊x / (r₂ : ℝ)⌋₊
      · have hstar_real : star (moebius r₂ : ℂ) = (moebius r₂ : ℂ) := by simp
        simp only [h1, h2, and_self, ↓reduceIte, star_mul', hstar_real,
          CircleMethod.star_stdExp]
        have hexp :
            ((moebius r₁ : ℂ) * CircleMethod.stdExp (((m * r₁ : ℕ) : ℝ) * α)) *
              ((moebius r₂ : ℂ) * CircleMethod.stdExp (-(((m * r₂ : ℕ) : ℝ) * α))) =
            (((moebius r₁ : ℝ) * (moebius r₂ : ℝ) : ℝ) : ℂ) *
              CircleMethod.stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α)) := by
          calc
            ((moebius r₁ : ℂ) * CircleMethod.stdExp (((m * r₁ : ℕ) : ℝ) * α)) *
                ((moebius r₂ : ℂ) * CircleMethod.stdExp (-(((m * r₂ : ℕ) : ℝ) * α)))
              = (((moebius r₁ : ℝ) * (moebius r₂ : ℝ) : ℝ) : ℂ) *
                  (CircleMethod.stdExp (((m * r₁ : ℕ) : ℝ) * α) *
                    CircleMethod.stdExp (-(((m * r₂ : ℕ) : ℝ) * α))) := by
                push_cast; ring
            _ = (((moebius r₁ : ℝ) * (moebius r₂ : ℝ) : ℝ) : ℂ) *
                  CircleMethod.stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α)) := by
                rw [← CircleMethod.stdExp_add]; congr 2; push_cast; ring
        rw [hexp, Complex.re_ofReal_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt_m : I_m.filter (fun m : ℕ ↦ m ≤ ⌊x / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊x / (r₂ : ℝ)⌋₊) =
        Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊x / (r₁ : ℝ)⌋₊ ⌊x / (r₂ : ℝ)⌋₊)) := by
      ext m; simp only [I_m, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; tauto
    rw [hfilt_m, ← Finset.mul_sum, ← Complex.re_sum]
  change ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
    (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 ≤ _
  rw [hrewrite]
  have h2M_nn : 0 ≤ 2 * M := by positivity
  have hinner_cap : ∀ r₁ r₂ : ℕ,
      |(∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊x / (r₁ : ℝ)⌋₊ ⌊x / (r₂ : ℝ)⌋₊)),
          CircleMethod.stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re| ≤
        Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
    intro r₁ r₂
    set B : ℕ := min ⌊M'⌋₊ (min ⌊x / (r₁ : ℝ)⌋₊ ⌊x / (r₂ : ℝ)⌋₊)
    have hB_le : (B : ℝ) - (⌊M⌋₊ : ℝ) ≤ 2 * M := by
      have h1 : (B : ℝ) ≤ 2 * M :=
        (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.floor_mono hM'))).trans
          (Nat.floor_le h2M_nn)
      linarith [Nat.lt_floor_add_one M]
    exact (Complex.abs_re_le_norm _).trans
      (norm_sum_Ioc_nat_stdExp_le_expSumCap ⌊M⌋₊ B h2M_nn hB_le _)
  have hsub_J : J_r ⊆ Finset.Icc 1 ⌊x / M⌋₊ := fun r hr ↦
    Finset.mem_Icc.mpr ⟨hU_fl.trans (Finset.mem_Ioc.mp hr).1.le, (Finset.mem_Ioc.mp hr).2⟩
  have hμ_sum : ∑ r ∈ Finset.Icc 1 ⌊x / M⌋₊, (μ_abs r) ^ 2 ≤ x / M := by
    calc
      ∑ r ∈ Finset.Icc 1 ⌊x / M⌋₊, (μ_abs r) ^ 2
        ≤ ∑ _r ∈ Finset.Icc 1 ⌊x / M⌋₊, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          dsimp [μ_abs]
          have h1 : |(moebius r : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := r)
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow 2)
      _ = (⌊x / M⌋₊ : ℝ) := by simp
      _ ≤ x / M := Nat.floor_le (div_nonneg hx hM_pos.le)
  have hcap_sum_nn : 0 ≤ 2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊x / M⌋₊,
      Real.expSumCap (2 * M) ((h : ℝ) * α) := by
    exact add_nonneg h2M_nn (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦
      Real.expSumCap_nonneg h2M_nn _))
  calc
    ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, (moebius r₁ : ℝ) * (moebius r₂ : ℝ) *
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊x / (r₁ : ℝ)⌋₊ ⌊x / (r₂ : ℝ)⌋₊)),
          CircleMethod.stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re
      ≤ ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, μ_abs r₁ * μ_abs r₂ *
          Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
        refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦ ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hinner_cap r₁ r₂) (by positivity)
    _ ≤ ∑ r₁ ∈ Finset.Icc 1 ⌊x / M⌋₊, ∑ r₂ ∈ Finset.Icc 1 ⌊x / M⌋₊,
          μ_abs r₁ * μ_abs r₂ * Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
        refine (Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub_J
          fun r₂ _ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.expSumCap_nonneg h2M_nn _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun r₁ _ _ ↦
          Finset.sum_nonneg fun r₂ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.expSumCap_nonneg h2M_nn _)
    _ ≤ (∑ r ∈ Finset.Icc 1 ⌊x / M⌋₊, (μ_abs r) ^ 2) *
          (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊x / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) :=
        sum_Icc_sum_Icc_mul_expSumCap_sub_le ⌊x / M⌋₊ μ_abs h2M_nn α
    _ ≤ (x / M) *
          (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊x / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) :=
        mul_le_mul_of_nonneg_right hμ_sum hcap_sum_nn

private lemma sum_Ioc_vaughanWeightB_sq_le {V M M' x : ℝ}
    (hx : 2 ≤ x) (hM1 : 1 ≤ M) (hMx : M ≤ x) (hM' : M' ≤ 2 * M) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (vaughanWeightB V m) ^ 2 ≤
      16 * M * (1 + Real.log x) ^ 3 := by
  have hM_fl : 1 ≤ ⌊M⌋₊ := Nat.floor_pos.mpr hM1
  have hsub : Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hM_fl.trans hm.1.le, hm.2.trans (Nat.floor_mono hM')⟩
  have h2M_ge1 : 1 ≤ 2 * M := by linarith
  have hlog2M : 1 + Real.log (2 * M) ≤ 2 * (1 + Real.log x) := by
    have h1 : Real.log (2 * M) ≤ Real.log 2 + Real.log x :=
      (Real.log_le_log (by positivity) (by linarith)).trans_eq
        (Real.log_mul two_ne_zero (by positivity))
    linarith [half_lt_log_two_and_lt_one.2, Real.log_nonneg (by linarith : 1 ≤ x)]
  have hlog2M_nn : 0 ≤ 1 + Real.log (2 * M) :=
    add_nonneg zero_le_one (Real.log_nonneg h2M_ge1)
  calc
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (vaughanWeightB V m) ^ 2
      ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, ((m.divisors.card : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanWeightB_le_card_divisors V m) 2
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ (2 * M) * (1 + Real.log (2 * M)) ^ 3 := sum_Icc_card_divisors_sq_le h2M_ge1
    _ ≤ (2 * M) * (2 * (1 + Real.log x)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M 3) (by positivity)
    _ = 16 * M * (1 + Real.log x) ^ 3 := by ring

private lemma norm_dyadic_block_typeII_le {x M α : ℝ} {q : ℕ} {a : ℤ}
    (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hM_lo : x ^ (1 / 4 : ℝ) ≤ M) (hM_hi : M < x / x ^ (1 / 4 : ℝ)) :
    ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊min (2 * M) (x / x ^ (1 / 4 : ℝ))⌋₊,
        (vaughanWeightB (x ^ (1 / 4 : ℝ)) m : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊x ^ (1 / 4 : ℝ)⌋₊ ⌊x / m⌋₊,
            (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)‖ ≤
      24 * (1 + Real.log x) ^ 3 * davenportMainTerm x q := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  set M' : ℝ := min (2 * M) (x / U)
  set L : ℝ := 1 + Real.log x
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set S_m : ℕ → ℂ := fun m ↦ ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
    (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)
  have hx_pos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := hU1.trans hM_lo
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hM_34 : M ≤ x ^ (3 / 4 : ℝ) := (div_rpow_quarter hx_pos ▸ hM_hi).le
  have hMx : M ≤ x := hM_34.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set B : ℝ := ‖∑ m ∈ I_m, (vaughanWeightB U m : ℂ) * S_m m‖
  have hB_cs : B ^ 2 ≤
      (∑ m ∈ I_m, (vaughanWeightB U m) ^ 2) * ∑ m ∈ I_m, ‖S_m m‖ ^ 2 := by
    have htri : B ≤ ∑ m ∈ I_m, |vaughanWeightB U m| * ‖S_m m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I_m
      (fun m ↦ |vaughanWeightB U m|) (fun m ↦ ‖S_m m‖)
  have hfac1 : ∑ m ∈ I_m, (vaughanWeightB U m) ^ 2 ≤ 16 * M * L ^ 3 :=
    sum_Ioc_vaughanWeightB_sq_le hx hM1 hMx (min_le_left _ _)
  have hxM_gtU : U < x / M := by
    have hmul : M * U < x := (lt_div_iff₀ (zero_lt_one.trans_le hU1)).mp hM_hi
    exact (lt_div_iff₀ hM_pos).mpr (by linarith)
  have hxM_ge1 : 1 ≤ x / M := hU1.trans hxM_gtU.le
  set R : ℕ := ⌊x / M⌋₊
  have hR_pos : 1 ≤ R := Nat.floor_pos.mpr hxM_ge1
  have hR_le : (R : ℝ) ≤ x / M := Nat.floor_le (by positivity)
  have hcap_sum : 2 * M + 2 * ∑ h ∈ Finset.Icc 1 R, Real.expSumCap (2 * M) ((h : ℝ) * α) ≤
      24 * x / q + 24 * x * L / M + 10 * M + 8 * q * L := by
    have hconst := CircleMethod.sum_Icc_expSumCap_const_le hq hR_pos (by positivity : 0 ≤ 2 * M)
      hcop hα
    have hlogq : 1 + Real.log q ≤ L := by
      dsimp [L]; linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hqx]
    have hstep : ∑ h ∈ Finset.Icc 1 R, Real.expSumCap (2 * M) ((h : ℝ) * α) ≤
        (3 * (x / M) / q + 1) * (4 * M + 4 * q * L) := by
      refine hconst.trans (mul_le_mul (by gcongr) ?_ (by positivity) (by positivity))
      nlinarith [hq_pos]
    have hexpand : 2 * M + 2 * ((3 * (x / M) / q + 1) * (4 * M + 4 * q * L)) =
        24 * x / q + 24 * x * L / M + 10 * M + 8 * q * L := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp; ring
    linarith
  have hfac2 : ∑ m ∈ I_m, ‖S_m m‖ ^ 2 ≤
      (x / M) * (24 * x / q + 24 * x * L / M + 10 * M + 8 * q * L) := by
    refine (sum_Ioc_norm_sq_inner_moebius_le hU1 hM1 (min_le_left _ _) hx_pos.le).trans ?_
    exact mul_le_mul_of_nonneg_left hcap_sum (div_nonneg hx_pos.le hM_pos.le)
  have hB_sq_544 : B ^ 2 ≤ 544 * L ^ 4 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q) := by
    have hprod : B ^ 2 ≤
        (16 * M * L ^ 3) * ((x / M) * (24 * x / q + 24 * x * L / M + 10 * M + 8 * q * L)) :=
      hB_cs.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity))
    have hsimp : (16 * M * L ^ 3) *
          ((x / M) * (24 * x / q + 24 * x * L / M + 10 * M + 8 * q * L)) =
        384 * L ^ 3 * (x ^ 2 / q) + 384 * L ^ 4 * (x ^ 2 / M) +
          160 * L ^ 3 * (x * M) + 128 * L ^ 4 * (x * q) := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp; ring
    rw [hsimp] at hprod
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have hx2M : x ^ 2 / M ≤ x ^ (7 / 4 : ℝ) :=
      (div_le_div_of_nonneg_left (sq_nonneg x) (zero_lt_one.trans_le hU1) hM_lo).trans_eq
        (sq_div_rpow_quarter hx_pos)
    have hxM_74 : x * M ≤ x ^ (7 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_34 hx_pos.le).trans_eq (mul_rpow_three_quarters hx_pos)
    have h1 : 384 * L ^ 3 * (x ^ 2 / q) ≤ 384 * L ^ 4 * (x ^ 2 / q) := by gcongr
    have h2 : 384 * L ^ 4 * (x ^ 2 / M) ≤ 384 * L ^ 4 * x ^ (7 / 4 : ℝ) := by gcongr
    have h3 : 160 * L ^ 3 * (x * M) ≤ 160 * L ^ 4 * x ^ (7 / 4 : ℝ) :=
      ((by gcongr : 160 * L ^ 3 * (x * M) ≤ 160 * L ^ 4 * (x * M))).trans (by gcongr)
    linarith [show 0 ≤ L ^ 4 * (x * q) by positivity, show 0 ≤ L ^ 4 * (x ^ 2 / q) by positivity]
  have hT_nn := davenportMainTerm_nonneg hx_pos.le q
  have hL46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hRHS_nn : 0 ≤ 24 * L ^ 3 * davenportMainTerm x q := by positivity
  have hB_sq_le : B ^ 2 ≤ (24 * L ^ 3 * davenportMainTerm x q) ^ 2 := by
    have hT_sq := sq_sum_le_davenportMainTerm_sq (q := q) hx_pos.le
    calc
      B ^ 2 ≤ 544 * L ^ 4 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q) := hB_sq_544
      _ ≤ 544 * L ^ 6 * (x ^ 2 / q + x ^ (7 / 4 : ℝ) + x * q) := by gcongr
      _ ≤ 544 * L ^ 6 * (davenportMainTerm x q) ^ 2 := by gcongr
      _ ≤ 576 * L ^ 6 * (davenportMainTerm x q) ^ 2 := by
          gcongr
          norm_num
      _ = (24 * L ^ 3 * davenportMainTerm x q) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn hB_sq_le

private lemma norm_typeII_sum_le {x α : ℝ} {q : ℕ} {a : ℤ}
    (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (((moebiusRem (x ^ (1 / 4 : ℝ)) * vaughanWeightB (x ^ (1 / 4 : ℝ))) n : ℝ) : ℂ) *
          CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      24 * (1 + Real.log x) ^ 4 * davenportMainTerm x q := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_gt1 : 1 < x := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  set J : ℕ := ⌊Real.log x / (2 * Real.log 2)⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j * U) (x / U)⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦
    Nat.floor_mono (min_le_min_right _
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))
  have hbnd0 : bnd 0 = ⌊U⌋₊ := by
    have hU_lt_xU : U < x / U := by
      rw [div_rpow_quarter hx_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt hx_gt1 (by norm_num)
    simp only [bnd, pow_zero, one_mul, min_eq_left hU_lt_xU.le]
  have hbndJ : bnd J = ⌊x / U⌋₊ := by
    have hlt_J : Real.log x / (2 * Real.log 2) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : (1 / 2 : ℝ) * Real.log x < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right hlt_J (mul_pos two_pos hlog2_pos)
      rw [div_mul_cancel₀ _ (mul_pos two_pos hlog2_pos).ne'] at hmul
      linarith
    have hrpow_lt : x ^ (1 / 2 : ℝ) < (2 : ℝ) ^ J := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlog_lt
    have hxU_le : x / U ≤ (2 : ℝ) ^ J * U := by
      have hxU_eq : x / U = x ^ (1 / 2 : ℝ) * U := by
        rw [div_rpow_quarter hx_pos]; dsimp [U]; rw [← Real.rpow_add hx_pos]; norm_num
      rw [hxU_eq]
      exact mul_le_mul_of_nonneg_right hrpow_lt.le (by positivity)
    simp only [bnd, min_eq_right hxU_le]
  have hJ_le : (J : ℝ) ≤ 1 + Real.log x := by
    have hfl := Nat.floor_le (div_nonneg hlogx_pos.le (by positivity : 0 ≤ 2 * Real.log 2))
    have hdiv_le : Real.log x / (2 * Real.log 2) ≤ Real.log x :=
      div_le_self hlogx_pos.le (by linarith)
    dsimp [J]; push_cast; linarith
  have hT_nn := davenportMainTerm_nonneg hx_pos.le q
  set F : ℕ → ℂ := fun m ↦ (vaughanWeightB U m : ℂ) *
    ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
      (moebius r : ℂ) * CircleMethod.stdExp (((m * r : ℕ) : ℝ) * α)
  rw [typeII_conv_eq hx α]
  have hsplit := sum_Ioc_eq_sum_range_Ioc bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit
  change ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊x / U⌋₊, F m‖ ≤ _
  rw [hsplit]
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ ≤
        24 * (1 + Real.log x) ^ 3 * davenportMainTerm x q := by
    intro j _
    set M : ℝ := (2 : ℝ) ^ j * U
    by_cases hM_lt : M < x / U
    · have hbnd_j : bnd j = ⌊M⌋₊ := by simp only [bnd, M, min_eq_left hM_lt.le]
      have hbnd_succ : bnd (j + 1) = ⌊min (2 * M) (x / U)⌋₊ := by
        simp only [bnd, M, pow_succ', mul_assoc]
      have hM_lo : U ≤ M := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
      rw [hbnd_j, hbnd_succ]
      exact norm_dyadic_block_typeII_le hx hq hqx hcop hα hM_lo hM_lt
    · push Not at hM_lt
      have hM_succ : x / U ≤ (2 : ℝ) ^ (j + 1) * U :=
        hM_lt.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity))
      have heq : bnd j = bnd (j + 1) := by
        simp only [bnd, M] at hM_lt ⊢
        rw [min_eq_right hM_lt, min_eq_right hM_succ]
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
  calc
    ‖∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖
      ≤ ∑ j ∈ Finset.range J, ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (24 * (1 + Real.log x) ^ 3 * davenportMainTerm x q) :=
        Finset.sum_le_sum hblock
    _ = (J : ℝ) * (24 * (1 + Real.log x) ^ 3 * davenportMainTerm x q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + Real.log x) * (24 * (1 + Real.log x) ^ 3 * davenportMainTerm x q) :=
        mul_le_mul_of_nonneg_right hJ_le (by
          have : 0 ≤ Real.log x := Real.log_nonneg (by linarith); positivity)
    _ = 24 * (1 + Real.log x) ^ 4 * davenportMainTerm x q := by ring


/-- **Vaughan bilinear dispersion bound for exponentially twisted Möbius sums.**
For all real $x \ge 2$, integers $1 \le q \le x$, coprime $a \in \mathbb{Z}$, and
$|\alpha - a / q| \le q^{-2}$,
$\bigl\|\sum_{1 \le n \le x} \mu(n)\,e(n\alpha)\bigr\| \le
  146 (1 + \log x)^4 (x q^{-1/2} + x^{7/8} + x^{1/2} q^{1/2})$. -/
theorem norm_sum_moebius_stdExp_vaughan_le {x α : ℝ} {q : ℕ} {a : ℤ}
    (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      146 * (1 + Real.log x) ^ 4 *
        (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (7 / 8 : ℝ) +
          x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
  set U : ℝ := x ^ (1 / 4 : ℝ)
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by positivity
  have hv := moebius_eq_vaughan_decomp U
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((((moebiusTrunc U * moebiusTrunc U) * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
              CircleMethod.stdExp ((n : ℝ) * α)) +
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (((moebiusRem U * vaughanWeightB U) n : ℝ) : ℂ) *
              CircleMethod.stdExp ((n : ℝ) * α)) := by
    have hpt : ∀ n : ℕ, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
        (((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) -
          ((((moebiusTrunc U * moebiusTrunc U) * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
            CircleMethod.stdExp ((n : ℝ) * α) +
          (((moebiusRem U * vaughanWeightB U) n : ℝ) : ℂ) *
            CircleMethod.stdExp ((n : ℝ) * α) := fun n ↦ by
      have hn := DFunLike.congr_fun hv n
      rw [add_apply, sub_apply] at hn
      have hμ : ((moebius : ArithmeticFunction ℝ) n : ℂ) = (moebius n : ℂ) := by
        simp [intCoe_apply]
      rw [← hμ, hn]
      push_cast
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  set z₀ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (((2 • moebiusTrunc U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)
  set z₁ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ((((moebiusTrunc U * moebiusTrunc U) * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
      CircleMethod.stdExp ((n : ℝ) * α)
  set z₂ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (((moebiusRem U * vaughanWeightB U) n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)
  have htri : ‖z₀ - z₁ + z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ := by
    linarith [norm_add_le (z₀ - z₁) z₂, norm_sub_le z₀ z₁]
  have h0 : ‖z₀‖ ≤ 2 * (1 + Real.log x) ^ 4 * davenportMainTerm x q := by
    have hz0 := norm_sum_two_smul_moebiusTrunc_le hx α
    have hU78 : x ^ (1 / 4 : ℝ) ≤ x ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hL1 : 1 ≤ (1 + Real.log x) ^ 4 :=
      one_le_pow₀ (by linarith [Real.log_nonneg hx1])
    have hxd : x ^ (7 / 8 : ℝ) ≤ davenportMainTerm x q := by
      dsimp [davenportMainTerm]
      linarith [show 0 ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) by positivity,
        show 0 ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) by positivity]
    calc
      ‖z₀‖ ≤ 2 * x ^ (1 / 4 : ℝ) := hz0
      _ ≤ 2 * davenportMainTerm x q := by linarith
      _ ≤ 2 * ((1 + Real.log x) ^ 4 * davenportMainTerm x q) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
            (davenportMainTerm_nonneg hx_pos.le q) hL1) zero_le_two
      _ = 2 * (1 + Real.log x) ^ 4 * davenportMainTerm x q := by ring
  have h1 := norm_typeI_sum_le hx hq hqx hcop hα
  have h2 := norm_typeII_sum_le hx hq hqx hcop hα
  rw [hsum_eq]
  change ‖z₀ - z₁ + z₂‖ ≤ 146 * (1 + Real.log x) ^ 4 * davenportMainTerm x q
  change ‖z₁‖ ≤ 120 * (1 + Real.log x) ^ 4 * davenportMainTerm x q at h1
  change ‖z₂‖ ≤ 24 * (1 + Real.log x) ^ 4 * davenportMainTerm x q at h2
  linarith

end ArithmeticFunction
