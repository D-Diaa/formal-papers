module

public import PaperLib.Analysis.NormedSpace.QuasiBanach

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Aoki–Rolewicz `p`-Norm Renorming and `p`-Banach Convexity

This module develops the quantitative geometry of `p`-subadditive quasi-normed spaces (`0 < p ≤ 1`)
over `𝕜 ∈ {ℝ, ℂ}` directly on canonical Mathlib vector spaces:
1. **`p`-subadditive finite-sum, complement, and continuity bounds** (`IsPSubadditiveNorm`):
   finite-sum `p`-subadditivity `‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p`, subtraction and
   complement estimates, the `p`-reverse triangle inequality `|‖x‖ ^ p - ‖y‖ ^ p| ≤ ‖x - y‖ ^ p`,
   and continuity of `‖·‖ : X → ℝ` on every `p`-subadditive `IsQuasiNormedSpace 𝕜 X K`.
2. **Aoki–Rolewicz `p`-convexity and `p`-norm renorming theorem**:
   the canonical exponent `aokiRolewiczExponent K = log 2 / log (2 * K)` (`0 < p ≤ 1`,
   `(2 * K) ^ p = 2`), the `p`-convexity inequality
   `N (∑ i ∈ s, f i) ^ p ≤ 4 * ∑ i ∈ s, N (f i) ^ p` for every `K`-quasi-norm `IsQuasiNormFun 𝕜 K N`
   via Frink's dyadic chain inequality, and the equivalent `p`-norm renorming `pNormRenorm N p`
   satisfying `4 ^ (-(1 / p)) * N x ≤ pNormRenorm N p x ≤ N x`,
   `IsQuasiNormFun 𝕜 (2 ^ (1 / p - 1)) (pNormRenorm N p)`, and `p`-subadditivity
   `pNormRenorm N p (x + y) ^ p ≤ pNormRenorm N p x ^ p + pNormRenorm N p y ^ p`.
3. **`p`-Banach convexity inequalities** (`pConvexityConst`, $\mathbf{A}_p = (2^p - 1)^{-1/p}$):
   the real-interval convexity inequality for coefficients `a_j ∈ [0, 1]` via binary expansion
   (`norm_add_sum_smul_le_of_mem_Icc`, together with `Finset.sup'` and `sSup` forms), the
   unit-disk convexity inequality over `𝕜 ∈ {ℝ, ℂ}` for `‖a_j‖ ≤ 1`
   (`norm_add_sum_smul_le_of_norm_le_one`, `sSup` form, and `g = 0` specializations), and
   concrete positive and negative witnesses on `ℝ` (`p = 1`) and `EllHalfTwo` (`p = 1/2`).

## Main declarations

* `NormedSpace.IsPSubadditiveNorm.norm_sum_rpow_le`,
  `NormedSpace.IsPSubadditiveNorm.norm_sub_rpow_le`,
  `NormedSpace.IsPSubadditiveNorm.norm_sub_le_rpow_of_le`,
  `NormedSpace.IsPSubadditiveNorm.abs_norm_rpow_sub_le`,
  `NormedSpace.IsPSubadditiveNorm.continuous_norm`
* `NormedSpace.aokiRolewiczExponent`, `NormedSpace.aokiRolewiczExponent_pos`,
  `NormedSpace.aokiRolewiczExponent_le_one`, `NormedSpace.aokiRolewiczExponent_one`,
  `NormedSpace.two_mul_rpow_aokiRolewiczExponent`
* `NormedSpace.IsQuasiNormFun.sum_rpow_le_four_mul`,
  `NormedSpace.IsQuasiNorm.norm_sum_rpow_le_four_mul`
* `NormedSpace.pNormRenorm`, `NormedSpace.IsQuasiNormFun.pNormRenorm_le`,
  `NormedSpace.IsQuasiNormFun.le_pNormRenorm`,
  `NormedSpace.IsQuasiNormFun.isQuasiNormFun_pNormRenorm`,
  `NormedSpace.IsQuasiNormFun.pNormRenorm_add_rpow_le`
* `NormedSpace.pConvexityConst`, `NormedSpace.pConvexityConst_one`,
  `NormedSpace.pConvexityConst_pos`, `NormedSpace.one_le_pConvexityConst`
* `NormedSpace.IsPSubadditiveNorm.norm_add_sum_smul_le_of_mem_Icc`,
  `NormedSpace.IsPSubadditiveNorm.norm_add_sum_smul_le_sup'_powerset`,
  `NormedSpace.IsPSubadditiveNorm.norm_add_sum_smul_le_sSup_powerset`,
  `NormedSpace.IsPSubadditiveNorm.norm_sum_smul_le_of_mem_Icc`
* `NormedSpace.IsPSubadditiveNorm.norm_add_sum_smul_le_of_norm_le_one`,
  `NormedSpace.IsPSubadditiveNorm.norm_add_sum_smul_le_sSup_unit`,
  `NormedSpace.IsPSubadditiveNorm.norm_sum_smul_le_of_norm_le_one`
* `NormedSpace.isPSubadditiveNorm_ellHalfTwo`,
  `NormedSpace.not_isPSubadditiveNorm_ellHalfTwo_of_gt_half`,
  `NormedSpace.pConvexityConst_half`
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace NormedSpace

/-! ### Section 1: `p`-subadditive finite-sum, complement, and continuity bounds -/

section PSubadditiveBasic

variable {X : Type*} [AddCommGroup X] [Norm X] {p : ℝ}

/-- The exponent of a `p`-subadditive norm is strictly positive. -/
theorem IsPSubadditiveNorm.pos (hp : IsPSubadditiveNorm X p) : 0 < p :=
  (isPSubadditiveNorm_iff X p).mp hp |>.1

/-- The exponent of a `p`-subadditive norm satisfies `p ≤ 1`. -/
theorem IsPSubadditiveNorm.le_one (hp : IsPSubadditiveNorm X p) : p ≤ 1 :=
  (isPSubadditiveNorm_iff X p).mp hp |>.2.1

/-- Every vector in a `p`-subadditive space has nonnegative norm. -/
theorem IsPSubadditiveNorm.norm_nonneg (hp : IsPSubadditiveNorm X p) (x : X) : 0 ≤ ‖x‖ :=
  ((isPSubadditiveNorm_iff X p).mp hp).2.2.1 x

/-- Binary `p`-subadditivity: `‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p`. -/
theorem IsPSubadditiveNorm.norm_add_rpow_le (hp : IsPSubadditiveNorm X p) (x y : X) :
    ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p :=
  ((isPSubadditiveNorm_iff X p).mp hp).2.2.2 x y

/-- Finite-sum `p`-subadditivity: `‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p`, assuming `‖0‖ = 0`. -/
theorem IsPSubadditiveNorm.norm_sum_rpow_le {ι : Type*} (hp : IsPSubadditiveNorm X p)
    (h0 : ‖(0 : X)‖ = 0) (s : Finset ι) (f : ι → X) :
    ‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0, Real.zero_rpow hp.pos.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hp.norm_add_rpow_le (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)

/-- Subtraction `p`-subadditivity: `‖x - y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p`, assuming negation invariance
`‖-y‖ = ‖y‖`. -/
theorem IsPSubadditiveNorm.norm_sub_rpow_le (hp : IsPSubadditiveNorm X p)
    (hneg : ∀ z : X, ‖-z‖ = ‖z‖) (x y : X) :
    ‖x - y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := by
  rw [sub_eq_add_neg]; simpa only [hneg y] using hp.norm_add_rpow_le x (-y)

/-- Complement norm estimate for `p`-subadditive norms: if `‖y‖ ≤ K * ‖x‖` with `0 ≤ K`, then
`‖x - y‖ ≤ (1 + K ^ p) ^ (1 / p) * ‖x‖`. -/
theorem IsPSubadditiveNorm.norm_sub_le_rpow_of_le (hp : IsPSubadditiveNorm X p)
    (hneg : ∀ z : X, ‖-z‖ = ‖z‖) {K : ℝ} (hK : 0 ≤ K) {x y : X} (hle : ‖y‖ ≤ K * ‖x‖) :
    ‖x - y‖ ≤ (1 + K ^ p) ^ (1 / p) * ‖x‖ := by
  have h1 : ‖x - y‖ ^ p ≤ (1 + K ^ p) * ‖x‖ ^ p := by
    calc ‖x - y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := hp.norm_sub_rpow_le hneg x y
      _ ≤ ‖x‖ ^ p + (K * ‖x‖) ^ p :=
          add_le_add_right (Real.rpow_le_rpow (hp.norm_nonneg y) hle hp.pos.le) _
      _ = ‖x‖ ^ p + K ^ p * ‖x‖ ^ p := by rw [Real.mul_rpow hK (hp.norm_nonneg x)]
      _ = (1 + K ^ p) * ‖x‖ ^ p := by ring
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hp.norm_nonneg _) p) h1
    (one_div_pos.mpr hp.pos).le
  rw [← Real.rpow_mul (hp.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    Real.mul_rpow (add_nonneg zero_le_one (Real.rpow_nonneg hK p))
      (Real.rpow_nonneg (hp.norm_nonneg x) p),
    ← Real.rpow_mul (hp.norm_nonneg x), mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- Reverse `p`-triangle inequality: `|‖x‖ ^ p - ‖y‖ ^ p| ≤ ‖x - y‖ ^ p`. -/
theorem IsPSubadditiveNorm.abs_norm_rpow_sub_le (hp : IsPSubadditiveNorm X p)
    (hneg : ∀ z : X, ‖-z‖ = ‖z‖) (x y : X) :
    |‖x‖ ^ p - ‖y‖ ^ p| ≤ ‖x - y‖ ^ p := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : ‖x‖ ^ p ≤ ‖x - y‖ ^ p + ‖y‖ ^ p := by
      simpa only [sub_add_cancel] using hp.norm_add_rpow_le (x - y) y
    linarith
  · have h2 : ‖y‖ ^ p ≤ ‖y - x‖ ^ p + ‖x‖ ^ p := by
      simpa only [sub_add_cancel] using hp.norm_add_rpow_le (y - x) x
    rw [← neg_sub x y, hneg] at h2
    linarith

/-- In any `p`-subadditive `IsQuasiNormedSpace 𝕜 X K`, the quasi-norm `‖·‖ : X → ℝ` is
continuous. -/
theorem IsPSubadditiveNorm.continuous_norm {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 X]
    [UniformSpace X] [Bornology X] {K : ℝ} (hp : IsPSubadditiveNorm X p)
    (hX : IsQuasiNormedSpace 𝕜 X K) : Continuous (norm : X → ℝ) := by
  have hpow : Continuous (fun x : X ↦ ‖x‖ ^ p) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε ^ (1 / p) := Real.rpow_pos_of_pos hε _
    filter_upwards [(hX.nhds_hasBasis x₀).mem_of_mem hδ] with x hx
    rw [Real.dist_eq]
    calc |‖x‖ ^ p - ‖x₀‖ ^ p| ≤ ‖x - x₀‖ ^ p := hp.abs_norm_rpow_sub_le hX.norm_neg x x₀
      _ < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow (hX.norm_nonneg _) hx hp.pos
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.pos.ne', Real.rpow_one]
  have hcomp : Continuous (fun x : X ↦ (‖x‖ ^ p) ^ (1 / p)) :=
    hpow.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp.pos).le
  exact hcomp.congr fun x ↦ by
    rw [← Real.rpow_mul (hX.norm_nonneg x), mul_one_div_cancel hp.pos.ne', Real.rpow_one]

end PSubadditiveBasic

/-! ### Section 2: Aoki–Rolewicz `p`-convexity and `p`-norm renorming theorem -/

section AokiRolewicz

/-- The Aoki–Rolewicz exponent `p = log 2 / log (2 * K)` associated to a quasi-triangle modulus
`K ≥ 1`, uniquely determined by `(2 * K) ^ p = 2`. -/
@[expose]
noncomputable def aokiRolewiczExponent (K : ℝ) : ℝ :=
  Real.log 2 / Real.log (2 * K)

theorem aokiRolewiczExponent_def (K : ℝ) :
    aokiRolewiczExponent K = Real.log 2 / Real.log (2 * K) := rfl

@[simp, grind =]
theorem aokiRolewiczExponent_one : aokiRolewiczExponent 1 = 1 := by
  rw [aokiRolewiczExponent_def, mul_one, div_self (Real.log_pos one_lt_two).ne']

/-- For `1 ≤ K`, the Aoki–Rolewicz exponent is strictly positive. -/
theorem aokiRolewiczExponent_pos {K : ℝ} (hK : 1 ≤ K) : 0 < aokiRolewiczExponent K := by
  rw [aokiRolewiczExponent_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact div_pos hlog2 (lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two (by linarith)))

/-- For `1 ≤ K`, the Aoki–Rolewicz exponent satisfies `aokiRolewiczExponent K ≤ 1`. -/
theorem aokiRolewiczExponent_le_one {K : ℝ} (hK : 1 ≤ K) : aokiRolewiczExponent K ≤ 1 := by
  rw [aokiRolewiczExponent_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2K : Real.log 2 ≤ Real.log (2 * K) := Real.log_le_log zero_lt_two (by linarith)
  exact (div_le_one (lt_of_lt_of_le hlog2 hlog2K)).mpr hlog2K

/-- Characteristic identity `(2 * K) ^ aokiRolewiczExponent K = 2` for `1 ≤ K`. -/
theorem two_mul_rpow_aokiRolewiczExponent {K : ℝ} (hK : 1 ≤ K) :
    (2 * K) ^ aokiRolewiczExponent K = 2 := by
  have h2K_pos : 0 < 2 * K := by linarith
  have hlog2K_pos : 0 < Real.log (2 * K) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two (by linarith))
  rw [aokiRolewiczExponent_def, Real.rpow_def_of_pos h2K_pos,
    mul_div_cancel₀ _ hlog2K_pos.ne', Real.exp_log zero_lt_two]

/-! #### Frink's dyadic chain inequality for finite and list sums -/

private def arFrinkWeight (n i : ℕ) : ℝ :=
  if i = 0 ∨ i + 1 = n then 1 else 2

private def arFrinkSum {X : Type*} (g : X → ℝ) (n : ℕ) (a : ℕ → X) : ℝ :=
  ∑ i ∈ Finset.range n, arFrinkWeight n i * g (a i)

private lemma arFrinkWeight_nonneg (n i : ℕ) : 0 ≤ arFrinkWeight n i := by
  unfold arFrinkWeight; split_ifs <;> norm_num

private lemma arFrinkWeight_le_two (n i : ℕ) : arFrinkWeight n i ≤ 2 := by
  unfold arFrinkWeight; split_ifs <;> norm_num

private lemma arFrinkSum_le_two_mul {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (n : ℕ) (a : ℕ → X) :
    arFrinkSum g n a ≤ 2 * ∑ i ∈ Finset.range n, g (a i) := by
  rw [arFrinkSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (arFrinkWeight_le_two n i) (hg0 _)

private lemma arFrinkSum_one_add_shift_le {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    {n : ℕ} (hn : 2 ≤ n) (a : ℕ → X) :
    g (a 0) + arFrinkSum g (n - 1) (fun i ↦ a (1 + i)) ≤ arFrinkSum g n a := by
  have hn' : n = (n - 1) + 1 := by omega
  rw [arFrinkSum, arFrinkSum]
  conv_rhs => rw [hn', Finset.sum_range_succ']
  have hw0 : arFrinkWeight (n - 1 + 1) 0 = 1 := by simp [arFrinkWeight]
  rw [hw0, one_mul, add_comm (g (a 0))]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  rw [show 1 + i = i + 1 by omega]
  refine mul_le_mul_of_nonneg_right ?_ (hg0 _)
  unfold arFrinkWeight
  split_ifs with h1 h2 h3
  · norm_num
  · norm_num
  · exact (h1 (Or.inr (Nat.succ.inj (h3.resolve_left id)))).elim
  · norm_num

private lemma arFrinkSum_split_eq {X : Type*} (g : X → ℝ) {n m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n) (a : ℕ → X) :
    arFrinkSum g (m + 1) a + arFrinkSum g (n - m) (fun i ↦ a (m + i)) = arFrinkSum g n a := by
  have h1 : arFrinkSum g (m + 1) a =
      (∑ i ∈ Finset.range m, arFrinkWeight (m + 1) i * g (a i)) +
        arFrinkWeight (m + 1) m * g (a m) :=
    Finset.sum_range_succ _ m
  have h2 : arFrinkSum g (n - m) (fun i ↦ a (m + i)) =
      arFrinkWeight (n - m) 0 * g (a m) +
        ∑ j ∈ Finset.range (n - m - 1), arFrinkWeight (n - m) (j + 1) * g (a (m + 1 + j)) := by
    have hpos : n - m = (n - m - 1) + 1 := by omega
    rw [arFrinkSum]
    conv_lhs => rw [hpos, Finset.sum_range_succ']
    rw [add_comm (arFrinkWeight (n - m) 0 * g (a m))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · have hw : arFrinkWeight (n - m - 1 + 1) (j + 1) = arFrinkWeight (n - m) (j + 1) := by
        rw [← hpos]
      rw [hw, show m + (j + 1) = m + 1 + j by omega]
    · simp only [add_zero, ← hpos]
  have h3 : arFrinkSum g n a =
      (∑ i ∈ Finset.range m, arFrinkWeight n i * g (a i)) + arFrinkWeight n m * g (a m) +
        ∑ j ∈ Finset.range (n - m - 1), arFrinkWeight n (m + 1 + j) * g (a (m + 1 + j)) := by
    have hn_eq : n = (m + 1) + (n - m - 1) := by omega
    rw [arFrinkSum]
    conv_lhs => rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ]
    simp only [← hn_eq]
  have hleft : ∑ i ∈ Finset.range m, arFrinkWeight (m + 1) i * g (a i) =
      ∑ i ∈ Finset.range m, arFrinkWeight n i * g (a i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i < m := Finset.mem_range.mp hi
      have hiff : (i = 0 ∨ i + 1 = m + 1) ↔ (i = 0 ∨ i + 1 = n) := by omega
      simp only [arFrinkWeight, hiff]
  have hright :
      ∑ j ∈ Finset.range (n - m - 1), arFrinkWeight (n - m) (j + 1) * g (a (m + 1 + j)) =
      ∑ j ∈ Finset.range (n - m - 1), arFrinkWeight n (m + 1 + j) * g (a (m + 1 + j)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < n - m - 1 := Finset.mem_range.mp hj
      have hiff : (j + 1 = 0 ∨ j + 1 + 1 = n - m) ↔ (m + 1 + j = 0 ∨ m + 1 + j + 1 = n) := by
        omega
      simp only [arFrinkWeight, hiff]
  have hw_mid : arFrinkWeight (m + 1) m + arFrinkWeight (n - m) 0 = arFrinkWeight n m := by
    have w1 : arFrinkWeight (m + 1) m = 1 := by simp [arFrinkWeight]
    have w2 : arFrinkWeight (n - m) 0 = 1 := by simp [arFrinkWeight]
    have w3 : arFrinkWeight n m = 2 := by unfold arFrinkWeight; split_ifs <;> first | rfl | omega
    linarith
  rw [h1, h2, h3, hleft, hright]
  have hmul :
      arFrinkWeight (m + 1) m * g (a m) + arFrinkWeight (n - m) 0 * g (a m) =
        arFrinkWeight n m * g (a m) := by
    rw [← add_mul, hw_mid]
  linarith

private lemma arFrink_sum_le {X : Type*} [AddCommMonoid X] {g : X → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hmax : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → X, g (∑ i ∈ Finset.range n, a i) ≤ 2 * arFrinkSum g n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Finset.sum_range_one, arFrinkSum, arFrinkWeight, true_or, ↓reduceIte, one_mul]
      linarith [hg0 (a 0)]
    by_cases hn2 : n = 2
    · subst hn2
      have hfs : arFrinkSum g 2 a = g (a 0) + g (a 1) := by
        simp [arFrinkSum, Finset.sum_range_succ, arFrinkWeight]
      rw [hfs, Finset.sum_range_succ, Finset.sum_range_one]
      have h2 : max (g (a 0)) (g (a 1)) ≤ g (a 0) + g (a 1) :=
        max_le (le_add_of_nonneg_right (hg0 _)) (le_add_of_nonneg_left (hg0 _))
      linarith [hmax (a 0) (a 1)]
    have hn3 : 3 ≤ n := by omega
    let A : ℝ := arFrinkSum g n a
    have hL1_le_A : g (a 0) ≤ A := by
      have hsplit := arFrinkSum_one_add_shift_le hg0 (by omega : 2 ≤ n) a
      have hs0 : 0 ≤ arFrinkSum g (n - 1) (fun i ↦ a (1 + i)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (arFrinkWeight_nonneg _ _) (hg0 _)
      linarith
    have hRn1_le_A : g (a (n - 1)) ≤ A := by
      have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i ↦ arFrinkWeight n i * g (a i))
        (fun i _ ↦ mul_nonneg (arFrinkWeight_nonneg _ _) (hg0 _)) hmem
      have hw : arFrinkWeight n (n - 1) = 1 := by
        unfold arFrinkWeight; split_ifs <;> first | rfl | omega
      rwa [hw, one_mul] at hle
    by_cases hcase1 : A / 2 < g (a 0)
    · have hR1 : arFrinkSum g (n - 1) (fun i ↦ a (1 + i)) ≤ A / 2 := by
        linarith [arFrinkSum_one_add_shift_le hg0 (by omega : 2 ≤ n) a]
      have hIH := ih (n - 1) (by omega) (by omega) (fun i ↦ a (1 + i))
      have hsum : ∑ i ∈ Finset.range n, a i = a 0 + ∑ i ∈ Finset.range (n - 1), a (1 + i) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
        rw [add_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [show i + 1 = 1 + i by omega]
      rw [hsum]
      have hmx : max (g (a 0)) (g (∑ i ∈ Finset.range (n - 1), a (1 + i))) ≤ A :=
        max_le hL1_le_A (by linarith)
      linarith [hmax (a 0) (∑ i ∈ Finset.range (n - 1), a (1 + i))]
    by_cases hcase2 : arFrinkSum g (n - 1) a ≤ A / 2
    · have hIH := ih (n - 1) (by omega) (by omega) a
      have hsum : ∑ i ∈ Finset.range n, a i = (∑ i ∈ Finset.range (n - 1), a i) + a (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
      rw [hsum]
      have hmx : max (g (∑ i ∈ Finset.range (n - 1), a i)) (g (a (n - 1))) ≤ A :=
        max_le (by linarith) hRn1_le_A
      linarith [hmax (∑ i ∈ Finset.range (n - 1), a i) (a (n - 1))]
    push Not at hcase1 hcase2
    classical
    have hQ_ex : ∃ j, A / 2 < arFrinkSum g j a := ⟨n - 1, hcase2⟩
    let j₀ : ℕ := Nat.find hQ_ex
    have hj₀_gt : A / 2 < arFrinkSum g j₀ a := Nat.find_spec hQ_ex
    have hj₀_le : j₀ ≤ n - 1 := Nat.find_min' hQ_ex hcase2
    have hj₀_ge2 : 2 ≤ j₀ := by
      by_contra hlt
      rcases (by omega : j₀ = 0 ∨ j₀ = 1) with hj0 | hj1
      · rw [hj0] at hj₀_gt
        have hA0 : 0 ≤ A :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (arFrinkWeight_nonneg _ _) (hg0 _)
        simp only [arFrinkSum, Finset.range_zero, Finset.sum_empty] at hj₀_gt
        linarith
      · rw [hj1] at hj₀_gt
        simp only [arFrinkSum, Finset.sum_range_one, arFrinkWeight, true_or, ↓reduceIte,
          one_mul] at hj₀_gt
        linarith
    let m : ℕ := j₀ - 1
    have hm1 : 1 ≤ m := by omega
    have hm2 : m + 2 ≤ n := by omega
    have hLm : arFrinkSum g m a ≤ A / 2 := not_lt.mp (Nat.find_min hQ_ex (by omega : m < j₀))
    have hLm1 : A / 2 < arFrinkSum g (m + 1) a := by rwa [show m + 1 = j₀ by omega]
    have hRm : arFrinkSum g (n - m) (fun i ↦ a (m + i)) < A / 2 := by
      linarith [arFrinkSum_split_eq g hm1 hm2 a]
    have hIH_L := ih m (by omega) hm1 a
    have hIH_R := ih (n - m) (by omega) (by omega) (fun i ↦ a (m + i))
    have hsum : ∑ i ∈ Finset.range n, a i =
        (∑ i ∈ Finset.range m, a i) + ∑ i ∈ Finset.range (n - m), a (m + i) := by
      conv_lhs => rw [show n = m + (n - m) by omega, Finset.sum_range_add]
    rw [hsum]
    have hmx :
        max (g (∑ i ∈ Finset.range m, a i)) (g (∑ i ∈ Finset.range (n - m), a (m + i))) ≤ A :=
      max_le (by linarith) (by linarith)
    linarith [hmax (∑ i ∈ Finset.range m, a i) (∑ i ∈ Finset.range (n - m), a (m + i))]

private lemma list_sum_eq_sum_range {M : Type*} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, add_comm]

private lemma list_sum_rpow_le_four_mul {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {K : ℝ} {N : X → ℝ} (hN : IsQuasiNormFun 𝕜 K N) (l : List X) :
    N l.sum ^ aokiRolewiczExponent K ≤
      4 * (l.map (fun x ↦ N x ^ aokiRolewiczExponent K)).sum := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have h2K_rpow : (2 * K) ^ p = 2 := two_mul_rpow_aokiRolewiczExponent hN.one_le
  have hg0 : ∀ x : X, 0 ≤ N x ^ p := fun x ↦ Real.rpow_nonneg (hN.nonneg x) p
  have hmax : ∀ x y : X, N (x + y) ^ p ≤ 2 * max (N x ^ p) (N y ^ p) := fun x y ↦ by
    have htri : N (x + y) ≤ (2 * K) * max (N x) (N y) := by
      have hsum : N x + N y ≤ 2 * max (N x) (N y) := by
        linarith [le_max_left (N x) (N y), le_max_right (N x) (N y)]
      calc N (x + y) ≤ K * (N x + N y) := hN.add_le x y
        _ ≤ K * (2 * max (N x) (N y)) := mul_le_mul_of_nonneg_left hsum hN.pos.le
        _ = (2 * K) * max (N x) (N y) := by ring
    have hmx_nn : 0 ≤ max (N x) (N y) := (hN.nonneg x).trans (le_max_left _ _)
    calc N (x + y) ^ p ≤ ((2 * K) * max (N x) (N y)) ^ p :=
          Real.rpow_le_rpow (hN.nonneg _) htri hp_pos.le
      _ = (2 * K) ^ p * max (N x) (N y) ^ p := Real.mul_rpow (by linarith [hN.one_le]) hmx_nn
      _ = 2 * max (N x ^ p) (N y ^ p) := by
          rw [h2K_rpow]; congr 1
          rcases le_total (N x) (N y) with hle | hle
          · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (hN.nonneg x) hle hp_pos.le)]
          · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (hN.nonneg y) hle hp_pos.le)]
  cases l with
  | nil => simp [hN.map_zero, Real.zero_rpow hp_pos.ne']
  | cons hd tl =>
    let l' : List X := hd :: tl
    have hlen : 1 ≤ l'.length := Nat.succ_pos _
    have h1 := arFrink_sum_le hg0 hmax l'.length hlen (fun i ↦ l'.getD i 0)
    have h2 := arFrinkSum_le_two_mul hg0 l'.length (fun i ↦ l'.getD i 0)
    rw [← list_sum_eq_sum_range l'] at h1
    have hmap : (l'.map (fun x ↦ N x ^ p)).sum =
        ∑ i ∈ Finset.range l'.length, N (l'.getD i 0) ^ p := by
      rw [list_sum_eq_sum_range, List.length_map]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < l'.length := Finset.mem_range.mp hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hmap]
    linarith

/-- **Aoki–Rolewicz `p`-convexity inequality** for a `K`-quasi-norm functional `N`:
with `p = aokiRolewiczExponent K`, every finite sum satisfies
`N (∑ i ∈ s, f i) ^ p ≤ 4 * ∑ i ∈ s, N (f i) ^ p`. -/
theorem IsQuasiNormFun.sum_rpow_le_four_mul {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {K : ℝ} {N : X → ℝ} (hN : IsQuasiNormFun 𝕜 K N) (s : Finset ι) (f : ι → X) :
    N (∑ i ∈ s, f i) ^ aokiRolewiczExponent K ≤
      4 * ∑ i ∈ s, N (f i) ^ aokiRolewiczExponent K := by
  have h := list_sum_rpow_le_four_mul hN (s.toList.map f)
  have h1 : (s.toList.map f).sum = ∑ i ∈ s, f i := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have h2 : ((s.toList.map f).map (fun x ↦ N x ^ aokiRolewiczExponent K)).sum =
      ∑ i ∈ s, N (f i) ^ aokiRolewiczExponent K := by
    rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rwa [h1, h2] at h

/-- **Aoki–Rolewicz `p`-convexity inequality** for `IsQuasiNorm 𝕜 X K`:
with `p = aokiRolewiczExponent K`, every finite sum satisfies
`‖∑ i ∈ s, f i‖ ^ p ≤ 4 * ∑ i ∈ s, ‖f i‖ ^ p`. -/
theorem IsQuasiNorm.norm_sum_rpow_le_four_mul {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Norm X] {K : ℝ} (hX : IsQuasiNorm 𝕜 X K) (s : Finset ι) (f : ι → X) :
    ‖∑ i ∈ s, f i‖ ^ aokiRolewiczExponent K ≤
      4 * ∑ i ∈ s, ‖f i‖ ^ aokiRolewiczExponent K :=
  IsQuasiNormFun.sum_rpow_le_four_mul hX s f

/-- The Aoki–Rolewicz `p`-norm renorming of a functional `N : X → ℝ`:
`pNormRenorm N p x = (inf { ∑_{u ∈ l} N(u)^p | l : List X, l.sum = x }) ^ (1 / p)`. -/
@[expose]
noncomputable def pNormRenorm {X : Type*} [AddCommMonoid X] (N : X → ℝ) (p : ℝ) (x : X) : ℝ :=
  (sInf {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}) ^ (1 / p)

theorem pNormRenorm_def {X : Type*} [AddCommMonoid X] (N : X → ℝ) (p : ℝ) :
    pNormRenorm N p = fun x ↦
      (sInf {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}) ^ (1 / p) := rfl

theorem pNormRenorm_apply {X : Type*} [AddCommMonoid X] (N : X → ℝ) (p : ℝ) (x : X) :
    pNormRenorm N p x =
      (sInf {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}) ^ (1 / p) := rfl

section PNormRenormProps

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {K : ℝ} {N : X → ℝ}

private def pRenormSet (N : X → ℝ) (p : ℝ) (x : X) : Set ℝ :=
  {r : ℝ | ∃ l : List X, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}

private lemma pRenormSet_nonempty (N : X → ℝ) (p : ℝ) (x : X) :
    (pRenormSet N p x).Nonempty :=
  ⟨N x ^ p, [x], by simp, by simp⟩

private lemma pRenormSet_bddBelow (hN : IsQuasiNormFun 𝕜 K N) (x : X) :
    BddBelow (pRenormSet N (aokiRolewiczExponent K) x) := by
  refine ⟨(1 / 4 : ℝ) * N x ^ aokiRolewiczExponent K, ?_⟩
  rintro r ⟨l, rfl, rfl⟩
  linarith [list_sum_rpow_le_four_mul hN l]

private lemma sInf_pRenormSet_nonneg (hN : IsQuasiNormFun 𝕜 K N) (x : X) :
    0 ≤ sInf (pRenormSet N (aokiRolewiczExponent K) x) :=
  le_csInf (pRenormSet_nonempty N _ x) fun r ⟨l, _, hr⟩ ↦ by
    rw [hr]
    exact List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
      exact Real.rpow_nonneg (hN.nonneg u) _

private lemma pNormRenorm_rpow_eq_sInf (hN : IsQuasiNormFun 𝕜 K N) (x : X) :
    pNormRenorm N (aokiRolewiczExponent K) x ^ aokiRolewiczExponent K =
      sInf (pRenormSet N (aokiRolewiczExponent K) x) := by
  have hp_pos : 0 < aokiRolewiczExponent K := aokiRolewiczExponent_pos hN.one_le
  rw [pNormRenorm_apply]
  change (sInf (pRenormSet N (aokiRolewiczExponent K) x) ^ (1 / aokiRolewiczExponent K)) ^
      aokiRolewiczExponent K = sInf (pRenormSet N (aokiRolewiczExponent K) x)
  rw [← Real.rpow_mul (sInf_pRenormSet_nonneg hN x),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Upper comparison for the Aoki–Rolewicz `p`-norm renorming:
`pNormRenorm N (aokiRolewiczExponent K) x ≤ N x`. -/
theorem IsQuasiNormFun.pNormRenorm_le (hN : IsQuasiNormFun 𝕜 K N) (x : X) :
    pNormRenorm N (aokiRolewiczExponent K) x ≤ N x := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have hle : sInf (pRenormSet N p x) ≤ N x ^ p :=
    csInf_le (pRenormSet_bddBelow hN x) ⟨[x], by simp, by simp⟩
  have hpow := Real.rpow_le_rpow (sInf_pRenormSet_nonneg hN x) hle (one_div_pos.mpr hp_pos).le
  rwa [← Real.rpow_mul (hN.nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow

/-- Lower comparison for the Aoki–Rolewicz `p`-norm renorming:
`4 ^ (-(1 / p)) * N x ≤ pNormRenorm N p x` for `p = aokiRolewiczExponent K`. -/
theorem IsQuasiNormFun.le_pNormRenorm (hN : IsQuasiNormFun 𝕜 K N) (x : X) :
    (4 : ℝ) ^ (-(1 / aokiRolewiczExponent K)) * N x ≤
      pNormRenorm N (aokiRolewiczExponent K) x := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have hlow : (1 / 4 : ℝ) * N x ^ p ≤ sInf (pRenormSet N p x) :=
    le_csInf (pRenormSet_nonempty N p x) fun r ⟨l, hl, hr⟩ ↦ by
      rw [hr, ← hl]; linarith [list_sum_rpow_le_four_mul hN l]
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (hN.nonneg x) p)) hlow (one_div_pos.mpr hp_pos).le
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hN.nonneg x) p),
    ← Real.rpow_mul (hN.nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at hpow
  exact hpow

/-- `p`-subadditivity of the Aoki–Rolewicz `p`-norm renorming:
`pNormRenorm N p (x + y) ^ p ≤ pNormRenorm N p x ^ p + pNormRenorm N p y ^ p`. -/
theorem IsQuasiNormFun.pNormRenorm_add_rpow_le (hN : IsQuasiNormFun 𝕜 K N) (x y : X) :
    pNormRenorm N (aokiRolewiczExponent K) (x + y) ^ aokiRolewiczExponent K ≤
      pNormRenorm N (aokiRolewiczExponent K) x ^ aokiRolewiczExponent K +
        pNormRenorm N (aokiRolewiczExponent K) y ^ aokiRolewiczExponent K := by
  set p := aokiRolewiczExponent K
  rw [pNormRenorm_rpow_eq_sInf hN, pNormRenorm_rpow_eq_sInf hN, pNormRenorm_rpow_eq_sInf hN]
  have hcat : ∀ r₁ ∈ pRenormSet N p x, ∀ r₂ ∈ pRenormSet N p y,
      sInf (pRenormSet N p (x + y)) ≤ r₁ + r₂ := by
    rintro r₁ ⟨l₁, hl₁, rfl⟩ r₂ ⟨l₂, hl₂, rfl⟩
    refine csInf_le (pRenormSet_bddBelow hN (x + y)) ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [List.sum_append, hl₁, hl₂]
    · rw [List.map_append, List.sum_append]
  have h1 : ∀ r₁ ∈ pRenormSet N p x,
      sInf (pRenormSet N p (x + y)) - sInf (pRenormSet N p y) ≤ r₁ := fun r₁ hr₁ ↦ by
    have : sInf (pRenormSet N p (x + y)) - r₁ ≤ sInf (pRenormSet N p y) :=
      le_csInf (pRenormSet_nonempty N p y) fun r₂ hr₂ ↦
        sub_le_iff_le_add'.mpr (hcat r₁ hr₁ r₂ hr₂)
    linarith
  have h2 : sInf (pRenormSet N p (x + y)) - sInf (pRenormSet N p y) ≤ sInf (pRenormSet N p x) :=
    le_csInf (pRenormSet_nonempty N p x) h1
  linarith

private lemma list_map_smul_sum (c : 𝕜) (l : List X) : (l.map (c • ·)).sum = c • l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

private lemma list_map_mul_sum (α : ℝ) (l : List ℝ) :
    (l.map (α * ·)).sum = α * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Scalar homogeneity of `pNormRenorm N (aokiRolewiczExponent K)`. -/
theorem IsQuasiNormFun.pNormRenorm_smul (hN : IsQuasiNormFun 𝕜 K N) (c : 𝕜) (x : X) :
    pNormRenorm N (aokiRolewiczExponent K) (c • x) =
      ‖c‖ * pNormRenorm N (aokiRolewiczExponent K) x := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul]
    exact le_antisymm ((hN.pNormRenorm_le 0).trans_eq hN.map_zero)
      (Real.rpow_nonneg (sInf_pRenormSet_nonneg hN 0) _)
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hset : pRenormSet N p (c • x) = (fun r ↦ ‖c‖ ^ p * r) '' pRenormSet N p x := by
      ext s; constructor
      · rintro ⟨l, hl, rfl⟩
        refine ⟨((l.map (c⁻¹ • ·)).map (fun u ↦ N u ^ p)).sum,
          ⟨l.map (c⁻¹ • ·), ?_, rfl⟩, ?_⟩
        · rw [list_map_smul_sum, hl, inv_smul_smul₀ hc]
        · dsimp only
          rw [← list_map_mul_sum, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun u _ ↦ ?_
          simp only [Function.comp_apply, hN.smul, norm_inv,
            Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (hN.nonneg u),
            ← mul_assoc, ← Real.mul_rpow hc_pos.le (inv_nonneg.mpr hc_pos.le),
            mul_inv_cancel₀ hc_pos.ne', Real.one_rpow, one_mul]
      · rintro ⟨r, ⟨l, hl, rfl⟩, rfl⟩
        refine ⟨l.map (c • ·), ?_, ?_⟩
        · rw [list_map_smul_sum, hl]
        · dsimp only
          rw [← list_map_mul_sum, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun u _ ↦ ?_
          simp only [Function.comp_apply, hN.smul, Real.mul_rpow hc_pos.le (hN.nonneg u)]
    have hsInf : sInf (pRenormSet N p (c • x)) = ‖c‖ ^ p * sInf (pRenormSet N p x) := by
      rw [hset]
      have hmono : Monotone (fun r : ℝ ↦ ‖c‖ ^ p * r) :=
        fun a b hab ↦ mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hc_pos.le p)
      have hcont : Continuous (fun r : ℝ ↦ ‖c‖ ^ p * r) := continuous_const.mul continuous_id
      exact (Monotone.map_csInf_of_continuousAt hcont.continuousAt hmono
        (pRenormSet_nonempty N p x) (pRenormSet_bddBelow hN x)).symm
    rw [pNormRenorm_apply, pNormRenorm_apply]
    change (sInf (pRenormSet N p (c • x))) ^ (1 / p) = ‖c‖ * (sInf (pRenormSet N p x)) ^ (1 / p)
    rw [hsInf, Real.mul_rpow (Real.rpow_nonneg hc_pos.le p) (sInf_pRenormSet_nonneg hN x),
      ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Aoki–Rolewicz `p`-norm renorming theorem**: for every `K`-quasi-norm `N`, the renorming
`pNormRenorm N (aokiRolewiczExponent K)` is an equivalent `p`-norm (in particular a
`2 ^ (1 / p - 1)`-quasi-norm). -/
theorem IsQuasiNormFun.isQuasiNormFun_pNormRenorm (hN : IsQuasiNormFun 𝕜 K N) :
    IsQuasiNormFun 𝕜 ((2 : ℝ) ^ (1 / aokiRolewiczExponent K - 1))
      (pNormRenorm N (aokiRolewiczExponent K)) := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have hp_le : p ≤ 1 := aokiRolewiczExponent_le_one hN.one_le
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p - 1) := by
    have hexp : 0 ≤ 1 / p - 1 := sub_nonneg.mpr ((one_le_div hp_pos).mpr hp_le)
    exact Real.one_le_rpow one_le_two hexp
  have hnn : ∀ x : X, 0 ≤ pNormRenorm N p x := fun x ↦
    Real.rpow_nonneg (sInf_pRenormSet_nonneg hN x) _
  have hzero : ∀ x : X, pNormRenorm N p x = 0 ↔ x = 0 := fun x ↦ by
    constructor
    · intro h0
      have hlow := hN.le_pNormRenorm x
      rw [h0] at hlow
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (-(1 / p)) := Real.rpow_pos_of_pos (by norm_num) _
      have hNx0 : N x = 0 := le_antisymm (by nlinarith) (hN.nonneg x)
      exact (hN.eq_zero_iff x).mp hNx0
    · rintro rfl
      exact le_antisymm ((hN.pNormRenorm_le 0).trans_eq hN.map_zero) (hnn 0)
  refine ⟨h1le, hnn, hzero, hN.pNormRenorm_smul, fun x y ↦ ?_⟩
  have hsub := hN.pNormRenorm_add_rpow_le x y
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hnn _) p) hsub (one_div_pos.mpr hp_pos).le
  rw [← Real.rpow_mul (hnn _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  refine hpow.trans ?_
  set a := pNormRenorm N p x
  set b := pNormRenorm N p y
  have ha : 0 ≤ a := hnn x
  have hb : 0 ≤ b := hnn y
  have hconc := (Real.concaveOn_rpow hp_pos.le hp_le).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconc
  have hsum_le : a ^ p + b ^ p ≤ (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by
    have h2 := mul_le_mul_of_nonneg_left hconc zero_le_two
    rw [show 2 * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = a ^ p + b ^ p by ring,
      show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
      Real.div_rpow (add_nonneg ha hb) zero_le_two] at h2
    calc a ^ p + b ^ p ≤ 2 * ((a + b) ^ p / (2 : ℝ) ^ p) := h2
      _ = ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ p) * (a + b) ^ p := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by rw [← Real.rpow_sub two_pos]
  have hpow2 := Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)) hsum_le (one_div_pos.mpr hp_pos).le
  rwa [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (add_nonneg ha hb) _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (add_nonneg ha hb),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    show (1 - p) * (1 / p) = 1 / p - 1 by field_simp [hp_pos.ne']] at hpow2

end PNormRenormProps

end AokiRolewicz

/-! ### Section 3: `p`-Banach convexity inequalities (`pConvexityConst`) -/

section PConvexityConst

/-- The `p`-Banach convexity constant $\mathbf{A}_p = (2^p - 1)^{-1/p}$ for `0 < p ≤ 1`. -/
@[expose]
noncomputable def pConvexityConst (p : ℝ) : ℝ :=
  ((2 : ℝ) ^ p - 1) ^ (-(1 / p))

theorem pConvexityConst_def (p : ℝ) :
    pConvexityConst p = ((2 : ℝ) ^ p - 1) ^ (-(1 / p)) := rfl

@[simp, grind =]
theorem pConvexityConst_one : pConvexityConst 1 = 1 := by
  rw [pConvexityConst_def]; norm_num

/-- Positivity of `pConvexityConst p` for `0 < p`. -/
theorem pConvexityConst_pos {p : ℝ} (hp : 0 < p) : 0 < pConvexityConst p := by
  rw [pConvexityConst_def]
  exact Real.rpow_pos_of_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hp)) _

/-- Exact `p`-th power identity: `pConvexityConst p ^ p = (2 ^ p - 1)⁻¹` for `0 < p`. -/
theorem pConvexityConst_rpow {p : ℝ} (hp : 0 < p) :
    pConvexityConst p ^ p = ((2 : ℝ) ^ p - 1)⁻¹ := by
  have hbase : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp)
  rw [pConvexityConst_def, ← Real.rpow_mul hbase.le,
    show -(1 / p) * p = -1 by field_simp [hp.ne'], Real.rpow_neg_one]

/-- Lower bound `1 ≤ pConvexityConst p` for `0 < p ≤ 1`. -/
theorem one_le_pConvexityConst {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : 1 ≤ pConvexityConst p := by
  have hbase_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp0)
  have hbase_le : (2 : ℝ) ^ p - 1 ≤ 1 := by
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hp1
    rw [Real.rpow_one] at h2p; linarith
  rw [pConvexityConst_def, Real.rpow_neg hbase_pos.le, ← Real.inv_rpow hbase_pos.le]
  exact Real.one_le_rpow ((one_le_inv₀ hbase_pos).mpr hbase_le) (one_div_pos.mpr hp0).le

/-- Exact evaluation at `p = 1/2`: `pConvexityConst (1 / 2) = (√2 - 1)⁻¹ ^ 2`. -/
theorem pConvexityConst_half : pConvexityConst (1 / 2) = (Real.sqrt 2 - 1)⁻¹ ^ 2 := by
  rw [pConvexityConst_def, ← Real.sqrt_eq_rpow]
  have hpos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  rw [show -(1 / (1 / 2 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

end PConvexityConst

section PBanachConvexity

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X] {K p : ℝ}

/-- Dyadic bit `k`-th digit (`k ≥ 1`) of `t ∈ [0, 1]`: for `t = 1`, all bits are `1`;
for `t ∈ [0, 1)`, bit `k` is `⌊2^k t⌋ mod 2`. -/
private noncomputable def dyadicBit (t : ℝ) (k : ℕ) : ℕ :=
  if t = 1 then 1 else ⌊(2 : ℝ) ^ k * t⌋₊ % 2

private lemma dyadicBit_eq_zero_or_one (t : ℝ) (k : ℕ) :
    dyadicBit t k = 0 ∨ dyadicBit t k = 1 := by
  unfold dyadicBit
  split_ifs
  · exact Or.inr rfl
  · omega

private lemma dyadic_one_decomp (N : ℕ) :
    (1 : ℝ) = (∑ k ∈ Finset.range N, ((1 : ℝ) / (2 : ℝ) ^ (k + 1))) + (1 : ℝ) / (2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h2n : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    have hsplit : (1 : ℝ) / (2 : ℝ) ^ N =
        1 / ((2 : ℝ) ^ N * 2) + 1 / ((2 : ℝ) ^ N * 2) := by field_simp; ring
    linarith

private lemma dyadic_expansion_remainder {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      t = (∑ k ∈ Finset.range N, ((dyadicBit t (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1))) +
        r / (2 : ℝ) ^ N := by
  by_cases h1 : t = 1
  · subst h1
    refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have hbit : ∀ k : ℕ, (dyadicBit (1 : ℝ) (k + 1) : ℝ) = 1 := fun k ↦ by simp [dyadicBit]
    simp_rw [hbit]
    exact dyadic_one_decomp N
  · have hlt : t < 1 := lt_of_le_of_ne ht1 h1
    have hfloor : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, ((dyadicBit t (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1)) =
          (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, div_one]
        rw [Nat.floor_eq_zero.mpr hlt, Nat.cast_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ =
            2 * ⌊(2 : ℝ) ^ n * t⌋₊ + dyadicBit t (n + 1) := by
          have hbit : dyadicBit t (n + 1) = ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ % 2 := by
            simp [dyadicBit, h1]
          rw [hbit]
          have hdiv : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ / 2 = ⌊(2 : ℝ) ^ n * t⌋₊ := by
            have hnn : 0 ≤ (2 : ℝ) ^ n * t := mul_nonneg (by positivity) ht0
            have hmul : (2 : ℝ) ^ (n + 1) * t = 2 * ((2 : ℝ) ^ n * t) := by rw [pow_succ']; ring
            rw [hmul]
            have hlo : (2 * ⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) ≤ 2 * ((2 : ℝ) ^ n * t) := by
              have := Nat.floor_le hnn; linarith
            have hhi : 2 * ((2 : ℝ) ^ n * t) < (2 * ⌊(2 : ℝ) ^ n * t⌋₊ + 2 : ℝ) := by
              have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t); linarith
            have hge : 2 * ⌊(2 : ℝ) ^ n * t⌋₊ ≤ ⌊2 * ((2 : ℝ) ^ n * t)⌋₊ :=
              Nat.le_floor (by exact_mod_cast hlo)
            have hlt' : ⌊2 * ((2 : ℝ) ^ n * t)⌋₊ < 2 * ⌊(2 : ℝ) ^ n * t⌋₊ + 2 :=
              (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hhi)
            omega
          omega
        rw [hstep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
        have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
        field_simp
    rw [hfloor N]
    refine ⟨(2 : ℝ) ^ N * t - (⌊(2 : ℝ) ^ N * t⌋₊ : ℝ), ?_, ?_, ?_⟩
    · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) ht0))
    · have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t); linarith
    · have h2n : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
      field_simp
      ring

private lemma geom_sum_two_neg_rpow_le {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (k + 1))⁻¹ ^ p ≤ ((2 : ℝ) ^ p - 1)⁻¹ := by
  set r : ℝ := ((2 : ℝ) ^ p)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos two_pos p)
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hp)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1))⁻¹ ^ p = r * r ^ k := fun k ↦ by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_comm ((k + 1 : ℕ) : ℝ) p, Real.rpow_mul zero_le_two, Real.rpow_natCast,
      pow_succ', mul_inv, inv_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne]
    have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := h1r.ne'
      field_simp; ring
    rw [heq, div_eq_mul_inv]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N] : 1 - r ^ N ≤ 1)
        (inv_nonneg.mpr h1r.le)
  have hsimp : r * (1 - r)⁻¹ = ((2 : ℝ) ^ p - 1)⁻¹ := by
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
    have h2p1 : (2 : ℝ) ^ p - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow one_lt_two hp)).ne'
    have h1r' : 1 - ((2 : ℝ) ^ p)⁻¹ ≠ 0 := h1r.ne'
    dsimp only [r]
    field_simp
  calc r * ∑ k ∈ Finset.range N, r ^ k ≤ r * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom hr_pos.le
    _ = ((2 : ℝ) ^ p - 1)⁻¹ := hsimp

/-- **`p`-Banach interval convexity inequality**:
in a `p`-subadditive `K`-quasi-normed space (`0 < p ≤ 1`), for any finite family `(x j)_{j ∈ J}`,
anchor vector `g`, and real scalars `a j ∈ [0, 1]`, if `‖g + ∑ j ∈ A, x j‖ ≤ M` for every
`A ⊆ J`, then `‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ≤ pConvexityConst p * M`. -/
theorem IsPSubadditiveNorm.norm_add_sum_smul_le_of_mem_Icc
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (g : X) (a : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1) {M : ℝ}
    (hM : ∀ A ⊆ J, ‖g + ∑ j ∈ A, x j‖ ≤ M) :
    ‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ≤ pConvexityConst p * M := by
  classical
  have hM0 : 0 ≤ M := (hX.norm_nonneg (g + ∑ j ∈ (∅ : Finset ι), x j)).trans
    (hM ∅ (Finset.empty_subset J))
  set C : ℝ := ‖g‖ ^ p + ∑ j ∈ J, ‖x j‖ ^ p
  have hstep : ∀ N : ℕ,
      ‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ^ p ≤
        ((2 : ℝ) ^ p - 1)⁻¹ * M ^ p + (((2 : ℝ) ^ N)⁻¹) ^ p * C := fun N ↦ by
    have hex : ∀ j : ι, ∃ r : ℝ,
        (j ∈ J → 0 ≤ r ∧ r ≤ 1 ∧
          a j = (∑ k ∈ Finset.range N, ((dyadicBit (a j) (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1))) +
            r / (2 : ℝ) ^ N) := fun j ↦ by
      by_cases hj : j ∈ J
      · obtain ⟨r, hr0, hr1, hreq⟩ := dyadic_expansion_remainder (ha j hj).1 (ha j hj).2 N
        exact ⟨r, fun _ ↦ ⟨hr0, hr1, hreq⟩⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    choose r hr using hex
    let A : ℕ → Finset ι := fun k ↦ J.filter (fun j ↦ dyadicBit (a j) (k + 1) = 1)
    have hA_sub : ∀ k, A k ⊆ J := fun k ↦ Finset.filter_subset _ J
    have hrem_id : (1 : ℝ) = (∑ k ∈ Finset.range N, ((1 : ℝ) / (2 : ℝ) ^ (k + 1))) +
        (1 : ℝ) / (2 : ℝ) ^ N := dyadic_one_decomp N
    have hdecomp : g + ∑ j ∈ J, (a j : 𝕜) • x j =
        (∑ k ∈ Finset.range N,
          ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ A k, x j)) +
        ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ J, (r j : 𝕜) • x j) := by
      have hg_part : g = (∑ k ∈ Finset.range N, ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • g) +
          ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • g := by
        rw [← Finset.sum_smul, ← add_smul]
        have hcast : (∑ k ∈ Finset.range N, ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜)) +
            ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) = (1 : 𝕜) := by
          have := congrArg (algebraMap ℝ 𝕜) hrem_id
          simpa only [map_one, map_add, map_sum, one_div] using this.symm
        rw [hcast, one_smul]
      have hx_part : ∑ j ∈ J, (a j : 𝕜) • x j =
          (∑ k ∈ Finset.range N, ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • ∑ j ∈ A k, x j) +
          ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • ∑ j ∈ J, (r j : 𝕜) • x j := by
        have hinner : ∀ j ∈ J, (a j : 𝕜) • x j =
            (∑ k ∈ Finset.range N,
              (((dyadicBit (a j) (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1) : ℝ) : 𝕜) • x j) +
            ((r j / (2 : ℝ) ^ N : ℝ) : 𝕜) • x j := fun j hj ↦ by
          rw [← Finset.sum_smul, ← add_smul]
          congr 1
          have := congrArg (algebraMap ℝ 𝕜) (hr j hj).2.2
          simpa only [map_add, map_sum] using this
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases dyadicBit_eq_zero_or_one (a j) (k + 1) with h0 | h1
          · simp [h0]
          · simp [h1, one_div]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, div_eq_inv_mul, RCLike.ofReal_mul]
      calc g + ∑ j ∈ J, (a j : 𝕜) • x j
          = ((∑ k ∈ Finset.range N, ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • g) +
              ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • g) +
            ((∑ k ∈ Finset.range N, ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • ∑ j ∈ A k, x j) +
              ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • ∑ j ∈ J, (r j : 𝕜) • x j) := by
            rw [← hg_part, ← hx_part]
        _ = (∑ k ∈ Finset.range N,
              ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ A k, x j)) +
            ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ J, (r j : 𝕜) • x j) := by
            simp_rw [smul_add, Finset.sum_add_distrib]; abel
    have hrem_bound : ‖g + ∑ j ∈ J, (r j : 𝕜) • x j‖ ^ p ≤ C := by
      calc ‖g + ∑ j ∈ J, (r j : 𝕜) • x j‖ ^ p
          ≤ ‖g‖ ^ p + ‖∑ j ∈ J, (r j : 𝕜) • x j‖ ^ p := hp.norm_add_rpow_le _ _
        _ ≤ ‖g‖ ^ p + ∑ j ∈ J, ‖(r j : 𝕜) • x j‖ ^ p :=
            add_le_add_right (hp.norm_sum_rpow_le hX.norm_zero J _) _
        _ ≤ ‖g‖ ^ p + ∑ j ∈ J, ‖x j‖ ^ p := by
            refine add_le_add_right (Finset.sum_le_sum fun j hj ↦ ?_) _
            rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hr j hj).1]
            exact Real.rpow_le_rpow (mul_nonneg (hr j hj).1 (hX.norm_nonneg _))
              (mul_le_of_le_one_left (hX.norm_nonneg _) (hr j hj).2.1) hp.pos.le
    calc ‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ^ p
        = ‖(∑ k ∈ Finset.range N,
              ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ A k, x j)) +
            ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ J, (r j : 𝕜) • x j)‖ ^ p := by rw [hdecomp]
      _ ≤ ‖∑ k ∈ Finset.range N,
              ((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ A k, x j)‖ ^ p +
            ‖((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ J, (r j : 𝕜) • x j)‖ ^ p :=
            hp.norm_add_rpow_le _ _
      _ ≤ (∑ k ∈ Finset.range N,
              ‖((((2 : ℝ) ^ (k + 1))⁻¹ : ℝ) : 𝕜) • (g + ∑ j ∈ A k, x j)‖ ^ p) +
            (((2 : ℝ) ^ N)⁻¹) ^ p * ‖g + ∑ j ∈ J, (r j : 𝕜) • x j‖ ^ p := by
            refine add_le_add (hp.norm_sum_rpow_le hX.norm_zero _ _) ?_
            rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
              Real.mul_rpow (by positivity) (hX.norm_nonneg _)]
      _ ≤ (∑ k ∈ Finset.range N, (((2 : ℝ) ^ (k + 1))⁻¹) ^ p * M ^ p) +
            (((2 : ℝ) ^ N)⁻¹) ^ p * C := by
            refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
              (mul_le_mul_of_nonneg_left hrem_bound (by positivity))
            rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
              Real.mul_rpow (by positivity) (hX.norm_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hX.norm_nonneg _) (hM (A k) (hA_sub k)) hp.pos.le) (by positivity)
      _ = (∑ k ∈ Finset.range N, (((2 : ℝ) ^ (k + 1))⁻¹) ^ p) * M ^ p +
            (((2 : ℝ) ^ N)⁻¹) ^ p * C := by rw [← Finset.sum_mul]
      _ ≤ ((2 : ℝ) ^ p - 1)⁻¹ * M ^ p + (((2 : ℝ) ^ N)⁻¹) ^ p * C :=
            add_le_add_left (mul_le_mul_of_nonneg_right (geom_sum_two_neg_rpow_le hp.pos N)
              (Real.rpow_nonneg hM0 p)) _
  have htend_rem : Filter.Tendsto (fun N : ℕ ↦ (((2 : ℝ) ^ N)⁻¹) ^ p * C) Filter.atTop (𝓝 0) := by
    have hr : (0 : ℝ) ≤ ((2 : ℝ) ^ p)⁻¹ := by positivity
    have hr1 : ((2 : ℝ) ^ p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hp.pos)
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const C
    simp only [zero_mul] at hpow
    refine hpow.congr fun N ↦ ?_
    congr 1
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ p) N,
      ← Real.rpow_mul zero_le_two, mul_comm p (N : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_natCast]
  have hlim : ‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ^ p ≤ ((2 : ℝ) ^ p - 1)⁻¹ * M ^ p :=
    ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add htend_rem)
      (Eventually.of_forall hstep)
  rw [← pConvexityConst_rpow hp.pos,
    ← Real.mul_rpow (pConvexityConst_pos hp.pos).le hM0] at hlim
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hlim
    (one_div_pos.mpr hp.pos).le
  rwa [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    ← Real.rpow_mul (mul_nonneg (pConvexityConst_pos hp.pos).le hM0),
    mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hfinal

/-- `Finset.sup'` form of the `p`-Banach interval convexity inequality:
`‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ≤`
`pConvexityConst p * J.powerset.sup' _ (fun A ↦ ‖g + ∑ j ∈ A, x j‖)`. -/
theorem IsPSubadditiveNorm.norm_add_sum_smul_le_sup'_powerset
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (g : X) (a : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1) :
    ‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ≤
      pConvexityConst p * J.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset J)⟩
        (fun A ↦ ‖g + ∑ j ∈ A, x j‖) :=
  hp.norm_add_sum_smul_le_of_mem_Icc hX J x g a ha fun _ hA ↦
    Finset.le_sup' (fun B ↦ ‖g + ∑ j ∈ B, x j‖) (Finset.mem_powerset.mpr hA)

/-- `sSup` form of the `p`-Banach interval convexity inequality:
`‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ≤ pConvexityConst p * sSup {‖g + ∑ j ∈ A, x j‖ | A ⊆ J}`. -/
theorem IsPSubadditiveNorm.norm_add_sum_smul_le_sSup_powerset
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (g : X) (a : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1) :
    ‖g + ∑ j ∈ J, (a j : 𝕜) • x j‖ ≤
      pConvexityConst p * sSup {r : ℝ | ∃ A ⊆ J, r = ‖g + ∑ j ∈ A, x j‖} := by
  have hbdd : BddAbove {r : ℝ | ∃ A ⊆ J, r = ‖g + ∑ j ∈ A, x j‖} := by
    refine ⟨J.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset J)⟩
      (fun A ↦ ‖g + ∑ j ∈ A, x j‖), ?_⟩
    rintro r ⟨A, hA, rfl⟩
    exact Finset.le_sup' (fun B ↦ ‖g + ∑ j ∈ B, x j‖) (Finset.mem_powerset.mpr hA)
  exact hp.norm_add_sum_smul_le_of_mem_Icc hX J x g a ha fun A hA ↦
    le_csSup hbdd ⟨A, hA, rfl⟩

/-- Zero-anchor specialization (`g = 0`) of the `p`-Banach interval convexity inequality. -/
theorem IsPSubadditiveNorm.norm_sum_smul_le_of_mem_Icc
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (a : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1) {M : ℝ}
    (hM : ∀ A ⊆ J, ‖∑ j ∈ A, x j‖ ≤ M) :
    ‖∑ j ∈ J, (a j : 𝕜) • x j‖ ≤ pConvexityConst p * M := by
  simpa only [zero_add] using hp.norm_add_sum_smul_le_of_mem_Icc hX J x 0 a ha
    (fun A hA ↦ by simpa only [zero_add] using hM A hA)

/-- **`p`-Banach unit-disk convexity inequality**:
in a `p`-subadditive `K`-quasi-normed space over `𝕜 ∈ {ℝ, ℂ}` (`0 < p ≤ 1`), for any finite family
`(x j)_{j ∈ J}`, anchor vector `g`, and scalars `a : ι → 𝕜` with `‖a j‖ ≤ 1`, if
`‖g + ∑ j ∈ J, ε j • x j‖ ≤ M` for every choice of unit scalars `ε : ι → 𝕜` (`‖ε j‖ = 1` on `J`),
then `‖g + ∑ j ∈ J, a j • x j‖ ≤ pConvexityConst p * M`. -/
theorem IsPSubadditiveNorm.norm_add_sum_smul_le_of_norm_le_one
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (g : X) (a : ι → 𝕜)
    (ha : ∀ j ∈ J, ‖a j‖ ≤ 1) {M : ℝ}
    (hM : ∀ ε : ι → 𝕜, (∀ j ∈ J, ‖ε j‖ = 1) → ‖g + ∑ j ∈ J, ε j • x j‖ ≤ M) :
    ‖g + ∑ j ∈ J, a j • x j‖ ≤ pConvexityConst p * M := by
  classical
  let u : ι → 𝕜 := fun j ↦ if a j = 0 then 1 else ((‖a j‖ : 𝕜))⁻¹ * a j
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ by
    dsimp only [u]
    split_ifs with h0
    · exact norm_one
    · have hpos : 0 < ‖a j‖ := norm_pos_iff.mpr h0
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have ha_eq : ∀ j, a j = ((‖a j‖ : ℝ) : 𝕜) * u j := fun j ↦ by
    dsimp only [u]
    split_ifs with h0
    · simp [h0]
    · have hne : ((‖a j‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  let t : ι → ℝ := fun j ↦ (1 + ‖a j‖) / 2
  have ht : ∀ j ∈ J, 0 ≤ t j ∧ t j ≤ 1 := fun j hj ↦ by
    dsimp only [t]
    exact ⟨by linarith [_root_.norm_nonneg (a j)], by linarith [ha j hj]⟩
  let g' : X := g - ∑ j ∈ J, u j • x j
  let y : ι → X := fun j ↦ (2 : 𝕜) • (u j • x j)
  have hrew : g + ∑ j ∈ J, a j • x j = g' + ∑ j ∈ J, (t j : 𝕜) • y j := by
    have hsum : ∑ j ∈ J, (t j : 𝕜) • y j =
        (∑ j ∈ J, u j • x j) + ∑ j ∈ J, a j • x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ht_cast : (t j : 𝕜) * (2 : 𝕜) = 1 + ((‖a j‖ : ℝ) : 𝕜) := by
        dsimp only [t]
        rw [RCLike.ofReal_div, RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_ofNat]
        have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
        field_simp
      dsimp only [y]
      rw [smul_smul, ht_cast, add_smul, one_smul, smul_smul, ← ha_eq j]
    dsimp only [g']
    rw [hsum]; abel
  rw [hrew]
  refine hp.norm_add_sum_smul_le_of_mem_Icc hX J y g' t ht fun A hA ↦ ?_
  let ε : ι → 𝕜 := fun j ↦ if j ∈ A then u j else -u j
  have hε : ∀ j ∈ J, ‖ε j‖ = 1 := fun j _ ↦ by
    dsimp only [ε]; split_ifs <;> simp [hu_norm j]
  have heq : g' + ∑ j ∈ A, y j = g + ∑ j ∈ J, ε j • x j := by
    have hsplit : ∑ j ∈ J, ε j • x j =
        (∑ j ∈ A, u j • x j) - ∑ j ∈ J \ A, u j • x j := by
      rw [← Finset.sum_sdiff hA, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [ε, hj]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
        simp [ε, hnot]
    have hJ : ∑ j ∈ J, u j • x j = (∑ j ∈ A, u j • x j) + ∑ j ∈ J \ A, u j • x j := by
      rw [add_comm, Finset.sum_sdiff hA]
    have hyA : ∑ j ∈ A, y j = (∑ j ∈ A, u j • x j) + ∑ j ∈ A, u j • x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [y]; rw [two_smul]
    dsimp only [g']
    rw [hsplit, hJ, hyA]; abel
  rw [heq]
  exact hM ε hε

/-- `sSup` form of the `p`-Banach unit-disk convexity inequality:
`‖g + ∑ j ∈ J, a j • x j‖ ≤`
`pConvexityConst p * sSup {‖g + ∑ j ∈ J, ε j • x j‖ | ∀ j ∈ J, ‖ε j‖ = 1}`. -/
theorem IsPSubadditiveNorm.norm_add_sum_smul_le_sSup_unit
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (g : X) (a : ι → 𝕜)
    (ha : ∀ j ∈ J, ‖a j‖ ≤ 1) :
    ‖g + ∑ j ∈ J, a j • x j‖ ≤
      pConvexityConst p *
        sSup {r : ℝ | ∃ ε : ι → 𝕜, (∀ j ∈ J, ‖ε j‖ = 1) ∧ r = ‖g + ∑ j ∈ J, ε j • x j‖} := by
  have hbdd :
      BddAbove {r : ℝ | ∃ ε : ι → 𝕜, (∀ j ∈ J, ‖ε j‖ = 1) ∧ r = ‖g + ∑ j ∈ J, ε j • x j‖} := by
    refine ⟨(‖g‖ ^ p + ∑ j ∈ J, ‖x j‖ ^ p) ^ (1 / p), ?_⟩
    rintro r ⟨ε, hε, rfl⟩
    have hle : ‖g + ∑ j ∈ J, ε j • x j‖ ^ p ≤ ‖g‖ ^ p + ∑ j ∈ J, ‖x j‖ ^ p := by
      calc ‖g + ∑ j ∈ J, ε j • x j‖ ^ p
          ≤ ‖g‖ ^ p + ‖∑ j ∈ J, ε j • x j‖ ^ p := hp.norm_add_rpow_le _ _
        _ ≤ ‖g‖ ^ p + ∑ j ∈ J, ‖ε j • x j‖ ^ p :=
            add_le_add_right (hp.norm_sum_rpow_le hX.norm_zero J _) _
        _ = ‖g‖ ^ p + ∑ j ∈ J, ‖x j‖ ^ p := by
            congr 1; refine Finset.sum_congr rfl fun j hj ↦ by rw [hX.norm_smul, hε j hj, one_mul]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hle
      (one_div_pos.mpr hp.pos).le
    rwa [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hpow
  exact hp.norm_add_sum_smul_le_of_norm_le_one hX J x g a ha fun ε hε ↦
    le_csSup hbdd ⟨ε, hε, rfl⟩

/-- Zero-anchor specialization (`g = 0`) of `p`-Banach convexity, Part (2). -/
theorem IsPSubadditiveNorm.norm_sum_smul_le_of_norm_le_one
    (hp : IsPSubadditiveNorm X p) (hX : IsQuasiNorm 𝕜 X K)
    (J : Finset ι) (x : ι → X) (a : ι → 𝕜)
    (ha : ∀ j ∈ J, ‖a j‖ ≤ 1) {M : ℝ}
    (hM : ∀ ε : ι → 𝕜, (∀ j ∈ J, ‖ε j‖ = 1) → ‖∑ j ∈ J, ε j • x j‖ ≤ M) :
    ‖∑ j ∈ J, a j • x j‖ ≤ pConvexityConst p * M := by
  simpa only [zero_add] using hp.norm_add_sum_smul_le_of_norm_le_one hX J x 0 a ha
    (fun ε hε ↦ by simpa only [zero_add] using hM ε hε)

end PBanachConvexity

/-! ### Section 4: Concrete witnesses on `ℝ` (`p = 1`) and `EllHalfTwo` (`p = 1/2`) -/

section Witnesses

private lemma sqrt_abs_add_le_aux (x y : ℝ) :
    Real.sqrt |x + y| ≤ Real.sqrt |x| + Real.sqrt |y| := by
  refine (Real.sqrt_le_sqrt (abs_add_le x y)).trans ?_
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y),
    mul_nonneg (Real.sqrt_nonneg |x|) (Real.sqrt_nonneg |y|)]

/-- Positive `p`-subadditive witness: `EllHalfTwo` ($\ell^{1/2}_2$) is `(1/2)`-subadditive
(`IsPSubadditiveNorm EllHalfTwo (1 / 2)`). -/
theorem isPSubadditiveNorm_ellHalfTwo : IsPSubadditiveNorm EllHalfTwo (1 / 2) := by
  rw [isPSubadditiveNorm_iff]
  refine ⟨by norm_num, by norm_num, isQuasiNorm_ellHalfTwo.norm_nonneg, fun p q ↦ ?_⟩
  have hsqrt : ∀ z : EllHalfTwo, ‖z‖ ^ (1 / 2 : ℝ) = Real.sqrt |z.fst| + Real.sqrt |z.snd| := by
    intro z
    rw [← Real.sqrt_eq_rpow, EllHalfTwo.norm_def,
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [hsqrt (p + q), hsqrt p, hsqrt q, EllHalfTwo.add_fst, EllHalfTwo.add_snd]
  linarith [sqrt_abs_add_le_aux p.fst q.fst, sqrt_abs_add_le_aux p.snd q.snd]

/-- Negative sharpness witness: `EllHalfTwo` ($\ell^{1/2}_2$) fails
`IsPSubadditiveNorm EllHalfTwo p` for every `p > 1 / 2`. -/
theorem not_isPSubadditiveNorm_ellHalfTwo_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ¬ IsPSubadditiveNorm EllHalfTwo p := by
  intro h
  have hle := h.norm_add_rpow_le EllHalfTwo.e₁ EllHalfTwo.e₂
  rw [EllHalfTwo.norm_e₁_add_e₂, EllHalfTwo.norm_e₁, EllHalfTwo.norm_e₂, Real.one_rpow] at hle
  have h4 : (2 : ℝ) < (4 : ℝ) ^ p := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_mul zero_le_two]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (1 : ℝ) < 2 * p)
  linarith

/-- Concrete `p = 1` witness on `ℝ`: `pConvexityConst 1 = 1` recovers classical convexity
on finite signed sums of real numbers. -/
theorem norm_add_sum_smul_real_witness (J : Finset ℕ) (x : ℕ → ℝ) (g : ℝ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ J, |a j| ≤ 1) {M : ℝ}
    (hM : ∀ ε : ℕ → ℝ, (∀ j ∈ J, |ε j| = 1) → |g + ∑ j ∈ J, ε j * x j| ≤ M) :
    |g + ∑ j ∈ J, a j * x j| ≤ M := by
  have h := (isPSubadditiveNorm_one_ofNormedSpace ℝ).norm_add_sum_smul_le_of_norm_le_one
    (IsQuasiNorm.ofNormedSpace ℝ ℝ) J x g a
    (fun j hj ↦ by simpa [Real.norm_eq_abs] using ha j hj)
    (fun ε hε ↦ by
      simpa [Real.norm_eq_abs] using
        hM ε (fun j hj ↦ by simpa [Real.norm_eq_abs] using hε j hj))
  simpa [pConvexityConst_one, Real.norm_eq_abs] using h

/-- Concrete `p = 1/2` witness on `EllHalfTwo`: interval convexity with explicit constant
`pConvexityConst (1 / 2) = (√2 - 1)⁻¹ ^ 2`. -/
theorem norm_add_sum_smul_ellHalfTwo_witness (J : Finset ℕ) (x : ℕ → EllHalfTwo)
    (g : EllHalfTwo) (a : ℕ → ℝ) (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1) {M : ℝ}
    (hM : ∀ A ⊆ J, ‖g + ∑ j ∈ A, x j‖ ≤ M) :
    ‖g + ∑ j ∈ J, a j • x j‖ ≤ (Real.sqrt 2 - 1)⁻¹ ^ 2 * M := by
  rw [← pConvexityConst_half]
  exact isPSubadditiveNorm_ellHalfTwo.norm_add_sum_smul_le_of_mem_Icc
    isQuasiNorm_ellHalfTwo J x g a ha hM

/-- Concrete Aoki–Rolewicz exponent evaluation at `K = 2`: `aokiRolewiczExponent 2 = 1 / 2`. -/
theorem aokiRolewiczExponent_two : aokiRolewiczExponent 2 = 1 / 2 := by
  rw [aokiRolewiczExponent_def, show (2 * 2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
    Nat.cast_ofNat]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

end Witnesses

end NormedSpace
