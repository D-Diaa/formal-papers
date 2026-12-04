module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Continuous-Endpoint and Moving-Grid Euler–Maclaurin Summation

Continuous-endpoint Euler–Maclaurin summation over $\lceil a \rceil \le k \le \lfloor b \rfloor$
($a \le b$), moving-grid identities and remainder bounds for $x_k = x_0 + h k$ ($h > 0$),
cellwise and midpoint-shifted specializations, and sharpness counterexamples against unsigned
derivative bounds, building on `PaperLib.Analysis.Asymptotics.EulerMaclaurin`.

## Main declarations

* `Asymptotics.periodicBernoulli_three_intCast`, `Asymptotics.abs_periodicBernoulli_three_le`,
  `Asymptotics.intervalIntegrable_periodicBernoulli_mul_of_continuousOn`,
  `Asymptotics.integral_periodicBernoulli_mul_add_eq_sub`.
* `Asymptotics.sum_Icc_ceil_floor_eq_integral_first_order_of_hasDerivAt`,
  `Asymptotics.sum_Icc_ceil_floor_eq_integral_first_order`,
  `Asymptotics.abs_sum_Icc_ceil_floor_sub_integral_first_order_le_integral`,
  `Asymptotics.abs_sum_Icc_ceil_floor_sub_integral_first_order_le`,
  `Asymptotics.sum_Icc_ceil_floor_eq_integral_second_order_of_hasDerivAt`,
  `Asymptotics.sum_Icc_ceil_floor_eq_integral_second_order`,
  `Asymptotics.abs_sum_Icc_ceil_floor_sub_integral_second_order_le_integral`,
  `Asymptotics.abs_sum_Icc_ceil_floor_sub_integral_second_order_le`,
  `Asymptotics.sum_Icc_ceil_floor_eq_integral_third_order_of_hasDerivAt`.
* `Asymptotics.movingGrid_sum_first_order_of_hasDerivAt`,
  `Asymptotics.movingGrid_sum_second_order_of_hasDerivAt`,
  `Asymptotics.movingGrid_sum_third_order_of_hasDerivAt`,
  `Asymptotics.abs_movingGrid_riemannSum_sub_integral_first_order_le_of_hasDerivAt`,
  `Asymptotics.abs_movingGrid_riemannSum_sub_integral_first_order_le`,
  `Asymptotics.abs_movingGrid_riemannSum_sub_integral_le`,
  `Asymptotics.abs_movingGrid_second_order_cell_le_of_hasDerivAt`,
  `Asymptotics.abs_movingGrid_second_order_le_of_hasDerivAt`,
  `Asymptotics.abs_movingGrid_second_order_le`,
  `Asymptotics.abs_midpoint_movingGrid_second_order_le_of_hasDerivAt`.
* `Asymptotics.counterexample_first_order_unsigned_deriv`,
  `Asymptotics.counterexample_second_order_unsigned_deriv`.
-/

public section

open Set MeasureTheory intervalIntegral

namespace Asymptotics

/-! ### 1. Periodic Bernoulli Integration by Parts and Order-3 Bound -/

private lemma ceil_eq_floor_of_eq {a : ℝ} (ha : (⌊a⌋ : ℝ) = a) : ⌈a⌉ = ⌊a⌋ :=
  Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma ceil_eq_floor_add_one_of_ne {a : ℝ} (ha : (⌊a⌋ : ℝ) ≠ a) : ⌈a⌉ = ⌊a⌋ + 1 :=
  Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [lt_of_le_of_ne (Int.floor_le a) ha],
    by push_cast; exact (Int.lt_floor_add_one a).le⟩

/-- At every integer $k \in \mathbb{Z}$, $\tilde{B}_3(k) = 0$. -/
lemma periodicBernoulli_three_intCast (k : ℤ) : periodicBernoulli 3 k = 0 := by
  rw [periodicBernoulli_intCast, bernoulli_eq_zero_of_odd (by decide) (by decide), Rat.cast_zero]

/-- Uniform bound $|\tilde{B}_3(x)| \le 1 / 8$ for all $x \in \mathbb{R}$. -/
theorem abs_periodicBernoulli_three_le (x : ℝ) : |periodicBernoulli 3 x| ≤ 1 / 8 := by
  rw [periodicBernoulli_def, bernoulliFun]
  simp only [Polynomial.bernoulli_def, Finset.sum_range_succ,
    bernoulli_eq_zero_of_odd (n := 3) (by decide) (by decide)]
  norm_num
  have h0 := Int.fract_nonneg x; have h1 := (Int.fract_lt_one x).le
  have hp : |Int.fract x * (Int.fract x - 1)| ≤ 1 / 4 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr h1)),
      show -(Int.fract x * (Int.fract x - 1)) = 1 / 4 - (Int.fract x - 1 / 2) ^ 2 by ring]
    exact sub_le_self (1 / 4) (sq_nonneg _)
  rw [show 1 / 2 * Int.fract x + -(3 / 2 * Int.fract x ^ 2) + Int.fract x ^ 3 =
      (Int.fract x * (Int.fract x - 1)) * (Int.fract x - 1 / 2) by ring, abs_mul]
  have hhalf : |Int.fract x - 1 / 2| ≤ 1 / 2 := abs_le.mpr
    ⟨by simp [h0], (sub_le_sub_right h1 (1 / 2 : ℝ)).trans_eq (by norm_num)⟩
  exact (mul_le_mul hp hhalf (abs_nonneg _) (by positivity)).trans_eq (by norm_num)

private lemma interval_cell_induction (P : ℝ → ℝ → Prop)
    (hbase : ∀ a b, a ≤ b → b ≤ (⌊a⌋ : ℝ) + 1 → P a b)
    (hstep : ∀ a c b, a ≤ c → c ≤ b → P a c → P c b → P a b) {a b : ℝ} (hab : a ≤ b) : P a b := by
  have aux : ∀ N : ℕ, ∀ a b : ℝ, a ≤ b → b ≤ (⌊a⌋ : ℝ) + 1 + N → P a b := by
    intro N; induction N with
    | zero => exact fun a b hab hb ↦ hbase a b hab (by simpa using hb)
    | succ N ih =>
      intro a b hab hb; by_cases hle : b ≤ (⌊a⌋ : ℝ) + 1
      · exact hbase a b hab hle
      · have hfl : ⌊(⌊a⌋ : ℝ) + 1⌋ = ⌊a⌋ + 1 := by
          rw [show (⌊a⌋ : ℝ) + 1 = ((⌊a⌋ + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        exact hstep a ((⌊a⌋ : ℝ) + 1) b (Int.lt_floor_add_one a).le (not_le.mp hle).le
          (hbase a _ (Int.lt_floor_add_one a).le le_rfl) (ih _ b (not_le.mp hle).le
            (by rw [hfl, Int.cast_add, Int.cast_one]; push_cast at hb ⊢; linarith))
  have : (((⌊b⌋ - ⌊a⌋).toNat : ℕ) : ℝ) = (⌊b⌋ : ℝ) - ⌊a⌋ := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hab))
  exact aux (⌊b⌋ - ⌊a⌋).toNat a b hab (by linarith [Int.lt_floor_add_one b])

/-- If $a \le b$ and $g$ is continuous on $[a, b]$, then $x \mapsto \tilde{B}_n(x) g(x)$ is
interval-integrable on $[a, b]$ for every $n \in \mathbb{N}$. -/
theorem intervalIntegrable_periodicBernoulli_mul_of_continuousOn (n : ℕ) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun x ↦ periodicBernoulli n x * g x) volume a b := by
  refine interval_cell_induction (fun u v ↦ ContinuousOn g (Icc u v) →
      IntervalIntegrable (fun x ↦ periodicBernoulli n x * g x) volume u v)
    (fun u v huv hv hg' ↦ ?_) (fun u c v huc hcv h1 h2 hg' ↦ (h1 (hg'.mono
      (Icc_subset_Icc_right hcv))).trans (h2 (hg'.mono (Icc_subset_Icc_left huc)))) hab hg
  refine ((((continuous_bernoulliFun n).comp (continuous_id.sub
    (continuous_const (y := (⌊u⌋ : ℝ))))).continuousOn).mul hg'
    |>.intervalIntegrable_of_Icc huv).congr_ae ?_
  rw [uIoc_of_le huv, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  exact congrArg (· * g x) (periodicBernoulli_eq_of_mem_Ioo n
    ⟨lt_of_le_of_lt (Int.floor_le u) hx.1, lt_of_lt_of_le hx.2 hv⟩).symm

/-- **Piecewise integration by parts for higher-order periodic Bernoulli kernels**. -/
theorem integral_periodicBernoulli_mul_add_eq_sub {n : ℕ} (hn : 1 ≤ n) {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Icc a b)) :
    (n + 1 : ℝ) * (∫ x in a..b, periodicBernoulli n x * g x) +
        (∫ x in a..b, periodicBernoulli (n + 1) x * g' x) =
      periodicBernoulli (n + 1) b * g b - periodicBernoulli (n + 1) a * g a := by
  refine interval_cell_induction (fun u v ↦ (∀ x ∈ Icc u v, HasDerivAt g (g' x) x) →
      ContinuousOn g' (Icc u v) → (n + 1 : ℝ) * (∫ x in u..v, periodicBernoulli n x * g x) +
        (∫ x in u..v, periodicBernoulli (n + 1) x * g' x) =
        periodicBernoulli (n + 1) v * g v - periodicBernoulli (n + 1) u * g u)
    (fun u v huv hv hgu hgu' ↦ ?_) (fun u c v huc hcv h1 h2 hgu hgu' ↦ ?_) hab hg hg'
  · have hgc : ContinuousOn g (Icc u v) := fun x hx ↦ (hgu x hx).continuousAt.continuousWithinAt
    have hi1 := (intervalIntegrable_periodicBernoulli_mul_of_continuousOn n huv hgc).const_mul
      (n + 1 : ℝ)
    have hi2 := intervalIntegrable_periodicBernoulli_mul_of_continuousOn (n + 1) huv hgu'
    have hftc := integral_eq_sub_of_hasDerivAt_of_le huv
      ((continuous_periodicBernoulli (by omega)).continuousOn.mul hgc)
      (fun x hx ↦ ((hasDerivAt_periodicBernoulli_succ n
        ⟨lt_of_le_of_lt (Int.floor_le u) hx.1, lt_of_lt_of_le hx.2 hv⟩).mul
          (hgu x ⟨hx.1.le, hx.2.le⟩)).congr_deriv (by ring)) (hi1.add hi2)
    rwa [integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  · have hgc : ContinuousOn g (Icc u v) := fun x hx ↦ (hgu x hx).continuousAt.continuousWithinAt
    rw [← integral_add_adjacent_intervals (intervalIntegrable_periodicBernoulli_mul_of_continuousOn
          n huc (hgc.mono (Icc_subset_Icc_right hcv)))
        (intervalIntegrable_periodicBernoulli_mul_of_continuousOn n hcv
          (hgc.mono (Icc_subset_Icc_left huc))),
      ← integral_add_adjacent_intervals (intervalIntegrable_periodicBernoulli_mul_of_continuousOn
          (n + 1) huc (hgu'.mono (Icc_subset_Icc_right hcv)))
        (intervalIntegrable_periodicBernoulli_mul_of_continuousOn (n + 1) hcv
          (hgu'.mono (Icc_subset_Icc_left huc)))]
    linarith [h1 (fun x hx ↦ hgu x (Icc_subset_Icc_right hcv hx))
      (hgu'.mono (Icc_subset_Icc_right hcv)), h2 (fun x hx ↦ hgu x (Icc_subset_Icc_left huc hx))
      (hgu'.mono (Icc_subset_Icc_left huc))]

/-! ### 2. Continuous-Endpoint Euler–Maclaurin Summation -/

private lemma sum_Ioc_floor_eq_integral_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n = (∫ x in a..b, f x) - periodicBernoulli 1 b * f b +
      periodicBernoulli 1 a * f a + ∫ x in a..b, periodicBernoulli 1 x * f' x := by
  have hps : ∀ x ∈ Icc a b, partialSumIoc (fun _ : ℤ ↦ (1 : ℝ)) a x = (⌊x⌋ : ℝ) - ⌊a⌋ := fun x hx ↦
    by rw [partialSumIoc_apply, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
       exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hx.1))
  have habel := sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt
    (fun _ : ℤ ↦ (1 : ℝ)) hab hf (hf'.intervalIntegrable_of_Icc hab)
  simp only [one_mul, hps b ⟨hab, le_rfl⟩] at habel
  have hfc : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hfl_int := intervalIntegrable_partialSumIoc_mul (fun _ : ℤ ↦ (1 : ℝ)) hab
    (hf'.intervalIntegrable_of_Icc hab)
  have hpb_int := intervalIntegrable_periodicBernoulli_mul_of_continuousOn 1 hab hf'
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hab
    (((continuousOn_id.sub continuousOn_const).add continuousOn_const).mul hfc)
    (fun x hx ↦ ((by simpa using ((hasDerivAt_id x).sub_const a).add_const (periodicBernoulli 1 a) :
      HasDerivAt (fun y : ℝ ↦ y - a + periodicBernoulli 1 a) 1 x).mul
        (hf x ⟨hx.1.le, hx.2.le⟩)).congr_deriv (by
      rw [hps x ⟨hx.1.le, hx.2.le⟩, periodicBernoulli_one_eq, periodicBernoulli_one_eq,
        Int.fract, Int.fract]; ring)) ((hf_int.add hfl_int).add hpb_int)
  rw [integral_add (hf_int.add hfl_int) hpb_int, integral_add hf_int hfl_int] at hftc
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq] at hftc
  rw [habel, show (⌊b⌋ : ℝ) - ⌊a⌋ = (b - a) - (periodicBernoulli 1 b - periodicBernoulli 1 a) by
    rw [periodicBernoulli_one_eq, periodicBernoulli_one_eq, Int.fract, Int.fract]; ring]; linarith

private lemma sum_Icc_ceil_floor_combine (f : ℝ → ℝ) {a b I_val R_val : ℝ} (hab : a ≤ b)
    (heq : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n =
      I_val - periodicBernoulli 1 b * f b + periodicBernoulli 1 a * f a + R_val) :
    ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k = I_val - bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a -
      bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b + R_val := by
  have hsplit : ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k =
      (∑ k ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f k) + if (⌊a⌋ : ℝ) = a then f a else 0 := by
    by_cases ha : (⌊a⌋ : ℝ) = a
    · have := Int.floor_mono hab
      rw [show Finset.Icc ⌈a⌉ ⌊b⌋ = insert ⌊a⌋ (Finset.Ioc ⌊a⌋ ⌊b⌋) by ext k; simp only
        [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc, ceil_eq_floor_of_eq ha]; omega,
        Finset.sum_insert (by simp)]; simp [ha]; ring
    · rw [show Finset.Icc ⌈a⌉ ⌊b⌋ = Finset.Ioc ⌊a⌋ ⌊b⌋ by ext k; simp only
        [Finset.mem_Icc, Finset.mem_Ioc, ceil_eq_floor_add_one_of_ne ha]; omega]; simp [ha]
  have ha : periodicBernoulli 1 a + (if (⌊a⌋ : ℝ) = a then 1 else 0) =
      -bernoulliFun 1 ((⌈a⌉ : ℝ) - a) := by
    rw [periodicBernoulli_one_eq, bernoulliFun_one, Int.fract]; by_cases h : (⌊a⌋ : ℝ) = a
    · simp only [h, ↓reduceIte, ceil_eq_floor_of_eq h]; ring
    · simp only [h, ↓reduceIte, ceil_eq_floor_add_one_of_ne h, Int.cast_add, Int.cast_one]; ring
  rw [hsplit, heq, show (if (⌊a⌋ : ℝ) = a then f a else 0) =
      (if (⌊a⌋ : ℝ) = a then 1 else 0) * f a by split_ifs <;> simp,
    show periodicBernoulli 1 b = bernoulliFun 1 (b - (⌊b⌋ : ℝ)) by
      rw [periodicBernoulli_one_eq, bernoulliFun_one, Int.fract]]
  linear_combination (f a) * ha

/-- **First-order continuous-endpoint Euler–Maclaurin formula** (derivative form) for $a \le b$. -/
theorem sum_Icc_ceil_floor_eq_integral_first_order_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k = (∫ x in a..b, f x) - bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a -
      bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b + ∫ x in a..b, periodicBernoulli 1 x * f' x :=
  sum_Icc_ceil_floor_combine f hab (sum_Ioc_floor_eq_integral_of_hasDerivAt hab hf hf')

/-- **First-order continuous-endpoint Euler–Maclaurin formula** for `ContDiffOn ℝ 1 f (Icc a b)`. -/
theorem sum_Icc_ceil_floor_eq_integral_first_order {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k = (∫ x in a..b, f x) - bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a -
      bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b + ∫ x in a..b, periodicBernoulli 1 x * deriv f x :=
  sum_Icc_ceil_floor_combine f hab
    (sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral hab hf)

private lemma abs_integral_periodicBernoulli_mul_le {n : ℕ} {g : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hC : ∀ x, |periodicBernoulli n x| ≤ C) :
    |∫ x in a..b, periodicBernoulli n x * g x| ≤ C * ∫ x in a..b, |g x| := by
  rw [← intervalIntegral.integral_const_mul]
  exact (abs_integral_le_integral_abs hab).trans (integral_mono_on hab
    (intervalIntegrable_periodicBernoulli_mul_of_continuousOn n hab hg).norm
    ((hg.norm.intervalIntegrable_of_Icc hab).const_mul C) fun x _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))

/-- **First-order continuous-endpoint Euler–Maclaurin integral remainder bound**. -/
theorem abs_sum_Icc_ceil_floor_sub_integral_first_order_le_integral {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k) - ((∫ x in a..b, f x) -
      bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a - bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b)| ≤
      (1 / 2) * ∫ x in a..b, |f' x| := by
  rw [sum_Icc_ceil_floor_eq_integral_first_order_of_hasDerivAt hab hf hf', add_sub_cancel_left]
  exact abs_integral_periodicBernoulli_mul_le hab hf' abs_periodicBernoulli_one_le

/-- **First-order continuous-endpoint Euler–Maclaurin uniform remainder bound**. -/
theorem abs_sum_Icc_ceil_floor_sub_integral_first_order_le {f : ℝ → ℝ} {a b M₁ : ℝ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hM₁ : ∀ x ∈ Icc a b, |deriv f x| ≤ M₁) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k) - ((∫ x in a..b, f x) -
      bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a - bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b)| ≤
      ((b - a) / 2) * M₁ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [sum_Icc_ceil_floor_eq_integral_first_order le_rfl hf]
  have hd := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hcongr : ∫ x in a..b, periodicBernoulli 1 x * deriv f x =
      ∫ x in a..b, periodicBernoulli 1 x * derivWithin f (Icc a b) x :=
    integral_congr_Ioo_of_le hab fun x hx ↦ by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  rw [sum_Icc_ceil_floor_eq_integral_first_order hab hf, add_sub_cancel_left, hcongr]
  have hle : ∫ x in a..b, |derivWithin f (Icc a b) x| ≤ (b - a) * M₁ := by
    rw [← show ∫ _ in a..b, M₁ = (b - a) * M₁ by simp [intervalIntegral.integral_const],
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_ae_restrict (hd.norm.intervalIntegrable_of_Icc hab).1
      (continuousOn_const.intervalIntegrable_of_Icc hab).1 ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]; exact hM₁ x ⟨hx.1.le, hx.2.le⟩
  linarith [abs_integral_periodicBernoulli_mul_le hab hd abs_periodicBernoulli_one_le]

/-- **Second-order continuous-endpoint Euler–Maclaurin formula** (derivative form) for $a \le b$. -/
theorem sum_Icc_ceil_floor_eq_integral_second_order_of_hasDerivAt {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (hf'' : ContinuousOn f'' (Icc a b)) :
    ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k = (∫ x in a..b, f x) - bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a -
      bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b - (bernoulliFun 2 ((⌈a⌉ : ℝ) - a) / 2) * f' a +
      (bernoulliFun 2 (b - (⌊b⌋ : ℝ)) / 2) * f' b -
      (1 / 2) * ∫ x in a..b, periodicBernoulli 2 x * f'' x := by
  have h1 := sum_Icc_ceil_floor_eq_integral_first_order_of_hasDerivAt hab hf
    (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt)
  have hibp := integral_periodicBernoulli_mul_add_eq_sub (n := 1) le_rfl hab hf' hf''
  have h2a : periodicBernoulli 2 a = bernoulliFun 2 ((⌈a⌉ : ℝ) - a) := by
    rw [periodicBernoulli_def]; by_cases ha : (⌊a⌋ : ℝ) = a
    · rw [Int.fract, ha, sub_self, ceil_eq_floor_of_eq ha, ha, sub_self]
    · rw [ceil_eq_floor_add_one_of_ne ha, Int.cast_add, Int.cast_one, Int.fract,
        show (⌊a⌋ : ℝ) + 1 - a = 1 - (a - ⌊a⌋) by ring, bernoulliFun_eval_one_sub]; norm_num
  have h2b : periodicBernoulli 2 b = bernoulliFun 2 (b - (⌊b⌋ : ℝ)) := by
    rw [periodicBernoulli_def, Int.fract]
  simp only [Nat.cast_one, Nat.reduceAdd] at hibp; rw [h2a, h2b] at hibp; linarith

private lemma hasDerivAt_deriv_of_contDiff {f : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : ContDiff ℝ n f) (x : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have hd := (hf.differentiable_iteratedDeriv 1 (by norm_cast) x).hasDerivAt
  rw [iteratedDeriv_one] at hd; rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd

/-- **Second-order continuous-endpoint Euler–Maclaurin formula** for `ContDiff ℝ 2 f`. -/
theorem sum_Icc_ceil_floor_eq_integral_second_order {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) :
    ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k = (∫ x in a..b, f x) - bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a -
      bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b - (bernoulliFun 2 ((⌈a⌉ : ℝ) - a) / 2) * deriv f a +
      (bernoulliFun 2 (b - (⌊b⌋ : ℝ)) / 2) * deriv f b -
      (1 / 2) * ∫ x in a..b, periodicBernoulli 2 x * iteratedDeriv 2 f x :=
  sum_Icc_ceil_floor_eq_integral_second_order_of_hasDerivAt hab
    (fun x _ ↦ (hf.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff le_rfl hf x)
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn

/-- **Second-order continuous-endpoint Euler–Maclaurin integral remainder bound**. -/
theorem abs_sum_Icc_ceil_floor_sub_integral_second_order_le_integral {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (hf'' : ContinuousOn f'' (Icc a b)) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k) - ((∫ x in a..b, f x) -
      bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a - bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b -
      (bernoulliFun 2 ((⌈a⌉ : ℝ) - a) / 2) * f' a +
      (bernoulliFun 2 (b - (⌊b⌋ : ℝ)) / 2) * f' b)| ≤ (1 / 12) * ∫ x in a..b, |f'' x| := by
  rw [sum_Icc_ceil_floor_eq_integral_second_order_of_hasDerivAt hab hf hf' hf'',
    sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith [abs_integral_periodicBernoulli_mul_le hab hf'' abs_periodicBernoulli_two_le]

/-- **Second-order continuous-endpoint Euler–Maclaurin uniform remainder bound**. -/
theorem abs_sum_Icc_ceil_floor_sub_integral_second_order_le {f : ℝ → ℝ} {a b M₂ : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ 2 f) (hM₂ : ∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ M₂) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k) - ((∫ x in a..b, f x) -
      bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a - bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b -
      (bernoulliFun 2 ((⌈a⌉ : ℝ) - a) / 2) * deriv f a +
      (bernoulliFun 2 (b - (⌊b⌋ : ℝ)) / 2) * deriv f b)| ≤ ((b - a) / 12) * M₂ := by
  have hc2 : ContinuousOn (iteratedDeriv 2 f) (Icc a b) :=
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have h1 := abs_sum_Icc_ceil_floor_sub_integral_second_order_le_integral hab
    (fun x _ ↦ (hf.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff le_rfl hf x) hc2
  have h2 : ∫ x in a..b, |iteratedDeriv 2 f x| ≤ (b - a) * M₂ := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      integral_mono_on hab (hc2.norm.intervalIntegrable_of_Icc hab (μ := volume))
        (continuousOn_const.intervalIntegrable_of_Icc hab (μ := volume)) fun x hx ↦ hM₂ x hx
  linarith

/-- **Third-order continuous-endpoint Euler–Maclaurin formula** (derivative form) for $a \le b$.
-/
theorem sum_Icc_ceil_floor_eq_integral_third_order_of_hasDerivAt {f f' f'' f''' : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivAt f'' (f''' x) x) (hf''' : ContinuousOn f''' (Icc a b)) :
    ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k = (∫ x in a..b, f x) - bernoulliFun 1 ((⌈a⌉ : ℝ) - a) * f a -
      bernoulliFun 1 (b - (⌊b⌋ : ℝ)) * f b - (bernoulliFun 2 ((⌈a⌉ : ℝ) - a) / 2) * f' a +
      (bernoulliFun 2 (b - (⌊b⌋ : ℝ)) / 2) * f' b -
      (periodicBernoulli 3 b * f'' b - periodicBernoulli 3 a * f'' a) / 6 +
      (1 / 6) * ∫ x in a..b, periodicBernoulli 3 x * f''' x := by
  have h2 := sum_Icc_ceil_floor_eq_integral_second_order_of_hasDerivAt hab hf hf'
    (fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt)
  have hibp := integral_periodicBernoulli_mul_add_eq_sub (n := 2) (by decide) hab hf'' hf'''
  norm_num at hibp; linarith

/-! ### 3. Moving-Grid Euler–Maclaurin Identities and Bounds -/

private lemma endpoint_first_order {f f' : ℝ → ℝ} {h u v s : ℝ} (hh : 0 < h)
    (hf : ∀ x ∈ uIcc u v, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (uIcc u v)) :
    (h / 2) * f v - s * (∫ x in u..v, f x) = -h * bernoulliFun 1 (s * (v - u) / h) * f u -
      h * (∫ x in u..v, bernoulliFun 1 (s * (v - x) / h) * f' x) := by
  have hh0 := hh.ne'
  have hfc : ContinuousOn f (uIcc u v) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ s * f x) volume u v :=
    (hfc.intervalIntegrable (μ := volume)).const_mul s
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (s * (x - v) + h / 2) * f' x) volume u v :=
    (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
      continuousOn_const).mul hf').intervalIntegrable (μ := volume)
  have hftc := integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (f := fun y : ℝ ↦ (s * (y - v) + h / 2) * f y)
    (f' := fun x : ℝ ↦ s * f x + (s * (x - v) + h / 2) * f' x)
    (fun x hx ↦ ((by simpa using (((hasDerivAt_id x).sub_const v).const_mul s).add_const (h / 2) :
      HasDerivAt (fun y : ℝ ↦ s * (y - v) + h / 2) s x).mul (hf x hx)).congr_deriv (by ring))
    (hi1.add hi2)
  have hcongr : ∫ x in u..v, (s * (x - v) + h / 2) * f' x =
      -h * ∫ x in u..v, bernoulliFun 1 (s * (v - x) / h) * f' x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [bernoulliFun_one]; field_simp [hh0]; ring
  rw [integral_add hi1 hi2, intervalIntegral.integral_const_mul, hcongr,
    show (s * (v - v) + h / 2) * f v - (s * (u - v) + h / 2) * f u =
      (h / 2) * f v + h * (s * (v - u) / h - 1 / 2) * f u by field_simp [hh0]; ring] at hftc
  rw [bernoulliFun_one]; linarith

private lemma endpoint_second_order {f f' f'' : ℝ → ℝ} {h u v s : ℝ} (hh : 0 < h)
    (hs : s ^ 2 = 1) (hf : ∀ x ∈ uIcc u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ uIcc u v, HasDerivAt f' (f'' x) x) (hf'' : ContinuousOn f'' (uIcc u v)) :
    (h / 2) * f v - s * (h ^ 2 / 12) * f' v - s * (∫ x in u..v, f x) =
      -h * bernoulliFun 1 (s * (v - u) / h) * f u -
      s * (h ^ 2 / 2) * bernoulliFun 2 (s * (v - u) / h) * f' u -
      s * (h ^ 2 / 2) * (∫ x in u..v, bernoulliFun 2 (s * (v - x) / h) * f'' x) := by
  have hh0 := hh.ne'
  have hfc' : ContinuousOn f' (uIcc u v) := fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt
  have h1 := endpoint_first_order hh hf hfc' (s := s)
  have hbc (k : ℕ) : ContinuousOn (fun x : ℝ ↦ bernoulliFun k (s * (v - x) / h)) (uIcc u v) :=
    ((continuous_bernoulliFun k).comp ((continuous_const.mul (continuous_const.sub
      continuous_id)).div_const h)).continuousOn
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ -s * h * bernoulliFun 1 (s * (v - x) / h) * f' x) volume u v :=
    ((continuousOn_const.mul (hbc 1)).mul hfc').intervalIntegrable (μ := volume)
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (h ^ 2 / 2) * bernoulliFun 2 (s * (v - x) / h) * f'' x) volume u v :=
    ((continuousOn_const.mul (hbc 2)).mul hf'').intervalIntegrable (μ := volume)
  have hftc := integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (f := fun y : ℝ ↦ (h ^ 2 / 2) * bernoulliFun 2 (s * (v - y) / h) * f' y)
    (f' := fun x : ℝ ↦ -s * h * bernoulliFun 1 (s * (v - x) / h) * f' x +
      (h ^ 2 / 2) * bernoulliFun 2 (s * (v - x) / h) * f'' x)
    (fun x hx ↦ by
      have hb2 : HasDerivAt (fun y : ℝ ↦ (h ^ 2 / 2) * bernoulliFun 2 (s * (v - y) / h))
          (-s * h * bernoulliFun 1 (s * (v - x) / h)) x :=
        (((hasDerivAt_bernoulliFun 2 (s * (v - x) / h)).comp x
          ((((hasDerivAt_const x v).sub (hasDerivAt_id x)).const_mul s).div_const h)).const_mul
            (h ^ 2 / 2)).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp [hh0]; ring)
      exact (hb2.mul (hf' x hx)).congr_deriv (by ring)) (hi1.add hi2)
  have hp1 : ∫ x in u..v, -s * h * bernoulliFun 1 (s * (v - x) / h) * f' x =
      -s * h * ∫ x in u..v, bernoulliFun 1 (s * (v - x) / h) * f' x := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ ↦ by
      ring
  have hp2 : ∫ x in u..v, (h ^ 2 / 2) * bernoulliFun 2 (s * (v - x) / h) * f'' x =
      (h ^ 2 / 2) * ∫ x in u..v, bernoulliFun 2 (s * (v - x) / h) * f'' x := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ ↦ by
      ring
  have hb20 : bernoulliFun 2 0 = 1 / 6 := by rw [bernoulliFun_two]; norm_num
  rw [integral_add hi1 hi2, hp1, hp2, sub_self, mul_zero, zero_div, hb20] at hftc
  linear_combination h1 + s * hftc +
    (h * ∫ x in u..v, bernoulliFun 1 (s * (v - x) / h) * f' x) * hs

private lemma sum_Icc_eq_add_sum_Ioc (g : ℤ → ℝ) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁) :
    ∑ k ∈ Finset.Icc k₀ k₁, g k = g k₀ + ∑ k ∈ Finset.Ioc k₀ k₁, g k := by
  rw [show Finset.Icc k₀ k₁ = insert k₀ (Finset.Ioc k₀ k₁) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
    Finset.sum_insert (by simp)]

private lemma integral_affine_comp {x₀ h : ℝ} (hh : 0 < h) (k₀ k₁ : ℤ) (φ : ℝ → ℝ) :
    h * ∫ t in (k₀ : ℝ)..(k₁ : ℝ), φ (x₀ + h * t) =
      ∫ x in (x₀ + h * (k₀ : ℝ))..(x₀ + h * (k₁ : ℝ)), φ x := by
  rw [show (fun t : ℝ ↦ φ (x₀ + h * t)) = fun t ↦ φ (h * t + x₀) by ext t; ring_nf,
    intervalIntegral.integral_comp_mul_add φ hh.ne' x₀, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hh.ne', one_mul]; congr 1 <;> ring

private lemma h_mul_integral_pb_affine {x₀ h : ℝ} (hh : 0 < h) (n : ℕ) (k₀ k₁ : ℤ) (c : ℝ)
    (ψ : ℝ → ℝ) :
    h * ∫ t in (k₀ : ℝ)..(k₁ : ℝ), periodicBernoulli n t * (c * ψ (x₀ + h * t)) =
      c * ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁), periodicBernoulli n ((x - x₀) / h) * ψ x := by
  rw [show (fun t : ℝ ↦ periodicBernoulli n t * (c * ψ (x₀ + h * t))) =
      fun t ↦ c * (periodicBernoulli n (((x₀ + h * t) - x₀) / h) * ψ (x₀ + h * t)) by
    ext t; rw [show (x₀ + h * t - x₀) / h = t by field_simp [hh.ne']; ring]; ring,
    intervalIntegral.integral_const_mul, mul_left_comm,
    integral_affine_comp hh k₀ k₁ (fun x ↦ periodicBernoulli n ((x - x₀) / h) * ψ x)]

private lemma hasDerivAt_affine_comp {x₀ h : ℝ} {f f' : ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) {t : ℝ} (ht : x₀ + h * t ∈ I) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + h * s)) (h * f' (x₀ + h * t)) t :=
  ((hf (x₀ + h * t) ht).comp t
    (by simpa using ((hasDerivAt_id t).const_mul h).const_add x₀)).congr_deriv (by ring)

private lemma hull_subsets {x₀ h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁) :
    let xa := x₀ + h * (k₀ : ℝ); let xb := x₀ + h * (k₁ : ℝ)
    let I := Icc (min a xa) (max b xb)
    (Icc xa xb ⊆ I) ∧ (uIcc a xa ⊆ I) ∧ (uIcc b xb ⊆ I) ∧ (Icc a b ⊆ I) := by
  intro xa xb I; have hxab : xa ≤ xb := by dsimp [xa, xb]; gcongr
  refine ⟨Icc_subset_Icc (min_le_right _ _) (le_max_right _ _), ?_, ?_,
    Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)⟩
  · rw [uIcc]; exact Icc_subset_Icc (le_min (min_le_left _ _) (min_le_right _ _))
      (max_le (hab.trans (le_max_left _ _)) (hxab.trans (le_max_right _ _)))
  · rw [uIcc]; exact Icc_subset_Icc (le_min ((min_le_left _ _).trans hab)
      ((min_le_right _ _).trans hxab)) (max_le (le_max_left _ _) (le_max_right _ _))

private lemma integral_split_ab {f : ℝ → ℝ} {a b xa xb : ℝ}
    (hf : ContinuousOn f (Icc (min a xa) (max b xb))) (hab : a ≤ b) (hxab : xa ≤ xb) :
    ∫ x in xa..xb, f x = (∫ x in a..b, f x) - (∫ x in a..xa, f x) + (∫ x in b..xb, f x) := by
  have ha : a ∈ Icc (min a xa) (max b xb) := ⟨min_le_left _ _, hab.trans (le_max_left _ _)⟩
  have hb : b ∈ Icc (min a xa) (max b xb) := ⟨(min_le_left _ _).trans hab, le_max_left _ _⟩
  have hxa : xa ∈ Icc (min a xa) (max b xb) := ⟨min_le_right _ _, hxab.trans (le_max_right _ _)⟩
  have hxb : xb ∈ Icc (min a xa) (max b xb) := ⟨(min_le_right _ _).trans hxab, le_max_right _ _⟩
  linarith [integral_add_adjacent_intervals ((hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      (μ := volume)) ((hf.mono (uIcc_subset_Icc hb hxb)).intervalIntegrable (μ := volume)),
    integral_add_adjacent_intervals ((hf.mono (uIcc_subset_Icc ha hxa)).intervalIntegrable
      (μ := volume)) ((hf.mono (uIcc_subset_Icc hxa hxb)).intervalIntegrable (μ := volume))]

private lemma affine_mem_hull {x₀ h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    {t : ℝ} (ht : t ∈ Icc (k₀ : ℝ) (k₁ : ℝ)) :
    x₀ + h * t ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)) :=
  (hull_subsets (x₀ := x₀) hh hab hk).1 ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩

private lemma continuousOn_affine_hull {x₀ h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) {k₀ k₁ : ℤ}
    (hk : k₀ ≤ k₁) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)))) :
    ContinuousOn (fun t ↦ φ (x₀ + h * t)) (Icc (k₀ : ℝ) (k₁ : ℝ)) :=
  hφ.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    fun _ ht ↦ affine_mem_hull hh hab hk ht

private lemma offset_left_eq {x₀ h : ℝ} (hh : 0 < h) (a : ℝ) (k₀ : ℤ) :
    ((x₀ + h * (k₀ : ℝ)) - a) / h = (k₀ : ℝ) - (a - x₀) / h := by field_simp [hh.ne']; ring

private lemma offset_right_eq {x₀ h : ℝ} (hh : 0 < h) (b : ℝ) (k₁ : ℤ) :
    (b - (x₀ + h * (k₁ : ℝ))) / h = (b - x₀) / h - (k₁ : ℝ) := by field_simp [hh.ne']; ring

/-- **First-order moving-grid Euler–Maclaurin formula** (derivative form). -/
theorem movingGrid_sum_first_order_of_hasDerivAt {f f' : ℝ → ℝ} {x₀ h a b : ℝ} {k₀ k₁ : ℤ}
    (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hf : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)))) :
    h * ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k) = (∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b +
      h * (∫ x in (x₀ + h * k₀)..(x₀ + h * k₁), periodicBernoulli 1 ((x - x₀) / h) * f' x) -
      h * (∫ x in a..(x₀ + h * k₀), bernoulliFun 1 ((x₀ + h * k₀ - x) / h) * f' x) -
      h * (∫ x in b..(x₀ + h * k₁), bernoulliFun 1 ((x - (x₀ + h * k₁)) / h) * f' x) := by
  have hxab : x₀ + h * (k₀ : ℝ) ≤ x₀ + h * (k₁ : ℝ) := by gcongr
  have hsubs := hull_subsets (x₀ := x₀) hh hab hk
  have hem := trapezoidal_euler_maclaurin_first_order_derivChain (f := fun t ↦ f (x₀ + h * t))
    (f' := fun t ↦ h * f' (x₀ + h * t)) hk
    (fun t ht ↦ hasDerivAt_affine_comp hf (affine_mem_hull hh hab hk ht))
    (continuousOn_const.mul (continuousOn_affine_hull hh hab hk hf'))
  have hm := congrArg (h * ·) (show ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k) =
      (∫ t in (k₀ : ℝ)..(k₁ : ℝ), f (x₀ + h * t)) + (f (x₀ + h * k₀) + f (x₀ + h * k₁)) / 2 +
      ∫ t in (k₀ : ℝ)..(k₁ : ℝ), periodicBernoulli 1 t * (h * f' (x₀ + h * t)) by
    rw [sum_Icc_eq_add_sum_Ioc (fun k ↦ f (x₀ + h * k)) hk]; linarith)
  have hL := endpoint_first_order hh (s := 1) (fun x hx ↦ hf x (hsubs.2.1 hx)) (hf'.mono hsubs.2.1)
  have hR := endpoint_first_order hh (s := -1) (fun x hx ↦ hf x (hsubs.2.2.1 hx))
    (hf'.mono hsubs.2.2.1)
  simp only [one_mul, offset_left_eq hh a k₀] at hL
  simp only [neg_one_mul, show ∀ u : ℝ, -((x₀ + h * k₁) - u) / h = (u - (x₀ + h * k₁)) / h from
    fun _ ↦ by ring, offset_right_eq hh b k₁] at hR
  rw [mul_add, mul_add, integral_affine_comp hh k₀ k₁ f,
    h_mul_integral_pb_affine (x₀ := x₀) hh 1 k₀ k₁ h f',
    integral_split_ab (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) hab hxab] at hm
  linarith

/-- **Second-order moving-grid Euler–Maclaurin formula** (derivative form). -/
theorem movingGrid_sum_second_order_of_hasDerivAt {f f' f'' : ℝ → ℝ} {x₀ h a b : ℝ} {k₀ k₁ : ℤ}
    (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hf : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)))) :
    h * ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k) = (∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b -
      h ^ 2 * (bernoulliFun 2 ((k₀ : ℝ) - (a - x₀) / h) / 2) * f' a +
      h ^ 2 * (bernoulliFun 2 ((b - x₀) / h - (k₁ : ℝ)) / 2) * f' b -
      (h ^ 2 / 2) * (∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 2 ((x - x₀) / h) * f'' x) -
      (h ^ 2 / 2) * (∫ x in a..(x₀ + h * k₀),
        bernoulliFun 2 ((x₀ + h * k₀ - x) / h) * f'' x) +
      (h ^ 2 / 2) * (∫ x in b..(x₀ + h * k₁),
        bernoulliFun 2 ((x - (x₀ + h * k₁)) / h) * f'' x) := by
  have hxab : x₀ + h * (k₀ : ℝ) ≤ x₀ + h * (k₁ : ℝ) := by gcongr
  have hsubs := hull_subsets (x₀ := x₀) hh hab hk
  have hem := trapezoidal_euler_maclaurin_second_order_derivChain (f := fun t ↦ f (x₀ + h * t))
    (f' := fun t ↦ h * f' (x₀ + h * t)) (f'' := fun t ↦ h ^ 2 * f'' (x₀ + h * t)) hk
    (fun t ht ↦ hasDerivAt_affine_comp hf (affine_mem_hull hh hab hk ht))
    (fun t ht ↦ (hasDerivAt_affine_comp hf' (affine_mem_hull hh hab hk ht)).const_mul h
      |>.congr_deriv (by ring)) (continuousOn_const.mul (continuousOn_affine_hull hh hab hk hf''))
  have hm := congrArg (h * ·) (show ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k) =
      (∫ t in (k₀ : ℝ)..(k₁ : ℝ), f (x₀ + h * t)) + (f (x₀ + h * k₀) + f (x₀ + h * k₁)) / 2 +
      (h * f' (x₀ + h * k₁) - h * f' (x₀ + h * k₀)) / 12 -
      (1 / 2) * ∫ t in (k₀ : ℝ)..(k₁ : ℝ), periodicBernoulli 2 t * (h ^ 2 * f'' (x₀ + h * t)) by
    rw [sum_Icc_eq_add_sum_Ioc (fun k ↦ f (x₀ + h * k)) hk]; linarith)
  have hrem := h_mul_integral_pb_affine (x₀ := x₀) hh 2 k₀ k₁ (h ^ 2) f''
  have hL := endpoint_second_order hh (s := 1) (by norm_num) (fun x hx ↦ hf x (hsubs.2.1 hx))
    (fun x hx ↦ hf' x (hsubs.2.1 hx)) (hf''.mono hsubs.2.1)
  have hR := endpoint_second_order hh (s := -1) (by norm_num) (fun x hx ↦ hf x (hsubs.2.2.1 hx))
    (fun x hx ↦ hf' x (hsubs.2.2.1 hx)) (hf''.mono hsubs.2.2.1)
  simp only [one_mul, offset_left_eq hh a k₀] at hL
  simp only [neg_one_mul, show ∀ u : ℝ, -((x₀ + h * k₁) - u) / h = (u - (x₀ + h * k₁)) / h from
    fun _ ↦ by ring, offset_right_eq hh b k₁] at hR
  rw [mul_sub, mul_add, mul_add, integral_affine_comp hh k₀ k₁ f,
    show h * ((1 / 2) * ∫ t in (k₀ : ℝ)..(k₁ : ℝ),
        periodicBernoulli 2 t * (h ^ 2 * f'' (x₀ + h * t))) =
      (h ^ 2 / 2) * ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 2 ((x - x₀) / h) * f'' x by linarith,
    integral_split_ab (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) hab hxab] at hm
  linarith

/-- **Third-order moving-grid Euler–Maclaurin formula** (derivative form). -/
theorem movingGrid_sum_third_order_of_hasDerivAt {f f' f'' f''' : ℝ → ℝ} {x₀ h a b : ℝ}
    {k₀ k₁ : ℤ} (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hf : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f'' (f''' x) x)
    (hf''' : ContinuousOn f''' (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)))) :
    h * ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k) = (∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b -
      h ^ 2 * (bernoulliFun 2 ((k₀ : ℝ) - (a - x₀) / h) / 2) * f' a +
      h ^ 2 * (bernoulliFun 2 ((b - x₀) / h - (k₁ : ℝ)) / 2) * f' b +
      (h ^ 3 / 6) * (∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 3 ((x - x₀) / h) * f''' x) -
      (h ^ 2 / 2) * (∫ x in a..(x₀ + h * k₀),
        bernoulliFun 2 ((x₀ + h * k₀ - x) / h) * f'' x) +
      (h ^ 2 / 2) * (∫ x in b..(x₀ + h * k₁),
        bernoulliFun 2 ((x - (x₀ + h * k₁)) / h) * f'' x) := by
  have h2 := movingGrid_sum_second_order_of_hasDerivAt hh hab hk hf hf'
    (fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt)
  have hibp := integral_periodicBernoulli_mul_add_eq_sub (n := 2) (by decide)
    (by exact_mod_cast hk : (k₀ : ℝ) ≤ k₁)
    (g := fun t ↦ h ^ 2 * f'' (x₀ + h * t)) (g' := fun t ↦ h ^ 3 * f''' (x₀ + h * t))
    (fun t ht ↦ (hasDerivAt_affine_comp hf'' (affine_mem_hull hh hab hk ht)).const_mul (h ^ 2)
      |>.congr_deriv (by ring)) (continuousOn_const.mul (continuousOn_affine_hull hh hab hk hf'''))
  rw [periodicBernoulli_three_intCast, periodicBernoulli_three_intCast] at hibp; norm_num at hibp
  have h2p := h_mul_integral_pb_affine (x₀ := x₀) hh 2 k₀ k₁ (h ^ 2) f''
  have h3p := h_mul_integral_pb_affine (x₀ := x₀) hh 3 k₀ k₁ (h ^ 3) f'''
  linarith [congrArg (h / 6 * ·) hibp]

private lemma abs_bernoulliFun_two_le_one_sixth {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |bernoulliFun 2 t| ≤ 1 / 6 := by
  rw [bernoulliFun_two, abs_le]; constructor <;>
    nlinarith [sq_nonneg (t - 1 / 2), mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr ht1)]

private lemma unit_off_mem {u v h : ℝ} (hh : 0 < h) (hu : u ≤ v) (hv : v ≤ u + h) :
    (v - u) / h ∈ Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hu) hh.le, (div_le_one hh).mpr (by linarith)⟩

private lemma abs_integral_bernoulliFun_two_endpoint_le {f'' : ℝ → ℝ} {h u v s R M₂ : ℝ}
    (hh : 0 < h) (hs : |s| = 1) (hR : |(v - u) / h| ≤ R)
    (hM₂ : ∀ x ∈ uIcc u v, |f'' x| ≤ M₂) (hM₂_nn : 0 ≤ M₂) :
    |(h ^ 2 / 2) * ∫ x in u..v, bernoulliFun 2 (s * (v - x) / h) * f'' x| ≤
      (h ^ 3 / 2) * R * (R ^ 2 + R + 1 / 6) * M₂ := by
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hR
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (C := (R ^ 2 + R + 1 / 6) * M₂) fun x hx ↦ by
      have hx' := uIoc_subset_uIcc hx
      have hdist : |v - x| ≤ |v - u| := by
        rcases le_total u v with huv | hvu
        · rw [uIcc_of_le huv] at hx'; rw [abs_of_nonneg (sub_nonneg.mpr hx'.2),
            abs_of_nonneg (sub_nonneg.mpr huv)]; linarith [hx'.1]
        · rw [uIcc_of_ge hvu] at hx'; rw [abs_of_nonpos (sub_nonpos.mpr hx'.1),
            abs_of_nonpos (sub_nonpos.mpr hvu)]; linarith [hx'.2]
      have hdiv : |s * (v - x) / h| ≤ R := by
        rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hh]
        exact (div_le_div_of_nonneg_right hdist hh.le).trans (by rwa [← abs_of_pos hh, ← abs_div])
      have hb2 : |bernoulliFun 2 (s * (v - x) / h)| ≤ R ^ 2 + R + 1 / 6 := by
        rw [bernoulliFun_two]
        have hp : |(s * (v - x) / h) ^ 2| ≤ R ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        linarith [abs_add_le ((s * (v - x) / h) ^ 2 - s * (v - x) / h) (6⁻¹ : ℝ),
          abs_sub ((s * (v - x) / h) ^ 2) (s * (v - x) / h), (by norm_num : |(6⁻¹ : ℝ)| = 1 / 6)]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hb2 (hM₂ x hx') (abs_nonneg _) (by positivity)
  have hvu : |v - u| ≤ h * R := by rw [abs_div, abs_of_pos hh] at hR; exact (div_le_iff₀' hh).mp hR
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / 2)]
  calc (h ^ 2 / 2) * |∫ x in u..v, bernoulliFun 2 (s * (v - x) / h) * f'' x|
      ≤ (h ^ 2 / 2) * ((R ^ 2 + R + 1 / 6) * M₂ * (h * R)) := by
        gcongr; simpa [Real.norm_eq_abs, abs_sub_comm, mul_comm] using
          hint.trans (mul_le_mul_of_nonneg_left hvu (by positivity))
    _ = (h ^ 3 / 2) * R * (R ^ 2 + R + 1 / 6) * M₂ := by ring

private lemma abs_integral_bernoulliFun_two_Icc_le {f'' k : ℝ → ℝ} {h u v M₂ : ℝ}
    (huv : u ≤ v) (hk_cont : ContinuousOn k (Icc u v)) (hf'' : ContinuousOn f'' (Icc u v))
    (hk : ∀ x ∈ Icc u v, k x ∈ Icc 0 1) (hM₂ : ∀ x ∈ Icc u v, |f'' x| ≤ M₂) :
    |(h ^ 2 / 2) * ∫ x in u..v, bernoulliFun 2 (k x) * f'' x| ≤ (h ^ 2 / 12) * (v - u) * M₂ := by
  have hcont : ContinuousOn (fun x ↦ bernoulliFun 2 (k x) * f'' x) (Icc u v) :=
    ((continuous_bernoulliFun 2).comp_continuousOn hk_cont).mul hf''
  have h1 := (abs_integral_le_integral_abs huv).trans
    (integral_mono_on huv (hcont.intervalIntegrable_of_Icc huv (μ := volume)).norm
      (continuousOn_const.intervalIntegrable_of_Icc huv) fun x hx ↦ by
        simp only [abs_mul]; exact mul_le_mul
          (abs_bernoulliFun_two_le_one_sixth (hk x hx).1 (hk x hx).2)
          (hM₂ x hx) (abs_nonneg _) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / 2)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

private lemma abs_integral_periodicBernoulli_scaled_le {g : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {x₀ h xa xb C M : ℝ} (hxab : xa ≤ xb) (hg : ContinuousOn g (Icc xa xb))
    (hC : ∀ t, |periodicBernoulli n t| ≤ C) (hM : ∀ x ∈ Icc xa xb, |g x| ≤ M) (hC_nn : 0 ≤ C) :
    |∫ x in xa..xb, periodicBernoulli n ((x - x₀) / h) * g x| ≤ C * (xb - xa) * M := by
  have hint : IntervalIntegrable (fun x ↦ periodicBernoulli n ((x - x₀) / h) * g x) volume xa xb :=
    (((continuous_periodicBernoulli hn).comp
      ((continuous_id.sub (continuous_const (y := x₀))).div_const h)).continuousOn.mul
      hg).intervalIntegrable_of_Icc hxab
  have h1 := (abs_integral_le_integral_abs hxab).trans
    (integral_mono_on hxab hint.norm (continuousOn_const.intervalIntegrable_of_Icc hxab)
      fun x hx ↦ by simp only [abs_mul]; exact mul_le_mul (hC _) (hM x hx) (abs_nonneg _) hC_nn)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith

private lemma abs_movingGrid_endpoint_integrals_le {f'' : ℝ → ℝ} {x₀ h a b rA rB M₂A M₂B : ℝ}
    {k₀ k₁ : ℤ} (hh : 0 < h)
    (hrA : |(k₀ : ℝ) - (a - x₀) / h| ≤ rA) (hrB : |(b - x₀) / h - (k₁ : ℝ)| ≤ rB)
    (hM₂A : ∀ x ∈ uIcc a (x₀ + h * k₀), |f'' x| ≤ M₂A)
    (hM₂B : ∀ x ∈ uIcc b (x₀ + h * k₁), |f'' x| ≤ M₂B) :
    |(h ^ 2 / 2) * ∫ x in a..(x₀ + h * k₀), bernoulliFun 2 ((x₀ + h * k₀ - x) / h) * f'' x| ≤
      (h ^ 3 / 2) * rA * (rA ^ 2 + rA + 1 / 6) * M₂A ∧
    |(h ^ 2 / 2) * ∫ x in b..(x₀ + h * k₁), bernoulliFun 2 ((x - (x₀ + h * k₁)) / h) * f'' x| ≤
      (h ^ 3 / 2) * rB * (rB ^ 2 + rB + 1 / 6) * M₂B := by
  have hA := abs_integral_bernoulliFun_two_endpoint_le hh (by norm_num : |(1 : ℝ)| = 1)
    (by rw [offset_left_eq hh a k₀]; exact hrA : |((x₀ + h * k₀) - a) / h| ≤ rA)
    hM₂A ((abs_nonneg _).trans (hM₂A a left_mem_uIcc))
  have hB := abs_integral_bernoulliFun_two_endpoint_le hh (by norm_num : |(-1 : ℝ)| = 1)
    (by rw [show ((x₀ + h * k₁) - b) / h = -((b - x₀) / h - (k₁ : ℝ)) by
          rw [← offset_right_eq hh b k₁]; ring, abs_neg]; exact hrB :
      |((x₀ + h * k₁) - b) / h| ≤ rB) hM₂B ((abs_nonneg _).trans (hM₂B b left_mem_uIcc))
  have hcA : ∫ x in a..(x₀ + h * k₀), bernoulliFun 2 (1 * (x₀ + h * k₀ - x) / h) * f'' x =
      ∫ x in a..(x₀ + h * k₀), bernoulliFun 2 ((x₀ + h * k₀ - x) / h) * f'' x :=
    intervalIntegral.integral_congr fun _ _ ↦ by rw [one_mul]
  have hcB : ∫ x in b..(x₀ + h * k₁), bernoulliFun 2 (-1 * (x₀ + h * k₁ - x) / h) * f'' x =
      ∫ x in b..(x₀ + h * k₁), bernoulliFun 2 ((x - (x₀ + h * k₁)) / h) * f'' x :=
    intervalIntegral.integral_congr fun _ _ ↦ by congr 2; ring
  exact ⟨hcA ▸ hA, hcB ▸ hB⟩

/-- **First-order moving-grid Riemann sum bound** (derivative form, interior-covering case). -/
theorem abs_movingGrid_riemannSum_sub_integral_first_order_le_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    {x₀ h a b M₁ M₂ : ℝ} {k₀ k₁ : ℤ} (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hleft : x₀ + h * k₀ ∈ Icc a (a + h)) (hright : x₀ + h * k₁ ∈ Icc (b - h) b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Icc a b))
    (hM₁ : ∀ x ∈ Icc a b, |f' x| ≤ M₁) (hM₂ : ∀ x ∈ Icc a b, |f'' x| ≤ M₂) :
    |h * (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) - ((∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b)| ≤
      (h ^ 2 / 6) * M₁ + (h ^ 2 * (b - a) / 12) * M₂ := by
  have hxab : x₀ + h * (k₀ : ℝ) ≤ x₀ + h * (k₁ : ℝ) := by gcongr
  have h2 := movingGrid_sum_second_order_of_hasDerivAt hh hab hk
    (fun x hx ↦ hf x (by rwa [min_eq_left hleft.1, max_eq_left hright.2] at hx))
    (fun x hx ↦ hf' x (by rwa [min_eq_left hleft.1, max_eq_left hright.2] at hx))
    (by rwa [min_eq_left hleft.1, max_eq_left hright.2])
  have hterm (t v : ℝ) (ht : t ∈ Icc 0 1) (hv : |v| ≤ M₁) :
      |h ^ 2 * (bernoulliFun 2 t / 2) * v| ≤ (h ^ 2 / 12) * M₁ := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (abs_bernoulliFun_two_le_one_sixth ht.1 ht.2) (by norm_num)) (by positivity))
      hv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hInt_mid : |(h ^ 2 / 2) * ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 2 ((x - x₀) / h) * f'' x| ≤
      (h ^ 2 / 12) * ((x₀ + h * k₁) - (x₀ + h * k₀)) * M₂ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / 2)]
    exact (mul_le_mul_of_nonneg_left (abs_integral_periodicBernoulli_scaled_le le_rfl
      (x₀ := x₀) (h := h) hxab (hf''.mono (Icc_subset_Icc hleft.1 hright.2))
      abs_periodicBernoulli_two_le (fun x hx ↦ hM₂ x (Icc_subset_Icc hleft.1 hright.2 hx))
      (by norm_num)) (by positivity)).trans_eq (by ring)
  have hInt_left := abs_integral_bernoulliFun_two_Icc_le (h := h)
    (k := fun x ↦ (x₀ + h * k₀ - x) / h) hleft.1
    ((continuousOn_const.sub continuousOn_id).div_const h)
    (hf''.mono (Icc_subset_Icc_right (hxab.trans hright.2)))
    (fun x hx ↦ unit_off_mem hh hx.2 (by linarith [hx.1, hleft.2]))
    fun x hx ↦ hM₂ x (Icc_subset_Icc_right (hxab.trans hright.2) hx)
  have hInt_right : |(h ^ 2 / 2) * ∫ x in b..(x₀ + h * k₁),
        bernoulliFun 2 ((x - (x₀ + h * k₁)) / h) * f'' x| ≤
      (h ^ 2 / 12) * (b - (x₀ + h * k₁)) * M₂ := by
    rw [intervalIntegral.integral_symm (x₀ + h * k₁) b, mul_neg, abs_neg]
    exact abs_integral_bernoulliFun_two_Icc_le (h := h)
      (k := fun x ↦ (x - (x₀ + h * k₁)) / h) hright.2
      ((continuousOn_id.sub continuousOn_const).div_const h)
      (hf''.mono (Icc_subset_Icc_left (hleft.1.trans hxab)))
      (fun x hx ↦ unit_off_mem hh hx.1 (by linarith [hx.2, hright.1]))
      fun x hx ↦ hM₂ x (Icc_subset_Icc_left (hleft.1.trans hxab) hx)
  have hta := hterm ((k₀ : ℝ) - (a - x₀) / h) (f' a)
    (offset_left_eq hh a k₀ ▸ unit_off_mem hh hleft.1 hleft.2) (hM₁ a ⟨le_rfl, hab⟩)
  have htb := hterm ((b - x₀) / h - (k₁ : ℝ)) (f' b)
    (offset_right_eq hh b k₁ ▸ unit_off_mem hh hright.2 (by linarith [hright.1]))
    (hM₁ b ⟨hab, le_rfl⟩)
  rw [h2, show ∀ x a b c d e : ℝ, (x - a + b - c - d + e) - x = -a + b - c - d + e from
    fun _ _ _ _ _ _ ↦ by ring]
  have htri (x₁ x₂ x₃ x₄ x₅ : ℝ) :
      |-x₁ + x₂ - x₃ - x₄ + x₅| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| := by
    linarith [abs_add_le (-x₁ + x₂ - x₃ - x₄) x₅, abs_sub (-x₁ + x₂ - x₃) x₄,
      abs_sub (-x₁ + x₂) x₃, abs_add_le (-x₁) x₂, abs_neg x₁]
  exact (htri _ _ _ _ _).trans (by linarith)

/-- **First-order moving-grid Riemann sum bound** for `ContDiff ℝ 2 f` (with $B_1$ boundary terms).
-/
theorem abs_movingGrid_riemannSum_sub_integral_first_order_le {f : ℝ → ℝ}
    {x₀ h a b M₁ M₂ : ℝ} {k₀ k₁ : ℤ} (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hleft : x₀ + h * k₀ ∈ Icc a (a + h)) (hright : x₀ + h * k₁ ∈ Icc (b - h) b)
    (hf : ContDiff ℝ 2 f) (hM₁ : ∀ x ∈ Icc a b, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ M₂) :
    |h * (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) - ((∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b)| ≤
      (h ^ 2 / 6) * M₁ + (h ^ 2 * (b - a) / 12) * M₂ :=
  abs_movingGrid_riemannSum_sub_integral_first_order_le_of_hasDerivAt hh hab hk hleft hright
    (fun x _ ↦ (hf.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff le_rfl hf x)
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn hM₁ hM₂

/-- **Moving-grid Riemann sum approximation bound** without boundary subtraction. -/
theorem abs_movingGrid_riemannSum_sub_integral_le {f : ℝ → ℝ}
    {x₀ h a b M₀ M₁ M₂ : ℝ} {k₀ k₁ : ℤ} (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hleft : x₀ + h * k₀ ∈ Icc a (a + h)) (hright : x₀ + h * k₁ ∈ Icc (b - h) b)
    (hf : ContDiff ℝ 2 f) (hM₀ : ∀ x ∈ Icc a b, |f x| ≤ M₀)
    (hM₁ : ∀ x ∈ Icc a b, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ M₂) :
    |h * (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) - ∫ x in a..b, f x| ≤
      h * M₀ + (h ^ 2 / 6) * M₁ + (h ^ 2 * (b - a) / 12) * M₂ := by
  have h1 := abs_movingGrid_riemannSum_sub_integral_first_order_le hh hab hk hleft hright hf hM₁ hM₂
  have hbd (t v : ℝ) (ht : t ∈ Icc 0 1) (hv : |v| ≤ M₀) :
      |h * bernoulliFun 1 t * v| ≤ (h / 2) * M₀ := by
    rw [abs_mul, abs_mul, abs_of_pos hh, mul_assoc]
    have hb1 : |bernoulliFun 1 t| ≤ 1 / 2 := abs_le.mpr
      ⟨by rw [bernoulliFun_one]; linarith [ht.1], by rw [bernoulliFun_one]; linarith [ht.2]⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hb1 hv (abs_nonneg _) (by norm_num))
      hh.le).trans_eq (by ring)
  have hba := hbd ((k₀ : ℝ) - (a - x₀) / h) (f a)
    (offset_left_eq hh a k₀ ▸ unit_off_mem hh hleft.1 hleft.2) (hM₀ a ⟨le_rfl, hab⟩)
  have hbb := hbd ((b - x₀) / h - (k₁ : ℝ)) (f b)
    (offset_right_eq hh b k₁ ▸ unit_off_mem hh hright.2 (by linarith [hright.1]))
    (hM₀ b ⟨hab, le_rfl⟩)
  linarith [abs_sub_le (h * (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)))
    ((∫ x in a..b, f x) - h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b) (∫ x in a..b, f x),
    abs_add_le (h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a)
      (h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b),
    show |((∫ x in a..b, f x) - h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
        h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b) - ∫ x in a..b, f x| =
      |h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a +
        h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b| by rw [← abs_neg]; congr 1; ring]

private lemma sum_Ico_integral_eq_sum {g : ℝ → ℝ} {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (hunit : ∀ j ∈ Finset.Ico k₀ k₁, IntervalIntegrable g volume (j : ℝ) (j + 1)) :
    (∑ j ∈ Finset.Ico k₀ k₁, ∫ t in (j : ℝ)..(j + 1), g t) =
      ∫ t in (k₀ : ℝ)..(k₁ : ℝ), g t := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, k₁ = k₀ + N := ⟨(k₁ - k₀).toNat, by omega⟩
  have h1 : ∑ j ∈ Finset.Ico k₀ (k₀ + ↑N), ∫ t in (j : ℝ)..(j + 1), g t =
      ∑ i ∈ Finset.range N, ∫ t in ((k₀ : ℝ) + i)..((k₀ : ℝ) + (i + 1 : ℕ)), g t := by
    refine Finset.sum_bij (fun j _ ↦ (j - k₀).toNat)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun a ha b hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun i hi ↦ ⟨k₀ + i, by rw [Finset.mem_Ico]; rw [Finset.mem_range] at hi; omega, by omega⟩)
      fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hcast : ((j - k₀).toNat : ℝ) = (j : ℝ) - k₀ := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hj.1)
        simp [hcast]; congr 1; ring
  rw [h1, sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (k₀ : ℝ) + i) (n := N) fun i _ ↦ by
    have hmem : k₀ + (i : ℤ) ∈ Finset.Ico k₀ (k₀ + ↑N) := by rw [Finset.mem_Ico]; omega
    simpa [add_assoc, Nat.cast_add, Nat.cast_one] using hunit (k₀ + i) hmem]
  push_cast; ring_nf

private lemma abs_integral_periodicBernoulli3_cells_le {f''' : ℝ → ℝ} {x₀ h a b : ℝ}
    {M₃cell : ℤ → ℝ} {k₀ k₁ : ℤ} (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hf''' : ContinuousOn f''' (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁))))
    (hM₃ : ∀ j ∈ Finset.Ico k₀ k₁,
      ∀ x ∈ Icc (x₀ + h * j) (x₀ + h * (j + 1 : ℤ)), |f''' x| ≤ M₃cell j) :
    |(h ^ 3 / 6) * ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 3 ((x - x₀) / h) * f''' x| ≤
      (h ^ 4 / 48) * ∑ j ∈ Finset.Ico k₀ k₁, M₃cell j := by
  have hcell_cont : ∀ j ∈ Finset.Ico k₀ k₁,
      ContinuousOn (fun t ↦ f''' (x₀ + h * t)) (Icc (j : ℝ) (j + 1)) := fun j hj ↦
    (continuousOn_affine_hull hh hab hk hf''').mono (by
      rw [Finset.mem_Ico] at hj
      exact Icc_subset_Icc (by exact_mod_cast hj.1) (by exact_mod_cast Int.add_one_le_iff.mpr hj.2))
  have hsplit_int : ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 3 ((x - x₀) / h) * f''' x =
      h * ∑ j ∈ Finset.Ico k₀ k₁,
        ∫ t in (j : ℝ)..(j + 1), periodicBernoulli 3 t * f''' (x₀ + h * t) := by
    rw [show ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁), periodicBernoulli 3 ((x - x₀) / h) * f''' x =
        1 * ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁), periodicBernoulli 3 ((x - x₀) / h) * f''' x by
      ring, ← h_mul_integral_pb_affine (x₀ := x₀) hh 3 k₀ k₁ 1 f''']
    simp only [one_mul]; congr 1
    exact (sum_Ico_integral_eq_sum hk fun j hj ↦
      intervalIntegrable_periodicBernoulli_mul_of_continuousOn 3 (by linarith)
        (hcell_cont j hj)).symm
  have hcell_bound : ∀ j ∈ Finset.Ico k₀ k₁,
      |∫ t in (j : ℝ)..(j + 1), periodicBernoulli 3 t * f''' (x₀ + h * t)| ≤ (1 / 8) * M₃cell j :=
    fun j hj ↦ by
      have hj1 : (j : ℝ) ≤ j + 1 := by linarith
      have hint := intervalIntegrable_periodicBernoulli_mul_of_continuousOn 3 hj1 (hcell_cont j hj)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        (abs_integral_le_integral_abs hj1).trans (integral_mono_on hj1 hint.norm
          (continuousOn_const.intervalIntegrable_of_Icc hj1) fun t ht ↦ by
            rw [abs_mul]; exact mul_le_mul (by simpa using abs_periodicBernoulli_three_le t)
              (hM₃ j hj _ ⟨by gcongr; exact ht.1, by push_cast; gcongr; exact ht.2⟩)
              (abs_nonneg _) (by positivity))
  rw [hsplit_int, ← mul_assoc, show (h ^ 3 / 6) * h = h ^ 4 / 6 by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4 / 6)]
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hcell_bound).trans (by rw [← Finset.mul_sum])))
    (by positivity)).trans_eq (by ring)

private lemma abs_sub_add_le (x₁ x₂ x₃ : ℝ) : |x₁ - x₂ + x₃| ≤ |x₁| + |x₂| + |x₃| := by
  linarith [abs_add_le (x₁ - x₂) x₃, abs_sub x₁ x₂]

/-- **Cellwise second-order moving-grid Euler–Maclaurin bound** (derivative form, unmultiplied sum).
-/
theorem abs_movingGrid_second_order_cell_le_of_hasDerivAt {f f' f'' f''' : ℝ → ℝ}
    {x₀ h a b M₂A M₂B : ℝ} {M₃cell : ℤ → ℝ} {k₀ k₁ : ℤ}
    (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hf : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f'' (f''' x) x)
    (hf''' : ContinuousOn f''' (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁))))
    (hM₂A : ∀ x ∈ uIcc a (x₀ + h * k₀), |f'' x| ≤ M₂A)
    (hM₂B : ∀ x ∈ uIcc b (x₀ + h * k₁), |f'' x| ≤ M₂B)
    (hM₃ : ∀ j ∈ Finset.Ico k₀ k₁,
      ∀ x ∈ Icc (x₀ + h * j) (x₀ + h * (j + 1 : ℤ)), |f''' x| ≤ M₃cell j) :
    |(∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) -
        ((1 / h) * (∫ x in a..b, f x) - bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
          bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b -
          h * (bernoulliFun 2 ((k₀ : ℝ) - (a - x₀) / h) / 2) * f' a +
          h * (bernoulliFun 2 ((b - x₀) / h - (k₁ : ℝ)) / 2) * f' b)| ≤
      (h ^ 2 / 2) *
        (|(k₀ : ℝ) - (a - x₀) / h| * (|(k₀ : ℝ) - (a - x₀) / h| ^ 2 +
            |(k₀ : ℝ) - (a - x₀) / h| + 1 / 6) * M₂A +
          |(k₁ : ℝ) - (b - x₀) / h| * (|(k₁ : ℝ) - (b - x₀) / h| ^ 2 +
            |(k₁ : ℝ) - (b - x₀) / h| + 1 / 6) * M₂B) +
      (h ^ 3 / 48) * ∑ j ∈ Finset.Ico k₀ k₁, M₃cell j := by
  have hh0 := hh.ne'
  have h3 := movingGrid_sum_third_order_of_hasDerivAt hh hab hk hf hf' hf'' hf'''
  have ⟨hInt_left, hInt_right⟩ := abs_movingGrid_endpoint_integrals_le hh
    (le_rfl : |(k₀ : ℝ) - (a - x₀) / h| ≤ |(k₀ : ℝ) - (a - x₀) / h|)
    (by rw [abs_sub_comm] : |(b - x₀) / h - (k₁ : ℝ)| ≤ |(k₁ : ℝ) - (b - x₀) / h|) hM₂A hM₂B
  have hInt_mid := abs_integral_periodicBernoulli3_cells_le hh hab hk hf''' hM₃
  have hcancel : ∀ A B₁ B₂ D₁ D₂ C₁ C₂ E₁ E₂ R₁ R₂ R₃ : ℝ,
      1 / h * (A - h * B₁ * D₁ - h * B₂ * D₂ - h ^ 2 * C₁ * E₁ + h ^ 2 * C₂ * E₂ + R₁ - R₂ + R₃) -
        ((1 / h * A) - B₁ * D₁ - B₂ * D₂ - h * C₁ * E₁ + h * C₂ * E₂) =
      1 / h * (R₁ - R₂ + R₃) := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by field_simp [hh0]; ring
  rw [show ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k) =
      1 / h * (h * ∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) by field_simp [hh0], h3, hcancel,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / h)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub_add_le _ _ _).trans (add_le_add
    (add_le_add hInt_mid hInt_left) hInt_right)) (by positivity : (0 : ℝ) ≤ 1 / h)).trans_eq
    (by field_simp [hh0]; ring)

/-- **Second-order moving-grid Euler–Maclaurin remainder bound** (derivative form). -/
theorem abs_movingGrid_second_order_le_of_hasDerivAt {f f' f'' f''' : ℝ → ℝ}
    {x₀ h a b R M₂ M₃ : ℝ} {k₀ k₁ : ℤ} (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hRa : |(k₀ : ℝ) - (a - x₀) / h| ≤ R) (hRb : |(b - x₀) / h - (k₁ : ℝ)| ≤ R)
    (hf : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), HasDerivAt f'' (f''' x) x)
    (hf''' : ContinuousOn f''' (Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁))))
    (hM₂ : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), |f'' x| ≤ M₂)
    (hM₃ : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), |f''' x| ≤ M₃) :
    |h * (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) - ((∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b -
      h ^ 2 * (bernoulliFun 2 ((k₀ : ℝ) - (a - x₀) / h) / 2) * f' a +
      h ^ 2 * (bernoulliFun 2 ((b - x₀) / h - (k₁ : ℝ)) / 2) * f' b)| ≤
      (h ^ 3 / 48) * ((b - a) + 2 * h * R) * M₃ + h ^ 3 * R * (R ^ 2 + R + 1 / 6) * M₂ := by
  have hsubs := hull_subsets (x₀ := x₀) hh hab hk
  have hxab : x₀ + h * (k₀ : ℝ) ≤ x₀ + h * (k₁ : ℝ) := by gcongr
  have h3 := movingGrid_sum_third_order_of_hasDerivAt hh hab hk hf hf' hf'' hf'''
  have hM₃_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ a (hsubs.2.2.2 ⟨le_rfl, hab⟩))
  have ⟨hInt_left, hInt_right⟩ := abs_movingGrid_endpoint_integrals_le hh hRa hRb
    (fun x hx ↦ hM₂ x (hsubs.2.1 hx)) (fun x hx ↦ hM₂ x (hsubs.2.2.1 hx))
  have hInt_mid : |(h ^ 3 / 6) * ∫ x in (x₀ + h * k₀)..(x₀ + h * k₁),
        periodicBernoulli 3 ((x - x₀) / h) * f''' x| ≤
      (h ^ 3 / 48) * ((x₀ + h * k₁) - (x₀ + h * k₀)) * M₃ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 3 / 6)]
    exact (mul_le_mul_of_nonneg_left (abs_integral_periodicBernoulli_scaled_le (by decide : 2 ≤ 3)
      (x₀ := x₀) (h := h) hxab (hf'''.mono hsubs.1) abs_periodicBernoulli_three_le
      (fun x hx ↦ hM₃ x (hsubs.1 hx)) (by norm_num)) (by positivity)).trans_eq (by ring)
  have hlen : (x₀ + h * k₁) - (x₀ + h * k₀) ≤ (b - a) + 2 * h * R := by
    rw [← offset_left_eq hh a k₀] at hRa; rw [← offset_right_eq hh b k₁] at hRb
    linarith [(le_div_iff₀ hh).mp (abs_le.mp hRa).1, (le_div_iff₀ hh).mp (abs_le.mp hRb).1]
  have hmid : (h ^ 3 / 48) * ((x₀ + h * k₁) - (x₀ + h * k₀)) * M₃ ≤
      (h ^ 3 / 48) * ((b - a) + 2 * h * R) * M₃ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) hM₃_nn
  rw [h3, show ∀ x a b c : ℝ, (x + a - b + c) - x = a - b + c from fun _ _ _ _ ↦ by ring]
  exact (abs_sub_add_le _ _ _).trans (by linarith)

/-- **Second-order moving-grid Euler–Maclaurin remainder bound** for `ContDiff ℝ 3 f`. -/
theorem abs_movingGrid_second_order_le {f : ℝ → ℝ} {x₀ h a b R M₂ M₃ : ℝ} {k₀ k₁ : ℤ}
    (hh : 0 < h) (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hRa : |(k₀ : ℝ) - (a - x₀) / h| ≤ R) (hRb : |(b - x₀) / h - (k₁ : ℝ)| ≤ R)
    (hf : ContDiff ℝ 3 f)
    (hM₂ : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), |iteratedDeriv 2 f x| ≤ M₂)
    (hM₃ : ∀ x ∈ Icc (min a (x₀ + h * k₀)) (max b (x₀ + h * k₁)), |iteratedDeriv 3 f x| ≤ M₃) :
    |h * (∑ k ∈ Finset.Icc k₀ k₁, f (x₀ + h * k)) - ((∫ x in a..b, f x) -
      h * bernoulliFun 1 ((k₀ : ℝ) - (a - x₀) / h) * f a -
      h * bernoulliFun 1 ((b - x₀) / h - (k₁ : ℝ)) * f b -
      h ^ 2 * (bernoulliFun 2 ((k₀ : ℝ) - (a - x₀) / h) / 2) * deriv f a +
      h ^ 2 * (bernoulliFun 2 ((b - x₀) / h - (k₁ : ℝ)) / 2) * deriv f b)| ≤
      (h ^ 3 / 48) * ((b - a) + 2 * h * R) * M₃ + h ^ 3 * R * (R ^ 2 + R + 1 / 6) * M₂ :=
  abs_movingGrid_second_order_le_of_hasDerivAt hh hab hk hRa hRb
    (fun x _ ↦ (hf.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff (by decide) hf x)
    (fun x _ ↦ by
      have hd := (hf.differentiable_iteratedDeriv 2 (by decide) x).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd)
    (hf.continuous_iteratedDeriv 3 le_rfl).continuousOn hM₂ hM₃

/-- **Midpoint-shifted Euler–Maclaurin remainder bound** (derivative form) on
$x_k = \frac{2k + 1}{2n}$ ($n \ge 1$). -/
theorem abs_midpoint_movingGrid_second_order_le_of_hasDerivAt {f f' f'' f''' : ℝ → ℝ}
    {a b M₂A M₂B : ℝ} {M₃cell : ℤ → ℝ} {n : ℕ} (hn : 1 ≤ n) {k₀ k₁ : ℤ}
    (hab : a ≤ b) (hk : k₀ ≤ k₁)
    (hf : ∀ x ∈ Icc (min a ((2 * (k₀ : ℝ) + 1) / (2 * n)))
        (max b ((2 * (k₁ : ℝ) + 1) / (2 * n))), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (min a ((2 * (k₀ : ℝ) + 1) / (2 * n)))
        (max b ((2 * (k₁ : ℝ) + 1) / (2 * n))), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc (min a ((2 * (k₀ : ℝ) + 1) / (2 * n)))
        (max b ((2 * (k₁ : ℝ) + 1) / (2 * n))), HasDerivAt f'' (f''' x) x)
    (hf''' : ContinuousOn f''' (Icc (min a ((2 * (k₀ : ℝ) + 1) / (2 * n)))
        (max b ((2 * (k₁ : ℝ) + 1) / (2 * n)))))
    (hM₂A : ∀ x ∈ uIcc a ((2 * (k₀ : ℝ) + 1) / (2 * n)), |f'' x| ≤ M₂A)
    (hM₂B : ∀ x ∈ uIcc b ((2 * (k₁ : ℝ) + 1) / (2 * n)), |f'' x| ≤ M₂B)
    (hM₃ : ∀ j ∈ Finset.Ico k₀ k₁, ∀ x ∈ Icc ((2 * (j : ℝ) + 1) / (2 * n))
        ((2 * ((j + 1 : ℤ) : ℝ) + 1) / (2 * n)), |f''' x| ≤ M₃cell j) :
    |(∑ k ∈ Finset.Icc k₀ k₁, f ((2 * (k : ℝ) + 1) / (2 * n))) -
        ((n : ℝ) * (∫ x in a..b, f x) - ((k₀ : ℝ) - n * a) * f a +
          (1 + ((k₁ : ℝ) - n * b)) * f b + ((1 - 12 * ((k₀ : ℝ) - n * a) ^ 2) * f' a -
            (1 - 12 * (1 + ((k₁ : ℝ) - n * b)) ^ 2) * f' b) / (24 * n))| ≤
      (1 / (2 * (n : ℝ) ^ 2)) *
        (|(k₀ : ℝ) - n * a + 1 / 2| * (|(k₀ : ℝ) - n * a + 1 / 2| ^ 2 +
            |(k₀ : ℝ) - n * a + 1 / 2| + 1 / 6) * M₂A +
          |(k₁ : ℝ) - n * b + 1 / 2| * (|(k₁ : ℝ) - n * b + 1 / 2| ^ 2 +
            |(k₁ : ℝ) - n * b + 1 / 2| + 1 / 6) * M₂B) +
      (1 / (48 * (n : ℝ) ^ 3)) * ∑ j ∈ Finset.Ico k₀ k₁, M₃cell j := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hgrid (k : ℤ) : 1 / (2 * (n : ℝ)) + (1 / (n : ℝ)) * (k : ℝ) =
      (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) := by field_simp [hn0]; ring
  have hcell := abs_movingGrid_second_order_cell_le_of_hasDerivAt
    (x₀ := 1 / (2 * (n : ℝ))) (h := 1 / (n : ℝ)) (a := a) (b := b)
    (M₂A := M₂A) (M₂B := M₂B) (M₃cell := M₃cell) (k₀ := k₀) (k₁ := k₁)
    (by positivity) hab hk
    (fun x hx ↦ hf x (by simpa only [hgrid] using hx))
    (fun x hx ↦ hf' x (by simpa only [hgrid] using hx))
    (fun x hx ↦ hf'' x (by simpa only [hgrid] using hx)) (by simpa only [hgrid] using hf''')
    (fun x hx ↦ hM₂A x (by simpa only [hgrid] using hx))
    (fun x hx ↦ hM₂B x (by simpa only [hgrid] using hx))
    (fun j hj x hx ↦ hM₃ j hj x (by simpa only [hgrid] using hx))
  have ha_off : (k₀ : ℝ) - (a - 1 / (2 * (n : ℝ))) / (1 / (n : ℝ)) =
      ((k₀ : ℝ) - (n : ℝ) * a) + 1 / 2 := by field_simp [hn0]; ring
  have hb_off : (b - 1 / (2 * (n : ℝ))) / (1 / (n : ℝ)) - (k₁ : ℝ) =
      -((k₁ : ℝ) - (n : ℝ) * b) - 1 / 2 := by field_simp [hn0]; ring
  have hb_off2 : (k₁ : ℝ) - (b - 1 / (2 * (n : ℝ))) / (1 / (n : ℝ)) =
      ((k₁ : ℝ) - (n : ℝ) * b) + 1 / 2 := by field_simp [hn0]; ring
  simp only [hgrid, one_div_one_div, ha_off, hb_off, hb_off2, bernoulliFun_one,
    bernoulliFun_two] at hcell
  have hL : (n : ℝ) * (∫ x in a..b, f x) - ((k₀ : ℝ) - n * a) * f a +
      (1 + ((k₁ : ℝ) - n * b)) * f b + ((1 - 12 * ((k₀ : ℝ) - n * a) ^ 2) * f' a -
        (1 - 12 * (1 + ((k₁ : ℝ) - n * b)) ^ 2) * f' b) / (24 * n) =
      (n : ℝ) * (∫ x in a..b, f x) - ((k₀ : ℝ) - n * a + 1 / 2 - 1 / 2) * f a -
        (-((k₁ : ℝ) - n * b) - 1 / 2 - 1 / 2) * f b -
        1 / n * (((((k₀ : ℝ) - n * a + 1 / 2) ^ 2 -
          ((k₀ : ℝ) - n * a + 1 / 2) + 6⁻¹) / 2)) * f' a +
        1 / n * ((((-((k₁ : ℝ) - n * b) - 1 / 2) ^ 2 -
          (-((k₁ : ℝ) - n * b) - 1 / 2) + 6⁻¹) / 2)) * f' b := by field_simp [hn0]; ring
  rw [hL, show 1 / (2 * (n : ℝ) ^ 2) = (1 / (n : ℝ)) ^ 2 / 2 by field_simp [hn0],
    show 1 / (48 * (n : ℝ) ^ 3) = (1 / (n : ℝ)) ^ 3 / 48 by field_simp [hn0]]
  exact hcell

/-! ### 4. Sharpness Counterexamples Against Unsigned Derivative Bounds -/

private lemma sum_Icc_zero_succ (g : ℤ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) ↑(m + 1), g k = g ↑(m + 1) + ∑ k ∈ Finset.Icc (0 : ℤ) ↑m, g k := by
  rw [show Finset.Icc (0 : ℤ) ↑(m + 1) = insert ↑(m + 1) (Finset.Icc (0 : ℤ) ↑m) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

private lemma sum_Icc_zero_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_Icc_zero_succ (fun k ↦ (k : ℝ) ^ 2) m, ih]; push_cast; ring

private lemma sum_Icc_zero_pow_four (n : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (k : ℝ) ^ 4 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
        (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_Icc_zero_succ (fun k ↦ (k : ℝ) ^ 4) m, ih]; push_cast; ring

/-- **Sharpness counterexample against unsigned first-order derivative bounds** ($f'' < 0$). -/
theorem counterexample_first_order_unsigned_deriv {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    let f : ℝ → ℝ := fun t ↦ -(t ^ 2); let h : ℝ := 1 / (n : ℝ)
    (∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≤ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 f t ≤ -2) ∧
    C * (h ^ 2 * (1 - 0) * (-2) + h * 0 + h ^ 2 * 0) <
      |h * (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), f (0 + h * k)) - ((∫ x in (0 : ℝ)..1, f x) -
          h * bernoulliFun 1 ((0 : ℤ) - (0 - 0) / h) * f 0 -
          h * bernoulliFun 1 ((1 - 0) / h - (n : ℤ)) * f 1)| := by
  intro f h; have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hd1 : deriv f = fun t : ℝ ↦ -2 * t := by
    ext t; exact ((hasDerivAt_pow 2 t).neg.congr_deriv (by ring) : HasDerivAt f (-2 * t) t).deriv
  have hd2 : iteratedDeriv 2 f = fun _ : ℝ ↦ -2 := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (by simpa using (hasDerivAt_id t).const_mul (-2 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t).deriv
  refine ⟨fun t _ ↦ neg_nonpos.mpr (sq_nonneg t),
    fun t ht ↦ by rw [hd1]; linarith [ht.1], fun t _ ↦ by rw [hd2], ?_⟩
  have hsum : h * ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), f (0 + h * k) =
      -(1 / 3 + 1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2)) := by
    rw [show ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), f (0 + h * k) =
        -(h ^ 2) * ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (k : ℝ) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; ring,
      sum_Icc_zero_sq]
    dsimp [h]; field_simp [hn0]; ring
  have hint : ∫ x in (0 : ℝ)..1, f x = -1 / 3 := by
    change ∫ x in (0 : ℝ)..1, -(x ^ 2) = -1 / 3
    rw [integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -(x ^ 3 / 3))
      (f' := fun x : ℝ ↦ -(x ^ 2))
      (fun x _ ↦ ((hasDerivAt_pow 3 x).div_const 3).neg.congr_deriv (by ring))
      ((continuous_pow 2).neg.intervalIntegrable 0 1)]; norm_num
  have h1 : (1 - 0) / h - ((n : ℤ) : ℝ) = 0 := by dsimp [h]; push_cast; field_simp [hn0]; ring
  rw [hsum, hint, h1, bernoulliFun_one, bernoulliFun_one, show
    -(1 / 3 + 1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2)) - (-1 / 3 -
      h * ((0 : ℤ) - (0 - 0) / h - 1 / 2) * f 0 - h * (0 - 1 / 2) * f 1) =
    -(1 / (6 * (n : ℝ) ^ 2)) by dsimp [f, h]; field_simp [hn0]; ring,
    abs_neg, abs_of_pos (by positivity)]
  have hneg : C * (h ^ 2 * (1 - 0) * (-2) + h * 0 + h ^ 2 * 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hC (by nlinarith [sq_nonneg h])
  linarith [show (0 : ℝ) < 1 / (6 * (n : ℝ) ^ 2) by positivity]

/-- **Sharpness counterexample against unsigned second-order derivative bounds** ($f''' < 0$). -/
theorem counterexample_second_order_unsigned_deriv {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    let f : ℝ → ℝ := fun t ↦ -(t ^ 4); let h : ℝ := 1 / (n : ℝ)
    (∀ t ∈ Icc (1 : ℝ) 2, iteratedDeriv 2 f t ≤ -12) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, iteratedDeriv 3 f t ≤ -24) ∧
    C * (h ^ 3 * (2 - 1) * (-24) + h ^ 3 * (-12)) <
      |h * (∑ k ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ)), f (0 + h * k)) - ((∫ x in (1 : ℝ)..2, f x) -
          h * bernoulliFun 1 ((n : ℤ) - (1 - 0) / h) * f 1 -
          h * bernoulliFun 1 ((2 - 0) / h - ((2 * n : ℤ) : ℝ)) * f 2 -
          h ^ 2 * (bernoulliFun 2 ((n : ℤ) - (1 - 0) / h) / 2) * deriv f 1 +
          h ^ 2 * (bernoulliFun 2 ((2 - 0) / h - ((2 * n : ℤ) : ℝ)) / 2) * deriv f 2)| := by
  intro f h; have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hd1 : deriv f = fun t : ℝ ↦ -4 * t ^ 3 := by
    ext t
    exact ((hasDerivAt_pow 4 t).neg.congr_deriv (by ring) : HasDerivAt f (-4 * t ^ 3) t).deriv
  have hd2 : iteratedDeriv 2 f = fun t : ℝ ↦ -12 * t ^ 2 := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_pow 3 t).const_mul (-4 : ℝ)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦ -4 * s ^ 3) (-12 * t ^ 2) t).deriv
  have hd3 : iteratedDeriv 3 f = fun t : ℝ ↦ -24 * t := by
    ext t; rw [iteratedDeriv_succ, hd2]
    exact (((hasDerivAt_pow 2 t).const_mul (-12 : ℝ)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦ -12 * s ^ 2) (-24 * t) t).deriv
  refine ⟨fun t ht ↦ by rw [hd2]; nlinarith [ht.1], fun t ht ↦ by rw [hd3]; linarith [ht.1], ?_⟩
  have hsum_pow : ∑ k ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ)), (k : ℝ) ^ 4 =
      (∑ k ∈ Finset.Icc (0 : ℤ) ↑(2 * n), (k : ℝ) ^ 4) -
        ∑ k ∈ Finset.Icc (0 : ℤ) ↑(n - 1), (k : ℝ) ^ 4 := by
    have hunion : Finset.Icc (0 : ℤ) ↑(n - 1) ∪ Finset.Icc (n : ℤ) (2 * (n : ℤ)) =
        Finset.Icc (0 : ℤ) ↑(2 * n) := by ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Icc] at hk1 hk2; omega)]; ring
  have hsum : h * ∑ k ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ)), f (0 + h * k) =
      -(31 / 5 + 17 / (2 * (n : ℝ)) + 28 / (12 * (n : ℝ) ^ 2) - 1 / (30 * (n : ℝ) ^ 4)) := by
    rw [show ∑ k ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ)), f (0 + h * k) =
        -(h ^ 4) * ∑ k ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ)), (k : ℝ) ^ 4 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; ring,
      hsum_pow, sum_Icc_zero_pow_four, sum_Icc_zero_pow_four]
    have hm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub hn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
    dsimp [h]; push_cast; rw [hm1]; field_simp [hn0]; ring
  have hint : ∫ x in (1 : ℝ)..2, f x = -31 / 5 := by
    change ∫ x in (1 : ℝ)..2, -(x ^ 4) = -31 / 5
    rw [integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -(x ^ 5 / 5)) (f' := fun x : ℝ ↦ -(x ^ 4))
      (fun x _ ↦ ((hasDerivAt_pow 5 x).div_const 5).neg.congr_deriv (by ring))
      ((continuous_pow 4).neg.intervalIntegrable 1 2)]; norm_num
  have ha_off : ((n : ℤ) : ℝ) - (1 - 0) / h = 0 := by dsimp [h]; push_cast; field_simp [hn0]; ring
  have hb_off : (2 - 0) / h - ((2 * n : ℤ) : ℝ) = 0 := by
    dsimp [h]; push_cast; field_simp [hn0]; ring
  rw [ha_off, hb_off, bernoulliFun_one, bernoulliFun_two, hd1, hsum, hint, show
    -(31 / 5 + 17 / (2 * (n : ℝ)) + 28 / (12 * (n : ℝ) ^ 2) - 1 / (30 * (n : ℝ) ^ 4)) -
      (-31 / 5 - h * (0 - 1 / 2) * f 1 - h * (0 - 1 / 2) * f 2 -
        h ^ 2 * ((0 ^ 2 - 0 + 6⁻¹) / 2) * (-4 * 1 ^ 3) +
        h ^ 2 * ((0 ^ 2 - 0 + 6⁻¹) / 2) * (-4 * 2 ^ 3)) = 1 / (30 * (n : ℝ) ^ 4) by
    dsimp [f, h]; field_simp [hn0]; ring, abs_of_pos (by positivity)]
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  have hneg : C * (h ^ 3 * (2 - 1) * (-24) + h ^ 3 * (-12)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hC (by nlinarith [pow_nonneg hh_nn 3])
  linarith [show (0 : ℝ) < 1 / (30 * (n : ℝ) ^ 4) by positivity]

end Asymptotics
