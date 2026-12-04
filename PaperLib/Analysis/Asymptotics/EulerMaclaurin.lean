module

public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.NumberTheory.ZetaValues

/-!
# Periodic Bernoulli Kernels, Abel Summation, and Euler–Maclaurin Summation

Building on `bernoulliFun` (`Mathlib.NumberTheory.ZetaValues` and
`TauCeti.NumberTheory.ZetaValues`), this module develops $\mathbb{Z}$-periodic Bernoulli kernels,
continuous-integral Abel summation by parts on real intervals, and the all-orders discrete and
trapezoidal Euler–Maclaurin summation formulas with explicit integral remainders and truncation
bounds.

## Main declarations

* `Asymptotics.periodicBernoulli`, `Asymptotics.bernoulliPolyBound`,
  `Asymptotics.continuous_periodicBernoulli`, `Asymptotics.not_continuous_periodicBernoulli_one`,
  `Asymptotics.hasDerivAt_periodicBernoulli_succ`,
  `Asymptotics.integral_periodicBernoulli_intCast_succ`,
  `Asymptotics.abs_periodicBernoulli_one_le`, `Asymptotics.abs_periodicBernoulli_two_le`,
  `Asymptotics.integral_abs_periodicBernoulli_one`,
  `Asymptotics.abs_bernoulliFun_le_bernoulliPolyBound`,
  `Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound`
* `Asymptotics.partialSumIoc`,
  `Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt`,
  `Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral`
* `Asymptotics.unit_euler_maclaurin_derivChain`, `Asymptotics.sum_Ioc_euler_maclaurin_derivChain`,
  `Asymptotics.trapezoidal_euler_maclaurin_derivChain`,
  `Asymptotics.sum_Ioc_euler_maclaurin_iteratedDeriv`,
  `Asymptotics.trapezoidal_euler_maclaurin_iteratedDeriv`,
  `Asymptotics.trapezoidal_euler_maclaurin_first_order_derivChain`,
  `Asymptotics.trapezoidal_euler_maclaurin_second_order_derivChain`
* `Asymptotics.abs_trapezoidal_sub_integral_le_of_hasDerivAt`,
  `Asymptotics.abs_trapezoidal_sub_integral_sub_deriv_le_of_hasDerivAt`,
  `Asymptotics.abs_euler_maclaurin_remainder_derivChain_le`,
  `Asymptotics.abs_euler_maclaurin_remainder_iteratedDeriv_le`,
  `Asymptotics.sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral`,
  `Asymptotics.abs_sum_Ioc_floor_sub_integral_le_of_monotoneOn`,
  `Asymptotics.abs_sum_Ioc_floor_sub_integral_le_of_antitoneOn`
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace Asymptotics

/-! ### 1. Periodic Bernoulli Kernels and Envelope Bounds -/

private lemma bernoulliFun_eval_one_eq (n : ℕ) : bernoulliFun n 1 = bernoulli' n := by
  simpa using TauCeti.bernoulliFun_ratCast n 1

/-- The $n$-th periodic Bernoulli function $\tilde{B}_n(x) := B_n(\{x\})$ on $\mathbb{R}$, built on
`bernoulliFun`. -/
noncomputable def periodicBernoulli (n : ℕ) (x : ℝ) : ℝ :=
  bernoulliFun n (Int.fract x)

/-- Definitional unfolding of `periodicBernoulli` in terms of `bernoulliFun` and `Int.fract`. -/
lemma periodicBernoulli_def (n : ℕ) (x : ℝ) :
    periodicBernoulli n x = bernoulliFun n (Int.fract x) := rfl

/-- The zeroth periodic Bernoulli kernel is identically $1$. -/
@[simp, grind =]
lemma periodicBernoulli_zero (x : ℝ) : periodicBernoulli 0 x = 1 := by simp [periodicBernoulli]

/-- Explicit formula $\tilde{B}_1(x) = \{x\} - 1 / 2$ for the first periodic Bernoulli kernel. -/
lemma periodicBernoulli_one_eq (x : ℝ) : periodicBernoulli 1 x = Int.fract x - 1 / 2 := by
  rw [periodicBernoulli, bernoulliFun_one]

/-- Explicit formula $\tilde{B}_2(x) = \{x\}^2 - \{x\} + 1 / 6$ for the second periodic Bernoulli
kernel. -/
lemma periodicBernoulli_two_eq (x : ℝ) :
    periodicBernoulli 2 x = Int.fract x ^ 2 - Int.fract x + 1 / 6 := by
  rw [periodicBernoulli, bernoulliFun_two]; ring

/-- At every integer $k \in \mathbb{Z}$, $\tilde{B}_n(k)$ equals the $n$-th Bernoulli number
$B_n$. -/
@[simp]
lemma periodicBernoulli_intCast (n : ℕ) (k : ℤ) :
    periodicBernoulli n k = _root_.bernoulli n := by
  simp [periodicBernoulli, bernoulliFun_eval_zero]

/-- Integer-shift invariance $\tilde{B}_n(x + k) = \tilde{B}_n(x)$ for $k \in \mathbb{Z}$. -/
@[simp]
lemma periodicBernoulli_add_intCast (n : ℕ) (x : ℝ) (k : ℤ) :
    periodicBernoulli n (x + k) = periodicBernoulli n x := by
  simp [periodicBernoulli, Int.fract_add_intCast]

/-- Unit-period invariance $\tilde{B}_n(x + 1) = \tilde{B}_n(x)$. -/
@[simp]
lemma periodicBernoulli_add_one (n : ℕ) (x : ℝ) :
    periodicBernoulli n (x + 1) = periodicBernoulli n x := by
  exact_mod_cast periodicBernoulli_add_intCast n x 1

/-- Every `periodicBernoulli n` is periodic with period $1$. -/
theorem periodic_periodicBernoulli (n : ℕ) : Function.Periodic (periodicBernoulli n) 1 :=
  periodicBernoulli_add_one n

/-- On $[k, k + 1)$ ($k \in \mathbb{Z}$), $\tilde{B}_n(x) = B_n(x - k)$. -/
lemma periodicBernoulli_eq_of_mem_Ico (n : ℕ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Ico (k : ℝ) (k + 1)) :
    periodicBernoulli n x = bernoulliFun n (x - k) := by
  rw [periodicBernoulli, Int.fract, Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩]

/-- On $(k, k + 1)$ ($k \in \mathbb{Z}$), $\tilde{B}_n(x) = B_n(x - k)$. -/
lemma periodicBernoulli_eq_of_mem_Ioo (n : ℕ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo (k : ℝ) (k + 1)) :
    periodicBernoulli n x = bernoulliFun n (x - k) :=
  periodicBernoulli_eq_of_mem_Ico n ⟨hx.1.le, hx.2⟩

/-- For $n \ge 2$, $B_n(0) = B_n(1)$ so $\tilde{B}_n$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_periodicBernoulli {n : ℕ} (hn : 2 ≤ n) :
    Continuous (periodicBernoulli n) :=
  ContinuousOn.comp_fract'' (continuous_bernoulliFun n).continuousOn <|
    (bernoulliFun_endpoints_eq_of_ne_one (by omega)).symm

/-- Sharpness witness for `continuous_periodicBernoulli`: $\tilde{B}_1$ has unit jumps at integers
and is not continuous on $\mathbb{R}$. -/
theorem not_continuous_periodicBernoulli_one : ¬ Continuous (periodicBernoulli 1) := by
  intro hc
  have hfr : Filter.Tendsto (Int.fract : ℝ → ℝ) (nhdsWithin (0 : ℝ) (Iio 0)) (nhds 1) := by
    simpa using tendsto_fract_left' (α := ℝ) 0
  have hleft : Filter.Tendsto (periodicBernoulli 1) (nhdsWithin (0 : ℝ) (Iio 0))
      (nhds (1 / 2 : ℝ)) := by
    have h1 := ((continuous_bernoulliFun 1).tendsto 1).comp hfr
    rwa [Function.comp_def, bernoulliFun_eval_one_eq, bernoulli'_one, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] at h1
  have hright : Filter.Tendsto (periodicBernoulli 1) (nhdsWithin (0 : ℝ) (Iio 0))
      (nhds (-1 / 2 : ℝ)) := by
    have h0 : Filter.Tendsto (periodicBernoulli 1) (nhdsWithin (0 : ℝ) (Iio 0))
        (nhds (periodicBernoulli 1 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [show periodicBernoulli 1 0 = -1 / 2 by
      simp [periodicBernoulli, bernoulliFun_eval_zero]] at h0
  have heq := tendsto_nhds_unique hleft hright
  norm_num at heq

/-- Every periodic Bernoulli kernel $\tilde{B}_n$ is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
lemma measurable_periodicBernoulli (n : ℕ) : Measurable (periodicBernoulli n) :=
  (continuous_bernoulliFun n).measurable.comp measurable_fract

/-- Differential recurrence on $(k, k + 1)$ ($k \in \mathbb{Z}$):
$\tilde{B}_{n+1}'(x) = (n + 1)\tilde{B}_n(x)$. -/
theorem hasDerivAt_periodicBernoulli_succ (n : ℕ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo (k : ℝ) (k + 1)) :
    HasDerivAt (periodicBernoulli (n + 1)) ((n + 1 : ℝ) * periodicBernoulli n x) x := by
  have hfun : (fun y : ℝ ↦ bernoulliFun (n + 1) (y - k)) =ᶠ[nhds x]
      periodicBernoulli (n + 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (periodicBernoulli_eq_of_mem_Ioo (n + 1) hy).symm
  have hd : HasDerivAt (fun y : ℝ ↦ bernoulliFun (n + 1) (y - k))
      ((n + 1 : ℝ) * bernoulliFun n (x - k)) x := by
    simpa only [Function.comp_def, id_eq, mul_one, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel] using
      (hasDerivAt_bernoulliFun (n + 1) (x - k)).comp x ((hasDerivAt_id x).sub_const (k : ℝ))
  rw [periodicBernoulli_eq_of_mem_Ioo n hx]
  exact hd.congr_of_eventuallyEq hfun.symm

/-- For $n \ge 1$ and $k \in \mathbb{Z}$, $\int_k^{k+1} \tilde{B}_n(x)\,dx = 0$. -/
theorem integral_periodicBernoulli_intCast_succ {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ∫ x in (k : ℝ)..(k + 1), periodicBernoulli n x = 0 := by
  rw [integral_congr_Ioo_of_le (by linarith) fun x hx ↦ periodicBernoulli_eq_of_mem_Ioo n hx,
    intervalIntegral.integral_comp_sub_right (bernoulliFun n) (k : ℝ), sub_self,
    add_sub_cancel_left]
  exact integral_bernoulliFun_eq_zero (by omega)

/-- Sharp uniform bound $|\tilde{B}_1(x)| \le 1 / 2$ for all $x \in \mathbb{R}$. -/
theorem abs_periodicBernoulli_one_le (x : ℝ) : |periodicBernoulli 1 x| ≤ 1 / 2 := by
  rw [periodicBernoulli_one_eq, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

/-- Sharp uniform bound $|\tilde{B}_2(x)| \le 1 / 6$ for all $x \in \mathbb{R}$. -/
theorem abs_periodicBernoulli_two_le (x : ℝ) : |periodicBernoulli 2 x| ≤ 1 / 6 := by
  rw [periodicBernoulli_two_eq, abs_le]
  have hsq := sq_nonneg (Int.fract x - 1 / 2)
  have hmul := mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg x)
    (sub_nonpos.mpr (Int.fract_lt_one x).le)
  constructor <;> linarith

/-- Unit-interval $L^1$ norm $\int_k^{k+1} |\tilde{B}_1(x)|\,dx = 1 / 4$ for $k \in \mathbb{Z}$. -/
theorem integral_abs_periodicBernoulli_one (k : ℤ) :
    ∫ x in (k : ℝ)..(k + 1), |periodicBernoulli 1 x| = 1 / 4 := by
  rw [integral_congr_Ioo_of_le (by linarith) fun x hx ↦ by
      rw [periodicBernoulli_eq_of_mem_Ioo 1 hx, bernoulliFun_one],
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ |t - 1 / 2|) (k : ℝ), sub_self,
    add_sub_cancel_left]
  have hcont : Continuous (fun t : ℝ ↦ |t - 1 / 2|) := by fun_prop
  rw [← integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
    integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ abs_of_neg (by linarith [ht.2]),
    integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ abs_of_pos (by linarith [ht.1]),
    intervalIntegral.integral_neg]
  have hquad (a b : ℝ) : ∫ t in a..b, (t - 1 / 2) = ((b - 1 / 2) ^ 2 - (a - 1 / 2) ^ 2) / 2 := by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2 / 2) (t - 1 / 2) t :=
      fun t _ ↦ by
        have hsub : HasDerivAt (fun y : ℝ ↦ y - (1 / 2 : ℝ)) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        convert (hsub.pow 2).div_const 2 using 1; ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]; ring
  rw [hquad, hquad]; norm_num

/-- Uniform coefficient majorant $B^*_n := \sum_{i=0}^n |B_i| \binom{n}{i}$ for $B_n$ on $[0, 1]$.
-/
noncomputable def bernoulliPolyBound (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), |(_root_.bernoulli i : ℝ)| * (n.choose i : ℝ)

/-- Definitional unfolding of the Bernoulli envelope constant `bernoulliPolyBound n`. -/
lemma bernoulliPolyBound_def (n : ℕ) :
    bernoulliPolyBound n =
      ∑ i ∈ Finset.range (n + 1), |(_root_.bernoulli i : ℝ)| * (n.choose i : ℝ) := rfl

/-- The zeroth Bernoulli envelope constant equals $1$. -/
@[simp, grind =]
lemma bernoulliPolyBound_zero : bernoulliPolyBound 0 = 1 := by simp [bernoulliPolyBound]

/-- The Bernoulli envelope constant $B^*_n$ is nonnegative for every $n \in \mathbb{N}$. -/
lemma bernoulliPolyBound_nonneg (n : ℕ) : 0 ≤ bernoulliPolyBound n :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- Uniform bound $|B_n(x)| \le B^*_n$ for `bernoulliFun n` on $[0, 1]$. -/
theorem abs_bernoulliFun_le_bernoulliPolyBound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun n x| ≤ bernoulliPolyBound n := by
  rw [bernoulliFun, Polynomial.bernoulli, Polynomial.map_sum, Polynomial.eval_finsetSum,
    bernoulliPolyBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hterm : (((Polynomial.monomial (n - i) (_root_.bernoulli i * (n.choose i : ℚ))).map
      (algebraMap ℚ ℝ)).eval x) =
      (_root_.bernoulli i : ℝ) * (n.choose i : ℝ) * x ^ (n - i) := by
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, eq_ratCast, eq_ratCast,
      Rat.cast_natCast, mul_comm]
  rw [hterm, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose i)),
    abs_pow, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (pow_le_one₀ hx.1 hx.2)

/-- Global uniform bound $|\tilde{B}_n(x)| \le B^*_n$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem abs_periodicBernoulli_le_bernoulliPolyBound (n : ℕ) (x : ℝ) :
    |periodicBernoulli n x| ≤ bernoulliPolyBound n :=
  abs_bernoulliFun_le_bernoulliPolyBound n ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-! ### 2. Continuous-Integral Abel Summation on Real Intervals -/

/-- Step partial sum $C(x) := \sum_{n \in \mathrm{Ioc}\,\lfloor a \rfloor\,\lfloor x \rfloor} c_n$
of a sequence $c : \mathbb{Z} \to M$ over integers in $(\lfloor a \rfloor, \lfloor x \rfloor]$. -/
noncomputable def partialSumIoc {M : Type*} [AddCommMonoid M] (c : ℤ → M) (a x : ℝ) : M :=
  ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊x⌋, c n

/-- Definitional unfolding of `partialSumIoc c a` as a function of $x \in \mathbb{R}$. -/
lemma partialSumIoc_def {M : Type*} [AddCommMonoid M] (c : ℤ → M) (a : ℝ) :
    partialSumIoc c a = fun x ↦ ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊x⌋, c n := rfl

/-- Evaluation formula for the step partial sum `partialSumIoc c a x`. -/
@[simp, grind =]
lemma partialSumIoc_apply {M : Type*} [AddCommMonoid M] (c : ℤ → M) (a x : ℝ) :
    partialSumIoc c a x = ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊x⌋, c n := rfl

/-- For $x \le a$, the step partial sum `Asymptotics.partialSumIoc` vanishes. -/
theorem partialSumIoc_of_le {M : Type*} [AddCommMonoid M] (c : ℤ → M) {a x : ℝ} (h : x ≤ a) :
    partialSumIoc c a x = 0 := by
  rw [partialSumIoc_apply, Finset.Ioc_eq_empty_of_le (Int.floor_mono h), Finset.sum_empty]

/-- At the lower endpoint $x = a$, the step partial sum `Asymptotics.partialSumIoc` vanishes. -/
theorem partialSumIoc_self {M : Type*} [AddCommMonoid M] (c : ℤ → M) (a : ℝ) :
    partialSumIoc c a a = 0 :=
  partialSumIoc_of_le c le_rfl

private lemma partialSumIoc_const_one {a x : ℝ} (hax : a ≤ x) :
    partialSumIoc (fun _ : ℤ ↦ (1 : ℝ)) a x = (⌊x⌋ : ℝ) - ⌊a⌋ := by
  rw [partialSumIoc_apply, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hax))

private lemma partialSumIoc_eq_sum_ite_of_mem_Icc {M : Type*} [AddCommMonoid M] (c : ℤ → M)
    {a b x : ℝ} (hx : x ∈ Icc a b) :
    partialSumIoc c a x = ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, if (n : ℝ) ≤ x then c n else 0 := by
  rw [partialSumIoc_apply, ← Finset.sum_filter]
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨han, hnx⟩ ↦ ⟨⟨han, hnx.trans (Int.floor_mono hx.2)⟩,
    (Int.cast_le.mpr hnx).trans (Int.floor_le x)⟩, fun ⟨⟨h, _⟩, hnx⟩ ↦ ⟨h, Int.le_floor.mpr hnx⟩⟩

private lemma cast_mem_Ioc_of_mem_Ioc_floor {a b : ℝ} {n : ℤ} (hn : n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋) :
    (n : ℝ) ∈ Ioc a b := by
  rw [Finset.mem_Ioc] at hn
  have h1 : (⌊a⌋ : ℝ) + 1 ≤ n := mod_cast Int.add_one_le_iff.mpr hn.1
  exact ⟨by linarith [Int.lt_floor_add_one a], (Int.cast_le.mpr hn.2).trans (Int.floor_le b)⟩

private lemma intervalIntegrable_ite_le_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) {a b u : ℝ}
    {g : ℝ → 𝕜} (hau : a ≤ u) (hub : u ≤ b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ (if u ≤ x then c else 0) * g x) volume a b := by
  have hsub : uIcc u b ⊆ uIcc a b :=
    uIcc_of_le hub ▸ uIcc_of_le (hau.trans hub) ▸ Icc_subset_Icc_left hau
  refine (IntervalIntegrable.congr_ae IntervalIntegrable.zero ?_).trans
    (((hg.mono_set hsub).const_mul c).congr_ae ?_)
  · rw [uIoc_of_le hau, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx; simp [not_le_of_gt hx.2]
  · rw [uIoc_of_le hub, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx; simp [hx.1.le]

private lemma integral_ite_le_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) {a b u : ℝ} {g : ℝ → 𝕜}
    (hau : a ≤ u) (hub : u ≤ b) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, (if u ≤ x then c else 0) * g x = c * ∫ x in u..b, g x := by
  have h_l := intervalIntegrable_ite_le_mul c hau le_rfl (hg.mono_set
    (uIcc_of_le hau ▸ uIcc_of_le (hau.trans hub) ▸ Icc_subset_Icc_right hub))
  have h_r := intervalIntegrable_ite_le_mul c le_rfl hub (hg.mono_set
    (uIcc_of_le hub ▸ uIcc_of_le (hau.trans hub) ▸ Icc_subset_Icc_left hau))
  rw [← integral_add_adjacent_intervals h_l h_r,
    (integral_congr_Ioo_of_le hau fun x hx ↦ by simp [not_le_of_gt hx.2]).trans integral_zero,
    (integral_congr_Ioo_of_le hub fun x hx ↦ by simp [hx.1.le]).trans
      (intervalIntegral.integral_const_mul c g), zero_add]

/-- If $a \le b$ and $g$ is interval-integrable on $[a, b]$, then $x \mapsto C(x) g(x)$ is
interval-integrable on $[a, b]$. -/
theorem intervalIntegrable_partialSumIoc_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℤ → 𝕜) {a b : ℝ}
    {g : ℝ → 𝕜} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ partialSumIoc c a x * g x) volume a b := by
  apply (IntervalIntegrable.sum (Finset.Ioc ⌊a⌋ ⌊b⌋) fun n hn ↦ intervalIntegrable_ite_le_mul (c n)
    (cast_mem_Ioc_of_mem_Ioc_floor hn).1.le (cast_mem_Ioc_of_mem_Ioc_floor hn).2 hg).congr_ae
  rw [uIoc_of_le hab]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
  rw [Finset.sum_apply, partialSumIoc_eq_sum_ite_of_mem_Icc c ⟨hx.1.le, hx.2⟩, Finset.sum_mul]

private lemma integral_partialSumIoc_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℤ → 𝕜) {g : ℝ → 𝕜} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, partialSumIoc c a x * g x =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * ∫ x in (n : ℝ)..b, g x := by
  rw [integral_congr_Ioo_of_le hab fun x hx ↦ by
    rw [partialSumIoc_eq_sum_ite_of_mem_Icc c ⟨hx.1.le, hx.2.le⟩, Finset.sum_mul],
    intervalIntegral.integral_finsetSum fun n hn ↦ intervalIntegrable_ite_le_mul (c n)
      (cast_mem_Ioc_of_mem_Ioc_floor hn).1.le (cast_mem_Ioc_of_mem_Ioc_floor hn).2 hg]
  exact Finset.sum_congr rfl fun n hn ↦ integral_ite_le_mul (c n)
    (cast_mem_Ioc_of_mem_Ioc_floor hn).1.le (cast_mem_Ioc_of_mem_Ioc_floor hn).2 hg

/-- **Continuous-integral Abel summation by parts** on $(a, b]$ ($a \le b$) over `[RCLike 𝕜]`:
if $g$ has derivative $g'(x)$ at every $x \in [a, b]$ and $g'$ is interval-integrable on $[a, b]$,
then $\sum_{\lfloor a \rfloor < n \le \lfloor b \rfloor} c_n g(n) =
C(b) g(b) - \int_a^b C(x) g'(x)\,dx$. -/
theorem sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt {𝕜 : Type*} [RCLike 𝕜]
    (c : ℤ → 𝕜) {g g' : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume a b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * g n =
      partialSumIoc c a b * g b - ∫ x in a..b, partialSumIoc c a x * g' x := by
  have hint_eq : ∫ x in a..b, partialSumIoc c a x * g' x =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * (g b - g n) := by
    rw [integral_partialSumIoc_mul c hab hg']
    refine Finset.sum_congr rfl fun n hn ↦ congrArg (c n * ·) ?_
    have hn_m := cast_mem_Ioc_of_mem_Ioc_floor hn
    exact integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hg x ((uIcc_of_le hn_m.2 ▸ Icc_subset_Icc_left hn_m.1.le) hx))
      (hg'.mono_set (uIcc_of_le hn_m.2 ▸ uIcc_of_le hab ▸ Icc_subset_Icc_left hn_m.1.le))
  rw [hint_eq]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, partialSumIoc_apply]
  ring

private lemma intervalIntegrable_deriv_of_contDiffOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (deriv f) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  apply ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).intervalIntegrable_of_Icc
    hab).congr_ae
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- **Continuous-integral Abel summation by parts** on $(a, b]$ ($a \le b$) for $C^1$ functions
$g \in C^1([a, b], \mathbb{K})$ over `[RCLike 𝕜]`. -/
theorem sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral {𝕜 : Type*} [RCLike 𝕜] (c : ℤ → 𝕜)
    {g : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b) (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * g n =
      partialSumIoc c a b * g b - ∫ x in a..b, partialSumIoc c a x * deriv g x := by
  have hint_eq : ∫ x in a..b, partialSumIoc c a x * deriv g x =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * (g b - g n) := by
    rw [integral_partialSumIoc_mul c hab (intervalIntegrable_deriv_of_contDiffOn_Icc hab hg)]
    refine Finset.sum_congr rfl fun n hn ↦ congrArg (c n * ·) (integral_deriv_of_contDiffOn_Icc
      (hg.mono (Icc_subset_Icc_left (cast_mem_Ioc_of_mem_Ioc_floor hn).1.le))
      (cast_mem_Ioc_of_mem_Ioc_floor hn).2)
  rw [hint_eq]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, partialSumIoc_apply]
  ring

/-! ### 3. All-Orders Euler–Maclaurin Summation Formula -/

private lemma unit_step_derivChain {D : ℕ → ℝ → ℝ} {r : ℕ} {k : ℤ}
    (hdr : ∀ x ∈ Icc (k : ℝ) (k + 1), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D (r + 1)) (Icc (k : ℝ) (k + 1))) :
    (D r (k + 1) * bernoulli' (r + 1) - D r k * _root_.bernoulli (r + 1)) /
        ((r + 1).factorial : ℝ) =
      (1 / (r.factorial : ℝ)) * (∫ x in (k : ℝ)..(k + 1), periodicBernoulli r x * D r x) +
      (1 / ((r + 1).factorial : ℝ)) *
        (∫ x in (k : ℝ)..(k + 1), periodicBernoulli (r + 1) x * D (r + 1) x) := by
  have hk : (k : ℝ) ≤ k + 1 := by linarith
  let g : ℝ → ℝ := fun x ↦ (bernoulliFun (r + 1) (x - k) / ((r + 1).factorial : ℝ)) * D r x
  have hD_cont : ContinuousOn (D r) (Icc (k : ℝ) (k + 1)) :=
    fun x hx ↦ (hdr x hx).continuousAt.continuousWithinAt
  have hpoly_cont (j : ℕ) : Continuous (fun x : ℝ ↦ bernoulliFun j (x - k)) :=
    (continuous_bernoulliFun j).comp (continuous_id.sub continuous_const)
  have hg_deriv : ∀ x ∈ uIcc (k : ℝ) (k + 1), HasDerivAt g
      ((1 / (r.factorial : ℝ)) * (bernoulliFun r (x - k) * D r x) +
        (1 / ((r + 1).factorial : ℝ)) * (bernoulliFun (r + 1) (x - k) * D (r + 1) x)) x := by
    rw [uIcc_of_le hk]; intro x hx
    have hbp : HasDerivAt (fun y : ℝ ↦ bernoulliFun (r + 1) (y - k) / ((r + 1).factorial : ℝ))
        ((((r + 1 : ℕ) : ℝ) * bernoulliFun r (x - k)) / ((r + 1).factorial : ℝ)) x := by
      simpa only [Function.comp_def, id_eq, mul_one, Nat.add_sub_cancel] using
        ((hasDerivAt_bernoulliFun (r + 1) (x - k)).comp x
          ((hasDerivAt_id x).sub_const (k : ℝ))).div_const ((r + 1).factorial : ℝ)
    convert hbp.mul (hdr x hx) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hint₁ : IntervalIntegrable
      (fun x ↦ (1 / (r.factorial : ℝ)) * (bernoulliFun r (x - k) * D r x))
      volume (k : ℝ) (k + 1) :=
    (continuousOn_const.mul ((hpoly_cont r).continuousOn.mul hD_cont)).intervalIntegrable_of_Icc hk
  have hint₂ : IntervalIntegrable
      (fun x ↦ (1 / ((r + 1).factorial : ℝ)) * (bernoulliFun (r + 1) (x - k) * D (r + 1) x))
      volume (k : ℝ) (k + 1) :=
    (continuousOn_const.mul
      ((hpoly_cont (r + 1)).continuousOn.mul hcont)).intervalIntegrable_of_Icc hk
  have hftc := integral_eq_sub_of_hasDerivAt hg_deriv (hint₁.add hint₂)
  rw [integral_add hint₁ hint₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_congr_Ioo_of_le hk fun x hx ↦
      congrArg (· * D r x) (periodicBernoulli_eq_of_mem_Ioo r hx).symm,
    integral_congr_Ioo_of_le hk fun x hx ↦
      congrArg (· * D (r + 1) x) (periodicBernoulli_eq_of_mem_Ioo (r + 1) hx).symm] at hftc
  have hg_sub : g (k + 1) - g k =
      (D r (k + 1) * bernoulli' (r + 1) - D r k * _root_.bernoulli (r + 1)) /
        ((r + 1).factorial : ℝ) := by
    simp only [g, add_sub_cancel_left, sub_self, bernoulliFun_eval_one_eq, bernoulliFun_eval_zero]
    ring
  exact (hftc.trans hg_sub).symm

/-- **Unit-interval all-orders Euler–Maclaurin identity** for a derivative chain
$D : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of order $m \ge 1$ on $[k, k + 1]$:
$D_0(k + 1) = \int_k^{k+1} D_0(x)\,dx + \frac{D_0(k + 1) - D_0(k)}{2} +
\sum_{r \in \mathrm{Icc}\, 2\, m} \frac{(-1)^r B_r}{r!} (D_{r-1}(k + 1) - D_{r-1}(k)) +
\frac{(-1)^{m+1}}{m!} \int_k^{k+1} \tilde{B}_m(x) D_m(x)\,dx$. -/
theorem unit_euler_maclaurin_derivChain {D : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hderiv : ∀ r < m, ∀ x ∈ Icc (k : ℝ) (k + 1), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D m) (Icc (k : ℝ) (k + 1))) :
    D 0 (k + 1) =
      (∫ x in (k : ℝ)..(k + 1), D 0 x) + (D 0 (k + 1) - D 0 k) / 2 +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) (k + 1) - D (r - 1) k)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (k : ℝ)..(k + 1), periodicBernoulli m x * D m x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    have h0 := unit_step_derivChain (D := D) (r := 0) (k := k) (hderiv 0 Nat.zero_lt_one) hcont
    have hIcc : Finset.Icc 2 1 = ∅ := by simp
    rw [show (-1 : ℝ) ^ (0 + 1 + 1) = 1 by norm_num]
    simp only [hIcc, Finset.sum_empty, add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      div_one, one_mul, Nat.factorial_zero, bernoulli'_one, bernoulli_one, Rat.cast_div,
      Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, periodicBernoulli_zero] at h0 ⊢
    linarith
  | succ j ih =>
    have hprev := ih (Nat.le_add_left 1 j) (fun r hr x hx ↦ hderiv r (by omega) x hx)
      (fun x hx ↦ (hderiv (j + 1) (by omega) x hx).continuousAt.continuousWithinAt)
    have hstep := unit_step_derivChain (D := D) (r := j + 1) (k := k)
      (hderiv (j + 1) (by omega)) hcont
    have hb_eq : bernoulli' (j + 2) = _root_.bernoulli (j + 2) :=
      (bernoulli_eq_bernoulli'_of_ne_one (by omega)).symm
    have hIcc : Finset.Icc 2 (j + 2) = insert (j + 2) (Finset.Icc 2 (j + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show j + 1 + 1 = j + 2 by omega] at hstep ⊢
    rw [hb_eq] at hstep
    rw [hIcc, Finset.sum_insert (by simp)]
    have hsign : (-1 : ℝ) ^ (j + 2 + 1) = -((-1 : ℝ) ^ (j + 2)) := by rw [pow_succ]; ring
    have hmul := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ (j + 2) * z) hstep
    have hterm : (-1 : ℝ) ^ (j + 2) *
        ((D (j + 1) (k + 1) * (_root_.bernoulli (j + 2) : ℝ) -
          D (j + 1) k * (_root_.bernoulli (j + 2) : ℝ)) / ((j + 2).factorial : ℝ)) =
        ((-1 : ℝ) ^ (j + 2) * (_root_.bernoulli (j + 2) : ℝ) / ((j + 2).factorial : ℝ)) *
          (D (j + 2 - 1) (k + 1) - D (j + 2 - 1) k) := by
      rw [show j + 2 - 1 = j + 1 by omega]; ring
    change (-1 : ℝ) ^ (j + 2) *
        ((D (j + 1) (k + 1) * (_root_.bernoulli (j + 2) : ℝ) -
          D (j + 1) k * (_root_.bernoulli (j + 2) : ℝ)) / ((j + 2).factorial : ℝ)) =
      (-1 : ℝ) ^ (j + 2) *
        ((1 / ((j + 1).factorial : ℝ)) *
          (∫ x in (k : ℝ)..(k + 1), periodicBernoulli (j + 1) x * D (j + 1) x) +
        (1 / ((j + 2).factorial : ℝ)) *
          (∫ x in (k : ℝ)..(k + 1), periodicBernoulli (j + 2) x * D (j + 2) x)) at hmul
    rw [hterm, mul_add, ← mul_assoc, ← mul_assoc, one_div, one_div, ← div_eq_mul_inv,
      ← div_eq_mul_inv] at hmul
    rw [hsign, neg_div]; linarith

/-- **Unit-interval symmetric trapezoidal Euler–Maclaurin identity** for a derivative chain
$D : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of order $m \ge 1$ on $[k, k + 1]$. -/
theorem unit_trapezoidal_euler_maclaurin_derivChain {D : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hderiv : ∀ r < m, ∀ x ∈ Icc (k : ℝ) (k + 1), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D m) (Icc (k : ℝ) (k + 1))) :
    (D 0 k + D 0 (k + 1)) / 2 =
      (∫ x in (k : ℝ)..(k + 1), D 0 x) +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) (k + 1) - D (r - 1) k)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (k : ℝ)..(k + 1), periodicBernoulli m x * D m x := by
  linarith [unit_euler_maclaurin_derivChain hm hderiv hcont]

private lemma sum_Ico_eq_sum_range_int {M : Type*} [AddCommMonoid M] (f : ℤ → M) {a b : ℤ}
    (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, f k = ∑ i ∈ Finset.range (b - a).toNat, f (a + i) := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  rw [show (a + ↑N - a).toNat = N by omega]; clear hab
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Ico a (a + ↑(n + 1)) = insert (a + ↑n) (Finset.Ico a (a + ↑n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma sum_Ico_sub_int {G : Type*} [AddCommGroup G] (g : ℤ → G) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  rw [sum_Ico_eq_sum_range_int _ hab]
  have h1 := Finset.sum_range_sub (fun i : ℕ ↦ g (a + i)) (b - a).toNat
  have hb : a + ↑(b - a).toNat = b := by omega
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, Nat.cast_zero, add_zero, hb] using h1

private lemma sum_Ico_integral_unit_intervals {g : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hunit : ∀ k ∈ Finset.Ico a b, IntervalIntegrable g volume (k : ℝ) (k + 1)) :
    (∑ k ∈ Finset.Ico a b, ∫ x in (k : ℝ)..(k + 1), g x) = ∫ x in (a : ℝ)..(b : ℝ), g x := by
  rw [sum_Ico_eq_sum_range_int _ hab]
  have h := sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (a : ℝ) + i) (n := (b - a).toNat)
    (f := g) (μ := volume) fun i hi ↦ by
      have hmem : a + (i : ℤ) ∈ Finset.Ico a b := by rw [Finset.mem_Ico]; omega
      simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_assoc] using
        hunit (a + i) hmem
  have hbz : a + ↑(b - a).toNat = b := by omega
  have hb : (a : ℝ) + ((b - a).toNat : ℝ) = b := by exact_mod_cast hbz
  simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_assoc,
    Nat.cast_zero, add_zero, hb] using h

private lemma intervalIntegrable_add_nat_of_unit {g : ℝ → ℝ} (a : ℤ) :
    ∀ N : ℕ, (∀ i < N, IntervalIntegrable g volume ((a + i : ℤ) : ℝ) (((a + i : ℤ) : ℝ) + 1)) →
      IntervalIntegrable g volume (a : ℝ) ((a + N : ℤ) : ℝ)
  | 0, _ => by simp
  | n + 1, h => by
    have ih := intervalIntegrable_add_nat_of_unit a n (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have hlast := h n (Nat.lt_succ_self n)
    have hc : ((a + (n + 1 : ℕ) : ℤ) : ℝ) = ((a + n : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [hc]
    exact ih.trans hlast

private lemma intervalIntegrable_of_Ico_unit {g : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hunit : ∀ k ∈ Finset.Ico a b, IntervalIntegrable g volume (k : ℝ) (k + 1)) :
    IntervalIntegrable g volume (a : ℝ) (b : ℝ) := by
  have hb : ((a + (b - a).toNat : ℤ) : ℝ) = (b : ℝ) := by
    exact_mod_cast (by omega : a + ↑(b - a).toNat = b)
  rw [← hb]
  refine intervalIntegrable_add_nat_of_unit a (b - a).toNat fun i hi ↦ ?_
  exact hunit (a + i) (by rw [Finset.mem_Ico]; omega)

private lemma Icc_unit_subset_Icc_int {a b k : ℤ} (hk : k ∈ Finset.Ico a b) :
    Icc (k : ℝ) (k + 1) ⊆ Icc (a : ℝ) (b : ℝ) := by
  rw [Finset.mem_Ico] at hk
  exact fun x hx ↦ ⟨(Int.cast_le.mpr hk.1).trans hx.1, hx.2.trans (by exact_mod_cast hk.2)⟩

private lemma intervalIntegrable_periodicBernoulli_mul_unit (m : ℕ) {g : ℝ → ℝ} {k : ℤ}
    (hg : ContinuousOn g (Icc (k : ℝ) (k + 1))) :
    IntervalIntegrable (fun x ↦ periodicBernoulli m x * g x) volume (k : ℝ) (k + 1) := by
  have hk : (k : ℝ) ≤ k + 1 := by linarith
  have hmul : ContinuousOn (fun x : ℝ ↦ bernoulliFun m (x - k) * g x) (Icc (k : ℝ) (k + 1)) :=
    (((continuous_bernoulliFun m).comp (continuous_id.sub continuous_const)).continuousOn).mul hg
  refine (hmul.intervalIntegrable_of_Icc hk).congr_ae ?_
  rw [uIoc_of_le hk, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  exact congrArg (· * g x) (periodicBernoulli_eq_of_mem_Ioo m hx).symm

private lemma intervalIntegrable_periodicBernoulli_mul (m : ℕ) {g : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc (a : ℝ) (b : ℝ))) :
    IntervalIntegrable (fun x ↦ periodicBernoulli m x * g x) volume (a : ℝ) (b : ℝ) :=
  intervalIntegrable_of_Ico_unit hab fun _ hk ↦
    intervalIntegrable_periodicBernoulli_mul_unit m (hg.mono (Icc_unit_subset_Icc_int hk))

private lemma sum_Ioc_eq_sum_Ico_succ {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a b : ℤ) :
    ∑ n ∈ Finset.Ioc a b, f n = ∑ k ∈ Finset.Ico a b, f (k + 1) := by
  by_cases hab : a ≤ b
  · rw [sum_Ico_eq_sum_range_int (fun k ↦ f (k + 1)) hab]
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
    rw [show (a + ↑N - a).toNat = N by omega]; clear hab
    induction N with
    | zero => simp
    | succ n ih =>
      have h1 : Finset.Ioc a (a + ↑(n + 1)) = insert (a + ↑(n + 1)) (Finset.Ioc a (a + ↑n)) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), ih, Finset.sum_range_succ,
        show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by omega, add_comm]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty]

private lemma trapezoidal_Ioo_eq_sum_Ioc_add (f : ℝ → ℝ) {a b : ℤ} (hab : a < b) :
    (f a + f b) / 2 + (∑ n ∈ Finset.Ioo a b, f n) =
      (∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2 := by
  have h1 : Finset.Ioc a b = insert b (Finset.Ioo a b) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h1, Finset.sum_insert (by simp)]; ring

/-- **Multi-step all-orders Euler–Maclaurin summation formula** (right-endpoint sum) on $[a, b]$
($a, b \in \mathbb{Z}$, $a \le b$) for a derivative chain
$D : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of order $m \ge 1$:
$\sum_{n \in \mathrm{Ioc}\, a\, b} D_0(n) = \int_a^b D_0(x)\,dx + \frac{D_0(b) - D_0(a)}{2} +
\sum_{r \in \mathrm{Icc}\, 2\, m} \frac{(-1)^r B_r}{r!} (D_{r-1}(b) - D_{r-1}(a)) +
\frac{(-1)^{m+1}}{m!} \int_a^b \tilde{B}_m(x) D_m(x)\,dx$. -/
theorem sum_Ioc_euler_maclaurin_derivChain {D : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a ≤ b)
    (hderiv : ∀ r < m, ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D m) (Icc (a : ℝ) (b : ℝ))) :
    ∑ n ∈ Finset.Ioc a b, D 0 n =
      (∫ x in (a : ℝ)..(b : ℝ), D 0 x) + (D 0 b - D 0 a) / 2 +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) b - D (r - 1) a)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli m x * D m x := by
  rw [sum_Ioc_eq_sum_Ico_succ (fun n : ℤ ↦ D 0 n) a b]
  have hunit : ∀ k ∈ Finset.Ico a b,
      D 0 ((k + 1 : ℤ) : ℝ) =
        (∫ x in (k : ℝ)..(k + 1), D 0 x) + (D 0 ((k + 1 : ℤ) : ℝ) - D 0 k) / 2 +
        (∑ r ∈ Finset.Icc 2 m,
          ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
            (D (r - 1) ((k + 1 : ℤ) : ℝ) - D (r - 1) k)) +
        ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ∫ x in (k : ℝ)..(k + 1), periodicBernoulli m x * D m x := fun k hk ↦ by
    have hsub := Icc_unit_subset_Icc_int hk
    simpa only [Int.cast_add, Int.cast_one] using unit_euler_maclaurin_derivChain hm
      (fun r hr x hx ↦ hderiv r hr x (hsub hx)) (hcont.mono hsub)
  rw [Finset.sum_congr rfl hunit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hD0_cont : ContinuousOn (D 0) (Icc (a : ℝ) (b : ℝ)) :=
    fun x hx ↦ (hderiv 0 (by omega) x hx).continuousAt.continuousWithinAt
  rw [sum_Ico_integral_unit_intervals hab fun _ hk ↦
      (hD0_cont.mono (Icc_unit_subset_Icc_int hk)).intervalIntegrable_of_Icc (by linarith),
    ← Finset.sum_div, sum_Ico_sub_int (fun k : ℤ ↦ D 0 k) hab, Finset.sum_comm]
  have htel_r : (∑ r ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Ico a b,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) ((k + 1 : ℤ) : ℝ) - D (r - 1) k)) =
      ∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) b - D (r - 1) a) := Finset.sum_congr rfl fun r _ ↦ by
    rw [← Finset.mul_sum, sum_Ico_sub_int (fun k : ℤ ↦ D (r - 1) k) hab]
  rw [htel_r, ← Finset.mul_sum, sum_Ico_integral_unit_intervals hab fun _ hk ↦
    intervalIntegrable_periodicBernoulli_mul_unit m (hcont.mono (Icc_unit_subset_Icc_int hk))]

/-- **Multi-step symmetric trapezoidal all-orders Euler–Maclaurin formula** on $[a, b]$
($a, b \in \mathbb{Z}$, $a < b$) for a derivative chain
$D : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of order $m \ge 1$:
$\frac{D_0(a) + D_0(b)}{2} + \sum_{n \in \mathrm{Ioo}\, a\, b} D_0(n) =
\int_a^b D_0(x)\,dx + \sum_{r \in \mathrm{Icc}\, 2\, m} \frac{(-1)^r B_r}{r!}
(D_{r-1}(b) - D_{r-1}(a)) + \frac{(-1)^{m+1}}{m!} \int_a^b \tilde{B}_m(x) D_m(x)\,dx$. -/
theorem trapezoidal_euler_maclaurin_derivChain {D : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a < b)
    (hderiv : ∀ r < m, ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D m) (Icc (a : ℝ) (b : ℝ))) :
    (D 0 a + D 0 b) / 2 + (∑ n ∈ Finset.Ioo a b, D 0 n) =
      (∫ x in (a : ℝ)..(b : ℝ), D 0 x) +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) b - D (r - 1) a)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli m x * D m x := by
  rw [trapezoidal_Ioo_eq_sum_Ioc_add (D 0) hab,
    sum_Ioc_euler_maclaurin_derivChain hm hab.le hderiv hcont]
  ring

private lemma hasDerivAt_iteratedDeriv_of_lt {f : ℝ → ℝ} {m r : ℕ} (hrm : r < m)
    (hf : ContDiff ℝ m f) (x : ℝ) :
    HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv r (by exact_mod_cast hrm)) x).hasDerivAt

/-- **Unit-interval all-orders Euler–Maclaurin identity** for `ContDiff ℝ m f` ($m \ge 1$). -/
theorem unit_euler_maclaurin_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiff ℝ m f) (k : ℤ) :
    f (k + 1) =
      (∫ x in (k : ℝ)..(k + 1), f x) + (f (k + 1) - f k) / 2 +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (iteratedDeriv (r - 1) f (k + 1) - iteratedDeriv (r - 1) f k)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (k : ℝ)..(k + 1), periodicBernoulli m x * iteratedDeriv m f x := by
  simpa only [iteratedDeriv_zero] using
    unit_euler_maclaurin_derivChain (D := fun r ↦ iteratedDeriv r f) hm
      (fun r hr x _ ↦ hasDerivAt_iteratedDeriv_of_lt hr hf x)
      (hf.continuous_iteratedDeriv m le_rfl).continuousOn

/-- **All-orders Euler–Maclaurin summation formula** (right-endpoint sum) on $[a, b]$
($a, b \in \mathbb{Z}$, $a \le b$) for `ContDiff ℝ m f` ($m \ge 1$). -/
theorem sum_Ioc_euler_maclaurin_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a ≤ b) (hf : ContDiff ℝ m f) :
    ∑ n ∈ Finset.Ioc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f b - f a) / 2 +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli m x * iteratedDeriv m f x := by
  simpa only [iteratedDeriv_zero] using
    sum_Ioc_euler_maclaurin_derivChain (D := fun r ↦ iteratedDeriv r f) hm hab
      (fun r hr x _ ↦ hasDerivAt_iteratedDeriv_of_lt hr hf x)
      (hf.continuous_iteratedDeriv m le_rfl).continuousOn

/-- **Symmetric trapezoidal all-orders Euler–Maclaurin summation formula** on $[a, b]$
($a, b \in \mathbb{Z}$, $a < b$) for `ContDiff ℝ m f` ($m \ge 1$). -/
theorem trapezoidal_euler_maclaurin_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a < b) (hf : ContDiff ℝ m f) :
    (f a + f b) / 2 + (∑ n ∈ Finset.Ioo a b, f n) =
      (∫ x in (a : ℝ)..(b : ℝ), f x) +
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli m x * iteratedDeriv m f x := by
  simpa only [iteratedDeriv_zero] using
    trapezoidal_euler_maclaurin_derivChain (D := fun r ↦ iteratedDeriv r f) hm hab
      (fun r hr x _ ↦ hasDerivAt_iteratedDeriv_of_lt hr hf x)
      (hf.continuous_iteratedDeriv m le_rfl).continuousOn

/-- **First-order Euler–Maclaurin summation formula** ($m = 1$, derivative-chain form) on $[a, b]$
($a, b \in \mathbb{Z}$, $a \le b$). -/
theorem trapezoidal_euler_maclaurin_first_order_derivChain {f f' : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc (a : ℝ) (b : ℝ))) :
    (∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2 =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * f' x := by
  let D : ℕ → ℝ → ℝ := fun r ↦ if r = 0 then f else f'
  have h := sum_Ioc_euler_maclaurin_derivChain (D := D) le_rfl hab
    (fun r hr x hx ↦ by
      obtain rfl : r = 0 := by omega
      simpa only [D, zero_add, one_ne_zero, ↓reduceIte] using hf x hx)
    (by simpa only [D, one_ne_zero, ↓reduceIte] using hf')
  have hIcc : Finset.Icc 2 1 = ∅ := by simp
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num] at h
  simp only [D, ↓reduceIte, one_ne_zero, hIcc, Finset.sum_empty, add_zero, Nat.factorial_one,
    Nat.cast_one, div_one, one_mul] at h
  linarith

/-- **Second-order Euler–Maclaurin summation formula** ($m = 2$, derivative-chain form) on $[a, b]$
($a, b \in \mathbb{Z}$, $a \le b$). -/
theorem trapezoidal_euler_maclaurin_second_order_derivChain {f f' f'' : ℝ → ℝ} {a b : ℤ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Icc (a : ℝ) (b : ℝ))) :
    (∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2 =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f' b - f' a) / 12 -
      (1 / 2) * ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 2 x * f'' x := by
  let D : ℕ → ℝ → ℝ := fun r ↦ if r = 0 then f else if r = 1 then f' else f''
  have hD2 : D 2 = f'' := rfl
  have hD1 : D 1 = f' := rfl
  have hD0 : D 0 = f := rfl
  have h := sum_Ioc_euler_maclaurin_derivChain (D := D) (m := 2) (by decide) hab
    (fun r hr x hx ↦ by
      rcases r with _ | _ | r
      · exact hf x hx
      · exact hf' x hx
      · omega)
    (hD2 ▸ hf'')
  rw [show Finset.Icc 2 2 = {2} by simp, Finset.sum_singleton, show (2 : ℕ) - 1 = 1 from rfl,
    hD0, hD1, hD2, show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num] at h
  simp only [even_two, Even.neg_pow, one_pow, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat,
    show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h
  linarith

/-- **First-order Euler–Maclaurin summation formula** ($m = 1$) on $[a, b]$ ($a \le b$) for
`ContDiff ℝ 1 f`. -/
theorem trapezoidal_euler_maclaurin_first_order {f : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) :
    (∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2 =
      (∫ x in (a : ℝ)..(b : ℝ), f x) +
      ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * deriv f x :=
  trapezoidal_euler_maclaurin_first_order_derivChain hab
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (hf.continuous_deriv le_rfl).continuousOn

/-- **Second-order Euler–Maclaurin summation formula** ($m = 2$) on $[a, b]$ ($a \le b$) for
`ContDiff ℝ 2 f`. -/
theorem trapezoidal_euler_maclaurin_second_order {f : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) :
    (∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2 =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (deriv f b - deriv f a) / 12 -
      (1 / 2) * ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 2 x * iteratedDeriv 2 f x := by
  have h1 : ∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := fun x ↦ by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (m := 2) (r := 1)
      (by decide) hf x
  exact trapezoidal_euler_maclaurin_second_order_derivChain hab
    (fun x _ ↦ (hf.differentiable (by decide) x).hasDerivAt) (fun x _ ↦ h1 x)
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn

/-! ### 4. Explicit Truncation and Monotone Remainder Bounds -/

/-- **First-order trapezoidal Euler–Maclaurin error bound** (derivative-chain form): under
$|f'(x)| \le M_1$ on $[a, b]$ ($a, b \in \mathbb{Z}$, $a \le b$), the trapezoidal error is at most
$\frac{b - a}{4} M_1$. -/
theorem abs_trapezoidal_sub_integral_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℤ} {M₁ : ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc (a : ℝ) (b : ℝ)))
    (hM₁ : ∀ x ∈ Icc (a : ℝ) (b : ℝ), |f' x| ≤ M₁) :
    |((∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2) - ∫ x in (a : ℝ)..(b : ℝ), f x| ≤
      ((b : ℝ) - a) / 4 * M₁ := by
  have heq : ((∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2) - (∫ x in (a : ℝ)..(b : ℝ), f x) =
      ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * f' x := by
    linarith [trapezoidal_euler_maclaurin_first_order_derivChain hab hf hf']
  rw [heq, ← sum_Ico_integral_unit_intervals hab fun _ hk ↦
    intervalIntegrable_periodicBernoulli_mul_unit 1 (hf'.mono (Icc_unit_subset_Icc_int hk))]
  have hunit_le : ∀ k ∈ Finset.Ico a b,
      |∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' x| ≤ M₁ / 4 := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ k + 1 := by linarith
    have hsub := Icc_unit_subset_Icc_int hk
    have hint := intervalIntegrable_periodicBernoulli_mul_unit 1 (hf'.mono hsub)
    have hb1 : IntervalIntegrable (fun x ↦ |periodicBernoulli 1 x|) volume (k : ℝ) (k + 1) := by
      simpa only [mul_one, Real.norm_eq_abs] using
        (intervalIntegrable_periodicBernoulli_mul_unit 1
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) _)).norm
    have h1 := (abs_integral_le_integral_abs hk_le).trans
      (integral_mono_on hk_le hint.norm (hb1.mul_const M₁) fun x hx ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₁ x (hsub hx)) (abs_nonneg _))
    rw [intervalIntegral.integral_mul_const, integral_abs_periodicBernoulli_one k] at h1
    linarith
  have htoNat : (((b - a).toNat : ℕ) : ℝ) = (b : ℝ) - a := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  calc
    |∑ k ∈ Finset.Ico a b, ∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' x|
      ≤ ∑ k ∈ Finset.Ico a b, |∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ico a b, (M₁ / 4) := Finset.sum_le_sum hunit_le
    _ = ((b : ℝ) - a) / 4 * M₁ := by
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, htoNat]; ring

/-- **First-order trapezoidal Euler–Maclaurin error bound** for `ContDiff ℝ 1 f`. -/
theorem abs_trapezoidal_sub_integral_le {f : ℝ → ℝ} {a b : ℤ} {M₁ : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hM₁ : ∀ x ∈ Icc (a : ℝ) (b : ℝ), |deriv f x| ≤ M₁) :
    |((∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2) - ∫ x in (a : ℝ)..(b : ℝ), f x| ≤
      ((b : ℝ) - a) / 4 * M₁ :=
  abs_trapezoidal_sub_integral_le_of_hasDerivAt hab
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (hf.continuous_deriv le_rfl).continuousOn hM₁

/-- **Second-order trapezoidal Euler–Maclaurin error bound** (derivative-chain form): under
$|f''(x)| \le M_2$ on $[a, b]$ ($a, b \in \mathbb{Z}$, $a \le b$), the second-order error is at
most $\frac{b - a}{12} M_2$. -/
theorem abs_trapezoidal_sub_integral_sub_deriv_le_of_hasDerivAt {f f' f'' : ℝ → ℝ} {a b : ℤ}
    {M₂ : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Icc (a : ℝ) (b : ℝ)))
    (hM₂ : ∀ x ∈ Icc (a : ℝ) (b : ℝ), |f'' x| ≤ M₂) :
    |((∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2) - (∫ x in (a : ℝ)..(b : ℝ), f x) -
        (f' b - f' a) / 12| ≤ ((b : ℝ) - a) / 12 * M₂ := by
  have hab_r : (a : ℝ) ≤ b := by exact_mod_cast hab
  have heq : ((∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2) - (∫ x in (a : ℝ)..(b : ℝ), f x) -
      (f' b - f' a) / 12 =
      -((1 / 2) * ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 2 x * f'' x) := by
    linarith [trapezoidal_euler_maclaurin_second_order_derivChain hab hf hf' hf'']
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  rcases hab.eq_or_lt with rfl | _
  · simp
  have h1 := (abs_integral_le_integral_abs hab_r).trans
    (integral_mono_on hab_r (intervalIntegrable_periodicBernoulli_mul 2 hab hf'').norm
      intervalIntegrable_const fun x hx ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_periodicBernoulli_two_le x) (hM₂ x hx) (abs_nonneg _) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith

/-- **Second-order trapezoidal Euler–Maclaurin error bound** for `ContDiff ℝ 2 f`. -/
theorem abs_trapezoidal_sub_integral_sub_deriv_le {f : ℝ → ℝ} {a b : ℤ} {M₂ : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) (hM₂ : ∀ x ∈ Icc (a : ℝ) (b : ℝ), |iteratedDeriv 2 f x| ≤ M₂) :
    |((∑ n ∈ Finset.Ioc a b, f n) - (f b - f a) / 2) - (∫ x in (a : ℝ)..(b : ℝ), f x) -
        (deriv f b - deriv f a) / 12| ≤ ((b : ℝ) - a) / 12 * M₂ := by
  have h1 : ∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := fun x ↦ by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (m := 2) (r := 1)
      (by decide) hf x
  exact abs_trapezoidal_sub_integral_sub_deriv_le_of_hasDerivAt hab
    (fun x _ ↦ (hf.differentiable (by decide) x).hasDerivAt) (fun x _ ↦ h1 x)
    (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn hM₂

/-- **General order-$m$ Euler–Maclaurin remainder bound** (derivative-chain form) on $[a, b]$
($a, b \in \mathbb{Z}$, $a \le b$, $m \ge 1$). -/
theorem abs_euler_maclaurin_remainder_derivChain_le {D : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {a b : ℤ} {Mm : ℝ} (hab : a ≤ b)
    (hderiv : ∀ r < m, ∀ x ∈ Icc (a : ℝ) (b : ℝ), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D m) (Icc (a : ℝ) (b : ℝ)))
    (hMm : ∀ x ∈ Icc (a : ℝ) (b : ℝ), |D m x| ≤ Mm) :
    |(∑ n ∈ Finset.Ioc a b, D 0 n) - (∫ x in (a : ℝ)..(b : ℝ), D 0 x) - (D 0 b - D 0 a) / 2 -
        (∑ r ∈ Finset.Icc 2 m,
          ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
            (D (r - 1) b - D (r - 1) a))| ≤
      ((b : ℝ) - a) * (bernoulliPolyBound m / (m.factorial : ℝ)) * Mm := by
  have hab_r : (a : ℝ) ≤ b := by exact_mod_cast hab
  have heq : (∑ n ∈ Finset.Ioc a b, D 0 n) - (∫ x in (a : ℝ)..(b : ℝ), D 0 x) -
      (D 0 b - D 0 a) / 2 -
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (D (r - 1) b - D (r - 1) a)) =
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli m x * D m x := by
    linarith [sum_Ioc_euler_maclaurin_derivChain hm hab hderiv hcont]
  rw [heq, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)]
  rcases hab.eq_or_lt with rfl | _
  · simp
  have h1 := (abs_integral_le_integral_abs hab_r).trans
    (integral_mono_on hab_r (intervalIntegrable_periodicBernoulli_mul m hab hcont).norm
      intervalIntegrable_const fun x hx ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_periodicBernoulli_le_bernoulliPolyBound m x) (hMm x hx)
          (abs_nonneg _) (bernoulliPolyBound_nonneg m))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  calc
    (1 / (m.factorial : ℝ)) * |∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli m x * D m x|
      ≤ (1 / (m.factorial : ℝ)) * (((b : ℝ) - a) * (bernoulliPolyBound m * Mm)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((b : ℝ) - a) * (bernoulliPolyBound m / (m.factorial : ℝ)) * Mm := by ring

/-- **General order-$m$ Euler–Maclaurin remainder bound** on $[a, b]$ ($a, b \in \mathbb{Z}$,
$a \le b$, $m \ge 1$) for `ContDiff ℝ m f`. -/
theorem abs_euler_maclaurin_remainder_iteratedDeriv_le {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {a b : ℤ} {Mm : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ m f)
    (hMm : ∀ x ∈ Icc (a : ℝ) (b : ℝ), |iteratedDeriv m f x| ≤ Mm) :
    |(∑ n ∈ Finset.Ioc a b, f n) - (∫ x in (a : ℝ)..(b : ℝ), f x) - (f b - f a) / 2 -
        (∑ r ∈ Finset.Icc 2 m,
          ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
            (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a))| ≤
      ((b : ℝ) - a) * (bernoulliPolyBound m / (m.factorial : ℝ)) * Mm := by
  simpa only [iteratedDeriv_zero] using
    abs_euler_maclaurin_remainder_derivChain_le (D := fun r ↦ iteratedDeriv r f) hm hab
      (fun r hr x _ ↦ hasDerivAt_iteratedDeriv_of_lt hr hf x)
      (hf.continuous_iteratedDeriv m le_rfl).continuousOn hMm

private lemma deriv_sub_periodicBernoulli_one_mul_eq {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    deriv (fun y ↦ (y - a + periodicBernoulli 1 a) * f y) x =
      (f x + partialSumIoc (fun _ : ℤ ↦ (1 : ℝ)) a x * deriv f x) +
        periodicBernoulli 1 x * deriv f x := by
  have hf_d := ((hf x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)
  have hp : HasDerivAt (fun y : ℝ ↦ y - a + periodicBernoulli 1 a) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const a).add_const (periodicBernoulli 1 a)
  have hG : HasDerivAt (fun y ↦ (y - a + periodicBernoulli 1 a) * f y)
      (1 * f x + (x - a + periodicBernoulli 1 a) * deriv f x) x := hp.mul hf_d.hasDerivAt
  rw [hG.deriv, partialSumIoc_const_one hx.1.le, periodicBernoulli_one_eq,
    periodicBernoulli_one_eq, Int.fract, Int.fract]; ring

private lemma intervalIntegrable_periodicBernoulli_one_mul_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (fun x ↦ periodicBernoulli 1 x * deriv f x) volume a b := by
  have hG : ContDiffOn ℝ 1 (fun x ↦ (x - a + periodicBernoulli 1 a) * f x) (Icc a b) :=
    ((contDiffOn_id.sub contDiffOn_const).add contDiffOn_const).mul hf
  apply ((intervalIntegrable_deriv_of_contDiffOn_Icc hab hG).sub
    ((hf.continuousOn.intervalIntegrable_of_Icc hab).add
      (intervalIntegrable_partialSumIoc_mul (fun _ : ℤ ↦ (1 : ℝ)) hab
        (intervalIntegrable_deriv_of_contDiffOn_Icc hab hf)))).congr_ae
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  rw [deriv_sub_periodicBernoulli_one_mul_eq hf hx]; ring

/-- **First-order Euler–Maclaurin formula on arbitrary real intervals $(a, b]$** ($a \le b$): for
$f \in C^1([a, b])$,
$\sum_{\lfloor a \rfloor < n \le \lfloor b \rfloor} f(n) =
\int_a^b f(x)\,dx - \tilde{B}_1(b) f(b) + \tilde{B}_1(a) f(a) +
\int_a^b \tilde{B}_1(x) f'(x)\,dx$. -/
theorem sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n =
      (∫ x in a..b, f x) - periodicBernoulli 1 b * f b + periodicBernoulli 1 a * f a +
      ∫ x in a..b, periodicBernoulli 1 x * deriv f x := by
  have habel := sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral (fun _ : ℤ ↦ (1 : ℝ)) hab hf
  simp only [one_mul, partialSumIoc_const_one hab] at habel
  let G : ℝ → ℝ := fun x ↦ (x - a + periodicBernoulli 1 a) * f x
  have hG : ContDiffOn ℝ 1 G (Icc a b) :=
    ((contDiffOn_id.sub contDiffOn_const).add contDiffOn_const).mul hf
  have hftc : ∫ x in a..b, deriv G x =
      (b - a + periodicBernoulli 1 a) * f b - periodicBernoulli 1 a * f a := by
    rw [integral_deriv_of_contDiffOn_Icc hG hab]; dsimp only [G]; ring
  have hint_f : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hab
  have hint_fl := intervalIntegrable_partialSumIoc_mul (fun _ : ℤ ↦ (1 : ℝ)) hab
    (intervalIntegrable_deriv_of_contDiffOn_Icc hab hf)
  rw [integral_congr_Ioo_of_le hab (fun x hx ↦ deriv_sub_periodicBernoulli_one_mul_eq hf hx),
    integral_add (hint_f.add hint_fl) (intervalIntegrable_periodicBernoulli_one_mul_deriv hab hf),
    integral_add hint_f hint_fl] at hftc
  have hfl : (⌊b⌋ : ℝ) - ⌊a⌋ = (b - a) - (periodicBernoulli 1 b - periodicBernoulli 1 a) := by
    rw [periodicBernoulli_one_eq, periodicBernoulli_one_eq, Int.fract, Int.fract]; ring
  rw [habel, hfl]; linarith

private lemma abs_integral_periodicBernoulli_one_mul_deriv_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    |∫ x in a..b, periodicBernoulli 1 x * deriv f x| ≤ (1 / 2) * ∫ x in a..b, |deriv f x| := by
  rw [← intervalIntegral.integral_const_mul]
  exact (abs_integral_le_integral_abs hab).trans
    (integral_mono_on hab (intervalIntegrable_periodicBernoulli_one_mul_deriv hab hf).norm
      ((intervalIntegrable_deriv_of_contDiffOn_Icc hab hf).norm.const_mul (1 / 2)) fun x _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_periodicBernoulli_one_le x) (abs_nonneg _))

private lemma abs_sum_Ioc_floor_sub_integral_le_add_abs_integral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n) - ∫ x in a..b, f x| ≤
      (1 / 2) * (|f b| + |f a|) + |∫ x in a..b, periodicBernoulli 1 x * deriv f x| := by
  have hb (x : ℝ) : |periodicBernoulli 1 x * f x| ≤ (1 / 2) * |f x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_periodicBernoulli_one_le x) (abs_nonneg (f x))
  have hdiff : (∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n) - (∫ x in a..b, f x) =
      (periodicBernoulli 1 a * f a - periodicBernoulli 1 b * f b) +
      ∫ x in a..b, periodicBernoulli 1 x * deriv f x := by
    linarith [sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral hab hf]
  rw [hdiff]
  linarith [hb b, hb a, abs_sub (periodicBernoulli 1 a * f a) (periodicBernoulli 1 b * f b),
    abs_add_le (periodicBernoulli 1 a * f a - periodicBernoulli 1 b * f b)
      (∫ x in a..b, periodicBernoulli 1 x * deriv f x)]

/-- **Monotone Euler–Maclaurin remainder bound on real intervals $(a, b]$** ($a \le b$): if
$f \in C^1([a, b])$ is monotone nondecreasing on $[a, b]$, then
$\bigl|\sum_{\lfloor a \rfloor < n \le \lfloor b \rfloor} f(n) - \int_a^b f(x)\,dx\bigr| \le
|f(b)| + |f(a)|$. -/
theorem abs_sum_Ioc_floor_sub_integral_le_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hmono : MonotoneOn f (Icc a b)) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n) - ∫ x in a..b, f x| ≤ |f b| + |f a| := by
  have hint_abs : ∫ x in a..b, |deriv f x| = |f b - f a| := by
    rw [integral_congr_Ioo_of_le hab fun x hx ↦ abs_of_nonneg
      (derivWithin_of_mem_nhds (f := f) (s := Icc a b) (x := x) (Icc_mem_nhds hx.1 hx.2) ▸
        hmono.derivWithin_nonneg), integral_deriv_of_contDiffOn_Icc hf hab,
      abs_of_nonneg (sub_nonneg.mpr (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))]
  linarith [abs_sum_Ioc_floor_sub_integral_le_add_abs_integral hab hf,
    hint_abs ▸ abs_integral_periodicBernoulli_one_mul_deriv_le hab hf, abs_sub (f b) (f a)]

/-- **Antitone Euler–Maclaurin remainder bound on real intervals $(a, b]$** ($a \le b$): if
$f \in C^1([a, b])$ is monotone nonincreasing on $[a, b]$, then
$\bigl|\sum_{\lfloor a \rfloor < n \le \lfloor b \rfloor} f(n) - \int_a^b f(x)\,dx\bigr| \le
|f(b)| + |f(a)|$. -/
theorem abs_sum_Ioc_floor_sub_integral_le_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hanti : AntitoneOn f (Icc a b)) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n) - ∫ x in a..b, f x| ≤ |f b| + |f a| := by
  have hint_abs : ∫ x in a..b, |deriv f x| = |f b - f a| := by
    rw [integral_congr_Ioo_of_le hab fun x hx ↦ abs_of_nonpos
      (derivWithin_of_mem_nhds (f := f) (s := Icc a b) (x := x) (Icc_mem_nhds hx.1 hx.2) ▸
        hanti.derivWithin_nonpos), intervalIntegral.integral_neg,
      integral_deriv_of_contDiffOn_Icc hf hab,
      abs_of_nonpos (sub_nonpos.mpr (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))]
  linarith [abs_sum_Ioc_floor_sub_integral_le_add_abs_integral hab hf,
    hint_abs ▸ abs_integral_periodicBernoulli_one_mul_deriv_le hab hf, abs_sub (f b) (f a)]

end Asymptotics
