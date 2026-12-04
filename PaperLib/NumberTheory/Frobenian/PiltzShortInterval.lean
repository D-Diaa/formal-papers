module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Piltz Divisor-Sum Asymptotics and Short-Interval Majorants

This module establishes the polynomial Piltz divisor-sum asymptotic with power-saving remainder for
the generalized integer-order divisor function `ArithmeticFunction.divisorPow (M : ℝ)` ($M \ge 1$)
and deduces the short-interval upper bound over $(x e^{-u}, x]$.

* **Tail integrals for power-logarithmic kernels**: integrability on $(1, \infty)$ and uniform
  scaling bound $\int_u^\infty (1 + \log t)^r t^\alpha\,\mathrm{d}t \le I_{\alpha, r} u^{\alpha + 1}
  (1 + \log u)^r$ for $\alpha < -1$ and $u \ge 1$ via the change of variables $t = u v$.
* **Generalized Euler constants and power-weighted harmonic log sums**: first-order Euler–Maclaurin
  asymptotic for $\sum_{1 \le a \le u} (\log a)^r / a$ and comparison bound for
  $\sum_{1 \le a \le u} (\log a)^r / a^\theta$ ($0 \le \theta < 1$).
* **Dirichlet hyperbola identity**: exact inclusion–exclusion identity over $\{a \le \sqrt{y}\}$ and
  $\{b \le \sqrt{y}\}$ for `∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (f * g) n`.
* **Polynomial Piltz asymptotic and short-interval majorant**: induction on $M \ge 1$ combining
  Dirichlet's hyperbola identity with continuous-integral Abel summation to obtain a polynomial $P$
  of degree $\le M - 1$ with remainder $O(y^{1 - 2^{-M}} (\log y)^M)$, followed by Mean Value
  Theorem differencing over $(x e^{-u}, x]$.

## Main declarations

* `Real.exists_eulerConst_sum_Icc_log_pow_div_sub_le`
* `Real.exists_sum_Icc_log_pow_div_rpow_le`
* `ArithmeticFunction.sum_Icc_mul_hyperbola`
* `ArithmeticFunction.abs_sum_Icc_divisorPow_one_sub_le`
* `ArithmeticFunction.sum_Icc_divisorPow_two_pos`
* `ArithmeticFunction.sum_Ioc_divisorPow_two_pos_witness`
* `ArithmeticFunction.exists_polynomial_sum_Icc_divisorPow_natCast_sub_le`
* `ArithmeticFunction.exists_sum_Ioc_divisorPow_natCast_le`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.zeta BigOperators

/-! ### 1. Tail Integrals and Generalized Euler–Maclaurin Harmonic Sums -/

namespace Real

private lemma integrableOn_Ioi_one_add_log_pow_mul_rpow {α : ℝ} (hα : α < -1) (r : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (1 + Real.log t) ^ r * t ^ α) (Set.Ioi 1) := by
  let ε : ℝ := (-1 - α) / (2 * ((r : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hrε : (r : ℝ) * ε + α < -1 := by
    have h1 : (r : ℝ) / ((r : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h2 : (r : ℝ) * ε < (-1 - α) / 2 := by
      rw [show (r : ℝ) * ε = ((-1 - α) / 2) * ((r : ℝ) / ((r : ℝ) + 1)) by
        dsimp only [ε]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring]
      exact mul_lt_of_lt_one_right (by linarith) h1
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + Real.log t) ^ r * t ^ α) (Set.Ioi 1) :=
    ((continuousOn_const.add (Real.continuousOn_log.mono fun t ht ↦
      (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne')).pow r).mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne')
  refine ((integrableOn_Ioi_rpow_of_lt hrε zero_lt_one).const_mul ((1 + ε⁻¹) ^ r)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := Set.mem_Ioi.mp ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog_le : Real.log t ≤ ε⁻¹ * t ^ ε := by
    simpa [div_eq_inv_mul] using Real.log_le_rpow_div ht0.le hε
  have h1t : 1 + Real.log t ≤ (1 + ε⁻¹) * t ^ ε := by
    rw [add_mul, one_mul]; linarith [Real.one_le_rpow ht1.le hε.le]
  have hpow : (1 + Real.log t) ^ r ≤ (1 + ε⁻¹) ^ r * t ^ ((r : ℝ) * ε) :=
    (pow_le_pow_left₀ (by linarith [Real.log_nonneg ht1.le]) h1t r).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast (t ^ ε) r, ← Real.rpow_mul ht0.le, mul_comm ε (r : ℝ)])
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg ht1.le]) r)
    (Real.rpow_nonneg ht0.le α))]
  exact (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht0.le α)).trans_eq
    (by rw [mul_assoc, ← Real.rpow_add ht0])

private lemma integral_Ioi_one_add_log_pow_mul_rpow_le {α : ℝ} (hα : α < -1) (r : ℕ)
    {u : ℝ} (hu : 1 ≤ u) :
    ∫ t in Set.Ioi u, (1 + Real.log t) ^ r * t ^ α ≤
      (∫ v in Set.Ioi (1 : ℝ), (1 + Real.log v) ^ r * v ^ α) *
        u ^ (α + 1) * (1 + Real.log u) ^ r := by
  let g : ℝ → ℝ := fun t ↦ (1 + Real.log t) ^ r * t ^ α
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hg1 : IntegrableOn g (Set.Ioi 1) := integrableOn_Ioi_one_add_log_pow_mul_rpow hα r
  have hg_comp_int : IntegrableOn (fun v : ℝ ↦ g (u * v)) (Set.Ioi 1) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 1 hu0).mpr
      (by simpa [mul_one] using hg1.mono_set (Set.Ioi_subset_Ioi hu))
  have hsub : ∫ t in Set.Ioi u, g t = u * ∫ v in Set.Ioi (1 : ℝ), g (u * v) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi g 1 hu0
    rw [mul_one, smul_eq_mul] at h
    simpa [mul_inv_cancel_left₀ hu0.ne'] using (congrArg (u * ·) h).symm
  have hpt : ∀ v ∈ Set.Ioi (1 : ℝ), g (u * v) ≤ (u ^ α * (1 + Real.log u) ^ r) * g v := by
    intro v hv
    have hv0 : 0 < v := zero_lt_one.trans (Set.mem_Ioi.mp hv)
    have hlog_eq : Real.log (u * v) = Real.log u + Real.log v := Real.log_mul hu0.ne' hv0.ne'
    have hlog_u : 0 ≤ Real.log u := Real.log_nonneg hu
    have hlog_v : 0 ≤ Real.log v := Real.log_nonneg (Set.mem_Ioi.mp hv).le
    have h0 : 0 ≤ 1 + Real.log (u * v) := by rw [hlog_eq]; linarith
    have h1 : 1 + Real.log (u * v) ≤ (1 + Real.log u) * (1 + Real.log v) := by
      rw [hlog_eq]; nlinarith
    have hpow : (1 + Real.log (u * v)) ^ r ≤ (1 + Real.log u) ^ r * (1 + Real.log v) ^ r :=
      (pow_le_pow_left₀ h0 h1 r).trans_eq (mul_pow _ _ _)
    dsimp only [g]; rw [Real.mul_rpow hu0.le hv0.le]
    exact (mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (Real.rpow_nonneg hu0.le α) (Real.rpow_nonneg hv0.le α))).trans_eq (by ring)
  have hmono : ∫ v in Set.Ioi (1 : ℝ), g (u * v) ≤
      (u ^ α * (1 + Real.log u) ^ r) * ∫ v in Set.Ioi (1 : ℝ), g v := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_mono_on hg_comp_int (hg1.const_mul _) measurableSet_Ioi hpt
  rw [hsub]
  have hurpow : u * u ^ α = u ^ (α + 1) := by
    nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu0, add_comm 1 α]
  exact (mul_le_mul_of_nonneg_left hmono hu0.le).trans_eq
    (by dsimp only [g]; rw [← hurpow]; ring)

private lemma sum_Ioc_nat_eq_sum_Ioc_int_of (f : ℕ → ℝ) (c : ℤ → ℝ)
    (hfc : ∀ a : ℕ, 1 ≤ a → f a = c a) {u : ℝ} (hu : 1 ≤ u) :
    ∑ a ∈ Finset.Ioc 1 ⌊u⌋₊, f a = ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋ ⌊u⌋, c n := by
  have hu0 : 0 ≤ u := by linarith
  refine Finset.sum_bij (fun a _ ↦ (a : ℤ)) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Int.natCast_inj.mp h)
    (fun n hn ↦ ?_) (fun a ha ↦ hfc a (Finset.mem_Ioc.mp ha).1.le)
  · rw [Finset.mem_Ioc] at ha ⊢; rw [Int.floor_one]
    exact ⟨by exact_mod_cast ha.1,
      Int.le_floor.mpr (by exact_mod_cast (Nat.le_floor_iff hu0).mp ha.2)⟩
  · rw [Finset.mem_Ioc, Int.floor_one] at hn
    refine ⟨n.toNat, Finset.mem_Ioc.mpr ⟨by omega, (Nat.le_floor_iff hu0).mpr ?_⟩,
      Int.toNat_of_nonneg (by omega)⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast]; exact (Int.cast_le.mpr hn.2).trans (Int.floor_le u)

private lemma integral_log_pow_div_eq (r : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∫ x in (1 : ℝ)..u, (Real.log x) ^ r / x = (Real.log u) ^ (r + 1) / ((r : ℝ) + 1) := by
  have hpos : ∀ x ∈ Set.uIcc 1 u, (0 : ℝ) < x := fun x hx ↦ by
    rw [Set.uIcc_of_le hu] at hx; exact zero_lt_one.trans_le hx.1
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ r / t) (Set.uIcc 1 u) :=
    ((Real.continuousOn_log.mono fun t ht ↦ (hpos t ht).ne').pow r).div continuousOn_id
      fun t ht ↦ (hpos t ht).ne'
  have hderiv : ∀ x ∈ Set.uIcc 1 u,
      HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ (r + 1) / ((r : ℝ) + 1)) ((Real.log x) ^ r / x) x := by
    intro x hx; have hx0 := hpos x hx
    refine (((Real.hasDerivAt_log hx0.ne').pow (r + 1)).div_const ((r : ℝ) + 1)).congr_deriv ?_
    have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hr0, hx0.ne']
  simpa [Real.log_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- **Generalized Euler–Maclaurin asymptotic for `(Real.log a) ^ r / a`**: for every $r \in
\mathbb{N}$, there exist $\gamma_r \in \mathbb{R}$ and $C > 0$ such that for all $u \ge 1$,
$\left|\sum_{1 \le a \le u} \frac{(\log a)^r}{a} -
\left(\frac{(\log u)^{r + 1}}{r + 1} + \gamma_r\right)\right| \le C \frac{(1 + \log u)^r}{u}$. -/
theorem exists_eulerConst_sum_Icc_log_pow_div_sub_le (r : ℕ) :
    ∃ γ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      |(∑ a ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log a) ^ r / (a : ℝ)) -
        ((Real.log u) ^ (r + 1) / ((r : ℝ) + 1) + γ)| ≤
          C * (1 + Real.log u) ^ r / u := by
  let f : ℝ → ℝ := fun t ↦ (Real.log t) ^ r / t
  let f' : ℝ → ℝ := fun t ↦ ((r : ℝ) * (Real.log t) ^ (r - 1) - (Real.log t) ^ r) / t ^ 2
  have hf_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := fun t ht ↦ by
    rcases r with _ | k
    · exact ((hasDerivAt_inv ht.ne').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [f])).congr_deriv
        (by dsimp only [f']; simp [neg_div])
    · refine (((Real.hasDerivAt_log ht.ne').fun_pow (k + 1)).fun_div
        (hasDerivAt_id t) ht.ne').congr_deriv ?_
      dsimp only [f']; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq]
      field_simp [ht.ne']
  have hf_contDiff : ∀ u : ℝ, 1 ≤ u → ContDiffOn ℝ 1 f (Set.Icc 1 u) := fun u _ ↦
    ((Real.contDiffOn_log.mono fun t (ht : t ∈ Set.Icc 1 u) ↦
      (zero_lt_one.trans_le ht.1).ne').pow r).div
      contDiffOn_id fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hf'_bound : ∀ t : ℝ, 1 ≤ t → |f' t| ≤ ((r : ℝ) + 1) * (1 + Real.log t) ^ r * t ^ (-2 : ℝ) :=
    fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
    have hnum : |(r : ℝ) * (Real.log t) ^ (r - 1) - (Real.log t) ^ r| ≤
        ((r : ℝ) + 1) * (1 + Real.log t) ^ r := by
      have h1 : (Real.log t) ^ (r - 1) ≤ (1 + Real.log t) ^ r :=
        (pow_le_pow_left₀ hlog_nn (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.sub_le r 1))
      have h2 : (Real.log t) ^ r ≤ (1 + Real.log t) ^ r := pow_le_pow_left₀ hlog_nn (by linarith) r
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hlog_nn _)),
          abs_of_nonneg (pow_nonneg hlog_nn _)]; nlinarith)
    dsimp only [f']
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht0), div_eq_mul_inv,
      show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [Real.rpow_neg ht0.le, Real.rpow_two]]
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg ht0.le (-2))
  let tail : ℝ → ℝ := fun t ↦ Asymptotics.periodicBernoulli 1 t * deriv f t
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (1 + Real.log t) ^ r * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_one_add_log_pow_mul_rpow (by norm_num) r
  have htail_pt : ∀ t : ℝ, 1 < t →
      |tail t| ≤ (((r : ℝ) + 1) / 2) * ((1 + Real.log t) ^ r * t ^ (-2 : ℝ)) := fun t ht1 ↦ by
    dsimp only [tail]; rw [abs_mul, (hf_hasDeriv t (zero_lt_one.trans ht1)).deriv]
    exact (mul_le_mul (Asymptotics.abs_periodicBernoulli_one_le t) (hf'_bound t ht1.le)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htail_int : IntegrableOn tail (Set.Ioi 1) := by
    have hlog : ContinuousOn Real.log (Set.Ioi 1) :=
      Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne'
    have hf'_cont : ContinuousOn f' (Set.Ioi 1) :=
      ((continuousOn_const.mul (hlog.pow (r - 1))).sub (hlog.pow r)).div
        (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne'
    refine (hdom_int.const_mul (((r : ℝ) + 1) / 2)).mono'
      (((Asymptotics.measurable_periodicBernoulli 1).aestronglyMeasurable.restrict).mul
        ((hf'_cont.congr fun t ht ↦ (hf_hasDeriv t (zero_lt_one.trans (Set.mem_Ioi.mp ht))).deriv)
          |>.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact htail_pt t (Set.mem_Ioi.mp ht)
  let I : ℝ := ∫ v in Set.Ioi (1 : ℝ), (1 + Real.log v) ^ r * v ^ (-2 : ℝ)
  have hI_nn : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv ↦
    mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg (Set.mem_Ioi.mp hv).le]) r)
      (Real.rpow_nonneg (zero_lt_one.trans (Set.mem_Ioi.mp hv)).le _)
  let γ : ℝ := f 1 + Asymptotics.periodicBernoulli 1 1 * f 1 + ∫ t in Set.Ioi (1 : ℝ), tail t
  let C : ℝ := 1 / 2 + ((r : ℝ) + 1) / 2 * I
  refine ⟨γ, C, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hsum_split : ∑ a ∈ Finset.Icc 1 ⌊u⌋₊, f a = f 1 + ∑ a ∈ Finset.Ioc 1 ⌊u⌋₊, f a := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.le_floor (by exact_mod_cast hu)), Finset.sum_cons,
      Nat.cast_one, ← Finset.Icc_add_one_left_eq_Ioc 1 ⌊u⌋₊, Finset.Icc_add_one_left_eq_Ioc]
  have hEM := Asymptotics.sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral
    hu (hf_contDiff u hu)
  have htail_split : ∫ t in Set.Ioi (1 : ℝ), tail t =
      (∫ t in (1 : ℝ)..u, tail t) + ∫ t in Set.Ioi u, tail t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu, MeasureTheory.setIntegral_union
        (Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ absurd h1.2 (not_le.mpr h2)) measurableSet_Ioi
        (htail_int.mono_set Set.Ioc_subset_Ioi_self) (htail_int.mono_set (Set.Ioi_subset_Ioi hu)),
      intervalIntegral.integral_of_le hu]
  have hdiff : (∑ a ∈ Finset.Icc 1 ⌊u⌋₊, f a) - ((Real.log u) ^ (r + 1) / ((r : ℝ) + 1) + γ) =
      -(Asymptotics.periodicBernoulli 1 u * f u) - ∫ t in Set.Ioi u, tail t := by
    dsimp only [γ]
    rw [hsum_split, sum_Ioc_nat_eq_sum_Ioc_int_of (fun a ↦ f a) (fun n ↦ f n)
      (fun _ _ ↦ rfl) hu, hEM, integral_log_pow_div_eq r hu, htail_split]; ring
  have hbd1 : |-(Asymptotics.periodicBernoulli 1 u * f u)| ≤
      (1 / 2) * (1 + Real.log u) ^ r / u := by
    have hfu : |f u| ≤ (1 + Real.log u) ^ r / u := by
      dsimp only [f]
      rw [abs_div, abs_of_pos hu0, abs_of_nonneg (pow_nonneg (Real.log_nonneg hu) r)]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg hu) (by linarith) r) hu0.le
    rw [abs_neg, abs_mul]
    exact (mul_le_mul (Asymptotics.abs_periodicBernoulli_one_le u) hfu
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbd2 : |∫ t in Set.Ioi u, tail t| ≤
      (((r : ℝ) + 1) / 2 * I) * (1 + Real.log u) ^ r / u := by
    have hmono := MeasureTheory.setIntegral_mono_on
      (htail_int.mono_set (Set.Ioi_subset_Ioi hu)).norm
      ((hdom_int.mono_set (Set.Ioi_subset_Ioi hu)).const_mul (((r : ℝ) + 1) / 2))
      measurableSet_Ioi fun t ht ↦ htail_pt t (hu.trans_lt (Set.mem_Ioi.mp ht))
    have htail_le := integral_Ioi_one_add_log_pow_mul_rpow_le (by norm_num : (-2 : ℝ) < -1) r hu
    rw [MeasureTheory.integral_const_mul] at hmono
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at htail_le
    rw [← Real.norm_eq_abs]
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans hmono).trans
      ((mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring))
  rw [hdiff]
  exact (abs_sub _ _).trans ((add_le_add hbd1 hbd2).trans_eq (by dsimp only [C]; ring))

/-- **Power-weighted harmonic logarithmic sum bound**: for every $\theta \in [0, 1)$ and
$r \in \mathbb{N}$, there exists $C > 0$ such that for all $u \ge 1$,
$\sum_{1 \le a \le u} \frac{(\log a)^r}{a^\theta} \le C\, u^{1 - \theta} (1 + \log u)^r$. -/
theorem exists_sum_Icc_log_pow_div_rpow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      ∑ a ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log a) ^ r / (a : ℝ) ^ θ ≤
        C * u ^ (1 - θ) * (1 + Real.log u) ^ r := by
  let C : ℝ := 3 + 1 / (1 - θ)
  have hθ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  let N : ℕ := ⌊u⌋₊
  have h1N : 1 ≤ N := Nat.le_floor (by exact_mod_cast hu)
  have hNu : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hsum1 : ∑ a ∈ Finset.Icc 1 N, (Real.log a) ^ r / (a : ℝ) ^ θ ≤
      (1 + Real.log u) ^ r * ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-θ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
    have ha_pos : (0 : ℝ) < a := by linarith
    have hpow_le : (Real.log a) ^ r ≤ (1 + Real.log u) ^ r :=
      pow_le_pow_left₀ (Real.log_nonneg ha1)
        ((Real.log_le_log ha_pos ((by exact_mod_cast ha.2 : (a : ℝ) ≤ N).trans hNu)).trans
          (by linarith)) r
    rw [div_eq_mul_inv, ← Real.rpow_neg ha_pos.le]
    exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ha_pos.le (-θ))
  have hsplit : ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-θ) =
      1 + ∑ a ∈ Finset.Ioc 1 N, (a : ℝ) ^ (-θ) := by
    rw [Finset.Icc_eq_cons_Ioc h1N, Finset.sum_cons, Nat.cast_one, Real.one_rpow,
      ← Finset.Icc_add_one_left_eq_Ioc 1 N, Finset.Icc_add_one_left_eq_Ioc]
  have hem := Asymptotics.abs_sum_Ioc_floor_sub_integral_le_of_antitoneOn
    (f := fun t : ℝ ↦ t ^ (-θ)) hu
    (contDiffOn_id.rpow_const_of_ne fun t ht ↦ (zero_lt_one.trans_le ht.1).ne')
    (fun x hx y hy hxy ↦ Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy
      (neg_nonpos.mpr hθ0))
  have hcast : ∑ a ∈ Finset.Ioc 1 N, (a : ℝ) ^ (-θ) =
      ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋ ⌊u⌋, (n : ℝ) ^ (-θ) :=
    sum_Ioc_nat_eq_sum_Ioc_int_of (fun a ↦ (a : ℝ) ^ (-θ)) (fun n : ℤ ↦ (n : ℝ) ^ (-θ))
      (fun a _ ↦ by simp) hu
  have hint_eval : ∫ t in (1 : ℝ)..u, t ^ (-θ) ≤ u ^ (1 - θ) / (1 - θ) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 u := by rw [Set.uIcc_of_le hu]; intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow, show -θ + 1 = 1 - θ by ring]
    exact div_le_div_of_nonneg_right (by linarith) hθ_pos.le
  have hubd : |u ^ (-θ)| + |(1 : ℝ) ^ (-θ)| ≤ 2 := by
    rw [Real.one_rpow, abs_one, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.mpr hθ0)]
  have hsum_rpow : ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-θ) ≤ C * u ^ (1 - θ) := by
    have hIoc_le : ∑ a ∈ Finset.Ioc 1 N, (a : ℝ) ^ (-θ) ≤ u ^ (1 - θ) / (1 - θ) + 2 := by
      linarith [(abs_sub_le_iff.mp (hcast ▸ hem)).1, hint_eval, hubd]
    have h1u : 1 ≤ u ^ (1 - θ) := Real.one_le_rpow hu hθ_pos.le
    rw [hsplit]; dsimp only [C]
    linarith [show (3 + 1 / (1 - θ)) * u ^ (1 - θ) = 3 * u ^ (1 - θ) + u ^ (1 - θ) / (1 - θ) by
      ring]
  exact hsum1.trans ((mul_le_mul_of_nonneg_left hsum_rpow
    (pow_nonneg (by linarith [Real.log_nonneg hu]) r)).trans_eq (by ring))

end Real

/-! ### 2. Dirichlet's Hyperbola Identity and Concrete Base Cases -/

namespace ArithmeticFunction

/-- **Dirichlet hyperbola identity**: for any commutative ring $R$, arithmetic functions
$f, g : \mathrm{ArithmeticFunction}\ R$, and real $y \ge 0$,
$\sum_{1 \le n \le y} (f * g)(n) = \sum_{1 \le a \le \sqrt{y}} f(a) \sum_{1 \le b \le y / a} g(b)
+ \sum_{1 \le b \le \sqrt{y}} g(b) \sum_{1 \le a \le y / b} f(a)
- \left(\sum_{1 \le a \le \sqrt{y}} f(a)\right)\left(\sum_{1 \le b \le \sqrt{y}} g(b)\right)$. -/
theorem sum_Icc_mul_hyperbola {R : Type*} [CommRing R] (f g : ArithmeticFunction R)
    {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (f * g) n =
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, f a * ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, g b) +
      (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, g b * ∑ a ∈ Finset.Icc 1 ⌊y / b⌋₊, f a) -
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, f a) *
        (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, g b) := by
  let N : ℕ := ⌊y⌋₊
  let U : ℕ := ⌊Real.sqrt y⌋₊
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 * p.2 ≤ N)
  have hmemS : ∀ p : ℕ × ℕ, p ∈ S ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ N := fun p ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hm⟩ ↦ ⟨h1, h2, hm⟩, fun ⟨h1, h2, hm⟩ ↦
      ⟨⟨⟨h1, (Nat.le_mul_of_pos_right _ h2).trans hm⟩,
        ⟨h2, (Nat.le_mul_of_pos_left _ h1).trans hm⟩⟩, hm⟩⟩
  have hS : ∑ n ∈ Finset.Icc 1 N, (f * g) n = ∑ p ∈ S, f p.1 * g p.2 := by
    simp only [ArithmeticFunction.mul_apply]
    rw [Finset.sum_sigma' (Finset.Icc 1 N) (fun n ↦ n.divisorsAntidiagonal)
      (fun _ p ↦ f p.1 * g p.2)]
    refine Finset.sum_nbij' (fun x ↦ x.2) (fun p ↦ ⟨p.1 * p.2, p⟩) (fun x hx ↦ ?_)
      (fun p hp ↦ ?_) (fun x hx ↦ Sigma.ext (Nat.mem_divisorsAntidiagonal.mp
        (Finset.mem_sigma.mp hx).2).1 (heq_of_eq rfl)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      rcases hx with ⟨⟨_, hxN⟩, ⟨hmul, _⟩⟩
      exact (hmemS x.2).mpr ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmul; omega,
        Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmul; omega, hmul ▸ hxN⟩
    · rcases (hmemS p).mp hp with ⟨hp1, hp2, hmul⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨Nat.mul_pos hp1 hp2, hmul⟩, rfl, (Nat.mul_pos hp1 hp2).ne'⟩
  let A : Finset (ℕ × ℕ) := S.filter (fun p ↦ p.1 ≤ U)
  let B : Finset (ℕ × ℕ) := S.filter (fun p ↦ p.2 ≤ U)
  have hAB : A ∪ B = S := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hsq1 : Real.sqrt y < (p.1 : ℝ) :=
      (Nat.lt_floor_add_one (Real.sqrt y)).trans_le (by exact_mod_cast hnot.1 hp)
    have hsq2 : Real.sqrt y < (p.2 : ℝ) :=
      (Nat.lt_floor_add_one (Real.sqrt y)).trans_le (by exact_mod_cast hnot.2 hp)
    have hmul : y < (p.1 : ℝ) * (p.2 : ℝ) := (Real.mul_self_sqrt hy).symm ▸
      mul_lt_mul'' hsq1 hsq2 (Real.sqrt_nonneg y) (Real.sqrt_nonneg y)
    have hpN : ((p.1 * p.2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [Nat.cast_mul] at hpN; linarith [hpN.trans (Nat.floor_le hy)]
  have hAB_inter : A ∩ B = Finset.Icc 1 U ×ˢ Finset.Icc 1 U := by
    ext p; simp only [A, B, Finset.mem_inter, Finset.mem_filter, hmemS, Finset.mem_product,
      Finset.mem_Icc]
    refine ⟨fun ⟨⟨⟨h1, h2, _⟩, h1U⟩, ⟨_, h2U⟩⟩ ↦ ⟨⟨h1, h1U⟩, ⟨h2, h2U⟩⟩,
      fun ⟨⟨h1, h1U⟩, ⟨h2, h2U⟩⟩ ↦ ?_⟩
    have hle : ∀ a : ℕ, a ≤ U → (a : ℝ) ≤ Real.sqrt y := fun a ha ↦
      (by exact_mod_cast ha : (a : ℝ) ≤ U).trans (Nat.floor_le (Real.sqrt_nonneg y))
    have hm : p.1 * p.2 ≤ N := (Nat.le_floor_iff hy).mpr (by
      rw [← Real.mul_self_sqrt hy, Nat.cast_mul]
      exact mul_le_mul (hle p.1 h1U) (hle p.2 h2U) (Nat.cast_nonneg _) (Real.sqrt_nonneg y))
    exact ⟨⟨⟨h1, h2, hm⟩, h1U⟩, ⟨⟨h1, h2, hm⟩, h2U⟩⟩
  have hhalf : ∀ (f' g' : ℕ → R) (P : Finset (ℕ × ℕ)),
      (∀ p, p ∈ P ↔ p ∈ S ∧ p.1 ≤ U) →
      ∑ p ∈ P, f' p.1 * g' p.2 =
        ∑ a ∈ Finset.Icc 1 U, f' a * ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, g' b := by
    intro f' g' P hP
    rw [show ∑ a ∈ Finset.Icc 1 U, f' a * ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, g' b =
        ∑ x ∈ (Finset.Icc 1 U).sigma (fun a ↦ Finset.Icc 1 ⌊y / a⌋₊), f' x.1 * g' x.2 by
      simp_rw [Finset.mul_sum]; exact Finset.sum_sigma' _ _ _]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun x ↦ (x.1, x.2)) (fun p hp ↦ ?_)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · obtain ⟨hpS, hp1U⟩ := (hP p).mp hp; rcases (hmemS p).mp hpS with ⟨h1, h2, hm⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc, Nat.floor_div_natCast]
      exact ⟨⟨h1, hp1U⟩, ⟨h2, (Nat.le_div_iff_mul_le h1).mpr (by simpa [mul_comm] using hm)⟩⟩
    · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc, Nat.floor_div_natCast] at hx
      exact (hP (x.1, x.2)).mpr ⟨(hmemS _).mpr ⟨hx.1.1, hx.2.1,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.2⟩, hx.1.2⟩
  have hA := hhalf f g A (fun p ↦ Finset.mem_filter)
  have hB : ∑ p ∈ B, f p.1 * g p.2 =
      ∑ b ∈ Finset.Icc 1 U, g b * ∑ a ∈ Finset.Icc 1 ⌊y / b⌋₊, f a := by
    rw [← hhalf g f (B.image Prod.swap) (fun p ↦ ?_),
      Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    · exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    · simp only [B, Finset.mem_image, Finset.mem_filter, hmemS]
      refine ⟨fun ⟨q, ⟨⟨h1, h2, hm⟩, hqU⟩, hqp⟩ ↦ ?_, fun ⟨⟨h1, h2, hm⟩, hp1U⟩ ↦
        ⟨p.swap, ⟨⟨h2, h1, by simpa [mul_comm] using hm⟩, hp1U⟩, Prod.swap_swap p⟩⟩
      subst hqp; exact ⟨⟨h2, h1, by simpa [mul_comm] using hm⟩, hqU⟩
  have hAB_sum : ∑ p ∈ A ∩ B, f p.1 * g p.2 =
      (∑ a ∈ Finset.Icc 1 U, f a) * (∑ b ∈ Finset.Icc 1 U, g b) := by
    rw [hAB_inter, Finset.sum_product (Finset.Icc 1 U) (Finset.Icc 1 U) (fun p ↦ f p.1 * g p.2),
      Finset.sum_mul_sum]
  have hIE := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p ↦ f p.1 * g p.2)
  rw [hAB] at hIE; rw [hS, ← hA, ← hB, ← hAB_sum]; exact eq_sub_of_add_eq hIE

private lemma sum_Icc_divisorPow_one_eq_floor (y : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (1 : ℝ) n = (⌊y⌋₊ : ℝ) := by
  rw [divisorPow_one_left, show ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ζ : ArithmeticFunction ℝ) n =
      ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) from
    Finset.sum_congr rfl fun n hn ↦ by simp [Nat.ne_of_gt (Finset.mem_Icc.mp hn).1]]
  simp

/-- Base-case Piltz error bound at order $M = 1$: for every $y \ge 0$,
$\left|\sum_{1 \le n \le y} \tau_1(n) - y \cdot 1\right| \le 1$. -/
theorem abs_sum_Icc_divisorPow_one_sub_le (y : ℝ) (hy : 0 ≤ y) :
    |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (1 : ℝ) n) -
        y * (1 : Polynomial ℝ).eval (Real.log y)| ≤ 1 := by
  rw [sum_Icc_divisorPow_one_eq_floor y, Polynomial.eval_one, mul_one, abs_le]
  exact ⟨by linarith [Nat.lt_floor_add_one y], by linarith [Nat.floor_le hy]⟩

/-- Nonnegativity and positivity check at order $M = 2$: for every $y \ge 1$,
$\sum_{1 \le n \le y} \tau_2(n) > 0$. -/
theorem sum_Icc_divisorPow_two_pos {y : ℝ} (hy : 1 ≤ y) :
    0 < ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (2 : ℝ) n := by
  have h1 : (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (2 : ℝ) n := by
    rw [← divisorPow_one (R := ℝ) (2 : ℝ)]
    exact Finset.single_le_sum (f := fun n ↦ divisorPow (2 : ℝ) n)
      (fun n _ ↦ divisorPow_nonneg (by norm_num) n)
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (Nat.cast_one (R := ℝ) ▸ hy)⟩)
  linarith

/-- Concrete short-interval positivity witness at order $M = 2$ ($x = 2$, $\Delta = u = 1/2$):
$\sum_{2 e^{-1/2} < n \le 2} \tau_2(n) > 0$. -/
theorem sum_Ioc_divisorPow_two_pos_witness :
    0 < ∑ n ∈ Finset.Ioc ⌊(2 : ℝ) * Real.exp (-(1 / 2 : ℝ))⌋₊ ⌊(2 : ℝ)⌋₊,
      divisorPow (2 : ℝ) n := by
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hlo : 1 < (2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (by positivity)]; exact hexp_lt
  have hhi : (2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) < 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
  have hfl : ⌊(2 : ℝ) * Real.exp (-(1 / 2 : ℝ))⌋₊ = 1 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, show Finset.Ioc 1 2 = {2} by rfl, Finset.sum_singleton]
  exact divisorPow_pos (by norm_num) (by norm_num)

/-! ### 3. Polynomial Piltz Asymptotic and Short-Interval Majorant -/

private lemma natDegree_sum_range_le {R : Type*} [Semiring R] (N : ℕ) (P : ℕ → Polynomial R)
    (d : ℕ) (hd : ∀ i ∈ Finset.range N, (P i).natDegree ≤ d) :
    (∑ i ∈ Finset.range N, P i).natDegree ≤ d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (ih fun i hi ↦ hd i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))
      (hd N (Finset.mem_range.mpr (Nat.lt_succ_self N))))

private lemma natDegree_comp_halfX_le (P : Polynomial ℝ) {M : ℕ} (hP : P.natDegree ≤ M) :
    (P.comp ((1 / 2 : ℝ) • Polynomial.X)).natDegree ≤ M :=
  Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left P.natDegree
    ((Polynomial.natDegree_smul_le _ _).trans Polynomial.natDegree_X.le)).trans (by simpa))

private lemma polynomial_eval_sub_eq (P : Polynomial ℝ) (L l : ℝ) :
    P.eval (L - l) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
        ∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℝ) * (-1 : ℝ) ^ r) * L ^ (j - r) * l ^ r := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (P.coeff j * ·) ?_
  rw [sub_eq_neg_add, add_pow (-l) L j]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma log_pow_le_const_mul_log_pow {k M : ℕ} (hk : k ≤ M) {y : ℝ} (hy : 2 ≤ y) :
    (Real.log y) ^ k ≤ ((Real.log 2)⁻¹) ^ M * (Real.log y) ^ M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL₀ : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2).mpr
    (by rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.exp_one_gt_d9])
  have hlog_ge : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two hy
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log y := by
    rw [inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  calc (Real.log y) ^ k
      ≤ (Real.log y) ^ k * ((Real.log 2)⁻¹ * Real.log y) ^ (M - k) :=
        le_mul_of_one_le_right (pow_nonneg (hlog2.trans_le hlog_ge).le k) (one_le_pow₀ h1_le)
    _ = (Real.log 2)⁻¹ ^ (M - k) * (Real.log y) ^ M := by
        rw [mul_pow, ← mul_assoc, mul_comm ((Real.log y) ^ k), mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hk]
    _ ≤ (Real.log 2)⁻¹ ^ M * (Real.log y) ^ M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₀ (Nat.sub_le _ _))
          (pow_nonneg (hlog2.trans_le hlog_ge).le M)

private lemma monotone_sum_Icc_divisorPow (M : ℕ) :
    Monotone (fun z : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) :=
  fun _ _ hz ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hz))
    fun n _ _ ↦ divisorPow_nonneg (Nat.cast_nonneg M) n

private lemma abs_poly_eval_log_le_of_le (P : Polynomial ℝ) {z b : ℝ}
    (hz1 : 1 ≤ z) (hzb : z ≤ b) :
    |P.eval (Real.log z)| ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (Real.log b) ^ i := by
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hlogz_nn]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlogz_nn (Real.log_le_log (by linarith) hzb) i) (abs_nonneg _)

private lemma exists_poly_abs_eval_le (P : Polynomial ℝ) (M : ℕ) (hP : P.natDegree ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 2 ≤ t → |P.eval (Real.log t)| ≤ A * (Real.log t) ^ M := by
  let L₀ : ℝ := (Real.log 2)⁻¹
  let A : ℝ := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * L₀ ^ M) + 1
  refine ⟨A, by positivity, fun t ht ↦ ?_⟩
  have hlog_pos : 0 < Real.log t :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two ht)
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (Real.log t) ^ i|
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * (Real.log t) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (L₀ ^ M * (Real.log t) ^ M) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul, abs_pow, abs_of_pos hlog_pos]
        exact mul_le_mul_of_nonneg_left
          (log_pow_le_const_mul_log_pow ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hP) ht)
          (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * L₀ ^ M) * (Real.log t) ^ M := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ A * (Real.log t) ^ M :=
        mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (pow_nonneg hlog_pos.le M)

private lemma sqrt_step_rpow {M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy : 4 ≤ y) :
    2 ≤ Real.sqrt y ∧ Real.sqrt y ≤ y ∧
      Real.sqrt y ≤ y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) ∧
      y ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.sqrt y) ^ (1 - (1 - (1 / 2 : ℝ) ^ M)) =
        y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) ∧
      y * (Real.sqrt y) ^ ((1 - (1 / 2 : ℝ) ^ M) - 1) =
        y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) ∧
      Real.sqrt y * (Real.sqrt y) ^ (1 - (1 / 2 : ℝ) ^ M) =
        y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
  have hy0 : 0 < y := by linarith
  have hU2 : 2 ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hUy : Real.sqrt y ≤ y := by nlinarith [Real.mul_self_sqrt hy0.le]
  have hpow_half : (1 / 2 : ℝ) ^ (M + 1) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ M + 1)).trans_eq (pow_one _)
  have hUrpow : Real.sqrt y ≤ y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine ⟨hU2, hUy, hUrpow, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]
    congr 1; rw [pow_succ]; ring
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy0.le]
    nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_add hy0]; congr 1; rw [pow_succ]; ring
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]
    congr 1; rw [pow_succ]; ring

private lemma sqrt_step_log (M : ℕ) {y : ℝ} (hy : 4 ≤ y) :
    Real.log (Real.sqrt y) = (1 / 2 : ℝ) * Real.log y ∧
      Real.log (Real.sqrt y) ≤ Real.log y ∧
      (Real.log (Real.sqrt y)) ^ M ≤ (Real.log 2)⁻¹ ^ (M + 1) * (Real.log y) ^ (M + 1) ∧
      (1 + Real.log (Real.sqrt y)) ^ M ≤
        (1 + (Real.log 2)⁻¹) ^ M * (Real.log 2)⁻¹ ^ (M + 1) * (Real.log y) ^ (M + 1) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨_, hUy, _, _, _, _⟩ := sqrt_step_rpow le_rfl hy
  have hlog_eq : Real.log (Real.sqrt y) = 1 / 2 * Real.log y := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hy0]
  have hlog_le : Real.log (Real.sqrt y) ≤ Real.log y := Real.log_le_log (by linarith) hUy
  have hpowM : (Real.log (Real.sqrt y)) ^ M ≤ (Real.log 2)⁻¹ ^ (M + 1) * (Real.log y) ^ (M + 1) :=
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le M).trans
      (log_pow_le_const_mul_log_pow (Nat.le_succ M) (by linarith))
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log y := by
    rw [inv_mul_eq_div, one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log zero_lt_two (by linarith)
  have h1_add : 1 + Real.log (Real.sqrt y) ≤ (1 + (Real.log 2)⁻¹) * Real.log y := by linarith
  have h1powM : (1 + Real.log (Real.sqrt y)) ^ M ≤
      (1 + (Real.log 2)⁻¹) ^ M * (Real.log 2)⁻¹ ^ (M + 1) * (Real.log y) ^ (M + 1) := by
    have hnn : 0 ≤ 1 + Real.log (Real.sqrt y) := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ Real.sqrt y)]
    have hL₀ : 0 ≤ 1 + (Real.log 2)⁻¹ :=
      add_nonneg zero_le_one (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    calc (1 + Real.log (Real.sqrt y)) ^ M
        ≤ ((1 + (Real.log 2)⁻¹) * Real.log y) ^ M := pow_le_pow_left₀ hnn h1_add M
      _ = (1 + (Real.log 2)⁻¹) ^ M * (Real.log y) ^ M := mul_pow _ _ _
      _ ≤ (1 + (Real.log 2)⁻¹) ^ M * ((Real.log 2)⁻¹ ^ (M + 1) * (Real.log y) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left (log_pow_le_const_mul_log_pow (Nat.le_succ M) (by linarith))
            (pow_nonneg hL₀ M)
      _ = (1 + (Real.log 2)⁻¹) ^ M * (Real.log 2)⁻¹ ^ (M + 1) * (Real.log y) ^ (M + 1) := by ring
  exact ⟨hlog_eq, hlog_le, hpowM, h1powM⟩

private lemma exists_piltz_step_sqrt_bound (M : ℕ) (hM : 1 ≤ M) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ M - 1) {C_M : ℝ} (hC_M : 0 < C_M)
    (hIH : ∀ z : ℝ, 2 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log z) ^ M) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ y : ℝ, 4 ≤ y →
      (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, divisorPow (M : ℝ) n) ≤
        C_S * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
  obtain ⟨A_P, hA_P, hAP_bd⟩ := exists_poly_abs_eval_le P (M - 1) hP
  let L₀ : ℝ := (Real.log 2)⁻¹
  have hL₀_pos : 0 < L₀ := inv_pos.mpr (Real.log_pos one_lt_two)
  let θ_M : ℝ := 1 - (1 / 2 : ℝ) ^ M
  have hθ_le : θ_M ≤ 1 := by
    dsimp only [θ_M]; linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M)]
  refine ⟨(A_P + C_M) * L₀ ^ (M + 1), by positivity, fun y hy ↦ ?_⟩
  obtain ⟨hU2, _, hU_rpow, _, _, _⟩ := sqrt_step_rpow hM hy
  obtain ⟨_, hlogU_le, hlogU_M, _⟩ := sqrt_step_log M hy
  let U : ℝ := Real.sqrt y
  have hU_pos : 0 < U := by linarith
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hUθ_le : U ^ θ_M ≤ y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_le).trans (by simpa using hU_rpow)
  have hsum_le : ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) n ≤
      U * |P.eval (Real.log U)| + C_M * U ^ θ_M * (Real.log U) ^ M := by
    linarith [(le_abs_self _).trans (hIH U hU2),
      mul_le_mul_of_nonneg_left (le_abs_self (P.eval (Real.log U))) hU_pos.le]
  have hlogU_pred : (Real.log U) ^ (M - 1) ≤ L₀ ^ (M + 1) * (Real.log y) ^ (M + 1) :=
    (pow_le_pow_left₀ hlogU_nn hlogU_le _).trans
      (log_pow_le_const_mul_log_pow (by omega) (by linarith))
  have hterm1 : U * |P.eval (Real.log U)| ≤
      A_P * L₀ ^ (M + 1) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
    (mul_le_mul_of_nonneg_left (hAP_bd U hU2) hU_pos.le).trans
      ((mul_le_mul hU_rpow (mul_le_mul_of_nonneg_left hlogU_pred hA_P.le)
        (mul_nonneg hA_P.le (pow_nonneg hlogU_nn _)) (Real.rpow_nonneg (by linarith) _)).trans_eq
        (by ring))
  have hterm2 : C_M * U ^ θ_M * (Real.log U) ^ M ≤
      C_M * L₀ ^ (M + 1) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hUθ_le hC_M.le) hlogU_M (pow_nonneg hlogU_nn M)
      (mul_nonneg hC_M.le (Real.rpow_nonneg (by linarith) _))).trans_eq
      (by dsimp only [L₀]; ring)
  exact hsum_le.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma piltz_step_term1_main (M : ℕ) (hM : 1 ≤ M) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ M - 1) :
    ∃ Q₁ : Polynomial ℝ, Q₁.natDegree ≤ M ∧ ∃ K_main : ℝ, 0 ≤ K_main ∧ ∀ y : ℝ, 4 ≤ y →
      |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, (y / a) * P.eval (Real.log (y / a))) -
          y * Q₁.eval (Real.log y)| ≤
        K_main * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
  classical
  choose γ C_eul hC_eul_pos h_eul using Real.exists_eulerConst_sum_Icc_log_pow_div_sub_le
  let halfX : Polynomial ℝ := (1 / 2 : ℝ) • Polynomial.X
  let Q₁ : Polynomial ℝ := ∑ j ∈ Finset.range (P.natDegree + 1),
    P.coeff j • ∑ r ∈ Finset.range (j + 1), ((j.choose r : ℝ) * (-1 : ℝ) ^ r) •
      (Polynomial.X ^ (j - r) * (Polynomial.C (((r : ℝ) + 1)⁻¹) * halfX ^ (r + 1) +
        Polynomial.C (γ r)))
  have hhalf_deg : halfX.natDegree ≤ 1 :=
    (Polynomial.natDegree_smul_le _ _).trans Polynomial.natDegree_X.le
  have hQ₁_deg : Q₁.natDegree ≤ M :=
    natDegree_sum_range_le _ _ M fun j hj ↦ (Polynomial.natDegree_smul_le _ _).trans
      (natDegree_sum_range_le _ _ M fun r hr ↦ by
        have hj_le : j ≤ M - 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hP
        have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : (halfX ^ (r + 1)).natDegree ≤ r + 1 :=
          Polynomial.natDegree_pow_le.trans (by nlinarith)
        have h2 : (Polynomial.C (((r : ℝ) + 1)⁻¹) * halfX ^ (r + 1) +
            Polynomial.C (γ r)).natDegree ≤ r + 1 := (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans h1) (by simp))
        have h3 : (Polynomial.X ^ (j - r) : Polynomial ℝ).natDegree ≤ j - r := by simp
        exact (Polynomial.natDegree_smul_le _ _).trans
          (Polynomial.natDegree_mul_le.trans (by omega)))
  let L₀ : ℝ := (Real.log 2)⁻¹
  have hL₀_nn : 0 ≤ L₀ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  let K_main : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| *
    ∑ r ∈ Finset.range (j + 1),
      |(j.choose r : ℝ) * (-1 : ℝ) ^ r| * C_eul r * (1 + L₀) ^ r * L₀ ^ (M + 1)
  refine ⟨Q₁, hQ₁_deg, K_main, Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun r _ ↦ by have := (hC_eul_pos r).le; positivity), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hU_rpow, _, _, _⟩ := sqrt_step_rpow hM hy
  obtain ⟨hlogU_eq, _, _, _⟩ := sqrt_step_log M hy
  let U : ℝ := Real.sqrt y
  have hy0 : 0 < y := by linarith
  have hU_pos : 0 < U := by linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  let c : ℕ → ℕ → ℝ := fun j r ↦ ((j.choose r : ℝ) * (-1 : ℝ) ^ r) * (Real.log y) ^ (j - r)
  have hQ₁_eval : Q₁.eval (Real.log y) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
        ∑ r ∈ Finset.range (j + 1), c j r * ((Real.log U) ^ (r + 1) / ((r : ℝ) + 1) + γ r) := by
    dsimp only [U, c]; rw [hlogU_eq]
    simp only [Q₁, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul,
      halfX]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (P.coeff j * ·)
      (Finset.sum_congr rfl fun r _ ↦ by rw [div_eq_mul_inv]; ring)
  have hmain_sum : ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (y / a) * P.eval (Real.log (y / a)) =
      y * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
        ∑ r ∈ Finset.range (j + 1), c j r *
          ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (Real.log a) ^ r / (a : ℝ) := by
    have hstep : ∀ a ∈ Finset.Icc 1 ⌊U⌋₊, (y / a) * P.eval (Real.log (y / a)) =
        y * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
          ∑ r ∈ Finset.range (j + 1), c j r * ((Real.log a) ^ r / (a : ℝ)) := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      rw [Real.log_div hy0.ne' (Nat.cast_ne_zero.mpr (by omega)), polynomial_eval_sub_eq]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by dsimp only [c]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiff_eq : (∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (y / a) * P.eval (Real.log (y / a))) -
      y * Q₁.eval (Real.log y) = y * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
      ∑ r ∈ Finset.range (j + 1), c j r *
        ((∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (Real.log a) ^ r / (a : ℝ)) -
          ((Real.log U) ^ (r + 1) / ((r : ℝ) + 1) + γ r)) := by
    rw [hmain_sum, hQ₁_eval, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (P.coeff j * ·) (Finset.sum_congr rfl fun r _ ↦ by ring)
  have hlogU_1 : 1 + Real.log U ≤ (1 + L₀) * Real.log y := by
    have h1 : 1 ≤ L₀ * Real.log y := by
      dsimp only [L₀]; rw [inv_mul_eq_div, one_le_div (Real.log_pos one_lt_two)]
      exact Real.log_le_log zero_lt_two (by linarith)
    have hlog_le : Real.log U ≤ Real.log y := by dsimp only [U]; rw [hlogU_eq]; linarith
    linarith
  have hyU_le : y / U ≤ y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
    rwa [show y / U = Real.sqrt y from (div_eq_iff hU_pos.ne').mpr (Real.mul_self_sqrt hy0.le).symm]
  rw [hdiff_eq, abs_mul, abs_of_pos hy0]
  calc y * |∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
          ∑ r ∈ Finset.range (j + 1), c j r *
            ((∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (Real.log a) ^ r / (a : ℝ)) -
              ((Real.log U) ^ (r + 1) / ((r : ℝ) + 1) + γ r))|
      ≤ y * ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| *
          ∑ r ∈ Finset.range (j + 1), |(j.choose r : ℝ) * (-1 : ℝ) ^ r| *
            (Real.log y) ^ (j - r) * (C_eul r * (1 + Real.log U) ^ r / U) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) hy0.le
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ ↦ ?_)) (abs_nonneg _)
        dsimp only [c]; rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hlog_nn]
        exact mul_le_mul_of_nonneg_left (h_eul r U (by linarith)) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| *
          ∑ r ∈ Finset.range (j + 1), |(j.choose r : ℝ) * (-1 : ℝ) ^ r| *
            C_eul r * ((1 + L₀) ^ r * (L₀ ^ (M + 1) * (Real.log y) ^ (M + 1))) *
              y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (abs_nonneg _)
        have hj_le : j ≤ M + 1 :=
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (hP.trans (by omega))
        have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hCeul_nn : 0 ≤ C_eul r := (hC_eul_pos r).le
        have hpowU : (1 + Real.log U) ^ r ≤ ((1 + L₀) * Real.log y) ^ r :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ U)]) hlogU_1 r
        have hpow1 : (Real.log y) ^ (j - r) * (1 + Real.log U) ^ r ≤
            (1 + L₀) ^ r * (L₀ ^ (M + 1) * (Real.log y) ^ (M + 1)) :=
          (mul_le_mul_of_nonneg_left hpowU (pow_nonneg hlog_nn _)).trans
            ((by rw [mul_pow, ← mul_assoc, mul_comm ((Real.log y) ^ (j - r)), mul_assoc,
              ← pow_add, Nat.sub_add_cancel hr_le] :
              (Real.log y) ^ (j - r) * (((1 + L₀) * Real.log y) ^ r) =
                (1 + L₀) ^ r * (Real.log y) ^ j).le.trans
              (mul_le_mul_of_nonneg_left (log_pow_le_const_mul_log_pow hj_le (by linarith))
                (by positivity)))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (abs_nonneg _) hCeul_nn))
          hyU_le (div_nonneg hy0.le hU_pos.le) (by positivity)).trans_eq' (by ring)
    _ = K_main * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
        dsimp only [K_main]; simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc (|P.coeff j|), mul_assoc (|P.coeff j|)]; congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [L₀]; ring

private lemma piltz_step_term1 (M : ℕ) (hM : 1 ≤ M) (P : Polynomial ℝ) (hP : P.natDegree ≤ M - 1)
    {C_M : ℝ} (hC_M : 0 < C_M)
    (hIH : ∀ z : ℝ, 2 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log z) ^ M) :
    ∃ Q₁ : Polynomial ℝ, Q₁.natDegree ≤ M ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 4 ≤ y →
      |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊,
          ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, divisorPow (M : ℝ) b) - y * Q₁.eval (Real.log y)| ≤
        C₁ * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
  let θ_M : ℝ := 1 - (1 / 2 : ℝ) ^ M
  have hθ_nn : 0 ≤ θ_M := by
    dsimp only [θ_M]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := M)]
  have hθ_lt : θ_M < 1 := by
    dsimp only [θ_M]; linarith [(by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ M)]
  obtain ⟨C_h, hC_h, hh⟩ := Real.exists_sum_Icc_log_pow_div_rpow_le hθ_nn hθ_lt 0
  obtain ⟨Q₁, hQ₁_deg, K_main, hK_main_nn, hmain_diff⟩ := piltz_step_term1_main M hM P hP
  let L₀ : ℝ := (Real.log 2)⁻¹
  have hL₀_pos : 0 < L₀ := inv_pos.mpr (Real.log_pos one_lt_two)
  let C₁ : ℝ := C_M * C_h * L₀ ^ (M + 1) + K_main
  refine ⟨Q₁, hQ₁_deg, C₁, by positivity, fun y hy ↦ ?_⟩
  obtain ⟨hU2, _, _, hU_rpow_step, _, _⟩ := sqrt_step_rpow hM hy
  let U : ℝ := Real.sqrt y
  have hy0 : 0 < y := by linarith
  have hU_pos : 0 < U := by linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  let S_M : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n
  let R_M : ℝ → ℝ := fun z ↦ S_M z - z * P.eval (Real.log z)
  have hsplit_a : ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, S_M (y / a) =
      (∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (y / a) * P.eval (Real.log (y / a))) +
        ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, R_M (y / a) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [R_M]; ring
  have hR_sum : |∑ a ∈ Finset.Icc 1 ⌊U⌋₊, R_M (y / a)| ≤
      (C_M * C_h * L₀ ^ (M + 1)) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
    have hpt : ∀ a ∈ Finset.Icc 1 ⌊U⌋₊,
        |R_M (y / a)| ≤ C_M * y ^ θ_M * (Real.log y) ^ M * ((Real.log a) ^ 0 / (a : ℝ) ^ θ_M) :=
      fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      have haU : (a : ℝ) ≤ U :=
        (by exact_mod_cast ha.2 : (a : ℝ) ≤ ⌊U⌋₊).trans (Nat.floor_le hU_pos.le)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      have hUy_div : Real.sqrt y = y / U := by
        rw [eq_div_iff hU_pos.ne']; dsimp only [U]; exact Real.mul_self_sqrt hy0.le
      have hya_ge : 2 ≤ y / a := hU2.trans (hUy_div ▸ div_le_div_of_nonneg_left hy0.le ha0 haU)
      have hlog_le : (Real.log (y / a)) ^ M ≤ (Real.log y) ^ M := pow_le_pow_left₀
        (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (div_le_self hy0.le (by exact_mod_cast ha.1))) M
      dsimp only [R_M, S_M]; rw [pow_zero, one_div]
      calc |∑ n ∈ Finset.Icc 1 ⌊y / a⌋₊, divisorPow (M : ℝ) n - (y / a) * P.eval (Real.log (y / a))|
          ≤ C_M * (y / a) ^ θ_M * (Real.log (y / a)) ^ M := hIH (y / a) hya_ge
        _ ≤ C_M * (y ^ θ_M / (a : ℝ) ^ θ_M) * (Real.log y) ^ M := by
            rw [Real.div_rpow hy0.le ha0.le]; gcongr
        _ = C_M * y ^ θ_M * (Real.log y) ^ M * ((a : ℝ) ^ θ_M)⁻¹ := by ring
    calc |∑ a ∈ Finset.Icc 1 ⌊U⌋₊, R_M (y / a)|
        ≤ ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, |R_M (y / a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ C_M * y ^ θ_M * (Real.log y) ^ M *
            ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (Real.log a) ^ 0 / (a : ℝ) ^ θ_M := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ C_M * y ^ θ_M * (Real.log y) ^ M * (C_h * U ^ (1 - θ_M) * (1 + Real.log U) ^ 0) :=
          mul_le_mul_of_nonneg_left (hh U (by linarith)) (by positivity)
      _ ≤ (C_M * C_h * L₀ ^ (M + 1)) *
            y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
          rw [pow_zero, mul_one,
            show C_M * y ^ θ_M * (Real.log y) ^ M * (C_h * U ^ (1 - θ_M)) =
              C_M * C_h * (y ^ θ_M * U ^ (1 - θ_M)) * (Real.log y) ^ M by ring, hU_rpow_step]
          exact (mul_le_mul_of_nonneg_left
            (log_pow_le_const_mul_log_pow (Nat.le_add_right M 1) (by linarith))
            (by positivity)).trans_eq (by dsimp only [L₀]; ring)
  have htri : |∑ a ∈ Finset.Icc 1 ⌊U⌋₊, S_M (y / a) - y * Q₁.eval (Real.log y)| ≤
      |∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (y / a) * P.eval (Real.log (y / a)) - y * Q₁.eval (Real.log y)| +
        |∑ a ∈ Finset.Icc 1 ⌊U⌋₊, R_M (y / a)| := by
    rw [show ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, S_M (y / a) - y * Q₁.eval (Real.log y) =
      (∑ a ∈ Finset.Icc 1 ⌊U⌋₊, (y / a) * P.eval (Real.log (y / a)) -
        y * Q₁.eval (Real.log y)) + ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, R_M (y / a) by rw [hsplit_a]; ring]
    exact abs_add_le _ _
  exact htri.trans ((add_le_add (hmain_diff y hy) hR_sum).trans_eq (by dsimp only [C₁]; ring))

private lemma rpow_sub_poly_bound_one_le (M : ℕ) (P : Polynomial ℝ) {C_M : ℝ} (hC_M : 0 < C_M)
    (hIH : ∀ z : ℝ, 2 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log z) ^ M) :
    ∃ C'_M : ℝ, 0 < C'_M ∧ ∀ z : ℝ, 1 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C'_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (1 + Real.log z) ^ M := by
  let θ_M : ℝ := 1 - (1 / 2 : ℝ) ^ M
  have hθ_nn : 0 ≤ θ_M := by
    dsimp only [θ_M]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := M)]
  let B_2 : ℝ := 1 + 2 * ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (Real.log 2) ^ i
  let C'_M : ℝ := max C_M B_2
  have hC'_M : 0 < C'_M := hC_M.trans_le (le_max_left _ _)
  refine ⟨C'_M, hC'_M, fun z hz ↦ ?_⟩
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz
  rcases lt_or_ge z 2 with hz2 | hz2
  · have hfl : ⌊z⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by push_cast; exact hz, by push_cast; linarith⟩
    have hPz := abs_poly_eval_log_le_of_le P hz hz2.le
    have hRz : |1 - z * P.eval (Real.log z)| ≤ B_2 :=
      (abs_sub (1 : ℝ) (z * P.eval (Real.log z))).trans (by
        rw [abs_one, abs_mul, abs_of_pos (by linarith)]; dsimp only [B_2]; gcongr)
    calc |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)|
        = |1 - z * P.eval (Real.log z)| := by simp [hfl, divisorPow_one]
      _ ≤ C'_M := hRz.trans (le_max_right _ _)
      _ ≤ C'_M * (z ^ θ_M * (1 + Real.log z) ^ M) :=
          le_mul_of_one_le_right hC'_M.le (one_le_mul_of_one_le_of_one_le
            (Real.one_le_rpow hz hθ_nn) (one_le_pow₀ (by linarith)))
      _ = C'_M * z ^ θ_M * (1 + Real.log z) ^ M := by ring
  · calc |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)|
        ≤ C_M * z ^ θ_M * (Real.log z) ^ M := hIH z hz2
      _ ≤ C'_M * z ^ θ_M * (1 + Real.log z) ^ M := by gcongr; exacts [le_max_left _ _, by linarith]

private lemma abel_sum_Icc_div_eq (M : ℕ) {U : ℝ} (h1U : 1 ≤ U) :
    ∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ) =
      (∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b) * U⁻¹ +
        ∫ t in (1 : ℝ)..U, (∑ b ∈ Finset.Icc 1 ⌊t⌋₊, divisorPow (M : ℝ) b) * (t ^ 2)⁻¹ := by
  let S_M : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n
  let c : ℤ → ℝ := fun n ↦ if 1 ≤ n then divisorPow (M : ℝ) n.toNat else 0
  have hpartial_eq : ∀ t : ℝ, 1 ≤ t → Asymptotics.partialSumIoc c 1 t = S_M t - 1 := fun t ht ↦ by
    rw [Asymptotics.partialSumIoc_apply, ← Real.sum_Ioc_nat_eq_sum_Ioc_int_of
      (fun b ↦ divisorPow (M : ℝ) b) c (fun a ha ↦ by simp [c, (by omega : (1 : ℤ) ≤ a)]) ht]
    dsimp only [S_M]
    rw [Finset.Icc_eq_cons_Ioc (Nat.le_floor (by exact_mod_cast ht)), Finset.sum_cons,
      divisorPow_one, ← Finset.Icc_add_one_left_eq_Ioc 1 ⌊t⌋₊, Finset.Icc_add_one_left_eq_Ioc]
    ring
  have hcont_pos2 : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc 1 U) :=
    ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht ↦ by
      rw [Set.uIcc_of_le h1U] at ht; exact pow_ne_zero 2 (by linarith [ht.1])
  have hAbel := Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt c h1U
    (fun x hx ↦ hasDerivAt_inv (by linarith [hx.1])) hcont_pos2.neg.intervalIntegrable
  have hLHS_abel : ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋ ⌊U⌋, c n * (n : ℝ)⁻¹ =
      (∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ)) - 1 := by
    have hsplit : ∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ) =
        1 + ∑ b ∈ Finset.Ioc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ) := by
      rw [Finset.Icc_eq_cons_Ioc (Nat.le_floor (by exact_mod_cast h1U)), Finset.sum_cons,
        Nat.cast_one, divisorPow_one, div_one, ← Finset.Icc_add_one_left_eq_Ioc 1 ⌊U⌋₊,
        Finset.Icc_add_one_left_eq_Ioc]
    have hbij := Real.sum_Ioc_nat_eq_sum_Ioc_int_of
      (fun b ↦ divisorPow (M : ℝ) b / (b : ℝ)) (fun n ↦ c n * (n : ℝ)⁻¹)
      (fun b hb ↦ by simp [c, (by omega : (1 : ℤ) ≤ b), div_eq_mul_inv]) h1U
    linarith
  have hint_partial_eq : ∫ t in (1 : ℝ)..U, Asymptotics.partialSumIoc c 1 t * -(t ^ 2)⁻¹ =
      -((∫ t in (1 : ℝ)..U, S_M t * (t ^ 2)⁻¹) - (1 - U⁻¹)) := by
    have hint_part_pos :=
      Asymptotics.intervalIntegrable_partialSumIoc_mul c h1U hcont_pos2.intervalIntegrable
    have hint_one_eval : ∫ t in (1 : ℝ)..U, (t ^ 2)⁻¹ = 1 - U⁻¹ := by
      have hd : ∀ t ∈ Set.uIcc 1 U, HasDerivAt (fun s : ℝ ↦ -s⁻¹) (t ^ 2)⁻¹ t := fun t ht ↦ by
        rw [Set.uIcc_of_le h1U] at ht
        exact (hasDerivAt_inv (by linarith [ht.1])).neg.congr_deriv (by ring)
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_pos2.intervalIntegrable]
    have hcongr1 : ∫ t in (1 : ℝ)..U, Asymptotics.partialSumIoc c 1 t * -(t ^ 2)⁻¹ =
        -∫ t in (1 : ℝ)..U, Asymptotics.partialSumIoc c 1 t * (t ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hcongr2 : ∫ t in (1 : ℝ)..U, S_M t * (t ^ 2)⁻¹ =
        (∫ t in (1 : ℝ)..U, Asymptotics.partialSumIoc c 1 t * (t ^ 2)⁻¹) + (1 - U⁻¹) := by
      rw [← hint_one_eval,
        ← intervalIntegral.integral_add hint_part_pos hcont_pos2.intervalIntegrable]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le h1U] at ht
      change S_M t * (t ^ 2)⁻¹ = Asymptotics.partialSumIoc c 1 t * (t ^ 2)⁻¹ + (t ^ 2)⁻¹
      rw [hpartial_eq t ht.1]; ring
    linarith
  rw [hLHS_abel, hpartial_eq U h1U, hint_partial_eq] at hAbel; linarith

private lemma integral_poly_eval_log_div_eq (P : Polynomial ℝ) {U : ℝ} (h1U : 1 ≤ U) :
    IntervalIntegrable (fun t : ℝ ↦ P.eval (Real.log t) / t) volume 1 U ∧
      ∫ t in (1 : ℝ)..U, P.eval (Real.log t) / t =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((Real.log U) ^ (j + 1) / ((j : ℝ) + 1)) := by
  have hlog : ContinuousOn Real.log (Set.uIcc 1 U) := Real.continuousOn_log.mono fun t ht ↦ by
    rw [Set.uIcc_of_le h1U] at ht; change t ≠ 0; linarith [ht.1]
  refine ⟨((P.continuous.comp_continuousOn hlog).div continuousOn_id fun t ht ↦ by
    rw [Set.uIcc_of_le h1U] at ht; change t ≠ 0; linarith [ht.1]).intervalIntegrable, ?_⟩
  rw [show (fun t : ℝ ↦ P.eval (Real.log t) / t) =
      fun t ↦ ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((Real.log t) ^ j / t) by
    ext t; rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul, Real.integral_log_pow_div_eq j h1U]
  · intro j _
    exact (continuousOn_const.mul ((hlog.pow j).div continuousOn_id fun t ht ↦ by
      rw [Set.uIcc_of_le h1U] at ht; change t ≠ 0; linarith [ht.1])).intervalIntegrable

private lemma tail_integral_rpow_bound (M : ℕ) (P : Polynomial ℝ) {C_M : ℝ} (hC_M : 0 < C_M)
    (hIH : ∀ z : ℝ, 2 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log z) ^ M) :
    ∃ κ_M K_tail : ℝ, 0 ≤ K_tail ∧
      IntegrableOn (fun t : ℝ ↦
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, divisorPow (M : ℝ) n) - t * P.eval (Real.log t)) *
          t ^ (-2 : ℝ)) (Set.Ioi 1) ∧
      ∀ U : ℝ, 1 ≤ U →
        (∫ t in (1 : ℝ)..U,
            ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, divisorPow (M : ℝ) n) - t * P.eval (Real.log t)) *
              t ^ (-2 : ℝ)) =
          κ_M - ∫ t in Set.Ioi U,
            ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, divisorPow (M : ℝ) n) - t * P.eval (Real.log t)) *
              t ^ (-2 : ℝ) ∧
        |∫ t in Set.Ioi U,
            ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, divisorPow (M : ℝ) n) - t * P.eval (Real.log t)) *
              t ^ (-2 : ℝ)| ≤
          K_tail * U ^ ((1 - (1 / 2 : ℝ) ^ M) - 1) * (1 + Real.log U) ^ M := by
  let θ_M : ℝ := 1 - (1 / 2 : ℝ) ^ M
  let S_M : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n
  let R_M : ℝ → ℝ := fun z ↦ S_M z - z * P.eval (Real.log z)
  have hR_meas : Measurable R_M :=
    (monotone_sum_Icc_divisorPow M).measurable.sub
      (continuous_id.measurable.mul (P.continuous.measurable.comp Real.measurable_log))
  obtain ⟨C'_M, hC'_M, hR_all⟩ := rpow_sub_poly_bound_one_le M P hC_M hIH
  have hθ2 : θ_M - 2 < -1 := by
    dsimp only [θ_M]; linarith [(by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ M)]
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (1 + Real.log t) ^ M * t ^ (θ_M - 2)) (Set.Ioi 1) :=
    Real.integrableOn_Ioi_one_add_log_pow_mul_rpow hθ2 M
  have hR_pt : ∀ t : ℝ, 1 < t → |R_M t * t ^ (-2 : ℝ)| ≤
      C'_M * ((1 + Real.log t) ^ M * t ^ (θ_M - 2)) := fun t ht1 ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le (-2)),
      show C'_M * ((1 + Real.log t) ^ M * t ^ (θ_M - 2)) =
        (C'_M * t ^ θ_M * (1 + Real.log t) ^ M) * t ^ (-2 : ℝ) by
        rw [← show θ_M + (-2 : ℝ) = θ_M - 2 by ring, Real.rpow_add ht0]; ring]
    exact mul_le_mul_of_nonneg_right (hR_all t ht1.le) (Real.rpow_nonneg ht0.le (-2))
  have hR_int : IntegrableOn (fun t : ℝ ↦ R_M t * t ^ (-2 : ℝ)) (Set.Ioi 1) := by
    refine (hdom_int.const_mul C'_M).mono'
      ((hR_meas.mul (measurable_id.pow_const (-2))).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hR_pt t (Set.mem_Ioi.mp ht)
  let κ_M : ℝ := ∫ t in Set.Ioi (1 : ℝ), R_M t * t ^ (-2 : ℝ)
  let I_tail : ℝ := ∫ v in Set.Ioi (1 : ℝ), (1 + Real.log v) ^ M * v ^ (θ_M - 2)
  have hI_tail_nn : 0 ≤ I_tail := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv ↦
    mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg (Set.mem_Ioi.mp hv).le]) M)
      (Real.rpow_nonneg (zero_lt_one.trans (Set.mem_Ioi.mp hv)).le _)
  refine ⟨κ_M, C'_M * I_tail, mul_nonneg hC'_M.le hI_tail_nn, hR_int, fun U h1U ↦ ⟨?_, ?_⟩⟩
  · have hsplit : κ_M = (∫ t in (1 : ℝ)..U, R_M t * t ^ (-2 : ℝ)) +
        ∫ t in Set.Ioi U, R_M t * t ^ (-2 : ℝ) := by
      dsimp only [κ_M]
      rw [intervalIntegral.integral_of_le h1U, ← Set.Ioc_union_Ioi_eq_Ioi h1U,
        MeasureTheory.setIntegral_union
          (Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ absurd h1.2 (not_le.mpr h2)) measurableSet_Ioi
          (hR_int.mono_set Set.Ioc_subset_Ioi_self) (hR_int.mono_set (Set.Ioi_subset_Ioi h1U))]
    linarith
  · have hmono := MeasureTheory.setIntegral_mono_on (hR_int.mono_set (Set.Ioi_subset_Ioi h1U)).norm
      ((hdom_int.mono_set (Set.Ioi_subset_Ioi h1U)).const_mul C'_M) measurableSet_Ioi
      fun t ht ↦ hR_pt t (h1U.trans_lt (Set.mem_Ioi.mp ht))
    rw [MeasureTheory.integral_const_mul] at hmono
    have htail_le := Real.integral_Ioi_one_add_log_pow_mul_rpow_le (α := θ_M - 2) hθ2 M h1U
    rw [show θ_M - 2 + 1 = θ_M - 1 by ring] at htail_le
    rw [← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      (hmono.trans ((mul_le_mul_of_nonneg_left htail_le hC'_M.le).trans_eq (by ring)))

private lemma piltz_step_term2 (M : ℕ) (hM : 1 ≤ M) (P : Polynomial ℝ) (hP : P.natDegree ≤ M - 1)
    {C_M : ℝ} (hC_M : 0 < C_M)
    (hIH : ∀ z : ℝ, 2 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log z) ^ M) :
    ∃ Q₂ : Polynomial ℝ, Q₂.natDegree ≤ M ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ y : ℝ, 4 ≤ y →
      |(∑ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
          y * Q₂.eval (Real.log y)| ≤
        C₂ * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
  let θ_M : ℝ := 1 - (1 / 2 : ℝ) ^ M
  let S_M : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n
  let R_M : ℝ → ℝ := fun z ↦ S_M z - z * P.eval (Real.log z)
  obtain ⟨κ_M, K_tail, hK_tail_nn, hR_int, htail⟩ := tail_integral_rpow_bound M P hC_M hIH
  let halfX : Polynomial ℝ := (1 / 2 : ℝ) • Polynomial.X
  let Q₂ : Polynomial ℝ := P.comp halfX +
    (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j * ((j : ℝ) + 1)⁻¹) • halfX ^ (j + 1)) +
    Polynomial.C κ_M
  have hhalf_deg : halfX.natDegree ≤ 1 :=
    (Polynomial.natDegree_smul_le _ _).trans Polynomial.natDegree_X.le
  have hQ₂_deg : Q₂.natDegree ≤ M :=
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le (natDegree_comp_halfX_le P (hP.trans (Nat.sub_le M 1)))
        (natDegree_sum_range_le _ _ M fun j hj ↦ by
          have hj_le : j ≤ M - 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hP
          exact (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_pow_le.trans
            ((Nat.mul_le_mul_left (j + 1) hhalf_deg).trans (by omega)))))) (by simp))
  obtain ⟨C_S, hC_S, hS_bd⟩ := exists_piltz_step_sqrt_bound M hM P hP hC_M hIH
  let L₀ : ℝ := (Real.log 2)⁻¹
  have hL₀_nn : 0 ≤ L₀ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  let C₂ : ℝ := C_S + C_M * L₀ ^ (M + 1) + K_tail * (1 + L₀) ^ M * L₀ ^ (M + 1)
  refine ⟨Q₂, hQ₂_deg, C₂, by positivity, fun y hy ↦ ?_⟩
  obtain ⟨hU2, _, _, _, h_rpow_U, _⟩ := sqrt_step_rpow hM hy
  obtain ⟨hlogU_eq, _, hlogU_M, h1logU_M⟩ := sqrt_step_log M hy
  let U : ℝ := Real.sqrt y
  have hy0 : 0 < y := by linarith
  have hU_pos : 0 < U := by linarith
  have h1U : (1 : ℝ) ≤ U := by linarith
  have hfract_bd : |(∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
      y * ∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ)| ≤
      C_S * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b hb ↦ ?_).trans
      (hS_bd y hy))
    have hb_pos : (0 : ℝ) < b := by rw [Finset.mem_Icc] at hb; exact_mod_cast (by omega : 0 < b)
    have hfl_bd : |(⌊y / b⌋₊ : ℝ) - y / b| ≤ 1 := abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one (y / (b : ℝ))],
        by linarith [Nat.floor_le (div_nonneg hy0.le hb_pos.le)]⟩
    rw [show divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ) - y * (divisorPow (M : ℝ) b / b) =
        divisorPow (M : ℝ) b * ((⌊y / b⌋₊ : ℝ) - y / b) by ring, abs_mul,
      abs_of_nonneg (divisorPow_nonneg (Nat.cast_nonneg M) b)]
    exact mul_le_of_le_one_right (divisorPow_nonneg (Nat.cast_nonneg M) b) hfl_bd
  obtain ⟨hP_int, hP_int_eval⟩ := integral_poly_eval_log_div_eq P h1U
  obtain ⟨hR_int_split, htail_bd⟩ := htail U h1U
  have hS_int_eq : ∫ t in (1 : ℝ)..U, S_M t * (t ^ 2)⁻¹ =
      (∫ t in (1 : ℝ)..U, P.eval (Real.log t) / t) +
        (∫ t in (1 : ℝ)..U, R_M t * t ^ (-2 : ℝ)) := by
    rw [← intervalIntegral.integral_add hP_int
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1U).mpr
        (hR_int.mono_set Set.Ioc_subset_Ioi_self))]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le h1U] at ht; have ht0 : 0 < t := by linarith [ht.1]
    dsimp only [S_M]; rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [Real.rpow_neg ht0.le, Real.rpow_two]]
    field_simp [ht0.ne']; ring
  have hQ₂_eval : Q₂.eval (Real.log y) =
      P.eval (Real.log U) + (∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * ((Real.log U) ^ (j + 1) / ((j : ℝ) + 1))) + κ_M := by
    dsimp only [U]; rw [hlogU_eq]
    simp only [Q₂, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul,
      halfX]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  have hmain_diff : y * ∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ) -
      y * Q₂.eval (Real.log y) =
      y * (R_M U * U⁻¹) - y * ∫ t in Set.Ioi U, R_M t * t ^ (-2 : ℝ) := by
    rw [abel_sum_Icc_div_eq M h1U, hS_int_eq, hP_int_eval, hR_int_split, hQ₂_eval,
      show S_M U * U⁻¹ = P.eval (Real.log U) + R_M U * U⁻¹ by
        dsimp only [R_M]; field_simp [hU_pos.ne']; ring]; ring
  have hbd_RU : |y * (R_M U * U⁻¹)| ≤
      (C_M * L₀ ^ (M + 1)) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
    have hUinv : y * U⁻¹ * U ^ θ_M = y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
      rw [← Real.rpow_neg_one U, mul_assoc, ← Real.rpow_add hU_pos,
        show (-1 : ℝ) + θ_M = θ_M - 1 by ring]; exact h_rpow_U
    rw [abs_mul, abs_of_pos hy0, abs_mul, abs_of_pos (inv_pos.mpr hU_pos)]
    calc y * (|R_M U| * U⁻¹)
        ≤ y * ((C_M * U ^ θ_M * (Real.log U) ^ M) * U⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hIH U hU2) (by positivity)) hy0.le
      _ = C_M * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log U) ^ M := by
          rw [show y * ((C_M * U ^ θ_M * (Real.log U) ^ M) * U⁻¹) =
            C_M * (y * U⁻¹ * U ^ θ_M) * (Real.log U) ^ M by ring, hUinv]
      _ ≤ (C_M * L₀ ^ (M + 1)) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
          (mul_le_mul_of_nonneg_left hlogU_M (by positivity)).trans_eq (by dsimp only [L₀]; ring)
  have hbd_tail : |y * ∫ t in Set.Ioi U, R_M t * t ^ (-2 : ℝ)| ≤
      (K_tail * (1 + L₀) ^ M * L₀ ^ (M + 1)) *
        y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
    rw [abs_mul, abs_of_pos hy0]
    calc y * |∫ t in Set.Ioi U, R_M t * t ^ (-2 : ℝ)|
        ≤ y * (K_tail * U ^ (θ_M - 1) * (1 + Real.log U) ^ M) :=
          mul_le_mul_of_nonneg_left htail_bd hy0.le
      _ = K_tail * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (1 + Real.log U) ^ M := by
          rw [show y * (K_tail * U ^ (θ_M - 1) * (1 + Real.log U) ^ M) =
            K_tail * (y * U ^ (θ_M - 1)) * (1 + Real.log U) ^ M by ring, h_rpow_U]
      _ ≤ (K_tail * (1 + L₀) ^ M * L₀ ^ (M + 1)) *
            y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
          (mul_le_mul_of_nonneg_left h1logU_M
            (mul_nonneg hK_tail_nn (Real.rpow_nonneg hy0.le _))).trans_eq
            (by dsimp only [L₀]; ring)
  have htri : |(∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
      y * Q₂.eval (Real.log y)| ≤
      |(∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
        y * ∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ)| +
      (|y * (R_M U * U⁻¹)| + |y * ∫ t in Set.Ioi U, R_M t * t ^ (-2 : ℝ)|) := by
    rw [show (∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
        y * Q₂.eval (Real.log y) =
      ((∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
        y * ∑ b ∈ Finset.Icc 1 ⌊U⌋₊, divisorPow (M : ℝ) b / (b : ℝ)) +
      (y * (R_M U * U⁻¹) - y * ∫ t in Set.Ioi U, R_M t * t ^ (-2 : ℝ)) by
        rw [← hmain_diff]; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  exact htri.trans ((add_le_add hfract_bd (add_le_add hbd_RU hbd_tail)).trans_eq
    (by dsimp only [C₂]; ring))

private lemma piltz_step_term3 (M : ℕ) (hM : 1 ≤ M) (P : Polynomial ℝ) (hP : P.natDegree ≤ M - 1)
    {C_M : ℝ} (hC_M : 0 < C_M)
    (hIH : ∀ z : ℝ, 2 ≤ z →
      |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n) - z * P.eval (Real.log z)| ≤
        C_M * z ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log z) ^ M) :
    ∃ Q₃ : Polynomial ℝ, Q₃.natDegree ≤ M ∧ ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ y : ℝ, 4 ≤ y →
      |(⌊Real.sqrt y⌋₊ : ℝ) * (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, divisorPow (M : ℝ) b) -
          y * Q₃.eval (Real.log y)| ≤
        C₃ * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
  let halfX : Polynomial ℝ := (1 / 2 : ℝ) • Polynomial.X
  let Q₃ : Polynomial ℝ := P.comp halfX
  obtain ⟨C_S, hC_S, hS_bd⟩ := exists_piltz_step_sqrt_bound M hM P hP hC_M hIH
  let L₀ : ℝ := (Real.log 2)⁻¹
  have hL₀_nn : 0 ≤ L₀ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  let C₃ : ℝ := C_S + C_M * L₀ ^ (M + 1)
  refine ⟨Q₃, natDegree_comp_halfX_le P (hP.trans (Nat.sub_le M 1)), C₃,
    by positivity, fun y hy ↦ ?_⟩
  obtain ⟨hU2, _, _, _, _, hU_rpow3⟩ := sqrt_step_rpow hM hy
  obtain ⟨hlogU_eq, _, hlogU_M, _⟩ := sqrt_step_log M hy
  let U : ℝ := Real.sqrt y
  have hy0 : 0 < y := by linarith
  have hU_pos : 0 < U := by linarith
  have hQ₃_eval : Q₃.eval (Real.log y) = P.eval (Real.log U) := by
    dsimp only [U]; rw [hlogU_eq]; simp [Q₃, halfX, Polynomial.eval_comp]
  let S_M : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n
  let R_M : ℝ → ℝ := fun z ↦ S_M z - z * P.eval (Real.log z)
  have hdiff : (⌊U⌋₊ : ℝ) * S_M U - y * Q₃.eval (Real.log y) =
      ((⌊U⌋₊ : ℝ) - U) * S_M U + U * R_M U := by
    rw [hQ₃_eval, show S_M U = U * P.eval (Real.log U) + R_M U by dsimp only [R_M]; ring,
      show y = U * U by exact (Real.mul_self_sqrt hy0.le).symm]; ring
  have hbd1 : |((⌊U⌋₊ : ℝ) - U) * S_M U| ≤
      C_S * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
    have hfl : |(⌊U⌋₊ : ℝ) - U| ≤ 1 := abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one U], by linarith [Nat.floor_le hU_pos.le]⟩
    have hS_nn : 0 ≤ S_M U := Finset.sum_nonneg fun b _ ↦ divisorPow_nonneg (Nat.cast_nonneg M) b
    rw [abs_mul, abs_of_nonneg hS_nn]
    exact (mul_le_of_le_one_left hS_nn hfl).trans (hS_bd y hy)
  have hbd2 : |U * R_M U| ≤
      (C_M * L₀ ^ (M + 1)) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) := by
    rw [abs_mul, abs_of_pos hU_pos]
    calc U * |R_M U|
        ≤ U * (C_M * U ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log U) ^ M) :=
          mul_le_mul_of_nonneg_left (hIH U hU2) hU_pos.le
      _ = C_M * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log U) ^ M := by
          rw [show U * (C_M * U ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log U) ^ M) =
            C_M * (U * U ^ (1 - (1 / 2 : ℝ) ^ M)) * (Real.log U) ^ M by ring, hU_rpow3]
      _ ≤ (C_M * L₀ ^ (M + 1)) * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
          (mul_le_mul_of_nonneg_left hlogU_M (by positivity)).trans_eq
            (by dsimp only [L₀]; ring)
  rw [hdiff]
  exact (abs_add_le _ _).trans ((add_le_add hbd1 hbd2).trans_eq (by dsimp only [C₃]; ring))

/-- **Polynomial Piltz divisor-sum asymptotic with power-saving remainder**:
for every integer `M ≥ 1`, there exist a polynomial `P : Polynomial ℝ` of degree at most `M - 1`
and a constant `C > 0` such that for all `y ≥ 2`,
`|(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (M : ℝ) n) - y * P.eval (Real.log y)| ≤
  C * y ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log y) ^ M`. -/
theorem exists_polynomial_sum_Icc_divisorPow_natCast_sub_le (M : ℕ) (hM : 1 ≤ M) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ M - 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
        |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (M : ℝ) n) - y * P.eval (Real.log y)| ≤
          C * y ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log y) ^ M := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨1, by simp, (Real.log 2)⁻¹, inv_pos.mpr hlog2, fun y hy ↦ ?_⟩
    rw [Nat.cast_one]
    have hsqrt : 1 ≤ y ^ (1 - (1 / 2 : ℝ) ^ 1) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log y := by
      rw [inv_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log zero_lt_two hy
    exact (abs_sum_Icc_divisorPow_one_sub_le y (by linarith)).trans
      ((one_le_mul_of_one_le_of_one_le hsqrt hlog_ge).trans_eq (by rw [pow_one]; ring))
  | succ M hM ih =>
    obtain ⟨P, hP, C_M, hC_M, hIH⟩ := ih
    obtain ⟨Q₁, hQ₁_deg, C₁, hC₁, hbd1⟩ := piltz_step_term1 M hM P hP hC_M hIH
    obtain ⟨Q₂, hQ₂_deg, C₂, hC₂, hbd2⟩ := piltz_step_term2 M hM P hP hC_M hIH
    obtain ⟨Q₃, hQ₃_deg, C₃, hC₃, hbd3⟩ := piltz_step_term3 M hM P hP hC_M hIH
    let Q : Polynomial ℝ := Q₁ + Q₂ - Q₃
    have hQ_deg : Q.natDegree ≤ (M + 1) - 1 := by
      rw [Nat.add_sub_cancel]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hQ₁_deg hQ₂_deg)) hQ₃_deg)
    let S_succ : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow ((M + 1 : ℕ) : ℝ) n
    let B_low : ℝ :=
      S_succ 4 + 4 * ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * (Real.log 4) ^ i
    let C : ℝ := max (C₁ + C₂ + C₃) (B_low / (Real.log 2) ^ (M + 1))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hC_pos : 0 < C := (by positivity : 0 < C₁ + C₂ + C₃).trans_le (le_max_left _ _)
    refine ⟨Q, hQ_deg, C, hC_pos, fun y hy ↦ ?_⟩
    rcases lt_or_ge y 4 with hy4 | hy4
    · have hy0 : 0 < y := by linarith
      have hSy_nn : 0 ≤ S_succ y :=
        Finset.sum_nonneg fun n _ ↦ divisorPow_nonneg (Nat.cast_nonneg _) n
      have hQy_le := abs_poly_eval_log_le_of_le Q (by linarith : 1 ≤ y) hy4.le
      have hlow : |S_succ y - y * Q.eval (Real.log y)| ≤ B_low := by
        have h1 : |S_succ y - y * Q.eval (Real.log y)| ≤ S_succ y + y * |Q.eval (Real.log y)| := by
          simpa [abs_of_nonneg hSy_nn, abs_mul, abs_of_pos hy0] using
            abs_sub (S_succ y) (y * Q.eval (Real.log y))
        exact h1.trans (by
          dsimp only [B_low]; have := monotone_sum_Icc_divisorPow (M + 1) hy4.le; gcongr)
      have hy_rpow : 1 ≤ y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) := Real.one_le_rpow (by linarith)
        (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := M + 1)])
      have hlog_pow : (Real.log 2) ^ (M + 1) ≤ (Real.log y) ^ (M + 1) :=
        pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two hy) (M + 1)
      have hC_ge : B_low / (Real.log 2) ^ (M + 1) ≤ C := le_max_right _ _
      have hB : 0 ≤ B_low := add_nonneg
        (Finset.sum_nonneg fun n _ ↦ divisorPow_nonneg (Nat.cast_nonneg _) n) (by positivity)
      calc |S_succ y - y * Q.eval (Real.log y)|
          ≤ (B_low / (Real.log 2) ^ (M + 1)) * 1 * (Real.log 2) ^ (M + 1) :=
            hlow.trans_eq (by field_simp [hlog2.ne'])
        _ ≤ C * y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
            mul_le_mul (mul_le_mul hC_ge hy_rpow zero_le_one (by positivity)) hlog_pow
              (by positivity) (by positivity)
    · have hy0 : 0 ≤ y := by linarith
      have hconv : divisorPow ((M + 1 : ℕ) : ℝ) = divisorPow (1 : ℝ) * divisorPow (M : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm (M : ℝ) 1, divisorPow_mul]
      have hhyp := sum_Icc_mul_hyperbola (divisorPow (1 : ℝ)) (divisorPow (M : ℝ)) hy0
      rw [← hconv] at hhyp
      have hT1 : ∀ a ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊,
          divisorPow (1 : ℝ) a * ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, divisorPow (M : ℝ) b =
            ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, divisorPow (M : ℝ) b := fun a ha ↦ by
        rw [divisorPow_one_left, natCoe_apply, zeta_apply_ne (by rw [Finset.mem_Icc] at ha; omega),
          Nat.cast_one, one_mul]
      have hT2 : ∀ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊,
          divisorPow (M : ℝ) b * ∑ a ∈ Finset.Icc 1 ⌊y / b⌋₊, divisorPow (1 : ℝ) a =
            divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ) := fun b _ ↦ by
        rw [sum_Icc_divisorPow_one_eq_floor (y / b)]
      rw [Finset.sum_congr rfl hT1, Finset.sum_congr rfl hT2,
        sum_Icc_divisorPow_one_eq_floor (Real.sqrt y)] at hhyp
      have hdecomp : S_succ y - y * Q.eval (Real.log y) =
          ((∑ a ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊,
              ∑ b ∈ Finset.Icc 1 ⌊y / a⌋₊, divisorPow (M : ℝ) b) - y * Q₁.eval (Real.log y)) +
          ((∑ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, divisorPow (M : ℝ) b * (⌊y / b⌋₊ : ℝ)) -
              y * Q₂.eval (Real.log y)) -
          ((⌊Real.sqrt y⌋₊ : ℝ) * (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, divisorPow (M : ℝ) b) -
              y * Q₃.eval (Real.log y)) := by
        dsimp only [S_succ]; rw [hhyp]
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_add]; ring
      have hrhs_nn : 0 ≤ y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1) :=
        mul_nonneg (Real.rpow_nonneg hy0 _) (pow_nonneg (Real.log_nonneg (by linarith)) _)
      have htri : |S_succ y - y * Q.eval (Real.log y)| ≤
          (C₁ + C₂ + C₃) * (y ^ (1 - (1 / 2 : ℝ) ^ (M + 1)) * (Real.log y) ^ (M + 1)) := by
        rw [hdecomp]
        exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (by linarith [hbd1 y hy4, hbd2 y hy4, hbd3 y hy4])
      exact htri.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _ : C₁ + C₂ + C₃ ≤ C)
        hrhs_nn).trans_eq (by ring))

private lemma poly_mul_log_mvt_bound (M : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ M - 1) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ x Δ u : ℝ, 2 ≤ x → 0 ≤ Δ → 0 ≤ u → u ≤ Δ →
      2 ≤ x * Real.exp (-u) →
      |x * P.eval (Real.log x) - (x * Real.exp (-u)) * P.eval (Real.log (x * Real.exp (-u)))| ≤
        C_P * (x * Δ * (Real.log x) ^ (M - 1)) := by
  let L₀ : ℝ := (Real.log 2)⁻¹
  have hL₀_nn : 0 ≤ L₀ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  let C_P : ℝ :=
    (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (1 + (i : ℝ)) * L₀ ^ (M - 1)) + 1
  refine ⟨C_P, by positivity, fun x Δ u hx hΔ0 hu0 huΔ hy2 ↦ ?_⟩
  let y : ℝ := x * Real.exp (-u)
  let g : ℝ → ℝ := fun t ↦ t * P.eval (Real.log t)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmain_nn : 0 ≤ x * Δ * (Real.log x) ^ (M - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hΔ0) (pow_nonneg hlogx_nn (M - 1))
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [neg_zero, Real.exp_zero, mul_one, sub_self, abs_zero]; positivity
  · have hy_pos : 0 < y := by linarith
    have hy_lt_x : y < x := by
      dsimp only [y]
      exact mul_lt_of_lt_one_right (by linarith) (Real.exp_lt_one_iff.mpr (by linarith))
    let g' : ℝ → ℝ := fun t ↦ P.eval (Real.log t) +
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (i : ℝ) * (Real.log t) ^ (i - 1)
    have hderiv : ∀ t ∈ Set.Icc y x, HasDerivAt g (g' t) t := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le hy_pos ht.1
      have hP_deriv : HasDerivAt (fun s : ℝ ↦ P.eval (Real.log s))
          (∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * ((i : ℝ) * (Real.log t) ^ (i - 1) * t⁻¹)) t := by
        rw [show (fun s : ℝ ↦ P.eval (Real.log s)) =
            fun s ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (Real.log s) ^ i from
          by ext s; rw [Polynomial.eval_eq_sum_range]]
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        rcases i with _ | k
        · simpa using hasDerivAt_const t (P.coeff 0)
        · refine (((Real.hasDerivAt_log ht0.ne').pow (k + 1)).const_mul
            (P.coeff (k + 1))).congr_deriv ?_
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      refine ((hasDerivAt_id t).mul hP_deriv).congr_deriv ?_
      dsimp only [g']; rw [one_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [id_eq]; field_simp [ht0.ne']
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hy_lt_x
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg ((hy2.trans hc.1.le).trans' (by norm_num))
    have hlogc_le : Real.log c ≤ Real.log x :=
      Real.log_le_log (by linarith [hy2.trans hc.1.le]) hc.2.le
    have hpow_le : ∀ {k : ℕ}, k ≤ M - 1 →
        (Real.log c) ^ k ≤ L₀ ^ (M - 1) * (Real.log x) ^ (M - 1) :=
      fun hk ↦ (pow_le_pow_left₀ hlogc_nn hlogc_le _).trans (log_pow_le_const_mul_log_pow hk hx)
    have hg'_bd : |g' c| ≤ C_P * (Real.log x) ^ (M - 1) := by
      have h1 : |P.eval (Real.log c)| ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
          |P.coeff i| * (L₀ ^ (M - 1) * (Real.log x) ^ (M - 1)) := by
        rw [Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, abs_pow, abs_of_nonneg hlogc_nn]
        exact mul_le_mul_of_nonneg_left
          (hpow_le ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hP)) (abs_nonneg _)
      have h2 : |∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * (i : ℝ) * (Real.log c) ^ (i - 1)| ≤
          ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * (i : ℝ) * (L₀ ^ (M - 1) * (Real.log x) ^ (M - 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i), abs_pow,
          abs_of_nonneg hlogc_nn]
        exact mul_le_mul_of_nonneg_left (hpow_le ((Nat.sub_le i 1).trans
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hP))) (by positivity)
      calc |g' c|
          ≤ |P.eval (Real.log c)| + |∑ i ∈ Finset.range (P.natDegree + 1),
              P.coeff i * (i : ℝ) * (Real.log c) ^ (i - 1)| := abs_add_le _ _
        _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1),
              |P.coeff i| * (1 + (i : ℝ)) * L₀ ^ (M - 1)) * (Real.log x) ^ (M - 1) :=
            (add_le_add h1 h2).trans_eq (by
              rw [← Finset.sum_add_distrib, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring)
        _ ≤ C_P * (Real.log x) ^ (M - 1) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_P]; linarith) (pow_nonneg hlogx_nn _)
    have hsub_le : x - y ≤ x * Δ := by
      dsimp only [y]; rw [show x - x * Real.exp (-u) = x * (1 - Real.exp (-u)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (by linarith)
    change |g x - g y| ≤ C_P * (x * Δ * (Real.log x) ^ (M - 1))
    rw [show g x - g y = g' c * (x - y) by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr
      hy_lt_x.ne')], abs_mul, abs_of_pos (sub_pos.mpr hy_lt_x)]
    exact (mul_le_mul hg'_bd hsub_le (sub_nonneg.mpr hy_lt_x.le) (by positivity)).trans_eq (by ring)

/-- **Short-interval majorant for `divisorPow (M : ℝ)`**:
for every integer `M ≥ 1`, there exists `C > 0` such that for all `x ≥ 2`, `0 ≤ Δ ≤ 1 / 2`,
and `0 ≤ u ≤ Δ`,
`∑ n ∈ Finset.Ioc ⌊x * Real.exp (-u)⌋₊ ⌊x⌋₊, divisorPow (M : ℝ) n ≤
  C * (x * Δ * (Real.log x) ^ (M - 1) + x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M)`. -/
theorem exists_sum_Ioc_divisorPow_natCast_le (M : ℕ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x Δ u : ℝ, 2 ≤ x → 0 ≤ Δ → Δ ≤ 1 / 2 → 0 ≤ u → u ≤ Δ →
      (∑ n ∈ Finset.Ioc ⌊x * Real.exp (-u)⌋₊ ⌊x⌋₊, divisorPow (M : ℝ) n) ≤
        C * (x * Δ * (Real.log x) ^ (M - 1) +
          x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M) := by
  obtain ⟨P, hP, C₀, hC₀, hbound⟩ := exists_polynomial_sum_Icc_divisorPow_natCast_sub_le M hM
  obtain ⟨C_P, hC_P, hMVT⟩ := poly_mul_log_mvt_bound M P hP
  let S_M : ℝ → ℝ := fun z ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, divisorPow (M : ℝ) n
  let L₀ : ℝ := (Real.log 2)⁻¹
  let C : ℝ := max C_P (max (2 * C₀) (S_M 6 * L₀ ^ M))
  have hS_nn : ∀ z : ℝ, 0 ≤ S_M z := fun z ↦
    Finset.sum_nonneg fun n _ ↦ divisorPow_nonneg (Nat.cast_nonneg M) n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := hC_P.trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun x Δ u hx hΔ0 hΔ_half hu0 huΔ ↦ ?_⟩
  let y : ℝ := x * Real.exp (-u)
  have hy_pos : 0 < y := mul_pos (by linarith) (Real.exp_pos (-u))
  have hy_le_x : y ≤ x :=
    mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by linarith))
  have hIoc_eq : ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, divisorPow (M : ℝ) n = S_M x - S_M y := by
    have hunion : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊ := by
      have hfl : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hy_le_x
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    dsimp only [S_M]; rw [hunion, Finset.sum_union hdisj]; ring
  have hx_rpow_nn : 0 ≤ x ^ (1 - (1 / 2 : ℝ) ^ M) := Real.rpow_nonneg (by linarith) _
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmain_nn : 0 ≤ x * Δ * (Real.log x) ^ (M - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hΔ0) (pow_nonneg hlogx_nn (M - 1))
  have hrem_nn : 0 ≤ x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M :=
    mul_nonneg hx_rpow_nn (pow_nonneg hlogx_nn M)
  rw [hIoc_eq]
  rcases lt_or_ge y 2 with hy2 | hy2
  · have hx_lt_6 : x ≤ 6 := by
      have h2 : x * Real.exp (-(1 / 2 : ℝ)) < 2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)).trans_lt hy2
      have h4 : Real.exp (1 / 2 : ℝ) < 3 :=
        (Real.exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_lt
          (by linarith [Real.exp_one_lt_d9])
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h2; linarith
    have hx_rpow1 : 1 ≤ x ^ (1 - (1 / 2 : ℝ) ^ M) := Real.one_le_rpow (by linarith)
      (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := M)])
    have hlog_ge1 : 1 ≤ L₀ ^ M * (Real.log x) ^ M := by
      rw [← mul_pow]; refine one_le_pow₀ ?_
      dsimp only [L₀]; rw [inv_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log zero_lt_two hx
    have hC_ge : S_M 6 * L₀ ^ M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc S_M x - S_M y
        ≤ S_M 6 := (by linarith [hS_nn y] : S_M x - S_M y ≤ S_M x).trans
          (monotone_sum_Icc_divisorPow M hx_lt_6)
      _ ≤ (S_M 6 * L₀ ^ M) * (x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M) :=
          (le_mul_of_one_le_right (hS_nn 6)
            (one_le_mul_of_one_le_of_one_le hx_rpow1 hlog_ge1)).trans_eq (by ring)
      _ ≤ C * (x * Δ * (Real.log x) ^ (M - 1) + x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M) :=
          (mul_le_mul_of_nonneg_right hC_ge hrem_nn).trans
            (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
  · have hθ_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ M := by
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := M)]
    have hRy_le : y ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log y) ^ M ≤
        x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M :=
      mul_le_mul (Real.rpow_le_rpow hy_pos.le hy_le_x hθ_nn)
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hy_pos hy_le_x) M)
        (pow_nonneg (Real.log_nonneg (by linarith)) M) hx_rpow_nn
    let g : ℝ → ℝ := fun t ↦ t * P.eval (Real.log t)
    have hC_P_le : C_P ≤ C := le_max_left _ _
    have h2C₀_le : 2 * C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hbd1 : |S_M x - g x| ≤ C₀ * (x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M) :=
      (hbound x hx).trans_eq (mul_assoc _ _ _)
    have hbd2 : |S_M y - g y| ≤ C₀ * (x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M) :=
      (hbound y hy2).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRy_le hC₀.le)
    have hmvt := hMVT x Δ u hx hΔ0 hu0 huΔ hy2
    have htri : S_M x - S_M y ≤ C_P * (x * Δ * (Real.log x) ^ (M - 1)) +
        (2 * C₀) * (x ^ (1 - (1 / 2 : ℝ) ^ M) * (Real.log x) ^ M) := by
      rw [show S_M x - S_M y = (g x - g y) + ((S_M x - g x) - (S_M y - g y)) by ring]
      linarith [le_abs_self (g x - g y), le_abs_self ((S_M x - g x) - (S_M y - g y)),
        abs_sub (S_M x - g x) (S_M y - g y)]
    exact htri.trans ((add_le_add (mul_le_mul_of_nonneg_right hC_P_le hmain_nn)
      (mul_le_mul_of_nonneg_right h2C₀_le hrem_nn)).trans_eq (by ring))

end ArithmeticFunction
