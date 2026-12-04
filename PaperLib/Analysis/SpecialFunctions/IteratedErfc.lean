module

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Iterated Integrals of the Complementary Error Function

This module defines the iterated integrals of the complementary error function
$\mathfrak{I}^n\mathrm{erfc}(z)$ for $n \in \mathbb{Z}$ and $z \in \mathbb{R}$, with
$\mathfrak{I}^{-1}\mathrm{erfc}(z) = \frac{2}{\sqrt{\pi}} e^{-z^2}$,
$\mathfrak{I}^{0}\mathrm{erfc}(z) = \mathrm{erfc}(z)$,
$\mathfrak{I}^{n}\mathrm{erfc}(z) = \int_z^\infty \mathfrak{I}^{n-1}\mathrm{erfc}(t)\,dt$ for
$n \ge 1$, and totalization $0$ for $n < -1$.

## Main declarations

* `Real.iteratedErfc`, `Real.iteratedErfc_def`, `Real.iteratedErfc_lt_neg_one`,
  `Real.iteratedErfc_neg_one`, `Real.iteratedErfc_zero`, `Real.iteratedErfc_succ`,
  `Real.iteratedErfc_one`, `Real.iteratedErfc_two`: definition and basic reductions.
* `Real.continuous_iteratedErfc`, `Real.integrableOn_iteratedErfc_Ioi`,
  `Real.iteratedErfc_pos`, `Real.iteratedErfc_nonneg`, `Real.strictAnti_iteratedErfc`,
  `Real.tendsto_iteratedErfc_atTop`, `Real.hasDerivAt_iteratedErfc`,
  `Real.deriv_iteratedErfc`, `Real.differentiable_iteratedErfc`,
  `Real.contDiff_iteratedErfc`: integrability, positivity, monotonicity, decay, and `C^∞` calculus.
* `Real.iteratedErfc_recurrence`, `Real.iteratedErfc_ode`, `Real.iteratedErfc_at_zero`:
  three-term recurrence, second-order ODE, and Gamma evaluation at `0`.
* `Real.iteratedErfc_rodrigues`, `Real.iteratedErfc_eq_hermite`:
  Rodrigues differentiation formula and `PaperLib.Polynomial.physicistsHermite` representation.
* `Real.iteratedErfc_eq_confluentHypergeometric`:
  representation via `SpecialFunctions.confluentHypergeometric`.
* `Real.iteratedErfc_one_zero`, `Real.iteratedErfc_two_zero`,
  `Real.not_strictAnti_iteratedErfc_neg_one`: concrete evaluations and sharpness witnesses.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat NNReal Topology

namespace Real

private lemma hasDerivAt_exp_neg_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
  simpa [mul_assoc] using ((hasDerivAt_pow 2 t).fun_neg.exp).congr_deriv (by ring)

/-! ### 1. Definition and Basic Reductions -/

/-- The `n`-th iterated integral of the complementary error function `erfc` for `n : ℤ` and
`z : ℝ`, equal to `(2 / √π) * exp (-z ^ 2)` at `n = -1`, `TauCeti.Real.erfc z` at `n = 0`,
`∫ t in Set.Ioi z, iteratedErfc (n - 1) t` for `n ≥ 1`, and totalized to `0` for `n < -1`. -/
def iteratedErfc (n : ℤ) (z : ℝ) : ℝ :=
  if -1 ≤ n then
    (fun f x ↦ ∫ t in Set.Ioi x, f t)^[(n + 1).toNat]
      (fun t ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) z
  else 0

/-- Defining formula for `Real.iteratedErfc`. -/
theorem iteratedErfc_def (n : ℤ) (z : ℝ) :
    iteratedErfc n z =
      if -1 ≤ n then
        (fun f x ↦ ∫ t in Set.Ioi x, f t)^[(n + 1).toNat]
          (fun t ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) z
      else 0 := by
  unfold iteratedErfc; rfl

/-- For `n < -1`, `Real.iteratedErfc n z` vanishes by totalization. -/
@[simp]
theorem iteratedErfc_lt_neg_one {n : ℤ} (hn : n < -1) (z : ℝ) : iteratedErfc n z = 0 := by
  simp [iteratedErfc_def, not_le.mpr hn]

/-- Base value at order `n = -1`: `iteratedErfc (-1) z = (2 / √π) * exp (-z ^ 2)`. -/
@[simp]
theorem iteratedErfc_neg_one (z : ℝ) :
    iteratedErfc (-1) z = 2 / Real.sqrt Real.pi * Real.exp (-z ^ 2) := by
  simp [iteratedErfc_def]

/-- Half-line integral recurrence for `n ≥ -1`:
`iteratedErfc (n + 1) z = ∫ t in Set.Ioi z, iteratedErfc n t`. -/
@[simp]
theorem iteratedErfc_succ {n : ℤ} (hn : -1 ≤ n) (z : ℝ) :
    iteratedErfc (n + 1) z = ∫ t in Set.Ioi z, iteratedErfc n t := by
  have hn1 : -1 ≤ n + 1 := by omega
  have hto : (n + 1 + 1).toNat = (n + 1).toNat + 1 := by omega
  rw [iteratedErfc_def, ite_eq_left_iff.mpr (by omega), hto, Function.iterate_succ_apply']
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [iteratedErfc_def, ite_eq_left_iff.mpr (by omega)]

/-- Order-zero evaluation: `iteratedErfc 0 z = TauCeti.Real.erfc z`. -/
@[simp]
theorem iteratedErfc_zero (z : ℝ) : iteratedErfc 0 z = TauCeti.Real.erfc z := by
  rw [show (0 : ℤ) = -1 + 1 by norm_num, iteratedErfc_succ (le_refl _)]
  have hderiv : ∀ t ∈ Set.Ici z,
      HasDerivAt (fun u ↦ -TauCeti.Real.erfc u)
        (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) t := fun t _ ↦ by
    simpa using (TauCeti.Real.hasDerivAt_erfc t).fun_neg
  have hint : IntegrableOn (fun t : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2))
      (Set.Ioi z) := by
    simpa using ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul _).integrableOn
  have htop : Tendsto (fun u ↦ -TauCeti.Real.erfc u) atTop (𝓝 0) := by
    simpa using TauCeti.Real.tendsto_erfc_atTop.neg
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop

/-! ### 2. Gaussian Tail Bounds, Integrability, Positivity, and Regularity -/

private lemma iteratedErfc_nat_props (k : ℕ) :
    Continuous (iteratedErfc ((k : ℤ) - 1)) ∧
      (∀ a : ℝ, IntegrableOn (iteratedErfc ((k : ℤ) - 1)) (Set.Ioi a)) ∧
      (∀ z : ℝ, 0 < iteratedErfc ((k : ℤ) - 1) z) ∧
      (∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧
        ∀ z : ℝ, 0 ≤ z → iteratedErfc ((k : ℤ) - 1) z ≤ C * Real.exp (-a * z ^ 2)) := by
  induction k with
  | zero =>
    have hfun : iteratedErfc ((0 : ℕ) - 1 : ℤ) =
        fun z : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-z ^ 2) := by ext z; simp
    rw [hfun]
    refine ⟨by fun_prop, fun a ↦ ?_, fun z ↦ by positivity,
      ⟨2 / Real.sqrt Real.pi, 1, by positivity, one_pos, fun z _ ↦ by simp⟩⟩
    simpa using ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul _).integrableOn
  | succ k ih =>
    rcases ih with ⟨hg_cont, hg_int, hg_pos, C, a, hC, ha, hg_le⟩
    set g : ℝ → ℝ := iteratedErfc ((k : ℤ) - 1)
    have hk1 : -1 ≤ (k : ℤ) - 1 := by omega
    have hg_succ : ∀ z : ℝ, iteratedErfc (((k + 1 : ℕ) : ℤ) - 1) z = ∫ t in Set.Ioi z, g t := by
      intro z; rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 1 + 1 by push_cast; ring,
        iteratedErfc_succ hk1 z]
    have hdiff : Differentiable ℝ (iteratedErfc (((k + 1 : ℕ) : ℤ) - 1)) := fun z ↦
      ((hg_int (z - 1)).hasDerivAt_integral_Ioi hg_cont.continuousAt
        (sub_one_lt z)).congr_of_eventuallyEq (Eventually.of_forall hg_succ) |>.differentiableAt
    have hcont : Continuous (iteratedErfc (((k + 1 : ℕ) : ℤ) - 1)) := hdiff.continuous
    have hpos : ∀ z : ℝ, 0 < iteratedErfc (((k + 1 : ℕ) : ℤ) - 1) z := by
      intro z; rw [hg_succ z]
      have hIoc_pos : 0 < ∫ t in z..(z + 1), g t :=
        intervalIntegral.integral_pos (lt_add_one z) hg_cont.continuousOn
          (fun t _ ↦ (hg_pos t).le) ⟨z, left_mem_Icc.mpr (by linarith), hg_pos z⟩
      rw [intervalIntegral.integral_of_le (lt_add_one z).le] at hIoc_pos
      exact lt_of_lt_of_le hIoc_pos (MeasureTheory.setIntegral_mono_set (hg_int z)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ (hg_pos t).le)
        Set.Ioc_subset_Ioi_self.eventuallySubset)
    set a' : ℝ := a / 2
    have ha' : 0 < a' := half_pos ha
    have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-a' * t ^ 2)) :=
      integrable_exp_neg_mul_sq ha'
    set C' : ℝ := C * ∫ t : ℝ, Real.exp (-a' * t ^ 2)
    have hC' : 0 ≤ C' := mul_nonneg hC (integral_nonneg fun t ↦ (Real.exp_pos _).le)
    have hle : ∀ z : ℝ, 0 ≤ z →
        iteratedErfc (((k + 1 : ℕ) : ℤ) - 1) z ≤ C' * Real.exp (-a' * z ^ 2) := by
      intro z hz; rw [hg_succ z]
      have hpt : ∀ t ∈ Set.Ioi z,
          g t ≤ (C * Real.exp (-a' * z ^ 2)) * Real.exp (-a' * t ^ 2) := by
        intro t (ht : z < t)
        have htz : 0 ≤ t := hz.trans ht.le
        have hsq : z ^ 2 ≤ t ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hz, abs_of_nonneg htz]; exact ht.le)
        have hexp_le :
            Real.exp (-a * t ^ 2) ≤ Real.exp (-a' * z ^ 2) * Real.exp (-a' * t ^ 2) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have ha2 : a = a' + a' := by dsimp only [a']; ring
          nlinarith
        exact (hg_le t htz).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le hC)
      have hint_mono := MeasureTheory.setIntegral_mono_on (hg_int z)
        ((hexp_int.const_mul _).integrableOn) measurableSet_Ioi hpt
      rw [MeasureTheory.integral_const_mul] at hint_mono
      have hle_full := MeasureTheory.setIntegral_le_integral (s := Set.Ioi z) hexp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      calc
        ∫ t in Set.Ioi z, g t
          ≤ (C * Real.exp (-a' * z ^ 2)) * ∫ t in Set.Ioi z, Real.exp (-a' * t ^ 2) := hint_mono
        _ ≤ (C * Real.exp (-a' * z ^ 2)) * ∫ t : ℝ, Real.exp (-a' * t ^ 2) :=
            mul_le_mul_of_nonneg_left hle_full (mul_nonneg hC (Real.exp_pos _).le)
        _ = C' * Real.exp (-a' * z ^ 2) := by dsimp only [C']; ring
    have hint : ∀ b : ℝ, IntegrableOn (iteratedErfc (((k + 1 : ℕ) : ℤ) - 1)) (Set.Ioi b) := by
      intro b; set M : ℝ := max b 0
      have hIoc : IntegrableOn (iteratedErfc (((k + 1 : ℕ) : ℤ) - 1)) (Set.Ioc b M) :=
        hcont.integrableOn_Ioc
      have hIoi : IntegrableOn (iteratedErfc (((k + 1 : ℕ) : ℤ) - 1)) (Set.Ioi M) := by
        refine (hexp_int.const_mul C').integrableOn.mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : M < t)
        rw [Real.norm_of_nonneg (hpos t).le]
        exact hle t ((le_max_right b 0).trans ht.le)
      exact (hIoc.union hIoi).mono_set Set.Ioi_subset_Ioc_union_Ioi
    exact ⟨hcont, hint, hpos, C', a', hC', ha', hle⟩

/-- `Real.iteratedErfc n` is continuous on `ℝ` for every `n : ℤ`. -/
@[fun_prop]
theorem continuous_iteratedErfc (n : ℤ) : Continuous (iteratedErfc n) := by
  rcases lt_or_ge n (-1) with hn | hn
  · have hzero : iteratedErfc n = fun _ ↦ 0 := funext (iteratedErfc_lt_neg_one hn)
    rw [hzero]; exact continuous_const
  · have hk : ((n + 1).toNat : ℤ) - 1 = n := by omega
    rw [← hk]; exact (iteratedErfc_nat_props (n + 1).toNat).1

/-- `Real.iteratedErfc n` is Lebesgue integrable on `(a, ∞)` for every `n : ℤ` and `a : ℝ`. -/
theorem integrableOn_iteratedErfc_Ioi (n : ℤ) (a : ℝ) :
    IntegrableOn (iteratedErfc n) (Set.Ioi a) := by
  rcases lt_or_ge n (-1) with hn | hn
  · have hzero : iteratedErfc n = fun _ ↦ 0 := funext (iteratedErfc_lt_neg_one hn)
    rw [hzero]; exact integrableOn_zero
  · have hk : ((n + 1).toNat : ℤ) - 1 = n := by omega
    rw [← hk]; exact (iteratedErfc_nat_props (n + 1).toNat).2.1 a

/-- Strict positivity of `Real.iteratedErfc n z` for all `n ≥ -1` and `z : ℝ`. -/
theorem iteratedErfc_pos {n : ℤ} (hn : -1 ≤ n) (z : ℝ) : 0 < iteratedErfc n z := by
  have hk : ((n + 1).toNat : ℤ) - 1 = n := by omega
  rw [← hk]; exact (iteratedErfc_nat_props (n + 1).toNat).2.2.1 z

/-- Nonnegativity of `Real.iteratedErfc n z` for all `n : ℤ` and `z : ℝ`. -/
theorem iteratedErfc_nonneg (n : ℤ) (z : ℝ) : 0 ≤ iteratedErfc n z := by
  rcases lt_or_ge n (-1) with hn | hn
  · rw [iteratedErfc_lt_neg_one hn]
  · exact (iteratedErfc_pos hn z).le

private lemma tendsto_pow_mul_iteratedErfc_atTop (n : ℤ) (m : ℕ) :
    Tendsto (fun z : ℝ ↦ z ^ m * iteratedErfc n z) atTop (𝓝 0) := by
  rcases lt_or_ge n (-1) with hn | hn
  · exact tendsto_const_nhds.congr'
      (Eventually.of_forall fun z ↦ by simp [iteratedErfc_lt_neg_one hn])
  · have hk : ((n + 1).toNat : ℤ) - 1 = n := by omega
    obtain ⟨C, a, hC, ha, hle⟩ := (iteratedErfc_nat_props (n + 1).toNat).2.2.2
    rw [hk] at hle
    have hbase : Tendsto (fun z : ℝ ↦ C * a⁻¹ ^ m * ((a * z) ^ m * Real.exp (-(a * z))))
        atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (tendsto_id.const_mul_atTop ha)
      simpa using h1.const_mul (C * a⁻¹ ^ m)
    refine squeeze_zero_norm' ?_ hbase
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
    have hz0 : 0 ≤ z := zero_le_one.trans hz1
    have hz_sq : z ≤ z ^ 2 := by nlinarith
    have hexp : Real.exp (-a * z ^ 2) ≤ Real.exp (-(a * z)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz0 m) (iteratedErfc_nonneg n z))]
    calc
      z ^ m * iteratedErfc n z
        ≤ z ^ m * (C * Real.exp (-a * z ^ 2)) :=
            mul_le_mul_of_nonneg_left (hle z hz0) (pow_nonneg hz0 m)
      _ ≤ z ^ m * (C * Real.exp (-(a * z))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) (pow_nonneg hz0 m)
      _ = C * a⁻¹ ^ m * ((a * z) ^ m * Real.exp (-(a * z))) := by
            rw [mul_pow, inv_pow]; field_simp [ha.ne']

/-- Limit at `+∞`: `Real.iteratedErfc n z → 0` as `z → +∞` for every `n : ℤ`. -/
theorem tendsto_iteratedErfc_atTop (n : ℤ) : Tendsto (iteratedErfc n) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_iteratedErfc_atTop n 0

/-- Derivative of `Real.iteratedErfc n` for `n ≥ 0`:
`(d/dz) iteratedErfc n z = -iteratedErfc (n - 1) z`. -/
theorem hasDerivAt_iteratedErfc {n : ℤ} (hn : 0 ≤ n) (z : ℝ) :
    HasDerivAt (iteratedErfc n) (-iteratedErfc (n - 1) z) z := by
  rcases eq_or_lt_of_le hn with rfl | hn_pos
  · refine ((TauCeti.Real.hasDerivAt_erfc z).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ iteratedErfc_zero t)).congr_deriv ?_
    simp [iteratedErfc_neg_one]
  · have hm : -1 ≤ n - 1 := by omega
    have hhd := (integrableOn_iteratedErfc_Ioi (n - 1) (z - 1)).hasDerivAt_integral_Ioi
      (continuous_iteratedErfc (n - 1)).continuousAt (sub_one_lt z)
    refine hhd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    rw [show n = (n - 1) + 1 by omega, iteratedErfc_succ hm t, sub_add_cancel]

/-- `deriv` form of the derivative of `Real.iteratedErfc n` for `n ≥ 0`. -/
theorem deriv_iteratedErfc {n : ℤ} (hn : 0 ≤ n) :
    deriv (iteratedErfc n) = fun z ↦ -iteratedErfc (n - 1) z :=
  funext fun z ↦ (hasDerivAt_iteratedErfc hn z).deriv

/-- `Real.iteratedErfc n` is differentiable on `ℝ` for every `n : ℤ`. -/
theorem differentiable_iteratedErfc (n : ℤ) : Differentiable ℝ (iteratedErfc n) := by
  rcases lt_or_ge n 0 with hn | hn
  · rcases lt_or_eq_of_le (by omega : n ≤ -1) with hlt | rfl
    · have hzero : iteratedErfc n = fun _ ↦ 0 := funext (iteratedErfc_lt_neg_one hlt)
      rw [hzero]; exact differentiable_const 0
    · have hneg1 : iteratedErfc (-1) = fun z ↦ 2 / Real.sqrt Real.pi * Real.exp (-z ^ 2) :=
        funext iteratedErfc_neg_one
      rw [hneg1]; fun_prop
  · exact fun z ↦ (hasDerivAt_iteratedErfc hn z).differentiableAt

/-- `Real.iteratedErfc n` is `C^∞` on `ℝ` for every `n : ℤ`. -/
theorem contDiff_iteratedErfc (n : ℤ) : ContDiff ℝ ∞ (iteratedErfc n) := by
  rcases lt_or_ge n (-1) with hn | hn
  · have hzero : iteratedErfc n = fun _ ↦ 0 := funext (iteratedErfc_lt_neg_one hn)
    rw [hzero]; exact contDiff_const
  · have hnat : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedErfc ((k : ℤ) - 1)) := by
      intro k; induction k with
      | zero =>
        have hneg1 : iteratedErfc ((0 : ℕ) - 1 : ℤ) =
            fun z ↦ 2 / Real.sqrt Real.pi * Real.exp (-z ^ 2) := by ext z; simp
        rw [hneg1]; fun_prop
      | succ k ih =>
        rw [contDiff_infty_iff_deriv]
        refine ⟨differentiable_iteratedErfc _, ?_⟩
        rw [deriv_iteratedErfc (by omega),
          show ((k + 1 : ℕ) : ℤ) - 1 - 1 = (k : ℤ) - 1 by push_cast; ring]
        exact ih.neg
    have hk : ((n + 1).toNat : ℤ) - 1 = n := by omega
    rw [← hk]; exact hnat (n + 1).toNat

/-- For every `n ≥ 0`, `Real.iteratedErfc n` is strictly decreasing on `ℝ`. -/
theorem strictAnti_iteratedErfc {n : ℤ} (hn : 0 ≤ n) : StrictAnti (iteratedErfc n) :=
  strictAnti_of_hasDerivAt_neg (hasDerivAt_iteratedErfc hn) fun z ↦
    neg_lt_zero.mpr (iteratedErfc_pos (by omega) z)

/-! ### 3. Low-Order Evaluations, Three-Term Recurrence, ODE, and Zero Values -/

/-- Explicit formula at order `n = 1`:
`iteratedErfc 1 z = exp (-z ^ 2) / √π - z * TauCeti.Real.erfc z`. -/
@[simp]
theorem iteratedErfc_one (z : ℝ) :
    iteratedErfc 1 z = Real.exp (-z ^ 2) / Real.sqrt Real.pi - z * TauCeti.Real.erfc z := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-t ^ 2) / Real.sqrt Real.pi - t * TauCeti.Real.erfc t)
  have hderiv : ∀ t ∈ Set.Ici z, HasDerivAt F (TauCeti.Real.erfc t) t := fun t _ ↦ by
    have h1 := (hasDerivAt_exp_neg_sq t).div_const (Real.sqrt Real.pi)
    have h2 := (hasDerivAt_id' t).fun_mul (TauCeti.Real.hasDerivAt_erfc t)
    exact (h1.fun_sub h2).fun_neg.congr_deriv (by ring)
  have hint : IntegrableOn TauCeti.Real.erfc (Set.Ioi z) :=
    (integrableOn_iteratedErfc_Ioi 0 z).congr_fun (fun t _ ↦ iteratedErfc_zero t) measurableSet_Ioi
  have htop : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) / Real.sqrt Real.pi) atTop (𝓝 0) := by
      have h1 := (tendsto_iteratedErfc_atTop (-1)).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h1
      exact h1.congr fun t ↦ by rw [iteratedErfc_neg_one]; ring
    have h2 : Tendsto (fun t : ℝ ↦ t * TauCeti.Real.erfc t) atTop (𝓝 0) := by
      simpa [iteratedErfc_zero] using tendsto_pow_mul_iteratedErfc_atTop 0 1
    simpa [F] using (hexp.sub h2).neg
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [show (1 : ℤ) = 0 + 1 by norm_num, iteratedErfc_succ (by norm_num),
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ iteratedErfc_zero t, heq]
  dsimp only [F]; ring

/-- Explicit formula at order `n = 2`:
`iteratedErfc 2 z = ((2 * z ^ 2 + 1) * TauCeti.Real.erfc z - 2 * z * exp (-z ^ 2) / √π) / 4`. -/
@[simp]
theorem iteratedErfc_two (z : ℝ) :
    iteratedErfc 2 z =
      ((2 * z ^ 2 + 1) * TauCeti.Real.erfc z -
        2 * z * Real.exp (-z ^ 2) / Real.sqrt Real.pi) / 4 := by
  let F : ℝ → ℝ := fun t ↦
    -((2 * t ^ 2 + 1) * TauCeti.Real.erfc t - 2 * t * Real.exp (-t ^ 2) / Real.sqrt Real.pi) / 4
  have hderiv : ∀ t ∈ Set.Ici z, HasDerivAt F (iteratedErfc 1 t) t := fun t _ ↦ by
    have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2 + 1) (4 * t) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul 2).fun_add (hasDerivAt_const t 1)).congr_deriv
        (by ring)
    have h1 := hpoly.fun_mul (TauCeti.Real.hasDerivAt_erfc t)
    have h2 := (((hasDerivAt_id' t).const_mul 2).fun_mul (hasDerivAt_exp_neg_sq t)).div_const
      (Real.sqrt Real.pi)
    refine ((h1.fun_sub h2).fun_neg.div_const 4).congr_deriv ?_
    rw [iteratedErfc_one]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (2 * t ^ 2 + 1) * TauCeti.Real.erfc t) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ ↦ 2 * (t ^ 2 * iteratedErfc 0 t)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_mul_iteratedErfc_atTop 0 2).const_mul 2
      simpa [iteratedErfc_zero, add_mul, mul_assoc] using hsq.add (tendsto_iteratedErfc_atTop 0)
    have h2 : Tendsto (fun t : ℝ ↦ 2 * t * Real.exp (-t ^ 2) / Real.sqrt Real.pi)
        atTop (𝓝 0) := by
      have ht := (tendsto_pow_mul_iteratedErfc_atTop (-1) 1).const_mul 1
      rw [mul_zero] at ht
      exact ht.congr fun t ↦ by rw [iteratedErfc_neg_one]; ring
    simpa [F] using ((h1.sub h2).neg).div_const 4
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_iteratedErfc_Ioi 1 z) htop
  rw [show (2 : ℤ) = 1 + 1 by norm_num, iteratedErfc_succ (by norm_num), heq]
  dsimp only [F]; ring

/-- **Three-term recurrence for `Real.iteratedErfc`**: for every `n ≥ 1` and `z : ℝ`,
`2 * n * iteratedErfc n z + 2 * z * iteratedErfc (n - 1) z - iteratedErfc (n - 2) z = 0`. -/
theorem iteratedErfc_recurrence {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    2 * (n : ℝ) * iteratedErfc n z + 2 * z * iteratedErfc (n - 1 : ℤ) z -
      iteratedErfc (n - 2 : ℤ) z = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m generalizing z with
  | zero =>
    norm_num [iteratedErfc_one, iteratedErfc_zero, iteratedErfc_neg_one]; ring
  | succ m ih =>
    rw [Nat.succ_eq_add_one] at ih ⊢
    let R : ℝ → ℝ := fun t ↦
      2 * ((m + 2 : ℕ) : ℝ) * iteratedErfc (m + 2 : ℕ) t +
        2 * t * iteratedErfc ((m + 1 : ℕ) : ℤ) t - iteratedErfc (m : ℤ) t
    have hR_deriv : ∀ t : ℝ, HasDerivAt R 0 t := by
      intro t
      have hd1 := (hasDerivAt_iteratedErfc (n := ((m + 2 : ℕ) : ℤ)) (by positivity) t).congr_deriv
        (by rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring])
      have hd2 := (hasDerivAt_iteratedErfc (n := ((m + 1 : ℕ) : ℤ)) (by positivity) t).congr_deriv
        (by rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring])
      have hd3 := (hasDerivAt_iteratedErfc (n := (m : ℤ)) (by positivity) t).congr_deriv
        (by rw [show (m : ℤ) - 1 = ((m + 1 : ℕ) - 2 : ℤ) by push_cast; ring])
      have hmid := ((hasDerivAt_id' t).const_mul 2).fun_mul hd2
      refine (((hd1.const_mul _).fun_add hmid).fun_sub hd3).congr_deriv ?_
      have hih := ih t
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring] at hih
      push_cast at hih ⊢; linear_combination -hih
    have hR_const : ∀ t : ℝ, R t = R 0 :=
      fun t ↦ is_const_of_deriv_eq_zero (fun u ↦ (hR_deriv u).differentiableAt)
        (fun u ↦ (hR_deriv u).deriv) t 0
    have hR_lim : Tendsto R atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ 2 * ((m + 2 : ℕ) : ℝ) * iteratedErfc (m + 2 : ℕ) t)
          atTop (𝓝 0) := by
        simpa using (tendsto_iteratedErfc_atTop (m + 2 : ℕ)).const_mul _
      have h2 : Tendsto (fun t : ℝ ↦ 2 * t * iteratedErfc ((m + 1 : ℕ) : ℤ) t)
          atTop (𝓝 0) := by
        simpa [mul_assoc] using (tendsto_pow_mul_iteratedErfc_atTop ((m + 1 : ℕ) : ℤ) 1).const_mul 2
      simpa [R] using (h1.add h2).sub (tendsto_iteratedErfc_atTop (m : ℤ))
    have hR0 : R 0 = 0 :=
      tendsto_nhds_unique ((tendsto_const_nhds (x := R 0)).congr fun t ↦ (hR_const t).symm) hR_lim
    have hRz : R z = 0 := (hR_const z).trans hR0
    dsimp only [R] at hRz
    rw [show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) from rfl,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring]
    exact hRz

/-- **Second-order differential equation for `Real.iteratedErfc`**: for every `n : ℕ` and
`z : ℝ`,
`deriv (deriv (iteratedErfc n)) z + 2 * z * deriv (iteratedErfc n) z -`
`2 * n * iteratedErfc n z = 0`.
-/
theorem iteratedErfc_ode (n : ℕ) (z : ℝ) :
    deriv (deriv (iteratedErfc n)) z + 2 * z * deriv (iteratedErfc n) z -
      2 * (n : ℝ) * iteratedErfc n z = 0 := by
  rw [deriv_iteratedErfc (by positivity)]
  cases n with
  | zero =>
    have hneg : (fun u : ℝ ↦ -iteratedErfc ((0 : ℕ) - 1 : ℤ) u) =
        fun u ↦ -(2 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) := by
      ext u; simp
    rw [hneg, ((hasDerivAt_exp_neg_sq z).const_mul (-(2 / Real.sqrt Real.pi))).deriv]
    simp; ring
  | succ m =>
    have hd2 := (hasDerivAt_iteratedErfc (n := ((m + 1 : ℕ) : ℤ) - 1) (by omega) z).fun_neg
    rw [hd2.deriv, show ((m + 1 : ℕ) : ℤ) - 1 - 1 = ((m + 1 : ℕ) - 2 : ℤ) by push_cast; ring]
    linear_combination -(iteratedErfc_recurrence (Nat.succ_pos m) z)

/-- Evaluation at the origin: for every `n : ℕ`,
`iteratedErfc n 0 = Real.Gamma ((n + 1) / 2) / (√π * n!)`. -/
theorem iteratedErfc_at_zero (n : ℕ) :
    iteratedErfc n 0 = Real.Gamma (((n : ℝ) + 1) / 2) / (Real.sqrt Real.pi * (n ! : ℝ)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show ((0 : ℕ) : ℤ) = 0 from Nat.cast_zero, iteratedErfc_zero, TauCeti.Real.erfc_zero,
      show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero, zero_add, Real.Gamma_one_half_eq,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_self hpi]
  | one => simp [Real.Gamma_one]
  | more n ih1 _ =>
    have hrec := iteratedErfc_recurrence (n := n + 2) (by omega) 0
    have hn2_eq : 2 * ((n + 2 : ℕ) : ℝ) * iteratedErfc (n + 2 : ℕ) 0 = iteratedErfc n 0 := by
      rw [show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by push_cast; ring] at hrec; linarith
    have hgam : Real.Gamma ((((n + 2 : ℕ) : ℝ) + 1) / 2) =
        (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
      rw [show ((((n + 2 : ℕ) : ℝ) + 1) / 2) = (((n : ℝ) + 1) / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hfac : ((n + 2)! : ℝ) = ((n + 2 : ℝ) * (n + 1 : ℝ)) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hsol : iteratedErfc (n + 2 : ℕ) 0 = iteratedErfc n 0 / (2 * ((n + 2 : ℕ) : ℝ)) := by
      field_simp; linear_combination hn2_eq
    rw [hsol, ih1, hgam, hfac]; push_cast; field_simp [hpi, hfn, hn1]

/-! ### 4. Rodrigues Formula and Physicists' Hermite Representation -/

private lemma deriv_exp_sq_mul_erfc (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2) * TauCeti.Real.erfc t)
      (2 * u * (Real.exp (u ^ 2) * TauCeti.Real.erfc u) - 2 / Real.sqrt Real.pi) u := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (2 * u * Real.exp (u ^ 2)) u := by
    simpa [mul_assoc] using (hasDerivAt_pow 2 u).exp.congr_deriv (by ring)
  refine (hexp.fun_mul (TauCeti.Real.hasDerivAt_erfc u)).congr_deriv ?_
  have hexp1 : Real.exp (u ^ 2) * Real.exp (-u ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(2 / Real.sqrt Real.pi) * hexp1

private lemma iteratedDeriv_two_mul (j : ℕ) (z : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ 2 * u) z =
      if j = 0 then 2 * z else if j = 1 then 2 else 0 := by
  rcases j with _ | _ | k
  · simp
  · simp [((hasDerivAt_id' z).const_mul 2).deriv]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff]
    have hzero : ∀ m : ℕ, iteratedDeriv (m + 2) (fun u : ℝ ↦ 2 * u) = fun _ ↦ 0 := by
      intro m; induction m with
      | zero =>
        ext u
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ',
          show deriv (fun v : ℝ ↦ 2 * v) = fun _ ↦ 2 from
            funext fun v ↦ (by simpa using (hasDerivAt_id' v).const_mul 2 :
              HasDerivAt (fun w : ℝ ↦ 2 * w) 2 v).deriv,
          iteratedDeriv_one, deriv_const']
      | succ m ihm => rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ, ihm]; ext; simp
    exact congrFun (hzero k) z

private lemma iteratedDeriv_exp_sq_mul_erfc_rec (m : ℕ) (z : ℝ) :
    iteratedDeriv (m + 2) (fun u : ℝ ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u) z -
        2 * z * iteratedDeriv (m + 1) (fun u : ℝ ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u) z -
        2 * ((m : ℝ) + 1) *
          iteratedDeriv m (fun u : ℝ ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u) z = 0 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u
  have hg_cd : ContDiff ℝ ∞ g := by
    have herfc_cd : ContDiff ℝ ∞ TauCeti.Real.erfc := by
      rw [contDiff_infty_iff_deriv]
      exact ⟨TauCeti.Real.differentiable_erfc, by rw [TauCeti.Real.deriv_erfc]; fun_prop⟩
    exact ((contDiff_id.pow 2).exp).mul herfc_cd
  have hderiv_g : deriv g = fun u ↦ -(2 / Real.sqrt Real.pi) + (2 * u) * g u :=
    funext fun u ↦ by rw [(deriv_exp_sq_mul_erfc u).deriv]; ring
  have hcd1 : ContDiffAt ℝ (m + 1) (fun u : ℝ ↦ 2 * u) z :=
    (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ ↦ 2 * u)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd2 : ContDiffAt ℝ (m + 1) g z := hg_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hleib := iteratedDeriv_mul (n := m + 1) (x := z) hcd1 hcd2
  change iteratedDeriv (m + 2) g z - 2 * z * iteratedDeriv (m + 1) g z -
    2 * ((m : ℝ) + 1) * iteratedDeriv m g z = 0
  rw [show m + 2 = (m + 1) + 1 from rfl, iteratedDeriv_succ', hderiv_g,
    iteratedDeriv_const_add (Nat.succ_pos m),
    show (fun u : ℝ ↦ (2 * u) * g u) = (fun u ↦ 2 * u) * g from rfl]
  change iteratedDeriv (m + 1) ((fun u : ℝ ↦ 2 * u) * g) z - 2 * z * iteratedDeriv (m + 1) g z -
    2 * ((m : ℝ) + 1) * iteratedDeriv m g z = 0
  rw [hleib, Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ i ∈ Finset.range m, ((m + 1).choose (i + 1 + 1) : ℝ) *
      iteratedDeriv (i + 1 + 1) (fun u : ℝ ↦ 2 * u) z *
      iteratedDeriv (m + 1 - (i + 1 + 1)) g z = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [iteratedDeriv_two_mul (i + 1 + 1) z]; simp
  rw [hrest, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    iteratedDeriv_two_mul 0 z, iteratedDeriv_two_mul 1 z]
  simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Nat.cast_add, Nat.sub_zero,
    Nat.zero_add, Nat.add_sub_cancel, one_mul]
  ring

/-- **Rodrigues formula for `Real.iteratedErfc`**: for every `n : ℕ` and `z : ℝ`,
`iteratedErfc n z = (-1) ^ n / (2 ^ n * n!) * exp (-z ^ 2) *`
`iteratedDeriv n (fun u ↦ exp (u ^ 2) * TauCeti.Real.erfc u) z`. -/
theorem iteratedErfc_rodrigues (n : ℕ) (z : ℝ) :
    iteratedErfc n z =
      (-1 : ℝ) ^ n / (2 ^ n * (n ! : ℝ)) * Real.exp (-z ^ 2) *
        iteratedDeriv n (fun u : ℝ ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u) z := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u
  let R : ℕ → ℝ → ℝ := fun k x ↦
    (-1 : ℝ) ^ k / (2 ^ k * (k ! : ℝ)) * Real.exp (-x ^ 2) * iteratedDeriv k g x
  change iteratedErfc n z = R n z
  induction n using Nat.twoStepInduction with
  | zero =>
    have hexp1 : Real.exp (-z ^ 2) * Real.exp (z ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [R, g, Nat.cast_zero, iteratedErfc_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, one_mul, iteratedDeriv_zero]
    linear_combination -TauCeti.Real.erfc z * hexp1
  | one =>
    have hexp1 : Real.exp (-z ^ 2) * Real.exp (z ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [R, g, Nat.cast_one, iteratedErfc_one, pow_one, Nat.factorial_one,
      mul_one, iteratedDeriv_one, (deriv_exp_sq_mul_erfc z).deriv]
    linear_combination z * TauCeti.Real.erfc z * hexp1
  | more k ih1 ih2 =>
    have hrec_lhs := iteratedErfc_recurrence (n := k + 2) (by omega) z
    rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by push_cast; ring, ih1, ih2] at hrec_lhs
    have hrec_R : 2 * ((k + 2 : ℕ) : ℝ) * R (k + 2) z + 2 * z * R (k + 1) z - R k z = 0 := by
      dsimp only [R]
      have hfac1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : ((k + 2)! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hpow2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hg_rec := iteratedDeriv_exp_sq_mul_erfc_rec k z
      dsimp only [g] at hg_rec ⊢; push_cast
      rw [pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k,
        pow_succ (2 : ℝ) (k + 1), pow_succ (2 : ℝ) k, hfac2, hfac1]
      field_simp [hfk, hk1, hk2, hpow2]
      linear_combination (-1 : ℝ) ^ k * Real.exp (-z ^ 2) * hg_rec
    exact mul_left_cancel₀ (by positivity : 2 * ((k + 2 : ℕ) : ℝ) ≠ 0) (by linarith)

private lemma iteratedDeriv_exp_neg_sq (k : ℕ) (z : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ Real.exp (-u ^ 2)) z =
      (-1 : ℝ) ^ k * Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite k) *
        Real.exp (-z ^ 2) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hH := (PaperLib.Polynomial.physicistsHermite k).hasDerivAt_aeval z
    have hprod := (hH.const_mul ((-1 : ℝ) ^ k)).fun_mul (hasDerivAt_exp_neg_sq z)
    rw [hprod.deriv, PaperLib.Polynomial.derivative_physicistsHermite, map_zsmul, zsmul_eq_mul,
      PaperLib.Polynomial.aeval_physicistsHermite_succ, pow_succ (-1 : ℝ) k]
    push_cast; ring

private lemma iteratedDeriv_exp_sq_complex (k : ℕ) (z : ℝ) :
    ((iteratedDeriv k (fun u : ℝ ↦ Real.exp (u ^ 2)) z : ℝ) : ℂ) =
      Complex.I ^ k *
        Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite k) *
        Complex.exp ((z : ℂ) ^ 2) := by
  induction k generalizing z with
  | zero => simp [Complex.ofReal_exp]
  | succ k ih =>
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k (fun u : ℝ ↦ Real.exp (u ^ 2))) z := by
      have hcd : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (u ^ 2)) := by fun_prop
      exact ((hcd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv' k) z
    have hderiv_lift :
        ((iteratedDeriv (k + 1) (fun u : ℝ ↦ Real.exp (u ^ 2)) z : ℝ) : ℂ) =
          deriv (fun u : ℝ ↦
            ((iteratedDeriv k (fun v : ℝ ↦ Real.exp (v ^ 2)) u : ℝ) : ℂ)) z := by
      rw [iteratedDeriv_succ]
      exact (hdiff.hasDerivAt.ofReal_comp).deriv.symm
    rw [hderiv_lift, funext ih]
    have hlin : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) z := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (-Complex.I)
    have hH : HasDerivAt
        (fun u : ℝ ↦ Polynomial.aeval (-Complex.I * (u : ℂ)) (physicistsHermite k))
        (Polynomial.aeval (-Complex.I * (z : ℂ))
          (Polynomial.derivative (PaperLib.Polynomial.physicistsHermite k)) * (-Complex.I)) z := by
      have hs := ((PaperLib.Polynomial.physicistsHermite k).hasDerivAt_aeval
        (-Complex.I * (z : ℂ))).scomp z hlin
      exact hs.congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) ^ 2))
        (2 * (z : ℂ) * Complex.exp ((z : ℂ) ^ 2)) z := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (z : ℂ)) z := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := z)).fun_pow 2).congr_deriv (by simp)
      exact hsq.cexp.congr_deriv (by ring)
    have hprod := (hH.const_mul (Complex.I ^ k)).fun_mul hexp
    rw [hprod.deriv, PaperLib.Polynomial.derivative_physicistsHermite, map_zsmul, zsmul_eq_mul,
      PaperLib.Polynomial.aeval_physicistsHermite_succ, pow_succ Complex.I k]
    push_cast
    rw [show Complex.I ^ k * (2 * (k : ℂ) *
          Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite (k - 1)) *
          -Complex.I) * Complex.exp ((z : ℂ) ^ 2) +
        Complex.I ^ k * Polynomial.aeval (-Complex.I * (z : ℂ)) (physicistsHermite k) *
          (2 * (z : ℂ) * Complex.exp ((z : ℂ) ^ 2)) =
        Complex.I ^ k * (-Complex.I) * (2 * (k : ℂ) *
          Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite (k - 1))) *
          Complex.exp ((z : ℂ) ^ 2) +
        (Complex.I ^ k * Complex.I) * (2 * (-Complex.I * (z : ℂ)) *
          Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite k)) *
          Complex.exp ((z : ℂ) ^ 2) from by
        have hI2 : Complex.I * (-Complex.I) = 1 := by
          rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
        linear_combination
          -(2 * Complex.I ^ k * (z : ℂ) *
            Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite k) *
            Complex.exp ((z : ℂ) ^ 2)) * hI2,
      show Complex.I ^ k * (-Complex.I) = -(Complex.I ^ k * Complex.I) by ring]
    ring

/-- **Physicists' Hermite closed form for `Real.iteratedErfc`**: for every `n : ℕ` and `z : ℝ`,
`iteratedErfc n z` equals `(-i)^n / (2^n n!)` times
`erfc z * H_n(-i z) + (2 / √π) * exp (-z^2) * ∑ k ∈ Icc 1 n, (n.choose k) * i^k *`
`H_{k-1}(z) * H_{n-k}(-i z)`. -/
theorem iteratedErfc_eq_hermite (n : ℕ) (z : ℝ) :
    (iteratedErfc n z : ℂ) =
      (-Complex.I) ^ n / (2 ^ n * (n ! : ℂ)) *
        ((TauCeti.Real.erfc z : ℂ) *
            Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite n) +
          (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(z : ℂ) ^ 2) *
            ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℂ) * Complex.I ^ k *
              Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite (k - 1)) *
              Polynomial.aeval (-Complex.I * (z : ℂ))
                (PaperLib.Polynomial.physicistsHermite (n - k))) := by
  have hrod := congrArg ((↑) : ℝ → ℂ) (iteratedErfc_rodrigues n z)
  have hcd_exp : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (u ^ 2)) := by fun_prop
  have hcd_erfc : ContDiff ℝ ∞ TauCeti.Real.erfc := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨TauCeti.Real.differentiable_erfc, by rw [TauCeti.Real.deriv_erfc]; fun_prop⟩
  have hleib := iteratedDeriv_mul (n := n) (x := z)
    (hcd_erfc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hcd_exp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [show (fun u : ℝ ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc u) =
      TauCeti.Real.erfc * fun u : ℝ ↦ Real.exp (u ^ 2) from funext fun _ ↦ mul_comm _ _,
    hleib] at hrod
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * ((iteratedDeriv k TauCeti.Real.erfc z : ℝ) : ℂ) *
        ((iteratedDeriv (n - k) (fun u : ℝ ↦ Real.exp (u ^ 2)) z : ℝ) : ℂ))) =
      Complex.I ^ n * Complex.exp ((z : ℂ) ^ 2) *
        ((TauCeti.Real.erfc z : ℂ) *
            Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite n) +
          (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(z : ℂ) ^ 2) *
            ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℂ) * Complex.I ^ k *
              Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite (k - 1)) *
              Polynomial.aeval (-Complex.I * (z : ℂ))
                (PaperLib.Polynomial.physicistsHermite (n - k))) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have hbot : (n.choose 0 : ℂ) * ((iteratedDeriv 0 TauCeti.Real.erfc z : ℝ) : ℂ) *
        ((iteratedDeriv (n - 0) (fun u : ℝ ↦ Real.exp (u ^ 2)) z : ℝ) : ℂ) =
        Complex.I ^ n * Complex.exp ((z : ℂ) ^ 2) *
          ((TauCeti.Real.erfc z : ℂ) *
            Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite n)) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
      rw [iteratedDeriv_exp_sq_complex n z]; ring
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext k; simp
    rw [hbot, hIco, mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have herfc_k : iteratedDeriv (m + 1) TauCeti.Real.erfc z =
        -(2 / Real.sqrt Real.pi) * ((-1 : ℝ) ^ m *
          Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite m) * Real.exp (-z ^ 2)) := by
      rw [iteratedDeriv_succ', TauCeti.Real.deriv_erfc,
        show (fun x : ℝ ↦ -(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))) =
          fun x : ℝ ↦ -(2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) from funext fun _ ↦ by ring,
        iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_sq]
    have hcast_H : ((Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite m) : ℝ) : ℂ) =
        Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite m) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      change Complex.ofRealHom (Polynomial.eval₂ (Int.castRingHom ℝ) z
        (PaperLib.Polynomial.physicistsHermite m)) = _
      rw [Polynomial.hom_eval₂]
      congr 1
    rw [herfc_k]
    push_cast
    rw [iteratedDeriv_exp_sq_complex (n - (m + 1)) z, hcast_H]
    have hsign : (-1 : ℂ) * (-1 : ℂ) ^ m * Complex.I ^ (n - (m + 1)) =
        Complex.I ^ n * Complex.I ^ (m + 1) := by
      rw [← pow_succ' (-1 : ℂ) m,
        show Complex.I ^ n = Complex.I ^ (m + 1) * Complex.I ^ (n - (m + 1)) by
          rw [← pow_add, Nat.add_sub_of_le hk.2],
        show (-1 : ℂ) ^ (m + 1) = Complex.I ^ (m + 1) * Complex.I ^ (m + 1) by
          rw [← mul_pow, ← sq, Complex.I_sq]]; ring
    have hexp_cancel : Complex.exp (-(z : ℂ) ^ 2) * Complex.exp ((z : ℂ) ^ 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp_cancel2 : Complex.exp ((z : ℂ) ^ 2) * Complex.exp (-(z : ℂ) ^ 2) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Nat.succ_eq_add_one]
    calc
      (n.choose (m + 1) : ℂ) * (-(2 / (Real.sqrt Real.pi : ℂ)) *
          ((-1 : ℂ) ^ m * Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite m) *
            Complex.exp (-(z : ℂ) ^ 2))) *
          (Complex.I ^ (n - (m + 1)) * Polynomial.aeval (-Complex.I * (z : ℂ))
            (PaperLib.Polynomial.physicistsHermite (n - (m + 1))) * Complex.exp ((z : ℂ) ^ 2))
        = (n.choose (m + 1) : ℂ) * (2 / (Real.sqrt Real.pi : ℂ)) *
            ((-1 : ℂ) * (-1 : ℂ) ^ m * Complex.I ^ (n - (m + 1))) *
            (Complex.exp (-(z : ℂ) ^ 2) * Complex.exp ((z : ℂ) ^ 2)) *
            Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite m) *
            Polynomial.aeval (-Complex.I * (z : ℂ))
              (PaperLib.Polynomial.physicistsHermite (n - (m + 1))) := by ring
      _ = (n.choose (m + 1) : ℂ) * (2 / (Real.sqrt Real.pi : ℂ)) *
            (Complex.I ^ n * Complex.I ^ (m + 1)) *
            Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite m) *
            Polynomial.aeval (-Complex.I * (z : ℂ))
              (PaperLib.Polynomial.physicistsHermite (n - (m + 1))) := by
          rw [hsign, hexp_cancel, mul_one]
      _ = Complex.I ^ n * Complex.exp ((z : ℂ) ^ 2) *
            (((2 / (Real.sqrt Real.pi : ℂ)) * Complex.exp (-(z : ℂ) ^ 2)) *
              ((n.choose (m + 1) : ℂ) * Complex.I ^ (m + 1) *
                Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite m) *
                Polynomial.aeval (-Complex.I * (z : ℂ))
                  (PaperLib.Polynomial.physicistsHermite (n - (m + 1))))) := by
          linear_combination -(Complex.I ^ n * (2 / (Real.sqrt Real.pi : ℂ)) *
            (n.choose (m + 1) : ℂ) * Complex.I ^ (m + 1) *
            Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite m) *
            Polynomial.aeval (-Complex.I * (z : ℂ))
              (PaperLib.Polynomial.physicistsHermite (n - (m + 1)))) * hexp_cancel2
  rw [hrod]; push_cast; rw [hsplit]
  have hexp_cancel : Complex.exp (-(z : ℂ) ^ 2) * Complex.exp ((z : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hI_neg : (-1 : ℂ) ^ n * Complex.I ^ n = (-Complex.I) ^ n := by rw [← mul_pow]; ring_nf
  set S : ℂ :=
    (TauCeti.Real.erfc z : ℂ) *
        Polynomial.aeval (-Complex.I * (z : ℂ)) (PaperLib.Polynomial.physicistsHermite n) +
      (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(z : ℂ) ^ 2) *
        ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℂ) * Complex.I ^ k *
          Polynomial.aeval (z : ℂ) (PaperLib.Polynomial.physicistsHermite (k - 1)) *
          Polynomial.aeval (-Complex.I * (z : ℂ))
            (PaperLib.Polynomial.physicistsHermite (n - k))
  change (-1 : ℂ) ^ n / (2 ^ n * (n ! : ℂ)) * Complex.exp (-(z : ℂ) ^ 2) *
      (Complex.I ^ n * Complex.exp ((z : ℂ) ^ 2) * S) =
    (-Complex.I) ^ n / (2 ^ n * (n ! : ℂ)) * S
  calc
    (-1 : ℂ) ^ n / (2 ^ n * (n ! : ℂ)) * Complex.exp (-(z : ℂ) ^ 2) *
        (Complex.I ^ n * Complex.exp ((z : ℂ) ^ 2) * S)
      = ((-1 : ℂ) ^ n * Complex.I ^ n) / (2 ^ n * (n ! : ℂ)) *
          (Complex.exp (-(z : ℂ) ^ 2) * Complex.exp ((z : ℂ) ^ 2)) * S := by ring
    _ = (-Complex.I) ^ n / (2 ^ n * (n ! : ℂ)) * S := by rw [hI_neg, hexp_cancel, mul_one]

/-! ### 5. Confluent Hypergeometric Connection -/

private lemma ascPochhammer_eval_shift_one_real (b : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval (b - 1) = (b - 1) * (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [ascPochhammer_succ_eval]
    rw [ih, ascPochhammer_succ_eval]; push_cast; ring

private lemma ne_neg_of_pos {c : ℝ} (hc : 0 < c) : ∀ kn : ℕ, (kn : ℝ) ≠ -c := fun kn h ↦ by
  have : (0 : ℝ) < (kn : ℝ) + c := by positivity
  linarith

open SpecialFunctions in
private lemma chCoeff_eq (a b : ℝ) (n : ℕ) :
    confluentHypergeometricCoefficient a b n =
      (n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval a * ((ascPochhammer ℝ n).eval b)⁻¹ := rfl

open SpecialFunctions in
private lemma confluentHypergeometric_zero_left (b x : ℝ) : ₁F₁ (0 : ℝ) b x = 1 := by
  rw [confluentHypergeometric_eq_tsum]
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [chCoeff_eq]; simp
  · rw [chCoeff_eq]; simp

open SpecialFunctions in
private lemma hasDerivAt_confluentHypergeometric_real (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ₁F₁ a b t) (a / b * ₁F₁ (a + 1) (b + 1) x) x := by
  have hb1 : ∀ kn : ℕ, (kn : ℝ) ≠ -(b + 1) := fun kn h ↦ hb (kn + 1) (by push_cast; linarith)
  have hb_ne : b ≠ 0 := fun h ↦ hb 0 (by simp [h])
  set R : ℝ≥0 := ‖x‖₊ + 1
  have hR : (0 : ℝ) < (R : ℝ) := by positivity
  let g : ℕ → ℝ → ℝ := fun n t ↦ confluentHypergeometricCoefficient a b n * t ^ n
  let g' : ℕ → ℝ → ℝ := fun n t ↦ match n with
    | 0 => 0
    | k + 1 => a / b * confluentHypergeometricCoefficient (a + 1) (b + 1) k * t ^ k
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _; cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (confluentHypergeometricCoefficient a b 0)
    | succ k =>
      dsimp only [g, g']; refine ((hasDerivAt_pow (k + 1) y).const_mul _).congr_deriv ?_
      have hpa := ascPochhammer_eval_shift_one_real (a + 1) k
      have hpb := ascPochhammer_eval_shift_one_real (b + 1) k
      rw [add_sub_cancel_right] at hpa hpb
      rw [chCoeff_eq, chCoeff_eq]
      simp only [Nat.factorial_succ, hpa, hpb,
        Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [hb_ne, hk1, hfk]
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => |a / b| * ‖confluentHypergeometricCoefficient (a + 1) (b + 1) k * (R : ℝ) ^ k‖
  have hu_sum : Summable u := by
    have hmem : (R : ℝ) ∈ Metric.eball (0 : ℝ)
        (confluentHypergeometricSeries ℝ (a + 1) (b + 1)).radius := by
      rw [confluentHypergeometricSeries_radius_top ℝ (a + 1) (b + 1) hb1, Metric.mem_eball]
      exact edist_lt_top _ _
    have hnorm : Summable (fun k : ℕ ↦
        |a / b| * ‖confluentHypergeometricCoefficient (a + 1) (b + 1) k * (R : ℝ) ^ k‖) :=
      (((confluentHypergeometricSeries ℝ (a + 1) (b + 1)).summable_norm_apply hmem).mul_left
        |a / b|).congr fun k ↦ by rw [confluentHypergeometricSeries_apply_eq, smul_eq_mul]
    exact (summable_nat_add_iff 1).mp (by simpa [u] using hnorm)
  have hg'_bound : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy; cases n with
    | zero => simp [g', u]
    | succ k =>
      dsimp only [g', u]
      rw [mul_assoc, norm_mul, Real.norm_eq_abs (a / b), norm_mul, norm_pow,
        norm_mul, norm_pow, Real.norm_of_nonneg hR.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le k) (norm_nonneg _))
        (abs_nonneg _)
  have hg0 : Summable (fun n : ℕ ↦ g n 0) := by
    simpa [g, smul_eq_mul] using summable_confluentHypergeometric (𝔸 := ℝ) a b hb 0
  have hx_ball : x ∈ Metric.ball (0 : ℝ) R := by rw [mem_ball_zero_iff]; exact lt_add_one ‖x‖
  have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg'_bound (Metric.mem_ball_self hR) hg0 hx_ball
  have hfun : (fun t : ℝ ↦ ₁F₁ a b t) = fun t ↦ ∑' n : ℕ, g n t := by
    ext t; rw [confluentHypergeometric_eq_tsum]; simp [g, smul_eq_mul]
  have hval : (∑' n : ℕ, g' n x) = a / b * ₁F₁ (a + 1) (b + 1) x := by
    rw [(hu_sum.of_norm_bounded fun n ↦ hg'_bound n x hx_ball).tsum_eq_zero_add]
    simp only [g', zero_add, confluentHypergeometric_eq_tsum, smul_eq_mul, mul_assoc, tsum_mul_left]
  rw [hfun, ← hval]; exact htsum

open SpecialFunctions in
private lemma confluentHypergeometric_add_mul_eq (a₁ b₁ a₂ b₂ a₃ b₃ c x : ℝ)
    (hb1 : ∀ kn : ℕ, (kn : ℝ) ≠ -b₁) (hb2 : ∀ kn : ℕ, (kn : ℝ) ≠ -b₂)
    (hb3 : ∀ kn : ℕ, (kn : ℝ) ≠ -b₃)
    (hstep : ∀ m : ℕ,
      confluentHypergeometricCoefficient a₁ b₁ (m + 1) +
        c * confluentHypergeometricCoefficient a₂ b₂ m =
      confluentHypergeometricCoefficient a₃ b₃ (m + 1)) :
    ₁F₁ a₁ b₁ x + c * x * ₁F₁ a₂ b₂ x = ₁F₁ a₃ b₃ x := by
  have hs1 := summable_confluentHypergeometric (𝔸 := ℝ) a₁ b₁ hb1 x
  have hs2 := summable_confluentHypergeometric (𝔸 := ℝ) a₂ b₂ hb2 x
  have hs3 := summable_confluentHypergeometric (𝔸 := ℝ) a₃ b₃ hb3 x
  simp only [smul_eq_mul] at hs1 hs2 hs3
  have hs1' : Summable
      (fun m : ℕ ↦ confluentHypergeometricCoefficient a₁ b₁ (m + 1) * x ^ (m + 1)) :=
    (summable_nat_add_iff 1).2 hs1
  have hs3' : Summable
      (fun m : ℕ ↦ confluentHypergeometricCoefficient a₃ b₃ (m + 1) * x ^ (m + 1)) :=
    (summable_nat_add_iff 1).2 hs3
  rw [confluentHypergeometric_eq_tsum, confluentHypergeometric_eq_tsum,
    confluentHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  rw [hs1.tsum_eq_zero_add, hs3.tsum_eq_zero_add, ← hs2.tsum_mul_left (c * x), add_assoc]
  rw [chCoeff_eq, chCoeff_eq]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one,
    ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero]
  congr 1
  change (∑' m : ℕ, confluentHypergeometricCoefficient a₁ b₁ (m + 1) * x ^ (m + 1)) +
      ∑' m : ℕ, c * x * (confluentHypergeometricCoefficient a₂ b₂ m * x ^ m) =
    ∑' m : ℕ, confluentHypergeometricCoefficient a₃ b₃ (m + 1) * x ^ (m + 1)
  rw [← hs1'.tsum_add (hs2.mul_left (c * x))]
  refine tsum_congr fun m ↦ ?_
  rw [pow_succ']
  linear_combination x ^ (m + 1) * hstep m

open SpecialFunctions in
private lemma confluentHypergeometric_half_identities (a x : ℝ) :
    (₁F₁ a (1 / 2 : ℝ) x - 2 * x * ₁F₁ a (3 / 2 : ℝ) x = ₁F₁ (a - 1) (1 / 2 : ℝ) x) ∧
      (₁F₁ a (3 / 2 : ℝ) x + 4 / 3 * a * x * ₁F₁ (a + 1) (5 / 2 : ℝ) x = ₁F₁ a (1 / 2 : ℝ) x) ∧
      (a / (1 / 2) * ₁F₁ (a + 1) (3 / 2 : ℝ) x - ₁F₁ a (1 / 2 : ℝ) x =
        (a - 1 / 2) / (1 / 2) * ₁F₁ a (3 / 2 : ℝ) x) := by
  have hb12 := ne_neg_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hb32 := ne_neg_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hb52 := ne_neg_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
  have hpb12 : ∀ m, (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ) := fun m ↦ by
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      ascPochhammer_eval_shift_one_real (3 / 2) m
  have hpb32 : ∀ m, (ascPochhammer ℝ (m + 1)).eval (3 / 2 : ℝ) =
      (3 / 2 : ℝ) * (ascPochhammer ℝ m).eval (5 / 2 : ℝ) := fun m ↦ by
    simpa [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
      ascPochhammer_eval_shift_one_real (5 / 2) m
  have hne12 : ∀ m, (ascPochhammer ℝ m).eval (1 / 2 : ℝ) ≠ 0 := fun m ↦
    (ascPochhammer_eval_eq_zero_iff m (1 / 2 : ℝ)).not.2 (by push Not; exact fun k _ ↦ hb12 k)
  have hne32 : ∀ m, (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 := fun m ↦
    (ascPochhammer_eval_eq_zero_iff m (3 / 2 : ℝ)).not.2 (by push Not; exact fun k _ ↦ hb32 k)
  have hne52 : ∀ m, (ascPochhammer ℝ m).eval (5 / 2 : ℝ) ≠ 0 := fun m ↦
    (ascPochhammer_eval_eq_zero_iff m (5 / 2 : ℝ)).not.2 (by push Not; exact fun k _ ↦ hb52 k)
  refine ⟨?_, ?_, ?_⟩
  · have h := confluentHypergeometric_add_mul_eq a (1 / 2) a (3 / 2) (a - 1) (1 / 2) (-2) x
        hb12 hb32 hb12 fun m ↦ by
      have hfm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      rw [chCoeff_eq, chCoeff_eq, chCoeff_eq]
      simp only [Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, ascPochhammer_succ_eval, ascPochhammer_eval_shift_one_real a m,
        hpb12 m]
      field_simp [hne32 m, hfm, hm1]; ring
    linarith
  · exact confluentHypergeometric_add_mul_eq a (3 / 2) (a + 1) (5 / 2) a (1 / 2) (4 / 3 * a) x
        hb32 hb52 hb12 fun m ↦ by
      have hpa : (ascPochhammer ℝ (m + 1)).eval a = a * (ascPochhammer ℝ m).eval (a + 1) := by
        simpa [add_sub_cancel_right] using ascPochhammer_eval_shift_one_real (a + 1) m
      have hpb32_rel : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) * ((3 / 2 : ℝ) + (m : ℝ)) =
          (3 / 2 : ℝ) * (ascPochhammer ℝ m).eval (5 / 2 : ℝ) := by
        rw [← ascPochhammer_succ_eval, hpb32 m]
      have hfm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      rw [chCoeff_eq, chCoeff_eq, chCoeff_eq]
      simp only [Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, hpa, hpb32 m, hpb12 m]
      field_simp [hne52 m, hne32 m, hfm, hm1]
      linear_combination (4 * a * (ascPochhammer ℝ m).eval (a + 1)) * hpb32_rel
  · have hs1 := summable_confluentHypergeometric (𝔸 := ℝ) a (1 / 2 : ℝ) hb12 x
    have hs3 := summable_confluentHypergeometric (𝔸 := ℝ) a (3 / 2 : ℝ) hb32 x
    have hs13 := summable_confluentHypergeometric (𝔸 := ℝ) (a + 1) (3 / 2 : ℝ) hb32 x
    simp only [smul_eq_mul] at hs1 hs3 hs13
    rw [confluentHypergeometric_eq_tsum, confluentHypergeometric_eq_tsum,
      confluentHypergeometric_eq_tsum]
    simp only [smul_eq_mul]
    rw [← hs13.tsum_mul_left (a / (1 / 2)), ← hs3.tsum_mul_left ((a - 1 / 2) / (1 / 2)),
      ← (hs13.mul_left (a / (1 / 2))).tsum_sub hs1]
    refine tsum_congr fun m ↦ ?_
    have hpa : a * (ascPochhammer ℝ m).eval (a + 1) =
        (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) := by
      have h1 := ascPochhammer_eval_shift_one_real (a + 1) m
      rw [add_sub_cancel_right] at h1
      exact h1.symm.trans (ascPochhammer_succ_eval m a)
    have hpb : (1 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ) =
        (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * ((1 / 2 : ℝ) + (m : ℝ)) := by
      rw [← hpb12 m, ascPochhammer_succ_eval]
    have hfm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    set d1 : ℝ := (ascPochhammer ℝ m).eval (1 / 2 : ℝ)
    set d3 : ℝ := (ascPochhammer ℝ m).eval (3 / 2 : ℝ)
    have hd1 : d1 ≠ 0 := hne12 m
    have hd3 : d3 ≠ 0 := hne32 m
    rw [chCoeff_eq, chCoeff_eq, chCoeff_eq]
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd3) hfm) ?_
    have hmul_eq :
        (a / (1 / 2) * (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (a + 1) * d3⁻¹) * x ^ m) -
          ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * d1⁻¹) * x ^ m) * (d1 * d3 * (m ! : ℝ)) =
        2 * a * (ascPochhammer ℝ m).eval (a + 1) * d1 * x ^ m -
          (ascPochhammer ℝ m).eval a * d3 * x ^ m := by
      rw [show (a / (1 / 2) *
            (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (a + 1) * d3⁻¹) * x ^ m) -
            ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * d1⁻¹) * x ^ m) *
            (d1 * d3 * (m ! : ℝ)) =
          2 * a * (ascPochhammer ℝ m).eval (a + 1) * d1 * (d3⁻¹ * d3) *
            ((m ! : ℝ)⁻¹ * (m ! : ℝ)) * x ^ m -
          (ascPochhammer ℝ m).eval a * d3 * (d1⁻¹ * d1) *
            ((m ! : ℝ)⁻¹ * (m ! : ℝ)) * x ^ m by ring,
        inv_mul_cancel₀ hd3, inv_mul_cancel₀ hd1, inv_mul_cancel₀ hfm]
      ring
    have hrhs_eq :
        ((a - 1 / 2) / (1 / 2) * (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * d3⁻¹) * x ^ m)) *
          (d1 * d3 * (m ! : ℝ)) =
        (2 * a - 1) * (ascPochhammer ℝ m).eval a * d1 * x ^ m := by
      rw [show ((a - 1 / 2) / (1 / 2) *
            (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * d3⁻¹) * x ^ m)) *
            (d1 * d3 * (m ! : ℝ)) =
          (2 * a - 1) * (ascPochhammer ℝ m).eval a * d1 * (d3⁻¹ * d3) *
            ((m ! : ℝ)⁻¹ * (m ! : ℝ)) * x ^ m by ring,
        inv_mul_cancel₀ hd3, inv_mul_cancel₀ hfm]
      ring
    rw [hmul_eq, hrhs_eq]
    linear_combination (2 * x ^ m * d1) * hpa - (2 * x ^ m * (ascPochhammer ℝ m).eval a) * hpb

open SpecialFunctions in
private def chErfc (n : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-z ^ 2) / (Real.sqrt Real.pi * (n ! : ℝ)) *
    (Real.Gamma (((n : ℝ) + 1) / 2) * ₁F₁ (((n : ℝ) + 1) / 2) (1 / 2 : ℝ) (z ^ 2) -
      2 * z * Real.Gamma (((n : ℝ) + 2) / 2) * ₁F₁ (((n : ℝ) + 2) / 2) (3 / 2 : ℝ) (z ^ 2))

open SpecialFunctions in
private lemma hasDerivAt_chErfc_succ (m : ℕ) (z : ℝ) :
    HasDerivAt (chErfc (m + 1)) (-chErfc m z) z ∧
      HasDerivAt (chErfc 0) (-iteratedErfc (-1) z) z := by
  have hb12 := ne_neg_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hb32 := ne_neg_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hderiv_step : ∀ n : ℕ,
      HasDerivAt (chErfc n)
        ((Real.Gamma (((n : ℝ) + 1) / 2) *
            (2 * z * ((((n : ℝ) + 1) / 2 - 1 / 2) / (1 / 2)) * Real.exp (-z ^ 2) *
              ₁F₁ (((n : ℝ) + 1) / 2) (3 / 2 : ℝ) (z ^ 2)) -
          2 * Real.Gamma (((n : ℝ) + 2) / 2) *
            (Real.exp (-z ^ 2) * ₁F₁ (((n : ℝ) + 2) / 2 - 1) (1 / 2 : ℝ) (z ^ 2))) /
          (Real.sqrt Real.pi * (n ! : ℝ))) z := by
    intro n
    set a₁ : ℝ := ((n : ℝ) + 1) / 2; set a₂ : ℝ := ((n : ℝ) + 2) / 2
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hexp := hasDerivAt_exp_neg_sq z
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) * ₁F₁ a₁ (1 / 2 : ℝ) (t ^ 2))
        (2 * z * ((a₁ - 1 / 2) / (1 / 2)) * Real.exp (-z ^ 2) * ₁F₁ a₁ (3 / 2 : ℝ) (z ^ 2)) z := by
      have hf : HasDerivAt (fun t : ℝ ↦ ₁F₁ a₁ (1 / 2 : ℝ) (t ^ 2))
          (2 * z * (a₁ / (1 / 2) * ₁F₁ (a₁ + 1) (3 / 2 : ℝ) (z ^ 2))) z := by
        have hs := ((hasDerivAt_confluentHypergeometric_real a₁ hb12 (z ^ 2)).scomp z hsq)
        rw [Function.comp_def, smul_eq_mul, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hs
        exact hs
      refine (hexp.fun_mul hf).congr_deriv ?_
      linear_combination 2 * z * Real.exp (-z ^ 2) *
        (confluentHypergeometric_half_identities a₁ (z ^ 2)).2.2
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t ^ 2) * ₁F₁ a₂ (3 / 2 : ℝ) (t ^ 2))
        (Real.exp (-z ^ 2) * ₁F₁ (a₂ - 1) (1 / 2 : ℝ) (z ^ 2)) z := by
      have hF32 : HasDerivAt (fun t : ℝ ↦ ₁F₁ a₂ (3 / 2 : ℝ) (t ^ 2))
          (2 * z * (a₂ / (3 / 2) * ₁F₁ (a₂ + 1) (5 / 2 : ℝ) (z ^ 2))) z := by
        have hs := ((hasDerivAt_confluentHypergeometric_real a₂ hb32 (z ^ 2)).scomp z hsq)
        rw [Function.comp_def, smul_eq_mul, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hs
        exact hs
      have hprod : HasDerivAt (fun t : ℝ ↦ t * ₁F₁ a₂ (3 / 2 : ℝ) (t ^ 2))
          (₁F₁ a₂ (1 / 2 : ℝ) (z ^ 2)) z := by
        refine ((hasDerivAt_id' z).fun_mul hF32).congr_deriv ?_
        linear_combination (confluentHypergeometric_half_identities a₂ (z ^ 2)).2.1
      rw [show (fun t : ℝ ↦ t * Real.exp (-t ^ 2) * ₁F₁ a₂ (3 / 2 : ℝ) (t ^ 2)) =
          fun t ↦ Real.exp (-t ^ 2) * (t * ₁F₁ a₂ (3 / 2 : ℝ) (t ^ 2)) from funext fun _ ↦ by ring]
      refine (hexp.fun_mul hprod).congr_deriv ?_
      linear_combination Real.exp (-z ^ 2) * (confluentHypergeometric_half_identities a₂ (z ^ 2)).1
    have hrew : chErfc n = fun t ↦
        (Real.Gamma a₁ * (Real.exp (-t ^ 2) * ₁F₁ a₁ (1 / 2 : ℝ) (t ^ 2)) -
          2 * Real.Gamma a₂ * (t * Real.exp (-t ^ 2) * ₁F₁ a₂ (3 / 2 : ℝ) (t ^ 2))) /
            (Real.sqrt Real.pi * (n ! : ℝ)) := by
      ext t; dsimp only [chErfc, a₁, a₂]; ring
    rw [hrew]; exact ((hd1.const_mul _).fun_sub (hd2.const_mul _)).div_const _
  refine ⟨(hderiv_step (m + 1)).congr_deriv ?_, (hderiv_step 0).congr_deriv ?_⟩
  · have harg1 : (((m + 1 : ℕ) : ℝ) + 2) / 2 - 1 = ((m : ℝ) + 1) / 2 := by push_cast; ring
    have harg2 : (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 := by push_cast; ring
    have hgam : Real.Gamma ((((m + 1 : ℕ) : ℝ) + 2) / 2) =
        (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
      rw [show ((((m + 1 : ℕ) : ℝ) + 2) / 2) = (((m : ℝ) + 1) / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hfac : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hfm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [chErfc]; rw [harg1, harg2, hgam, hfac]; field_simp [hm1, hfm, hpi]; ring
  · have h0 : (((0 : ℕ) : ℝ) + 1) / 2 - 1 / 2 = 0 := by norm_num
    have h1 : (((0 : ℕ) : ℝ) + 2) / 2 - 1 = 0 := by norm_num
    have hg : Real.Gamma ((((0 : ℕ) : ℝ) + 2) / 2) = 1 := by norm_num [Real.Gamma_one]
    rw [h0, h1, hg, confluentHypergeometric_zero_left, iteratedErfc_neg_one]
    simp; ring

/-- **Confluent hypergeometric representation of `Real.iteratedErfc`**: for every `n : ℕ` and
`z : ℝ`, `iteratedErfc n z = exp (-z^2) / (√π * n!) *`
`(Γ((n+1)/2) ₁F₁((n+1)/2; 1/2; z^2) - 2z Γ((n+2)/2) ₁F₁((n+2)/2; 3/2; z^2))`. -/
theorem iteratedErfc_eq_confluentHypergeometric (n : ℕ) (z : ℝ) :
    iteratedErfc n z =
      Real.exp (-z ^ 2) / (Real.sqrt Real.pi * (n ! : ℝ)) *
        (Real.Gamma (((n : ℝ) + 1) / 2) *
            SpecialFunctions.confluentHypergeometric (((n : ℝ) + 1) / 2) (1 / 2) (z ^ 2) -
          2 * z * Real.Gamma (((n : ℝ) + 2) / 2) *
            SpecialFunctions.confluentHypergeometric (((n : ℝ) + 2) / 2) (3 / 2) (z ^ 2)) := by
  change iteratedErfc n z = chErfc n z
  have hzero : ∀ k : ℕ, chErfc k 0 = iteratedErfc k 0 := fun k ↦ by
    simp only [chErfc, neg_zero, zero_pow two_ne_zero, Real.exp_zero,
      SpecialFunctions.confluentHypergeometric_zero, mul_one,
      iteratedErfc_at_zero k]
    ring
  induction n generalizing z with
  | zero =>
    let D : ℝ → ℝ := fun t ↦ iteratedErfc (0 : ℕ) t - chErfc 0 t
    have hD : ∀ t : ℝ, HasDerivAt D 0 t := fun t ↦ by
      simpa [D] using (hasDerivAt_iteratedErfc (n := 0) (le_refl 0) t).fun_sub
        (hasDerivAt_chErfc_succ 0 t).2
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hD t).differentiableAt)
      (fun t ↦ (hD t).deriv) z 0
    exact sub_eq_zero.mp (hconst.trans (by simp [D, hzero 0]))
  | succ m ih =>
    let D : ℝ → ℝ := fun t ↦ iteratedErfc (m + 1 : ℕ) t - chErfc (m + 1) t
    have hD : ∀ t : ℝ, HasDerivAt D 0 t := fun t ↦ by
      have h1 := hasDerivAt_iteratedErfc (n := ((m + 1 : ℕ) : ℤ)) (by positivity) t
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, ih t] at h1
      simpa [D] using h1.fun_sub (hasDerivAt_chErfc_succ m t).1
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hD t).differentiableAt)
      (fun t ↦ (hD t).deriv) z 0
    exact sub_eq_zero.mp (hconst.trans (by simp [D, hzero (m + 1)]))

/-! ### 6. Concrete Evaluations and Sharpness Witnesses -/

/-- Value at the origin for order `n = 1`: `iteratedErfc 1 0 = 1 / √π`. -/
theorem iteratedErfc_one_zero : iteratedErfc 1 0 = 1 / Real.sqrt Real.pi := by simp

/-- Value at the origin for order `n = 2`: `iteratedErfc 2 0 = 1 / 4`. -/
theorem iteratedErfc_two_zero : iteratedErfc 2 0 = 1 / 4 := by simp

/-- Sharpness of `strictAnti_iteratedErfc`: at order `n = -1`, `Real.iteratedErfc (-1)` is not
strictly decreasing on `ℝ`. -/
theorem not_strictAnti_iteratedErfc_neg_one : ¬ StrictAnti (iteratedErfc (-1)) := by
  intro h
  have hlt := h (by norm_num : (-1 : ℝ) < 1)
  have heq : iteratedErfc (-1) (-1) = iteratedErfc (-1) 1 := by simp [iteratedErfc_neg_one]
  linarith

end Real
