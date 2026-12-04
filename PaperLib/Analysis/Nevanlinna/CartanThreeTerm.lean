module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.DefectRelation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Growth Absorption, Wronskians, and Cartan's Three-Term Inequality

This module develops Nevanlinna growth absorption outside finite-measure exceptional sets, the
complex two-function Wronskian, and Cartan's three-term truncated-counting inequality for
meromorphic sums `f₁ + f₂ + f₃ = 1`:

1. **Growth absorption**: any monotone nonnegative function `φ : ℝ → ℝ` on `Ici 1` satisfying
   `φ r ≤ C (log⁺ (φ r) + log r + 1)` outside a finite-measure exceptional set `E ⊆ ℝ`
   satisfies `φ =O[Filter.atTop] Real.log`
   (`isBigO_log_of_monotoneOn_eventually_notMem_volume_lt_top`), and in particular this holds for
   the Nevanlinna characteristic `characteristic f ⊤`
   (`isBigO_characteristic_log_of_eventually_notMem_volume_lt_top`).
2. **Two-function Wronskian**: `wronskianTwo f g = f * g' - f' * g` vanishes codiscretely only
   when `g` is a codiscrete constant multiple of `f`
   (`exists_const_eventuallyEq_codiscrete_of_wronskianTwo_eq_zero`), and when
   `f₁ + f₂ + f₃ = 1` the derivative Wronskians satisfy cyclic codiscrete equality
   (`wronskianTwo_deriv_cyclic`).
3. **Cartan's three-term inequality**: for meromorphic `f₁, f₂, f₃` with `f₁ + f₂ + f₃ = 1` and
   nonvanishing Wronskian `W(f₁', f₂')`, `T(r, f₁)` is bounded outside a finite-measure set by the
   sum of the `2`-truncated zero counting functions and `2` times the reduced pole counting
   functions (`characteristic_le_sum_truncatedLogCounting_two_of_add_add_eq_one`).

## Main declarations

* `ValueDistribution.isBigO_log_of_monotoneOn_eventually_notMem_volume_lt_top`
* `ValueDistribution.isBigO_characteristic_log_of_eventually_notMem_volume_lt_top`
* `ValueDistribution.wronskianTwo`, `ValueDistribution.wronskianTwo_def`,
  `ValueDistribution.wronskianTwo_apply`, `ValueDistribution.meromorphic_wronskianTwo`,
  `ValueDistribution.exists_const_eventuallyEq_codiscrete_of_wronskianTwo_eq_zero`,
  `ValueDistribution.wronskianTwo_deriv_cyclic`
* `ValueDistribution.characteristic_le_sum_truncatedLogCounting_two_of_add_add_eq_one`
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Section 1: Growth Absorption and Two-Function Wronskians -/

private lemma posLog_le_div_add_posLog {x A : ℝ} (hx : 0 ≤ x) (hA : 1 ≤ A) :
    Real.posLog x ≤ x / A + Real.posLog A := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  rcases le_or_gt x 1 with hx1 | hx1
  · have h0 : Real.posLog x = 0 :=
      (Real.posLog_eq_zero_iff x).mpr (by rwa [abs_of_nonneg hx])
    rw [h0]
    exact add_nonneg (div_nonneg hx hA_pos.le) Real.posLog_nonneg
  · have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlogx : Real.posLog x = Real.log x :=
      Real.posLog_eq_log (by rw [abs_of_nonneg hx]; exact hx1.le)
    have hdiv : Real.log (x / A) ≤ x / A - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx_pos hA_pos)
    rw [Real.log_div hx_pos.ne' hA_pos.ne'] at hdiv
    have hlogA : Real.log A ≤ Real.posLog A := le_max_right 0 (Real.log A)
    linarith

/-- If a monotone nonnegative function `φ : ℝ → ℝ` on `Ici 1` satisfies
`φ r ≤ C * (Real.posLog (φ r) + Real.log r + 1)` outside a set `E ⊆ ℝ` of finite Lebesgue measure,
then `φ =O[Filter.atTop] Real.log`. -/
theorem isBigO_log_of_monotoneOn_eventually_notMem_volume_lt_top {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici 1)) (hnn : ∀ ⦃r : ℝ⦄, 1 ≤ r → 0 ≤ φ r)
    {E : Set ℝ} (hE : volume E < ⊤) {C : ℝ}
    (hbd : ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E → φ r ≤ C * (Real.posLog (φ r) + Real.log r + 1)) :
    φ =O[atTop] Real.log := by
  let C₁ : ℝ := max C 1
  have hC₁ : 1 ≤ C₁ := le_max_right C 1
  let A : ℝ := 2 * C₁
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  let K : ℝ := 2 * C₁ * (1 + Real.posLog A)
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (add_nonneg zero_le_one Real.posLog_nonneg)
  have hpt : ∀ ⦃R : ℝ⦄, 1 ≤ R → R ∉ E → φ R ≤ K * (Real.log R + 1) := by
    intro R hR1 hRE
    have hL_pos : 0 ≤ Real.posLog (φ R) + Real.log R + 1 :=
      add_nonneg (add_nonneg Real.posLog_nonneg (Real.log_nonneg hR1)) zero_le_one
    have hbd₁ : φ R ≤ C₁ * (Real.posLog (φ R) + Real.log R + 1) :=
      (hbd hR1 hRE).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hL_pos)
    have hpl : Real.posLog (φ R) ≤ φ R / A + Real.posLog A :=
      posLog_le_div_add_posLog (hnn hR1) hA
    have hC₁_pl : C₁ * Real.posLog (φ R) ≤ φ R / 2 + C₁ * Real.posLog A := by
      have hmul := mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ C₁)
      have heq : C₁ * (φ R / A + Real.posLog A) = φ R / 2 + C₁ * Real.posLog A := by
        dsimp only [A]; field_simp [show C₁ ≠ 0 by linarith]
      linarith
    have hmul2 : φ R ≤ 2 * C₁ * (Real.log R + 1 + Real.posLog A) := by
      have hmul : C₁ * (Real.posLog (φ R) + Real.log R + 1) =
          C₁ * Real.posLog (φ R) + C₁ * (Real.log R + 1) := by ring
      linarith
    have hprod_le :
        Real.log R + 1 + Real.posLog A ≤ (1 + Real.posLog A) * (Real.log R + 1) := by
      nlinarith [Real.posLog_nonneg (x := A), Real.log_nonneg hR1]
    exact hmul2.trans <| calc 2 * C₁ * (Real.log R + 1 + Real.posLog A)
        ≤ 2 * C₁ * ((1 + Real.posLog A) * (Real.log R + 1)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = K * (Real.log R + 1) := by dsimp only [K]; ring
  let V : ℝ := (volume E).toReal + 1
  have hex_notMem : ∀ ⦃r : ℝ⦄, 1 ≤ r → ∃ R ∈ Icc r (r + V), R ∉ E := fun r _ ↦ by
    by_contra! hsub
    have hvol_le : volume (Icc r (r + V)) ≤ volume E := measure_mono fun x hx ↦ hsub x hx
    rw [Real.volume_Icc, show r + V - r = V by ring, ← ENNReal.ofReal_toReal hE.ne] at hvol_le
    have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hvol_le
    dsimp only [V] at hle; linarith
  refine IsBigO.of_bound (K * (2 + Real.log 2)) ?_
  filter_upwards [eventually_ge_atTop (max (Real.exp 1) V)] with r hr
  have hr_exp : Real.exp 1 ≤ r := (le_max_left _ _).trans hr
  have hrV : V ≤ r := (le_max_right _ _).trans hr
  have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr_exp
  obtain ⟨R, hRIcc, hRE⟩ := hex_notMem hr1
  have hR1 : 1 ≤ R := hr1.trans hRIcc.1
  have hlog_R : Real.log R ≤ Real.log 2 + Real.log r := by
    rw [← Real.log_mul two_ne_zero (zero_lt_one.trans_le hr1).ne']
    exact Real.log_le_log (zero_lt_one.trans_le hR1) (by linarith [hRIcc.2])
  have hlog_ge1 : 1 ≤ Real.log r := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr_exp
  have hlog_sum_le : Real.log R + 1 ≤ (2 + Real.log 2) * Real.log r := by
    have := le_mul_of_one_le_right (Real.log_nonneg one_le_two) hlog_ge1
    linarith
  have hbd_r : φ r ≤ K * (2 + Real.log 2) * Real.log r :=
    (hmono hr1 hR1 hRIcc.1).trans <| (hpt hR1 hRE).trans <|
      (mul_le_mul_of_nonneg_left hlog_sum_le hK_nn).trans_eq (by ring)
  rwa [Real.norm_of_nonneg (hnn hr1), Real.norm_of_nonneg (Real.log_nonneg hr1)]

/-- If a meromorphic function `f : ℂ → ℂ` satisfies
`characteristic f ⊤ r ≤ C * (Real.posLog (characteristic f ⊤ r) + Real.log r + 1)` outside a set
`E ⊆ ℝ` of finite Lebesgue measure, then `characteristic f ⊤ =O[Filter.atTop] Real.log`. -/
theorem isBigO_characteristic_log_of_eventually_notMem_volume_lt_top {f : ℂ → ℂ}
    (hf : Meromorphic f) {E : Set ℝ} (hE : volume E < ⊤) {C : ℝ}
    (hbd : ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
      characteristic f ⊤ r ≤ C * (Real.posLog (characteristic f ⊤ r) + Real.log r + 1)) :
    characteristic f ⊤ =O[atTop] Real.log :=
  isBigO_log_of_monotoneOn_eventually_notMem_volume_lt_top
    ((characteristic_monotoneOn hf).mono fun _ hx ↦ zero_lt_one.trans_le hx)
    (fun _ hr ↦ characteristic_nonneg hr) hE hbd

/-- The two-function Wronskian `f * g' - f' * g` on `ℂ`. -/
noncomputable def wronskianTwo (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

/-- Definitional formula for `ValueDistribution.wronskianTwo`. -/
theorem wronskianTwo_def (f g : ℂ → ℂ) :
    wronskianTwo f g = fun z ↦ f z * deriv g z - deriv f z * g z := by rfl

/-- Pointwise evaluation of `ValueDistribution.wronskianTwo`. -/
@[simp, grind =]
theorem wronskianTwo_apply (f g : ℂ → ℂ) (z : ℂ) :
    wronskianTwo f g z = f z * deriv g z - deriv f z * g z := by rfl

/-- The two-function Wronskian of two meromorphic functions is meromorphic. -/
theorem meromorphic_wronskianTwo {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) :
    Meromorphic (wronskianTwo f g) := by
  rw [wronskianTwo_def]
  exact (hf.mul hg.deriv).sub (hf.deriv.mul hg)

/-- If `f, g : ℂ → ℂ` are meromorphic, `f` does not vanish codiscretely, and `wronskianTwo f g`
vanishes codiscretely, then `g` is codiscretely a constant multiple of `f`. -/
theorem exists_const_eventuallyEq_codiscrete_of_wronskianTwo_eq_zero {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g) (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hw : wronskianTwo f g =ᶠ[codiscrete ℂ] 0) :
    ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun z ↦ c * f z := by
  have hf_ne_cod : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
      meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf hf0 z
  have hderiv_zero : deriv (g / f) =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hf.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hg.meromorphicOn.analyticAt_mem_codiscreteWithin, hf_ne_cod, hw]
      with z hfz_an hgz_an hfz_ne hzw
    have hdiv_eq := deriv_fun_div hgz_an.differentiableAt hfz_an.differentiableAt hfz_ne
    have hnum_eq : deriv g z * f z - g z * deriv f z = wronskianTwo f g z := by
      rw [wronskianTwo_apply]; ring
    rw [Pi.zero_apply, Pi.div_def, hdiv_eq, hnum_eq, hzw, Pi.zero_apply, zero_div]
  obtain ⟨c, hc⟩ := exists_const_eventuallyEq_codiscrete_of_deriv_eventuallyEq_zero
    (hg.div hf) hderiv_zero
  refine ⟨c, ?_⟩
  filter_upwards [hf_ne_cod, hc] with z hfz_ne hzc
  exact (div_eq_iff hfz_ne).mp hzc

/-! ### Section 2: Cartan's Three-Term Truncated-Counting Inequality -/

private lemma eventuallyEq_codiscrete_deriv_of_eventuallyEq {f g : ℂ → ℂ}
    (h : f =ᶠ[codiscrete ℂ] g) : deriv f =ᶠ[codiscrete ℂ] deriv g :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
    EventuallyEq.nhdsNE_deriv (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)

private lemma codiscrete_deriv_add_three_eq_zero {f₁ f₂ f₃ : ℂ → ℂ}
    (hf₁ : Meromorphic f₁) (hf₂ : Meromorphic f₂) (hf₃ : Meromorphic f₃)
    (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1) :
    (∀ᶠ z in codiscrete ℂ, deriv f₁ z + deriv f₂ z + deriv f₃ z = 0) ∧
      (∀ᶠ z in codiscrete ℂ,
        iteratedDeriv 2 f₁ z + iteratedDeriv 2 f₂ z + iteratedDeriv 2 f₃ z = 0) := by
  have han₁ : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f₁ z :=
    hf₁.meromorphicOn.analyticAt_mem_codiscreteWithin
  have han₂ : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f₂ z :=
    hf₂.meromorphicOn.analyticAt_mem_codiscreteWithin
  have han₃ : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f₃ z :=
    hf₃.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hd1 : ∀ᶠ z in codiscrete ℂ, deriv f₁ z + deriv f₂ z + deriv f₃ z = 0 := by
    filter_upwards [han₁, han₂, han₃] with z h1 h2 h3
    have hdiff : HasDerivAt (fun w ↦ f₁ w + f₂ w + f₃ w)
        (deriv f₁ z + deriv f₂ z + deriv f₃ z) z :=
      (h1.differentiableAt.hasDerivAt.add h2.differentiableAt.hasDerivAt).add
        h3.differentiableAt.hasDerivAt
    rw [show (fun w ↦ f₁ w + f₂ w + f₃ w) = fun _ ↦ (1 : ℂ) from funext hsum] at hdiff
    exact hdiff.unique (hasDerivAt_const z 1)
  have hd2_deriv : deriv (fun w ↦ deriv f₁ w + deriv f₂ w + deriv f₃ w) =ᶠ[codiscrete ℂ] 0 := by
    rw [← show deriv (0 : ℂ → ℂ) = 0 by ext w; simp]
    exact eventuallyEq_codiscrete_deriv_of_eventuallyEq hd1
  refine ⟨hd1, ?_⟩
  filter_upwards [han₁, han₂, han₃, hd2_deriv] with z h1 h2 h3 hdz
  have hdiff : HasDerivAt (fun w ↦ deriv f₁ w + deriv f₂ w + deriv f₃ w)
      (deriv (deriv f₁) z + deriv (deriv f₂) z + deriv (deriv f₃) z) z :=
    (h1.deriv.differentiableAt.hasDerivAt.add h2.deriv.differentiableAt.hasDerivAt).add
      h3.deriv.differentiableAt.hasDerivAt
  have h2eq (g : ℂ → ℂ) : iteratedDeriv 2 g z = deriv (deriv g) z := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2eq f₁, h2eq f₂, h2eq f₃, ← hdiff.deriv]
  exact hdz

/-- If three meromorphic functions `f₁, f₂, f₃ : ℂ → ℂ` satisfy `f₁ + f₂ + f₃ = 1` everywhere,
then `wronskianTwo (deriv f₁) (deriv f₂) =ᶠ[codiscrete ℂ] wronskianTwo (deriv f₂) (deriv f₃)`. -/
theorem wronskianTwo_deriv_cyclic {f₁ f₂ f₃ : ℂ → ℂ}
    (hf₁ : Meromorphic f₁) (hf₂ : Meromorphic f₂) (hf₃ : Meromorphic f₃)
    (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1) :
    wronskianTwo (deriv f₁) (deriv f₂) =ᶠ[codiscrete ℂ] wronskianTwo (deriv f₂) (deriv f₃) := by
  obtain ⟨hd1_cod, hd2_cod⟩ := codiscrete_deriv_add_three_eq_zero hf₁ hf₂ hf₃ hsum
  filter_upwards [hd1_cod, hd2_cod] with z hd1 hd2
  have h2eq (g : ℂ → ℂ) : iteratedDeriv 2 g z = deriv (deriv g) z := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [wronskianTwo_apply, ← h2eq]
  have hdf3 : deriv f₃ z = -deriv f₁ z - deriv f₂ z := by linear_combination hd1
  have hddf3 : iteratedDeriv 2 f₃ z = -iteratedDeriv 2 f₁ z - iteratedDeriv 2 f₂ z := by
    linear_combination hd2
  rw [hdf3, hddf3]
  ring

private lemma meromorphicOrderAt_logDeriv_ge_neg_one {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) z := by
  by_cases h0 : meromorphicOrderAt f z = 0
  · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num))
      (meromorphicOrderAt_logDeriv_nonneg (hf z) h0)
  · rw [meromorphicOrderAt_logDeriv_eq_neg_one h0
      (meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf hf0 z)]

private lemma iteratedDeriv_two_div_eventuallyEq_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    (fun w ↦ iteratedDeriv 2 f w / f w) =ᶠ[codiscrete ℂ]
      fun w ↦ deriv (logDeriv f) w + logDeriv f w ^ 2 := by
  have hf_ne : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
      meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf hf0 z
  filter_upwards [hf.meromorphicOn.analyticAt_mem_codiscreteWithin, hf_ne] with z hfz_an hfz_ne
  have hlog : logDeriv f = fun w ↦ deriv f w / f w := funext (logDeriv_apply f)
  have hdiv : HasDerivAt (fun w ↦ deriv f w / f w)
      ((deriv (deriv f) z * f z - deriv f z * deriv f z) / f z ^ 2) z :=
    hfz_an.deriv.differentiableAt.hasDerivAt.div hfz_an.differentiableAt.hasDerivAt hfz_ne
  have hdlog : deriv (logDeriv f) z =
      (deriv (deriv f) z * f z - deriv f z * deriv f z) / f z ^ 2 := by
    rw [hlog, hdiv.deriv]
  rw [hdlog, logDeriv_apply, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ,
    iteratedDeriv_one, div_pow]
  field_simp [hfz_ne]
  ring

private lemma meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    (-2 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ iteratedDeriv 2 f w / f w) z := by
  have heq : (fun w ↦ iteratedDeriv 2 f w / f w) =ᶠ[𝓝[≠] z]
      fun w ↦ deriv (logDeriv f) w + logDeriv f w ^ 2 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (iteratedDeriv_two_div_eventuallyEq_codiscrete hf hf0) z
  rw [meromorphicOrderAt_congr heq]
  set L : ℂ → ℂ := logDeriv f
  have hL : Meromorphic L := hf.logDeriv
  have hL_ge : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L z :=
    meromorphicOrderAt_logDeriv_ge_neg_one hf hf0 z
  by_cases hL_top : meromorphicOrderAt L z = ⊤
  · have hL0 : L =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp hL_top
    have hdL0 : deriv L =ᶠ[𝓝[≠] z] 0 := by simpa [deriv_const'] using hL0.nhdsNE_deriv
    have hsum0 : (fun w ↦ deriv L w + L w ^ 2) =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hdL0, hL0] with w hw1 hw2; simp [hw1, hw2]
    rw [meromorphicOrderAt_eq_top_iff.mpr hsum0]
    exact le_top
  · lift meromorphicOrderAt L z to ℤ using hL_top with m hm
    have hm_ge : -1 ≤ m := WithTop.coe_le_coe.mp hL_ge
    have hpow_ge : (-2 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ L w ^ 2) z := by
      change ((-2 : ℤ) : WithTop ℤ) ≤ _
      rw [show (fun w ↦ L w ^ 2) = L * L by ext w; simp [pow_two],
        meromorphicOrderAt_mul (hL z) (hL z), ← hm, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)
    have hderiv_ge : (-2 : WithTop ℤ) ≤ meromorphicOrderAt (deriv L) z := by
      rcases eq_or_lt_of_le hm_ge with hm_neg1 | hm_pos
      · have hm' : meromorphicOrderAt L z = ((-1 : ℤ) : WithTop ℤ) := by rw [← hm, hm_neg1]
        rw [meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hm']
        norm_cast
      · have hL_nn : 0 ≤ meromorphicOrderAt L z := by
          rw [← hm]; exact WithTop.coe_nonneg.mpr (by omega)
        obtain ⟨g, hga, hLg⟩ := (hL z).meromorphicOrderAt_nonneg_iff.mp hL_nn
        have hd_nn : 0 ≤ meromorphicOrderAt (deriv L) z :=
          (meromorphicOrderAt_congr hLg.nhdsNE_deriv).symm ▸ hga.deriv.meromorphicOrderAt_nonneg
        exact le_trans (WithTop.coe_le_coe.mpr (by norm_num)) hd_nn
    exact (le_min hderiv_ge hpow_ge).trans
      (meromorphicOrderAt_add (hL.deriv z) ((hL.pow (n := 2)) z))

private lemma meromorphicOrderAt_mul_sub_mul_ge_neg_three {a₁ b₁ a₂ b₂ : ℂ → ℂ} {z : ℂ}
    (ha₁m : MeromorphicAt a₁ z) (hb₁m : MeromorphicAt b₁ z)
    (ha₂m : MeromorphicAt a₂ z) (hb₂m : MeromorphicAt b₂ z)
    (ha₁ : (-1 : WithTop ℤ) ≤ meromorphicOrderAt a₁ z)
    (hb₁ : (-2 : WithTop ℤ) ≤ meromorphicOrderAt b₁ z)
    (ha₂ : (-1 : WithTop ℤ) ≤ meromorphicOrderAt a₂ z)
    (hb₂ : (-2 : WithTop ℤ) ≤ meromorphicOrderAt b₂ z) :
    (-3 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ a₁ w * b₁ w - a₂ w * b₂ w) z := by
  have h1 : (-3 : WithTop ℤ) ≤ meromorphicOrderAt (a₁ * b₁) z := by
    rw [meromorphicOrderAt_mul ha₁m hb₁m]; exact le_trans (by norm_cast) (add_le_add ha₁ hb₁)
  have h2 : (-3 : WithTop ℤ) ≤ meromorphicOrderAt (-(a₂ * b₂)) z := by
    rw [← meromorphicOrderAt_neg, meromorphicOrderAt_mul ha₂m hb₂m]
    exact le_trans (by norm_cast) (add_le_add ha₂ hb₂)
  rw [show (fun w ↦ a₁ w * b₁ w - a₂ w * b₂ w) = a₁ * b₁ + (-(a₂ * b₂)) by
    ext w; simp [sub_eq_add_neg]]
  exact (le_min h1 h2).trans (meromorphicOrderAt_add (ha₁m.mul hb₁m) (ha₂m.mul hb₂m).neg)

private lemma not_eventuallyEq_zero_of_eventuallyEq {u v : ℂ → ℂ}
    (huv : u =ᶠ[codiscrete ℂ] v) (hune : ¬ (u =ᶠ[codiscrete ℂ] 0)) :
    ¬ (v =ᶠ[codiscrete ℂ] 0) :=
  fun hv0 ↦ hune (huv.trans hv0)

private lemma meromorphicOrderAt_deriv_ge_of_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    {k : ℤ} (hk : 0 ≤ k) (hord : meromorphicOrderAt f z = k) :
    ((max (k - 1) 0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (deriv f) z ∧
      ((max (k - 2) 0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (deriv (deriv f)) z := by
  have hnn : 0 ≤ meromorphicOrderAt f z := by rw [hord]; exact WithTop.coe_nonneg.mpr hk
  obtain ⟨g, hga, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hnn
  have hg_ord : meromorphicOrderAt g z = k := (meromorphicOrderAt_congr hfg).symm.trans hord
  have hd_eq : deriv f =ᶠ[𝓝[≠] z] deriv g := hfg.nhdsNE_deriv
  have hdd_eq : deriv (deriv f) =ᶠ[𝓝[≠] z] deriv (deriv g) := hd_eq.nhdsNE_deriv
  have hd_nn : 0 ≤ meromorphicOrderAt (deriv f) z :=
    (meromorphicOrderAt_congr hd_eq).symm ▸ hga.deriv.meromorphicOrderAt_nonneg
  have hdd_nn : 0 ≤ meromorphicOrderAt (deriv (deriv f)) z :=
    (meromorphicOrderAt_congr hdd_eq).symm ▸ hga.deriv.deriv.meromorphicOrderAt_nonneg
  refine ⟨?_, ?_⟩
  · rcases le_or_gt k 0 with hk0 | hk1
    · rw [le_antisymm hk0 hk]; simpa using hd_nn
    · have hd_ord := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hk1.ne') hg_ord
      rw [meromorphicOrderAt_congr hd_eq, hd_ord]
      exact WithTop.coe_le_coe.mpr (by omega)
  · rcases le_or_gt k 1 with hk1 | hk2
    · rw [show max (k - 2) 0 = 0 by omega]; simpa using hdd_nn
    · have hd_ord := meromorphicOrderAt_deriv_eq_sub_one
        (Int.cast_ne_zero.mpr (by omega : k ≠ 0)) hg_ord
      have hdd_ord := meromorphicOrderAt_deriv_eq_sub_one
        (Int.cast_ne_zero.mpr (by omega : k - 1 ≠ 0)) hd_ord
      rw [meromorphicOrderAt_congr hdd_eq, hdd_ord]
      exact WithTop.coe_le_coe.mpr (by omega)

private lemma meromorphicOrderAt_wronskianTwo_deriv_ge {u v : ℂ → ℂ} (hu : Meromorphic u)
    (hv : Meromorphic v) {z : ℂ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : meromorphicOrderAt u z = a) (hvb : meromorphicOrderAt v z = b) :
    ((max (a - 2) 0 + max (b - 2) 0 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (wronskianTwo (deriv u) (deriv v)) z := by
  have ⟨hau1, hau2⟩ := meromorphicOrderAt_deriv_ge_of_nonneg hu ha hua
  have ⟨hbv1, hbv2⟩ := meromorphicOrderAt_deriv_ge_of_nonneg hv hb hvb
  have hau1' : ((max (a - 2) 0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (deriv u) z :=
    (WithTop.coe_le_coe.mpr (by omega)).trans hau1
  have hbv1' : ((max (b - 2) 0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (deriv v) z :=
    (WithTop.coe_le_coe.mpr (by omega)).trans hbv1
  have h1 : ((max (a - 2) 0 + max (b - 2) 0 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (deriv u * deriv (deriv v)) z := by
    rw [meromorphicOrderAt_mul (hu.deriv z) (hv.deriv.deriv z), WithTop.coe_add]
    exact add_le_add hau1' hbv2
  have h2 : ((max (a - 2) 0 + max (b - 2) 0 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (-(deriv (deriv u) * deriv v)) z := by
    rw [← meromorphicOrderAt_neg, meromorphicOrderAt_mul (hu.deriv.deriv z) (hv.deriv z),
      WithTop.coe_add]
    exact add_le_add hau2 hbv1'
  have hw_eq : wronskianTwo (deriv u) (deriv v) =
      deriv u * deriv (deriv v) + (-(deriv (deriv u) * deriv v)) := by
    ext w; rw [wronskianTwo_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.mul_apply]; ring
  rw [hw_eq]
  exact (le_min h1 h2).trans
    (meromorphicOrderAt_add ((hu.deriv.mul hv.deriv.deriv) z)
      ((hu.deriv.deriv.mul hv.deriv).neg z))

private lemma le_min_two_of_add_divisor_eq_wronskian {u v Δ : ℂ → ℂ} {z : ℂ}
    (hu : Meromorphic u) (hv : Meromorphic v)
    (hu_ne : ¬ (u =ᶠ[codiscrete ℂ] 0)) (hv_ne : ¬ (v =ᶠ[codiscrete ℂ] 0))
    (hW_ne : ¬ (wronskianTwo (deriv u) (deriv v) =ᶠ[codiscrete ℂ] 0))
    (hu_nn : 0 ≤ divisor u univ z) (hv_nn : 0 ≤ divisor v univ z)
    (hsum_div : divisor u univ z + divisor v univ z + divisor Δ univ z =
      divisor (wronskianTwo (deriv u) (deriv v)) univ z) :
    -divisor Δ univ z ≤ min (divisor u univ z) 2 + min (divisor v univ z) 2 := by
  have hord (w : ℂ → ℂ) (hw : Meromorphic w) (hw_ne : ¬ (w =ᶠ[codiscrete ℂ] 0)) :
      meromorphicOrderAt w z = (divisor w univ z : WithTop ℤ) := by
    have hntop := meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hw hw_ne z
    rw [divisor_apply hw.meromorphicOn (mem_univ z)]
    exact (WithTop.coe_untop₀_of_ne_top hntop).symm
  have hw_mero := meromorphic_wronskianTwo hu.deriv hv.deriv
  have hw_ge := meromorphicOrderAt_wronskianTwo_deriv_ge hu hv hu_nn hv_nn
    (hord u hu hu_ne) (hord v hv hv_ne)
  have hdiv_ge : max (divisor u univ z - 2) 0 + max (divisor v univ z - 2) 0 ≤
      divisor (wronskianTwo (deriv u) (deriv v)) univ z := by
    rw [divisor_apply hw_mero.meromorphicOn (mem_univ z)]
    have hntop := meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hw_mero hW_ne z
    lift meromorphicOrderAt (wronskianTwo (deriv u) (deriv v)) z to ℤ using hntop with w
    exact WithTop.coe_le_coe.mp hw_ge
  omega

private lemma not_pole_unique_of_add_add_eq_one {u v w : ℂ → ℂ}
    (hu : Meromorphic u) (hv : Meromorphic v) (hw : Meromorphic w)
    (hsum : ∀ z, u z + v z + w z = 1) (z : ℂ)
    (hdiv_v : 0 ≤ divisor v univ z) (hdiv_w : 0 ≤ divisor w univ z)
    (hv_ne : ¬ (v =ᶠ[codiscrete ℂ] 0)) (hw_ne : ¬ (w =ᶠ[codiscrete ℂ] 0)) :
    0 ≤ divisor u univ z := by
  have huv_ord : 0 ≤ meromorphicOrderAt v z := by
    rw [divisor_apply hv.meromorphicOn (mem_univ z)] at hdiv_v
    have hntop := meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hv hv_ne z
    lift meromorphicOrderAt v z to ℤ using hntop with n hn
    simpa [← hn] using hdiv_v
  have huw_ord : 0 ≤ meromorphicOrderAt w z := by
    rw [divisor_apply hw.meromorphicOn (mem_univ z)] at hdiv_w
    have hntop := meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hw hw_ne z
    lift meromorphicOrderAt w z to ℤ using hntop with n hn
    simpa [← hn] using hdiv_w
  have hu_eq : u = (fun _ ↦ (1 : ℂ)) + (-(v + w)) := by
    ext x; simp [← hsum x]
  have h1_ord : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z :=
    (analyticAt_const).meromorphicOrderAt_nonneg
  have hvw_ord : 0 ≤ meromorphicOrderAt (-(v + w)) z := by
    rw [← meromorphicOrderAt_neg]
    exact (le_min huv_ord huw_ord).trans (meromorphicOrderAt_add (hv z) (hw z))
  have hu_ord : 0 ≤ meromorphicOrderAt u z := by
    rw [hu_eq]
    exact (le_min h1_ord hvw_ord).trans
      (meromorphicOrderAt_add (Meromorphic.const 1 z) ((hv.add hw).neg z))
  rw [divisor_apply hu.meromorphicOn (mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr hu_ord

private lemma exists_divisor_eq_zero_of_add_add_eq_one_nonneg {f₁ f₂ f₃ : ℂ → ℂ}
    (hf₁ : Meromorphic f₁) (hf₂ : Meromorphic f₂) (hf₃ : Meromorphic f₃)
    (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1) (z : ℂ)
    (hf₁_ne : ¬ (f₁ =ᶠ[codiscrete ℂ] 0)) (hf₂_ne : ¬ (f₂ =ᶠ[codiscrete ℂ] 0))
    (hf₃_ne : ¬ (f₃ =ᶠ[codiscrete ℂ] 0))
    (hd₁ : 0 ≤ divisor f₁ univ z) (hd₂ : 0 ≤ divisor f₂ univ z) (hd₃ : 0 ≤ divisor f₃ univ z) :
    divisor f₁ univ z = 0 ∨ divisor f₂ univ z = 0 ∨ divisor f₃ univ z = 0 := by
  by_contra! hpos
  have hord (g : ℂ → ℂ) (hg : Meromorphic g) (hgne : ¬ (g =ᶠ[codiscrete ℂ] 0))
      (hdg : 0 < divisor g univ z) : 0 < meromorphicOrderAt g z := by
    have hntop := meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hg hgne z
    rw [divisor_apply hg.meromorphicOn (mem_univ z)] at hdg
    lift meromorphicOrderAt g z to ℤ using hntop with n hn
    simpa [← hn] using hdg
  have ho₁ := hord f₁ hf₁ hf₁_ne (lt_of_le_of_ne hd₁ (Ne.symm hpos.1))
  have ho₂ := hord f₂ hf₂ hf₂_ne (lt_of_le_of_ne hd₂ (Ne.symm hpos.2.1))
  have ho₃ := hord f₃ hf₃ hf₃_ne (lt_of_le_of_ne hd₃ (Ne.symm hpos.2.2))
  have hsum_ord : 0 < meromorphicOrderAt (f₁ + f₂ + f₃) z := by
    refine lt_of_lt_of_le (lt_min (lt_min ho₁ ho₂) ho₃) ?_
    exact (min_le_min_right _ (meromorphicOrderAt_add (hf₁ z) (hf₂ z))).trans
      (meromorphicOrderAt_add ((hf₁.add hf₂) z) (hf₃ z))
  have hsum_eq : f₁ + f₂ + f₃ = fun _ : ℂ ↦ (1 : ℂ) := funext hsum
  rw [hsum_eq, (analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq] at hsum_ord
  have h01 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
  rw [h01] at hsum_ord
  simp at hsum_ord

private lemma proximity_neg_top {g : ℂ → ℂ} (r : ℝ) :
    proximity (-g) ⊤ r = proximity g ⊤ r := by
  simp [proximity_top]

private lemma proximity_sub_top_le {g h : ℂ → ℂ} (hg : Meromorphic g) (hh : Meromorphic h)
    (r : ℝ) :
    proximity (g - h) ⊤ r ≤ proximity g ⊤ r + proximity h ⊤ r + Real.log 2 := by
  have heq : g - h = g + (-h) := sub_eq_add_neg g h
  rw [heq]
  have hadd := proximity_add_top_le hg hh.neg r
  rw [Pi.add_apply, Pi.add_apply, proximity_neg_top] at hadd
  exact hadd

private lemma proximity_mul_sub_mul_top_le {a₁ b₁ a₂ b₂ : ℂ → ℂ} (ha₁ : Meromorphic a₁)
    (hb₁ : Meromorphic b₁) (ha₂ : Meromorphic a₂) (hb₂ : Meromorphic b₂) (r : ℝ) :
    proximity (fun w ↦ a₁ w * b₁ w - a₂ w * b₂ w) ⊤ r ≤
      proximity a₁ ⊤ r + proximity b₁ ⊤ r + proximity a₂ ⊤ r + proximity b₂ ⊤ r + Real.log 2 := by
  have h1 : proximity (a₁ * b₁ - a₂ * b₂) ⊤ r ≤
      proximity (a₁ * b₁) ⊤ r + proximity (a₂ * b₂) ⊤ r + Real.log 2 :=
    proximity_sub_top_le (ha₁.mul hb₁) (ha₂.mul hb₂) r
  have h2 : proximity (a₁ * b₁) ⊤ r ≤ proximity a₁ ⊤ r + proximity b₁ ⊤ r := by
    simpa only [Pi.add_apply] using proximity_mul_top_le ha₁ hb₁ r
  have h3 : proximity (a₂ * b₂) ⊤ r ≤ proximity a₂ ⊤ r + proximity b₂ ⊤ r := by
    simpa only [Pi.add_apply] using proximity_mul_top_le ha₂ hb₂ r
  change proximity (a₁ * b₁ - a₂ * b₂) ⊤ r ≤ _
  linarith

/-- **Cartan's three-term truncated-counting inequality**: for meromorphic functions
`f₁, f₂, f₃ : ℂ → ℂ` with `f₁ + f₂ + f₃ = 1` not codiscretely zero and
`wronskianTwo (deriv f₁) (deriv f₂)` not codiscretely zero, `characteristic f₁ ⊤ r` is bounded
outside a measurable exceptional set of finite Lebesgue measure by the sum of the `2`-truncated
zero counting functions and `2` times the reduced pole counting functions, up to a standard
logarithmic error term. -/
theorem characteristic_le_sum_truncatedLogCounting_two_of_add_add_eq_one
    {f₁ f₂ f₃ : ℂ → ℂ} (hf₁ : Meromorphic f₁) (hf₂ : Meromorphic f₂) (hf₃ : Meromorphic f₃)
    (hsum : ∀ z, f₁ z + f₂ z + f₃ z = 1)
    (hf₁_ne : ¬ (f₁ =ᶠ[codiscrete ℂ] 0)) (hf₂_ne : ¬ (f₂ =ᶠ[codiscrete ℂ] 0))
    (hf₃_ne : ¬ (f₃ =ᶠ[codiscrete ℂ] 0))
    (hW : ¬ (wronskianTwo (deriv f₁) (deriv f₂) =ᶠ[codiscrete ℂ] 0)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
      characteristic f₁ ⊤ r ≤
        (((divisor f₁ Set.univ)⁺.truncate 2 (by norm_num)).logCounting r +
         ((divisor f₂ Set.univ)⁺.truncate 2 (by norm_num)).logCounting r +
         ((divisor f₃ Set.univ)⁺.truncate 2 (by norm_num)).logCounting r) +
        2 * (truncatedLogCounting f₁ ⊤ r + truncatedLogCounting f₂ ⊤ r +
          truncatedLogCounting f₃ ⊤ r) +
        C * (Real.posLog (max (characteristic f₁ ⊤ r)
          (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))) + Real.log r + 1) := by
  let L₁ : ℂ → ℂ := logDeriv f₁
  let L₂ : ℂ → ℂ := logDeriv f₂
  let L₃ : ℂ → ℂ := logDeriv f₃
  let M₁ : ℂ → ℂ := fun z ↦ iteratedDeriv 2 f₁ z / f₁ z
  let M₂ : ℂ → ℂ := fun z ↦ iteratedDeriv 2 f₂ z / f₂ z
  let M₃ : ℂ → ℂ := fun z ↦ iteratedDeriv 2 f₃ z / f₃ z
  let Δ₁₁ : ℂ → ℂ := fun z ↦ L₂ z * M₃ z - L₃ z * M₂ z
  let Δ₂₁ : ℂ → ℂ := fun z ↦ L₃ z * M₁ z - L₁ z * M₃ z
  let Δ₃₁ : ℂ → ℂ := fun z ↦ L₁ z * M₂ z - L₂ z * M₁ z
  let Δ : ℂ → ℂ := fun z ↦ Δ₁₁ z + Δ₂₁ z + Δ₃₁ z
  have hL₁_mero : Meromorphic L₁ := hf₁.logDeriv
  have hL₂_mero : Meromorphic L₂ := hf₂.logDeriv
  have hL₃_mero : Meromorphic L₃ := hf₃.logDeriv
  have hM₁_mero : Meromorphic M₁ := (meromorphic_iteratedDeriv hf₁ 2).div hf₁
  have hM₂_mero : Meromorphic M₂ := (meromorphic_iteratedDeriv hf₂ 2).div hf₂
  have hM₃_mero : Meromorphic M₃ := (meromorphic_iteratedDeriv hf₃ 2).div hf₃
  have hΔ₁₁_mero : Meromorphic Δ₁₁ := (hL₂_mero.mul hM₃_mero).sub (hL₃_mero.mul hM₂_mero)
  have hΔ₂₁_mero : Meromorphic Δ₂₁ := (hL₃_mero.mul hM₁_mero).sub (hL₁_mero.mul hM₃_mero)
  have hΔ₃₁_mero : Meromorphic Δ₃₁ := (hL₁_mero.mul hM₂_mero).sub (hL₂_mero.mul hM₁_mero)
  have hΔ_mero : Meromorphic Δ := (hΔ₁₁_mero.add hΔ₂₁_mero).add hΔ₃₁_mero
  have hord₁ : ∀ z, meromorphicOrderAt f₁ z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf₁ hf₁_ne
  have hord₂ : ∀ z, meromorphicOrderAt f₂ z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf₂ hf₂_ne
  have hord₃ : ∀ z, meromorphicOrderAt f₃ z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf₃ hf₃_ne
  have hf₁_nz : ∀ᶠ z in codiscrete ℂ, f₁ z ≠ 0 :=
    hf₁.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord₁ z
  have hf₂_nz : ∀ᶠ z in codiscrete ℂ, f₂ z ≠ 0 :=
    hf₂.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord₂ z
  have hf₃_nz : ∀ᶠ z in codiscrete ℂ, f₃ z ≠ 0 :=
    hf₃.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord₃ z
  obtain ⟨hd1_cod, hd2_cod⟩ := codiscrete_deriv_add_three_eq_zero hf₁ hf₂ hf₃ hsum
  have hf₁_mul_Δ : (fun z ↦ f₁ z * Δ z) =ᶠ[codiscrete ℂ] Δ₁₁ := by
    filter_upwards [hf₁_nz, hf₂_nz, hf₃_nz, hd1_cod, hd2_cod] with z hz1 hz2 hz3 hd1 hd2
    dsimp only [Δ, Δ₁₁, Δ₂₁, Δ₃₁, L₁, L₂, L₃, M₁, M₂, M₃]
    simp only [logDeriv_apply]
    have hsumz := hsum z
    have hf1_eq : f₁ z = 1 - f₂ z - f₃ z := by linear_combination hsumz
    have hdf1_eq : deriv f₁ z = -deriv f₂ z - deriv f₃ z := by linear_combination hd1
    have hddf1_eq : iteratedDeriv 2 f₁ z = -iteratedDeriv 2 f₂ z - iteratedDeriv 2 f₃ z := by
      linear_combination hd2
    field_simp [hz1, hz2, hz3]
    rw [hf1_eq, hdf1_eq, hddf1_eq]
    ring
  have hprod_Δ_12 : (fun z ↦ f₁ z * f₂ z * f₃ z * Δ z) =ᶠ[codiscrete ℂ]
      wronskianTwo (deriv f₁) (deriv f₂) := by
    filter_upwards [hf₁_nz, hf₂_nz, hf₃_nz, hd1_cod, hd2_cod] with z hz1 hz2 hz3 hd1 hd2
    have h2eq (g : ℂ → ℂ) : iteratedDeriv 2 g z = deriv (deriv g) z := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [Δ, Δ₁₁, Δ₂₁, Δ₃₁, L₁, L₂, L₃, M₁, M₂, M₃]
    simp only [logDeriv_apply, wronskianTwo_apply, ← h2eq]
    have hsumz := hsum z
    have hf3_eq : f₃ z = 1 - f₁ z - f₂ z := by linear_combination hsumz
    have hdf3_eq : deriv f₃ z = -deriv f₁ z - deriv f₂ z := by linear_combination hd1
    have hddf3_eq : iteratedDeriv 2 f₃ z = -iteratedDeriv 2 f₁ z - iteratedDeriv 2 f₂ z := by
      linear_combination hd2
    field_simp [hz1, hz2, hz3]
    rw [hf3_eq, hdf3_eq, hddf3_eq]
    ring
  have hW_23 : wronskianTwo (deriv f₁) (deriv f₂) =ᶠ[codiscrete ℂ]
      wronskianTwo (deriv f₂) (deriv f₃) :=
    wronskianTwo_deriv_cyclic hf₁ hf₂ hf₃ hsum
  have hsum_231 : ∀ z, f₂ z + f₃ z + f₁ z = 1 := fun z ↦ by linear_combination hsum z
  have hW_31 : wronskianTwo (deriv f₁) (deriv f₂) =ᶠ[codiscrete ℂ]
      wronskianTwo (deriv f₃) (deriv f₁) :=
    hW_23.trans (wronskianTwo_deriv_cyclic hf₂ hf₃ hf₁ hsum_231)
  have hprod_Δ_23 : (fun z ↦ f₁ z * f₂ z * f₃ z * Δ z) =ᶠ[codiscrete ℂ]
      wronskianTwo (deriv f₂) (deriv f₃) := hprod_Δ_12.trans hW_23
  have hprod_Δ_31 : (fun z ↦ f₁ z * f₂ z * f₃ z * Δ z) =ᶠ[codiscrete ℂ]
      wronskianTwo (deriv f₃) (deriv f₁) := hprod_Δ_12.trans hW_31
  have hΔ_ne : ¬ (Δ =ᶠ[codiscrete ℂ] 0) := fun hΔ0 ↦ hW <| by
    have h0 : (fun z ↦ f₁ z * f₂ z * f₃ z * Δ z) =ᶠ[codiscrete ℂ] 0 :=
      hΔ0.mono fun z hz ↦ by simp [hz]
    exact hprod_Δ_12.symm.trans h0
  have hΔ₁₁_ne : ¬ (Δ₁₁ =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
    have hΔ_nz : ∀ᶠ z in codiscrete ℂ, Δ z ≠ 0 :=
      hΔ_mero.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
        meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hΔ_mero hΔ_ne z
    have hfalse : ∀ᶠ z : ℂ in codiscrete ℂ, False := by
      filter_upwards [hf₁_nz, hΔ_nz, hf₁_mul_Δ, h0] with z hz1 hzΔ hmul hz0
      have hmul0 : f₁ z * Δ z = 0 := hmul.trans hz0
      exact (mul_ne_zero hz1 hzΔ) hmul0
    exact (Filter.Eventually.exists
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hfalse (0 : ℂ))).elim fun _ h ↦ h
  have hord_Δ : ∀ z, meromorphicOrderAt Δ z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hΔ_mero hΔ_ne
  have hord_Δ₁₁ : ∀ z, meromorphicOrderAt Δ₁₁ z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hΔ₁₁_mero hΔ₁₁_ne
  have hord_Δ₁₁_ge : ∀ z, (-3 : WithTop ℤ) ≤ meromorphicOrderAt Δ₁₁ z := fun z ↦
    meromorphicOrderAt_mul_sub_mul_ge_neg_three (hL₂_mero z) (hM₃_mero z)
      (hL₃_mero z) (hM₂_mero z) (meromorphicOrderAt_logDeriv_ge_neg_one hf₂ hf₂_ne z)
      (meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two hf₃ hf₃_ne z)
      (meromorphicOrderAt_logDeriv_ge_neg_one hf₃ hf₃_ne z)
      (meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two hf₂ hf₂_ne z)
  have hord_Δ_ge : ∀ z, (-3 : WithTop ℤ) ≤ meromorphicOrderAt Δ z := fun z ↦ by
    have h2 := meromorphicOrderAt_mul_sub_mul_ge_neg_three (hL₃_mero z) (hM₁_mero z)
      (hL₁_mero z) (hM₃_mero z) (meromorphicOrderAt_logDeriv_ge_neg_one hf₃ hf₃_ne z)
      (meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two hf₁ hf₁_ne z)
      (meromorphicOrderAt_logDeriv_ge_neg_one hf₁ hf₁_ne z)
      (meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two hf₃ hf₃_ne z)
    have h3 := meromorphicOrderAt_mul_sub_mul_ge_neg_three (hL₁_mero z) (hM₂_mero z)
      (hL₂_mero z) (hM₁_mero z) (meromorphicOrderAt_logDeriv_ge_neg_one hf₁ hf₁_ne z)
      (meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two hf₂ hf₂_ne z)
      (meromorphicOrderAt_logDeriv_ge_neg_one hf₂ hf₂_ne z)
      (meromorphicOrderAt_iteratedDeriv_two_div_ge_neg_two hf₁ hf₁_ne z)
    have h12 : (-3 : WithTop ℤ) ≤ meromorphicOrderAt (Δ₁₁ + Δ₂₁) z :=
      (le_min (hord_Δ₁₁_ge z) h2).trans (meromorphicOrderAt_add (hΔ₁₁_mero z) (hΔ₂₁_mero z))
    exact (le_min h12 h3).trans
      (meromorphicOrderAt_add ((hΔ₁₁_mero.add hΔ₂₁_mero) z) (hΔ₃₁_mero z))
  let D_rhs : Function.locallyFinsupp ℂ ℤ :=
    ((divisor f₁ univ)⁺.truncate 2 (by norm_num) +
     (divisor f₂ univ)⁺.truncate 2 (by norm_num) +
     (divisor f₃ univ)⁺.truncate 2 (by norm_num)) +
    2 • ((divisor f₁ univ)⁻.truncate₁ + (divisor f₂ univ)⁻.truncate₁ +
      (divisor f₃ univ)⁻.truncate₁)
  have hdiv_le : -divisor Δ univ + (divisor f₁ univ)⁻ ≤ D_rhs := fun z ↦ by
    simp only [D_rhs, Function.locallyFinsuppWithin.coe_add,
      Function.locallyFinsuppWithin.coe_neg, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.negPart_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, posPart_def, negPart_def, max_def]
    have hd_ge : -3 ≤ divisor Δ univ z := by
      rw [divisor_apply hΔ_mero.meromorphicOn (mem_univ z), ← WithTop.coe_le_coe,
        WithTop.coe_untop₀_of_ne_top (hord_Δ z)]
      exact hord_Δ_ge z
    have hd₁₁_ge : -3 ≤ divisor Δ₁₁ univ z := by
      rw [divisor_apply hΔ₁₁_mero.meromorphicOn (mem_univ z), ← WithTop.coe_le_coe,
        WithTop.coe_untop₀_of_ne_top (hord_Δ₁₁ z)]
      exact hord_Δ₁₁_ge z
    by_cases hpole : divisor f₁ univ z < 0 ∨ divisor f₂ univ z < 0 ∨ divisor f₃ univ z < 0
    · have htwo_poles :
          2 * min (max (-divisor f₁ univ z) 0) 1 +
          2 * min (max (-divisor f₂ univ z) 0) 1 +
          2 * min (max (-divisor f₃ univ z) 0) 1 ≥ 4 := by
        rcases hpole with h1 | h2 | h3
        · have h23 : divisor f₂ univ z < 0 ∨ divisor f₃ univ z < 0 := by
            by_contra! hnn
            exact (not_lt.mpr (not_pole_unique_of_add_add_eq_one hf₁ hf₂ hf₃ hsum z
              hnn.1 hnn.2 hf₂_ne hf₃_ne)) h1
          omega
        · have h13 : divisor f₁ univ z < 0 ∨ divisor f₃ univ z < 0 := by
            by_contra! hnn
            have hsum' : ∀ w, f₂ w + f₁ w + f₃ w = 1 := fun w ↦ by linear_combination hsum w
            exact (not_lt.mpr (not_pole_unique_of_add_add_eq_one hf₂ hf₁ hf₃ hsum' z
              hnn.1 hnn.2 hf₁_ne hf₃_ne)) h2
          omega
        · have h12 : divisor f₁ univ z < 0 ∨ divisor f₂ univ z < 0 := by
            by_contra! hnn
            have hsum' : ∀ w, f₃ w + f₁ w + f₂ w = 1 := fun w ↦ by linear_combination hsum w
            exact (not_lt.mpr (not_pole_unique_of_add_add_eq_one hf₃ hf₁ hf₂ hsum' z
              hnn.1 hnn.2 hf₁_ne hf₂_ne)) h3
          omega
      have hlhs : -divisor Δ univ z + max (-divisor f₁ univ z) 0 ≤ 3 := by
        rcases le_or_gt 0 (divisor f₁ univ z) with h1_nn | h1_neg
        · omega
        · have hmul_div : divisor f₁ univ z + divisor Δ univ z = divisor Δ₁₁ univ z := by
            have heq_div : divisor (f₁ * Δ) univ = divisor Δ₁₁ univ :=
              divisor_congr_codiscreteWithin hf₁_mul_Δ isOpen_univ
            rw [divisor_mul hf₁.meromorphicOn hΔ_mero.meromorphicOn
              (fun w _ ↦ hord₁ w) (fun w _ ↦ hord_Δ w)] at heq_div
            simpa [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] using
              congrArg (fun D ↦ D z) heq_div
          omega
      omega
    · push Not at hpole
      rcases hpole with ⟨h1_nn, h2_nn, h3_nn⟩
      have hzero := exists_divisor_eq_zero_of_add_add_eq_one_nonneg hf₁ hf₂ hf₃ hsum z
        hf₁_ne hf₂_ne hf₃_ne h1_nn h2_nn h3_nn
      have hprod_div_eq : ∀ (g : ℂ → ℂ)
          (heq : (fun w ↦ f₁ w * f₂ w * f₃ w * Δ w) =ᶠ[codiscrete ℂ] g),
          divisor f₁ univ z + divisor f₂ univ z + divisor f₃ univ z + divisor Δ univ z =
            divisor g univ z := fun g heq ↦ by
        have h1 : divisor (fun w ↦ f₁ w * f₂ w * f₃ w * Δ w) univ = divisor g univ :=
          divisor_congr_codiscreteWithin heq isOpen_univ
        have h12 : ∀ w ∈ univ, meromorphicOrderAt (f₁ * f₂) w ≠ ⊤ := fun w _ ↦ by
          rw [meromorphicOrderAt_mul (hf₁ w) (hf₂ w)]
          exact WithTop.add_ne_top.mpr ⟨hord₁ w, hord₂ w⟩
        have h123 : ∀ w ∈ univ, meromorphicOrderAt (f₁ * f₂ * f₃) w ≠ ⊤ := fun w _ ↦ by
          rw [meromorphicOrderAt_mul ((hf₁.mul hf₂) w) (hf₃ w)]
          exact WithTop.add_ne_top.mpr ⟨h12 w trivial, hord₃ w⟩
        have hmul_div : divisor (f₁ * f₂ * f₃ * Δ) univ =
            divisor f₁ univ + divisor f₂ univ + divisor f₃ univ + divisor Δ univ := by
          rw [divisor_mul (hf₁.mul hf₂ |>.mul hf₃).meromorphicOn hΔ_mero.meromorphicOn
            h123 (fun w _ ↦ hord_Δ w),
            divisor_mul (hf₁.mul hf₂).meromorphicOn hf₃.meromorphicOn h12
            (fun w _ ↦ hord₃ w),
            divisor_mul hf₁.meromorphicOn hf₂.meromorphicOn (fun w _ ↦ hord₁ w)
            (fun w _ ↦ hord₂ w)]
        simpa [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] using
          congrArg (fun D ↦ D z) (hmul_div.symm.trans h1)
      rcases hzero with h1_0 | h2_0 | h3_0
      · have hsum_div := hprod_div_eq (wronskianTwo (deriv f₂) (deriv f₃)) hprod_Δ_23
        rw [h1_0, zero_add] at hsum_div
        have hle := le_min_two_of_add_divisor_eq_wronskian hf₂ hf₃ hf₂_ne hf₃_ne
          (not_eventuallyEq_zero_of_eventuallyEq hW_23 hW) h2_nn h3_nn hsum_div
        omega
      · have hsum_div := hprod_div_eq (wronskianTwo (deriv f₃) (deriv f₁)) hprod_Δ_31
        have hsum_div' : divisor f₃ univ z + divisor f₁ univ z + divisor Δ univ z =
            divisor (wronskianTwo (deriv f₃) (deriv f₁)) univ z := by
          omega
        have hle := le_min_two_of_add_divisor_eq_wronskian hf₃ hf₁ hf₃_ne hf₁_ne
          (not_eventuallyEq_zero_of_eventuallyEq hW_31 hW) h3_nn h1_nn hsum_div'
        omega
      · have hsum_div := hprod_div_eq (wronskianTwo (deriv f₁) (deriv f₂)) hprod_Δ_12
        have hsum_div' : divisor f₁ univ z + divisor f₂ univ z + divisor Δ univ z =
            divisor (wronskianTwo (deriv f₁) (deriv f₂)) univ z := by
          omega
        have hle := le_min_two_of_add_divisor_eq_wronskian hf₁ hf₂ hf₁_ne hf₂_ne hW
          h1_nn h2_nn hsum_div'
        omega
  obtain ⟨E₁₁, hE₁₁_m, _, hE₁₁_v, C₁₁, hC₁₁, hbd₁₁⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf₁
  obtain ⟨E₂₁, hE₂₁_m, _, hE₂₁_v, C₂₁, hC₂₁, hbd₂₁⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf₂
  obtain ⟨E₃₁, hE₃₁_m, _, hE₃₁_v, C₃₁, hC₃₁, hbd₃₁⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf₃
  obtain ⟨E₁₂, hE₁₂_m, _, hE₁₂_v, C₁₂, hC₁₂, hbd₁₂⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf₁ 2
  obtain ⟨E₂₂, hE₂₂_m, _, hE₂₂_v, C₂₂, hC₂₂, hbd₂₂⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf₂ 2
  obtain ⟨E₃₂, hE₃₂_m, _, hE₃₂_v, C₃₂, hC₃₂, hbd₃₂⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf₃ 2
  let E : Set ℝ := E₁₁ ∪ E₂₁ ∪ E₃₁ ∪ E₁₂ ∪ E₂₂ ∪ E₃₂
  have hE_meas : MeasurableSet E :=
    ((((hE₁₁_m.union hE₂₁_m).union hE₃₁_m).union hE₁₂_m).union hE₂₂_m).union hE₃₂_m
  have hE_vol : volume E < ⊤ :=
    measure_union_lt_top (measure_union_lt_top (measure_union_lt_top
      (measure_union_lt_top (measure_union_lt_top hE₁₁_v hE₂₁_v) hE₃₁_v) hE₁₂_v) hE₂₂_v) hE₃₂_v
  let C_fmt : ℝ := max |Real.log ‖Δ 0‖| |Real.log ‖meromorphicTrailingCoeffAt Δ 0‖|
  have hC_fmt_nn : 0 ≤ C_fmt := le_trans (abs_nonneg _) (le_max_left _ _)
  let C : ℝ := 3 * (C₁₁ + C₂₁ + C₃₁ + C₁₂ + C₂₂ + C₃₂) + 6 * Real.log 2 + C_fmt
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith
  refine ⟨E, hE_meas, hE_vol, C, hC_nn, fun r hr1 hrE ↦ ?_⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hrE₁₁ : r ∉ E₁₁ := fun h ↦ hrE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hrE₂₁ : r ∉ E₂₁ := fun h ↦ hrE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hrE₃₁ : r ∉ E₃₁ := fun h ↦ hrE (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hrE₁₂ : r ∉ E₁₂ := fun h ↦ hrE (Or.inl (Or.inl (Or.inr h)))
  have hrE₂₂ : r ∉ E₂₂ := fun h ↦ hrE (Or.inl (Or.inr h))
  have hrE₃₂ : r ∉ E₃₂ := fun h ↦ hrE (Or.inr h)
  have hf₁_div_eq : f₁ =ᶠ[codiscrete ℂ] Δ₁₁ * Δ⁻¹ := by
    have hΔ_nz : ∀ᶠ z in codiscrete ℂ, Δ z ≠ 0 :=
      hΔ_mero.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord_Δ z
    filter_upwards [hf₁_mul_Δ, hΔ_nz] with z hmul hzΔ
    calc f₁ z = (f₁ z * Δ z) * (Δ z)⁻¹ := (mul_inv_cancel_right₀ hzΔ (f₁ z)).symm
      _ = Δ₁₁ z * (Δ z)⁻¹ := by rw [hmul]
  have hprox_f₁ : proximity f₁ ⊤ r ≤ proximity Δ₁₁ ⊤ r + proximity Δ 0 r := by
    rw [proximity_congr_codiscrete hf₁_div_eq hr0, ← proximity_inv (f := Δ)]
    simpa only [Pi.add_apply] using proximity_mul_top_le hΔ₁₁_mero hΔ_mero.inv r
  have hlog_div_Δ : (divisor Δ univ).logCounting r ≤
      proximity Δ ⊤ r - proximity Δ 0 r + C_fmt := by
    rw [log_counting_zero_sub_logCounting_top, Pi.sub_apply]
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hΔ_mero (R := r))).1
    have hTΔ : characteristic Δ ⊤ r = proximity Δ ⊤ r + logCounting Δ ⊤ r := rfl
    have hTΔ_inv : characteristic Δ⁻¹ ⊤ r = proximity Δ 0 r + logCounting Δ 0 r := by
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv]
    dsimp only [C_fmt]
    linarith
  have hN_split : logCounting f₁ ⊤ r =
      (-divisor Δ univ + (divisor f₁ univ)⁻).logCounting r + (divisor Δ univ).logCounting r := by
    rw [logCounting_top, map_add, Pi.add_apply, map_neg, Pi.neg_apply]
    ring
  have hlog_le := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
  have hD_rhs_eq : D_rhs.logCounting r =
      (((divisor f₁ univ)⁺.truncate 2 (by norm_num)).logCounting r +
       ((divisor f₂ univ)⁺.truncate 2 (by norm_num)).logCounting r +
       ((divisor f₃ univ)⁺.truncate 2 (by norm_num)).logCounting r) +
      2 * (truncatedLogCounting f₁ ⊤ r + truncatedLogCounting f₂ ⊤ r +
        truncatedLogCounting f₃ ⊤ r) := by
    dsimp only [D_rhs]
    simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, truncatedLogCounting_top]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have hchar_f₁ : characteristic f₁ ⊤ r = proximity f₁ ⊤ r + logCounting f₁ ⊤ r := rfl
  have hprox_Δ₁₁ : proximity Δ₁₁ ⊤ r ≤
      proximity L₂ ⊤ r + proximity M₃ ⊤ r + proximity L₃ ⊤ r + proximity M₂ ⊤ r + Real.log 2 :=
    proximity_mul_sub_mul_top_le hL₂_mero hM₃_mero hL₃_mero hM₂_mero r
  have hprox_Δ₂₁ : proximity Δ₂₁ ⊤ r ≤
      proximity L₃ ⊤ r + proximity M₁ ⊤ r + proximity L₁ ⊤ r + proximity M₃ ⊤ r + Real.log 2 :=
    proximity_mul_sub_mul_top_le hL₃_mero hM₁_mero hL₁_mero hM₃_mero r
  have hprox_Δ₃₁ : proximity Δ₃₁ ⊤ r ≤
      proximity L₁ ⊤ r + proximity M₂ ⊤ r + proximity L₂ ⊤ r + proximity M₁ ⊤ r + Real.log 2 :=
    proximity_mul_sub_mul_top_le hL₁_mero hM₂_mero hL₂_mero hM₁_mero r
  have hprox_Δ : proximity Δ ⊤ r ≤
      proximity Δ₁₁ ⊤ r + proximity Δ₂₁ ⊤ r + proximity Δ₃₁ ⊤ r + 2 * Real.log 2 := by
    have h1 : proximity ((Δ₁₁ + Δ₂₁) + Δ₃₁) ⊤ r ≤
        proximity (Δ₁₁ + Δ₂₁) ⊤ r + proximity Δ₃₁ ⊤ r + Real.log 2 := by
      simpa only [Pi.add_apply] using proximity_add_top_le (hΔ₁₁_mero.add hΔ₂₁_mero) hΔ₃₁_mero r
    have h2 : proximity (Δ₁₁ + Δ₂₁) ⊤ r ≤
        proximity Δ₁₁ ⊤ r + proximity Δ₂₁ ⊤ r + Real.log 2 := by
      simpa only [Pi.add_apply] using proximity_add_top_le hΔ₁₁_mero hΔ₂₁_mero r
    change proximity ((Δ₁₁ + Δ₂₁) + Δ₃₁) ⊤ r ≤ _
    linarith
  let X : ℝ := Real.posLog (max (characteristic f₁ ⊤ r)
    (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))) + Real.log r + 1
  have hX_ge1 : 1 ≤ X := by
    dsimp only [X]
    linarith [Real.posLog_nonneg (x := max (characteristic f₁ ⊤ r)
      (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))), Real.log_nonneg hr1]
  have hpl₁ : Real.posLog (characteristic f₁ ⊤ r) ≤
      Real.posLog (max (characteristic f₁ ⊤ r)
        (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))) :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1)) (le_max_left _ _)
  have hpl₂ : Real.posLog (characteristic f₂ ⊤ r) ≤
      Real.posLog (max (characteristic f₁ ⊤ r)
        (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))) :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1))
      ((le_max_left _ _).trans (le_max_right _ _))
  have hpl₃ : Real.posLog (characteristic f₃ ⊤ r) ≤
      Real.posLog (max (characteristic f₁ ⊤ r)
        (max (characteristic f₂ ⊤ r) (characteristic f₃ ⊤ r))) :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hL₁_bd : proximity L₁ ⊤ r ≤ C₁₁ * X :=
    (hbd₁₁ hr1 hrE₁₁).1.trans (mul_le_mul_of_nonneg_left (by dsimp only [X]; linarith)
      (by linarith))
  have hL₂_bd : proximity L₂ ⊤ r ≤ C₂₁ * X :=
    (hbd₂₁ hr1 hrE₂₁).1.trans (mul_le_mul_of_nonneg_left (by dsimp only [X]; linarith)
      (by linarith))
  have hL₃_bd : proximity L₃ ⊤ r ≤ C₃₁ * X :=
    (hbd₃₁ hr1 hrE₃₁).1.trans (mul_le_mul_of_nonneg_left (by dsimp only [X]; linarith)
      (by linarith))
  have hM₁_bd : proximity M₁ ⊤ r ≤ C₁₂ * X :=
    (hbd₁₂ hr1 hrE₁₂).1.trans (mul_le_mul_of_nonneg_left (by dsimp only [X]; linarith)
      (by linarith))
  have hM₂_bd : proximity M₂ ⊤ r ≤ C₂₂ * X :=
    (hbd₂₂ hr1 hrE₂₂).1.trans (mul_le_mul_of_nonneg_left (by dsimp only [X]; linarith)
      (by linarith))
  have hM₃_bd : proximity M₃ ⊤ r ≤ C₃₂ * X :=
    (hbd₃₂ hr1 hrE₃₂).1.trans (mul_le_mul_of_nonneg_left (by dsimp only [X]; linarith)
      (by linarith))
  have hlog2_le : Real.log 2 ≤ Real.log 2 * X :=
    le_mul_of_one_le_right (Real.log_nonneg one_le_two) hX_ge1
  have hCfmt_le : C_fmt ≤ C_fmt * X := le_mul_of_one_le_right hC_fmt_nn hX_ge1
  have hC₁₁X : 0 ≤ C₁₁ * X := mul_nonneg (by linarith) (by linarith)
  have hC₁₂X : 0 ≤ C₁₂ * X := mul_nonneg (by linarith) (by linarith)
  have hCX_eq : C * X = 3 * (C₁₁ * X + C₂₁ * X + C₃₁ * X + C₁₂ * X + C₂₂ * X + C₃₂ * X) +
      6 * (Real.log 2 * X) + C_fmt * X := by
    dsimp only [C]; ring
  linarith

end ValueDistribution
