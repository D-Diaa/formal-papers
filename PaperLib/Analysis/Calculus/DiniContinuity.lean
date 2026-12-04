module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Interval Dini Moduli, $C^{1,\mathrm{Dini}}$ Maps, Graph Shears, and Regular Curves

This module develops moduli of continuity on the unit interval $[0, 1]$, the Dini integral
$[\vartheta]_{\mathrm{Dini}} = \int_0^1 \vartheta(t) \frac{dt}{t}$, dyadic series equivalence for
nondecreasing moduli, explicit Hölder and logarithmic non-Hölder Dini witnesses, Fréchet
derivative moduli of continuity and first-order Taylor–Dini remainder bounds, Euclidean graph
shears $\Psi(x_1, x') = (x_1, x' + \psi(x_1))$, and compact regular $C^1$ and
$C^{1,\mathrm{Dini}}$ curves (both open arcs and closed curves parametrized over an additive
circle).

## Main declarations

* `DiniContinuity.IsUnitModulus`, `DiniContinuity.eDiniIntegral`, `DiniContinuity.diniIntegral`,
  `DiniContinuity.IsDiniModulus`: unit-interval moduli of continuity and Dini integrability on
  $(0, 1]$.
* `DiniContinuity.eDiniIntegral_le_log_two_mul_tsum`,
  `DiniContinuity.tsum_dyadic_le_add_eDiniIntegral`,
  `DiniContinuity.tsum_dilated_dyadic_le`: two-sided equivalence between the dyadic sum
  $\sum_{k=0}^\infty \vartheta(2^{-k})$ and $\vartheta(1) + \int_0^1 \vartheta(t)\frac{dt}{t}$.
* `DiniContinuity.holderUnitModulus`, `DiniContinuity.logUnitModulus`,
  `DiniContinuity.isDiniModulus_holderUnitModulus`,
  `DiniContinuity.isDiniModulus_logUnitModulus`,
  `DiniContinuity.not_exists_holder_bound_logUnitModulus`: Hölder Dini moduli and the logarithmic
  Dini modulus $(\log(e/t))^{-(1+\varepsilon)}$ ($\varepsilon > 0$) admitting no positive-order
  Hölder bound.
* `DiniContinuity.derivOscSet`, `DiniContinuity.derivModulusOn`, `DiniContinuity.derivModulus`,
  `DiniContinuity.IsC1DiniOn`, `DiniContinuity.IsC1Dini`,
  `DiniContinuity.norm_sub_fderiv_le_derivModulus`: Fréchet derivative moduli, $C^{1,\mathrm{Dini}}$
  maps, and first-order Taylor–Dini remainder bounds.
* `DiniContinuity.firstCoord`, `DiniContinuity.graphOffset`, `DiniContinuity.graphShearEquiv`,
  `DiniContinuity.coordAxisOne`, `DiniContinuity.biLipschitzWith_graphShearEquiv`: Euclidean graph
  shear homeomorphisms and global bi-Lipschitz distortion bounds.
* `DiniContinuity.cyclicDist`, `DiniContinuity.cyclicDerivModulus`,
  `DiniContinuity.IsOpenRegularC1Param`, `DiniContinuity.IsClosedRegularC1Param`,
  `DiniContinuity.IsRegularC1Curve`, `DiniContinuity.IsOpenRegularC1DiniCurve`,
  `DiniContinuity.IsClosedRegularC1DiniCurve`, `DiniContinuity.IsRegularC1DiniCurve`: compact
  regular $C^1$ and $C^{1,\mathrm{Dini}}$ curves parametrized by arc length.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace DiniContinuity

/-! ### 1. Unit-Interval Moduli of Continuity and the Dini Integral -/

/-- A function `ϑ : ℝ → ℝ` is a **modulus of continuity on `[0, 1]`** if `ϑ 0 = 0`, `ϑ` is
nondecreasing on `[0, 1]`, and `ϑ t → 0` as `t → 0⁺`. -/
def IsUnitModulus (ϑ : ℝ → ℝ) : Prop :=
  ϑ 0 = 0 ∧ MonotoneOn ϑ (Icc 0 1) ∧ Tendsto ϑ (𝓝[>] 0) (𝓝 0)

/-- Definitional expansion of `IsUnitModulus`. -/
theorem isUnitModulus_def (ϑ : ℝ → ℝ) :
    IsUnitModulus ϑ = (ϑ 0 = 0 ∧ MonotoneOn ϑ (Icc 0 1) ∧ Tendsto ϑ (𝓝[>] 0) (𝓝 0)) :=
  rfl

/-- Logical characterization of `IsUnitModulus`. -/
@[simp, grind =]
theorem isUnitModulus_iff {ϑ : ℝ → ℝ} :
    IsUnitModulus ϑ ↔ ϑ 0 = 0 ∧ MonotoneOn ϑ (Icc 0 1) ∧ Tendsto ϑ (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A unit-interval modulus of continuity vanishes at `0`. -/
theorem IsUnitModulus.apply_zero {ϑ : ℝ → ℝ} (hϑ : IsUnitModulus ϑ) : ϑ 0 = 0 :=
  hϑ.1

/-- A unit-interval modulus of continuity is monotone nondecreasing on `[0, 1]`. -/
theorem IsUnitModulus.monotoneOn {ϑ : ℝ → ℝ} (hϑ : IsUnitModulus ϑ) :
    MonotoneOn ϑ (Icc 0 1) :=
  hϑ.2.1

/-- Right-hand limit `ϑ t → 0` as `t → 0⁺` for a unit-interval modulus. -/
theorem IsUnitModulus.tendsto_zero {ϑ : ℝ → ℝ} (hϑ : IsUnitModulus ϑ) :
    Tendsto ϑ (𝓝[>] 0) (𝓝 0) :=
  hϑ.2.2

/-- Every unit-interval modulus of continuity is nonnegative on `[0, 1]`. -/
theorem IsUnitModulus.nonneg {ϑ : ℝ → ℝ} (hϑ : IsUnitModulus ϑ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ ϑ t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simpa [hϑ.apply_zero] using hϑ.monotoneOn h0 ht ht.1

/-- The identically zero function is a unit-interval modulus of continuity. -/
theorem isUnitModulus_zero : IsUnitModulus (fun _ : ℝ ↦ 0) :=
  ⟨rfl, monotoneOn_const, tendsto_const_nhds⟩

/-- Pointwise addition preserves `IsUnitModulus`. -/
theorem IsUnitModulus.add {ϑ₁ ϑ₂ : ℝ → ℝ} (h₁ : IsUnitModulus ϑ₁) (h₂ : IsUnitModulus ϑ₂) :
    IsUnitModulus (fun t ↦ ϑ₁ t + ϑ₂ t) :=
  ⟨by simp [h₁.apply_zero, h₂.apply_zero], h₁.monotoneOn.add h₂.monotoneOn,
    by simpa using h₁.tendsto_zero.add h₂.tendsto_zero⟩

/-- Nonnegative scalar multiplication preserves `IsUnitModulus`. -/
theorem IsUnitModulus.const_mul {ϑ : ℝ → ℝ} (hϑ : IsUnitModulus ϑ) {c : ℝ} (hc : 0 ≤ c) :
    IsUnitModulus (fun t ↦ c * ϑ t) :=
  ⟨by simp [hϑ.apply_zero],
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hϑ.monotoneOn hx hy hxy) hc,
    by simpa using hϑ.tendsto_zero.const_mul c⟩

/-- Extended-nonnegative **Dini integral** `∫⁻_{t ∈ (0, 1]} ϑ(t) / t dt` in `ℝ≥0∞`. -/
def eDiniIntegral (ϑ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (ϑ t / t)

/-- Definitional expansion of `eDiniIntegral`. -/
theorem eDiniIntegral_def (ϑ : ℝ → ℝ) :
    eDiniIntegral ϑ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (ϑ t / t) :=
  rfl

/-- Real-valued **Dini integral** `[ϑ]_{\mathrm{Dini}} = ∫_{t ∈ (0, 1]} ϑ(t) / t dt`. -/
def diniIntegral (ϑ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, ϑ t / t

/-- Definitional expansion of `diniIntegral`. -/
theorem diniIntegral_def (ϑ : ℝ → ℝ) :
    diniIntegral ϑ = ∫ t in Ioc (0 : ℝ) 1, ϑ t / t :=
  rfl

/-- A function `ϑ : ℝ → ℝ` is a **Dini modulus** on `[0, 1]` if it is a unit-interval modulus of
continuity and `t ↦ ϑ t / t` is Lebesgue integrable on `(0, 1]`. -/
def IsDiniModulus (ϑ : ℝ → ℝ) : Prop :=
  IsUnitModulus ϑ ∧ IntegrableOn (fun t ↦ ϑ t / t) (Ioc (0 : ℝ) 1) volume

/-- Definitional expansion of `IsDiniModulus`. -/
theorem isDiniModulus_def (ϑ : ℝ → ℝ) :
    IsDiniModulus ϑ =
      (IsUnitModulus ϑ ∧ IntegrableOn (fun t ↦ ϑ t / t) (Ioc (0 : ℝ) 1) volume) :=
  rfl

/-- Logical characterization of `IsDiniModulus`. -/
@[simp, grind =]
theorem isDiniModulus_iff {ϑ : ℝ → ℝ} :
    IsDiniModulus ϑ ↔
      IsUnitModulus ϑ ∧ IntegrableOn (fun t ↦ ϑ t / t) (Ioc (0 : ℝ) 1) volume :=
  Iff.rfl

/-- Underlying `IsUnitModulus` of a Dini modulus. -/
theorem IsDiniModulus.isUnitModulus {ϑ : ℝ → ℝ} (hϑ : IsDiniModulus ϑ) : IsUnitModulus ϑ :=
  hϑ.1

/-- Underlying `IntegrableOn` property of a Dini modulus on `(0, 1]`. -/
theorem IsDiniModulus.integrableOn {ϑ : ℝ → ℝ} (hϑ : IsDiniModulus ϑ) :
    IntegrableOn (fun t ↦ ϑ t / t) (Ioc (0 : ℝ) 1) volume :=
  hϑ.2

/-- The zero function is a Dini modulus. -/
theorem isDiniModulus_zero : IsDiniModulus (fun _ : ℝ ↦ 0) :=
  ⟨isUnitModulus_zero, by simp⟩

/-- Pointwise addition preserves `IsDiniModulus`. -/
theorem IsDiniModulus.add {ϑ₁ ϑ₂ : ℝ → ℝ} (h₁ : IsDiniModulus ϑ₁) (h₂ : IsDiniModulus ϑ₂) :
    IsDiniModulus (fun t ↦ ϑ₁ t + ϑ₂ t) :=
  ⟨h₁.1.add h₂.1,
    IntegrableOn.congr_fun (h₁.2.add h₂.2) (fun t _ ↦ (add_div (ϑ₁ t) (ϑ₂ t) t).symm)
      measurableSet_Ioc⟩

/-- Nonnegative scalar multiplication preserves `IsDiniModulus`. -/
theorem IsDiniModulus.const_mul {ϑ : ℝ → ℝ} (hϑ : IsDiniModulus ϑ) {c : ℝ} (hc : 0 ≤ c) :
    IsDiniModulus (fun t ↦ c * ϑ t) :=
  ⟨hϑ.1.const_mul hc,
    IntegrableOn.congr_fun (hϑ.2.const_mul c) (fun t _ ↦ (mul_div_assoc c (ϑ t) t).symm)
      measurableSet_Ioc⟩

private lemma aestronglyMeasurable_div_of_monotoneOn {ϑ : ℝ → ℝ}
    (hmono : MonotoneOn ϑ (Icc (0 : ℝ) 1)) :
    AEStronglyMeasurable (fun t ↦ ϑ t / t) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then ϑ 0 else if t ≤ 1 then ϑ t else ϑ 1
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg_mono : Monotone g := fun x y hxy ↦ by
    dsimp only [g]
    by_cases hx0 : x ≤ 0
    · rw [ite_eq_left hx0]
      by_cases hy0 : y ≤ 0
      · rw [ite_eq_left hy0]
      · rw [ite_eq_right hy0]
        by_cases hy1 : y ≤ 1
        · rw [ite_eq_left hy1]
          exact hmono h0_mem ⟨le_of_not_ge hy0, hy1⟩ (le_of_not_ge hy0)
        · rw [ite_eq_right hy1]; exact hmono h0_mem h1_mem zero_le_one
    · have hy0 : ¬ y ≤ 0 := not_le_of_gt ((lt_of_not_ge hx0).trans_le hxy)
      rw [ite_eq_right hx0, ite_eq_right hy0]
      by_cases hy1 : y ≤ 1
      · have hx1 : x ≤ 1 := hxy.trans hy1
        rw [ite_eq_left hx1, ite_eq_left hy1]
        exact hmono ⟨le_of_not_ge hx0, hx1⟩ ⟨le_of_not_ge hy0, hy1⟩ hxy
      · rw [ite_eq_right hy1]
        by_cases hx1 : x ≤ 1
        · rw [ite_eq_left hx1]; exact hmono ⟨le_of_not_ge hx0, hx1⟩ h1_mem hx1
        · rw [ite_eq_right hx1]
  refine (hg_mono.measurable.mul measurable_id.inv).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change g t * t⁻¹ = ϑ t / t
  dsimp only [g]
  rw [ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2, div_eq_mul_inv]

/-- For a nondecreasing nonnegative function on `[0, 1]`, Lebesgue integrability of `ϑ(t)/t` on
`(0, 1]` is equivalent to finiteness of `eDiniIntegral ϑ`. -/
theorem integrableOn_div_iff_eDiniIntegral_lt_top {ϑ : ℝ → ℝ}
    (hmono : MonotoneOn ϑ (Icc (0 : ℝ) 1))
    (hnonneg : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ ϑ t) :
    IntegrableOn (fun t ↦ ϑ t / t) (Ioc (0 : ℝ) 1) volume ↔ eDiniIntegral ϑ < ⊤ := by
  rw [IntegrableOn, Integrable, and_iff_right (aestronglyMeasurable_div_of_monotoneOn hmono),
    hasFiniteIntegral_iff_norm]
  have heq : (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖ϑ t / t‖) = eDiniIntegral ϑ := by
    rw [eDiniIntegral_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (hnonneg t ht) ht.1.le)]
  rw [heq]

/-- A unit-interval modulus of continuity is a Dini modulus iff `eDiniIntegral ϑ < ⊤`. -/
theorem IsUnitModulus.isDiniModulus_iff_eDiniIntegral_lt_top {ϑ : ℝ → ℝ} (hϑ : IsUnitModulus ϑ) :
    IsDiniModulus ϑ ↔ eDiniIntegral ϑ < ⊤ := by
  rw [isDiniModulus_iff, and_iff_right hϑ]
  exact integrableOn_div_iff_eDiniIntegral_lt_top hϑ.monotoneOn
    fun t ht ↦ hϑ.nonneg ⟨ht.1.le, ht.2⟩

/-- For any Dini modulus, `ENNReal.ofReal (diniIntegral ϑ) = eDiniIntegral ϑ`. -/
theorem IsDiniModulus.ofReal_diniIntegral {ϑ : ℝ → ℝ} (hϑ : IsDiniModulus ϑ) :
    ENNReal.ofReal (diniIntegral ϑ) = eDiniIntegral ϑ := by
  rw [diniIntegral_def, eDiniIntegral_def]
  refine ofReal_integral_eq_lintegral_ofReal hϑ.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_nonneg (hϑ.1.nonneg ⟨ht.1.le, ht.2⟩) ht.1.le

/-! ### 2. Dyadic Series Equivalence for Nondecreasing Moduli -/

private lemma dyadic_Ioc_Union :
    (⋃ k : ℕ, Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) = Ioc (0 : ℝ) 1 := by
  ext t
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := pow_pos (by norm_num) _
    refine ⟨lt_trans hpos hlo, hhi.trans ?_⟩
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rintro ⟨ht0, ht1⟩
    have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < t := by
      have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact (hlim.eventually (gt_mem_nhds ht0)).exists
    classical
    let k := Nat.find hex
    have hk : (2 : ℝ)⁻¹ ^ (k + 1) < t := Nat.find_spec hex
    refine ⟨k, hk, ?_⟩
    rcases eq_or_ne k 0 with hk0 | hkne
    · rw [hk0, pow_zero]; exact ht1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hmin := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
      rw [hm]
      exact not_lt.mp hmin

private lemma pairwise_disjoint_dyadic_Ioc :
    Pairwise (Disjoint on fun k : ℕ ↦ Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_iff]
  intro t ⟨hti, htj⟩
  have hle : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  linarith [hti.1, htj.2]

private lemma lintegral_inv_dyadic_Ioc (k : ℕ) :
    ∫⁻ t in Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k), ENNReal.ofReal (1 / t) =
      ENNReal.ofReal (Real.log 2) := by
  set a : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
  set b : ℝ := (2 : ℝ)⁻¹ ^ k
  have ha : 0 < a := pow_pos (by norm_num) _
  have hb : 0 < b := pow_pos (by norm_num) _
  have hab : a ≤ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t) (Icc a b) :=
    continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ 1 / t) (Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t : ℝ ↦ 1 / t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact one_div_nonneg.mpr (lt_trans ha ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt Real.log (1 / x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    simpa [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le ha hx.1).ne'
  have hintv : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintv,
    ← Real.log_div hb.ne' ha.ne']
  have hdiv : b / a = 2 := by
    dsimp only [a, b]
    rw [pow_succ]
    field_simp
  rw [hdiv]

/-- Upper bound on the Dini integral by the dyadic series:
`eDiniIntegral ϑ ≤ log 2 * ∑' k, ϑ(2^{-k})` for every nondecreasing nonnegative `ϑ` on `[0, 1]`. -/
theorem eDiniIntegral_le_log_two_mul_tsum {ϑ : ℝ → ℝ}
    (hmono : MonotoneOn ϑ (Icc (0 : ℝ) 1))
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ϑ t) :
    eDiniIntegral ϑ ≤
      ENNReal.ofReal (Real.log 2) * ∑' k : ℕ, ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ k)) := by
  rw [eDiniIntegral_def, ← dyadic_Ioc_Union,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_Ioc,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  have hk1_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := pow_pos (by norm_num) _
  have hk_mem : (2 : ℝ)⁻¹ ^ k ∈ Icc (0 : ℝ) 1 :=
    ⟨(pow_pos (by norm_num) _).le, pow_le_one₀ (by norm_num) (by norm_num)⟩
  calc
    ∫⁻ t in Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k), ENNReal.ofReal (ϑ t / t)
      ≤ ∫⁻ t in Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k),
          ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ k)) * ENNReal.ofReal (1 / t) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
          ⟨(lt_trans hk1_pos ht.1).le, ht.2.trans hk_mem.2⟩
        have hle : ϑ t ≤ ϑ ((2 : ℝ)⁻¹ ^ k) := hmono ht_mem hk_mem ht.2
        rw [← ENNReal.ofReal_mul (hnonneg _ hk_mem)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr ht_mem.1)
    _ = ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ k)) * ENNReal.ofReal (Real.log 2) := by
        have hmeas_inv : Measurable fun t : ℝ ↦ ENNReal.ofReal (1 / t) :=
          (measurable_const.div measurable_id).ennreal_ofReal
        rw [lintegral_const_mul _ hmeas_inv, lintegral_inv_dyadic_Ioc]
    _ = ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ k)) := mul_comm _ _

/-- Upper bound on the dyadic series by `ϑ(1)` plus `(log 2)⁻¹` times the Dini integral:
`∑' k, ϑ(2^{-k}) ≤ ϑ(1) + (log 2)⁻¹ * eDiniIntegral ϑ`. -/
theorem tsum_dyadic_le_add_eDiniIntegral {ϑ : ℝ → ℝ}
    (hmono : MonotoneOn ϑ (Icc (0 : ℝ) 1))
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ϑ t) :
    (∑' k : ℕ, ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ k))) ≤
      ENNReal.ofReal (ϑ 1) + ENNReal.ofReal (Real.log 2)⁻¹ * eDiniIntegral ϑ := by
  let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ k))
  have hsplit : (∑' k : ℕ, g k) = (∑ i ∈ Finset.range 1, g i) + ∑' k : ℕ, g (k + 1) :=
    ((CompleteLattice.summable (f := fun k ↦ g (k + 1))).hasSum.sum_range_add).tsum_eq
  change (∑' k : ℕ, g k) ≤ _
  rw [hsplit, Finset.sum_range_one]
  dsimp only [g]
  rw [pow_zero]
  gcongr
  rw [eDiniIntegral_def, ← dyadic_Ioc_Union,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_Ioc,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk1_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := pow_pos (by norm_num) _
  have hk1_mem : (2 : ℝ)⁻¹ ^ (k + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨hk1_pos.le, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hlower :
      ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ (k + 1))) * ENNReal.ofReal (Real.log 2) ≤
        ∫⁻ t in Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k), ENNReal.ofReal (ϑ t / t) := by
    have hmeas_inv : Measurable fun t : ℝ ↦ ENNReal.ofReal (1 / t) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    rw [← lintegral_inv_dyadic_Ioc k, ← lintegral_const_mul _ hmeas_inv]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(lt_trans hk1_pos ht.1).le,
        ht.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
    have hle : ϑ ((2 : ℝ)⁻¹ ^ (k + 1)) ≤ ϑ t := hmono hk1_mem ht_mem ht.1.le
    rw [← ENNReal.ofReal_mul (hnonneg _ hk1_mem)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr ht_mem.1)
  have hinv : ENNReal.ofReal (Real.log 2)⁻¹ * ENNReal.ofReal (Real.log 2) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlog2_pos.le), inv_mul_cancel₀ hlog2_pos.ne',
      ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ (k + 1)))
      = ENNReal.ofReal (Real.log 2)⁻¹ *
          (ENNReal.ofReal (ϑ ((2 : ℝ)⁻¹ ^ (k + 1))) * ENNReal.ofReal (Real.log 2)) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.log 2)⁻¹), mul_assoc, hinv, mul_one]
    _ ≤ ENNReal.ofReal (Real.log 2)⁻¹ *
          ∫⁻ t in Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k), ENNReal.ofReal (ϑ t / t) :=
        mul_le_mul_right hlower _

/-- Dilated dyadic series bound for nondecreasing nonnegative moduli on `[0, 1]`: for `c ≥ 1` and
`m : ℕ` with `c ≤ 2 ^ m`,
`∑' k, ϑ(min 1 (c * 2^{-k})) ≤ (m + 2) * ϑ(1) + (log 2)⁻¹ * eDiniIntegral ϑ`. -/
theorem tsum_dilated_dyadic_le {ϑ : ℝ → ℝ}
    (hmono : MonotoneOn ϑ (Icc (0 : ℝ) 1))
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ϑ t)
    {c : ℝ} (hc : 1 ≤ c) {m : ℕ} (hm : c ≤ (2 : ℝ) ^ m) :
    (∑' k : ℕ, ENNReal.ofReal (ϑ (min 1 (c * (2 : ℝ)⁻¹ ^ k)))) ≤
      ((m + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ϑ 1) +
        ENNReal.ofReal (Real.log 2)⁻¹ * eDiniIntegral ϑ := by
  let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (ϑ (min 1 (c * (2 : ℝ)⁻¹ ^ k)))
  have hsplit : (∑' k : ℕ, f k) =
      (∑ i ∈ Finset.range (m + 1), f i) + ∑' k : ℕ, f (k + (m + 1)) :=
    ((CompleteLattice.summable (f := fun k ↦ f (k + (m + 1)))).hasSum.sum_range_add).tsum_eq
  change (∑' k : ℕ, f k) ≤ _
  rw [hsplit]
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhead :
      (∑ i ∈ Finset.range (m + 1), f i) ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ϑ 1) := by
    calc
      (∑ i ∈ Finset.range (m + 1), f i)
        ≤ ∑ _i ∈ Finset.range (m + 1), ENNReal.ofReal (ϑ 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal ?_
          have hpos : 0 ≤ min (1 : ℝ) (c * (2 : ℝ)⁻¹ ^ i) :=
            le_min zero_le_one
              (mul_nonneg (zero_le_one.trans hc) (pow_pos (by norm_num) _).le)
          exact hmono ⟨hpos, min_le_left _ _⟩ h1_mem (min_le_left _ _)
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ϑ 1) := by simp
  have htail : (∑' k : ℕ, f (k + (m + 1))) ≤
      ENNReal.ofReal (ϑ 1) + ENNReal.ofReal (Real.log 2)⁻¹ * eDiniIntegral ϑ := by
    refine le_trans (tsum_le_tsum fun k ↦ ?_)
      (tsum_dyadic_le_add_eDiniIntegral hmono hnonneg)
    dsimp only [f]
    have hk_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := (pow_pos (by norm_num) _).le
    have hkm_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + (m + 1)) := (pow_pos (by norm_num) _).le
    refine ENNReal.ofReal_le_ofReal (hmono ?_ ?_ ?_)
    · exact ⟨le_min zero_le_one (mul_nonneg (zero_le_one.trans hc) hkm_pos),
        min_le_left _ _⟩
    · exact ⟨hk_pos, pow_le_one₀ (by norm_num) (by norm_num)⟩
    · refine min_le_of_right_le ?_
      have hpow : c * (2 : ℝ)⁻¹ ^ (k + (m + 1)) ≤ (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (k + (m + 1)) :=
        mul_le_mul_of_nonneg_right hm hkm_pos
      refine hpow.trans ?_
      rw [pow_add, pow_succ]
      have hcancel : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ k * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹))
          = ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := by ring
        _ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := by rw [hcancel, one_mul]
        _ ≤ 1 * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right (by norm_num) hk_pos
        _ = (2 : ℝ)⁻¹ ^ k := one_mul _
  calc
    (∑ i ∈ Finset.range (m + 1), f i) + ∑' k : ℕ, f (k + (m + 1))
      ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ϑ 1) +
          (ENNReal.ofReal (ϑ 1) + ENNReal.ofReal (Real.log 2)⁻¹ * eDiniIntegral ϑ) :=
        add_le_add hhead htail
    _ = ((m + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ϑ 1) +
          ENNReal.ofReal (Real.log 2)⁻¹ * eDiniIntegral ϑ := by
        push_cast
        ring

/-! ### 3. Explicit Hölder and Logarithmic Non-Hölder Dini Moduli -/

/-- Hölder modulus `t ↦ C * t ^ δ` (`t > 0`, `0` for `t ≤ 0`) on `[0, 1]`. -/
def holderUnitModulus (C δ t : ℝ) : ℝ :=
  if 0 < t then C * t ^ δ else 0

/-- Definitional expansion of `holderUnitModulus`. -/
theorem holderUnitModulus_def (C δ t : ℝ) :
    holderUnitModulus C δ t = if 0 < t then C * t ^ δ else 0 :=
  rfl

@[simp]
theorem holderUnitModulus_zero (C δ : ℝ) : holderUnitModulus C δ 0 = 0 := by
  simp [holderUnitModulus]

/-- Every Hölder modulus `C * t ^ δ` with `C ≥ 0` and `δ > 0` is a Dini modulus on `[0, 1]`. -/
theorem isDiniModulus_holderUnitModulus {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    IsDiniModulus (holderUnitModulus C δ) := by
  refine ⟨⟨holderUnitModulus_zero C δ, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    dsimp only [holderUnitModulus]
    split_ifs with hx0 hy0
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxy hδ.le) hC
    · linarith
    · exact mul_nonneg hC (Real.rpow_nonneg hy.1 δ)
    · exact le_rfl
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ δ) 0 :=
      Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)
    have hlim : Tendsto (fun t : ℝ ↦ C * t ^ δ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hδ.ne', mul_zero] using
        (hcont.continuousWithinAt.tendsto).const_mul C
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [holderUnitModulus_def, ite_eq_left (mem_Ioi.mp ht)]
  · have hint : IntegrableOn (fun t : ℝ ↦ t ^ (δ - 1)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine IntegrableOn.congr_fun (hint.const_mul C) (fun t ht ↦ ?_) measurableSet_Ioc
    rw [holderUnitModulus_def, ite_eq_left ht.1, mul_div_assoc, Real.rpow_sub ht.1, Real.rpow_one]

/-- Logarithmic modulus `ϑ(t) = (log(e / t))^{-(1 + ε)} = (1 - log t)^{-(1 + ε)}` on `(0, 1]`
(extended by `0` on `(-∞, 0]` and `1` on `(1, ∞)`). -/
def logUnitModulus (ε t : ℝ) : ℝ :=
  if t ∈ Ioc (0 : ℝ) 1 then (1 - Real.log t) ^ (-(1 + ε)) else if 1 < t then 1 else 0

/-- Definitional expansion of `logUnitModulus`. -/
theorem logUnitModulus_def (ε t : ℝ) :
    logUnitModulus ε t =
      if t ∈ Ioc (0 : ℝ) 1 then (1 - Real.log t) ^ (-(1 + ε)) else if 1 < t then 1 else 0 :=
  rfl

@[simp]
theorem logUnitModulus_zero (ε : ℝ) : logUnitModulus ε 0 = 0 := by
  simp [logUnitModulus]

@[simp]
theorem logUnitModulus_one (ε : ℝ) : logUnitModulus ε 1 = 1 := by
  simp [logUnitModulus]

/-- On `(0, 1]`, `logUnitModulus ε t = (Real.log (Real.exp 1 / t)) ^ (-(1 + ε))`. -/
theorem logUnitModulus_eq_log_exp_div {ε t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    logUnitModulus ε t = (Real.log (Real.exp 1 / t)) ^ (-(1 + ε)) := by
  rw [logUnitModulus_def, ite_eq_left ht, Real.log_div (Real.exp_ne_zero 1) ht.1.ne', Real.log_exp]

/-- For every `ε > 0`, `logUnitModulus ε` is a genuine Dini modulus on `[0, 1]`. -/
theorem isDiniModulus_logUnitModulus {ε : ℝ} (hε : 0 < ε) :
    IsDiniModulus (logUnitModulus ε) := by
  have hexp_pos : 0 < 1 + ε := by linarith
  have hexp_neg : -(1 + ε) < 0 := by linarith
  have hunit : IsUnitModulus (logUnitModulus ε) := by
    refine ⟨logUnitModulus_zero ε, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases hx.1.eq_or_lt with rfl | hx0
      · rw [logUnitModulus_zero]
        rcases hy.1.eq_or_lt with rfl | hy0
        · simp
        · rw [logUnitModulus_def, ite_eq_left ⟨hy0, hy.2⟩]
          have h1 : 0 < 1 - Real.log y := by linarith [Real.log_nonpos hy0.le hy.2]
          exact (Real.rpow_pos_of_pos h1 _).le
      · have hy0 : 0 < y := hx0.trans_le hxy
        rw [logUnitModulus_def, ite_eq_left ⟨hx0, hx.2⟩,
          logUnitModulus_def, ite_eq_left ⟨hy0, hy.2⟩]
        have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
        have h1y : 0 < 1 - Real.log y := by linarith [Real.log_nonpos hy0.le hy.2]
        exact Real.rpow_le_rpow_of_nonpos h1y (by linarith) hexp_neg.le
    · have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.log t) (𝓝[>] 0) atTop :=
        Filter.tendsto_atTop_add_const_left _ 1
          (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      have hrpow_inv :
          Tendsto (fun t : ℝ ↦ ((1 - Real.log t) ^ (1 + ε))⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hexp_pos).comp hsub)
      refine hrpow_inv.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have h1t : 0 ≤ 1 - Real.log t := by linarith [Real.log_nonpos ht.1.le ht.2]
      rw [logUnitModulus_def, ite_eq_left ht, Real.rpow_neg h1t]
  rw [hunit.isDiniModulus_iff_eDiniIntegral_lt_top]
  refine lt_of_le_of_lt
    (eDiniIntegral_le_log_two_mul_tsum hunit.monotoneOn fun _ ht ↦ hunit.nonneg ht) ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + ε))) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + ε))) := by
    refine ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ ?_
    push_cast; rfl
  have hcomp : ∀ k : ℕ,
      logUnitModulus ε ((2 : ℝ)⁻¹ ^ k) ≤
        (Real.log 2) ^ (-(1 + ε)) * ((k : ℝ) + 1) ^ (-(1 + ε)) := by
    intro k
    have hk_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) _
    have hk_mem : (2 : ℝ)⁻¹ ^ k ∈ Ioc (0 : ℝ) 1 :=
      ⟨hk_pos, pow_le_one₀ (by norm_num) (by norm_num)⟩
    rw [logUnitModulus_def, ite_eq_left hk_mem, Real.log_pow, Real.log_inv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have hbase : Real.log 2 * ((k : ℝ) + 1) ≤ 1 - (k : ℝ) * -Real.log 2 := by nlinarith
    have hpos_lhs : 0 < Real.log 2 * ((k : ℝ) + 1) := by positivity
    calc
      (1 - (k : ℝ) * -Real.log 2) ^ (-(1 + ε))
        ≤ (Real.log 2 * ((k : ℝ) + 1)) ^ (-(1 + ε)) :=
          Real.rpow_le_rpow_of_nonpos hpos_lhs hbase hexp_neg.le
      _ = (Real.log 2) ^ (-(1 + ε)) * ((k : ℝ) + 1) ^ (-(1 + ε)) :=
          Real.mul_rpow hlog2.le (by positivity)
  have hnonneg_dyad : ∀ k : ℕ, 0 ≤ logUnitModulus ε ((2 : ℝ)⁻¹ ^ k) := fun k ↦
    hunit.nonneg ⟨(pow_pos (by norm_num) _).le, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hsum' : Summable (fun k : ℕ ↦ logUnitModulus ε ((2 : ℝ)⁻¹ ^ k)) :=
    Summable.of_nonneg_of_le hnonneg_dyad hcomp (hsum.mul_left _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_dyad hsum']
  exact ENNReal.ofReal_lt_top

/-- For every `ε > 0` and every positive Hölder order `δ > 0`, `logUnitModulus ε` satisfies no
bound of the form `logUnitModulus ε t ≤ C * t ^ δ` on `(0, 1]`. -/
theorem not_exists_holder_bound_logUnitModulus {ε δ : ℝ} (_hε : 0 < ε) (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, logUnitModulus ε t ≤ C * t ^ δ := by
  rintro ⟨C, hC⟩
  have hlittle := isLittleO_rpow_exp_pos_mul_atTop (1 + ε) hδ
  have htend : Tendsto (fun v : ℝ ↦ v ^ (1 + ε) / Real.exp (δ * v)) atTop (𝓝 0) :=
    hlittle.tendsto_div_nhds_zero
  have htend2 :
      Tendsto (fun v : ℝ ↦ max C 1 * Real.exp δ * (v ^ (1 + ε) / Real.exp (δ * v)))
        atTop (𝓝 0) := by
    simpa using htend.const_mul (max C 1 * Real.exp δ)
  have hev : ∀ᶠ v : ℝ in atTop,
      1 ≤ v ∧ max C 1 * Real.exp δ * (v ^ (1 + ε) / Real.exp (δ * v)) < 1 :=
    (Filter.eventually_ge_atTop (1 : ℝ)).and (htend2.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨v, hv1, hvb⟩ := hev.exists
  set s : ℝ := Real.exp (1 - v)
  have hs_mem : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hs_val : logUnitModulus ε s = v ^ (-(1 + ε)) := by
    rw [logUnitModulus_def, ite_eq_left hs_mem, Real.log_exp]; ring_nf
  have hCs := hC s hs_mem
  rw [hs_val] at hCs
  have hs_pow : s ^ δ = Real.exp δ / Real.exp (δ * v) := by
    dsimp only [s]
    rw [← Real.exp_mul, show (1 - v) * δ = δ - δ * v by ring, Real.exp_sub]
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv1
  have hv_rpow_pos : 0 < v ^ (1 + ε) := Real.rpow_pos_of_pos hv_pos _
  have hmul : 1 ≤ C * s ^ δ * v ^ (1 + ε) := by
    calc
      (1 : ℝ) = v ^ (-(1 + ε)) * v ^ (1 + ε) := by
        rw [← Real.rpow_add hv_pos, neg_add_cancel, Real.rpow_zero]
      _ ≤ C * s ^ δ * v ^ (1 + ε) := mul_le_mul_of_nonneg_right hCs hv_rpow_pos.le
  have hupper : C * s ^ δ * v ^ (1 + ε) ≤
      max C 1 * Real.exp δ * (v ^ (1 + ε) / Real.exp (δ * v)) := by
    rw [hs_pow]
    have hCmax : C ≤ max C 1 := le_max_left C 1
    calc
      C * (Real.exp δ / Real.exp (δ * v)) * v ^ (1 + ε)
        ≤ max C 1 * (Real.exp δ / Real.exp (δ * v)) * v ^ (1 + ε) := by gcongr
      _ = max C 1 * Real.exp δ * (v ^ (1 + ε) / Real.exp (δ * v)) := by ring
  linarith

/-! ### 4. Fréchet Derivative Moduli, $C^{1,\mathrm{Dini}}$ Maps, and Taylor–Dini Bounds -/

section DerivModulus

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Set of Fréchet derivative norm differences `‖fderivWithin ℝ F S x - fderivWithin ℝ F S y‖`
for `x, y ∈ S` at distance at most `max 0 t`. -/
def derivOscSet (S : Set E) (F : E → G) (t : ℝ) : Set ℝ :=
  (fun p : E × E ↦ ‖fderivWithin ℝ F S p.1 - fderivWithin ℝ F S p.2‖) ''
    {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 t}

/-- Definitional expansion of `derivOscSet`. -/
theorem derivOscSet_def (S : Set E) (F : E → G) (t : ℝ) :
    derivOscSet S F t =
      (fun p : E × E ↦ ‖fderivWithin ℝ F S p.1 - fderivWithin ℝ F S p.2‖) ''
        {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 t} :=
  rfl

/-- Subset-localized **derivative modulus of continuity** `ϑ_F(t)` of a map `F : E → G` on `S`,
equal to `0` for `t ≤ 0` and `sSup (derivOscSet S F t)` for `t > 0`. -/
def derivModulusOn (S : Set E) (F : E → G) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else sSup (derivOscSet S F t)

/-- Definitional expansion of `derivModulusOn`. -/
theorem derivModulusOn_def (S : Set E) (F : E → G) (t : ℝ) :
    derivModulusOn S F t = if t ≤ 0 then 0 else sSup (derivOscSet S F t) :=
  rfl

@[simp]
theorem derivModulusOn_zero (S : Set E) (F : E → G) : derivModulusOn S F 0 = 0 := by
  simp [derivModulusOn]

/-- Global **derivative modulus of continuity** `ϑ_F(t)` on the whole space `E`. -/
def derivModulus (F : E → G) (t : ℝ) : ℝ :=
  derivModulusOn univ F t

/-- Definitional expansion of `derivModulus`. -/
theorem derivModulus_def (F : E → G) (t : ℝ) :
    derivModulus F t = derivModulusOn univ F t :=
  rfl

@[simp]
theorem derivModulus_zero (F : E → G) : derivModulus F 0 = 0 := by
  simp [derivModulus]

/-- Subset-localized **$C^{1,\mathrm{Dini}}$ regularity** on `S ⊆ E`: `F` is $C^1$ on `S`, its
unit-scale derivative oscillation set is bounded above, and `derivModulusOn S F` is a Dini
modulus. -/
def IsC1DiniOn (S : Set E) (F : E → G) : Prop :=
  ContDiffOn ℝ 1 F S ∧ BddAbove (derivOscSet S F 1) ∧ IsDiniModulus (derivModulusOn S F)

/-- Definitional expansion of `IsC1DiniOn`. -/
theorem isC1DiniOn_def (S : Set E) (F : E → G) :
    IsC1DiniOn S F =
      (ContDiffOn ℝ 1 F S ∧ BddAbove (derivOscSet S F 1) ∧ IsDiniModulus (derivModulusOn S F)) :=
  rfl

/-- Logical characterization of `IsC1DiniOn`. -/
@[simp, grind =]
theorem isC1DiniOn_iff {S : Set E} {F : E → G} :
    IsC1DiniOn S F ↔
      ContDiffOn ℝ 1 F S ∧ BddAbove (derivOscSet S F 1) ∧ IsDiniModulus (derivModulusOn S F) :=
  Iff.rfl

/-- Global **$C^{1,\mathrm{Dini}}$ regularity** on `E`: `F` is globally $C^1$, its unit-scale
derivative oscillation set is bounded above, and `derivModulus F` is a Dini modulus. -/
def IsC1Dini (F : E → G) : Prop :=
  ContDiff ℝ 1 F ∧ BddAbove (derivOscSet univ F 1) ∧ IsDiniModulus (derivModulus F)

/-- Definitional expansion of `IsC1Dini`. -/
theorem isC1Dini_def (F : E → G) :
    IsC1Dini F =
      (ContDiff ℝ 1 F ∧ BddAbove (derivOscSet univ F 1) ∧ IsDiniModulus (derivModulus F)) :=
  rfl

/-- Logical characterization of `IsC1Dini`. -/
@[simp, grind =]
theorem isC1Dini_iff {F : E → G} :
    IsC1Dini F ↔
      ContDiff ℝ 1 F ∧ BddAbove (derivOscSet univ F 1) ∧ IsDiniModulus (derivModulus F) :=
  Iff.rfl

/-- Global `IsC1Dini F` agrees with `IsC1DiniOn univ F`. -/
theorem isC1Dini_iff_isC1DiniOn_univ {F : E → G} :
    IsC1Dini F ↔ IsC1DiniOn univ F := by
  have hm : derivModulus F = derivModulusOn univ F := rfl
  rw [isC1Dini_iff, isC1DiniOn_iff, contDiffOn_univ, hm]

/-- Every continuous linear map `L : E →L[ℝ] G` has identically zero derivative modulus and is
globally $C^{1,\mathrm{Dini}}$. -/
theorem isC1Dini_continuousLinearMap (L : E →L[ℝ] G) : IsC1Dini (fun x ↦ L x) := by
  have hosc : ∀ t > 0, derivOscSet univ (fun x ↦ L x) t = {0} := by
    intro t _ht
    ext r
    simp only [derivOscSet_def, mem_image, mem_ofPred_eq, mem_univ, true_and, mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, y⟩, _, rfl⟩
      simp [fderivWithin_univ, L.fderiv]
    · rintro rfl
      exact ⟨⟨0, 0⟩, by simp, by simp [fderivWithin_univ, L.fderiv]⟩
  have hmod : derivModulus (fun x ↦ L x) = fun _ ↦ 0 := by
    ext t
    rw [derivModulus_def, derivModulusOn_def]
    split_ifs with ht
    · rfl
    · rw [hosc t (not_le.mp ht), csSup_singleton]
  refine ⟨L.contDiff, ?_, ?_⟩
  · rw [hosc 1 zero_lt_one]; exact bddAbove_singleton
  · rw [hmod]; exact isDiniModulus_zero

/-- Pointwise derivative-difference bound on `S` at scale `t ∈ [0, 1]`. -/
theorem norm_fderivWithin_sub_le_derivModulusOn {S : Set E} {F : E → G}
    (hbdd : BddAbove (derivOscSet S F 1)) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hxy : dist x y ≤ t) :
    ‖fderivWithin ℝ F S x - fderivWithin ℝ F S y‖ ≤ derivModulusOn S F t := by
  rcases ht0.eq_or_lt with rfl | htpos
  · have heq : x = y := dist_le_zero.mp hxy
    subst heq
    simp
  · rw [derivModulusOn_def, ite_eq_right (not_le_of_gt htpos)]
    have hsub : derivOscSet S F t ⊆ derivOscSet S F 1 := by
      refine image_mono fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans ?_⟩
      simp [htpos.le, ht1]
    refine le_csSup (hbdd.mono hsub) ?_
    exact ⟨⟨x, y⟩, ⟨hx, hy, hxy.trans (le_max_right 0 t)⟩, rfl⟩

/-- **First-Order Taylor–Dini Remainder Bound**: if `F : E → G` is globally $C^1$ with bounded
unit-scale derivative oscillation and `‖x - y‖ ≤ 1`, then
`‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ ‖x - y‖ * derivModulus F ‖x - y‖`. -/
theorem norm_sub_fderiv_le_derivModulus {F : E → G}
    (hF : ContDiff ℝ 1 F) (hbdd : BddAbove (derivOscSet univ F 1))
    {x y : E} (hxy : ‖x - y‖ ≤ 1) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ ‖x - y‖ * derivModulus F ‖x - y‖ := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  let g : ℝ → G := fun t ↦ F (x + t • (y - x)) - t • fderiv ℝ F x (y - x)
  let g' : ℝ → G := fun t ↦ (fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x) (y - x)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t _ht
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ F (x + s • (y - x)))
        (fderiv ℝ F (x + t • (y - x)) (y - x)) t :=
      (hdiff (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F x (y - x)) (fderiv ℝ F x (y - x)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F x (y - x))
    have hsub : HasDerivAt g (g' t) t := by
      simpa only [g, g', Pi.sub_def, sub_apply] using h2.sub h3
    exact hsub.hasDerivWithinAt
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g' t‖ ≤ ‖x - y‖ * derivModulus F ‖x - y‖ := by
    intro t ht
    have hdist : dist (x + t • (y - x)) x ≤ ‖x - y‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hop := norm_fderivWithin_sub_le_derivModulusOn hbdd (mem_univ _) (mem_univ _)
      (norm_nonneg _) hxy hdist
    simp only [fderivWithin_univ] at hop
    calc
      ‖g' t‖ ≤ ‖fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ derivModulus F ‖x - y‖ * ‖x - y‖ := by
          rw [norm_sub_rev y x]
          exact mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ = ‖x - y‖ * derivModulus F ‖x - y‖ := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg10 : g 1 - g 0 = F y - F x - fderiv ℝ F x (y - x) := by
    simp only [g, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]
    abel
  simpa [hg10] using hmvt

end DerivModulus

/-! ### 5. Euclidean Graph Shears and Supporting Coordinate Axis -/

/-- First coordinate `x₁` of `x ∈ EuclideanSpace ℝ (Fin n)` (`0` when `n = 0`). -/
def firstCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x.ofLp ⟨0, h⟩ else 0

/-- Definitional expansion of `firstCoord`. -/
theorem firstCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    firstCoord x = if h : 0 < n then x.ofLp ⟨0, h⟩ else 0 :=
  rfl

/-- Transverse graph offset `u(x₁, x') = (0, ψ(x₁))` in `EuclideanSpace ℝ (Fin n)` associated to a
profile `ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1))`. -/
def graphOffset {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if hi : i.val = 0 then 0 else (ψ (firstCoord x)).ofLp ⟨i.val - 1, by omega⟩

/-- Definitional expansion of `graphOffset`. -/
theorem graphOffset_def {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    graphOffset ψ x = WithLp.toLp 2 fun i : Fin n ↦
      if hi : i.val = 0 then 0 else (ψ (firstCoord x)).ofLp ⟨i.val - 1, by omega⟩ :=
  rfl

@[simp]
theorem firstCoord_add_graphOffset {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    firstCoord (x + graphOffset ψ x) = firstCoord x := by
  simp [firstCoord, graphOffset]

@[simp]
theorem firstCoord_sub_graphOffset {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    firstCoord (x - graphOffset ψ x) = firstCoord x := by
  simp [firstCoord, graphOffset]

private lemma graphOffset_add_self {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    graphOffset ψ (x + graphOffset ψ x) = graphOffset ψ x := by
  rw [graphOffset_def, firstCoord_add_graphOffset, ← graphOffset_def]

private lemma graphOffset_sub_self {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (y : EuclideanSpace ℝ (Fin n)) :
    graphOffset ψ (y - graphOffset ψ y) = graphOffset ψ y := by
  rw [graphOffset_def, firstCoord_sub_graphOffset, ← graphOffset_def]

/-- Canonical **graph shear equivalence** `Ψ(x₁, x') = (x₁, x' + ψ(x₁))` on
`EuclideanSpace ℝ (Fin n)` with explicit inverse `Ψ⁻¹(y₁, y') = (y₁, y' - ψ(y₁))`. -/
def graphShearEquiv {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n) where
  toFun x := x + graphOffset ψ x
  invFun y := y - graphOffset ψ y
  left_inv x := by
    dsimp only
    rw [graphOffset_add_self, add_sub_cancel_right]
  right_inv y := by
    dsimp only
    rw [graphOffset_sub_self, sub_add_cancel]

@[simp]
theorem graphShearEquiv_apply {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    graphShearEquiv ψ x = x + graphOffset ψ x :=
  rfl

@[simp]
theorem graphShearEquiv_symm_apply {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (y : EuclideanSpace ℝ (Fin n)) :
    (graphShearEquiv ψ).symm y = y - graphOffset ψ y :=
  rfl

/-- First coordinate axis `L₀ = ℝ e₁ = {x ∈ ℝⁿ : x₂ = ⋯ = xₙ = 0}` in `EuclideanSpace ℝ (Fin n)`. -/
def coordAxisOne (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, i.val ≠ 0 → x.ofLp i = 0}

/-- Definitional expansion of `coordAxisOne`. -/
theorem coordAxisOne_def (n : ℕ) :
    coordAxisOne n = {x | ∀ i : Fin n, i.val ≠ 0 → x.ofLp i = 0} :=
  rfl

@[simp]
theorem mem_coordAxisOne_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordAxisOne n ↔ ∀ i : Fin n, i.val ≠ 0 → x.ofLp i = 0 :=
  Iff.rfl

private lemma norm_firstCoord_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    |firstCoord x - firstCoord y| ≤ ‖x - y‖ := by
  dsimp only [firstCoord]
  split_ifs with h
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) ⟨0, h⟩
  · simp

private lemma norm_graphOffset_sub_le {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖graphOffset ψ x - graphOffset ψ y‖ ≤ ‖ψ (firstCoord x) - ψ (firstCoord y)‖ := by
  rcases n with _ | m
  · simp [Subsingleton.elim (graphOffset ψ x) (graphOffset ψ y)]
  · have hsq : ‖graphOffset ψ x - graphOffset ψ y‖ ^ 2 =
        ‖ψ (firstCoord x) - ψ (firstCoord y)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [graphOffset, Real.norm_eq_abs]
    nlinarith [norm_nonneg (graphOffset ψ x - graphOffset ψ y),
      norm_nonneg (ψ (firstCoord x) - ψ (firstCoord y))]

/-- Every `K`-Lipschitz graph profile `ψ : ℝ → ℝⁿ⁻¹` induces a globally
`(1 + K, 1 + K)`-bi-Lipschitz graph shear equivalence `graphShearEquiv ψ` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem biLipschitzWith_graphShearEquiv {n : ℕ} {K : ℝ≥0}
    {ψ : ℝ → EuclideanSpace ℝ (Fin (n - 1))} (hψ : LipschitzWith K ψ) :
    BiLipschitzWith (1 + K) (1 + K) (graphShearEquiv ψ) := by
  have hlip : ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ x y, ‖f x - f y‖ ≤ ((1 + K : ℝ≥0) : ℝ) * ‖x - y‖) → LipschitzWith (1 + K) f := by
    intro f hf
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist_eq_norm] using hf x y
  have hfwd : LipschitzWith (1 + K) (graphShearEquiv ψ) := by
    refine hlip _ fun x y ↦ ?_
    have h1 : ‖ψ (firstCoord x) - ψ (firstCoord y)‖ ≤ K * |firstCoord x - firstCoord y| := by
      simpa [dist_eq_norm, Real.dist_eq] using hψ.dist_le_mul (firstCoord x) (firstCoord y)
    have h2 : ‖graphOffset ψ x - graphOffset ψ y‖ ≤ K * ‖x - y‖ :=
      (norm_graphOffset_sub_le ψ x y).trans (h1.trans
        (mul_le_mul_of_nonneg_left (norm_firstCoord_sub_le x y) K.2))
    calc
      ‖graphShearEquiv ψ x - graphShearEquiv ψ y‖
        = ‖(x - y) + (graphOffset ψ x - graphOffset ψ y)‖ := by
          congr 1; simp [graphShearEquiv_apply]; abel
      _ ≤ ‖x - y‖ + ‖graphOffset ψ x - graphOffset ψ y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + K * ‖x - y‖ := by gcongr
      _ = ((1 + K : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hinv : LipschitzWith (1 + K) (graphShearEquiv ψ).symm := by
    refine hlip _ fun x y ↦ ?_
    have h1 : ‖ψ (firstCoord x) - ψ (firstCoord y)‖ ≤ K * |firstCoord x - firstCoord y| := by
      simpa [dist_eq_norm, Real.dist_eq] using hψ.dist_le_mul (firstCoord x) (firstCoord y)
    have h2 : ‖graphOffset ψ x - graphOffset ψ y‖ ≤ K * ‖x - y‖ :=
      (norm_graphOffset_sub_le ψ x y).trans (h1.trans
        (mul_le_mul_of_nonneg_left (norm_firstCoord_sub_le x y) K.2))
    calc
      ‖(graphShearEquiv ψ).symm x - (graphShearEquiv ψ).symm y‖
        = ‖(x - y) - (graphOffset ψ x - graphOffset ψ y)‖ := by
          congr 1; simp [graphShearEquiv_symm_apply]; abel
      _ ≤ ‖x - y‖ + ‖graphOffset ψ x - graphOffset ψ y‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + K * ‖x - y‖ := by gcongr
      _ = ((1 + K : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  refine ⟨AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_, hfwd⟩
  have hxy := hinv.dist_le_mul (graphShearEquiv ψ x) (graphShearEquiv ψ y)
  simpa only [Equiv.symm_apply_apply] using hxy

/-! ### 6. Regular $C^1$ and $C^{1,\mathrm{Dini}}$ Curves (Open and Closed) -/

/-- Cyclic quotient distance `dist (x : AddCircle L) (y : AddCircle L)` on `ℝ / Lℤ`. -/
def cyclicDist (L x y : ℝ) : ℝ :=
  dist (x : AddCircle L) (y : AddCircle L)

/-- Definitional expansion of `cyclicDist`. -/
theorem cyclicDist_def (L x y : ℝ) :
    cyclicDist L x y = dist (x : AddCircle L) (y : AddCircle L) :=
  rfl

/-- Derivative oscillation set of `Φ : ℝ → E` on `[a, b]` with respect to the cyclic distance on
`AddCircle (b - a)`. -/
def cyclicDerivOscSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) (t : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ ↦ ‖derivWithin Φ (Icc a b) p.1 - derivWithin Φ (Icc a b) p.2‖) ''
    {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ cyclicDist (b - a) p.1 p.2 ≤ max 0 t}

/-- Definitional expansion of `cyclicDerivOscSet`. -/
theorem cyclicDerivOscSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) (t : ℝ) :
    cyclicDerivOscSet a b Φ t =
      (fun p : ℝ × ℝ ↦ ‖derivWithin Φ (Icc a b) p.1 - derivWithin Φ (Icc a b) p.2‖) ''
        {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ cyclicDist (b - a) p.1 p.2 ≤ max 0 t} :=
  rfl

/-- Cyclic derivative modulus of continuity of a closed-curve parametrization `Φ` on `[a, b]`,
computed with respect to `cyclicDist (b - a)`. -/
def cyclicDerivModulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else sSup (cyclicDerivOscSet a b Φ t)

/-- Definitional expansion of `cyclicDerivModulus`. -/
theorem cyclicDerivModulus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) (t : ℝ) :
    cyclicDerivModulus a b Φ t = if t ≤ 0 then 0 else sSup (cyclicDerivOscSet a b Φ t) :=
  rfl

@[simp]
theorem cyclicDerivModulus_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) : cyclicDerivModulus a b Φ 0 = 0 := by
  simp [cyclicDerivModulus]

/-- Arc-length parametrization of a **simple open regular $C^1$ curve** on `[a, b]` (`a < b`). -/
def IsOpenRegularC1Param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 Φ (Icc a b) ∧
    (∀ t ∈ Icc a b, ‖derivWithin Φ (Icc a b) t‖ = 1) ∧ InjOn Φ (Icc a b)

/-- Definitional expansion of `IsOpenRegularC1Param`. -/
theorem isOpenRegularC1Param_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) :
    IsOpenRegularC1Param a b Φ =
      (a < b ∧ ContDiffOn ℝ 1 Φ (Icc a b) ∧
        (∀ t ∈ Icc a b, ‖derivWithin Φ (Icc a b) t‖ = 1) ∧ InjOn Φ (Icc a b)) :=
  rfl

/-- Logical characterization of `IsOpenRegularC1Param`. -/
@[simp, grind =]
theorem isOpenRegularC1Param_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {Φ : ℝ → E} :
    IsOpenRegularC1Param a b Φ ↔
      a < b ∧ ContDiffOn ℝ 1 Φ (Icc a b) ∧
        (∀ t ∈ Icc a b, ‖derivWithin Φ (Icc a b) t‖ = 1) ∧ InjOn Φ (Icc a b) :=
  Iff.rfl

/-- Arc-length parametrization of a **simple closed regular $C^1$ curve** on `[a, b]` (`a < b`),
with matching values and tangents at `a` and `b` and injectivity on `[a, b)`. -/
def IsClosedRegularC1Param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 Φ (Icc a b) ∧
    (∀ t ∈ Icc a b, ‖derivWithin Φ (Icc a b) t‖ = 1) ∧
    Φ a = Φ b ∧ derivWithin Φ (Icc a b) a = derivWithin Φ (Icc a b) b ∧
    InjOn Φ (Ico a b)

/-- Definitional expansion of `IsClosedRegularC1Param`. -/
theorem isClosedRegularC1Param_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (Φ : ℝ → E) :
    IsClosedRegularC1Param a b Φ =
      (a < b ∧ ContDiffOn ℝ 1 Φ (Icc a b) ∧
        (∀ t ∈ Icc a b, ‖derivWithin Φ (Icc a b) t‖ = 1) ∧
        Φ a = Φ b ∧ derivWithin Φ (Icc a b) a = derivWithin Φ (Icc a b) b ∧
        InjOn Φ (Ico a b)) :=
  rfl

/-- Logical characterization of `IsClosedRegularC1Param`. -/
@[simp, grind =]
theorem isClosedRegularC1Param_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {Φ : ℝ → E} :
    IsClosedRegularC1Param a b Φ ↔
      a < b ∧ ContDiffOn ℝ 1 Φ (Icc a b) ∧
        (∀ t ∈ Icc a b, ‖derivWithin Φ (Icc a b) t‖ = 1) ∧
        Φ a = Φ b ∧ derivWithin Φ (Icc a b) a = derivWithin Φ (Icc a b) b ∧
        InjOn Φ (Ico a b) :=
  Iff.rfl

/-- A subset `Γ ⊆ E` is a **compact simple regular $C^1$ curve** if `Γ = Φ '' [a, b]` for either
an open or a closed arc-length $C^1$ parametrization. -/
def IsRegularC1Curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Γ : Set E) : Prop :=
  ∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
    (IsOpenRegularC1Param a b Φ ∨ IsClosedRegularC1Param a b Φ)

/-- Definitional expansion of `IsRegularC1Curve`. -/
theorem isRegularC1Curve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Γ : Set E) :
    IsRegularC1Curve Γ =
      (∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
        (IsOpenRegularC1Param a b Φ ∨ IsClosedRegularC1Param a b Φ)) :=
  rfl

/-- Logical characterization of `IsRegularC1Curve`. -/
@[simp, grind =]
theorem isRegularC1Curve_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : Set E} :
    IsRegularC1Curve Γ ↔
      ∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
        (IsOpenRegularC1Param a b Φ ∨ IsClosedRegularC1Param a b Φ) :=
  Iff.rfl

/-- Open **regular $C^{1,\mathrm{Dini}}$ curve** `Γ = Φ '' [a, b]` whose derivative modulus on
`[a, b]` is a Dini modulus. -/
def IsOpenRegularC1DiniCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Set E) : Prop :=
  ∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
    IsOpenRegularC1Param a b Φ ∧ IsDiniModulus (derivModulusOn (Icc a b) Φ)

/-- Definitional expansion of `IsOpenRegularC1DiniCurve`. -/
theorem isOpenRegularC1DiniCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Set E) :
    IsOpenRegularC1DiniCurve Γ =
      (∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
        IsOpenRegularC1Param a b Φ ∧ IsDiniModulus (derivModulusOn (Icc a b) Φ)) :=
  rfl

/-- Closed **regular $C^{1,\mathrm{Dini}}$ curve** `Γ = Φ '' [a, b]` whose cyclic derivative
modulus on `AddCircle (b - a)` is a Dini modulus. -/
def IsClosedRegularC1DiniCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Set E) : Prop :=
  ∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
    IsClosedRegularC1Param a b Φ ∧ IsDiniModulus (cyclicDerivModulus a b Φ)

/-- Definitional expansion of `IsClosedRegularC1DiniCurve`. -/
theorem isClosedRegularC1DiniCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Set E) :
    IsClosedRegularC1DiniCurve Γ =
      (∃ (a b : ℝ) (Φ : ℝ → E), Γ = Φ '' Icc a b ∧
        IsClosedRegularC1Param a b Φ ∧ IsDiniModulus (cyclicDerivModulus a b Φ)) :=
  rfl

/-- A subset `Γ ⊆ E` is a **regular $C^{1,\mathrm{Dini}}$ curve** if it is either an open or a
closed regular $C^{1,\mathrm{Dini}}$ curve. -/
def IsRegularC1DiniCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Set E) : Prop :=
  IsOpenRegularC1DiniCurve Γ ∨ IsClosedRegularC1DiniCurve Γ

/-- Definitional expansion of `IsRegularC1DiniCurve`. -/
theorem isRegularC1DiniCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Set E) :
    IsRegularC1DiniCurve Γ = (IsOpenRegularC1DiniCurve Γ ∨ IsClosedRegularC1DiniCurve Γ) :=
  rfl

/-- Logical characterization of `IsRegularC1DiniCurve`. -/
@[simp, grind =]
theorem isRegularC1DiniCurve_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Set E} :
    IsRegularC1DiniCurve Γ ↔ IsOpenRegularC1DiniCurve Γ ∨ IsClosedRegularC1DiniCurve Γ :=
  Iff.rfl

/-- Every regular $C^{1,\mathrm{Dini}}$ curve is a regular $C^1$ curve. -/
theorem IsRegularC1DiniCurve.isRegularC1Curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Set E} (hΓ : IsRegularC1DiniCurve Γ) : IsRegularC1Curve Γ := by
  rcases hΓ with ⟨a, b, Φ, rfl, hP, _⟩ | ⟨a, b, Φ, rfl, hP, _⟩
  · exact ⟨a, b, Φ, rfl, Or.inl hP⟩
  · exact ⟨a, b, Φ, rfl, Or.inr hP⟩

/-- Every regular $C^1$ curve is compact and nonempty. -/
theorem IsRegularC1Curve.isCompact_and_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ : Set E} (hΓ : IsRegularC1Curve Γ) :
    IsCompact Γ ∧ Γ.Nonempty := by
  rcases hΓ with ⟨a, b, Φ, rfl, hP | hP⟩
  · exact ⟨isCompact_Icc.image_of_continuousOn hP.2.1.continuousOn,
      ⟨Φ a, mem_image_of_mem Φ ⟨le_rfl, hP.1.le⟩⟩⟩
  · exact ⟨isCompact_Icc.image_of_continuousOn hP.2.1.continuousOn,
      ⟨Φ a, mem_image_of_mem Φ ⟨le_rfl, hP.1.le⟩⟩⟩

/-- For any unit vector `v : E` (`‖v‖ = 1`) and `a < b`, the straight segment `{t • v | t ∈ [a, b]}`
is an open regular $C^{1,\mathrm{Dini}}$ curve. -/
theorem isRegularC1DiniCurve_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {v : E} (hv : ‖v‖ = 1) :
    IsRegularC1DiniCurve ((fun t : ℝ ↦ t • v) '' Icc a b) := by
  left
  refine ⟨a, b, fun t ↦ t • v, rfl, ⟨hab, ?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_id.smul contDiff_const |>.contDiffOn
  · intro t ht
    have hd : HasDerivWithinAt (fun s : ℝ ↦ s • v) v (Icc a b) t := by
      simpa using (hasDerivWithinAt_id t (Icc a b)).smul_const v
    rw [hd.derivWithin (uniqueDiffOn_Icc hab t ht), hv]
  · intro s _ t _ hst
    have hnorm : ‖(s - t) • v‖ = 0 := by simp [sub_smul, hst]
    rw [norm_smul, hv, mul_one, norm_eq_zero] at hnorm
    exact sub_eq_zero.mp hnorm
  · have hmod : derivModulusOn (Icc a b) (fun t : ℝ ↦ t • v) = fun _ ↦ 0 := by
      ext t
      rw [derivModulusOn_def]
      split_ifs with ht
      · rfl
      · have hosc : derivOscSet (Icc a b) (fun s : ℝ ↦ s • v) t = {0} := by
          ext r
          simp only [derivOscSet_def, mem_image, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · rintro ⟨⟨x, y⟩, ⟨hx, hy, _⟩, rfl⟩
            have hfx : fderivWithin ℝ (fun s : ℝ ↦ s • v) (Icc a b) x =
                (ContinuousLinearMap.id ℝ ℝ).smulRight v :=
              ((hasFDerivAt_id x).smul_const v).hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Icc hab x hx)
            have hfy : fderivWithin ℝ (fun s : ℝ ↦ s • v) (Icc a b) y =
                (ContinuousLinearMap.id ℝ ℝ).smulRight v :=
              ((hasFDerivAt_id y).smul_const v).hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Icc hab y hy)
            simp [hfx, hfy]
          · rintro rfl
            refine ⟨⟨a, a⟩, ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hab.le⟩,
              by simp [(not_le.mp ht).le]⟩, ?_⟩
            simp
        rw [hosc, csSup_singleton]
    rw [hmod]
    exact isDiniModulus_zero

/-- The unit circle parametrized by `t ↦ cos t • e₀ + sin t • e₁` in `EuclideanSpace ℝ (Fin n)`
(`2 ≤ n`) is a closed regular $C^{1,\mathrm{Dini}}$ curve. -/
theorem isClosedRegularC1DiniCurve_unitCircle {n : ℕ} (hn : 2 ≤ n) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
    let Φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
    IsClosedRegularC1DiniCurve (Φ '' Icc 0 (2 * Real.pi)) := by
  intro e₀ e₁ Φ
  let Φ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (-Real.sin t) • e₀ + Real.cos t • e₁
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he_orth : @inner ℝ _ _ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hcomb_norm : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [norm_add_sq_real, norm_smul, norm_smul, he0_norm, he1_norm, mul_one, mul_one,
      inner_smul_left, inner_smul_right, he_orth]
    simp [sq_abs]
  have hhas : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t ↦
    ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdw : ∀ t ∈ Icc 0 (2 * Real.pi), derivWithin Φ (Icc 0 (2 * Real.pi)) t = Φ' t :=
    fun t ht ↦ (hhas t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hpi t ht)
  have hcd : ContDiff ℝ 1 Φ :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  refine ⟨0, 2 * Real.pi, Φ, rfl, ⟨hpi, hcd.contDiffOn, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [hdw t ht]
    have hsq : ‖Φ' t‖ ^ 2 = 1 := by
      dsimp only [Φ']
      rw [hcomb_norm]
      linarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (Φ' t)]
  · simp [Φ]
  · rw [hdw 0 ⟨le_rfl, hpi.le⟩, hdw (2 * Real.pi) ⟨hpi.le, le_rfl⟩]
    simp [Φ']
  · intro s hs t ht hst
    have hcos : Real.cos s = Real.cos t := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, by omega⟩) hst
      simpa [Φ, e₀, e₁] using this
    have hsin : Real.sin s = Real.sin t := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨1, by omega⟩) hst
      simpa [Φ, e₀, e₁] using this
    have hcos_c : Complex.cos s = Complex.cos t := by exact_mod_cast hcos
    have hsin_c : Complex.sin s = Complex.sin t := by exact_mod_cast hsin
    have hexp : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, hcos_c, hsin_c]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hrel : s - t = k * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp [Complex.mul_im] at him
      linarith
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hneg | hpos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [hs.1, ht.2, hpi]
      · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hpos
        nlinarith [hs.2, ht.1, hpi]
    subst hk0
    push_cast at hrel
    linarith
  · have hlip_R : ∀ u v : ℝ, ‖Φ' u - Φ' v‖ ≤ 2 * |u - v| := by
      intro u v
      have hdiff_eq : Φ' u - Φ' v =
          (-Real.sin u - -Real.sin v) • e₀ + (Real.cos u - Real.cos v) • e₁ := by
        dsimp only [Φ']; rw [sub_smul, sub_smul]; abel
      have hsq : ‖Φ' u - Φ' v‖ ^ 2 ≤ (2 * |u - v|) ^ 2 := by
        rw [hdiff_eq, hcomb_norm]
        have hs1 : |-Real.sin u - -Real.sin v| ≤ |u - v| := by
          have := Real.abs_sin_sub_sin_le v u
          simpa only [neg_sub_neg, abs_sub_comm] using this
        have hc1 : |Real.cos u - Real.cos v| ≤ |u - v| := Real.abs_cos_sub_cos_le u v
        have hs2 : (-Real.sin u - -Real.sin v) ^ 2 ≤ |u - v| ^ 2 := by
          rw [← sq_abs (-Real.sin u - -Real.sin v)]
          exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
        have hc2 : (Real.cos u - Real.cos v) ^ 2 ≤ |u - v| ^ 2 := by
          rw [← sq_abs (Real.cos u - Real.cos v)]
          exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
        linarith [sq_nonneg |u - v|]
      nlinarith [norm_nonneg (Φ' u - Φ' v), abs_nonneg (u - v)]
    have hper : Function.Periodic Φ' (2 * Real.pi) := fun u ↦ by
      dsimp only [Φ']
      rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
    have hlip_cyc : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ y ∈ Icc 0 (2 * Real.pi),
        ‖Φ' x - Φ' y‖ ≤ 2 * cyclicDist (2 * Real.pi) x y := by
      intro x hx y hy
      set p : ℝ := 2 * Real.pi
      rw [cyclicDist_def, dist_eq_norm, ← AddCircle.coe_sub]
      by_cases hhalf : |x - y| ≤ p / 2
      · have hnorm : ‖((x - y : ℝ) : AddCircle p)‖ = |x - y| :=
          (AddCircle.norm_coe_eq_abs_iff p hpi.ne').mpr (by simpa [abs_of_pos hpi] using hhalf)
        rw [hnorm]
        exact hlip_R x y
      · rcases le_or_gt 0 (x - y) with hxy0 | hxy0
        · have hxp : x - y ≤ p := by linarith [hx.2, hy.1]
          have hnorm : ‖((x - y - p : ℝ) : AddCircle p)‖ = |x - y - p| :=
            (AddCircle.norm_coe_eq_abs_iff p hpi.ne').mpr (by
              rw [abs_of_pos hpi, abs_le]
              rw [abs_of_nonneg hxy0] at hhalf
              constructor <;> linarith)
          have hcoe : ((x - y - p : ℝ) : AddCircle p) = ((x - y : ℝ) : AddCircle p) := by
            rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
          have hper_x : Φ' (x - p) = Φ' x := by
            simpa [sub_eq_add_neg] using hper (x - p) |>.symm
          rw [← hcoe, hnorm, ← hper_x]
          simpa [sub_right_comm] using hlip_R (x - p) y
        · have hyp : y - x ≤ p := by linarith [hy.2, hx.1]
          have hnorm : ‖((x - y + p : ℝ) : AddCircle p)‖ = |x - y + p| :=
            (AddCircle.norm_coe_eq_abs_iff p hpi.ne').mpr (by
              rw [abs_of_pos hpi, abs_le]
              rw [abs_of_neg hxy0] at hhalf
              constructor <;> linarith)
          have hcoe : ((x - y + p : ℝ) : AddCircle p) = ((x - y : ℝ) : AddCircle p) := by
            rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
          have hper_x : Φ' (x + p) = Φ' x := hper x
          rw [← hcoe, hnorm, ← hper_x]
          simpa [add_sub_right_comm] using hlip_R (x + p) y
    have hbdd_osc : ∀ t > 0, BddAbove (cyclicDerivOscSet 0 (2 * Real.pi) Φ t) := by
      intro t ht
      refine ⟨2 * t, ?_⟩
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
      dsimp only at hx hy hxy ⊢
      rw [sub_zero] at hxy
      rw [hdw x hx, hdw y hy]
      exact (hlip_cyc x hx y hy).trans (mul_le_mul_of_nonneg_left
        (hxy.trans (by simp [ht.le])) (by norm_num))
    have hmod_le : ∀ t ∈ Ioc (0 : ℝ) 1, cyclicDerivModulus 0 (2 * Real.pi) Φ t ≤ 2 * t := by
      intro t ht
      rw [cyclicDerivModulus_def, ite_eq_right (not_le_of_gt ht.1)]
      refine csSup_le
        ⟨0, ⟨⟨0, 0⟩, ⟨⟨le_rfl, hpi.le⟩, ⟨le_rfl, hpi.le⟩, by simp [cyclicDist, ht.1.le]⟩,
          by simp⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
      dsimp only at hx hy hxy ⊢
      rw [sub_zero] at hxy
      rw [hdw x hx, hdw y hy]
      exact (hlip_cyc x hx y hy).trans (mul_le_mul_of_nonneg_left
        (hxy.trans (by simp [ht.1.le])) (by norm_num))
    have hmono : MonotoneOn (cyclicDerivModulus 0 (2 * Real.pi) Φ) (Icc 0 1) := by
      intro s hs t ht hst
      rcases hs.1.eq_or_lt with rfl | hs0
      · rw [cyclicDerivModulus_zero]
        rcases ht.1.eq_or_lt with rfl | ht0
        · rw [cyclicDerivModulus_zero]
        · rw [cyclicDerivModulus_def, ite_eq_right (not_le_of_gt ht0)]
          exact le_csSup (hbdd_osc t ht0)
            ⟨⟨0, 0⟩, ⟨⟨le_rfl, hpi.le⟩, ⟨le_rfl, hpi.le⟩, by simp [cyclicDist, ht0.le]⟩, by simp⟩
      · have ht0 : 0 < t := hs0.trans_le hst
        rw [cyclicDerivModulus_def, ite_eq_right (not_le_of_gt hs0),
          cyclicDerivModulus_def, ite_eq_right (not_le_of_gt ht0)]
        refine csSup_le_csSup (hbdd_osc t ht0)
          ⟨0, ⟨⟨0, 0⟩, ⟨⟨le_rfl, hpi.le⟩, ⟨le_rfl, hpi.le⟩, by simp [cyclicDist, hs0.le]⟩,
            by simp⟩⟩
          (image_mono fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans (max_le_max_left 0 hst)⟩)
    have hunit : IsUnitModulus (cyclicDerivModulus 0 (2 * Real.pi) Φ) := by
      refine ⟨cyclicDerivModulus_zero _ _ _, hmono, ?_⟩
      have hlin_lim : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝 0) := by
        have hcont_lin : Continuous (fun t : ℝ ↦ 2 * t) := by fun_prop
        simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hlin_lim
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
        have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        simpa using hmono h0 ⟨ht.1.le, ht.2⟩ ht.1.le
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using hmod_le t ht
    rw [hunit.isDiniModulus_iff_eDiniIntegral_lt_top, eDiniIntegral_def]
    calc
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (cyclicDerivModulus 0 (2 * Real.pi) Φ t / t)
        ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal 2 := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          exact (div_le_iff₀ ht.1).mpr (hmod_le t ht)
      _ = ENNReal.ofReal 2 * volume (Ioc (0 : ℝ) 1) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

end DiniContinuity
