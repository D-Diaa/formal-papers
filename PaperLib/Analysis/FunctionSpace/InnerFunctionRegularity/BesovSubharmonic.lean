module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.DiskSubharmonic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BesovDyadicEquiv

/-!
# Dyadic Characterization and Norm Equivalence for Analytic Besov Spaces

This file establishes the dyadic shell characterization of analytic Besov spaces on the open unit
disc and proves the equivalence between the fractional-derivative Besov functional
`Complex.analyticBesovNormRpow` and the iterated-derivative Besov functional
`besovIteratedDerivNormRpow` for all $0 < p, q < \infty$, $0 \le \alpha$, and integer
$m > \alpha$, under the standard Lean axioms.

## Main definitions

- `besovIteratedDerivNormRpow`: the $q$-th power of the iterated-derivative analytic Besov
  functional using `iteratedDeriv m f` with weight $(1 - r)^{(m - \alpha) q - 1}$.

## Main results

- `besov_dyadic_sum_lt_top_iff`: dyadic shell discretization of the weighted Besov integral
  for holomorphic functions on the open unit disc and all $0 < p, q < \infty$, $0 < a$.
- `analyticBesovNormRpow_lt_top_iff_besovIteratedDerivNormRpow_lt_top`: finiteness of
  `Complex.analyticBesovNormRpow f α p q` is equivalent to finiteness of
  `besovIteratedDerivNormRpow f m α p q` for every integer $m > \alpha$ and all $0 < p, q$.

## References

- G. H. Hardy and J. E. Littlewood, *Some properties of fractional integrals. II*, Math. Z. **34**
  (1932), 403–439.
- T. M. Flett, *The dual of an inequality of Hardy and Littlewood and some related inequalities*,
  J. Math. Anal. Appl. **38** (1972), 746–765.
- K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, Graduate Texts in Mathematics
  **226**, Springer, New York, 2005.
- M. Pavlović, *Function Classes on the Unit Disc*, De Gruyter Studies in Mathematics **52**,
  De Gruyter, Berlin, 2014.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### 1. Iterated-Derivative Besov Functional and Dyadic Discretization -/

/-- The `q`-th power of the iterated-derivative analytic Besov functional on the open unit disc,
using `iteratedDeriv m f` with radial weight `(1 - r) ^ ((m - α) * q - 1)`. -/
noncomputable def besovIteratedDerivNormRpow (f : ℂ → ℂ) (m : ℕ) (α p q : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo (0 : ℝ) 1,
    (Complex.diskCircleMeanRpow p r (iteratedDeriv m f)) ^ (q / p) *
      ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α) * q - 1))

/-- Definitional unfolding of `besovIteratedDerivNormRpow`. -/
theorem besovIteratedDerivNormRpow_def (f : ℂ → ℂ) (m : ℕ) (α p q : ℝ) :
    besovIteratedDerivNormRpow f m α p q =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (Complex.diskCircleMeanRpow p r (iteratedDeriv m f)) ^ (q / p) *
          ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α) * q - 1)) := by rfl

private lemma dyadic_weight_lintegral {a q : ℝ} (haq : 0 < a * q) (j : ℕ) :
    ∫⁻ r in Set.Ico (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1)),
        ENNReal.ofReal ((1 - r) ^ (a * q - 1)) =
      ENNReal.ofReal ((1 - (2 : ℝ)⁻¹ ^ (a * q)) / (a * q)) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q)) := by
  let b : ℝ := 1 - (2 : ℝ)⁻¹ ^ j
  let c : ℝ := 1 - (2 : ℝ)⁻¹ ^ (j + 1)
  have hbc : b ≤ c := by
    simp only [b, c, sub_le_sub_iff_left]
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have hc1 : c < 1 := by simp only [c]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) by positivity]
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (a * q - 1)) (Set.Icc b c) :=
    (continuousOn_const.fun_sub continuousOn_id).rpow_const fun r hr ↦
      Or.inl (ne_of_gt (by dsimp only [id]; linarith [hr.2, hc1]))
  have hint_on : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (a * q - 1)) (Set.Ico b c) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem measurableSet_Ico
    fun r hr ↦ Real.rpow_nonneg (by linarith [hr.2, hc1]) _)]
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc]
  have hderiv : ∀ r ∈ Set.uIcc b c,
      HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ (a * q) / (a * q)) ((1 - r) ^ (a * q - 1)) r := by
    intro r hr
    rw [Set.uIcc_of_le hbc] at hr
    have h1r : 0 < 1 - r := by linarith [hr.2, hc1]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    have hrp := (hsub.rpow_const (p := a * q) (Or.inl h1r.ne')).neg.div_const (a * q)
    convert hrp using 1
    rw [neg_mul, one_mul, neg_mul, neg_neg, mul_comm (a * q), mul_div_cancel_right₀ _ haq.ne']
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.mono (by rw [Set.uIcc_of_le hbc])).intervalIntegrable
  rw [hFTC]
  have hval : -(1 - c) ^ (a * q) / (a * q) - -(1 - b) ^ (a * q) / (a * q) =
      (1 - (2 : ℝ)⁻¹ ^ (a * q)) / (a * q) * ((2 : ℝ)⁻¹ ^ j) ^ (a * q) := by
    simp only [b, c, sub_sub_cancel, pow_succ]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [hval, ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr
    (Real.rpow_le_one (by positivity) (by norm_num) haq.le)) haq.le)]

/-- **Dyadic shell discretization of analytic Besov integrals**: for `f` holomorphic on the open
unit disc, `0 < p`, `0 < q`, and `0 < a`, the radial Besov integral with weight
`(1 - r) ^ (a * q - 1)` is finite if and only if the dyadic series at radii `1 - 2^{-(j + 1)}`
is finite. -/
theorem besov_dyadic_sum_lt_top_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (Complex.diskCircleMeanRpow p r f) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ (a * q - 1))) < ⊤ ↔
    (∑' j : ℕ,
      (Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1)) f) ^ (q / p) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) < ⊤ := by
  have hqp : 0 ≤ q / p := div_nonneg hq.le hp.le
  have haq : 0 < a * q := mul_pos ha hq
  let r : ℕ → ℝ := fun j ↦ 1 - (2 : ℝ)⁻¹ ^ j
  let I : ℕ → Set ℝ := fun j ↦ Set.Ico (r j) (r (j + 1))
  have hr_nonneg : ∀ j : ℕ, 0 ≤ r j := fun j ↦
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  have hr_lt1 : ∀ j : ℕ, r j < 1 := fun j ↦
    sub_lt_self 1 (by positivity)
  have hr_mono : StrictMono r := fun i j hij ↦
    sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hij) 1
  have hI_meas : ∀ j : ℕ, MeasurableSet (I j) := fun _ ↦ measurableSet_Ico
  have hI_disj : Pairwise (Disjoint on I) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases hij.lt_or_gt with h | h
    · have hle : r (i + 1) ≤ r j := hr_mono.monotone (Nat.succ_le_of_lt h)
      linarith [hxi.2, hxj.1]
    · have hle : r (j + 1) ≤ r i := hr_mono.monotone (Nat.succ_le_of_lt h)
      linarith [hxj.2, hxi.1]
  have hae_union : (⋃ j : ℕ, I j) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
    have hsub : (⋃ j : ℕ, I j) ⊆ Set.Ico (0 : ℝ) 1 :=
      Set.iUnion_subset fun j x hx ↦ ⟨(show (0 : ℝ) = r 0 by simp [r]) ▸
        (hr_mono.monotone (Nat.zero_le j)).trans hx.1, hx.2.trans (hr_lt1 (j + 1))⟩
    have hsup : Set.Ico (0 : ℝ) 1 ⊆ ⋃ j : ℕ, I j := by
      intro x hx
      have hex : ∃ j : ℕ, (2 : ℝ)⁻¹ ^ j ≤ 1 - x :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num)).eventually (ge_mem_nhds (sub_pos.mpr hx.2))).exists
      classical
      let k := Nat.find hex
      have hk : (2 : ℝ)⁻¹ ^ k ≤ 1 - x := Nat.find_spec hex
      cases hk_eq : k with
      | zero =>
        rw [hk_eq, pow_zero] at hk
        have hx0 : x = 0 := by linarith [hx.1]
        exact Set.mem_iUnion.mpr ⟨0, by simp [I, r, hx0]; norm_num⟩
      | succ j =>
        rw [hk_eq] at hk
        have hlt : 1 - x < (2 : ℝ)⁻¹ ^ j :=
          not_le.mp (Nat.find_min hex (m := j) (by omega))
        rcases eq_or_lt_of_le hk with heq | hstrict
        · exact Set.mem_iUnion.mpr ⟨j + 1, by
            simp only [I, r, Set.mem_Ico]
            have hpow : (2 : ℝ)⁻¹ ^ (j + 1 + 1) < (2 : ℝ)⁻¹ ^ (j + 1) :=
              pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self (j + 1))
            exact ⟨by linarith, by linarith⟩⟩
        · exact Set.mem_iUnion.mpr ⟨j, by
            simp only [I, r, Set.mem_Ico]; exact ⟨by linarith, by linarith⟩⟩
    rw [Set.Subset.antisymm hsub hsup]
    exact Ioo_ae_eq_Ico.symm
  let Φ : ℝ → ℝ≥0∞ := fun t ↦
    (Complex.diskCircleMeanRpow p t f) ^ (q / p) * ENNReal.ofReal ((1 - t) ^ (a * q - 1))
  have hsplit : ∫⁻ t in Set.Ioo (0 : ℝ) 1, Φ t = ∑' j : ℕ, ∫⁻ t in I j, Φ t := by
    rw [← setLIntegral_congr hae_union, lintegral_iUnion hI_meas hI_disj]
  let c : ℝ := (1 - (2 : ℝ)⁻¹ ^ (a * q)) / (a * q)
  have hc_pos : 0 < c := div_pos
    (sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) haq)) haq
  have hterm_le : ∀ j : ℕ, ∫⁻ t in I j, Φ t ≤
      ENNReal.ofReal c * ((Complex.diskCircleMeanRpow p (r (j + 1)) f) ^ (q / p) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) := fun j ↦ by
    calc
      ∫⁻ t in I j, Φ t
          ≤ ∫⁻ t in I j, (Complex.diskCircleMeanRpow p (r (j + 1)) f) ^ (q / p) *
              ENNReal.ofReal ((1 - t) ^ (a * q - 1)) :=
            setLIntegral_mono' (hI_meas j) fun t ht ↦ mul_le_mul_left
              (ENNReal.rpow_le_rpow (diskCircleMeanRpow_mono hf hp
                ((hr_nonneg j).trans ht.1) ht.2.le (hr_lt1 (j + 1))) hqp) _
      _ = (Complex.diskCircleMeanRpow p (r (j + 1)) f) ^ (q / p) *
            ∫⁻ t in I j, ENNReal.ofReal ((1 - t) ^ (a * q - 1)) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              ((measurable_const.sub measurable_id).pow_const _))
      _ = _ := by rw [dyadic_weight_lintegral haq j]; ring
  have hterm_ge : ∀ j : ℕ,
      ENNReal.ofReal c * ((Complex.diskCircleMeanRpow p (r j) f) ^ (q / p) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) ≤ ∫⁻ t in I j, Φ t := fun j ↦ by
    calc
      _ = (Complex.diskCircleMeanRpow p (r j) f) ^ (q / p) *
            ∫⁻ t in I j, ENNReal.ofReal ((1 - t) ^ (a * q - 1)) := by
            rw [dyadic_weight_lintegral haq j]; ring
      _ = ∫⁻ t in I j, (Complex.diskCircleMeanRpow p (r j) f) ^ (q / p) *
            ENNReal.ofReal ((1 - t) ^ (a * q - 1)) :=
            (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              ((measurable_const.sub measurable_id).pow_const _))).symm
      _ ≤ ∫⁻ t in I j, Φ t :=
            setLIntegral_mono' (hI_meas j) fun t ht ↦ mul_le_mul_left
              (ENNReal.rpow_le_rpow (diskCircleMeanRpow_mono hf hp
                (hr_nonneg j) ht.1 (ht.2.trans (hr_lt1 (j + 1)))) hqp) _
  rw [hsplit]
  constructor
  · intro hlt
    have hshift : ENNReal.ofReal (c * (2 : ℝ)⁻¹ ^ (a * q)) *
        (∑' j : ℕ, (Complex.diskCircleMeanRpow p (r (j + 1)) f) ^ (q / p) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) ≤ ∑' j : ℕ, ∫⁻ t in I j, Φ t := by
      rw [← ENNReal.tsum_mul_left]
      calc
        _ = ∑' j : ℕ, ENNReal.ofReal c * ((Complex.diskCircleMeanRpow p (r (j + 1)) f) ^ (q / p) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + 1)) ^ (a * q))) := tsum_congr fun j ↦ by
              have hpow : ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (a * q) =
                  ((2 : ℝ)⁻¹ ^ j) ^ (a * q) * (2 : ℝ)⁻¹ ^ (a * q) := by
                rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
              rw [hpow, ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ∑' j : ℕ, ∫⁻ t in I (j + 1), Φ t := tsum_le_tsum fun j ↦ hterm_ge (j + 1)
        _ ≤ ∑' j : ℕ, ∫⁻ t in I j, Φ t := by
              conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
              exact le_add_self
    have hc2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c * (2 : ℝ)⁻¹ ^ (a * q)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    rcases ENNReal.mul_lt_top_iff.mp (hshift.trans_lt hlt) with ⟨_, h⟩ | h0 | h0
    · exact h
    · exact absurd h0 hc2_pos.ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  · intro hlt
    calc
      ∑' j : ℕ, ∫⁻ t in I j, Φ t
          ≤ ∑' j : ℕ, ENNReal.ofReal c * ((Complex.diskCircleMeanRpow p (r (j + 1)) f) ^ (q / p) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal c * _ := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

/-! ### 2. Order-Shifting Estimates for Weighted Besov Integrals -/

private noncomputable def besovWeightInt (g : ℂ → ℂ) (p q a : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo (0 : ℝ) 1,
    (Complex.diskCircleMeanRpow p r g) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (a * q - 1))

private lemma besovWeightInt_congr_ball {g₁ g₂ : ℂ → ℂ} {p q a : ℝ}
    (heq : ∀ ⦃z : ℂ⦄, z ∈ Metric.ball (0 : ℂ) 1 → g₁ z = g₂ z) :
    besovWeightInt g₁ p q a = besovWeightInt g₂ p q a := by
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  congr 2
  rw [Complex.diskCircleMeanRpow_def, Complex.diskCircleMeanRpow_def]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  rw [heq hmem]

private lemma besovWeightInt_mono_a {g : ℂ → ℂ} {p q a₁ a₂ : ℝ} (hq : 0 < q) (h12 : a₁ ≤ a₂) :
    besovWeightInt g p q a₂ ≤ besovWeightInt g p q a₁ :=
  setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (by linarith [hr.2])
      (by linarith [hr.1]) (by nlinarith))) _

private lemma besovWeightInt_const_lt_top (c : ℂ) {p q a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) :
    besovWeightInt (fun _ ↦ c) p q a < ⊤ := by
  rw [besovWeightInt, besov_dyadic_sum_lt_top_iff (differentiableOn_const c) hp hq ha]
  have hmean : ∀ r : ℝ, Complex.diskCircleMeanRpow p r (fun _ ↦ c) = ENNReal.ofReal (‖c‖ ^ p) :=
    fun r ↦ by
      rw [Complex.diskCircleMeanRpow_def, setLIntegral_const, Real.volume_Ioc, sub_zero,
        mul_comm (ENNReal.ofReal (‖c‖ ^ p)), ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
        inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
  simp_rw [hmean, ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hq.le hp.le)
    ENNReal.ofReal_ne_top) ?_
  have hgeom := tsum_two_inv_pow_ge (mul_pos ha hq) 0
  simp only [add_zero, pow_zero, Real.one_rpow, mul_one] at hgeom
  rw [hgeom]; exact ENNReal.ofReal_lt_top

private lemma besovWeightInt_add_lt_top {g₁ g₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ g₁ (Metric.ball (0 : ℂ) 1))
    (h₂ : DifferentiableOn ℂ g₂ (Metric.ball (0 : ℂ) 1))
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hb₁ : besovWeightInt g₁ p q a < ⊤) (hb₂ : besovWeightInt g₂ p q a < ⊤) :
    besovWeightInt (fun z ↦ g₁ z + g₂ z) p q a < ⊤ := by
  have hqp : 0 < q / p := div_pos hq hp
  rw [besovWeightInt, besov_dyadic_sum_lt_top_iff (h₁.fun_add h₂) hp hq ha]
  rw [besovWeightInt, besov_dyadic_sum_lt_top_iff h₁ hp hq ha] at hb₁
  rw [besovWeightInt, besov_dyadic_sum_lt_top_iff h₂ hp hq ha] at hb₂
  have hmean_lt : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Complex.diskCircleMeanRpow p r (fun z ↦ g₁ z + g₂ z) ≤
      ENNReal.ofReal (2 ^ p) *
        (Complex.diskCircleMeanRpow p r g₁ + Complex.diskCircleMeanRpow p r g₂) := by
    intro r hr0 hr1
    have hcont₁ : Continuous (fun θ : ℝ ↦
        ENNReal.ofReal (‖g₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)) :=
      ENNReal.continuous_ofReal.comp ((continuous_norm.comp (h₁.continuousOn.comp_continuous
        (continuous_const.fun_mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.fun_mul continuous_const))) fun θ ↦ by
            dsimp only [Function.comp_apply]
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1)).rpow_const fun _ ↦ Or.inr hp.le)
    rw [Complex.diskCircleMeanRpow_def, Complex.diskCircleMeanRpow_def,
      Complex.diskCircleMeanRpow_def, ← mul_add, ← lintegral_add_left hcont₁.measurable,
      ← mul_assoc, mul_comm (ENNReal.ofReal (2 ^ p)), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' (ENNReal.ofReal (2 ^ p)) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_
    have htri : ENNReal.ofReal (‖g₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          g₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
        (ENNReal.ofReal ‖g₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
          ENNReal.ofReal ‖g₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ p := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hp.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp.le)
    refine htri.trans ((ennreal_add_rpow_le hp _ _).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ p) ^ (q / p) * ENNReal.ofReal (2 ^ (q / p))
  have hterm : ∀ j : ℕ,
      (Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1)) (fun z ↦ g₁ z + g₂ z)) ^ (q / p) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q)) ≤
      C * ((Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1)) g₁) ^ (q / p) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q)) +
          (Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1)) g₂) ^ (q / p) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) := fun j ↦ by
    have h1 := ENNReal.rpow_le_rpow (hmean_lt (1 - (2 : ℝ)⁻¹ ^ (j + 1))
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
      (sub_lt_self 1 (by positivity))) hqp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le] at h1
    refine (mul_le_mul_left
      (h1.trans (mul_le_mul_right (ennreal_add_rpow_le hqp _ _) _)) _).trans_eq ?_
    simp only [C]; ring
  refine (tsum_le_tsum hterm).trans_lt ?_
  rw [ENNReal.tsum_mul_left, tsum_add]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hqp.le ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨hb₁, hb₂⟩)

private lemma besovWeightInt_const_mul_lt_top {g : ℂ → ℂ} (c : ℂ) {p q a : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hb : besovWeightInt g p q a < ⊤) :
    besovWeightInt (fun z ↦ c * g z) p q a < ⊤ := by
  have hqp : 0 < q / p := div_pos hq hp
  have hmean : ∀ r : ℝ, Complex.diskCircleMeanRpow p r (fun z ↦ c * g z) =
      ENNReal.ofReal (‖c‖ ^ p) * Complex.diskCircleMeanRpow p r g := fun r ↦ by
    rw [Complex.diskCircleMeanRpow_def, Complex.diskCircleMeanRpow_def,
      ← mul_assoc, mul_comm (ENNReal.ofReal (‖c‖ ^ p)), mul_assoc,
      ← lintegral_const_mul' (ENNReal.ofReal (‖c‖ ^ p)) _ ENNReal.ofReal_ne_top]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) p)]
  have heq : besovWeightInt (fun z ↦ c * g z) p q a =
      ENNReal.ofReal (‖c‖ ^ p) ^ (q / p) * besovWeightInt g p q a := by
    simp only [besovWeightInt, hmean, ENNReal.mul_rpow_of_nonneg _ _ hqp.le, mul_assoc]
    have hne : ENNReal.ofReal (‖c‖ ^ p) ^ (q / p) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hqp.le ENNReal.ofReal_ne_top).ne
    rw [lintegral_const_mul' _ _ hne]
  rw [heq]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hqp.le ENNReal.ofReal_ne_top) hb

private lemma besovWeightInt_le_of_norm_le {g₁ g₂ : ℂ → ℂ} {p q a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g₁ z‖ ≤ ‖g₂ z‖) :
    besovWeightInt g₁ p q a ≤ besovWeightInt g₂ p q a :=
  setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_left
    (ENNReal.rpow_le_rpow (by
      rw [Complex.diskCircleMeanRpow_def, Complex.diskCircleMeanRpow_def]
      refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hle _ ?_) hp.le)) _
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2) (div_nonneg hq.le hp.le)) _

private lemma besovWeightInt_finset_sum_lt_top {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1))
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hb : ∀ i ∈ s, besovWeightInt (g i) p q a < ⊤) :
    besovWeightInt (fun z ↦ ∑ i ∈ s, g i z) p q a < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using besovWeightInt_const_lt_top 0 hp hq ha
  | insert i s hi ih =>
    rw [show (fun z ↦ ∑ j ∈ insert i s, g j z) = fun z ↦ g i z + ∑ j ∈ s, g j z from
      funext fun _ ↦ Finset.sum_insert hi]
    exact besovWeightInt_add_lt_top (hg i (Finset.mem_insert_self i s))
      (DifferentiableOn.fun_sum fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) hp hq ha
      (hb i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)))

/-- **Upward shift by +1**: `B(g, a) < ⊤ → B(D^1 g, a + 1) < ⊤`. -/
private lemma besovWeightInt_shift_up_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hb : besovWeightInt g p q a < ⊤) :
    besovWeightInt (Complex.diskFractionalDeriv 1 g) p q (a + 1) < ⊤ := by
  have hqp : 0 < q / p := div_pos hq hp
  rw [besovWeightInt_congr_ball fun _ hz ↦ diskFractionalDeriv_one hg hz]
  have hzg : besovWeightInt (fun z ↦ z * deriv g z) p q (a + 1) ≤
      besovWeightInt (deriv g) p q (a + 1) :=
    besovWeightInt_le_of_norm_le hp hq fun z hz ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le
  have hderiv_lt : besovWeightInt (deriv g) p q (a + 1) < ⊤ := by
    obtain ⟨C, hC, hCd⟩ := diskCircleMeanRpow_deriv_le hp
    rw [besovWeightInt, besov_dyadic_sum_lt_top_iff (hg.deriv isOpen_ball) hp hq (by linarith)]
    rw [besovWeightInt, besov_dyadic_sum_lt_top_iff hg hp hq ha] at hb
    let K : ℝ≥0∞ := ENNReal.ofReal ((C * 2 ^ p) ^ (q / p) * 2 ^ (a * q))
    have hterm : ∀ j : ℕ,
        (Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1)) (deriv g)) ^ (q / p) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((a + 1) * q)) ≤
        K * ((Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 2)) g) ^ (q / p) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + 1)) ^ (a * q))) := fun j ↦ by
      have hd := hCd hg (r := 1 - (2 : ℝ)⁻¹ ^ (j + 1))
        (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
        (sub_lt_self 1 (by positivity))
      rw [sub_sub_cancel, show (1 + (1 - (2 : ℝ)⁻¹ ^ (j + 1))) / 2 = 1 - (2 : ℝ)⁻¹ ^ (j + 2) by
        rw [pow_succ]; ring] at hd
      have hpow := ENNReal.rpow_le_rpow hd hqp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le] at hpow
      have hconst : ENNReal.ofReal ((C * ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-p)) ^ (q / p)) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((a + 1) * q)) =
          K * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + 1)) ^ (a * q)) := by
        dsimp only [K]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : (C * ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-p)) ^ (q / p) =
            (C * 2 ^ p) ^ (q / p) * ((2 : ℝ)⁻¹ ^ j) ^ (-q) := by
          have hstep : ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-p) = ((2 : ℝ)⁻¹ ^ j) ^ (-p) * (2 : ℝ) ^ p := by
            rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
          rw [hstep,
            show C * (((2 : ℝ)⁻¹ ^ j) ^ (-p) * 2 ^ p) =
              (C * 2 ^ p) * ((2 : ℝ)⁻¹ ^ j) ^ (-p) by ring,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            show -p * (q / p) = -q by field_simp [hp.ne']]
        have h2 : ((2 : ℝ)⁻¹ ^ j) ^ (-q) * ((2 : ℝ)⁻¹ ^ j) ^ ((a + 1) * q) =
            ((2 : ℝ)⁻¹ ^ j) ^ (a * q) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have h3 : ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (a * q) =
            ((2 : ℝ)⁻¹ ^ j) ^ (a * q) * (2 : ℝ) ^ (-(a * q)) := by
          rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
        have h2aq : (2 : ℝ) ^ (a * q) * (2 : ℝ) ^ (-(a * q)) = 1 := by
          rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
        rw [h1, mul_assoc, h2, h3]
        linear_combination ((C * 2 ^ p) ^ (q / p) * ((2 : ℝ)⁻¹ ^ j) ^ (a * q)) * h2aq.symm
      calc
        _ ≤ ENNReal.ofReal ((C * ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-p)) ^ (q / p)) *
              Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 2)) g ^ (q / p) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((a + 1) * q)) := mul_le_mul_left hpow _
        _ = (ENNReal.ofReal ((C * ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-p)) ^ (q / p)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((a + 1) * q))) *
              Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 2)) g ^ (q / p) := by ring
        _ = K * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + 1)) ^ (a * q)) *
              Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 2)) g ^ (q / p) := by rw [hconst]
        _ = _ := by ring
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt ?_ hb)
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    exact le_add_self
  exact besovWeightInt_add_lt_top (differentiableOn_id.fun_mul (hg.deriv isOpen_ball)) hg hp hq
    (by linarith) (hzg.trans_lt hderiv_lt) ((besovWeightInt_mono_a hq (by linarith)).trans_lt hb)

/-- **Downward shift by `-δ`**: `B(h, a + δ) < ⊤ → B(D^{-δ} h, a) < ⊤` for any `δ > 0`. -/
private lemma besovWeightInt_shift_down {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    {p q a δ : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hδ : 0 < δ)
    (hb : besovWeightInt h p q (a + δ) < ⊤) :
    besovWeightInt (Complex.diskFractionalDeriv (-δ) h) p q a < ⊤ := by
  have hqp : 0 < q / p := div_pos hq hp
  have hgam_pos : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
  obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by norm_num))
    (continuous_norm.comp_continuousOn
      (hh.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))))
  let M₀ : ℝ := ‖h w₀‖
  have hM₀_bd : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖h w‖ ≤ M₀ := fun w hw ↦
    hw₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  let u_pt : ℕ → ℕ → ℝ := fun k i ↦ 1 - (2 : ℝ)⁻¹ ^ (k + 1) + (i : ℝ) * (2 : ℝ)⁻¹ ^ (k + 4)
  have hu_step : ∀ k i : ℕ, u_pt k (i + 1) - u_pt k i = (2 : ℝ)⁻¹ ^ (k + 4) := fun k i ↦ by
    simp only [u_pt, Nat.cast_add, Nat.cast_one]; ring
  have hu_end : ∀ k : ℕ, u_pt k 4 = 1 - (2 : ℝ)⁻¹ ^ (k + 2) := fun k ↦ by
    simp only [u_pt, Nat.cast_ofNat]
    have h1 : (2 : ℝ)⁻¹ ^ (k + 1) = 8 * (2 : ℝ)⁻¹ ^ (k + 4) := by
      rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; norm_num; ring
    have h2 : (2 : ℝ)⁻¹ ^ (k + 2) = 4 * (2 : ℝ)⁻¹ ^ (k + 4) := by
      rw [show k + 4 = (k + 2) + 2 by omega, pow_add]; norm_num; ring
    linarith
  have hu_lo : ∀ k : ℕ, ∀ i : Fin 4, 1 - (2 : ℝ)⁻¹ ^ (k + 1) ≤ u_pt k i.val := fun k i ↦ by
    simp only [u_pt]; linarith [mul_nonneg (Nat.cast_nonneg i.val)
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k + 4))]
  have hu_hi : ∀ k : ℕ, ∀ i : Fin 4, u_pt k (i.val + 1) ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 2) := fun k i ↦ by
    rw [← hu_end k]; simp only [u_pt]
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ (4 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k + 4)]
  have hIoo_sub : ∀ k : ℕ, ∀ i : Fin 4,
      Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1)) ⊆ Set.Ioo (0 : ℝ) 1 := fun k i u hu ↦
    ⟨lt_of_le_of_lt (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
      ((hu_lo k i).trans_lt hu.1),
      hu.2.trans_le ((hu_hi k i).trans (sub_le_self 1 (by positivity)))⟩
  let Cδ : ℝ := (Real.Gamma δ)⁻¹ * max ((2 : ℝ) ^ (-2 * (δ - 1))) 1
  have hCδ_pos : 0 < Cδ :=
    mul_pos (inv_pos.mpr hgam_pos) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hw_bd : ∀ k : ℕ, ∀ i : Fin 4,
      (Real.Gamma δ)⁻¹ * ∫ u in Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1)),
        (Real.log u⁻¹) ^ (δ - 1) ≤ Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ := fun k i ↦ by
    have hpt_le : ∀ u ∈ Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1)),
        (Real.log u⁻¹) ^ (δ - 1) ≤
          max ((2 : ℝ) ^ (-2 * (δ - 1))) 1 * ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) := by
      intro u hu
      have hu_ge : 1 - (2 : ℝ)⁻¹ ^ (k + 1) ≤ u := (hu_lo k i).trans hu.1.le
      have hu_le : u ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 2) := hu.2.le.trans (hu_hi k i)
      have hu_half : 1 / 2 ≤ u := by
        have : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / 2 := by
          rw [pow_succ', one_div]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
        linarith
      have hu0 : 0 < u := by linarith
      have hl1 : 1 - u ≤ Real.log u⁻¹ := by
        rw [Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hu0]
      have hl2 : Real.log u⁻¹ ≤ 2 * (1 - u) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
        rw [show u⁻¹ - 1 = (1 - u) / u by field_simp [hu0.ne']] at h1
        have hpos2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
        exact h1.trans ((div_le_iff₀ hu0).mpr (by nlinarith [hu_le, hpos2]))
      have hlog_lo : (2 : ℝ)⁻¹ ^ (k + 2) ≤ Real.log u⁻¹ := by linarith
      have hlog_hi : Real.log u⁻¹ ≤ (2 : ℝ)⁻¹ ^ k := by
        have h2 : 2 * (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by rw [pow_succ']; ring
        linarith
      by_cases hδ1 : 1 ≤ δ
      · have hle := Real.rpow_le_rpow (lt_of_lt_of_le (by positivity) hlog_lo).le hlog_hi
          (by linarith : 0 ≤ δ - 1)
        have hmul := mul_le_mul_of_nonneg_right (le_max_right ((2 : ℝ) ^ (-2 * (δ - 1))) 1)
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k) (δ - 1))
        rw [one_mul] at hmul
        exact hle.trans hmul
      · push Not at hδ1
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2))
          hlog_lo (by linarith : δ - 1 ≤ 0)
        have h2 : ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (δ - 1) =
            (2 : ℝ) ^ (-2 * (δ - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) := by
          rw [pow_add, Real.mul_rpow (by positivity) (by positivity), mul_comm]
          congr 1; rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; push_cast; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hint_sub : IntegrableOn (fun u : ℝ ↦ (Real.log u⁻¹) ^ (δ - 1))
        (Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1))) volume :=
      ((integrableOn_Ioo_log_inv_rpow_mul_pow hδ 0).mono_set (hIoo_sub k i)).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioo
    have hint_le : ∫ u in Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1)), (Real.log u⁻¹) ^ (δ - 1) ≤
        max ((2 : ℝ) ^ (-2 * (δ - 1))) 1 * ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) * (2 : ℝ)⁻¹ ^ (k + 4) := by
      calc
        _ ≤ ∫ _ in Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1)),
              max ((2 : ℝ) ^ (-2 * (δ - 1))) 1 * ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) :=
            setIntegral_mono_on hint_sub
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo hpt_le
        _ = _ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, hu_step k i.val,
              ENNReal.toReal_ofReal (by positivity)]; ring
    have hpow_le : ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) * (2 : ℝ)⁻¹ ^ (k + 4) ≤ ((2 : ℝ)⁻¹ ^ k) ^ δ := by
      have h1 : (2 : ℝ)⁻¹ ^ (k + 4) ≤ (2 : ℝ)⁻¹ ^ k := by
        rw [pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      calc
        ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) * (2 : ℝ)⁻¹ ^ (k + 4)
            ≤ ((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) * ((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ) := by rw [Real.rpow_one]; gcongr
        _ = ((2 : ℝ)⁻¹ ^ k) ^ δ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]
    calc
      (Real.Gamma δ)⁻¹ *
          ∫ u in Set.Ioo (u_pt k i.val) (u_pt k (i.val + 1)), (Real.log u⁻¹) ^ (δ - 1)
          ≤ (Real.Gamma δ)⁻¹ * (max ((2 : ℝ) ^ (-2 * (δ - 1))) 1 *
              (((2 : ℝ)⁻¹ ^ k) ^ (δ - 1) * (2 : ℝ)⁻¹ ^ (k + 4))) := by
            have := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hgam_pos.le); linarith
      _ ≤ (Real.Gamma δ)⁻¹ * (max ((2 : ℝ) ^ (-2 * (δ - 1))) 1 * ((2 : ℝ)⁻¹ ^ k) ^ δ) := by gcongr
      _ = Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ := by simp only [Cδ]; ring
  let r_dy : ℕ → ℝ := fun m ↦ 1 - (2 : ℝ)⁻¹ ^ (m + 1)
  let A : ℕ → ℝ≥0∞ := fun m ↦ Complex.diskCircleMeanRpow p (r_dy m) h
  have hA_mono : Monotone A := fun m₁ m₂ h12 ↦ by
    have hpow : (2 : ℝ)⁻¹ ^ (m₂ + 1) ≤ (2 : ℝ)⁻¹ ^ (m₁ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right h12 1)
    exact diskCircleMeanRpow_mono hh hp (r₁ := r_dy m₁) (r₂ := r_dy m₂)
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
      (by dsimp only [r_dy]; linarith) (sub_lt_self 1 (by positivity))
  let S : ℕ → ℕ → Fin 4 → ℝ → ℝ≥0∞ := fun j k i θ ↦
    ⨆ u ∈ Set.Icc (r_dy j * u_pt k i.val) (r_dy j * u_pt k (i.val + 1)),
      ENNReal.ofReal ‖h ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
  let X : ℕ → ℕ → ℝ → ℝ≥0∞ := fun j k θ ↦ ∑ i : Fin 4, S j k i θ
  have hpt_D : ∀ j : ℕ, ∀ θ : ℝ,
      ENNReal.ofReal ‖Complex.diskFractionalDeriv (-δ) h
          ((r_dy j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ENNReal.ofReal M₀ +
          ∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X j k θ := fun j θ ↦ by
    have hr0 : 0 ≤ r_dy j := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
    have hr1 : r_dy j < 1 := sub_lt_self 1 (by positivity)
    let z : ℂ := (r_dy j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    rw [diskFractionalDeriv_neg_eq_integral hh hδ hz, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hgam_pos.le]
    have hnorm_le : (Real.Gamma δ)⁻¹ *
        ‖∫ u in Set.Ioo (0 : ℝ) 1, ((Real.log u⁻¹) ^ (δ - 1) : ℝ) • h ((u : ℂ) * z)‖ ≤
        (Real.Gamma δ)⁻¹ *
          ∫ u in Set.Ioo (0 : ℝ) 1, (Real.log u⁻¹) ^ (δ - 1) * ‖h ((u : ℂ) * z)‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg
            (Real.log_nonneg ((one_le_inv₀ hu.1).mpr hu.2.le)) _)])) (inv_nonneg.mpr hgam_pos.le)
    have hint_pos : IntegrableOn (fun u : ℝ ↦ (Real.log u⁻¹) ^ (δ - 1) * ‖h ((u : ℂ) * z)‖)
        (Set.Ioo (0 : ℝ) 1) volume := by
      obtain ⟨w₁, _, hw₁⟩ := (isCompact_closedBall (0 : ℂ) (r_dy j)).exists_isMaxOn
        (Metric.nonempty_closedBall.mpr hr0)
        (continuous_norm.comp_continuousOn
          (hh.continuousOn.mono (Metric.closedBall_subset_ball hr1)))
      refine ((integrableOn_Ioo_log_inv_rpow_mul_pow hδ 0).const_mul ‖h w₁‖).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul
          (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id.inv₀ fun u hu ↦ hu.1.ne')
            fun u hu ↦ inv_ne_zero hu.1.ne')
            fun u hu ↦ Or.inl (Real.log_pos ((one_lt_inv₀ hu.1).mpr hu.2)).ne')
          (continuous_norm.comp_continuousOn (hh.continuousOn.comp
            (Complex.continuous_ofReal.fun_mul continuous_const).continuousOn fun u hu ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
                norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                Complex.norm_exp_ofReal_mul_I, mul_one]; nlinarith [hu.2]))) measurableSet_Ioo
      · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
        have hlog : 0 ≤ Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu.1).mpr hu.2.le)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hlog _) (norm_nonneg _)),
          pow_zero, mul_one, mul_comm ‖h w₁‖]
        refine mul_le_mul_of_nonneg_left (hw₁ ?_) (Real.rpow_nonneg hlog _)
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hu.1.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_left hr0 hu.2.le
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hgam_pos.le),
      ofReal_integral_eq_lintegral_ofReal hint_pos
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
          mul_nonneg (Real.rpow_nonneg (Real.log_nonneg ((one_le_inv₀ hu.1).mpr hu.2.le)) _)
            (norm_nonneg _))]
    let J : ℕ × Fin 4 → Set ℝ := fun q ↦ Set.Ioo (u_pt q.1 q.2.val) (u_pt q.1 (q.2.val + 1))
    have hae_part : Set.Ioo (0 : ℝ) 1 =ᵐ[volume]
        (Set.Ioo (0 : ℝ) (1 / 2) ∪ ⋃ q : ℕ × Fin 4, J q) := by
      have hsub : Set.Ioo (0 : ℝ) (1 / 2) ∪ ⋃ q : ℕ × Fin 4, J q ⊆ Set.Ioo (0 : ℝ) 1 :=
        Set.union_subset (Set.Ioo_subset_Ioo_right (by norm_num))
          (Set.iUnion_subset fun ⟨k, i⟩ ↦ hIoo_sub k i)
      have hdiff_sub : Set.Ioo (0 : ℝ) 1 \ (Set.Ioo (0 : ℝ) (1 / 2) ∪ ⋃ q : ℕ × Fin 4, J q) ⊆
          Set.range (fun q : ℕ × ℕ ↦ u_pt q.1 q.2) := by
        intro u ⟨hu, hnot⟩
        have hu_ge : 1 / 2 ≤ u := by
          by_contra hlt; push Not at hlt; exact hnot (Or.inl ⟨hu.1, hlt⟩)
        have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) < 1 - u :=
          (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (tendsto_add_atTop_nat 2)).eventually (gt_mem_nhds (sub_pos.mpr hu.2))).exists
        classical
        let k := Nat.find hex
        have hk : (2 : ℝ)⁻¹ ^ (k + 2) < 1 - u := Nat.find_spec hex
        have hk_ge : 1 - (2 : ℝ)⁻¹ ^ (k + 1) ≤ u := by
          cases hk_eq : k with
          | zero => norm_num; linarith
          | succ k' =>
            have hmin : ¬ (2 : ℝ)⁻¹ ^ (k' + 2) < 1 - u :=
              Nat.find_min hex (m := k') (by omega)
            linarith
        let t : ℝ := (u - (1 - (2 : ℝ)⁻¹ ^ (k + 1))) / (2 : ℝ)⁻¹ ^ (k + 4)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
        have ht4 : t < 4 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 4))]
          have : 4 * (2 : ℝ)⁻¹ ^ (k + 4) = (2 : ℝ)⁻¹ ^ (k + 1) - (2 : ℝ)⁻¹ ^ (k + 2) := by
            rw [show k + 4 = (k + 1) + 3 by omega, pow_add,
              show (k + 2) = (k + 1) + 1 by omega, pow_add]; norm_num; ring
          linarith
        let m : ℕ := Nat.floor t
        have hm_lt : m < 4 := (Nat.floor_lt ht0).mpr ht4
        have hm_le : u_pt k m ≤ u := by
          have := Nat.floor_le ht0
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 4))] at this
          simp only [u_pt]; linarith
        have hm_gt : u < u_pt k (m + 1) := by
          have := Nat.lt_floor_add_one t
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 4))] at this
          simp only [u_pt, Nat.cast_add, Nat.cast_one]; linarith
        rcases hm_le.eq_or_lt with heq | hgt
        · exact ⟨(k, m), heq⟩
        · have hmem : u ∈ ⋃ q : ℕ × Fin 4, J q :=
            Set.mem_iUnion.mpr ⟨(k, ⟨m, hm_lt⟩), ⟨hgt, hm_gt⟩⟩
          exact absurd (Or.inr hmem) hnot
      exact ae_eq_set.mpr ⟨((Set.countable_range _).mono hdiff_sub).measure_zero volume,
        by rw [sdiff_eq_bot_iff.mpr hsub]; simp⟩
    rw [setLIntegral_congr hae_part]
    refine (mul_le_mul_right (lintegral_union_le _ _ _) _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have hpiece1 : ∫⁻ u in Set.Ioo (0 : ℝ) (1 / 2),
          ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1) * ‖h ((u : ℂ) * z)‖) ≤
          ENNReal.ofReal (Real.Gamma δ) * ENNReal.ofReal M₀ := by
        calc
          _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) (1 / 2),
                ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1)) * ENNReal.ofReal M₀ :=
              setLIntegral_mono' measurableSet_Ioo fun u hu ↦ by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg
                  (Real.log_nonneg ((one_le_inv₀ hu.1).mpr (hu.2.le.trans (by norm_num)))) _)]
                refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (hM₀_bd _ ?_)) _
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
                  mul_one]; nlinarith [hu.2]
          _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1)) * ENNReal.ofReal M₀ :=
              lintegral_mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
          _ = (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1))) *
                ENNReal.ofReal M₀ := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (Real.Gamma δ) * ENNReal.ofReal M₀ := by
              congr 1
              have hint0 : IntegrableOn (fun u : ℝ ↦ (Real.log u⁻¹) ^ (δ - 1))
                  (Set.Ioo (0 : ℝ) 1) volume :=
                (integrableOn_Ioo_log_inv_rpow_mul_pow hδ 0).congr_fun
                  (fun _ _ ↦ by simp only [pow_zero, mul_one]) measurableSet_Ioo
              rw [← ofReal_integral_eq_lintegral_ofReal hint0
                (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
                  Real.rpow_nonneg (Real.log_nonneg ((one_le_inv₀ hu.1).mpr hu.2.le)) _)]
              simpa only [pow_zero, mul_one, Nat.cast_zero, zero_add, Real.one_rpow,
                one_mul] using congrArg ENNReal.ofReal (integral_Ioo_log_inv_rpow_mul_pow hδ 0)
      refine (mul_le_mul_right hpiece1 _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hgam_pos.le),
        inv_mul_cancel₀ hgam_pos.ne', ENNReal.ofReal_one, one_mul]
    · refine (mul_le_mul_right (lintegral_iUnion_le J _) _).trans ?_
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      rw [tsum_fintype, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmeas_w : Measurable (fun u : ℝ ↦ ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1))) :=
        ENNReal.measurable_ofReal.comp
          ((Real.measurable_log.comp measurable_inv).pow_const (δ - 1))
      have hJ_le : ∫⁻ u in J (k, i),
          ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1) * ‖h ((u : ℂ) * z)‖) ≤
          (∫⁻ u in J (k, i), ENNReal.ofReal ((Real.log u⁻¹) ^ (δ - 1))) * S j k i θ := by
        rw [← lintegral_mul_const _ hmeas_w]
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        have hu_mem := hIoo_sub k i hu
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg
          (Real.log_nonneg ((one_le_inv₀ hu_mem.1).mpr hu_mem.2.le)) _)]
        refine mul_le_mul_right ?_ _
        rw [show (u : ℂ) * z = ((r_dy j * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by
          simp only [z, Complex.ofReal_mul]; ring]
        exact le_iSup₂_of_le (r_dy j * u)
          ⟨mul_le_mul_of_nonneg_left hu.1.le hr0, mul_le_mul_of_nonneg_left hu.2.le hr0⟩ le_rfl
      refine (mul_le_mul_right hJ_le _).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      have hint_sub : IntegrableOn (fun u : ℝ ↦ (Real.log u⁻¹) ^ (δ - 1)) (J (k, i)) volume :=
        ((integrableOn_Ioo_log_inv_rpow_mul_pow hδ 0).mono_set (hIoo_sub k i)).congr_fun
          (fun _ _ ↦ by simp) measurableSet_Ioo
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg (Real.log_nonneg
          ((one_le_inv₀ (hIoo_sub k i hu).1).mpr (hIoo_sub k i hu).2.le)) _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hgam_pos.le)]
      exact ENNReal.ofReal_le_ofReal (hw_bd k i)
  have hS_meas : ∀ j k : ℕ, ∀ i : Fin 4, Measurable (S j k i) := fun j k i ↦ by
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre : S j k i ⁻¹' Set.Ioi c =
        ⋃ u ∈ Set.Icc (r_dy j * u_pt k i.val) (r_dy j * u_pt k (i.val + 1)),
          {θ : ℝ | c < ENNReal.ofReal ‖h ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖} := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, S,
        lt_iSup_iff]
    rw [hpre]
    refine IsOpen.measurableSet (isOpen_biUnion fun u hu ↦ isOpen_lt continuous_const ?_)
    have hr0 : 0 ≤ r_dy j := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
    have hu0 : 0 ≤ u := (mul_nonneg hr0 ((sub_nonneg.mpr (pow_le_one₀ (by positivity)
      (by norm_num))).trans (hu_lo k i))).trans hu.1
    have hu1 : u < 1 := hu.2.trans_lt (by
      have huhi : u_pt k (i.val + 1) ≤ 1 := (hu_hi k i).trans (sub_le_self 1 (by positivity))
      have hr1 : r_dy j < 1 := sub_lt_self 1 (by positivity)
      nlinarith)
    exact ENNReal.continuous_ofReal.comp (continuous_norm.comp (hh.continuousOn.comp_continuous
      (continuous_const.fun_mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.fun_mul continuous_const))) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu1))
  have hX_meas : ∀ j k : ℕ, Measurable (X j k) := fun j k ↦
    Finset.measurable_sum _ fun i _ ↦ hS_meas j k i
  obtain ⟨C_sup, hC_sup_pos, hC_sup⟩ := lintegral_iSup_radial_rpow_le hp
  let CX : ℝ := 4 * 4 ^ p * C_sup
  have hX_int : ∀ j k : ℕ,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (X j k θ) ^ p ≤
        ENNReal.ofReal CX * A (min (j + 1) (k + 3)) := fun j k ↦ by
    have hX_pt : ∀ θ : ℝ,
        (X j k θ) ^ p ≤ ENNReal.ofReal (4 ^ p) * ∑ i : Fin 4, (S j k i θ) ^ p := by
      intro θ
      have hle : X j k θ ≤ 4 * ⨆ i : Fin 4, S j k i θ := by
        calc ∑ i : Fin 4, S j k i θ ≤ ∑ _i : Fin 4, ⨆ m : Fin 4, S j k m θ :=
              Finset.sum_le_sum fun i _ ↦ le_iSup (fun m : Fin 4 ↦ S j k m θ) i
          _ = 4 * ⨆ m : Fin 4, S j k m θ := by simp
      obtain ⟨iso, hiso⟩ := ennreal_rpow_orderIso hp
      have hpow := ENNReal.rpow_le_rpow hle hp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, show (4 : ℝ≥0∞) ^ p = ENNReal.ofReal (4 ^ p) by
        rw [← ENNReal.ofReal_ofNat 4, ENNReal.ofReal_rpow_of_pos (by norm_num)]] at hpow
      refine hpow.trans (mul_le_mul_right ?_ _)
      rw [← hiso, OrderIso.map_iSup]
      exact iSup_le fun i ↦ by
        rw [hiso]
        exact Finset.single_le_sum (f := fun m : Fin 4 ↦ S j k m θ ^ p)
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    have hS_int : ∀ i : Fin 4,
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (S j k i θ) ^ p ≤
          ENNReal.ofReal C_sup * A (min (j + 1) (k + 3)) := fun i ↦ by
      have hr0 : 0 ≤ r_dy j := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
      have hr1 : r_dy j < 1 := sub_lt_self 1 (by positivity)
      have hu0 : 0 ≤ u_pt k i.val := (sub_nonneg.mpr
        (pow_le_one₀ (by positivity) (by norm_num))).trans (hu_lo k i)
      have hu12 : u_pt k i.val ≤ u_pt k (i.val + 1) := by
        linarith [hu_step k i.val, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 4) by positivity]
      have hu_lt1 : u_pt k (i.val + 1) < 1 :=
        lt_of_le_of_lt (hu_hi k i) (sub_lt_self 1 (by positivity))
      have hgap : r_dy j * u_pt k (i.val + 1) - r_dy j * u_pt k i.val ≤
          (1 - r_dy j * u_pt k (i.val + 1)) / 4 := by
        have hstep4 : 4 * (2 : ℝ)⁻¹ ^ (k + 4) = (2 : ℝ)⁻¹ ^ (k + 2) := by
          rw [show k + 4 = (k + 2) + 2 by omega, pow_add]; norm_num; ring
        have h1 : r_dy j * u_pt k (i.val + 1) - r_dy j * u_pt k i.val =
            r_dy j * (2 : ℝ)⁻¹ ^ (k + 4) := by rw [← mul_sub, hu_step k i.val]
        rw [h1]
        have hpos4 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 4) := by positivity
        nlinarith [hu_hi k i, hu0.trans hu12, hpos4]
      have hmid_le : (1 + r_dy j * u_pt k (i.val + 1)) / 2 ≤ r_dy (min (j + 1) (k + 3)) := by
        simp only [r_dy]
        have hr_half : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (j + 1) := by
          have : (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 / 2 := by
            rw [pow_succ', one_div]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
          linarith
        rcases le_total (j + 1) (k + 3) with hjk | hkj
        · rw [min_eq_left hjk,
            show (2 : ℝ)⁻¹ ^ (j + 1 + 1) = (2 : ℝ)⁻¹ ^ (j + 1) / 2 by rw [pow_succ]; ring]
          have hpos2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
          have : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ (j + 1)) * (1 - u_pt k (i.val + 1)) :=
            mul_nonneg (by linarith) (by linarith [hu_hi k i, hpos2])
          linarith
        · rw [min_eq_right hkj,
            show (2 : ℝ)⁻¹ ^ (k + 3 + 1) = ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2)) / 2 by
              rw [show k + 3 + 1 = (k + 2) + 2 by omega, pow_add]; norm_num; ring]
          have : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) ≤
              (1 - (2 : ℝ)⁻¹ ^ (j + 1)) * (1 - u_pt k (i.val + 1)) := by nlinarith [hu_hi k i]
          linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 1) by positivity]
      obtain ⟨iso, hiso⟩ := ennreal_rpow_orderIso hp
      have hSp_eq : ∀ θ : ℝ, (S j k i θ) ^ p =
          ⨆ u ∈ Set.Icc (r_dy j * u_pt k i.val) (r_dy j * u_pt k (i.val + 1)),
            ENNReal.ofReal (‖h ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := fun θ ↦ by
        rw [← hiso]; change iso (⨆ u ∈ Set.Icc _ _, ENNReal.ofReal _) = _
        simp_rw [OrderIso.map_iSup, hiso, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      simp_rw [hSp_eq]
      exact (hC_sup hh (mul_nonneg hr0 hu0) (mul_le_mul_of_nonneg_left hu12 hr0)
        (by nlinarith) hgap).trans (mul_le_mul_right (diskCircleMeanRpow_mono hh hp
          (by nlinarith [mul_nonneg hr0 (hu0.trans hu12)]) hmid_le
          (sub_lt_self 1 (by positivity))) _)
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (X j k θ) ^ p
          ≤ ENNReal.ofReal (4 ^ p) * ∑ i : Fin 4,
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (S j k i θ) ^ p := by
            refine (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hX_pt θ).trans_eq ?_
            rw [lintegral_const_mul' (ENNReal.ofReal (4 ^ p)) _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum _ fun i _ ↦ (hS_meas j k i).pow_const p]
      _ ≤ ENNReal.ofReal (4 ^ p) * ∑ _i : Fin 4,
            (ENNReal.ofReal C_sup * A (min (j + 1) (k + 3))) :=
            mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hS_int i) _
      _ = ENNReal.ofReal CX * A (min (j + 1) (k + 3)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, ← mul_assoc, CX]
            congr 1
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_ofNat]; ring
  let η : ℝ := if p ≤ 1 then 0 else a / 2
  have hη_lt : η < a := by simp only [η]; split_ifs <;> linarith
  have hη0 : 0 ≤ η := by simp only [η]; split_ifs <;> linarith
  obtain ⟨K_s, hK_s_pos, hK_s⟩ :=
    lintegral_dyadic_series_rpow_le (a := a) hp ha hδ hCδ_pos (by positivity : 0 < CX)
  let K₀ : ℝ := 2 ^ p * (M₀ ^ p + 1)
  let K₁ : ℝ := (2 * Real.pi)⁻¹ * 2 ^ p * K_s
  have hK₀ : 0 < K₀ := by positivity
  have hK₁ : 0 < K₁ := by positivity
  have hB_le : ∀ j : ℕ,
      Complex.diskCircleMeanRpow p (r_dy j) (Complex.diskFractionalDeriv (-δ) h) ≤
        ENNReal.ofReal K₀ + ENNReal.ofReal K₁ * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
          ∑ k ∈ Finset.range (j + 1),
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3) := fun j ↦ by
    rw [Complex.diskCircleMeanRpow_def]
    have hpt_all : ∀ θ : ℝ, ENNReal.ofReal (‖Complex.diskFractionalDeriv (-δ) h
          ((r_dy j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
        ENNReal.ofReal K₀ + ENNReal.ofReal (2 ^ p) *
          (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X j k θ) ^ p := fun θ ↦ by
      have h1 := ENNReal.rpow_le_rpow (hpt_D j θ) hp.le
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le] at h1
      refine h1.trans ((ennreal_add_rpow_le hp _ _).trans ?_)
      rw [mul_add, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ← ENNReal.ofReal_mul (by positivity)]
      exact add_le_add_left (ENNReal.ofReal_le_ofReal (by
        simp only [K₀]; nlinarith [Real.rpow_pos_of_pos zero_lt_two p])) _
    calc
      _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (ENNReal.ofReal K₀ + ENNReal.ofReal (2 ^ p) *
              (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X j k θ) ^ p) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt_all θ) _
      _ = ENNReal.ofReal K₀ + ENNReal.ofReal ((2 * Real.pi)⁻¹ * 2 ^ p) *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X j k θ) ^ p := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
            lintegral_const_mul' (ENNReal.ofReal (2 ^ p)) _ ENNReal.ofReal_ne_top, mul_add]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [mul_comm (ENNReal.ofReal K₀), ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
              inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
          · rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
      _ ≤ _ := by
          refine add_le_add_right ?_ _
          refine (mul_le_mul_right (hK_s j A (X j) hA_mono (hX_meas j) (hX_int j)) _).trans_eq ?_
          rw [show ENNReal.ofReal K₁ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 2 ^ p) *
            ENNReal.ofReal K_s from ENNReal.ofReal_mul (by positivity)]
          dsimp only [η]; ring
  rw [besovWeightInt,
    besov_dyadic_sum_lt_top_iff (diskFractionalDeriv_differentiableOn hh _) hp hq ha]
  rw [besovWeightInt, besov_dyadic_sum_lt_top_iff hh hp hq (by linarith)] at hb
  obtain ⟨C_H, _, hC_H⟩ := discrete_hardy_dyadic_le hqp (mul_pos (by linarith : 0 < a - η) hq)
    (mul_pos (by linarith : 0 < δ + η) hp)
  have hterm : ∀ j : ℕ,
      (Complex.diskCircleMeanRpow p (r_dy j) (Complex.diskFractionalDeriv (-δ) h)) ^ (q / p) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q)) ≤
      ENNReal.ofReal (2 ^ (q / p) * K₀ ^ (q / p)) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q)) +
        ENNReal.ofReal (2 ^ (q / p) * K₁ ^ (q / p)) *
          (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((a - η) * q)) *
            (∑ k ∈ Finset.range (j + 1),
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3)) ^ (q / p)) := fun j ↦ by
    have h1 := (ENNReal.rpow_le_rpow (hB_le j) hqp.le).trans (ennreal_add_rpow_le hqp _ _)
    refine (mul_le_mul_left h1 _).trans_eq ?_
    rw [mul_add, add_mul, ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
      ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
      ENNReal.ofReal_rpow_of_nonneg hK₀.le hqp.le,
      ENNReal.ofReal_rpow_of_nonneg hK₁.le hqp.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le, ← Real.rpow_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    have hpow_j : ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p * (q / p))) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q)) =
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((a - η) * q)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show η * p * (q / p) = η * q by field_simp [hp.ne'], inv_pow,
        Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
        show a * q = (a - η) * q + η * q by ring, Real.rpow_add (by positivity)]
      field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) (η * q)).ne']
    refine congrArg₂ (· + ·) (by ring) ?_
    calc _ = ENNReal.ofReal (2 ^ (q / p)) * ENNReal.ofReal (K₁ ^ (q / p)) *
              ((ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p * (q / p))) *
                ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (a * q))) *
                (∑ k ∈ Finset.range (j + 1),
                  ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3)) ^ (q / p)) := by
            ring
        _ = _ := by rw [hpow_j]
  refine (tsum_le_tsum hterm).trans_lt ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hgeom := tsum_two_inv_pow_ge (mul_pos ha hq) 0
    simp only [add_zero, pow_zero, Real.one_rpow, mul_one] at hgeom
    rw [hgeom]; exact ENNReal.ofReal_lt_top
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hC_H (fun k ↦ A (k + 3))).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
    have hexp_eq : (a - η) * q + (δ + η) * p * (q / p) = (a + δ) * q := by
      have : (δ + η) * p * (q / p) = (δ + η) * q := by field_simp [hp.ne']
      linarith
    simp_rw [hexp_eq]
    have hshift : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((a + δ) * q)) * A (k + 3) ^ (q / p) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (3 * ((a + δ) * q))) *
          ∑' m : ℕ, A m ^ (q / p) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ ((a + δ) * q)) := by
      rw [← ENNReal.tsum_mul_left]
      calc
        _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (3 * ((a + δ) * q))) *
              (A (k + 3) ^ (q / p) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 3)) ^ ((a + δ) * q))) :=
            tsum_congr fun k ↦ by
              rw [mul_comm (A (k + 3) ^ (q / p)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
              have h3 : (2 : ℝ) ^ (3 * ((a + δ) * q)) * ((2 : ℝ)⁻¹ ^ 3) ^ ((a + δ) * q) = 1 := by
                rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) 3,
                  ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
              linear_combination (((2 : ℝ)⁻¹ ^ k) ^ ((a + δ) * q)) * h3.symm
        _ ≤ _ := by
            conv_rhs => rw [← ennreal_sum_add_tsum_nat_add _ 3]
            exact le_add_self
    exact hshift.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)

/-! ### 3. Main Theorem: Fractional vs. Iterated-Derivative Besov Equivalence -/

private lemma besovWeightInt_shift_up_nat {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (k : ℕ)
    (hb : besovWeightInt g p q a < ⊤) :
    besovWeightInt (Complex.diskFractionalDeriv (k : ℝ) g) p q (a + (k : ℝ)) < ⊤ := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero,
      besovWeightInt_congr_ball fun _ hz ↦ diskFractionalDeriv_zero hg hz]
    exact hb
  | succ k ih =>
    rw [show Complex.diskFractionalDeriv ((k + 1 : ℕ) : ℝ) g =
        Complex.diskFractionalDeriv 1 (Complex.diskFractionalDeriv (k : ℝ) g) from
          funext fun z ↦ by rw [diskFractionalDeriv_comp hg 1 (k : ℝ) z, Nat.cast_add,
            Nat.cast_one, add_comm],
      Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact besovWeightInt_shift_up_one (diskFractionalDeriv_differentiableOn hg _) hp hq
      (by positivity) ih

private lemma besovWeightInt_fractional_equiv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {α p q β₁ β₂ : ℝ} (hp : 0 < p) (hq : 0 < q) (hβ₁ : α < β₁) (hβ₂ : α < β₂) :
    besovWeightInt (Complex.diskFractionalDeriv β₁ f) p q (β₁ - α) < ⊤ ↔
      besovWeightInt (Complex.diskFractionalDeriv β₂ f) p q (β₂ - α) < ⊤ := by
  suffices hdir : ∀ γ₁ γ₂ : ℝ, α < γ₁ → α < γ₂ →
      besovWeightInt (Complex.diskFractionalDeriv γ₁ f) p q (γ₁ - α) < ⊤ →
      besovWeightInt (Complex.diskFractionalDeriv γ₂ f) p q (γ₂ - α) < ⊤ from
    ⟨hdir β₁ β₂ hβ₁ hβ₂, hdir β₂ β₁ hβ₂ hβ₁⟩
  intro γ₁ γ₂ hγ₁ hγ₂ hb
  obtain ⟨k, hk⟩ := exists_nat_gt (γ₂ - γ₁)
  have hup := besovWeightInt_shift_up_nat (diskFractionalDeriv_differentiableOn hf γ₁) hp hq
    (sub_pos.mpr hγ₁) k hb
  rw [show Complex.diskFractionalDeriv (k : ℝ) (Complex.diskFractionalDeriv γ₁ f) =
      Complex.diskFractionalDeriv ((k : ℝ) + γ₁) f from
        funext fun z ↦ diskFractionalDeriv_comp hf (k : ℝ) γ₁ z] at hup
  let δ : ℝ := (k : ℝ) + γ₁ - γ₂
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hdown := besovWeightInt_shift_down (diskFractionalDeriv_differentiableOn hf ((k : ℝ) + γ₁))
    hp hq (sub_pos.mpr hγ₂) hδ (by
      rwa [show γ₂ - α + δ = γ₁ - α + (k : ℝ) by dsimp only [δ]; ring])
  rwa [show Complex.diskFractionalDeriv (-δ) (Complex.diskFractionalDeriv ((k : ℝ) + γ₁) f) =
      Complex.diskFractionalDeriv γ₂ f from funext fun z ↦ by
        rw [diskFractionalDeriv_comp hf (-δ) ((k : ℝ) + γ₁) z]; congr 1; dsimp only [δ]; ring]
    at hdown

private lemma besovWeightInt_of_deriv {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hbd : besovWeightInt (deriv g) p q a < ⊤) :
    besovWeightInt g p q a < ⊤ := by
  have hneg1 := besovWeightInt_shift_down (hg.deriv isOpen_ball) hp hq ha one_pos
    ((besovWeightInt_mono_a hq (by linarith)).trans_lt hbd)
  have hzg : besovWeightInt (fun z ↦ z * Complex.diskFractionalDeriv (-1) (deriv g) z) p q a < ⊤ :=
    (besovWeightInt_le_of_norm_le hp hq fun z hz ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans_lt hneg1
  rw [besovWeightInt_congr_ball fun _ hz ↦ eq_add_mul_diskFractionalDeriv_neg_one_deriv hg hz]
  exact besovWeightInt_add_lt_top (differentiableOn_const (g 0))
    (differentiableOn_id.fun_mul (diskFractionalDeriv_differentiableOn (hg.deriv isOpen_ball) (-1)))
    hp hq ha (besovWeightInt_const_lt_top (g 0) hp hq ha) hzg

/-- **Equivalence of analytic Besov norms**: for `f` holomorphic on the open unit disc,
`0 ≤ α`, `0 < p`, `0 < q`, and any `m : ℕ` with `α < m`, the fractional-derivative Besov
functional `Complex.analyticBesovNormRpow f α p q` is finite if and only if the
iterated-derivative Besov functional `besovIteratedDerivNormRpow f m α p q` is finite. -/
theorem analyticBesovNormRpow_lt_top_iff_besovIteratedDerivNormRpow_lt_top
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {α p q : ℝ} (_hα : 0 ≤ α) (hp : 0 < p) (hq : 0 < q)
    {m : ℕ} (hm : α < (m : ℝ)) :
    Complex.analyticBesovNormRpow f α p q < ⊤ ↔
      besovIteratedDerivNormRpow f m α p q < ⊤ := by
  have hma : 0 < (m : ℝ) - α := sub_pos.mpr hm
  have hfrac_eq : Complex.analyticBesovNormRpow f α p q =
      besovWeightInt (Complex.diskFractionalDeriv (1 + α) f) p q ((1 + α) - α) := by
    simp only [Complex.analyticBesovNormRpow_def, besovWeightInt, add_sub_cancel_right, one_mul]
  rw [hfrac_eq, show besovIteratedDerivNormRpow f m α p q =
      besovWeightInt (iteratedDeriv m f) p q ((m : ℝ) - α) from rfl,
    besovWeightInt_fractional_equiv hf hp hq (by linarith) hm]
  constructor
  · intro hDm
    obtain ⟨b, hb_eq⟩ := exists_pow_mul_iteratedDeriv_eq_sum m
    have hDk_lt : ∀ k ∈ Finset.range (m + 1),
        besovWeightInt (fun z ↦ b k * Complex.diskFractionalDeriv (k : ℝ) f z) p q
          ((m : ℝ) - α) < ⊤ := fun k hk ↦ by
      refine besovWeightInt_const_mul_lt_top (b k) hp hq ?_
      rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).eq_or_lt with rfl | hlt
      · exact hDm
      · let δ : ℝ := (m : ℝ) - (k : ℝ)
        have hδ : 0 < δ := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        have hdown := besovWeightInt_shift_down (diskFractionalDeriv_differentiableOn hf (m : ℝ))
          hp hq hma hδ ((besovWeightInt_mono_a hq (by linarith)).trans_lt hDm)
        rwa [show Complex.diskFractionalDeriv (-δ) (Complex.diskFractionalDeriv (m : ℝ) f) =
            Complex.diskFractionalDeriv (k : ℝ) f from funext fun z ↦ by
              rw [diskFractionalDeriv_comp hf (-δ) (m : ℝ) z]; congr 1; dsimp only [δ]; ring]
          at hdown
    have hzm_lt : besovWeightInt (fun z ↦ z ^ m * iteratedDeriv m f z) p q ((m : ℝ) - α) < ⊤ := by
      rw [besovWeightInt_congr_ball fun z hz ↦ hb_eq hf z hz]
      exact besovWeightInt_finset_sum_lt_top (Finset.range (m + 1))
        (fun k _ ↦ (differentiableOn_const _).fun_mul (diskFractionalDeriv_differentiableOn hf _))
        hp hq hma hDk_lt
    rw [besovWeightInt, besov_dyadic_sum_lt_top_iff (differentiableOn_iteratedDeriv hf m) hp hq hma]
    rw [besovWeightInt, besov_dyadic_sum_lt_top_iff
      (differentiableOn_pow_mul_iteratedDeriv hf m) hp hq hma] at hzm_lt
    have hqp : 0 < q / p := div_pos hq hp
    have hterm : ∀ j : ℕ,
        (Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1)) (iteratedDeriv m f)) ^ (q / p) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (((m : ℝ) - α) * q)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ m) ^ q) *
          ((Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (j + 1))
              (fun z ↦ z ^ m * iteratedDeriv m f z)) ^ (q / p) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (((m : ℝ) - α) * q))) := fun j ↦ by
      let rj : ℝ := 1 - (2 : ℝ)⁻¹ ^ (j + 1)
      have hrj : 1 / 2 ≤ rj := by
        simp only [rj]
        have : (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 / 2 := by
          rw [pow_succ', one_div]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
        linarith
      have hmean : Complex.diskCircleMeanRpow p rj (iteratedDeriv m f) ≤
          ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            Complex.diskCircleMeanRpow p rj (fun z ↦ z ^ m * iteratedDeriv m f z) := by
        rw [Complex.diskCircleMeanRpow_def, Complex.diskCircleMeanRpow_def, ← mul_assoc,
          mul_comm (ENNReal.ofReal (((2 : ℝ) ^ m) ^ p)), mul_assoc,
          ← lintegral_const_mul' (ENNReal.ofReal (((2 : ℝ) ^ m) ^ p)) _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_) _
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ rj), Complex.norm_exp_ofReal_mul_I, mul_one,
          ← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _)
          (by rw [← mul_pow]; exact one_le_pow₀ (by linarith))
      have hpow := ENNReal.rpow_le_rpow hmean hqp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le,
        ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hp.ne'] at hpow
      exact (mul_le_mul_left hpow _).trans_eq (mul_assoc _ _ _)
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hzm_lt
  · intro hIm
    have hIk_lt : ∀ d : ℕ, d ≤ m →
        besovWeightInt (iteratedDeriv (m - d) f) p q ((m : ℝ) - α) < ⊤ := fun d ↦ by
      induction d with
      | zero => intro _; simpa only [Nat.sub_zero] using hIm
      | succ d ih =>
        intro hd
        refine besovWeightInt_of_deriv
          (differentiableOn_iteratedDeriv hf (m - (d + 1))) hp hq hma ?_
        rw [← iteratedDeriv_succ, show m - (d + 1) + 1 = m - d by omega]
        exact ih (Nat.le_of_succ_le hd)
    obtain ⟨a, ha_eq⟩ := exists_diskFractionalDeriv_nat_eq_sum m
    rw [besovWeightInt_congr_ball fun z hz ↦ ha_eq hf z hz]
    refine besovWeightInt_finset_sum_lt_top (Finset.range (m + 1))
      (fun k _ ↦ (differentiableOn_const _).fun_mul (differentiableOn_pow_mul_iteratedDeriv hf k))
      hp hq hma fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine besovWeightInt_const_mul_lt_top (a k) hp hq
      ((besovWeightInt_le_of_norm_le (g₂ := iteratedDeriv k f) hp hq fun z hz ↦ ?_).trans_lt ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
    · have hk_eq : m - (m - k) = k := Nat.sub_sub_self hkm
      rw [← hk_eq]
      exact hIk_lt (m - k) (Nat.sub_le m k)

end PaperLib.Analysis.InnerFunctionRegularity
