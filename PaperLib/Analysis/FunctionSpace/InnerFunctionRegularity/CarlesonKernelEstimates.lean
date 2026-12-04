module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Estimates for Carleson Kernel Besov Bounds

This module collects the standalone `ℝ≥0∞`, discrete Schur test, dyadic radial decomposition, and
Cauchy-type kernel angular integral estimates used in
`PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.CarlesonKernelBesov`.

## Main results

* `discrete_exp_schur_le`: discrete Schur test on `ℕ` for exponential kernels
  `2 ^ (-ε * |l - k|)` in `ℓ^a` for every `a > 0`.
* `norm_one_sub_mul_exp_ge`: quantitative lower bound
  `((1 - ‖a‖) + (1 - r) + |t|) / (4π) ≤ ‖1 - ‖a‖ r e^{it}‖` for `|t| ≤ π`.
* `single_point_angular_lintegral_le`: angular integral bound for `‖1 - ā r e^{iθ}‖ ^ (-s)` when
  `s > 1`.
* `radial_schur_fin_lt_top`: finiteness of dyadically controlled radial Besov integrals from the
  discrete Schur test.

## References

* P. Ahern and W. Cohn, *A geometric characterization of $N^+$ domains*, Proc. Amer. Math. Soc.
  88 (1983), 454–458.
* D. Girela and J. Á. Peláez, *On the membership in Bergman spaces of the derivative of a Blaschke
  product with zeros in a Stolz domain*, Canad. Math. Bull. 49 (2006), 381–388.
* A. Nicolau and A. Soler i Gibert, *A characterization of inner functions in Besov spaces*,
  Adv. Math. 387 (2021), 107838.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory Metric Filter

namespace PaperLib.Analysis.InnerFunctionRegularity

/-! ### 1. `ℝ≥0∞`, `L^p`, and Discrete Schur Helpers -/

section ENNRealHelpers

/-- Elementary quasi-subadditivity `(x + y) ^ a ≤ 2 ^ a * (x ^ a + y ^ a)` in `ℝ≥0∞`. -/
theorem ennreal_rpow_add_le_two_rpow {a : ℝ} (ha : 0 < a) (x y : ℝ≥0∞) :
    (x + y) ^ a ≤ (2 : ℝ≥0∞) ^ a * (x ^ a + y ^ a) := by
  have hmax : x + y ≤ 2 * max x y := by
    rw [two_mul]; exact add_le_add (le_max_left x y) (le_max_right x y)
  refine (ENNReal.rpow_le_rpow hmax ha.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le]; gcongr
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

/-- Finite-sum quasi-subadditivity `(∑_{m : Fin M} f m) ^ a ≤ M ^ a * ∑_m (f m) ^ a` in `ℝ≥0∞`. -/
theorem ennreal_finset_sum_rpow_le {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 < a)
    (f : Fin M → ℝ≥0∞) :
    (∑ m : Fin M, f m) ^ a ≤ (M : ℝ≥0∞) ^ a * ∑ m : Fin M, (f m) ^ a := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hsum : ∑ m : Fin M, f m ≤ (M : ℝ≥0∞) * f m₀ :=
    (Finset.sum_le_sum fun m _ ↦ hm₀ m (by simp)).trans_eq (by simp)
  refine (ENNReal.rpow_le_rpow hsum ha.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le]; gcongr
  exact Finset.single_le_sum (f := fun m ↦ (f m) ^ a) (fun _ _ ↦ zero_le) (Finset.mem_univ m₀)

private lemma ennreal_add_rpow_le_of_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (x y : ℝ≥0∞) :
    (x + y) ^ a ≤ x ^ a + y ^ a := by
  by_cases hx : x = ⊤
  · subst hx; simp [ENNReal.top_rpow_of_pos ha0]
  by_cases hy : y = ⊤
  · subst hy; simp [ENNReal.top_rpow_of_pos ha0]
  by_cases hx0 : x = 0
  · subst hx0; simp [ENNReal.zero_rpow_of_pos ha0]
  by_cases hy0 : y = 0
  · subst hy0; simp [ENNReal.zero_rpow_of_pos ha0]
  lift x to NNReal using hx; lift y to NNReal using hy
  have hxp : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h ↦ hx0 (by simp [h]))
  have hyp : 0 < (y : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h ↦ hy0 (by simp [h]))
  rw [← ENNReal.coe_add, ← ENNReal.coe_rpow_of_nonneg _ ha0.le,
    ← ENNReal.coe_rpow_of_nonneg _ ha0.le, ← ENNReal.coe_rpow_of_nonneg _ ha0.le,
    ← ENNReal.coe_add, ENNReal.coe_le_coe]
  have hxy : 0 < (x : ℝ) + (y : ℝ) := add_pos hxp hyp
  have hx1 : (x : ℝ) / ((x : ℝ) + (y : ℝ)) ≤ ((x : ℝ) / ((x : ℝ) + (y : ℝ))) ^ a := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hxp hxy)
      ((div_le_one hxy).mpr (by linarith)) ha1
  have hy1 : (y : ℝ) / ((x : ℝ) + (y : ℝ)) ≤ ((y : ℝ) / ((x : ℝ) + (y : ℝ))) ^ a := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hyp hxy)
      ((div_le_one hxy).mpr (by linarith)) ha1
  have h1 : (1 : ℝ) ≤ ((x : ℝ) ^ a + (y : ℝ) ^ a) / ((x : ℝ) + (y : ℝ)) ^ a := by
    rw [← div_self hxy.ne', add_div]
    exact (add_le_add hx1 hy1).trans_eq (by
      rw [Real.div_rpow hxp.le hxy.le, Real.div_rpow hyp.le hxy.le, add_div])
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hxy a), one_mul] at h1
  exact_mod_cast h1

/-- Countable subadditivity `(∑' i, f i) ^ a ≤ ∑' i, (f i) ^ a` in `ℝ≥0∞` for `0 < a ≤ 1`. -/
theorem ennreal_tsum_rpow_le_of_le_one {ι : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (f : ι → ℝ≥0∞) : (∑' i : ι, f i) ^ a ≤ ∑' i : ι, (f i) ^ a := by
  classical
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, f i) ^ a ≤ ∑ i ∈ s, (f i) ^ a := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos ha0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ennreal_add_rpow_le_of_le_one ha0 ha1 _ _).trans (by gcongr)
  have hle : ∑' i : ι, f i ≤ (∑' i : ι, (f i) ^ a) ^ (1 / a) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h1 := ENNReal.rpow_le_rpow ((hfin s).trans (sum_le_tsum s)) (by positivity : 0 ≤ 1 / a)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel ha0.ne', ENNReal.rpow_one] at h1
  have h2 := ENNReal.rpow_le_rpow hle ha0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel ha0.ne', ENNReal.rpow_one] at h2

private lemma ennreal_iSup_rpow {ι : Type*} {a : ℝ} (ha : 0 < a) (f : ι → ℝ≥0∞) :
    (⨆ i, f i) ^ a = ⨆ i, (f i) ^ a := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup f i) ha.le)
  have hle : ⨆ i, f i ≤ (⨆ i, (f i) ^ a) ^ (1 / a) := iSup_le fun i ↦ by
    have h1 := ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (f j) ^ a) i) (by positivity : 0 ≤ 1 / a)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one] at h1
  have h2 := ENNReal.rpow_le_rpow hle ha.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel ha.ne', ENNReal.rpow_one] at h2

/-- Countable `tsum` of measurable `ℝ≥0∞`-valued functions is measurable. -/
theorem measurable_tsum_ennreal {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : Measurable fun x ↦ ∑' i : ι, f i x := by
  rw [show (fun x ↦ ∑' i : ι, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x by
    ext x; exact tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

/-- Countable Minkowski inequality in `L^p` (`1 ≤ p`) for `ℝ≥0∞`-valued measurable functions. -/
theorem ennreal_lintegral_tsum_Lp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {F : ℕ → α → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) :
    (∫⁻ x, (∑' k : ℕ, F k x) ^ p ∂μ) ^ (1 / p) ≤
      ∑' k : ℕ, (∫⁻ x, (F k x) ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : ∀ N : ℕ, (∫⁻ x, (∑ k ∈ Finset.range N, F k x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ k ∈ Finset.range N, (∫⁻ x, (F k x) ^ p ∂μ) ^ (1 / p) := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0,
        lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), le_rfl]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ENNReal.lintegral_Lp_add_le (Finset.measurable_sum _ fun k _ ↦ hF k).aemeasurable
        (hF N).aemeasurable hp).trans (by gcongr)
  have hmain : ∫⁻ x, (∑' k : ℕ, F k x) ^ p ∂μ ≤
      (∑' k : ℕ, (∫⁻ x, (F k x) ^ p ∂μ) ^ (1 / p)) ^ p := by
    rw [show (fun x ↦ (∑' k : ℕ, F k x) ^ p) =
        fun x ↦ ⨆ N : ℕ, (∑ k ∈ Finset.range N, F k x) ^ p by
      ext x; rw [ENNReal.tsum_eq_iSup_nat, ennreal_iSup_rpow hp0], lintegral_iSup]
    · refine iSup_le fun N ↦ ?_
      have h1 := ENNReal.rpow_le_rpow ((hfin N).trans (sum_le_tsum _)) hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
    · exact fun N ↦ (Finset.measurable_sum _ fun k _ ↦ hF k).pow_const p
    · exact fun m n hmn x ↦
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le
  have h2 := ENNReal.rpow_le_rpow hmain (by positivity : 0 ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2

/-- `L^p` interpolation between `L^∞` and `L^1` (`1 ≤ p`) for set Lebesgue integrals in `ℝ≥0∞`. -/
theorem ennreal_setLIntegral_rpow_le_Linf_mul_L1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {p : ℝ} (hp : 1 ≤ p)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {f : α → ℝ≥0∞} (hf : ∀ x ∈ s, f x ≤ M) :
    ∫⁻ x in s, (f x) ^ p ∂μ ≤ M ^ (p - 1) * ∫⁻ x in s, f x ∂μ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) hM)]
  refine setLIntegral_mono' hs fun x hx ↦ ?_
  have hsplit : (f x) ^ p = (f x) ^ (p - 1) * f x := by
    by_cases h0 : f x = 0
    · rw [h0, mul_zero, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
    · rw [show (f x) ^ p = (f x) ^ ((p - 1) + 1) by ring_nf,
        ENNReal.rpow_add _ _ h0 (ne_top_of_le_ne_top hM (hf x hx)), ENNReal.rpow_one]
  rw [hsplit]; gcongr; exact hf x hx

private def natDist (l k : ℕ) : ℕ := (l - k) + (k - l)

private lemma ennreal_tsum_geom_dist_le {r : ℝ} (hr0 : 0 ≤ r) (l : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (r ^ natDist l k) ≤ 2 * (1 - ENNReal.ofReal r)⁻¹ := by
  have hgeom : ∑' d : ℕ, ENNReal.ofReal (r ^ d) = (1 - ENNReal.ofReal r)⁻¹ := by
    simp_rw [ENNReal.ofReal_pow hr0]; exact ENNReal.tsum_geometric _
  have hsplit : ∀ k : ℕ, ENNReal.ofReal (r ^ natDist l k) ≤
      (if k ≤ l then ENNReal.ofReal (r ^ (l - k)) else 0) +
      (if l ≤ k then ENNReal.ofReal (r ^ (k - l)) else 0) := fun k ↦ by
    rcases le_total k l with hkl | hlk
    · rw [show natDist l k = l - k by simp [natDist]; omega, ite_eq_left hkl]; exact le_self_add
    · rw [show natDist l k = k - l by simp [natDist]; omega, ite_eq_left hlk]; exact le_add_self
  rw [← hgeom, two_mul]
  refine (tsum_le_tsum hsplit).trans ?_
  rw [tsum_add]
  refine add_le_add ?_ ?_
  · rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun k hk ↦
      ite_eq_right (by simpa [Nat.lt_succ_iff] using hk))]
    have h1 : ∑ k ∈ Finset.range (l + 1), (if k ≤ l then ENNReal.ofReal (r ^ (l - k)) else 0) =
        ∑ d ∈ Finset.range (l + 1), ENNReal.ofReal (r ^ d) :=
      (Finset.sum_congr rfl fun k hk ↦
        ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
      (Finset.sum_nbij' (fun k ↦ l - k) (fun d ↦ l - d)
        (fun k hk ↦ by simp only [Finset.mem_range] at hk ⊢; omega)
        (fun d hd ↦ by simp only [Finset.mem_range] at hd ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega)
        (fun d hd ↦ by simp only [Finset.mem_range] at hd; omega) (fun _ _ ↦ rfl))
    rw [h1]; exact sum_le_tsum _
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun k : ℕ ↦ k - l) ↑(s.filter (fun k ↦ l ≤ k)) := by
      intro k₁ hk₁ k₂ hk₂ h; dsimp only at h
      have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega
    rw [← Finset.sum_image (f := fun d ↦ ENNReal.ofReal (r ^ d)) hinj]; exact sum_le_tsum _

private lemma two_rpow_neg_mul_abs_sub (ε : ℝ) (l k : ℕ) :
    (2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|) = ((2 : ℝ) ^ (-ε)) ^ natDist l k := by
  have habs : |(l : ℝ) - (k : ℝ)| = (natDist l k : ℝ) := by
    rcases le_total l k with hlk | hkl
    · rw [show natDist l k = k - l by simp [natDist]; omega,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlk)), neg_sub, Nat.cast_sub hlk]
    · rw [show natDist l k = l - k by simp [natDist]; omega,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkl)), Nat.cast_sub hkl]
  rw [habs, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Discrete Schur test on `ℕ` for exponential off-diagonal decay `2 ^ (-ε * |l - k|)` in `ℓ^a`
for all `a > 0`. -/
theorem discrete_exp_schur_le {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (x : ℕ → ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∑' l : ℕ,
        (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * x k) ^ a ≤
        C * ∑' k : ℕ, (x k) ^ a := by
  set w : ℕ → ℕ → ℝ≥0∞ := fun l k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|))
  have hr_pos : 0 < (2 : ℝ) ^ (-ε) := Real.rpow_pos_of_pos zero_lt_two (-ε)
  have hr_lt1 : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have hW_ne : (2 : ℝ≥0∞) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hr_lt1)).ne')
  have hrow : ∀ l : ℕ, ∑' k : ℕ, w l k ≤ 2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹ := fun l ↦ by
    simp_rw [w, two_rpow_neg_mul_abs_sub]; exact ennreal_tsum_geom_dist_le hr_pos.le l
  have hcol : ∀ k : ℕ, ∑' l : ℕ, w l k ≤ 2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹ := fun k ↦ by
    simp_rw [show ∀ l, w l k = w k l from fun l ↦ by simp only [w, abs_sub_comm]]; exact hrow k
  rcases le_or_gt a 1 with ha1 | ha1
  · set r' : ℝ := (2 : ℝ) ^ (-(ε * a))
    have hr'_lt1 : r' < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hε ha))
    refine ⟨2 * (1 - ENNReal.ofReal r')⁻¹,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr
        (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hr'_lt1)).ne'), ?_⟩
    calc ∑' l : ℕ, (∑' k : ℕ, w l k * x k) ^ a
        ≤ ∑' l : ℕ, ∑' k : ℕ, (w l k) ^ a * (x k) ^ a := tsum_le_tsum fun l ↦
          (ennreal_tsum_rpow_le_of_le_one ha ha1 _).trans_eq
            (tsum_congr fun k ↦ ENNReal.mul_rpow_of_nonneg _ _ ha.le)
      _ = ∑' k : ℕ, (∑' l : ℕ, (w l k) ^ a) * (x k) ^ a := by
          rw [tsum_comm]; exact tsum_congr fun k ↦ ENNReal.tsum_mul_right
      _ ≤ ∑' k : ℕ, (2 * (1 - ENNReal.ofReal r')⁻¹) * (x k) ^ a := by
          refine tsum_le_tsum fun k ↦ ?_; gcongr
          simp_rw [show ∀ l, (w l k) ^ a = ENNReal.ofReal (r' ^ natDist k l) from fun l ↦ by
            simp only [w]
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) ha.le,
              ← Real.rpow_mul zero_le_two, show -ε * |(l : ℝ) - (k : ℝ)| * a =
                -(ε * a) * |(k : ℝ) - (l : ℝ)| by rw [abs_sub_comm]; ring,
              two_rpow_neg_mul_abs_sub]]
          exact ennreal_tsum_geom_dist_le (Real.rpow_nonneg zero_le_two _) k
      _ = _ := ENNReal.tsum_mul_left
  · set W : ℝ≥0∞ := 2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹
    set b : ℝ := a / (a - 1)
    have ha_sub : 0 < a - 1 := sub_pos.mpr ha1
    have hb : 1 < b := (one_lt_div ha_sub).mpr (by linarith)
    have hconj : a.HolderConjugate b := Real.holderConjugate_iff.mpr
      ⟨ha1, by dsimp only [b]; field_simp [ha.ne', ha_sub.ne']; ring⟩
    refine ⟨W ^ a, ENNReal.rpow_ne_top_of_nonneg ha.le hW_ne, ?_⟩
    have hstep : ∀ l : ℕ,
        (∑' k : ℕ, w l k * x k) ^ a ≤ W ^ (a / b) * ∑' k : ℕ, w l k * (x k) ^ a := fun l ↦ by
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hconj
        (f := fun k : ℕ ↦ (w l k) ^ (1 / a) * x k) (g := fun k : ℕ ↦ (w l k) ^ (1 / b))
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
      simp only [lintegral_count, Pi.mul_apply] at hhold
      have hprod : ∀ k : ℕ, ((w l k) ^ (1 / a) * x k) * (w l k) ^ (1 / b) = w l k * x k :=
        fun k ↦ by
          rw [mul_right_comm]; congr 1
          by_cases h0 : w l k = 0
          · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr ha), zero_mul]
          · rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top, one_div, one_div,
              hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hf_p : ∀ k : ℕ, ((w l k) ^ (1 / a) * x k) ^ a = w l k * (x k) ^ a := fun k ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel ha.ne', ENNReal.rpow_one]
      have hg_p : ∀ k : ℕ, ((w l k) ^ (1 / b)) ^ b = w l k := fun k ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hb).ne', ENNReal.rpow_one]
      simp_rw [hprod, hf_p, hg_p] at hhold
      refine (ENNReal.rpow_le_rpow hhold ha.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul, one_div_mul_cancel ha.ne',
        ENNReal.rpow_one, ← ENNReal.rpow_mul, one_div_mul_eq_div, mul_comm]
      gcongr; exact hrow l
    have hW_pow : W ^ (a / b) * W = W ^ a := by
      have hW0 : W ≠ 0 :=
        mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.mpr (ENNReal.sub_ne_top (by norm_num)))
      calc W ^ (a / b) * W = W ^ (a / b) * W ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = W ^ (a / b + 1) := (ENNReal.rpow_add _ _ hW0 hW_ne).symm
        _ = W ^ a := by congr 1; dsimp only [b]; field_simp [ha.ne', ha_sub.ne']; ring
    calc ∑' l : ℕ, (∑' k : ℕ, w l k * x k) ^ a
        ≤ ∑' l : ℕ, W ^ (a / b) * ∑' k : ℕ, w l k * (x k) ^ a := tsum_le_tsum hstep
      _ = W ^ (a / b) * ∑' k : ℕ, (∑' l : ℕ, w l k) * (x k) ^ a := by
          rw [ENNReal.tsum_mul_left, tsum_comm]
          congr 1; exact tsum_congr fun k ↦ ENNReal.tsum_mul_right
      _ ≤ W ^ (a / b) * ∑' k : ℕ, W * (x k) ^ a := by gcongr with k; exact hcol k
      _ = W ^ a * ∑' k : ℕ, (x k) ^ a := by rw [ENNReal.tsum_mul_left, ← mul_assoc, hW_pow]

end ENNRealHelpers

/-! ### 2. Kernel Lower Bound and Single-Point Angular Integral -/

section KernelEstimates

/-- Trigonometric identity `‖1 - ρ e^{it}‖ ^ 2 = (1 - ρ) ^ 2 + 4 ρ sin(t / 2) ^ 2`. -/
theorem norm_one_sub_mul_exp_sq (ρ t : ℝ) :
    ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 =
      (1 - ρ) ^ 2 + 4 * ρ * (Real.sin (t / 2)) ^ 2 := by
  have hcos : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hsc := Real.sin_sq_add_cos_sq t
  have h1 : (1 - ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 =
      (1 - ρ) ^ 2 + 2 * ρ * (1 - Real.cos t) := by
    calc (1 - ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2
        = 1 - 2 * ρ * Real.cos t + ρ ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = 1 - 2 * ρ * Real.cos t + ρ ^ 2 * 1 := by rw [hsc]
      _ = (1 - ρ) ^ 2 + 2 * ρ * (1 - Real.cos t) := by ring
  have h2 : (1 - (ρ * Real.cos t - 0 * Real.sin t)) * (1 - (ρ * Real.cos t - 0 * Real.sin t)) +
      (0 - (ρ * Real.sin t + 0 * Real.cos t)) * (0 - (ρ * Real.sin t + 0 * Real.cos t)) =
      (1 - ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 := by ring
  rw [h2, h1, hcos]; ring

/-- Nonvanishing of `1 - ā r e^{iθ}` for `a ∈ 𝔻` and `0 ≤ r < 1`. -/
theorem norm_one_sub_star_mul_ray_pos {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < ‖(1 : ℂ) - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  simp only [norm_one, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one] at h
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  nlinarith [norm_nonneg a]

/-- Quantitative lower bound `((1 - ‖a‖) + (1 - r) + |t|) / (4π) ≤ ‖1 - ‖a‖ r e^{it}‖` for
`a ∈ 𝔻`, `0 < r < 1`, and `|t| ≤ π`. -/
theorem norm_one_sub_mul_exp_ge {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ((1 - ‖a‖) + (1 - r) + |t|) / (4 * Real.pi) ≤
      ‖(1 : ℂ) - ((‖a‖ * r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
  set ρ : ℝ := ‖a‖ * r
  set d : ℝ := (1 - ‖a‖) + (1 - r)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hρ0 : 0 ≤ ρ := mul_nonneg (norm_nonneg a) hr0.le
  have hd_pos : 0 < d := by linarith
  have hd_le2 : d ≤ 2 := by linarith [norm_nonneg a]
  have h1ρ : d / 2 ≤ 1 - ρ := by dsimp only [ρ, d]; nlinarith [norm_nonneg a]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  rcases lt_or_ge ρ (1 / 4) with hρ | hρ
  · have hnorm_ge : 1 - ρ ≤ ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h; exact h
    have hnum : (d + |t|) / (4 * Real.pi) ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have hsin : |t| / Real.pi ≤ |Real.sin (t / 2)| := by
      have hj := Real.mul_le_sin (by positivity : 0 ≤ |t| / 2) (by linarith : |t| / 2 ≤ Real.pi / 2)
      have habs : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [abs_of_nonneg ht0]))]
        · have hsn : Real.sin (t / 2) ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(t / 2)) (by linarith)
              (by linarith [abs_of_nonpos ht0])
            rw [Real.sin_neg] at this; linarith
          rw [abs_of_nonpos ht0, neg_div, Real.sin_neg, abs_of_nonpos hsn]
      rw [← habs]; exact (show |t| / Real.pi = 2 / Real.pi * (|t| / 2) by ring).trans_le hj
    have hsq_lhs : ((d + |t|) / (4 * Real.pi)) ^ 2 ≤
        ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 := by
      rw [norm_one_sub_mul_exp_sq]
      have h1 : (d / 2) ^ 2 ≤ (1 - ρ) ^ 2 := by nlinarith
      have h2 : (|t| / Real.pi) ^ 2 ≤ (Real.sin (t / 2)) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2))]; exact pow_le_pow_left₀ (by positivity) hsin 2
      have h3 : 4 * ρ * (|t| / Real.pi) ^ 2 ≤ 4 * ρ * (Real.sin (t / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (|t| / Real.pi) ^ 2 ≤ 4 * ρ * (|t| / Real.pi) ^ 2 := by
        nlinarith [sq_nonneg (|t| / Real.pi)]
      have h5 : ((d + |t|) / (4 * Real.pi)) ^ 2 ≤
          d ^ 2 / (8 * Real.pi ^ 2) + |t| ^ 2 / (8 * Real.pi ^ 2) := by
        have : (d + |t|) ^ 2 ≤ 2 * (d ^ 2 + |t| ^ 2) := by nlinarith [sq_nonneg (d - |t|)]
        rw [div_pow, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos Real.pi_pos]
      have h6 : d ^ 2 / (8 * Real.pi ^ 2) ≤ (d / 2) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 4 ≤ Real.pi ^ 2 := by nlinarith
        nlinarith [sq_nonneg d]
      have h7 : |t| ^ 2 / (8 * Real.pi ^ 2) ≤ (|t| / Real.pi) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos Real.pi_pos)]
        nlinarith [sq_nonneg |t|, sq_nonneg Real.pi]
      linarith
    exact le_of_sq_le_sq hsq_lhs (norm_nonneg _)

private lemma norm_one_sub_star_mul_ray_eq (a : ℂ) (r θ : ℝ) :
    ‖(1 : ℂ) - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
      ‖(1 : ℂ) - ((‖a‖ * r : ℝ) : ℂ) * Complex.exp (((θ - a.arg : ℝ) : ℂ) * Complex.I)‖ := by
  congr 2
  have hstar : star a = (‖a‖ : ℂ) * Complex.exp ((-(a.arg : ℂ)) * Complex.I) := by
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I a).symm]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; simp [mul_comm]
  rw [hstar, Complex.ofReal_mul]
  calc ((‖a‖ : ℂ) * Complex.exp (-(a.arg : ℂ) * Complex.I)) *
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      = ((‖a‖ : ℂ) * (r : ℂ)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(a.arg : ℂ) * Complex.I)) := by ring
    _ = ((‖a‖ : ℂ) * (r : ℂ)) * Complex.exp (((θ - a.arg : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Angular integral bound for `‖1 - ā r e^{iθ}‖ ^ (-s)` (`s > 1`, `a ∈ 𝔻`, `0 < r < 1`). -/
theorem single_point_angular_lintegral_le {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {s : ℝ} (hs : 1 < s) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal
          (‖(1 : ℂ) - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-s)) ≤
      ENNReal.ofReal
        ((2 * (4 * Real.pi) ^ s / (s - 1)) * ((1 - ‖a‖) + (1 - r)) ^ (1 - s)) := by
  set ρ : ℝ := ‖a‖ * r
  set d : ℝ := (1 - ‖a‖) + (1 - r)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hρ_lt1 : ρ < 1 := by nlinarith [norm_nonneg a]
  have hd_pos : 0 < d := by linarith
  set g : ℝ → ℝ := fun t ↦ ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (-s)
  have hnorm_pos : ∀ t : ℝ, 0 < ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
    intro t
    have h := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ρ),
      Complex.norm_exp_ofReal_mul_I, mul_one] at h; linarith
  have hg_cont : Continuous g := Continuous.rpow_const
    (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm
    fun t ↦ Or.inl (hnorm_pos t).ne'
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp only [g]; congr 3
    rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp_rw [norm_one_sub_star_mul_ray_eq a r]
  have hint_g : IntegrableOn (fun θ : ℝ ↦ g (θ - a.arg)) (Set.Ioc 0 (2 * Real.pi)) volume :=
    (hg_cont.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_comp_sub_right g a.arg]
  have hper_eq : ∫ t in (0 - a.arg)..(2 * Real.pi - a.arg), g t =
      ∫ t in (-Real.pi)..Real.pi, g t := by
    have h1 := hg_per.intervalIntegral_add_eq (-a.arg) (-Real.pi)
    rw [show -a.arg + 2 * Real.pi = 2 * Real.pi - a.arg by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    simpa [zero_sub] using h1
  rw [hper_eq]
  have hcont_d : Continuous (fun t : ℝ ↦ (d + |t|) ^ (-s)) :=
    Continuous.rpow_const (continuous_const.add continuous_abs) fun u ↦
      Or.inl (by linarith [abs_nonneg u])
  have hbd_int : ∫ t in (-Real.pi)..Real.pi, g t ≤
      ∫ t in (-Real.pi)..Real.pi, (4 * Real.pi) ^ s * (d + |t|) ^ (-s) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hg_cont.intervalIntegrable _ _) ((hcont_d.const_mul _).intervalIntegrable _ _) fun t ht ↦ ?_
    calc g t ≤ ((d + |t|) / (4 * Real.pi)) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (norm_one_sub_mul_exp_ge ha hr0 hr1
            (abs_le.mpr ht)) (by linarith)
      _ = (4 * Real.pi) ^ s * (d + |t|) ^ (-s) := by
          rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
  refine hbd_int.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hsplit : ∫ t in (-Real.pi)..Real.pi, (d + |t|) ^ (-s) =
      2 * ∫ t in (0 : ℝ)..Real.pi, (d + t) ^ (-s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_d.intervalIntegrable (-Real.pi) 0) (hcont_d.intervalIntegrable 0 Real.pi)]
    have hsym : ∫ t in (-Real.pi)..(0 : ℝ), (d + |t|) ^ (-s) =
        ∫ t in (0 : ℝ)..Real.pi, (d + |t|) ^ (-s) := by
      simpa [abs_neg] using intervalIntegral.integral_comp_neg
        (f := fun t : ℝ ↦ (d + |t|) ^ (-s)) (a := -Real.pi) (b := 0)
    rw [hsym, ← two_mul]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht; rw [abs_of_nonneg ht.1]
  have hcalc : ∫ t in (0 : ℝ)..Real.pi, (d + t) ^ (-s) =
      (d ^ (1 - s) - (d + Real.pi) ^ (1 - s)) / (s - 1) := by
    have hcomp := intervalIntegral.integral_comp_add_left (f := fun u : ℝ ↦ u ^ (-s)) d
      (a := 0) (b := Real.pi)
    rw [add_zero] at hcomp
    rw [hcomp, integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at h0; linarith [h0.1]⟩),
      show -s + 1 = 1 - s by ring]
    field_simp [show s - 1 ≠ 0 by linarith, show (1 - s : ℝ) ≠ 0 by linarith]; ring
  rw [hsplit, hcalc]
  have hdrop : (d ^ (1 - s) - (d + Real.pi) ^ (1 - s)) / (s - 1) ≤ d ^ (1 - s) / (s - 1) :=
    div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg (by linarith [Real.pi_pos] : 0 ≤ d + Real.pi) (1 - s)])
      (by linarith)
  calc (4 * Real.pi) ^ s * (2 * ((d ^ (1 - s) - (d + Real.pi) ^ (1 - s)) / (s - 1)))
      ≤ (4 * Real.pi) ^ s * (2 * (d ^ (1 - s) / (s - 1))) := by gcongr
    _ = (2 * (4 * Real.pi) ^ s / (s - 1)) * d ^ (1 - s) := by ring

end KernelEstimates

/-! ### 3. Dyadic Radial Decomposition and Arithmetic Helpers -/

section DyadicHelpers

/-- Every `x ∈ (0, 1)` belongs to a unique dyadic interval `[2 ^ (-(k + 1)), 2 ^ (-k))`. -/
theorem existsUnique_dyadic_shell {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃! k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) ≤ x ∧ x < (2 : ℝ)⁻¹ ^ k := by
  classical
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n ≤ x := by
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hx0)).exists; exact ⟨n, hn.le⟩
  set m : ℕ := Nat.find hex
  have hm_spec : (2 : ℝ)⁻¹ ^ m ≤ x := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_eq : m = k + 1 := hk
  have hk1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ x := by rwa [← hk_eq]
  have hk2 : x < (2 : ℝ)⁻¹ ^ k := lt_of_not_ge (Nat.find_min hex (by omega : k < m))
  refine ⟨k, ⟨hk1, hk2⟩, fun k' ⟨hk'1, hk'2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (k' + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith
  · have : (2 : ℝ)⁻¹ ^ k' ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
    linarith

/-- Every point of the `l`-th dyadic radial shell lies in `(0, 1)`. -/
theorem dyadicRadialShell_mem_Ioo {l : ℕ} {r : ℝ}
    (hr : r ∈ Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1))) : 0 < r ∧ r < 1 := by
  have h1 : (2 : ℝ)⁻¹ ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (l + 1) := by positivity
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private lemma one_sub_rpow_le_of_mem_dyadicRadialShell {l : ℕ} {r : ℝ}
    (hr : r ∈ Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1))) (γ : ℝ) :
    (1 - r) ^ γ ≤ max 1 ((2 : ℝ) ^ (-γ)) * ((2 : ℝ)⁻¹ ^ l) ^ γ := by
  have h1 : (2 : ℝ)⁻¹ ^ (l + 1) ≤ 1 - r := by linarith [hr.2]
  have h2 : 1 - r < (2 : ℝ)⁻¹ ^ l := by linarith [hr.1]
  have hpos_low : 0 < (2 : ℝ)⁻¹ ^ (l + 1) := by positivity
  have hpos_l : 0 < (2 : ℝ)⁻¹ ^ l := by positivity
  rcases le_or_gt 0 γ with hγ | hγ
  · calc (1 - r) ^ γ ≤ ((2 : ℝ)⁻¹ ^ l) ^ γ :=
          Real.rpow_le_rpow (lt_of_lt_of_le hpos_low h1).le h2.le hγ
      _ ≤ max 1 ((2 : ℝ) ^ (-γ)) * ((2 : ℝ)⁻¹ ^ l) ^ γ := by
          simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((2 : ℝ) ^ (-γ)))
            (Real.rpow_nonneg hpos_l.le γ)
  · calc (1 - r) ^ γ ≤ ((2 : ℝ)⁻¹ ^ (l + 1)) ^ γ :=
          Real.rpow_le_rpow_of_nonpos hpos_low h1 hγ.le
      _ = (2 : ℝ) ^ (-γ) * ((2 : ℝ)⁻¹ ^ l) ^ γ := by
          rw [pow_succ', Real.mul_rpow (by norm_num) hpos_l.le,
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      _ ≤ max 1 ((2 : ℝ) ^ (-γ)) * ((2 : ℝ)⁻¹ ^ l) ^ γ := by gcongr; exact le_max_right _ _

private lemma radial_setLIntegral_le_dyadic_tsum {g : ℝ → ℝ≥0∞} {B : ℕ → ℝ≥0∞}
    (hB : ∀ l : ℕ, ∀ r ∈ Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1)), g r ≤ B l)
    (γ : ℝ) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, g r * ENNReal.ofReal ((1 - r) ^ (γ - 1)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-(γ - 1))) * (2 : ℝ)⁻¹) *
        ∑' l : ℕ, B l * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ l) ^ γ) := by
  set C : ℝ := max 1 ((2 : ℝ) ^ (-(γ - 1)))
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      ⋃ l : ℕ, Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1)) := fun r hr ↦ by
    obtain ⟨l, ⟨hl1, hl2⟩, _⟩ := existsUnique_dyadic_shell (sub_pos.mpr hr.2) (by linarith [hr.1])
    exact Set.mem_iUnion.mpr ⟨l, by linarith, by linarith⟩
  calc ∫⁻ r in Set.Ioo (0 : ℝ) 1, g r * ENNReal.ofReal ((1 - r) ^ (γ - 1))
      ≤ ∫⁻ r in ⋃ l : ℕ, Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1)),
          g r * ENNReal.ofReal ((1 - r) ^ (γ - 1)) := lintegral_mono_set hsub
    _ ≤ ∑' l : ℕ, ∫⁻ r in Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1)),
          g r * ENNReal.ofReal ((1 - r) ^ (γ - 1)) := lintegral_iUnion_le _ _
    _ ≤ ∑' l : ℕ, (B l * ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ l) ^ (γ - 1))) *
          volume (Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1))) := by
        refine tsum_le_tsum fun l ↦ ?_
        calc _ ≤ ∫⁻ _r in Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1)),
              B l * ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ l) ^ (γ - 1)) :=
              setLIntegral_mono' measurableSet_Ioc fun r hr ↦ mul_le_mul' (hB l r hr)
                (ENNReal.ofReal_le_ofReal (one_sub_rpow_le_of_mem_dyadicRadialShell hr (γ - 1)))
          _ = _ := setLIntegral_const _ _
    _ = ENNReal.ofReal (C * (2 : ℝ)⁻¹) * ∑' l : ℕ, B l * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ l) ^ γ) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun l ↦ ?_
        have hvol : volume (Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1))) =
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (l + 1)) := by
          rw [Real.volume_Ioc]; congr 1; rw [pow_succ']; ring
        have hpos_l : 0 < (2 : ℝ)⁻¹ ^ l := by positivity
        have hrhs : C * ((2 : ℝ)⁻¹ ^ l) ^ (γ - 1) * (2 : ℝ)⁻¹ ^ (l + 1) =
            C * (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l) ^ γ := by
          rw [pow_succ']
          calc C * ((2 : ℝ)⁻¹ ^ l) ^ (γ - 1) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ l)
              = C * (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ ^ l) ^ (γ - 1) * ((2 : ℝ)⁻¹ ^ l) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = C * (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ l) ^ γ := by
                rw [← Real.rpow_add hpos_l]; ring_nf
        rw [hvol, mul_assoc, ← ENNReal.ofReal_mul (by positivity), hrhs,
          ENNReal.ofReal_mul (by positivity)]; ring

/-- If a nonnegative radial function `g` is bounded on each dyadic shell by an exponentially
decaying Schur convolution of an `ℓ^a`-summable sequence `X`, then its Besov radial integral is
finite. -/
theorem radial_schur_fin_lt_top {g : ℝ → ℝ≥0∞} {X : ℕ → ℝ≥0∞}
    {C ε γ a : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (ha : 0 < a)
    (hX : ∑' k : ℕ, (X k) ^ a < ⊤)
    (hbd : ∀ l : ℕ, ∀ r ∈ Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1)),
      g r ≤ (ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ l) ^ (-γ)) *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * X k) ^ a) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, g r * ENNReal.ofReal ((1 - r) ^ (γ * a - 1)) < ⊤ := by
  obtain ⟨C_s, hC_s, hschur⟩ := discrete_exp_schur_le hε ha X
  refine (radial_setLIntegral_le_dyadic_tsum hbd (γ * a)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have hsimp : ∀ l : ℕ,
      (ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ l) ^ (-γ)) *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * X k) ^ a *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ l) ^ (γ * a)) =
      ENNReal.ofReal (C ^ a) *
        (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * X k) ^ a := fun l ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, mul_right_comm,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hl : 0 < (2 : ℝ)⁻¹ ^ l := by positivity
    rw [Real.mul_rpow hC (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le, mul_assoc,
      ← Real.rpow_add hl, show -γ * a + γ * a = 0 by ring, Real.rpow_zero, mul_one]
  simp_rw [hsimp]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hschur.trans_lt (ENNReal.mul_lt_top hC_s.lt_top hX))

/-- Elementary telescoping bound `∑' m : ℕ, 1 / (m + 1) ^ 2 ≤ 2` in `ℝ≥0∞`. -/
theorem tsum_one_div_sq_le_two :
    ∑' m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) ≤ 2 := by
  have hfin : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
      2 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN2 : (0 : ℝ) < (N : ℝ) + 1 + 1 := by positivity
      have hstep : 1 / ((N : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ hN1.ne' hN2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ by positivity)]
    have hle : ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
      have h1 := hfin N
      have h2 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)

/-- Rewrite `((2⁻¹) ^ k) ^ γ = 2 ^ (-(k : ℝ) * γ)`. -/
theorem inv_two_pow_rpow_eq_two_rpow (k : ℕ) (γ : ℝ) :
    ((2 : ℝ)⁻¹ ^ k) ^ γ = (2 : ℝ) ^ (-(k : ℝ) * γ) := by
  rw [← Real.rpow_natCast (2 : ℝ)⁻¹ k, ← Real.rpow_mul (by norm_num),
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 1; ring

end DyadicHelpers

end PaperLib.Analysis.InnerFunctionRegularity
