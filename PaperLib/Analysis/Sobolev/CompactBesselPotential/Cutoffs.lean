module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay

/-!
# Smooth Dyadic Partition, Exponentially Damped Cutoffs, and Imaginary-Power Bounds

Constructs an explicit smooth dyadic partition of unity on `(0, ∞)` (`dyadicPartitionCutoff`),
uniform rapid Fourier decay and `L¹` Fourier bounds for exponentially damped smooth cutoffs
`u ↦ exp(-s * u) * φ u` (`s ≥ 0`), and the `H^{β, 2}` Sobolev bound for imaginary-power cutoffs
`x ↦ η x * (t * x)^{i b}` with the Erratum 6 positivity / refutation witness at `b = 0`.

## Main declarations

* `TemperedDistribution.dyadicPartitionCutoff`, `exists_finset_sum_dyadicPartitionCutoff`,
  `hasSum_dyadicPartitionCutoff`, `tsum_dyadicPartitionCutoff_rpow`,
  `exists_smooth_dyadic_partition`.
* `TemperedDistribution.exists_norm_iteratedDeriv_exp_neg_mul_le`,
  `exists_schwartzMap_seminorm_exp_neg_mul_le`,
  `exists_one_add_abs_pow_mul_norm_fourier_exp_neg_mul_le`,
  `exists_integral_one_add_abs_rpow_mul_norm_fourier_exp_neg_mul_le`,
  `exists_one_add_abs_pow_mul_norm_fourier_exp_decay_cutoff_le`,
  `exists_integral_norm_fourier_exp_decay_cutoff_le`.
* `TemperedDistribution.exists_besselPotentialNorm_two_mul_cpow_imag_le`,
  `besselPotentialNorm_two_ofReal_pos`, `not_besselPotentialNorm_two_mul_cpow_imag_le_abs_rpow`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Real SchwartzMap Topology

namespace TemperedDistribution

/-! ### 2. Smooth dyadic partition of unity on `(0, ∞)` -/

section DyadicPartition

private def dyadicBaseBump : ContDiffBump (5 / 4 : ℝ) := ⟨1 / 2, 7 / 10, by norm_num, by norm_num⟩

private lemma dyadicBaseBump_support_subset {x : ℝ} (hx : dyadicBaseBump x ≠ 0) :
    x ∈ Ioo (11 / 20 : ℝ) (39 / 20) := by
  have h := dyadicBaseBump.support_eq ▸ Function.mem_support.mpr hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h; simp only [dyadicBaseBump] at h
  exact ⟨by linarith, by linarith⟩

private lemma dyadicBaseBump_one_of_mem {x : ℝ} (hx1 : 3 / 4 ≤ x) (hx2 : x ≤ 7 / 4) :
    dyadicBaseBump x = 1 :=
  dyadicBaseBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; simp only [dyadicBaseBump]
    exact ⟨by linarith, by linarith⟩)

private def dyadicSum (x : ℝ) : ℝ := ∑' j : ℤ, dyadicBaseBump ((2 : ℝ) ^ (-j) * x)

private lemma dyadicSum_eq_sum_locally {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ s : Finset ℤ, ∀ x ∈ Ioo (x₀ / 2) (2 * x₀),
      (∀ j ∉ s, dyadicBaseBump ((2 : ℝ) ^ (-j) * x) = 0) ∧
      dyadicSum x = ∑ j ∈ s, dyadicBaseBump ((2 : ℝ) ^ (-j) * x) := by
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (show 0 < (x₀ / 2) * (20 / 39) by positivity) one_lt_two
  obtain ⟨b, -, hb⟩ := exists_mem_Ioc_zpow (show 0 < (2 * x₀) * (20 / 11) by positivity) one_lt_two
  refine ⟨Finset.Icc a (b + 1), fun x hx ↦ ?_⟩
  have hzero : ∀ j ∉ Finset.Icc a (b + 1), dyadicBaseBump ((2 : ℝ) ^ (-j) * x) = 0 := by
    intro j hj; by_contra hne
    have hmem := dyadicBaseBump_support_subset hne
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
    rw [show (2 : ℝ) ^ (-j) * x = x / (2 : ℝ) ^ j by rw [zpow_neg, inv_mul_eq_div]] at hmem
    have hlow : (2 : ℝ) ^ j < x * (20 / 11) := by linarith [(lt_div_iff₀ h2j).mp hmem.1]
    have hhigh : x * (20 / 39) < (2 : ℝ) ^ j := by linarith [(div_lt_iff₀ h2j).mp hmem.2]
    have hja : a < j := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp
      (ha.trans (by nlinarith [hx.1]))
    have hjb : j < b + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp
      (lt_of_lt_of_le (hlow.trans (by nlinarith [hx.2])) hb)
    exact hj (Finset.mem_Icc.mpr ⟨hja.le, hjb.le⟩)
  exact ⟨hzero, tsum_eq_sum hzero⟩

private lemma one_le_dyadicSum {x : ℝ} (hx : 0 < x) : 1 ≤ dyadicSum x := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (show 0 < x / (7 / 8) by positivity) one_lt_two
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_pos n
  have hlow : 3 / 4 ≤ (2 : ℝ) ^ (-n) * x := by
    rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ h2n]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 8)).mp hn1]
  have hhigh : (2 : ℝ) ^ (-n) * x ≤ 7 / 4 := by
    rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ h2n]
    have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := zpow_add_one₀ two_ne_zero n
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 8)).mp hn2]
  obtain ⟨s, hs⟩ := dyadicSum_eq_sum_locally hx
  obtain ⟨hzero, hsum⟩ := hs x ⟨by linarith, by linarith⟩
  have hn_mem : n ∈ s := by
    by_contra h; linarith [hzero n h, dyadicBaseBump_one_of_mem hlow hhigh]
  rw [hsum, ← dyadicBaseBump_one_of_mem hlow hhigh]
  exact Finset.single_le_sum (f := fun j : ℤ ↦ dyadicBaseBump ((2 : ℝ) ^ (-j) * x))
    (fun _ _ ↦ dyadicBaseBump.nonneg) hn_mem

private lemma dyadicSum_mul_zpow (k : ℤ) (x : ℝ) :
    dyadicSum ((2 : ℝ) ^ (-k) * x) = dyadicSum x := by
  unfold dyadicSum; rw [← (Equiv.addRight (-k)).tsum_eq]; congr 1; ext j
  simp only [Equiv.coe_addRight, ← mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  congr 3; omega

/-- An explicit smooth nonnegative compactly supported cutoff `η : ℝ → ℝ` with
`tsupport η ⊆ (1 / 2, 2)` whose dyadic dilates `η (2 ^ (-j) * x)` sum to `1` on `(0, ∞)`. -/
def dyadicPartitionCutoff (x : ℝ) : ℝ := if 0 < x then dyadicBaseBump x / dyadicSum x else 0

/-- `dyadicPartitionCutoff` is pointwise nonnegative. -/
theorem dyadicPartitionCutoff_nonneg (x : ℝ) : 0 ≤ dyadicPartitionCutoff x := by
  unfold dyadicPartitionCutoff; split_ifs with hx
  · exact div_nonneg dyadicBaseBump.nonneg (zero_le_one.trans (one_le_dyadicSum hx))
  · exact le_rfl

/-- The topological support of `dyadicPartitionCutoff` lies in `[11 / 20, 39 / 20]`. -/
theorem tsupport_dyadicPartitionCutoff_subset_Icc :
    tsupport dyadicPartitionCutoff ⊆ Icc (11 / 20 : ℝ) (39 / 20) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at hx; unfold dyadicPartitionCutoff at hx
  split_ifs at hx with hpos
  · exact Ioo_subset_Icc_self (dyadicBaseBump_support_subset fun h ↦ hx (by simp [h]))
  · exact absurd rfl hx

/-- `tsupport dyadicPartitionCutoff ⊆ Set.Ioo (1 / 2) 2`. -/
theorem tsupport_dyadicPartitionCutoff_subset :
    tsupport dyadicPartitionCutoff ⊆ Ioo (1 / 2 : ℝ) 2 :=
  tsupport_dyadicPartitionCutoff_subset_Icc.trans fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `Function.support dyadicPartitionCutoff ⊆ Set.Ioo (1 / 2) 2`. -/
theorem support_dyadicPartitionCutoff_subset :
    Function.support dyadicPartitionCutoff ⊆ Ioo (1 / 2 : ℝ) 2 :=
  (subset_tsupport _).trans tsupport_dyadicPartitionCutoff_subset

/-- `dyadicPartitionCutoff` has compact support. -/
theorem dyadicPartitionCutoff_hasCompactSupport : HasCompactSupport dyadicPartitionCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans tsupport_dyadicPartitionCutoff_subset_Icc)

/-- `dyadicPartitionCutoff` is smooth (`C^∞`) on `ℝ`. -/
theorem dyadicPartitionCutoff_contDiff : ContDiff ℝ ∞ dyadicPartitionCutoff := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : 0 < x
  · obtain ⟨s, hs⟩ := dyadicSum_eq_sum_locally hx
    have hS : ContDiffAt ℝ ∞ dyadicSum x :=
      (ContDiff.sum fun j _ ↦ dyadicBaseBump.contDiff.comp
        (contDiff_const.mul contDiff_id)).contDiffAt.congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds (by linarith : x / 2 < x) (by linarith : x < 2 * x)]
            with y hy; exact (hs y hy).2)
    have hd := dyadicBaseBump.contDiff.contDiffAt.div hS (by linarith [one_le_dyadicSum hx])
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold dyadicPartitionCutoff; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show x < 11 / 20 by linarith)] with y hy
    by_contra hne
    exact absurd (tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)).1
      (not_le_of_gt hy)

/-- Positive witness: `dyadicPartitionCutoff (5 / 4) > 0`. -/
theorem dyadicPartitionCutoff_pos_witness : 0 < dyadicPartitionCutoff (5 / 4) := by
  unfold dyadicPartitionCutoff
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) < 5 / 4) h),
    dyadicBaseBump_one_of_mem (by norm_num) (by norm_num)]
  exact div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (one_le_dyadicSum (by norm_num)))

/-- Nonzero witness: `dyadicPartitionCutoff ≠ 0`. -/
theorem dyadicPartitionCutoff_ne_zero : dyadicPartitionCutoff ≠ 0 := fun h ↦
  lt_irrefl 0 (by simpa [h] using dyadicPartitionCutoff_pos_witness)

/-- Finite-sum partition of unity property of `dyadicPartitionCutoff` on `(0, ∞)`. -/
theorem exists_finset_sum_dyadicPartitionCutoff {x : ℝ} (hx : 0 < x) :
    ∃ s : Finset ℤ, (∀ j ∉ s, dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * x) = 0) ∧
      ∑ j ∈ s, dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * x) = 1 := by
  obtain ⟨s, hs⟩ := dyadicSum_eq_sum_locally hx
  obtain ⟨hzero, hsum⟩ := hs x ⟨by linarith, by linarith⟩
  have hpos_j (j : ℤ) : 0 < (2 : ℝ) ^ (-j) * x := mul_pos (zpow_pos two_pos _) hx
  refine ⟨s, fun j hj ↦ ?_, ?_⟩
  · unfold dyadicPartitionCutoff
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hpos_j j) h), hzero j hj, zero_div]
  · have hstep : ∀ j ∈ s, dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * x) =
        dyadicBaseBump ((2 : ℝ) ^ (-j) * x) / dyadicSum x := fun j _ ↦ by
      unfold dyadicPartitionCutoff
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hpos_j j) h), dyadicSum_mul_zpow]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, ← hsum,
      div_self (by linarith [one_le_dyadicSum hx])]

/-- `HasSum` partition of unity property of `dyadicPartitionCutoff` on `(0, ∞)`. -/
theorem hasSum_dyadicPartitionCutoff {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℤ ↦ dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * x)) 1 := by
  obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hx
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hzero

/-- `tsum` partition of unity property of `dyadicPartitionCutoff` on `(0, ∞)`. -/
theorem tsum_dyadicPartitionCutoff_rpow {x : ℝ} (hx : 0 < x) :
    ∑' j : ℤ, dyadicPartitionCutoff ((2 : ℝ) ^ (-(j : ℝ)) * x) = 1 := by
  rw [show (fun j : ℤ ↦ dyadicPartitionCutoff ((2 : ℝ) ^ (-(j : ℝ)) * x)) =
      fun j : ℤ ↦ dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * x) from
    funext fun j ↦ by rw [← Int.cast_neg, Real.rpow_intCast]]
  exact (hasSum_dyadicPartitionCutoff hx).tsum_eq

/-- Existence of a smooth, nonnegative, compactly supported dyadic partition of unity on `(0, ∞)`
supported in `(1 / 2, 2)`. -/
theorem exists_smooth_dyadic_partition :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, 0 ≤ η x) ∧ HasCompactSupport η ∧
      Function.support η ⊆ Ioo (1 / 2 : ℝ) 2 ∧
      (∀ x > 0, ∑' j : ℤ, η ((2 : ℝ) ^ (-(j : ℝ)) * x) = 1) :=
  ⟨dyadicPartitionCutoff, dyadicPartitionCutoff_contDiff, dyadicPartitionCutoff_nonneg,
    dyadicPartitionCutoff_hasCompactSupport, support_dyadicPartitionCutoff_subset,
    fun _ hx ↦ tsum_dyadicPartitionCutoff_rpow hx⟩

end DyadicPartition


/-! ### 3. Uniform rapid Fourier decay for exponentially damped cutoffs -/

section UniformFourierDecay

private lemma tsupport_subset_Icc_of_compact_Ioi {α : Type*} [Zero α] {φ : ℝ → α}
    (hc : HasCompactSupport φ) (hpos : tsupport φ ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport φ ⊆ Icc a b := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨a, ha_mem, ha_min⟩ := hc.isCompact.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := hc.isCompact.exists_isMaxOn hne continuousOn_id
    exact ⟨a, b, hpos ha_mem, ha_min hb_mem, fun _ hx ↦ ⟨ha_min hx, hb_max hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨1, 1, zero_lt_one, le_rfl, by simp [hne]⟩

private lemma contDiff_ofReal_exp_neg_mul (s : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_ofReal_exp_neg_mul (s : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ)) u =
      (((-s) ^ k * Real.exp (-s * u) : ℝ) : ℂ) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ)) =
      fun x : ℝ ↦ (((-s) ^ k * Real.exp (-s * x) : ℝ) : ℂ) from funext ih]
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-s)).exp
    change deriv (Complex.ofRealCLM ∘ fun y : ℝ ↦ (-s) ^ k * Real.exp (-s * y)) u = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hd.const_mul ((-s) ^ k))).deriv]
    simp only [Complex.ofRealCLM_apply]; congr 1; ring

private lemma pow_mul_exp_neg_le_factorial {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (j : ℕ) :
    s ^ j * Real.exp (-s * a) ≤ (j.factorial : ℝ) / a ^ j := by
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp
    (Real.pow_div_factorial_le_exp (s * a) (mul_nonneg hs ha.le) j)
  rw [le_div_iff₀ (pow_pos ha j), show -s * a = -(s * a) by ring, Real.exp_neg]
  calc s ^ j * (Real.exp (s * a))⁻¹ * a ^ j = (s * a) ^ j * (Real.exp (s * a))⁻¹ := by
        rw [mul_pow]; ring
    _ ≤ (Real.exp (s * a) * (j.factorial : ℝ)) * (Real.exp (s * a))⁻¹ := by gcongr
    _ = (j.factorial : ℝ) := by rw [mul_right_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- Uniform `C^k` bound for the exponentially damped cutoff family
`u ↦ Real.exp (-s * u) * φ u` (`s ≥ 0`) where `φ ∈ C_c^∞((0, ∞))`. -/
theorem exists_norm_iteratedDeriv_exp_neg_mul_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hpos : tsupport φ ⊆ Ioi 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ (0 : ℝ), ∀ k ≤ N, ∀ u : ℝ,
      ‖iteratedDeriv k (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) u‖ ≤ C := by
  obtain ⟨a, b, ha, -, hsub⟩ := tsupport_subset_Icc_of_compact_Ioi hc hpos
  choose M hM0 hM using fun m ↦ exists_bound_iteratedDeriv_of_compact hφ hc m
  let Mmax : ℝ := ∑ m ∈ Finset.range (N + 1), M m
  have hMmax : 0 ≤ Mmax := Finset.sum_nonneg fun m _ ↦ hM0 m
  let B : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ((j.factorial : ℝ) / a ^ j) * Mmax
  refine ⟨B, Finset.sum_nonneg fun _ _ ↦ by positivity, fun s hs k hk u ↦ ?_⟩
  by_cases hu : u ∈ Icc a b
  · rw [iteratedDeriv_fun_mul ((contDiff_ofReal_exp_neg_mul s).contDiffAt.of_le (by simp))
      (hφ.contDiffAt.of_le (by simp))]
    calc ‖∑ i ∈ Finset.range (k + 1), _‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((i.factorial : ℝ) / a ^ i) * Mmax := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedDeriv_ofReal_exp_neg_mul, norm_mul, norm_mul, Complex.norm_natCast,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hs,
            abs_of_pos (Real.exp_pos _)]
          have h1 : s ^ i * Real.exp (-s * u) ≤ (i.factorial : ℝ) / a ^ i :=
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.1, hs]))
              (pow_nonneg hs i)).trans (pow_mul_exp_neg_le_factorial hs ha i)
          have h2 : ‖iteratedDeriv (k - i) φ u‖ ≤ Mmax := (hM (k - i) u).trans
            (Finset.single_le_sum (fun m _ ↦ hM0 m) (Finset.mem_range.mpr (by omega)))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (by positivity)
      _ ≤ ∑ i ∈ Finset.range (k + 1), (N.choose i : ℝ) * ((i.factorial : ℝ) / a ^ i) * Mmax :=
          Finset.sum_le_sum fun i _ ↦ by have := Nat.choose_le_choose i hk; gcongr
      _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ by positivity
  · have hev : (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) =ᶠ[𝓝 u] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hu (hsub h))] with x hx
      simp [hx]
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Uniform Schwartz seminorm bound for any Schwartz function equal to
`u ↦ Real.exp (-s * u) * φ u` (`s ≥ 0`) with `φ ∈ C_c^∞((0, ∞))`. -/
theorem exists_schwartzMap_seminorm_exp_neg_mul_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hpos : tsupport φ ⊆ Ioi 0) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ (0 : ℝ), ∀ f : 𝓢(ℝ, ℂ),
      (∀ x : ℝ, f x = ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) →
      SchwartzMap.seminorm ℂ m n f ≤ C := by
  obtain ⟨a, b, -, -, hsub⟩ := tsupport_subset_Icc_of_compact_Ioi hc hpos
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedDeriv_exp_neg_mul_le hφ hc hpos n
  let R : ℝ := max |a| |b|
  refine ⟨R ^ m * B, by positivity, fun s hs f hf ↦
    SchwartzMap.seminorm_le_bound ℂ m n f (by positivity) fun x ↦ ?_⟩
  rw [show (f : ℝ → ℂ) = fun y : ℝ ↦ ((Real.exp (-s * y) : ℝ) : ℂ) * φ y from funext hf,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hx : x ∈ Icc a b
  · have hxr : ‖x‖ ≤ R := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
             by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxr m) (hB s hs n le_rfl x)
      (norm_nonneg _) (by positivity)
  · have hev : (fun y : ℝ ↦ ((Real.exp (-s * y) : ℝ) : ℂ) * φ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hsub h))] with y hy
      simp [hy]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_zero, norm_zero, mul_zero]; positivity

/-- Uniform rapid Fourier decay for `u ↦ Real.exp (-s * u) * φ u` (`s ≥ 0`) where
`φ ∈ C_c^∞((0, ∞))`. -/
theorem exists_one_add_abs_pow_mul_norm_fourier_exp_neg_mul_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hpos : tsupport φ ⊆ Ioi 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ (0 : ℝ), ∀ ξ : ℝ,
      (1 + |ξ|) ^ N * ‖𝓕 (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ξ‖ ≤ C := by
  obtain ⟨a, b, -, -, hsub⟩ := tsupport_subset_Icc_of_compact_Ioi hc hpos
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedDeriv_exp_neg_mul_le hφ hc hpos N
  refine ⟨2 ^ N * (C * volume.real (Icc a b)), by positivity, fun s hs ξ ↦ ?_⟩
  have hf_sub : tsupport (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ⊆ Icc a b :=
    (closure_minimal (fun x hx ↦ subset_tsupport φ fun h ↦
      (Function.mem_support.mp hx) (by simp [h])) (isClosed_tsupport φ)).trans hsub
  simpa [Real.norm_eq_abs] using
    TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
      (((contDiff_ofReal_exp_neg_mul s).mul hφ).of_le (by simp)) (by simp) hf_sub
      (fun p hp x ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC s hs p hp x) ξ

/-- Uniform weighted `L¹` Fourier bound for `u ↦ Real.exp (-s * u) * φ u` (`s ≥ 0`). -/
theorem exists_integral_one_add_abs_rpow_mul_norm_fourier_exp_neg_mul_le {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hpos : tsupport φ ⊆ Ioi 0) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ (0 : ℝ),
      Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ κ *
        ‖𝓕 (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ξ‖) volume ∧
      ∫ ξ : ℝ, (1 + |ξ|) ^ κ *
        ‖𝓕 (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ξ‖ ≤ C := by
  let N : ℕ := ⌈max κ 0⌉₊ + 2
  obtain ⟨C, hC0, hC⟩ := exists_one_add_abs_pow_mul_norm_fourier_exp_neg_mul_le hφ hc hpos N
  have hbase : Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (-2 : ℝ)) volume := by
    refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2) (by norm_num)).mono'
      (((continuous_const.add continuous_abs).rpow_const fun ξ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + |ξ|).ne').aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + |ξ|) ^ (-2 : ℝ) = ((1 + |ξ|) ^ 2) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (1 + ξ ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [abs_nonneg ξ, sq_abs ξ]) (by norm_num)
      _ = (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2) := by simp [Real.norm_eq_abs, sq_abs]
  refine ⟨C * ∫ ξ : ℝ, (1 + |ξ|) ^ (-2 : ℝ),
    mul_nonneg hC0 (integral_nonneg fun _ ↦ by positivity), fun s hs ↦ ?_⟩
  have hpoint (ξ : ℝ) : (1 + |ξ|) ^ κ *
      ‖𝓕 (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ξ‖ ≤ C * (1 + |ξ|) ^ (-2 : ℝ) := by
    have hpow : (1 + |ξ|) ^ (κ + 2) ≤ (1 + |ξ|) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ξ]) (by
        have := (le_max_left κ 0).trans (Nat.le_ceil (max κ 0)); push_cast [N]; linarith)
    have hbd := hC s hs ξ; rw [← Real.rpow_natCast] at hbd
    calc _ = ((1 + |ξ|) ^ (κ + 2) *
            ‖𝓕 (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ξ‖) * (1 + |ξ|) ^ (-2 : ℝ) := by
          rw [mul_right_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |ξ|)]; ring_nf
      _ ≤ C * (1 + |ξ|) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hbd) (by positivity)
  have hf_int : Integrable (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) volume :=
    ((contDiff_ofReal_exp_neg_mul s).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (1 + |ξ|) ^ κ *
      ‖𝓕 (fun x : ℝ ↦ ((Real.exp (-s * x) : ℝ) : ℂ) * φ x) ξ‖) volume :=
    (((continuous_const.add continuous_abs).rpow_const fun ξ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + |ξ|).ne').mul
      hf_int.continuous_fourier.norm).aestronglyMeasurable
  have hint := (hbase.const_mul C).mono' hmeas (ae_of_all _ fun ξ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]; exact hpoint ξ)
  exact ⟨hint, (integral_mono hint (hbase.const_mul C) hpoint).trans_eq (integral_const_mul _ _)⟩

private lemma exp_mul_cutoff_props {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hpos : tsupport ψ ⊆ Ioi 0) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ ((Real.exp u * ψ u : ℝ) : ℂ)) ∧
      HasCompactSupport (fun u : ℝ ↦ ((Real.exp u * ψ u : ℝ) : ℂ)) ∧
      tsupport (fun u : ℝ ↦ ((Real.exp u * ψ u : ℝ) : ℂ)) ⊆ Ioi 0 :=
  ⟨Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul hψ),
   by rw [show (fun u : ℝ ↦ ((Real.exp u * ψ u : ℝ) : ℂ)) =
        fun u ↦ ((Real.exp u : ℝ) : ℂ) * (ψ u : ℂ) from funext fun u ↦ by simp]
      exact (hc.comp_left Complex.ofReal_zero).mul_left,
   (closure_minimal (fun u hu ↦ subset_tsupport ψ fun h ↦
      (Function.mem_support.mp hu) (by simp [h])) (isClosed_tsupport ψ)).trans hpos⟩

/-- Specialization of uniform rapid Fourier decay to `λ_{t, R}(u) = exp(-t * R * u) * exp(u) * ψ(u)`
for `t ≥ 0, R ≥ 0` and `ψ ∈ C_c^∞((0, ∞))`. -/
theorem exists_one_add_abs_pow_mul_norm_fourier_exp_decay_cutoff_le {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∀ ξ : ℝ,
      (1 + |ξ|) ^ N *
        ‖𝓕 (fun u : ℝ ↦ ((Real.exp (-t * R * u) * Real.exp u * ψ u : ℝ) : ℂ)) ξ‖ ≤ C := by
  obtain ⟨hφ, hcφ, hposφ⟩ := exp_mul_cutoff_props hψ hc hpos
  obtain ⟨C, hC0, hC⟩ := exists_one_add_abs_pow_mul_norm_fourier_exp_neg_mul_le hφ hcφ hposφ N
  refine ⟨C, hC0, fun t ht R hR ξ ↦ ?_⟩
  rw [show (fun u : ℝ ↦ ((Real.exp (-t * R * u) * Real.exp u * ψ u : ℝ) : ℂ)) =
      fun u ↦ ((Real.exp (-(t * R) * u) : ℝ) : ℂ) * ((Real.exp u * ψ u : ℝ) : ℂ) from
    funext fun u ↦ by simp [neg_mul, mul_assoc]]
  exact hC (t * R) (mul_nonneg ht hR) ξ

/-- Uniform `L¹` Fourier transform bound for `λ_{t, R}(u) = exp(-t * R * u) * exp(u) * ψ(u)`
(`t, R ≥ 0`). Setting `t = 0` yields the `L¹` Fourier bound for `u ↦ exp(u) * ψ(u)`. -/
theorem exists_integral_norm_fourier_exp_decay_cutoff_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ),
      Integrable (fun ξ : ℝ ↦
        ‖𝓕 (fun u : ℝ ↦ ((Real.exp (-t * R * u) * Real.exp u * ψ u : ℝ) : ℂ)) ξ‖) volume ∧
      ∫ ξ : ℝ, ‖𝓕 (fun u : ℝ ↦ ((Real.exp (-t * R * u) * Real.exp u * ψ u : ℝ) : ℂ)) ξ‖ ≤ C := by
  obtain ⟨hφ, hcφ, hposφ⟩ := exp_mul_cutoff_props hψ hc hpos
  obtain ⟨C, hC0, hC⟩ :=
    exists_integral_one_add_abs_rpow_mul_norm_fourier_exp_neg_mul_le hφ hcφ hposφ 0
  refine ⟨C, hC0, fun t ht R hR ↦ ?_⟩
  rw [show (fun u : ℝ ↦ ((Real.exp (-t * R * u) * Real.exp u * ψ u : ℝ) : ℂ)) =
      fun u ↦ ((Real.exp (-(t * R) * u) : ℝ) : ℂ) * ((Real.exp u * ψ u : ℝ) : ℂ) from
    funext fun u ↦ by simp [neg_mul, mul_assoc]]
  simpa using hC (t * R) (mul_nonneg ht hR)

end UniformFourierDecay


/-! ### 6. Imaginary-power cutoff Sobolev bound and Erratum 6 witness -/

section ImaginaryPowerCutoff

private lemma contDiffOn_cpow_imag_Ioi (b : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x : ℂ) ^ (b * Complex.I)) (Ioi 0) := by
  have hc : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Complex.exp ((b : ℂ) * Complex.I * (Real.log x : ℂ)))
      (Ioi 0) :=
    Complex.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const (c := (b : ℂ) * Complex.I)).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_id.log fun _ hx ↦ ne_of_gt hx)))
  refine hc.congr fun x hx ↦ ?_
  have hpos : (0 : ℝ) < x := hx
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    Complex.ofReal_log hpos.le, mul_comm]

private lemma iteratedDeriv_cpow_Ioi (z : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ z) x =
      (∏ m ∈ Finset.range k, (z - (m : ℂ))) * (x : ℂ) ^ (z - (k : ℂ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ ↦ (t : ℂ) ^ z) =ᶠ[𝓝 x] fun t : ℝ ↦ z * (t : ℂ) ^ (z - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have ht' : (0 : ℝ) < t := ht
      have hloc : (fun s : ℝ ↦ (s : ℂ) ^ z) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Complex.exp (z * (Real.log s : ℂ)) := by
        filter_upwards [Ioi_mem_nhds ht'] with s hs
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hs : 0 < s).ne'),
          Complex.ofReal_log (hs : 0 < s).le, mul_comm]
      have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (Real.log s : ℂ)))
          (Complex.exp (z * (Real.log t : ℂ)) * (z * (t⁻¹ : ℝ))) t :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_log ht'.ne')).const_mul
          z).cexp
      rw [hloc.deriv_eq, hd.deriv, Complex.cpow_def_of_ne_zero (by exact_mod_cast ht'.ne'),
        Complex.ofReal_log ht'.le, sub_eq_add_neg, mul_add, Complex.exp_add, mul_neg_one,
        Complex.exp_neg, Complex.exp_log (by exact_mod_cast ht'.ne'), mul_comm z (Complex.log _)]
      push_cast; ring
    have hprod : ∏ m ∈ Finset.range k, (z - 1 - (m : ℂ)) =
        ∏ m ∈ Finset.range k, (z - ((m + 1 : ℕ) : ℂ)) :=
      Finset.prod_congr rfl fun m _ ↦ by push_cast; ring
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, ih (z - 1),
      Finset.prod_range_succ', hprod,
      show z - 1 - (k : ℂ) = z - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    simp only [Nat.cast_zero, sub_zero]; ring

private lemma fourier_iteratedDeriv_compact {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) (ξ : ℝ) :
    𝓕 (iteratedDeriv k f) ξ = (2 * π * Complex.I * ξ) ^ k * 𝓕 f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcs : ∀ m : ℕ, HasCompactSupport (iteratedDeriv m f) := fun m ↦
      HasCompactSupport.of_support_subset_isCompact hc.isCompact fun u hu ↦
        by_contra fun hnot ↦ (Function.mem_support.mp hu) (by
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedDeriv_eq m,
            iteratedDeriv_const_zero])
    have hint : ∀ m : ℕ, Integrable (iteratedDeriv m f) volume := fun m ↦
      (hf.continuous_iteratedDeriv m (by simp)).integrable_of_hasCompactSupport (hcs m)
    have hdiff : Differentiable ℝ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
    rw [iteratedDeriv_succ, congrFun (Real.fourier_deriv (hint k) hdiff
      (by rw [← iteratedDeriv_succ]; exact hint (k + 1))) ξ, smul_eq_mul, ih, pow_succ']; ring

private lemma besselPotentialNorm_two_nat_le_of_compact {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    besselPotentialNorm 2 (k : ℝ) f ≤
      ENNReal.ofReal (Real.sqrt (2 ^ k)) *
        (eLpNorm f 2 volume + eLpNorm (iteratedDeriv k f) 2 volume) := by
  have hcs_dk : HasCompactSupport (iteratedDeriv k f) :=
    HasCompactSupport.of_support_subset_isCompact hc.isCompact fun u hu ↦
      by_contra fun hn ↦ (Function.mem_support.mp hu) (by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hn).iteratedDeriv_eq k, iteratedDeriv_const_zero])
  have hf_int : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  have hdk_int : Integrable (iteratedDeriv k f) volume :=
    (hf.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport hcs_dk
  rw [besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable (k : ℝ) hf_int,
    ← eLpNorm_fourier_two hf_int, ← eLpNorm_fourier_two hdk_int]
  have hbound (ξ : ℝ) : ‖((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) • 𝓕 f ξ‖ ≤
      Real.sqrt (2 ^ k) * (‖𝓕 f ξ‖ + ‖𝓕 (iteratedDeriv k f) ξ‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), fourier_iteratedDeriv_compact hf hc k ξ,
      norm_mul, norm_pow, show ‖(2 : ℂ) * π * Complex.I * ξ‖ = 2 * π * ‖ξ‖ by
        simp [abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_assoc]]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ k ≤ 2 ^ k * (1 + (2 * π * ‖ξ‖) ^ (2 * k)) := by
      rcases le_total ‖ξ‖ 1 with hle | hge
      · have h1 : (1 + ‖ξ‖ ^ 2) ^ k ≤ 2 ^ k := by
          calc (1 + ‖ξ‖ ^ 2) ^ k ≤ (1 + 1) ^ k := by gcongr; nlinarith [norm_nonneg ξ]
            _ = 2 ^ k := by norm_num
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖ξ‖) (2 * k),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      · calc (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 * ‖ξ‖ ^ 2) ^ k :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) k
          _ = 2 ^ k * ‖ξ‖ ^ (2 * k) := by rw [mul_pow, ← pow_mul]
          _ ≤ 2 ^ k * (2 * π * ‖ξ‖) ^ (2 * k) := by
              gcongr; nlinarith [Real.two_le_pi, norm_nonneg ξ]
          _ ≤ 2 ^ k * (1 + (2 * π * ‖ξ‖) ^ (2 * k)) := by gcongr; linarith
    have hsqrt : (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ Real.sqrt (2 ^ k) * (1 + (2 * π * ‖ξ‖) ^ k) := by
      have hsq1 : ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp
      have hsq2 : 2 ^ k * (1 + (2 * π * ‖ξ‖) ^ (2 * k)) ≤
          (Real.sqrt (2 ^ k) * (1 + (2 * π * ‖ξ‖) ^ k)) ^ 2 := by
        have h1 : (Real.sqrt (2 ^ k) * (1 + (2 * π * ‖ξ‖) ^ k)) ^ 2 =
            2 ^ k * (1 + (2 * π * ‖ξ‖) ^ k) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [h1, add_sq, one_pow, ← pow_mul, mul_comm k 2]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖ξ‖) k,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      exact le_of_sq_le_sq (hsq1 ▸ hpow.trans hsq2) (by positivity)
    calc _ ≤ Real.sqrt (2 ^ k) * (1 + (2 * π * ‖ξ‖) ^ k) * ‖𝓕 f ξ‖ := by gcongr
      _ = Real.sqrt (2 ^ k) * (‖𝓕 f ξ‖ + (2 * π * ‖ξ‖) ^ k * ‖𝓕 f ξ‖) := by ring
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) • 𝓕 f ξ) volume :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne').aestronglyMeasurable.smul
      hf_int.continuous_fourier.aestronglyMeasurable
  calc eLpNorm _ 2 volume
      ≤ eLpNorm (Real.sqrt (2 ^ k) • fun ξ : ℝ ↦ ‖𝓕 f ξ‖ + ‖𝓕 (iteratedDeriv k f) ξ‖) 2 volume :=
        eLpNorm_mono_real hmeas hbound
    _ = ENNReal.ofReal (Real.sqrt (2 ^ k)) *
          eLpNorm (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ + ‖𝓕 (iteratedDeriv k f) ξ‖) 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.sqrt (2 ^ k)) *
          (eLpNorm (𝓕 f) 2 volume + eLpNorm (𝓕 (iteratedDeriv k f)) 2 volume) := by
        gcongr; refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_norm (𝓕 f) hf_int.continuous_fourier.aestronglyMeasurable,
          eLpNorm_norm (𝓕 (iteratedDeriv k f)) hdk_int.continuous_fourier.aestronglyMeasurable]

private lemma norm_iteratedDeriv_cpow_imag_le {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (b : ℝ)
    (j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ (t : ℂ) ^ (b * Complex.I)) x‖ ≤
      (∏ m ∈ Finset.range j, (1 + (m : ℝ))) * a ^ (-(j : ℤ)) * (1 + |b|) ^ j := by
  have hxpos : 0 < x := lt_of_lt_of_le ha hax
  rw [iteratedDeriv_cpow_Ioi (b * Complex.I) j hxpos, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hxpos,
    show (b * Complex.I - (j : ℂ)).re = -(j : ℝ) by simp,
    show x ^ (-(j : ℝ)) = x ^ (-(j : ℤ)) by rw [← Real.rpow_intCast]; push_cast; rfl, norm_prod]
  have hxa : x ^ (-(j : ℤ)) ≤ a ^ (-(j : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hax _)
  have hprod : ∏ m ∈ Finset.range j, ‖b * Complex.I - (m : ℂ)‖ ≤
      (∏ m ∈ Finset.range j, (1 + (m : ℝ))) * (1 + |b|) ^ j := by
    calc ∏ m ∈ Finset.range j, ‖b * Complex.I - (m : ℂ)‖
        ≤ ∏ m ∈ Finset.range j, ((1 + (m : ℝ)) * (1 + |b|)) := by
          gcongr with m _
          have : ‖b * Complex.I - (m : ℂ)‖ ≤ |b| + (m : ℝ) :=
            (norm_sub_le _ _).trans (by simp [Complex.norm_real])
          nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) m]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  calc _ ≤ ((∏ m ∈ Finset.range j, (1 + (m : ℝ))) * (1 + |b|) ^ j) * a ^ (-(j : ℤ)) :=
        mul_le_mul hprod hxa (zpow_nonneg hxpos.le _) (by positivity)
    _ = _ := by ring

/-- **Imaginary-power cutoff Sobolev bound**: for `η ∈ C_c^∞((0, ∞))` and `β ≥ 0`,
`‖η(·) (t ·)^{ib}‖_{H^{β, 2}(ℝ)} ≤ C * (1 + |b|)^β` uniformly in `b ∈ ℝ` and `t > 0`. -/
theorem exists_besselPotentialNorm_two_mul_cpow_imag_le {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hpos : tsupport η ⊆ Ioi 0) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, ∀ t > 0,
      besselPotentialNorm 2 β (fun x : ℝ ↦ (η x : ℂ) * ((t * x : ℝ) : ℂ) ^ (b * Complex.I)) ≤
        ENNReal.ofReal (C * (1 + |b|) ^ β) := by
  obtain ⟨a, d, ha, -, hsub⟩ := tsupport_subset_Icc_of_compact_Ioi hc hpos
  let f : ℝ → ℝ → ℂ := fun b x ↦ (η x : ℂ) * (x : ℂ) ^ (b * Complex.I)
  have ht_eq (b : ℝ) {t : ℝ} (ht : 0 < t) :
      besselPotentialNorm 2 β (fun x : ℝ ↦ (η x : ℂ) * ((t * x : ℝ) : ℂ) ^ (b * Complex.I)) =
        besselPotentialNorm 2 β (f b) := by
    rw [show (fun x : ℝ ↦ (η x : ℂ) * ((t * x : ℝ) : ℂ) ^ (b * Complex.I)) =
        ((t : ℂ) ^ (b * Complex.I)) • f b from funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, f]
      by_cases hx : 0 < x
      · rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le hx.le]; ring
      · have hη0 : η x = 0 := by_contra fun hne ↦ hx (hpos (subset_tsupport _ hne))
        simp [hη0], besselPotentialNorm_smul one_le_two, ← ofReal_norm,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hf_smooth (b : ℝ) : ContDiff ℝ ∞ (f b) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : 0 < x
    · exact (Complex.ofRealCLM.contDiff.comp hη).contDiffAt.mul
        ((contDiffOn_cpow_imag_Ioi b).contDiffAt (Ioi_mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show x < a by linarith)] with y hy
      have : η y = 0 := by_contra fun h ↦ absurd (hsub (subset_tsupport _ h)).1 (not_le_of_gt hy)
      simp [f, this]
  have hf_cs (b : ℝ) : HasCompactSupport (f b) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      hsub (subset_tsupport _ fun h ↦ (Function.mem_support.mp hx) (by simp [f, h]))
  have hη_lp : MemLp (fun x : ℝ ↦ (η x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hη.continuous).memLp_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have hL2_0 (b : ℝ) : eLpNorm (f b) 2 volume = eLpNorm (fun x : ℝ ↦ (η x : ℂ)) 2 volume :=
    eLpNorm_congr_norm_ae (hf_smooth b).continuous.aestronglyMeasurable
      (Complex.continuous_ofReal.comp hη.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        by_cases hx : 0 < x
        · simp [f, Complex.norm_cpow_eq_rpow_re_of_pos hx]
        · have : η x = 0 := by_contra fun h ↦ hx (hpos (subset_tsupport _ h)); simp [f, this])
  let k : ℕ := ⌈β⌉₊
  choose M hM0 hM using fun m ↦ exists_bound_iteratedDeriv_of_compact
    (Complex.ofRealCLM.contDiff.comp hη) (hc.comp_left Complex.ofReal_zero) m
  let B : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i *
    ((∏ m ∈ Finset.range (k - i), (1 + (m : ℝ))) * a ^ (-((k - i : ℕ) : ℤ)))
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (zpow_nonneg ha.le _))
  let Ck : ℝ := max 1 (Real.sqrt (2 ^ k) * ((eLpNorm (fun x : ℝ ↦ (η x : ℂ)) 2 volume).toReal +
    B * Real.sqrt (volume.real (Icc a d))))
  have hk_bd (b : ℝ) :
      besselPotentialNorm 2 (k : ℝ) (f b) ≤ ENNReal.ofReal (Ck * (1 + |b|) ^ k) := by
    have hdk (x : ℝ) : ‖iteratedDeriv k (f b) x‖ ≤
        (Icc a d).indicator (fun _ ↦ B * (1 + |b|) ^ k) x := by
      by_cases hx : x ∈ Icc a d
      · rw [Set.indicator_of_mem hx]
        have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
        change ‖iteratedDeriv k (fun t : ℝ ↦ (Complex.ofRealCLM ∘ η) t *
          (t : ℂ) ^ (b * Complex.I)) x‖ ≤ _
        rw [iteratedDeriv_fun_mul ((Complex.ofRealCLM.contDiff.comp hη).contDiffAt.of_le (by simp))
          (((contDiffOn_cpow_imag_Ioi b).contDiffAt (Ioi_mem_nhds hxpos)).of_le (by simp))]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul]))
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hcp := norm_iteratedDeriv_cpow_imag_le ha hx.1 b (k - i)
        have h1b : (1 + |b|) ^ (k - i) ≤ (1 + |b|) ^ k :=
          pow_le_pow_right₀ (by linarith [abs_nonneg b]) (Nat.sub_le k i)
        calc (k.choose i : ℝ) * ‖iteratedDeriv i (Complex.ofRealCLM ∘ η) x‖ * _
            ≤ (k.choose i : ℝ) * M i *
                ((∏ m ∈ Finset.range (k - i), (1 + (m : ℝ))) * a ^ (-((k - i : ℕ) : ℤ)) *
                  (1 + |b|) ^ k) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hM i x) (Nat.cast_nonneg _))
                (hcp.trans (mul_le_mul_of_nonneg_left h1b (mul_nonneg
                  (Finset.prod_nonneg fun _ _ ↦ by positivity) (zpow_nonneg ha.le _))))
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hx]
        have hev : f b =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hsub h))] with y hy
          simp [f, hy]
        rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, norm_zero]
    have heLp_dk : eLpNorm (iteratedDeriv k (f b)) 2 volume ≤
        ENNReal.ofReal (B * (1 + |b|) ^ k * Real.sqrt (volume.real (Icc a d))) := by
      refine (eLpNorm_mono_real ((hf_smooth b).continuous_iteratedDeriv k
        (by simp)).aestronglyMeasurable hdk).trans_eq ?_
      rw [eLpNorm_indicator_const (μ := volume) (p := 2) measurableSet_Icc.nullMeasurableSet
          (by norm_num) (by norm_num), Real.eNorm_eq_ofReal (by positivity), Real.sqrt_eq_rpow,
        show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num, Measure.real,
        ← ENNReal.ofReal_toReal (by simp : volume (Icc a d) ≠ ⊤),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine (besselPotentialNorm_two_nat_le_of_compact (hf_smooth b) (hf_cs b) k).trans ?_
    rw [hL2_0 b, ← ENNReal.ofReal_toReal hη_lp.eLpNorm_ne_top]
    refine (show _ ≤ ENNReal.ofReal (Real.sqrt (2 ^ k)) *
        (ENNReal.ofReal (eLpNorm (fun x : ℝ ↦ (η x : ℂ)) 2 volume).toReal +
          ENNReal.ofReal (B * (1 + |b|) ^ k * Real.sqrt (volume.real (Icc a d)))) by
      gcongr).trans ?_
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1pow : 1 ≤ (1 + |b|) ^ k := one_le_pow₀ (by linarith [abs_nonneg b])
    calc _ ≤ Real.sqrt (2 ^ k) * (((eLpNorm (fun x : ℝ ↦ (η x : ℂ)) 2 volume).toReal +
            B * Real.sqrt (volume.real (Icc a d))) * (1 + |b|) ^ k) := by
          gcongr; nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x : ℝ ↦ (η x : ℂ)) 2 volume)]
      _ ≤ Ck * (1 + |b|) ^ k := by rw [← mul_assoc]; gcongr; exact le_max_right _ _
  let C0 : ℝ := max 1 (eLpNorm (fun x : ℝ ↦ (η x : ℂ)) 2 volume).toReal
  by_cases hβ0 : β = 0
  · subst hβ0; refine ⟨C0, by positivity, fun b t ht ↦ ?_⟩
    rw [ht_eq b ht, besselPotentialNorm_order_zero one_le_two, hL2_0 b, Real.rpow_zero, mul_one,
      ← ENNReal.ofReal_toReal hη_lp.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · have hk_pos : (0 : ℝ) < (k : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_ne hβ (Ne.symm hβ0)) (Nat.le_ceil β)
    let θ : ℝ := β / (k : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hk_pos).mpr (Nat.le_ceil β)
    refine ⟨Ck ^ θ * C0 ^ (1 - θ), by positivity, fun b t ht ↦ ?_⟩
    rw [ht_eq b ht]
    have hβ_eq : θ * (k : ℝ) + (1 - θ) * 0 = β := by simp [θ, div_mul_cancel₀ _ hk_pos.ne']
    have hint := besselPotentialNorm_two_interp_le (β₀ := 0) (β₁ := (k : ℝ)) hθ0 hθ1
      ((hf_smooth b).continuous.integrable_of_hasCompactSupport (hf_cs b))
    rw [hβ_eq] at hint
    have h0bd : besselPotentialNorm 2 0 (f b) ≤ ENNReal.ofReal C0 := by
      rw [besselPotentialNorm_order_zero one_le_two, hL2_0 b,
        ← ENNReal.ofReal_toReal hη_lp.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc besselPotentialNorm 2 β (f b)
        ≤ (ENNReal.ofReal (Ck * (1 + |b|) ^ k)) ^ θ * (ENNReal.ofReal C0) ^ (1 - θ) :=
          hint.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hk_bd b) hθ0)
            (ENNReal.rpow_le_rpow h0bd (sub_nonneg.mpr hθ1)))
      _ = ENNReal.ofReal ((Ck * (1 + |b|) ^ k) ^ θ * C0 ^ (1 - θ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hθ1),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (Ck ^ θ * C0 ^ (1 - θ) * (1 + |b|) ^ β) := by
          congr 1; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) θ,
            show θ * (k : ℝ) = β by simp [θ, div_mul_cancel₀ _ hk_pos.ne']]; ring

/-- Positivity witness (Erratum 6): for any nonzero continuous real function `η` and `β ≥ 0`,
`besselPotentialNorm 2 β (fun x ↦ (η x : ℂ)) > 0`. -/
theorem besselPotentialNorm_two_ofReal_pos {η : ℝ → ℝ} (hη : Continuous η) (hne : η ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    0 < besselPotentialNorm 2 β (fun x : ℝ ↦ (η x : ℂ)) := by
  refine lt_of_lt_of_le ?_ (besselPotentialNorm_two_mono hβ (fun x : ℝ ↦ (η x : ℂ)))
  rw [besselPotentialNorm_order_zero one_le_two]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, η x₀ ≠ 0 := Function.ne_iff.mp hne
  have hpos : 0 < |η x₀| := abs_pos.mpr hx₀
  have hopen : IsOpen {x : ℝ | |η x₀| / 2 < |η x|} :=
    isOpen_lt continuous_const (continuous_abs.comp hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ (by change |η x₀| / 2 < |η x₀|; linarith)
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hae := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h0
  have hsub : ball x₀ δ ⊆ {x : ℝ | (η x : ℂ) ≠ 0} := fun x hx h ↦ by
    have h1 : |η x₀| / 2 < |η x| := hball hx
    rw [Complex.ofReal_eq_zero.mp h, abs_zero] at h1; linarith
  exact (by simp [Real.volume_ball, hδ] : 0 < volume (ball x₀ δ)).ne'
    (measure_mono_null hsub hae)

/-- Refutation of the sharp-paper Erratum 6 claim `‖η(·) (t ·)^{ib}‖_{H^{β,2}} ≤ C |b|^β` at `b = 0`
for `β > 0` and any nonzero continuous `η`. -/
theorem not_besselPotentialNorm_two_mul_cpow_imag_le_abs_rpow {η : ℝ → ℝ} (hη : Continuous η)
    (hne : η ≠ 0) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    ¬ ∃ C : ℝ, ∀ b : ℝ,
      besselPotentialNorm 2 β (fun x : ℝ ↦ (η x : ℂ) * ((t * x : ℝ) : ℂ) ^ (b * Complex.I)) ≤
        ENNReal.ofReal (C * |b| ^ β) := by
  rintro ⟨C, hC⟩
  have h0 := hC 0
  have hfn : (fun x : ℝ ↦ (η x : ℂ) * ((t * x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ (η x : ℂ) := funext fun x ↦ by simp
  rw [hfn, abs_zero, Real.zero_rpow hβ.ne', mul_zero, ENNReal.ofReal_zero] at h0
  exact not_le_of_gt (besselPotentialNorm_two_ofReal_pos hη hne hβ.le) h0

end ImaginaryPowerCutoff


end TemperedDistribution
