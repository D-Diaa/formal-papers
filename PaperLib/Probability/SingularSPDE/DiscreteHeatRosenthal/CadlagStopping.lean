module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Probability.Process.HittingTime
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping

/-!
# Dyadic Kernel Partitions, Càdlàg Integration by Parts, and Lattice Exit-Time Stopping

This module develops deterministic dyadic-partition integration by parts and jump bounds for càdlàg
lattice paths on $[a, b] \times \mathbb{Z}$, together with the open-threshold spatial box exit time
`ProbabilityTheory.DiscreteHeat.latticeExitTime`, left-limit overshoot jump bounds, stopping-time
measurability under right-continuous filtrations, and optional stopping for right-continuous $L^p$
martingales ($1 \le p \le \infty$).

## Main declarations

* `ProbabilityTheory.DiscreteHeat.dyadicGridPoint`,
  `ProbabilityTheory.DiscreteHeat.latticeBox`,
  `ProbabilityTheory.DiscreteHeat.dyadicKernelSum`,
  `ProbabilityTheory.DiscreteHeat.pathwiseKernelIntegral`: dyadic time partitions on $[a, b]$,
  symmetric lattice boxes $[-L, L] \cap \mathbb{Z}$, discrete dyadic kernel sums, and the
  integration-by-parts pathwise stochastic integral functional.
* `ProbabilityTheory.DiscreteHeat.intervalIntegrable_deriv_mul_sub_of_isCadlag`,
  `ProbabilityTheory.DiscreteHeat.tendsto_dyadicKernelSum_pathwiseKernelIntegral`,
  `ProbabilityTheory.DiscreteHeat.tendsto_subseq_Iio_leftLim`,
  `ProbabilityTheory.DiscreteHeat.nhdsWithin_Iio_inter_Icc_neBot`,
  `ProbabilityTheory.DiscreteHeat.eventually_max_dyadic_increment_le_of_isCadlag`,
  `ProbabilityTheory.DiscreteHeat.eventually_sup_dyadic_increment_pow_le_of_isCadlag`: pathwise
  convergence of dyadic kernel sums, left-limit filter helpers, and dyadic-mesh jump control for
  càdlàg paths.
* `ProbabilityTheory.DiscreteHeat.latticeExitTime`,
  `ProbabilityTheory.DiscreteHeat.isCadlag_stopped_Icc`,
  `ProbabilityTheory.DiscreteHeat.abs_stopped_jump_le_of_leftLim_bound`,
  `ProbabilityTheory.DiscreteHeat.eventually_latticeExitTime_eq_right_of_isCadlag`,
  `ProbabilityTheory.DiscreteHeat.isStoppingTime_latticeExitTime`,
  `ProbabilityTheory.DiscreteHeat.martingaleOn_stopped_of_rightContinuous_memLp`: open-threshold
  box exit times, overshoot jump bounds, stopping-time measurability, and optional stopping for
  right-continuous $L^p$ martingales ($1 \le p \le \infty$).
* `ProbabilityTheory.DiscreteHeat.exists_nontrivial_deterministic_cadlag_kernel_witness`:
  concrete deterministic jump-path non-vacuity witness on $[0, 1]$.
-/

public section

open Filter Set MeasureTheory TopologicalSpace Bornology
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.DiscreteHeat

/-! ### Part 1: Dyadic partitions on `[a, b]` and lattice boxes `[-L, L] ∩ ℤ` -/

section GridAndBoxes

/-- The $k$-th point $a + (k / 2^n)(b - a)$ of the level-$n$ dyadic partition of $[a, b]$. -/
noncomputable def dyadicGridPoint (a b : ℝ) (n k : ℕ) : ℝ :=
  a + ((k : ℝ) / (2 : ℝ) ^ n) * (b - a)

/-- Definitional formula for `dyadicGridPoint`. -/
theorem dyadicGridPoint_def (a b : ℝ) (n k : ℕ) :
    dyadicGridPoint a b n k = a + ((k : ℝ) / (2 : ℝ) ^ n) * (b - a) := (rfl)

/-- At index $k = 0$, `dyadicGridPoint` equals the left endpoint $a$. -/
@[simp, grind =]
theorem dyadicGridPoint_zero (a b : ℝ) (n : ℕ) : dyadicGridPoint a b n 0 = a := by
  simp [dyadicGridPoint_def]

/-- At index $k = 2^n$, `dyadicGridPoint` equals the right endpoint $b$. -/
@[simp, grind =]
theorem dyadicGridPoint_two_pow (a b : ℝ) (n : ℕ) : dyadicGridPoint a b n (2 ^ n) = b := by
  rw [dyadicGridPoint_def, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), one_mul,
    add_sub_cancel]

/-- For $a \le b$ and $k \le 2^n$, `dyadicGridPoint a b n k` lies in `Set.Icc a b`. -/
theorem dyadicGridPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicGridPoint a b n k ∈ Icc a b := by
  rw [dyadicGridPoint_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdiv_le : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hba),
    by nlinarith [mul_le_of_le_one_left hba hdiv_le]⟩

/-- For $a \le b$, `dyadicGridPoint a b n` is monotone in the grid index $k$. -/
theorem monotone_dyadicGridPoint {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (dyadicGridPoint a b n) := fun _ _ hij ↦
  add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)) (sub_nonneg.mpr hab)) a

/-- Consecutive grid spacing `dyadicGridPoint a b n (k + 1) - dyadicGridPoint a b n k`. -/
theorem dyadicGridPoint_sub_prev (a b : ℝ) (n k : ℕ) :
    dyadicGridPoint a b n (k + 1) - dyadicGridPoint a b n k = (b - a) / (2 : ℝ) ^ n := by
  rw [dyadicGridPoint_def, dyadicGridPoint_def, Nat.cast_add, Nat.cast_one]; field_simp; ring

/-- Refining from level $n$ to level $n + 1$ doubles the index. -/
theorem dyadicGridPoint_refine (a b : ℝ) (n k : ℕ) :
    dyadicGridPoint a b (n + 1) (2 * k) = dyadicGridPoint a b n k := by
  rw [dyadicGridPoint_def, dyadicGridPoint_def, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  congr 2; exact mul_div_mul_left (k : ℝ) ((2 : ℝ) ^ n) two_ne_zero

/-- Symmetric finite integer box `[-L, L] ∩ ℤ`. -/
def latticeBox (L : ℕ) : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)

/-- Definitional formula for `latticeBox`. -/
theorem latticeBox_def (L : ℕ) : latticeBox L = Finset.Icc (-(L : ℤ)) (L : ℤ) := (rfl)

/-- Membership in `latticeBox L` is equivalent to `|y| ≤ (L : ℤ)`. -/
@[simp, grind =]
theorem mem_latticeBox {L : ℕ} {y : ℤ} : y ∈ latticeBox L ↔ |y| ≤ (L : ℤ) := by
  rw [latticeBox_def, Finset.mem_Icc, abs_le]

/-- `latticeBox` is monotone with respect to box radius $L$. -/
theorem latticeBox_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : latticeBox L₁ ⊆ latticeBox L₂ :=
  fun _ hy ↦ mem_latticeBox.mpr ((mem_latticeBox.mp hy).trans (Int.ofNat_le.mpr h))

/-- Any integer $y$ with $|y| \le L$ belongs to `latticeBox L`. -/
theorem mem_latticeBox_of_le {L : ℕ} {y : ℤ} (hy : |y| ≤ (L : ℤ)) : y ∈ latticeBox L :=
  mem_latticeBox.mpr hy

/-- Level-$n$ left-endpoint dyadic Riemann–Stieltjes sum up to step $k$. -/
noncomputable def dyadicKernelSum (a b : ℝ) (n : ℕ) (S : Finset ℤ)
    (K : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ∑ y ∈ S,
    K (dyadicGridPoint a b n j) y *
      (M (dyadicGridPoint a b n (j + 1)) y - M (dyadicGridPoint a b n j) y)

/-- Definitional formula for `dyadicKernelSum`. -/
theorem dyadicKernelSum_def (a b : ℝ) (n : ℕ) (S : Finset ℤ)
    (K : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) (k : ℕ) :
    dyadicKernelSum a b n S K M k =
      ∑ j ∈ Finset.range k, ∑ y ∈ S,
        K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y - M (dyadicGridPoint a b n j) y) := (rfl)

/-- At step $k = 0$, `dyadicKernelSum` vanishes. -/
@[simp, grind =]
theorem dyadicKernelSum_zero (a b : ℝ) (n : ℕ) (S : Finset ℤ)
    (K : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) : dyadicKernelSum a b n S K M 0 = 0 := by
  simp [dyadicKernelSum_def]

/-- One-step recurrence for `dyadicKernelSum` at $k + 1$. -/
theorem dyadicKernelSum_succ (a b : ℝ) (n : ℕ) (S : Finset ℤ)
    (K : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) (k : ℕ) :
    dyadicKernelSum a b n S K M (k + 1) =
      dyadicKernelSum a b n S K M k +
        ∑ y ∈ S, K (dyadicGridPoint a b n k) y *
          (M (dyadicGridPoint a b n (k + 1)) y - M (dyadicGridPoint a b n k) y) := by
  rw [dyadicKernelSum_def, Finset.sum_range_succ, ← dyadicKernelSum_def]

/-- Pathwise integration-by-parts stochastic integral functional over a finite box $S \subseteq
\mathbb{Z}$. -/
noncomputable def pathwiseKernelIntegral (a b : ℝ) (S : Finset ℤ)
    (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) : ℝ :=
  ∑ y ∈ S, (K b y * (M b y - M a y) - ∫ u in a..b, K' u y * (M u y - M a y))

/-- Definitional formula for `pathwiseKernelIntegral`. -/
theorem pathwiseKernelIntegral_def (a b : ℝ) (S : Finset ℤ)
    (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) :
    pathwiseKernelIntegral a b S K K' M =
      ∑ y ∈ S, (K b y * (M b y - M a y) - ∫ u in a..b, K' u y * (M u y - M a y)) := (rfl)

/-- Over the empty spatial set, `pathwiseKernelIntegral` vanishes. -/
@[simp, grind =]
theorem pathwiseKernelIntegral_empty (a b : ℝ) (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) :
    pathwiseKernelIntegral a b ∅ K K' M = 0 := by
  simp [pathwiseKernelIntegral_def]

/-- When $a = b$, `pathwiseKernelIntegral` vanishes identically. -/
@[simp]
theorem pathwiseKernelIntegral_same (a : ℝ) (S : Finset ℤ)
    (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → ℝ) :
    pathwiseKernelIntegral a a S K K' M = 0 := by
  simp [pathwiseKernelIntegral_def]

/-- Additivity of `pathwiseKernelIntegral` in the path $M$ when the time-derivative products are
interval integrable on $[a, b]$. -/
theorem pathwiseKernelIntegral_add_right (a b : ℝ) (S : Finset ℤ)
    (K K' : ℝ → ℤ → ℝ) (M₁ M₂ : ℝ → ℤ → ℝ)
    (hint₁ : ∀ y ∈ S, IntervalIntegrable (fun u ↦ K' u y * (M₁ u y - M₁ a y)) volume a b)
    (hint₂ : ∀ y ∈ S, IntervalIntegrable (fun u ↦ K' u y * (M₂ u y - M₂ a y)) volume a b) :
    pathwiseKernelIntegral a b S K K' (M₁ + M₂) =
      pathwiseKernelIntegral a b S K K' M₁ + pathwiseKernelIntegral a b S K K' M₂ := by
  simp only [pathwiseKernelIntegral_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hfun : (fun u ↦ K' u y * (M₁ u y + M₂ u y - (M₁ a y + M₂ a y))) =
      fun u ↦ K' u y * (M₁ u y - M₁ a y) + K' u y * (M₂ u y - M₂ a y) := by ext u; ring
  rw [hfun, intervalIntegral.integral_add (hint₁ y hy) (hint₂ y hy)]; ring

end GridAndBoxes

/-! ### Part 2: Deterministic càdlàg pathwise limit and jump control along dyadic partitions -/

section DeterministicCadlag

private lemma sum_by_parts_dyadic (f g : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j * (g (j + 1) - g j) =
      f N * (g N - g 0) - ∑ j ∈ Finset.range N, (f (j + 1) - f j) * (g (j + 1) - g 0) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private noncomputable def dyadicCeilGrid (a b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if u ≤ a then a else if b ≤ u then b
  else dyadicGridPoint a b n ⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊

private lemma dyadicCeilGrid_eq_on_Ioc {a b : ℝ} (hab : a < b) (n : ℕ) {j : ℕ} (hj : j < 2 ^ n)
    {u : ℝ} (hu : u ∈ Ioc (dyadicGridPoint a b n j) (dyadicGridPoint a b n (j + 1))) :
    dyadicCeilGrid a b n u = dyadicGridPoint a b n (j + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hua : a < u := (dyadicGridPoint_mem_Icc hab.le hj.le).1.trans_lt hu.1
  rcases eq_or_lt_of_le (hu.2.trans (dyadicGridPoint_mem_Icc hab.le (Nat.succ_le_of_lt hj)).2)
    with hub | hub_lt
  · have hb_eq : dyadicGridPoint a b n (j + 1) = b :=
      le_antisymm (dyadicGridPoint_mem_Icc hab.le (Nat.succ_le_of_lt hj)).2 (hub ▸ hu.2)
    rw [hub, hb_eq]; simp only [dyadicCeilGrid, not_le.mpr hab, ↓reduceIte, le_refl]
  · simp only [dyadicCeilGrid, not_le.mpr hua, not_le.mpr hub_lt, ↓reduceIte]
    have hgt : (j : ℝ) < (u - a) / (b - a) * (2 : ℝ) ^ n := by
      have h1 : ((j : ℝ) / (2 : ℝ) ^ n) * (b - a) < u - a := by
        linarith [hu.1, dyadicGridPoint_def a b n j]
      have h2 := (div_lt_div_iff_of_pos_right hba).mpr h1
      rw [mul_div_cancel_right₀ _ hba.ne'] at h2; exact (div_lt_iff₀ h2n).mp h2
    have hle : (u - a) / (b - a) * (2 : ℝ) ^ n ≤ ((j + 1 : ℕ) : ℝ) := by
      have h1 : u - a ≤ (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a) := by
        linarith [hu.2, dyadicGridPoint_def a b n (j + 1)]
      have h2 := div_le_div_of_nonneg_right h1 hba.le
      rw [mul_div_cancel_right₀ _ hba.ne'] at h2; exact (le_div_iff₀ h2n).mp h2
    exact congrArg (dyadicGridPoint a b n)
      (le_antisymm (Nat.ceil_le.mpr hle) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr hgt)))

private lemma dyadicCeilGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (u : ℝ) :
    dyadicCeilGrid a b n u ∈ Icc a b := by
  dsimp only [dyadicCeilGrid]
  split_ifs with hua hub
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · push Not at hua hub
    refine dyadicGridPoint_mem_Icc hab (Nat.ceil_le.mpr ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (sub_pos.mpr (hua.trans hub))).mpr (by linarith))

private lemma le_dyadicCeilGrid {a b : ℝ} (hab : a < b) (n : ℕ) {u : ℝ} (hu : u ∈ Icc a b) :
    u ≤ dyadicCeilGrid a b n u := by
  dsimp only [dyadicCeilGrid]
  split_ifs with hua hub
  · exact (le_antisymm hua hu.1).le
  · exact (le_antisymm hu.2 hub).le
  · push Not at hua hub
    have hba : 0 < b - a := sub_pos.mpr hab
    have hmul := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
        (Nat.le_ceil ((u - a) / (b - a) * (2 : ℝ) ^ n))) hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul; rw [dyadicGridPoint_def]; linarith

private lemma dyadicCeilGrid_sub_le {a b : ℝ} (hab : a < b) (n : ℕ) {u : ℝ} (hu : u ∈ Icc a b) :
    dyadicCeilGrid a b n u - u ≤ (b - a) / (2 : ℝ) ^ n := by
  dsimp only [dyadicCeilGrid]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  split_ifs with hua hub
  · rw [le_antisymm hua hu.1, sub_self]; positivity
  · rw [le_antisymm hu.2 hub, sub_self]; positivity
  · push Not at hua hub
    have hlt : (⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊ : ℝ) <
        ((u - a) / (b - a) + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (u - a) / (b - a) * (2 : ℝ) ^ n)
      rw [add_mul, one_div_mul_cancel h2n.ne']; linarith
    have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ h2n).mpr hlt) hba
    rw [add_mul, div_mul_cancel₀ _ hba.ne', one_div_mul_eq_div] at hmul
    rw [dyadicGridPoint_def]; linarith

private lemma measurable_comp_dyadicCeilGrid (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    Measurable (fun u : ℝ ↦ f (dyadicCeilGrid a b n u)) := by
  have hfn : (fun u : ℝ ↦ f (dyadicCeilGrid a b n u)) =
      fun u ↦ if u ≤ a then f a else if b ≤ u then f b
        else f (dyadicGridPoint a b n ⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊) := by
    ext u; dsimp only [dyadicCeilGrid]; split_ifs <;> rfl
  rw [hfn]
  refine Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Ici measurable_const ?_)
  have hceil : Measurable (Nat.ceil : ℝ → ℕ) := measurable_to_countable' fun m ↦ by
    rcases m with _ | m
    · rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Iic 0 by ext x; simp]; exact measurableSet_Iic
    · have hm : (Nat.ceil : ℝ → ℕ) ⁻¹' {m + 1} = Ioc (m : ℝ) ((m : ℝ) + 1) := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_Ioc]
        exact ⟨fun h ↦ ⟨Nat.lt_ceil.mp (h ▸ Nat.lt_succ_self m),
          by simpa [Nat.cast_add, Nat.cast_one] using Nat.ceil_le.mp h.le⟩,
          fun ⟨h1, h2⟩ ↦ le_antisymm
            (Nat.ceil_le.mpr (by simpa [Nat.cast_add, Nat.cast_one] using h2))
            (Nat.succ_le_of_lt (Nat.lt_ceil.mpr h1))⟩
      rw [hm]; exact measurableSet_Ioc
  exact (measurable_of_countable fun k : ℕ ↦ f (dyadicGridPoint a b n k)).comp
    (hceil.comp (((measurable_id.sub_const a).div_const (b - a)).mul_const ((2 : ℝ) ^ n)))

private lemma exists_abs_le_of_isCadlag_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc a b, |f u| ≤ C := by
  obtain ⟨R, hR⟩ := (isBounded_image_of_isCadlag_of_isCompact hf isCompact_univ).subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun u hu ↦ ?_⟩
  have hmem := hR ⟨⟨u, hu⟩, mem_univ _, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact hmem.trans (le_max_left R 0)

private lemma tendsto_comp_dyadicCeilGrid_of_isCadlag {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {u : ℝ} (hu : u ∈ Icc a b) :
    Tendsto (fun n ↦ f (dyadicCeilGrid a b n u)) atTop (𝓝 (f u)) := by
  rcases eq_or_lt_of_le hu.2 with rfl | _
  · exact tendsto_const_nhds.congr fun n ↦ by
      dsimp only [dyadicCeilGrid]
      rw [ite_eq_right (not_le.mpr hab), ite_eq_left le_rfl]
  · let t : Icc a b := ⟨u, hu⟩
    have hupper : Tendsto (fun n : ℕ ↦ u + (b - a) / (2 : ℝ) ^ n) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).add
        ((tendsto_const_nhds (x := b - a)).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous t)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_subtype_rng.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
            (fun n ↦ le_dyadicCeilGrid hab n hu)
            (fun n ↦ by linarith [dyadicCeilGrid_sub_le hab n hu])),
         .of_forall fun n ↦ show (⟨dyadicCeilGrid a b n u, dyadicCeilGrid_mem_Icc hab.le n u⟩ :
           Icc a b) ∈ Ici t from le_dyadicCeilGrid hab n hu⟩)

private lemma aestronglyMeasurable_Icc_of_isCadlag {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [← aestronglyMeasurable_indicator_iff measurableSet_Icc]
    have hcongr : (Icc a a).indicator f = (Icc a a).indicator (fun _ ↦ f a) := by
      ext u; by_cases hu : u ∈ Icc a a
      · rw [indicator_of_mem hu, indicator_of_mem hu, le_antisymm hu.2 hu.1]
      · rw [indicator_of_notMem hu, indicator_of_notMem hu]
    exact hcongr ▸ aestronglyMeasurable_const.indicator measurableSet_Icc
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n u ↦ f (dyadicCeilGrid a b n u))
      (fun n ↦ (measurable_comp_dyadicCeilGrid a b n f).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact tendsto_comp_dyadicCeilGrid_of_isCadlag hlt hf hu

/-- Every càdlàg function `M : ℝ → ℝ` on `[a, b]` (`a ≤ b`) is bounded and measurable on `[a, b]`,
so `u ↦ K' u * (M u - M a)` is interval integrable on `[a, b]` against any continuous `K'`. -/
theorem intervalIntegrable_deriv_mul_sub_of_isCadlag {a b : ℝ} (hab : a ≤ b)
    {K' M : ℝ → ℝ} (hK' : ContinuousOn K' (Icc a b))
    (hM : IsCadlag (fun t : Icc a b ↦ M t.1)) :
    IntervalIntegrable (fun u ↦ K' u * (M u - M a)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨CM, _, hCM⟩ := exists_abs_le_of_isCadlag_Icc hM
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK'
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := max CK 0 * (2 * CM)))
    ((hK'.aestronglyMeasurable measurableSet_Icc).mul
      ((aestronglyMeasurable_Icc_of_isCadlag hab hM).sub aestronglyMeasurable_const)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((Real.norm_eq_abs _ ▸ hCK u hu).trans (le_max_left _ _))
    (by linarith [abs_sub (M u) (M a), hCM a ⟨le_rfl, hab⟩, hCM u hu])
    (abs_nonneg _) (le_max_right _ _)

/-- **Pathwise convergence of dyadic kernel sums to `pathwiseKernelIntegral`**: for $a \le b$, a
finite box $S \subseteq \mathbb{Z}$, $C^1$ kernels $(K, K')$ on $[a, b]$, and any càdlàg lattice
path $M$ on $[a, b] \times S$, `dyadicKernelSum a b n S K M (2 ^ n)` converges to
`pathwiseKernelIntegral a b S K K' M` as $n \to \infty$. -/
theorem tendsto_dyadicKernelSum_pathwiseKernelIntegral {a b : ℝ} (hab : a ≤ b)
    (S : Finset ℤ) {K K' M : ℝ → ℤ → ℝ}
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hM : ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y)) :
    Tendsto (fun n ↦ dyadicKernelSum a b n S K M (2 ^ n)) atTop
      (𝓝 (pathwiseKernelIntegral a b S K K' M)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [pathwiseKernelIntegral_same]
    exact tendsto_const_nhds.congr fun n ↦ by simp [dyadicKernelSum_def, dyadicGridPoint_def]
  · simp_rw [dyadicKernelSum_def, Finset.sum_comm (s := Finset.range (2 ^ _)) (t := S),
      pathwiseKernelIntegral_def]
    refine tendsto_finsetSum S fun y hy ↦ ?_
    have hftc : ∀ n : ℕ, ∀ j < 2 ^ n,
        K (dyadicGridPoint a b n (j + 1)) y - K (dyadicGridPoint a b n j) y =
          ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1), K' u y := fun n j hj ↦ by
      have hsub : Icc (dyadicGridPoint a b n j) (dyadicGridPoint a b n (j + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (dyadicGridPoint_mem_Icc hlt.le hj.le).1
          (dyadicGridPoint_mem_Icc hlt.le (Nat.succ_le_of_lt hj)).2
      have hle := monotone_dyadicGridPoint hlt.le n (Nat.le_succ j)
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle
        (ContinuousOn.mono (fun u hu ↦ (hK y hy u hu).continuousWithinAt) hsub) (fun u hu ↦ ?_)
        ((hK' y hy).mono (uIcc_of_le hle ▸ hsub)).intervalIntegrable
      exact (hK y hy u (hsub (Ioo_subset_Icc_self hu))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo a b, isOpen_Ioo,
          ⟨(dyadicGridPoint_mem_Icc hlt.le hj.le).1.trans_lt hu.1,
           hu.2.trans_le (dyadicGridPoint_mem_Icc hlt.le (Nat.succ_le_of_lt hj)).2⟩,
          fun z hz ↦ Ioo_subset_Icc_self hz.1⟩)
    have hsbp : ∀ n : ℕ, ∑ j ∈ Finset.range (2 ^ n),
        K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y - M (dyadicGridPoint a b n j) y) =
        K b y * (M b y - M a y) -
          ∫ u in a..b, K' u y * (M (dyadicCeilGrid a b n u) y - M a y) := fun n ↦ by
      have hp := sum_by_parts_dyadic (fun j ↦ K (dyadicGridPoint a b n j) y)
        (fun j ↦ M (dyadicGridPoint a b n j) y) (2 ^ n)
      rw [dyadicGridPoint_two_pow, dyadicGridPoint_zero] at hp; rw [hp]; congr 1
      have hstep : ∀ j < 2 ^ n, IntervalIntegrable
          (fun u ↦ K' u y * (M (dyadicCeilGrid a b n u) y - M a y)) volume
          (dyadicGridPoint a b n j) (dyadicGridPoint a b n (j + 1)) := fun j hj ↦ by
        have hle := monotone_dyadicGridPoint hlt.le n (Nat.le_succ j)
        have hsub : Icc (dyadicGridPoint a b n j) (dyadicGridPoint a b n (j + 1)) ⊆ Icc a b :=
          Icc_subset_Icc (dyadicGridPoint_mem_Icc hlt.le hj.le).1
            (dyadicGridPoint_mem_Icc hlt.le (Nat.succ_le_of_lt hj)).2
        have hint_c : IntervalIntegrable
            (fun u ↦ K' u y * (M (dyadicGridPoint a b n (j + 1)) y - M a y)) volume
            (dyadicGridPoint a b n j) (dyadicGridPoint a b n (j + 1)) :=
          ((hK' y hy).mono (uIcc_of_le hle ▸ hsub)).intervalIntegrable.mul_const _
        refine hint_c.congr_ae ?_
        rw [uIoc_of_le hle]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [dyadicCeilGrid_eq_on_Ioc hlt n hj hu]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals hstep
      rw [dyadicGridPoint_zero, dyadicGridPoint_two_pow] at hadj; rw [← hadj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hcongr : ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
            K' u y * (M (dyadicCeilGrid a b n u) y - M a y) =
          ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
            K' u y * (M (dyadicGridPoint a b n (j + 1)) y - M a y) :=
        intervalIntegral.integral_congr_ae (by
          rw [uIoc_of_le (monotone_dyadicGridPoint hlt.le n (Nat.le_succ j))]
          exact .of_forall fun u hu ↦ by rw [dyadicCeilGrid_eq_on_Ioc hlt n hj' hu])
      rw [hcongr, intervalIntegral.integral_mul_const, ← hftc n j hj']
    simp_rw [hsbp]
    refine tendsto_const_nhds.sub ?_
    simp_rw [intervalIntegral.integral_of_le hlt.le]
    obtain ⟨CM, _, hCM⟩ := exists_abs_le_of_isCadlag_Icc (f := fun u ↦ M u y) (hM y hy)
    obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK' y hy)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max CK 0 * (2 * CM))
      (fun n ↦ (((hK' y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        (((measurable_comp_dyadicCeilGrid a b n fun v ↦ M v y).aestronglyMeasurable).sub
          aestronglyMeasurable_const))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        ((Real.norm_eq_abs _ ▸ hCK u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
        (by linarith [abs_sub (M (dyadicCeilGrid a b n u) y) (M a y), hCM a ⟨le_rfl, hlt.le⟩,
          hCM _ (dyadicCeilGrid_mem_Icc hlt.le n u)]) (abs_nonneg _) (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact tendsto_const_nhds.mul
        ((tendsto_comp_dyadicCeilGrid_of_isCadlag hlt (f := fun v ↦ M v y)
          (hM y hy) (Ioc_subset_Icc_self hu)).sub tendsto_const_nhds)

/-- Every càdlàg real function $f$ on $[a, b]$ admits a finite left limit along
`𝓝[Iio τ ∩ Icc a b] τ` at every $\tau \in (a, b]$. -/
theorem tendsto_subseq_Iio_leftLim {a b τ : ℝ} (hτ : τ ∈ Ioc a b) {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    ∃ l : ℝ, Tendsto f (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT ⟨τ, Ioc_subset_Icc_self hτ⟩
  refine ⟨l, fun V hV ↦ ?_⟩
  obtain ⟨U, hU_open, hτ'_U, hU_sub⟩ := mem_nhdsWithin.mp (hl hV)
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  exact mem_nhdsWithin.mpr ⟨W, hW_open, hτ'_U,
    fun u ⟨huW, hult, huIcc⟩ ↦ hU_sub (a := ⟨u, huIcc⟩) ⟨huW, hult⟩⟩

/-- For every $\tau \in (a, b]$, the left-hand punctured filter `𝓝[Iio τ ∩ Icc a b] τ` is
nontrivial (`Filter.NeBot`). -/
theorem nhdsWithin_Iio_inter_Icc_neBot {a b τ : ℝ} (hτ : τ ∈ Ioc a b) :
    (𝓝[Iio τ ∩ Icc a b] τ).NeBot := by
  have heq : Iio τ ∩ Icc a b = Ico a τ := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hτ.2⟩⟩
  rw [heq]
  exact mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hτ.1.ne]; exact ⟨hτ.1.le, le_rfl⟩)

/-- **Deterministic dyadic-mesh jump bound for càdlàg lattice paths**: if $K(\cdot, y)$ is
continuous on $[a, b]$ and $M(\cdot, y)$ is càdlàg on $[a, b]$ for every $y \in S$, and every
combined spatial jump on $(a, b]$ has magnitude at most $B \ge 0$, then for every $\varepsilon > 0$,
eventually as $n \to \infty$ every dyadic step increment has magnitude at most $B + \varepsilon$. -/
theorem eventually_max_dyadic_increment_le_of_isCadlag {a b B ε : ℝ} (hab : a ≤ b)
    (hB : 0 ≤ B) (hε : 0 < ε) (S : Finset ℤ) {K M : ℝ → ℤ → ℝ}
    (hK : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b))
    (hM : ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y))
    (hjump : ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y - mLeft y)| ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ j < 2 ^ n,
      |∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y - M (dyadicGridPoint a b n j) y)| ≤ B + ε := by
  by_contra hnot
  obtain ⟨nk, hnk_mono, hnk_bad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  choose jk hjk_lt hjk_gt using fun k ↦ by have hk := hnk_bad k; push Not at hk; exact hk
  let u0 : ℕ → ℝ := fun k ↦ dyadicGridPoint a b (nk k) (jk k)
  let u1 : ℕ → ℝ := fun k ↦ dyadicGridPoint a b (nk k) (jk k + 1)
  have hu0_mem : ∀ k, u0 k ∈ Icc a b := fun k ↦ dyadicGridPoint_mem_Icc hab (hjk_lt k).le
  have hu1_mem : ∀ k, u1 k ∈ Icc a b := fun k ↦
    dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt (hjk_lt k))
  obtain ⟨τ, hτ_mem, φ, hφ_mono, hu0_tend⟩ := isCompact_Icc.tendsto_subseq hu0_mem
  have hu1_tend : Tendsto (u1 ∘ φ) atTop (𝓝 τ) := by
    have hdiff : Tendsto (fun k ↦ u1 (φ k) - u0 (φ k)) atTop (𝓝 0) := by
      simp_rw [u1, u0, dyadicGridPoint_sub_prev]
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (hnk_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop))
    simpa [Function.comp_def] using hu0_tend.add hdiff
  have hu0_le : ∀ k, u0 (φ k) ≤ u1 (φ k) := fun k ↦
    monotone_dyadicGridPoint hab (nk (φ k)) (Nat.le_succ _)
  have hK_sub : ∀ y ∈ S, Tendsto (fun k ↦ K (u0 (φ k)) y) atTop (𝓝 (K τ y)) := fun y hy ↦
    (hK y hy τ hτ_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu0_tend, .of_forall fun _ ↦ hu0_mem _⟩)
  by_cases h1 : ∃ᶠ k in atTop, τ ≤ u0 (φ k)
  · obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extraction_of_frequently_atTop h1
    let τ' : Icc a b := ⟨τ, hτ_mem⟩
    have hsum : Tendsto (fun m ↦ ∑ y ∈ S, K (u0 (φ (ψ m))) y *
        (M (u1 (φ (ψ m))) y - M (u0 (φ (ψ m))) y)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _y ∈ S, (0 : ℝ) by simp]
      refine tendsto_finsetSum S fun y hy ↦ ?_
      have hrc := continuousWithinAt_Ioi_iff_Ici.mp ((hM y hy).isRightContinuous τ')
      have hM0 := hrc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_subtype_rng.mpr (hu0_tend.comp hψ_mono.tendsto_atTop),
         .of_forall fun m ↦ show (⟨u0 (φ (ψ m)), hu0_mem _⟩ : Icc a b) ∈ Ici τ' from hψ_ge m⟩)
      have hM1 := hrc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_subtype_rng.mpr (hu1_tend.comp hψ_mono.tendsto_atTop),
         .of_forall fun m ↦ show (⟨u1 (φ (ψ m)), hu1_mem _⟩ : Icc a b) ∈ Ici τ' from
           (hψ_ge m).trans (hu0_le (ψ m))⟩)
      simpa [sub_self, mul_zero] using
        ((hK_sub y hy).comp hψ_mono.tendsto_atTop).mul (hM1.sub hM0)
    obtain ⟨m, hm⟩ := ((by simpa using hsum.abs : Tendsto _ atTop (𝓝 (0 : ℝ))).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < B + ε))).exists
    exact hm.not_ge (hjk_gt (φ (ψ m))).le
  · by_cases h2 : ∃ᶠ k in atTop, u1 (φ k) < τ
    · obtain ⟨ψ, hψ_mono, hψ_lt⟩ := extraction_of_frequently_atTop h2
      have hτ_Ioc : τ ∈ Ioc a b :=
        ⟨(hu0_mem (φ (ψ 0))).1.trans_lt ((hu0_le (ψ 0)).trans_lt (hψ_lt 0)), hτ_mem.2⟩
      have hsum : Tendsto (fun m ↦ ∑ y ∈ S, K (u0 (φ (ψ m))) y *
          (M (u1 (φ (ψ m))) y - M (u0 (φ (ψ m))) y)) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _y ∈ S, (0 : ℝ) by simp]
        refine tendsto_finsetSum S fun y hy ↦ ?_
        obtain ⟨ly, hly⟩ := tendsto_subseq_Iio_leftLim hτ_Ioc (f := fun u ↦ M u y) (hM y hy)
        have hM0 := hly.comp (tendsto_nhdsWithin_iff.mpr ⟨hu0_tend.comp hψ_mono.tendsto_atTop,
          .of_forall fun m ↦ ⟨(hu0_le (ψ m)).trans_lt (hψ_lt m), hu0_mem _⟩⟩)
        have hM1 := hly.comp (tendsto_nhdsWithin_iff.mpr ⟨hu1_tend.comp hψ_mono.tendsto_atTop,
          .of_forall fun m ↦ ⟨hψ_lt m, hu1_mem _⟩⟩)
        simpa [sub_self, mul_zero] using
          ((hK_sub y hy).comp hψ_mono.tendsto_atTop).mul (hM1.sub hM0)
      obtain ⟨m, hm⟩ := ((by simpa using hsum.abs : Tendsto _ atTop (𝓝 (0 : ℝ))).eventually
        (gt_mem_nhds (by linarith : (0 : ℝ) < B + ε))).exists
      exact hm.not_ge (hjk_gt (φ (ψ m))).le
    · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
        ((Filter.not_frequently.mp h1).and (Filter.not_frequently.mp h2))
      have hτ_Ioc : τ ∈ Ioc a b :=
        ⟨(hu0_mem (φ k₀)).1.trans_lt (not_le.mp (hk₀ k₀ le_rfl).1), hτ_mem.2⟩
      classical
      let mLeft : ℤ → ℝ := fun y ↦
        if hy : y ∈ S then
          Classical.choose (tendsto_subseq_Iio_leftLim hτ_Ioc (f := fun u ↦ M u y) (hM y hy))
        else 0
      have hmLeft : ∀ y ∈ S, Tendsto (fun u ↦ M u y) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y)) :=
        fun y hy ↦ by
          dsimp only [mLeft]; rw [dite_eq_left hy]
          exact Classical.choose_spec
            (tendsto_subseq_Iio_leftLim hτ_Ioc (f := fun u ↦ M u y) (hM y hy))
      have hsum_lim : Tendsto (fun k ↦ ∑ y ∈ S, K (u0 (φ k)) y *
          (M (u1 (φ k)) y - M (u0 (φ k)) y)) atTop (𝓝 (∑ y ∈ S, K τ y * (M τ y - mLeft y))) :=
        tendsto_finsetSum S fun y hy ↦ by
          have hrc := continuousWithinAt_Ioi_iff_Ici.mp ((hM y hy).isRightContinuous ⟨τ, hτ_mem⟩)
          have hM1 := hrc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_subtype_rng.mpr hu1_tend,
             eventually_atTop.mpr ⟨k₀, fun k hk ↦
               show (⟨u1 (φ k), hu1_mem _⟩ : Icc a b) ∈ Ici ⟨τ, hτ_mem⟩ from
                 not_lt.mp (hk₀ k hk).2⟩⟩)
          have hM0 := (hmLeft y hy).comp (tendsto_nhdsWithin_iff.mpr ⟨hu0_tend,
            eventually_atTop.mpr ⟨k₀, fun k hk ↦ ⟨not_le.mp (hk₀ k hk).1, hu0_mem _⟩⟩⟩)
          exact (hK_sub y hy).mul (hM1.sub hM0)
      obtain ⟨k, hk_lt⟩ := eventually_atTop.mp (hsum_lim.abs.eventually (gt_mem_nhds
        ((hjump τ hτ_Ioc mLeft hmLeft).trans_lt (lt_add_of_pos_right B hε))))
      exact (hk_lt k le_rfl).not_ge (hjk_gt (φ k)).le

/-- Corollary of `eventually_max_dyadic_increment_le_of_isCadlag` for the `Finset.sup` maximum
increment raised to an arbitrary natural power $m$. -/
theorem eventually_sup_dyadic_increment_pow_le_of_isCadlag {a b B δ : ℝ} (hab : a ≤ b)
    (hB : 0 ≤ B) (hδ : 0 < δ) (m : ℕ) (S : Finset ℤ) {K M : ℝ → ℤ → ℝ}
    (hK : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b))
    (hM : ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y))
    (hjump : ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y - mLeft y)| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y - M (dyadicGridPoint a b n j) y)‖₊ : ℝ≥0) : ℝ) ^ m ≤
        B ^ m + δ := by
  obtain ⟨ε, hε_pos, hε_ball⟩ :=
    Metric.continuousAt_iff.mp ((continuous_pow m).continuousAt (x := B)) δ hδ
  filter_upwards [eventually_max_dyadic_increment_le_of_isCadlag
    hab hB (half_pos hε_pos) S hK hM hjump] with n hn
  have hsup_le : (((Finset.range (2 ^ n)).sup fun j ↦
      ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y - M (dyadicGridPoint a b n j) y)‖₊ : ℝ≥0) : ℝ) ≤
      B + ε / 2 := by
    rw [← Real.coe_toNNReal (B + ε / 2) (by positivity)]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
      exact hn j (Finset.mem_range.mp hj))
  have hpow := pow_le_pow_left₀ (NNReal.coe_nonneg _) hsup_le m
  have hclose := hε_ball (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]; exact half_lt_self hε_pos)
  rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).2]

private lemma dyadicCeilGrid_le_iff {a b : ℝ} (hab : a < b) (n : ℕ) {u : ℝ} (hu : u ∈ Icc a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dyadicCeilGrid a b n u ≤ t ↔
      u ≤ dyadicGridPoint a b n ⌊(t - a) / (b - a) * (2 : ℝ) ^ n⌋₊ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have ht_nn : 0 ≤ (t - a) / (b - a) * (2 : ℝ) ^ n :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba.le) h2n.le
  have hfl_le : ⌊(t - a) / (b - a) * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
    exact (Nat.floor_le ht_nn).trans
      (mul_le_of_le_one_left h2n.le ((div_le_one hba).mpr (by linarith [ht.2])))
  have hgrid_le_t : dyadicGridPoint a b n ⌊(t - a) / (b - a) * (2 : ℝ) ^ n⌋₊ ≤ t := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2n).mpr (Nat.floor_le ht_nn)) hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul; rw [dyadicGridPoint_def]; linarith
  dsimp only [dyadicCeilGrid]
  split_ifs with hua hub
  · rw [le_antisymm hua hu.1]
    exact ⟨fun _ ↦ (dyadicGridPoint_mem_Icc hab.le hfl_le).1, fun _ ↦ ht.1⟩
  · rw [le_antisymm hu.2 hub]
    refine ⟨fun hbt ↦ ?_, fun hle ↦ hle.trans hgrid_le_t⟩
    rw [le_antisymm ht.2 hbt, div_self hba.ne', one_mul,
      show ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast,
      dyadicGridPoint_two_pow]
  · push Not at hua hub
    let k := ⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊
    let m := ⌊(t - a) / (b - a) * (2 : ℝ) ^ n⌋₊
    have hk_le_iff : dyadicGridPoint a b n k ≤ t ↔ k ≤ m := by
      rw [dyadicGridPoint_def]
      refine ⟨fun h ↦ ?_, fun hkm ↦ ?_⟩
      · have h2 := (div_le_div_iff_of_pos_right hba).mpr
          (by linarith : ((k : ℝ) / (2 : ℝ) ^ n) * (b - a) ≤ t - a)
        rw [mul_div_cancel_right₀ _ hba.ne'] at h2; exact Nat.le_floor ((div_le_iff₀ h2n).mp h2)
      · have hmul := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ h2n).mpr ((Nat.cast_le.mpr hkm).trans (Nat.floor_le ht_nn))) hba.le
        rw [div_mul_cancel₀ _ hba.ne'] at hmul; linarith
    rw [hk_le_iff, Nat.ceil_le, dyadicGridPoint_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2n).mpr h) hba.le
      rw [div_mul_cancel₀ _ hba.ne'] at hmul; linarith
    · have h2 := (div_le_div_iff_of_pos_right hba).mpr
        (by linarith : u - a ≤ ((m : ℝ) / (2 : ℝ) ^ n) * (b - a))
      rw [mul_div_cancel_right₀ _ hba.ne'] at h2; exact (le_div_iff₀ h2n).mp h2

private lemma tendsto_min_dyadicCeilGrid_of_rightContinuous {a b : ℝ} (hlt : a < b) {f : ℝ → ℝ}
    (hrc : ∀ u ∈ Icc a b, ContinuousWithinAt f (Ici u ∩ Icc a b) u)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    Tendsto (fun n ↦ f (min t (dyadicCeilGrid a b n s))) atTop (𝓝 (f (min t s))) := by
  let u0 : ℝ := min t s
  have hu0 : u0 ∈ Icc a b := ⟨le_min ht.1 hs.1, (min_le_left _ _).trans ht.2⟩
  have hmesh : Tendsto (fun n : ℕ ↦ u0 + (b - a) / (2 : ℝ) ^ n) atTop (𝓝 u0) := by
    simpa using (tendsto_const_nhds (x := u0)).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hmin_le : ∀ n, u0 ≤ min t (dyadicCeilGrid a b n s) := fun n ↦
    min_le_min_left t (le_dyadicCeilGrid hlt n hs)
  have hmin_ub : ∀ n, min t (dyadicCeilGrid a b n s) ≤ u0 + (b - a) / (2 : ℝ) ^ n := fun n ↦ by
    have hstep := dyadicCeilGrid_sub_le hlt n hs
    have hnn : (0 : ℝ) ≤ (b - a) / (2 : ℝ) ^ n := by positivity
    rcases le_total t s with hts | hst
    · exact (min_le_left _ _).trans (by rw [show u0 = t from min_eq_left hts]; linarith)
    · exact (min_le_right _ _).trans (by rw [show u0 = s from min_eq_right hst]; linarith)
  exact (hrc u0 hu0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmesh hmin_le hmin_ub,
     .of_forall fun n ↦ ⟨hmin_le n, le_min ht.1 (dyadicCeilGrid_mem_Icc hlt.le n s).1,
       (min_le_left _ _).trans ht.2⟩⟩)

end DeterministicCadlag

/-! ### Part 3: Pre-stopping time `latticeExitTime`, jump bounds, and optional stopping -/

section PreStoppingAndJumpControl

variable {Ω : Type*}

/-- Open-threshold exit time on $[a, b]$ for a spatial box $S \subseteq \mathbb{Z}$ and threshold
$K_{\mathrm{lvl}} \in \mathbb{R}$, clamped at $b$. -/
noncomputable def latticeExitTime (a b : ℝ) (S : Finset ℤ) (K_lvl : ℝ)
    (z : ℝ → ℤ → Ω → ℝ) (ω : Ω) : ℝ :=
  sInf ({τ ∈ Icc a b | ∃ y ∈ S, K_lvl < |z τ y ω|} ∪ {b})

/-- Definitional formula for `latticeExitTime`. -/
theorem latticeExitTime_def (a b : ℝ) (S : Finset ℤ) (K_lvl : ℝ)
    (z : ℝ → ℤ → Ω → ℝ) (ω : Ω) :
    latticeExitTime a b S K_lvl z ω =
      sInf ({τ ∈ Icc a b | ∃ y ∈ S, K_lvl < |z τ y ω|} ∪ {b}) := (rfl)

private lemma bddBelow_latticeExitSet {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ) (K_lvl : ℝ)
    (z : ℝ → ℤ → Ω → ℝ) (ω : Ω) :
    BddBelow ({τ ∈ Icc a b | ∃ y ∈ S, K_lvl < |z τ y ω|} ∪ {b}) :=
  ⟨a, fun _ hτ ↦ hτ.elim (fun h ↦ h.1.1) fun h ↦ h ▸ hab⟩

/-- For $a \le b$, `latticeExitTime a b S K_lvl z ω` always belongs to `Set.Icc a b`. -/
theorem latticeExitTime_mem_Icc {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ) (K_lvl : ℝ)
    (z : ℝ → ℤ → Ω → ℝ) (ω : Ω) :
    latticeExitTime a b S K_lvl z ω ∈ Icc a b :=
  ⟨le_csInf (union_nonempty.mpr (Or.inr (singleton_nonempty b)))
      fun _ hτ ↦ hτ.elim (fun h ↦ h.1.1) fun h ↦ h ▸ hab,
    csInf_le (bddBelow_latticeExitSet hab S K_lvl z ω) (Or.inr rfl)⟩

/-- Monotonicity of `latticeExitTime` with respect to the threshold `K_lvl` for $a \le b$. -/
theorem latticeExitTime_mono_threshold {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ)
    {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (z : ℝ → ℤ → Ω → ℝ) (ω : Ω) :
    latticeExitTime a b S K₁ z ω ≤ latticeExitTime a b S K₂ z ω :=
  csInf_le_csInf (bddBelow_latticeExitSet hab S K₁ z ω)
    (union_nonempty.mpr (Or.inr (singleton_nonempty b)))
    fun _ hτ ↦ hτ.elim (fun ⟨hIcc, y, hy, hlt⟩ ↦ Or.inl ⟨hIcc, y, hy, hK.trans_lt hlt⟩) Or.inr

/-- Strictly before `latticeExitTime`, the field magnitude $|z(\tau, y, \omega)|$ is at most
`K_lvl` for every $y \in S$. -/
theorem abs_le_of_lt_latticeExitTime {a b τ K_lvl : ℝ} {S : Finset ℤ}
    {z : ℝ → ℤ → Ω → ℝ} {ω : Ω} {y : ℤ}
    (ha : a ≤ τ) (hτ : τ < latticeExitTime a b S K_lvl z ω) (hy : y ∈ S) :
    |z τ y ω| ≤ K_lvl := by
  have hab : a ≤ b := by
    by_contra hnot; push Not at hnot
    have hle_b : latticeExitTime a b S K_lvl z ω ≤ b :=
      csInf_le ⟨min a b, fun _ hu ↦
        hu.elim (fun h ↦ (min_le_left a b).trans h.1.1) fun h ↦ h ▸ min_le_right a b⟩ (Or.inr rfl)
    linarith
  by_contra hgt; push Not at hgt
  exact hτ.not_ge (csInf_le (bddBelow_latticeExitSet hab S K_lvl z ω)
    (Or.inl ⟨⟨ha, (hτ.trans_le (latticeExitTime_mem_Icc hab S K_lvl z ω).2).le⟩, y, hy, hgt⟩))

/-- **Left-limit pre-exit bound**: at any $\tau \in (a, b]$ with
$\tau \le \mathrm{latticeExitTime}$, every left limit $z_{\mathrm{left}}$ of
$u \mapsto z(u, y, \omega)$ at $\tau$ satisfies $|z_{\mathrm{left}}| \le K_{\mathrm{lvl}}$. -/
theorem abs_leftLim_le_of_le_latticeExitTime {a b τ K_lvl zLeft : ℝ} {S : Finset ℤ}
    {z : ℝ → ℤ → Ω → ℝ} {ω : Ω} {y : ℤ}
    (hτ_Ioc : τ ∈ Ioc a b) (hτ_le : τ ≤ latticeExitTime a b S K_lvl z ω) (hy : y ∈ S)
    (hzLeft : Tendsto (fun u ↦ z u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft)) :
    |zLeft| ≤ K_lvl := by
  have := nhdsWithin_Iio_inter_Icc_neBot hτ_Ioc
  refine le_of_tendsto hzLeft.abs ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hult, huIcc⟩
  exact abs_le_of_lt_latticeExitTime huIcc.1 (hult.trans_le hτ_le) hy

/-- Stopping a càdlàg path $f$ on $[a, b]$ at any $\sigma \in [a, b]$ preserves `IsCadlag`. -/
theorem isCadlag_stopped_Icc {a b σ : ℝ} (hσ : σ ∈ Icc a b) {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f (min t.1 σ)) := by
  let g : Icc a b → Icc a b := fun t ↦
    ⟨min t.1 σ, le_min t.2.1 hσ.1, (min_le_left _ _).trans t.2.2⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases le_or_gt σ t.1 with hge | _
    · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
      filter_upwards [self_mem_nhdsWithin] with s (hs : t.1 < s.1)
      rw [min_eq_right (hge.trans hs.le), min_eq_right hge]
    · have hg_tend : Tendsto g (𝓝[>] t) (𝓝[≥] (g t)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_subtype_val.min continuous_const).subtype_mk _).continuousWithinAt,
           by filter_upwards [self_mem_nhdsWithin] with s (hs : t.1 < s.1)
              exact min_le_min_right σ hs.le⟩
      exact (continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous (g t))).tendsto.comp hg_tend
  · rcases le_or_gt t.1 σ with hle | hgt
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s.1 < t.1)
      exact congrArg f (min_eq_left (hs.le.trans hle)).symm
    · refine ⟨f σ, tendsto_const_nhds.congr' ?_⟩
      have hopen : IsOpen {s : Icc a b | σ < s.1} :=
        isOpen_lt continuous_const continuous_subtype_val
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hgt)] with s (hs : σ < s.1)
      exact congrArg f (min_eq_right hs.le).symm

/-- **Overshoot jump bound for stopped càdlàg paths**: if $z(\cdot, y, \omega)$ is càdlàg on
$[a, b]$ and $|m(\tau, y, \omega) - m(\tau-, y, \omega)| \le C_{\mathrm{jump}} |z(\tau-, y,
\omega)|$ on $(a, b]$, then every jump of the stopped path $u \mapsto m(\min(u, \sigma_K(\omega)),
y, \omega)$ has magnitude at most $C_{\mathrm{jump}} K_{\mathrm{lvl}}$, and at most
$C_{\mathrm{jump}} \min(K_{\mathrm{lvl}}, B_z)$ whenever $|z(\cdot, y, \omega)| \le B_z$. -/
theorem abs_stopped_jump_le_of_leftLim_bound {a b K_lvl C_jump : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K_lvl) (hC : 0 ≤ C_jump) {S : Finset ℤ} {m z : ℝ → ℤ → Ω → ℝ} {ω : Ω}
    {y : ℤ} (hy : y ∈ S)
    (hz_cad : IsCadlag (fun t : Icc a b ↦ z t.1 y ω))
    (hjump : ∀ τ ∈ Ioc a b, ∀ mLeft zLeft : ℝ,
      Tendsto (fun u ↦ m u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mLeft) →
      Tendsto (fun u ↦ z u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft) →
      |m τ y ω - mLeft| ≤ C_jump * |zLeft|)
    {τ mStopLeft : ℝ} (hτ : τ ∈ Ioc a b)
    (hmStopLeft : Tendsto (fun u ↦ m (min u (latticeExitTime a b S K_lvl z ω)) y ω)
      (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mStopLeft)) :
    |m (min τ (latticeExitTime a b S K_lvl z ω)) y ω - mStopLeft| ≤ C_jump * K_lvl ∧
      ∀ Bz : ℝ, (∀ u ∈ Icc a b, |z u y ω| ≤ Bz) →
        |m (min τ (latticeExitTime a b S K_lvl z ω)) y ω - mStopLeft| ≤
          C_jump * min K_lvl Bz := by
  set σ := latticeExitTime a b S K_lvl z ω
  have := nhdsWithin_Iio_inter_Icc_neBot hτ
  rcases lt_or_ge σ τ with hgt | hle
  · have hev : (fun u ↦ m (min u σ) y ω) =ᶠ[𝓝[Iio τ ∩ Icc a b] τ] fun _ ↦ m σ y ω := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u (hu : σ < u)
      exact congrArg (fun v ↦ m v y ω) (min_eq_right hu.le)
    rw [min_eq_right hgt.le, tendsto_nhds_unique hmStopLeft (tendsto_const_nhds.congr' hev.symm),
      sub_self, abs_zero]
    exact ⟨mul_nonneg hC hK, fun Bz hBz ↦
      mul_nonneg hC (le_min hK ((abs_nonneg _).trans (hBz a ⟨le_rfl, hab⟩)))⟩
  · have hev : (fun u ↦ m (min u σ) y ω) =ᶠ[𝓝[Iio τ ∩ Icc a b] τ] fun u ↦ m u y ω := by
      filter_upwards [self_mem_nhdsWithin] with u ⟨hult, _⟩
      exact congrArg (fun v ↦ m v y ω) (min_eq_left (hult.le.trans hle))
    obtain ⟨zLeft, hzLeft⟩ := tendsto_subseq_Iio_leftLim hτ (f := fun u ↦ z u y ω) hz_cad
    have hz_K : |zLeft| ≤ K_lvl := abs_leftLim_le_of_le_latticeExitTime hτ hle hy hzLeft
    have hjb : |m τ y ω - mStopLeft| ≤ C_jump * |zLeft| :=
      hjump τ hτ mStopLeft zLeft (hmStopLeft.congr' hev) hzLeft
    rw [min_eq_left hle]
    refine ⟨hjb.trans (mul_le_mul_of_nonneg_left hz_K hC), fun Bz hBz ↦ ?_⟩
    have hz_Bz : |zLeft| ≤ Bz := le_of_tendsto hzLeft.abs
      (by filter_upwards [self_mem_nhdsWithin] with u ⟨_, huIcc⟩; exact hBz u huIcc)
    exact hjb.trans (mul_le_mul_of_nonneg_left (le_min hz_K hz_Bz) hC)

/-- **Eventual equality with $b$ as $K_{\mathrm{lvl}} \to \infty$**: if $z(\cdot, y, \omega)$ is
càdlàg on $[a, b]$ for every $y \in S$, then `latticeExitTime a b S K_lvl z ω = b` for all
sufficiently large `K_lvl`. -/
theorem eventually_latticeExitTime_eq_right_of_isCadlag {a b : ℝ}
    (S : Finset ℤ) {z : ℝ → ℤ → Ω → ℝ} {ω : Ω}
    (hz : ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ z t.1 y ω)) :
    ∃ K₀ ≥ (0 : ℝ), ∀ K_lvl ≥ K₀, latticeExitTime a b S K_lvl z ω = b := by
  classical
  choose Cy hCy_nn hCy using fun y (hy : y ∈ S) ↦
    exists_abs_le_of_isCadlag_Icc (f := fun u ↦ z u y ω) (hz y hy)
  let K₀ : ℝ := ∑ y ∈ S.attach, Cy y.1 y.2
  refine ⟨K₀, Finset.sum_nonneg fun y _ ↦ hCy_nn y.1 y.2, fun K_lvl hK ↦ ?_⟩
  have hempty : {τ ∈ Icc a b | ∃ y ∈ S, K_lvl < |z τ y ω|} = ∅ := by
    ext τ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hτ y hy
    have hle : Cy y hy ≤ K₀ := Finset.single_le_sum (f := fun v : {v // v ∈ S} ↦ Cy v.1 v.2)
      (fun v _ ↦ hCy_nn v.1 v.2) (Finset.mem_attach S ⟨y, hy⟩)
    linarith [hCy y hy τ hτ]
  rw [latticeExitTime_def, hempty, empty_union, csInf_singleton]

section StoppingMeasurability

variable {mΩ : MeasurableSpace Ω}

/-- **Stopping-time measurability of `latticeExitTime`**: under a right-continuous filtration `ℱ`,
if $z(\cdot, y, \cdot)$ is adapted and right-continuous on $[a, b]$ for every $y \in S$, then
`fun ω ↦ (latticeExitTime a b S K_lvl z ω : WithTop ℝ)` is an `ℱ`-stopping time. -/
theorem isStoppingTime_latticeExitTime {a b : ℝ} (hab : a ≤ b)
    {ℱ : Filtration ℝ mΩ} [ℱ.IsRightContinuous]
    (S : Finset ℤ) (K_lvl : ℝ) {z : ℝ → ℤ → Ω → ℝ}
    (hadp : ∀ t ∈ Icc a b, ∀ y ∈ S, Measurable[ℱ t] (z t y))
    (hrc : ∀ ω, ∀ y ∈ S, ∀ t ∈ Icc a b,
      ContinuousWithinAt (fun u ↦ z u y ω) (Ioi t ∩ Icc a b) t) :
    IsStoppingTime ℱ (fun ω ↦ (latticeExitTime a b S K_lvl z ω : WithTop ℝ)) := by
  let τ : Ω → WithTop ℝ := fun ω ↦ (latticeExitTime a b S K_lvl z ω : WithTop ℝ)
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦ ?_
  by_cases hta : t ≤ a
  · have : {ω | τ ω < (t : WithTop ℝ)} = ∅ := by
      ext ω
      simp only [τ, mem_ofPred_eq, WithTop.coe_lt_coe, mem_empty_iff_false, iff_false, not_lt]
      exact hta.trans (latticeExitTime_mem_Icc hab S K_lvl z ω).1
    exact this ▸ @MeasurableSet.empty Ω (ℱ t)
  · push Not at hta
    by_cases hbt : b < t
    · have : {ω | τ ω < (t : WithTop ℝ)} = univ := by
        ext ω; simp only [τ, mem_ofPred_eq, WithTop.coe_lt_coe, mem_univ, iff_true]
        exact (latticeExitTime_mem_Icc hab S K_lvl z ω).2.trans_lt hbt
      exact this ▸ @MeasurableSet.univ Ω (ℱ t)
    · push Not at hbt
      let Qset : Set ℝ := ((↑) '' (univ : Set ℚ) ∩ Ioo a t) ∪ {a}
      have hQ_cnt : Qset.Countable :=
        ((countable_univ.image (Rat.cast : ℚ → ℝ)).mono inter_subset_left).union
          (countable_singleton a)
      have heq : {ω | τ ω < (t : WithTop ℝ)} =
          ⋃ q ∈ Qset, ⋃ y ∈ S, {ω | K_lvl < |z q y ω|} := by
        ext ω; simp only [τ, mem_ofPred_eq, WithTop.coe_lt_coe, mem_iUnion, exists_prop]
        constructor
        · intro hlt
          obtain ⟨u, hu_mem, hut⟩ := (csInf_lt_iff (bddBelow_latticeExitSet hab S K_lvl z ω)
            (union_nonempty.mpr (Or.inr (singleton_nonempty b)))).mp hlt
          rcases hu_mem with ⟨huIcc, y, hy, huK⟩ | rfl
          · rcases eq_or_lt_of_le huIcc.1 with rfl | hau
            · exact ⟨a, Or.inr rfl, y, hy, huK⟩
            · obtain ⟨V, hV_open, huV, hV_sub⟩ := mem_nhdsWithin.mp ((hrc ω y hy u huIcc)
                ((isOpen_lt continuous_const continuous_abs).mem_nhds huK))
              obtain ⟨r, hur, hrV⟩ := Metric.isOpen_iff.mp hV_open u huV
              let m := (u + min t (u + r / 2)) / 2
              have hm_gt : u < m := by
                have := lt_min hut (by linarith : u < u + r / 2); dsimp only [m]; linarith
              have hm_lt : m < t := by
                have := min_le_left t (u + r / 2); dsimp only [m]; linarith
              have hm_V : m ∈ V := hrV (by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hm_gt)]
                have := min_le_right t (u + r / 2); dsimp only [m]; linarith)
              obtain ⟨q, hq_mem⟩ := Rat.denseRange_cast.exists_mem_open
                (hV_open.inter isOpen_Ioo) ⟨m, hm_V, hm_gt, hm_lt⟩
              exact ⟨q, Or.inl ⟨⟨q, mem_univ q, rfl⟩, hau.trans hq_mem.2.1, hq_mem.2.2⟩, y, hy,
                hV_sub ⟨hq_mem.1, hq_mem.2.1, (hau.trans hq_mem.2.1).le, hq_mem.2.2.le.trans hbt⟩⟩
          · exact (hut.not_ge hbt).elim
        · rintro ⟨q, hqQ, y, hy, hqK⟩
          have hq_Icc : q ∈ Icc a b ∧ q < t :=
            hqQ.elim (fun ⟨_, hqIoo⟩ ↦ ⟨⟨hqIoo.1.le, hqIoo.2.le.trans hbt⟩, hqIoo.2⟩)
              fun h ↦ h.symm ▸ ⟨⟨le_rfl, hab⟩, hta⟩
          exact (csInf_le (bddBelow_latticeExitSet hab S K_lvl z ω)
            (Or.inl ⟨hq_Icc.1, y, hy, hqK⟩)).trans_lt hq_Icc.2
      rw [heq]
      refine MeasurableSet.biUnion hQ_cnt fun q hq ↦ ?_
      have hq_mem : q ∈ Icc a b ∧ q ≤ t :=
        hq.elim (fun ⟨_, hqIoo⟩ ↦ ⟨⟨hqIoo.1.le, hqIoo.2.le.trans hbt⟩, hqIoo.2.le⟩)
          fun h ↦ h.symm ▸ ⟨⟨le_rfl, hab⟩, hta.le⟩
      exact Finset.measurableSet_biUnion S fun y hy ↦ ℱ.mono hq_mem.2 _
        ((continuous_abs.measurable.comp (hadp q hq_mem.1 y hy)) isOpen_Ioi.measurableSet)

private lemma isStoppingTime_dyadicCeilGrid_Icc {a b : ℝ} (hlt : a < b)
    {ℱ : Filtration ℝ mΩ} {σ : Ω → ℝ} (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hσ_st : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ))) (n : ℕ) :
    IsStoppingTime
      (⟨fun t : Icc a b ↦ ℱ t.1, fun _ _ h ↦ ℱ.mono h, fun t ↦ ℱ.le t.1⟩ : Filtration (Icc a b) mΩ)
      (fun ω ↦ (↑(⟨dyadicCeilGrid a b n (σ ω), dyadicCeilGrid_mem_Icc hlt.le n (σ ω)⟩ :
        Icc a b) : WithTop (Icc a b))) := fun t ↦ by
  have heq : {ω | (↑(⟨dyadicCeilGrid a b n (σ ω), dyadicCeilGrid_mem_Icc hlt.le n (σ ω)⟩ :
        Icc a b) : WithTop (Icc a b)) ≤ (t : WithTop (Icc a b))} =
      {ω | (σ ω : WithTop ℝ) ≤
        ↑(dyadicGridPoint a b n ⌊(t.1 - a) / (b - a) * (2 : ℝ) ^ n⌋₊)} := by
    ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    exact dyadicCeilGrid_le_iff hlt n (hσ_mem ω) t.2
  rw [heq]
  have hba : 0 < b - a := sub_pos.mpr hlt
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ h2n).mpr (Nat.floor_le (a := (t.1 - a) / (b - a) * (2 : ℝ) ^ n)
      (mul_nonneg (div_nonneg (sub_nonneg.mpr t.2.1) hba.le) h2n.le))) hba.le
  rw [div_mul_cancel₀ _ hba.ne'] at hmul
  exact ℱ.mono (by rw [dyadicGridPoint_def]; linarith) _ (hσ_st _)

private lemma countable_range_dyadicCeilGrid_Icc {a b : ℝ} (hlt : a < b) (σ : Ω → ℝ) (n : ℕ) :
    (range (fun ω ↦ (↑(⟨dyadicCeilGrid a b n (σ ω), dyadicCeilGrid_mem_Icc hlt.le n (σ ω)⟩ :
      Icc a b) : WithTop (Icc a b)))).Countable := by
  refine ((countable_univ.image (fun k : ℕ ↦ if hk : k ≤ 2 ^ n then
      (↑(⟨dyadicGridPoint a b n k, dyadicGridPoint_mem_Icc hlt.le hk⟩ : Icc a b) :
        WithTop (Icc a b)) else ⊤)).union
    ((countable_singleton (↑(⟨a, le_rfl, hlt.le⟩ : Icc a b))).union
     (countable_singleton (↑(⟨b, hlt.le, le_rfl⟩ : Icc a b))))).mono ?_
  rintro _ ⟨ω, rfl⟩; dsimp only [dyadicCeilGrid]
  split_ifs with ha_le hb_le
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · push Not at ha_le hb_le
    have hle : ⌈(σ ω - a) / (b - a) * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n := by
      rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith))
    exact Or.inl ⟨⌈(σ ω - a) / (b - a) * (2 : ℝ) ^ n⌉₊, mem_univ _, by simp [hle]⟩

/-- **Optional stopping for right-continuous $L^p$ ($1 \le p \le \infty$) martingales on $[a, b]$**:
stopping an adapted a.s. right-continuous $L^p$ martingale at any $[a, b]$-valued `ℱ`-stopping time
`σ` yields an adapted $L^p$ martingale (and literally `StronglyMeasurable[ℱ t]` if right-continuity
holds for every `ω`). -/
theorem martingaleOn_stopped_of_rightContinuous_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    (hM_sm : ∀ t ∈ Icc a b, StronglyMeasurable[ℱ t] (M t))
    (hMb_lp : MemLp (M b) p μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[M t | ℱ s] =ᵐ[μ] M s)
    (hM_rc : ∀ᵐ ω ∂μ, ∀ t ∈ Icc a b, ContinuousWithinAt (fun u ↦ M u ω) (Ici t ∩ Icc a b) t)
    {σ : Ω → ℝ} (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hσ_st : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ))) :
    (∀ t ∈ Icc a b, AEStronglyMeasurable[ℱ t] (fun ω ↦ M (min t (σ ω)) ω) μ) ∧
      (∀ t ∈ Icc a b, MemLp (fun ω ↦ M (min t (σ ω)) ω) p μ) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        μ[fun ω ↦ M (min t (σ ω)) ω | ℱ s] =ᵐ[μ] fun ω ↦ M (min s (σ ω)) ω) ∧
      ((∀ ω, ∀ t ∈ Icc a b, ContinuousWithinAt (fun u ↦ M u ω) (Ici t ∩ Icc a b) t) →
        ∀ t ∈ Icc a b, StronglyMeasurable[ℱ t] (fun ω ↦ M (min t (σ ω)) ω)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · have h_eq : ∀ t ∈ Icc a a, ∀ ω, min t (σ ω) = a := fun t ht ω ↦ by
      rw [le_antisymm ht.2 ht.1, le_antisymm (hσ_mem ω).2 (hσ_mem ω).1, min_self]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs t ht _ ↦ ?_, fun _ t ht ↦ ?_⟩
    · rw [show (fun ω ↦ M (min t (σ ω)) ω) = M t by
        ext ω; rw [h_eq t ht ω, le_antisymm ht.2 ht.1]]
      exact (hM_sm t ht).aestronglyMeasurable
    · simp_rw [h_eq t ht]; exact hMb_lp
    · simp_rw [h_eq t ht, h_eq s hs]; rw [le_antisymm hs.2 hs.1]
      exact hM_mg a ⟨le_rfl, le_rfl⟩ a ⟨le_rfl, le_rfl⟩ le_rfl
    · rw [show (fun ω ↦ M (min t (σ ω)) ω) = M t by
        ext ω; rw [h_eq t ht ω, le_antisymm ht.2 ht.1]]
      exact hM_sm t ht
  · have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hlt.le⟩⟩
    let ℱI : Filtration (Icc a b) mΩ := ⟨fun t ↦ ℱ t.1, fun _ _ h ↦ ℱ.mono h, fun t ↦ ℱ.le t.1⟩
    have hMI : Martingale (fun (t : Icc a b) ω ↦ M t.1 ω) ℱI μ :=
      ⟨fun t ↦ hM_sm t.1 t.2, fun s t hst ↦ hM_mg s.1 s.2 t.1 t.2 hst⟩
    let τn : ℕ → Ω → WithTop (Icc a b) := fun n ω ↦
      ↑(⟨dyadicCeilGrid a b n (σ ω), dyadicCeilGrid_mem_Icc hlt.le n (σ ω)⟩ : Icc a b)
    have hτn_st : ∀ n, IsStoppingTime ℱI (τn n) :=
      isStoppingTime_dyadicCeilGrid_Icc hlt hσ_mem hσ_st
    have hτn_cnt : ∀ n, (range (τn n)).Countable := countable_range_dyadicCeilGrid_Icc hlt σ
    let Yn : ℕ → Icc a b → Ω → ℝ :=
      fun n ↦ stoppedProcess (fun (t : Icc a b) ω ↦ M t.1 ω) (τn n)
    have hYn_mg : ∀ n, Martingale (Yn n) ℱI μ := fun n ↦
      hMI.stoppedProcess_of_countable_range (hτn_st n) (hτn_cnt n)
    have hYn_ce_b : ∀ n (t : Icc a b), Yn n t =ᵐ[μ]
        μ[M b | ((isStoppingTime_const ℱI t).min (hτn_st n)).measurableSpace] := fun n t ↦ by
      have hct := ((countable_singleton (t : WithTop (Icc a b))).mono range_const_subset).range_min
        (hτn_cnt n)
      have ht_le_b : t ≤ (⟨b, hlt.le, le_rfl⟩ : Icc a b) := t.2.2
      simpa only [Yn, stoppedProcess_eq_stoppedValue] using
        hMI.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
          ((isStoppingTime_const ℱI t).min (hτn_st n))
          (fun _ ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.mpr ht_le_b)) hct
    have hptwise_tend : ∀ ω,
        (∀ u ∈ Icc a b, ContinuousWithinAt (fun v ↦ M v ω) (Ici u ∩ Icc a b) u) →
        ∀ t : Icc a b, Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 (M (min t.1 (σ ω)) ω)) :=
      fun ω hrc t ↦ tendsto_min_dyadicCeilGrid_of_rightContinuous hlt hrc t.2 (hσ_mem ω)
    have hae_tend : ∀ t : Icc a b, ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 (M (min t.1 (σ ω)) ω)) := fun t ↦
      hM_rc.mono fun ω hω ↦ hptwise_tend ω hω t
    have hasm_t : ∀ t : Icc a b, AEStronglyMeasurable[ℱ t.1] (fun ω ↦ M (min t.1 (σ ω)) ω) μ :=
      fun t ↦ TauCeti.MeasureTheory.aestronglyMeasurable_of_tendsto_ae'
        (fun n ↦ ((hYn_mg n).1 t).aestronglyMeasurable) (hae_tend t)
    have hlp_t : ∀ t : Icc a b, MemLp (fun ω ↦ M (min t.1 (σ ω)) ω) p μ := fun t ↦
      memLp_iff.mpr ((Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n ↦ by
        rw [eLpNorm_congr_ae (hYn_ce_b n t)]; exact eLpNorm_condExp_le_eLpNorm (M b) hp)
        (fun n ↦ ((hYn_mg n).1 t).mono (ℱ.le t.1) |>.aestronglyMeasurable)
        ((hasm_t t).mono (ℱ.le t.1)) (hae_tend t)).trans_lt hMb_lp.eLpNorm_lt_top)
    have hYn_L1 : ∀ t : Icc a b,
        Tendsto (fun n ↦ eLpNorm (Yn n t - fun ω ↦ M (min t.1 (σ ω)) ω) 1 μ) atTop (𝓝 0) :=
      fun t ↦ tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
        (fun n ↦ ((hYn_mg n).1 t).mono (ℱ.le t.1) |>.aestronglyMeasurable)
        (memLp_one_iff_integrable.mpr ((hlp_t t).integrable hp))
        (((hMb_lp.integrable hp).uniformIntegrable_condExp
          (fun n ↦ ((isStoppingTime_const ℱI t).min (hτn_st n)).measurableSpace_le)).1.ae_eq
          fun n ↦ (hYn_ce_b n t).symm)
        (hae_tend t)
    have hce_st : ∀ s t : Icc a b, s ≤ t →
        μ[fun ω ↦ M (min t.1 (σ ω)) ω | ℱ s.1] =ᵐ[μ] fun ω ↦ M (min s.1 (σ ω)) ω :=
      fun s t hst ↦ by
        have hce_diff : ∀ n, eLpNorm (μ[fun ω ↦ M (min t.1 (σ ω)) ω | ℱ s.1] - Yn n s) 1 μ ≤
            eLpNorm ((fun ω ↦ M (min t.1 (σ ω)) ω) - Yn n t) 1 μ := fun n ↦ by
          refine (eLpNorm_congr_ae ?_).trans_le
            (eLpNorm_condExp_le_eLpNorm (m := ℱ s.1) _ le_rfl)
          filter_upwards [condExp_sub ((hlp_t t).integrable hp) ((hYn_mg n).integrable t) (ℱ s.1),
            (hYn_mg n).2 s t hst] with ω h1 h2
          change μ[Yn n t | ℱ s.1] ω = Yn n s ω at h2
          simp [h1, h2]
        have hYn_t' : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ M (min t.1 (σ ω)) ω) - Yn n t) 1 μ)
            atTop (𝓝 0) := by
          simpa [eLpNorm_sub_comm] using hYn_L1 t
        have hsum_tend : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ M (min t.1 (σ ω)) ω) - Yn n t) 1 μ +
            eLpNorm (Yn n s - fun ω ↦ M (min s.1 (σ ω)) ω) 1 μ) atTop (𝓝 0) := by
          simpa only [add_zero] using hYn_t'.add (hYn_L1 s)
        have heLp_zero : eLpNorm (μ[fun ω ↦ M (min t.1 (σ ω)) ω | ℱ s.1] -
            fun ω ↦ M (min s.1 (σ ω)) ω) 1 μ = 0 := by
          refine le_antisymm (ge_of_tendsto' hsum_tend fun n ↦ ?_) bot_le
          calc eLpNorm (μ[fun ω ↦ M (min t.1 (σ ω)) ω | ℱ s.1] -
                  fun ω ↦ M (min s.1 (σ ω)) ω) 1 μ
              = eLpNorm ((μ[fun ω ↦ M (min t.1 (σ ω)) ω | ℱ s.1] - Yn n s) +
                  (Yn n s - fun ω ↦ M (min s.1 (σ ω)) ω)) 1 μ := by congr 1; ext ω; simp
            _ ≤ eLpNorm (μ[fun ω ↦ M (min t.1 (σ ω)) ω | ℱ s.1] - Yn n s) 1 μ +
                  eLpNorm (Yn n s - fun ω ↦ M (min s.1 (σ ω)) ω) 1 μ := eLpNorm_add_le le_rfl
            _ ≤ _ := add_le_add_left (hce_diff n) _
        filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp heLp_zero] with ω hω
        exact sub_eq_zero.mp hω
    refine ⟨fun t ht ↦ hasm_t ⟨t, ht⟩, fun t ht ↦ hlp_t ⟨t, ht⟩,
      fun s hs t ht hst ↦ hce_st ⟨s, hs⟩ ⟨t, ht⟩ hst, fun hrc_all t ht ↦
      stronglyMeasurable_of_tendsto (m := ℱ t) atTop (fun n ↦ (hYn_mg n).1 ⟨t, ht⟩)
        (tendsto_pi_nhds.mpr fun ω ↦ hptwise_tend ω (hrc_all ω) ⟨t, ht⟩)⟩

end StoppingMeasurability

end PreStoppingAndJumpControl

/-! ### Part 4: Concrete nontrivial non-vacuity witness -/

section Witnesses

/-- Deterministic jump-path witness on $[0, 1]$ demonstrating nontriviality of
`tendsto_dyadicKernelSum_pathwiseKernelIntegral` and `latticeExitTime`. -/
theorem exists_nontrivial_deterministic_cadlag_kernel_witness :
    ∃ (K K' M : ℝ → ℤ → ℝ),
      (∀ y ∈ ({0} : Finset ℤ), ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc (0 : ℝ) 1) u) ∧
      (∀ y ∈ ({0} : Finset ℤ), ContinuousOn (fun u ↦ K' u y) (Icc (0 : ℝ) 1)) ∧
      (∀ y ∈ ({0} : Finset ℤ), IsCadlag (fun t : Icc (0 : ℝ) 1 ↦ M t.1 y)) ∧
      Tendsto (fun n ↦ dyadicKernelSum 0 1 n ({0} : Finset ℤ) K M (2 ^ n)) atTop
        (𝓝 (pathwiseKernelIntegral 0 1 ({0} : Finset ℤ) K K' M)) ∧
      pathwiseKernelIntegral 0 1 ({0} : Finset ℤ) K K' M = 3 / 2 ∧
      latticeExitTime 0 1 ({0} : Finset ℤ) (1 / 2) (fun t y (_ : Unit) ↦ M t y) () = 1 / 2 := by
  let K : ℝ → ℤ → ℝ := fun s _ ↦ s + 1
  let K' : ℝ → ℤ → ℝ := fun _ _ ↦ 1
  let M : ℝ → ℤ → ℝ := fun t _ ↦ if (1 / 2 : ℝ) ≤ t then 1 else 0
  have hK : ∀ y ∈ ({0} : Finset ℤ), ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc (0 : ℝ) 1) u := fun _ _ u _ ↦
    ((hasDerivAt_id u).add_const (1 : ℝ)).hasDerivWithinAt
  have hK' : ∀ y ∈ ({0} : Finset ℤ), ContinuousOn (fun u ↦ K' u y) (Icc (0 : ℝ) 1) :=
    fun _ _ ↦ continuousOn_const
  have hM : ∀ y ∈ ({0} : Finset ℤ), IsCadlag (fun t : Icc (0 : ℝ) 1 ↦ M t.1 y) := fun _ _ ↦
    ⟨fun t ↦ by
      rcases le_or_gt (1 / 2 : ℝ) t.1 with hge | hlt
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
          (ite_eq_left hge)
        filter_upwards [self_mem_nhdsWithin] with s (hs : t.1 < s.1)
        exact ite_eq_left (hge.trans hs.le)
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
          (ite_eq_right hlt.not_ge)
        filter_upwards [nhdsWithin_le_nhds
          ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt)] with
            s (hs : s.1 < 1 / 2)
        exact ite_eq_right hs.not_ge,
     fun t ↦ by
      rcases le_or_gt t.1 (1 / 2 : ℝ) with hle | hgt
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s.1 < t.1)
        exact (ite_eq_right (hs.trans_le hle).not_ge).symm
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds
          ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt)] with
            s (hs : 1 / 2 < s.1)
        exact (ite_eq_left hs.le).symm⟩
  refine ⟨K, K', M, hK, hK', hM,
    tendsto_dyadicKernelSum_pathwiseKernelIntegral (by norm_num) _ hK hK' hM, ?_, ?_⟩
  · have hint : ∫ u in (0 : ℝ)..1, K' u 0 * (M u 0 - M 0 0) = 1 / 2 := by
      have hfn : (fun u : ℝ ↦ K' u 0 * (M u 0 - M 0 0)) =
          Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
        ext u; dsimp only [K', M]
        rw [ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0), sub_zero, one_mul]
        by_cases hu : (1 / 2 : ℝ) ≤ u
        · rw [ite_eq_left hu, indicator_of_mem hu]
        · rw [ite_eq_right hu, indicator_of_notMem hu]
      have hset : Ioc (0 : ℝ) 1 ∩ Ici (1 / 2 : ℝ) = Icc (1 / 2 : ℝ) 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
      rw [hfn, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        setIntegral_indicator measurableSet_Ici,
        setIntegral_congr_set (by rw [hset])]
      simp; norm_num
    rw [pathwiseKernelIntegral_def, Finset.sum_singleton, hint]; simp [K, M]; norm_num
  · rw [latticeExitTime_def]
    have hset : ({τ ∈ Icc (0 : ℝ) 1 | ∃ y ∈ ({0} : Finset ℤ), (1 / 2 : ℝ) < |M τ y|} ∪ {1}) =
        Icc (1 / 2 : ℝ) 1 := by
      ext τ; simp only [mem_union, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left,
        mem_singleton_iff, mem_Icc, M]
      constructor
      · rintro (⟨⟨_, hτ1⟩, hlt⟩ | rfl)
        · split_ifs at hlt with h
          · exact ⟨h, hτ1⟩
          · norm_num at hlt
        · norm_num
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨⟨by linarith, h2⟩, by rw [ite_eq_left h1]; norm_num⟩
    rw [hset, csInf_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)]

end Witnesses

end ProbabilityTheory.DiscreteHeat
