module

public import PaperLib.Analysis.HerzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.Analysis.HerzSpace.Interpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Hardy–Littlewood and Cube Maximal Operators on Herz Spaces

This module develops the axis-parallel cube maximal function on `EuclideanSpace ℝ ι`, shared
dyadic-shell and three-zone Herz norm estimates, and the Li–Yang / Drihem Hardy–Littlewood
maximal boundedness theorems on homogeneous and inhomogeneous Herz spaces:

1. **Shared dyadic-shell and three-zone Herz machinery**: exact Haar shell measure, local `AE`
   strong measurability from finite Herz norm, `L¹`-on-shell Hölder bounds, and general
   three-zone (`eHomHerzNorm_le_of_three_zone`) and core-tail (`eInhomHerzNorm_le_of_core_tail`)
   reduction principles.
2. **Axis-parallel cube maximal function** `MeasureTheory.cubeMaximalFunction` on
   `EuclideanSpace ℝ ι`, with its supremum/measurability API and two-sided pointwise comparison
   against `TauCeti.maximalFunction`.
3. **Hardy–Littlewood maximal boundedness** (`thm:herz-maximal`): boundedness of
   `TauCeti.uncenteredMaximalFunction`, `TauCeti.maximalFunction`, and
   `MeasureTheory.cubeMaximalFunction` on `eHomHerzNorm`, `eInhomHerzNorm`, `MemHomHerz`, and
   `MemInhomHerz` for $1 < p < \infty$, $0 < q \le \infty$, and
   $-n/p < \alpha < n(1 - 1/p)$.

## Main declarations

* `MeasureTheory.cubeMaximalFunction`: axis-parallel cube maximal function on `EuclideanSpace ℝ ι`,
  with `MeasureTheory.cubeMaximalFunction_def`, `MeasureTheory.setLAverage_le_cubeMaximalFunction`,
  `MeasureTheory.cubeMaximalFunction_le`, `MeasureTheory.lt_cubeMaximalFunction_iff`,
  `MeasureTheory.lowerSemicontinuous_cubeMaximalFunction`,
  `MeasureTheory.measurable_cubeMaximalFunction`,
  `MeasureTheory.mul_maximalFunction_le_cubeMaximalFunction`, and
  `MeasureTheory.cubeMaximalFunction_le_mul_maximalFunction`.
* `MeasureTheory.exists_eHomHerzNorm_uncenteredMaximalFunction_le`,
  `MeasureTheory.exists_eInhomHerzNorm_uncenteredMaximalFunction_le`,
  `MeasureTheory.exists_eHomHerzNorm_maximalFunction_le`,
  `MeasureTheory.exists_eInhomHerzNorm_maximalFunction_le`,
  `MeasureTheory.exists_eHomHerzNorm_cubeMaximalFunction_le`,
  `MeasureTheory.exists_eInhomHerzNorm_cubeMaximalFunction_le`: Hardy–Littlewood maximal
  boundedness on homogeneous and inhomogeneous Herz spaces.
* `MeasureTheory.MemHomHerz.uncenteredMaximalFunction`,
  `MeasureTheory.MemInhomHerz.uncenteredMaximalFunction`,
  `MeasureTheory.MemHomHerz.maximalFunction`, `MeasureTheory.MemInhomHerz.maximalFunction`,
  `MeasureTheory.MemHomHerz.cubeMaximalFunction`, `MeasureTheory.MemInhomHerz.cubeMaximalFunction`:
  membership preservation corollaries.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Shared Dyadic Shell, Countable Minkowski, and Three-Zone Machinery -/

section SharedMachinery

variable {E F : Type*}

/-- Exact additive Haar measure of the homogeneous dyadic shell `herzShell E k`. -/
theorem measure_herzShell_eq [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (k : ℤ) :
    μ (herzShell E k) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(finrank ℝ E : ℝ))) *
        (2 : ℝ) ^ ((k : ℝ) * (finrank ℝ E : ℝ))) * μ (Metric.ball (0 : E) 1) := by
  have hsub : herzBall E (k - 1) ⊆ herzBall E k := herzBall_mono (by omega)
  rw [herzShell_def, measure_sdiff hsub (measurableSet_herzBall _).nullMeasurableSet
    measure_ball_lt_top.ne, measure_herzBall_eq μ k, measure_herzBall_eq μ (k - 1),
    ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne)]
  congr 1
  rw [← ENNReal.ofReal_sub _ (zpow_nonneg zero_le_two _)]
  congr 1
  have h1 : (2 : ℝ) ^ (k * (finrank ℝ E : ℤ)) = (2 : ℝ) ^ ((k : ℝ) * (finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have h2 : (2 : ℝ) ^ ((k - 1) * (finrank ℝ E : ℤ)) =
      (2 : ℝ) ^ (-(finrank ℝ E : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add two_pos]; push_cast; congr 1; ring
  rw [h1, h2]; ring

/-- Strictly positive additive Haar measure of `herzShell E k` in positive dimension. -/
theorem measure_herzShell_pos [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (k : ℤ) : 0 < μ (herzShell E k) := by
  rw [measure_herzShell_eq]
  have hlt : (2 : ℝ) ^ (-(finrank ℝ E : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_neg_of_pos (Nat.cast_pos.mpr finrank_pos))
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hlt) (by positivity))).ne'
    (Metric.measure_ball_pos μ 0 one_pos).ne'

/-- Distance lower bound between separated dyadic shells `herzShell E j` and `herzShell E k`
when `j ≤ k - 2`. -/
theorem dist_herzShell_inner [SeminormedAddCommGroup E] {k j : ℤ} (hjk : j ≤ k - 2) {x y : E}
    (hx : x ∈ herzShell E k) (hy : y ∈ herzShell E j) : (2 : ℝ) ^ (k - 2) ≤ ‖x - y‖ := by
  rw [mem_herzShell_iff, dist_zero_right] at hx hy
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 2) := zpow_le_zpow_right₀ one_le_two hjk
  have hk2 : (2 : ℝ) ^ (k - 1) - (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 2) := by
    rw [show (k - 1 : ℤ) = (k - 2) + 1 by omega, zpow_add_one₀ two_ne_zero]; ring
  linarith [norm_sub_norm_le x y, hx.1, hy.2, h2j, hk2]

/-- Distance lower bound between `herzShell E k` (`2 ≤ k`) and the unit ball `herzBall E 0`. -/
theorem dist_herzBall_zero_herzShell [SeminormedAddCommGroup E] {k : ℤ} (hk : 2 ≤ k) {x y : E}
    (hx : x ∈ herzShell E k) (hy : y ∈ herzBall E 0) : (2 : ℝ) ^ (k - 2) ≤ ‖x - y‖ := by
  rw [mem_herzShell_iff, dist_zero_right] at hx
  rw [mem_herzBall_iff, dist_zero_right, zpow_zero] at hy
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := one_le_zpow₀ one_le_two (by omega)
  have hk2 : (2 : ℝ) ^ (k - 1) - (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 2) := by
    rw [show (k - 1 : ℤ) = (k - 2) + 1 by omega, zpow_add_one₀ two_ne_zero]; ring
  linarith [norm_sub_norm_le x y, hx.1, hy, h1, hk2]

/-- Finite homogeneous Herz norm (`0 < p, q`) implies `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_of_eHomHerzNorm_lt_top [NormedAddCommGroup E]
    [MeasurableSpace E] [TopologicalSpace F] [ENorm F]
    [TopologicalSpace.PseudoMetrizableSpace F]
    {μ : Measure E} [NullSingletonClass μ] {α : ℝ} {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q)
    {f : E → F} (hf : eHomHerzNorm μ α p q f < ∞) :
    AEStronglyMeasurable f μ := by
  have : NeZero p := ⟨hp.ne'⟩
  have hk (k : ℤ) : AEStronglyMeasurable f (μ.restrict (herzShell E k)) := by
    have hle : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E k)) < ∞ :=
      (le_eFamLpNorm hq _ k).trans_lt (eHomHerzNorm_eq_eFamLpNorm μ α p q f ▸ hf)
    have hpos : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
    have hne : eLpNorm f p (μ.restrict (herzShell E k)) ≠ ∞ := by
      intro htop; rw [htop, ENNReal.mul_top hpos] at hle; exact lt_irrefl ∞ hle
    exact aestronglyMeasurable_of_eLpNorm_ne_top hne
  have hu : AEStronglyMeasurable f (μ.restrict (⋃ k : ℤ, herzShell E k)) :=
    aestronglyMeasurable_iUnion_iff.mpr hk
  rwa [iUnion_herzShell_eq_compl_zero, restrict_compl_singleton] at hu

/-- Finite inhomogeneous Herz norm (`0 < p, q`) implies `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_of_eInhomHerzNorm_lt_top [PseudoMetricSpace E] [Zero E]
    [MeasurableSpace E] [TopologicalSpace F] [ENorm F]
    [TopologicalSpace.PseudoMetrizableSpace F]
    {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q)
    {f : E → F} (hf : eInhomHerzNorm μ α p q f < ∞) :
    AEStronglyMeasurable f μ := by
  have : NeZero p := ⟨hp.ne'⟩
  have hk (k : ℕ) : AEStronglyMeasurable f (μ.restrict (inhomHerzShell E k)) := by
    have hsh : eInhomHerzShellNorm μ α p q f < ∞ :=
      (eInhomHerzShellNorm_lt_top_iff hq μ α p f).mpr hf
    have hle : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (inhomHerzShell E k)) < ∞ :=
      (le_eFamLpNorm hq _ k).trans_lt (eInhomHerzShellNorm_eq_eFamLpNorm μ α p q f ▸ hsh)
    have hpos : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
    have hne : eLpNorm f p (μ.restrict (inhomHerzShell E k)) ≠ ∞ := by
      intro htop; rw [htop, ENNReal.mul_top hpos] at hle; exact lt_irrefl ∞ hle
    exact aestronglyMeasurable_of_eLpNorm_ne_top hne
  have hu : AEStronglyMeasurable f (μ.restrict (⋃ k : ℕ, inhomHerzShell E k)) :=
    aestronglyMeasurable_iUnion_iff.mpr hk
  rwa [iUnion_inhomHerzShell_eq_univ, Measure.restrict_univ] at hu

/-- Countable Minkowski inequality for `eLpNorm` (`1 ≤ r < ∞`, indexed by `ℕ`). -/
theorem eLpNorm_tsum_nat_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞) {u : ℕ → α → ℝ≥0∞}
    (hu : ∀ j, AEMeasurable (u j) ν) :
    eLpNorm (fun x ↦ ∑' j : ℕ, u j x) r ν ≤ ∑' j : ℕ, eLpNorm (u j) r ν := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  let S : ℕ → α → ℝ≥0∞ := fun N x ↦ ∑ j ∈ Finset.range N, u j x
  have hS_meas (N : ℕ) : AEMeasurable (S N) ν := Finset.aemeasurable_fun_sum _ fun j _ ↦ hu j
  have hS_sup (x : α) : ⨆ N : ℕ, S N x = ∑' j : ℕ, u j x := by
    refine le_antisymm (iSup_le fun N ↦ sum_le_tsum _) ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    by_cases hne : s.Nonempty
    · refine (Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))).trans
        (le_iSup (fun n ↦ S n x) (s.sup id + 1))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have htsum_meas : AEMeasurable (fun x ↦ ∑' j : ℕ, u j x) ν := by
    rw [show (fun x ↦ ∑' j : ℕ, u j x) = fun x ↦ ⨆ N : ℕ, S N x from funext fun x ↦ (hS_sup x).symm]
    exact .iSup hS_meas
  have hS_eLp (N : ℕ) : eLpNorm (S N) r ν ≤ ∑' j : ℕ, eLpNorm (u j) r ν := by
    have hfin : eLpNorm (∑ j ∈ Finset.range N, u j) r ν ≤
        ∑ j ∈ Finset.range N, eLpNorm (u j) r ν := eLpNorm_sum_le hr1
    rw [show S N = ∑ j ∈ Finset.range N, u j by ext x; simp [S]]
    exact hfin.trans (sum_le_tsum _)
  have hpow_sup (x : α) : (∑' j : ℕ, u j x) ^ r.toReal = ⨆ N : ℕ, S N x ^ r.toReal := by
    rw [← hS_sup x]
    exact ((ENNReal.strictMono_rpow_of_pos hrr).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hrr.ne').2).map_iSup _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top htsum_meas.aestronglyMeasurable]
  simp_rw [eNorm_eq_self, hpow_sup]
  rw [lintegral_iSup' (fun N ↦ (hS_meas N).pow_const _) (.of_forall fun x m n hmn ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hrr.le)]
  have hstep (N : ℕ) : ∫⁻ x, S N x ^ r.toReal ∂ν ≤ (∑' j : ℕ, eLpNorm (u j) r ν) ^ r.toReal := by
    have h1 := ENNReal.rpow_le_rpow (hS_eLp N) hrr.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top (hS_meas N).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hrr.ne', ENNReal.rpow_one] at h1
    simpa only [eNorm_eq_self] using h1
  exact (ENNReal.rpow_le_rpow (iSup_le hstep) (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hrr.ne', ENNReal.rpow_one])

/-- Countable Minkowski inequality for `eLpNorm` (`1 ≤ r < ∞`, indexed by `ℤ`). -/
theorem eLpNorm_tsum_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞) {u : ℤ → α → ℝ≥0∞}
    (hu : ∀ j, AEMeasurable (u j) ν) :
    eLpNorm (fun x ↦ ∑' j : ℤ, u j x) r ν ≤ ∑' j : ℤ, eLpNorm (u j) r ν := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  simp_rw [← e.tsum_eq]
  exact eLpNorm_tsum_nat_le hr1 hr_top fun n ↦ hu (e n)

theorem setLIntegral_le_of_measure_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [TopologicalSpace F] [ContinuousENorm F]
    {S : Set E} {s : ℝ}
    (hμS : μ S ≤ ENNReal.ofReal ((2 : ℝ) ^ (s * finrank ℝ E)) * μ (Metric.ball 0 1))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : E → F} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ y in S, ‖g y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (s * finrank ℝ E)) * μ (Metric.ball 0 1)) ^
        (1 - 1 / p.toReal) * eLpNorm g p (μ.restrict S) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p)
    (μ := μ.restrict S) hp hg.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hg.restrict, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one, mul_comm] at h1
  have hexp : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (zero_le_one.trans hp1))
  exact h1.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hμS hexp) _)

theorem eLpNorm_const_le_of_measure_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) {T : Set E} {t : ℝ}
    (hμT : μ T ≤ ENNReal.ofReal ((2 : ℝ) ^ (t * finrank ℝ E)) * μ (Metric.ball 0 1))
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞) (c : ℝ≥0∞) :
    eLpNorm (fun _ : E ↦ c) r (μ.restrict T) ≤
      c * (ENNReal.ofReal ((2 : ℝ) ^ (t * finrank ℝ E)) *
        μ (Metric.ball 0 1)) ^ (1 / r.toReal) := by
  have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top aestronglyMeasurable_const]
  simp only [eNorm_eq_self, lintegral_const, Measure.restrict_apply_univ]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hrr.ne', ENNReal.rpow_one]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hμT (by positivity)) _

/-- Hölder bound for `∫⁻ y in herzShell E j, ‖g y‖ₑ ∂μ` in terms of `eLpNorm g p` (`1 ≤ p`). -/
theorem setLIntegral_herzShell_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (j : ℤ) {g : E → F} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ y in herzShell E j, ‖g y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1)) ^
        (1 - 1 / p.toReal) * eLpNorm g p (μ.restrict (herzShell E j)) :=
  setLIntegral_le_of_measure_le μ
    (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
      measure_herzShell_le μ j) hp hg

/-- Constant `eLpNorm` bound on `herzShell E k` (`0 < r < ∞`). -/
theorem eLpNorm_const_herzShell_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞) (k : ℤ) (c : ℝ≥0∞) :
    eLpNorm (fun _ : E ↦ c) r (μ.restrict (herzShell E k)) ≤
      c * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * finrank ℝ E)) *
        μ (Metric.ball 0 1)) ^ (1 / r.toReal) :=
  eLpNorm_const_le_of_measure_le μ
    (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
      measure_herzShell_le μ k) hr0 hr_top c

/-- Constant `eLpNorm` bound on `herzBall E 0` (`0 < r < ∞`). -/
theorem eLpNorm_const_herzBall_zero_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞) (c : ℝ≥0∞) :
    eLpNorm (fun _ : E ↦ c) r (μ.restrict (herzBall E 0)) ≤
      c * (ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℝ) * finrank ℝ E)) *
        μ (Metric.ball 0 1)) ^ (1 / r.toReal) :=
  eLpNorm_const_le_of_measure_le μ (by simp [herzBall_def]) hr0 hr_top c

/-- Finiteness of the geometric `eFamLpNorm` sequence `m ↦ r ^ (m + 1)` for `r < 1` and `0 < q`. -/
theorem eFamLpNorm_geom_succ_lt_top {r : ℝ≥0∞} (hr : r < 1) {q : ℝ≥0∞} (hq : 0 < q) :
    eFamLpNorm q (fun m : ℕ ↦ r ^ (m + 1)) < ∞ := by
  have hle : eFamLpNorm q (fun m : ℕ ↦ r ^ (m + 1)) ≤ eFamLpNorm q fun m : ℕ ↦ r ^ m :=
    eFamLpNorm_mono fun m ↦ by rw [pow_succ]; exact mul_le_of_le_one_right zero_le hr.le
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact hle.trans_lt (by
      simpa [eFamLpNorm_exponent_top] using
        (iSup_le fun m ↦ pow_le_one₀ zero_le hr.le).trans_lt ENNReal.one_lt_top)
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
    have hrq : r ^ q.toReal < 1 := by simpa using ENNReal.rpow_lt_rpow hr hqr
    refine hle.trans_lt ?_
    rw [eFamLpNorm_eq_tsum hq.ne' hq_top]
    have heq : (fun m : ℕ ↦ (r ^ m) ^ q.toReal) = fun m : ℕ ↦ (r ^ q.toReal) ^ m := by
      ext m; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
        ENNReal.rpow_natCast]
    rw [heq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (tsum_geometric_lt_top.mpr hrq).ne

/-- **Three-zone dyadic reduction principle** for `eHomHerzNorm`: inner, diagonal, and outer
shell-wise `L^r` estimates combine via Minkowski's inequality and discrete geometric Young
convolution (`1 ≤ r < ∞`, `0 < q ≤ ∞`). -/
theorem eHomHerzNorm_le_of_three_zone [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {α : ℝ} {r q : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞) (hq : 0 < q)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) {C_off C_diag : ℝ≥0∞}
    (hC_off : C_off ≠ ∞) (hC_diag : C_diag ≠ ∞) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Tf : E → ℝ≥0∞) (u : ℤ → E → ℝ≥0∞) (ε : ℤ → ℝ≥0∞),
      AEMeasurable Tf μ → (∀ j, AEMeasurable (u j) μ) →
      (∀ x, Tf x ≤ ∑' j : ℤ, u j x) →
      (∀ k j : ℤ, j ≤ k - 2 →
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) r (μ.restrict (herzShell E k)) ≤
          C_off * ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) * ε j) →
      (∀ k j : ℤ, k - 1 ≤ j → j ≤ k + 1 →
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) r (μ.restrict (herzShell E k)) ≤
          C_diag * ε j) →
      (∀ k j : ℤ, k + 2 ≤ j →
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) r (μ.restrict (herzShell E k)) ≤
          C_off * ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) * ε j) →
      eHomHerzNorm μ α r q Tf ≤ C * eSeqLpNorm q ε := by
  set θ : ℝ := min θ₁ θ₂
  have hθ_pos : 0 < θ := lt_min hθ₁ hθ₂
  set a : ℝ := (2 : ℝ) ^ (-θ)
  have ha0 : 0 < a := Real.rpow_pos_of_pos two_pos _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ_pos)
  obtain ⟨c_y, hc_y_pos, hc_y⟩ := exists_eSeqLpNorm_geom_conv_le ha0 ha1 hq
  let C₀ : ℝ≥0∞ := max (max C_off (C_diag * ENNReal.ofReal ((2 : ℝ) ^ θ))) 1
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hC₀_top : C₀ ≠ ∞ := max_ne_top
    (max_ne_top hC_off (ENNReal.mul_ne_top hC_diag ENNReal.ofReal_ne_top)) ENNReal.one_ne_top
  refine ⟨C₀.toNNReal * c_y,
    mul_pos (ENNReal.toNNReal_pos hC₀_pos.ne' hC₀_top) hc_y_pos,
    fun Tf u ε hTf hu hpt h_in h_diag h_out ↦ ?_⟩
  have hterm (k j : ℤ) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) r (μ.restrict (herzShell E k)) ≤
        C₀ * ENNReal.ofReal (a ^ (j - k).natAbs) * ε j := by
    have ha_pow : a ^ (j - k).natAbs = (2 : ℝ) ^ (-((j - k).natAbs : ℝ) * θ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    by_cases h1 : j ≤ k - 2
    · refine (h_in k j h1).trans (mul_le_mul_left (mul_le_mul'
        ((le_max_left _ _).trans (le_max_left _ _)) (ENNReal.ofReal_le_ofReal ?_)) _)
      rw [ha_pow]; refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hjk : ((j - k : ℤ) : ℝ) = -((j - k).natAbs : ℝ) := by
        have hk : (0 : ℤ) ≤ k - j := by omega
        have hreal : (((k - j).toNat : ℤ) : ℝ) = ((k - j : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hk
        rw [show (j - k).natAbs = (k - j).toNat by omega]; push_cast at hreal ⊢; linarith
      rw [hjk]; nlinarith [min_le_left θ₁ θ₂, Nat.cast_nonneg (α := ℝ) (j - k).natAbs]
    · by_cases h2 : k + 2 ≤ j
      · refine (h_out k j h2).trans (mul_le_mul_left (mul_le_mul'
          ((le_max_left _ _).trans (le_max_left _ _)) (ENNReal.ofReal_le_ofReal ?_)) _)
        rw [ha_pow]; refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hkj : ((k - j : ℤ) : ℝ) = -((j - k).natAbs : ℝ) := by
          have hj : (0 : ℤ) ≤ j - k := by omega
          have hreal : (((j - k).toNat : ℤ) : ℝ) = ((j - k : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hj
          rw [show (j - k).natAbs = (j - k).toNat by omega]; push_cast at hreal ⊢; linarith
        rw [hkj]; nlinarith [min_le_right θ₁ θ₂, Nat.cast_nonneg (α := ℝ) (j - k).natAbs]
      · refine (h_diag k j (by omega) (by omega)).trans (mul_le_mul_left ?_ _)
        have hle1 : ((j - k).natAbs : ℝ) ≤ 1 := by exact_mod_cast (show (j - k).natAbs ≤ 1 by omega)
        have hone : (1 : ℝ) ≤ (2 : ℝ) ^ θ * a ^ (j - k).natAbs := by
          rw [ha_pow, ← Real.rpow_add two_pos]
          exact Real.one_le_rpow one_le_two (by nlinarith)
        calc C_diag = C_diag * ENNReal.ofReal 1 := by simp
          _ ≤ C_diag * ENNReal.ofReal ((2 : ℝ) ^ θ * a ^ (j - k).natAbs) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hone) _
          _ = C_diag * ENNReal.ofReal ((2 : ℝ) ^ θ) * ENNReal.ofReal (a ^ (j - k).natAbs) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ ≤ C₀ * ENNReal.ofReal (a ^ (j - k).natAbs) :=
              mul_le_mul_left ((le_max_right _ _).trans (le_max_left _ _)) _
  have hshell (k : ℤ) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm Tf r (μ.restrict (herzShell E k)) ≤
        C₀ * ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j := by
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm Tf r (μ.restrict (herzShell E k))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm (fun x ↦ ∑' j : ℤ, u j x) r (μ.restrict (herzShell E k)) :=
          mul_le_mul_right (eLpNorm_mono_eNorm hTf.restrict.aestronglyMeasurable
            fun x ↦ by simpa only [eNorm_eq_self] using hpt x) _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ∑' j : ℤ, eLpNorm (u j) r (μ.restrict (herzShell E k)) :=
          mul_le_mul_right (eLpNorm_tsum_le hr1 hr_top fun j ↦ (hu j).restrict) _
      _ = ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm (u j) r (μ.restrict (herzShell E k)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : ℤ, C₀ * ENNReal.ofReal (a ^ (j - k).natAbs) * ε j := tsum_le_tsum (hterm k)
      _ = C₀ * ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j := by
          simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  calc eHomHerzNorm μ α r q Tf
    _ ≤ eFamLpNorm q fun k : ℤ ↦ C₀ * ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j := by
        rw [eHomHerzNorm_eq_eFamLpNorm]; exact eFamLpNorm_mono hshell
    _ = C₀ * eSeqLpNorm q (fun k : ℤ ↦ ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) := by
        rw [eFamLpNorm_const_mul, ite_eq_right hq.ne']; rfl
    _ ≤ C₀ * (c_y * eSeqLpNorm q ε) := mul_le_mul_right (hc_y ε) _
    _ = (C₀.toNNReal * c_y : ℝ≥0) * eSeqLpNorm q ε := by
        push_cast; rw [ENNReal.coe_toNNReal hC₀_top, mul_assoc]

/-- Homogeneous Herz norm of the outer cutoff `(herzBall E 0)ᶜ.indicator ‖f ·‖ₑ` is bounded by
the positive-shell tail of `eInhomHerzNorm μ α p q f`. -/
theorem eHomHerzNorm_compl_ball_zero_le [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [ContinuousENorm F] (μ : Measure E) (α : ℝ)
    (p q : ℝ≥0∞) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eHomHerzNorm μ α p q ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) ≤
      eFamLpNorm q fun m : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1))) := by
  rw [eHomHerzNorm_eq_eFamLpNorm]
  refine eFamLpNorm_support_subset_le (f := fun m : ℕ ↦ (m : ℤ) + 1)
    (fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)) (fun k hk ↦ ?_) (fun m ↦ ?_)
  · have hk0 : k ≤ 0 := by
      by_contra hnot; obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
      exact hk ⟨m, by dsimp; omega⟩
    have hdisj : (herzBall E 0)ᶜ ∩ herzShell E k = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_herzBall_iff, mem_herzShell_iff,
        dist_zero_right, zpow_zero, mem_empty_iff_false, iff_false, not_and]
      intro hx _ h_lt; exact hx (h_lt.trans_le (zpow_le_one_of_nonpos₀ one_le_two hk0))
    have heq0 : eLpNorm ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) p
        (μ.restrict (herzShell E k)) = 0 := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall 0).compl.nullMeasurableSet,
        Measure.restrict_restrict (measurableSet_herzBall 0).compl, hdisj, Measure.restrict_empty,
        eLpNorm_measure_zero]
    simp [heq0]
  · have hsub : herzShell E ((m : ℤ) + 1) ⊆ (herzBall E 0)ᶜ := by
      rw [← iUnion_herzShell_succ_eq_compl_herzBall_zero]
      exact subset_iUnion (fun n : ℕ ↦ herzShell E ((n : ℤ) + 1)) m
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall 0).compl.nullMeasurableSet,
      Measure.restrict_restrict (measurableSet_herzBall 0).compl,
      inter_eq_self_of_subset_right hsub, eLpNorm_eNorm _ hf.restrict]
    push_cast; exact le_rfl

/-- Positive-shell tail of `eInhomHerzNorm` is bounded by `eHomHerzNorm`. -/
theorem eFamLpNorm_tail_le_eHomHerzNorm [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
    (μ : Measure E) (α : ℝ) (r q : ℝ≥0∞) (g : E → ℝ≥0∞) :
    eFamLpNorm q (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm g r (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
      eHomHerzNorm μ α r q g := by
  rw [eHomHerzNorm_eq_eFamLpNorm]
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ) + 1) :=
    fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  refine (eFamLpNorm_mono fun m ↦ ?_).trans (eFamLpNorm_comp_injective_le hinj q _)
  change ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) * _ ≤
    ENNReal.ofReal ((2 : ℝ) ^ ((((m : ℤ) + 1 : ℤ) : ℝ) * α)) * _
  push_cast; exact le_rfl

/-- **Core-tail reduction principle** for `eInhomHerzNorm` (`1 ≤ r`, `0 < q ≤ ∞`). -/
theorem eInhomHerzNorm_le_of_core_tail [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} {α : ℝ} {p r q : ℝ≥0∞}
    (hr1 : 1 ≤ r) {C_core C_tail0 C_infB0 C_hom : ℝ≥0∞}
    (hCc : C_core ≠ ∞) (hCt : C_tail0 ≠ ∞) (hCi : C_infB0 ≠ ∞) (hCh : C_hom ≠ ∞) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Tf T0 Tinf : E → ℝ≥0∞) (f : E → F),
      AEMeasurable Tf μ → (∀ x, Tf x ≤ T0 x + Tinf x) →
      eLpNorm T0 r (μ.restrict (herzBall E 0)) ≤
        C_core * eLpNorm f p (μ.restrict (herzBall E 0)) →
      eFamLpNorm q (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm T0 r (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
          C_tail0 * eLpNorm f p (μ.restrict (herzBall E 0)) →
      eLpNorm Tinf r (μ.restrict (herzBall E 0)) ≤
        C_infB0 * eFamLpNorm q (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) →
      eFamLpNorm q (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm Tinf r (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
          C_hom * eFamLpNorm q (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) →
      eInhomHerzNorm μ α r q Tf ≤ C * eInhomHerzNorm μ α p q f := by
  have hCq_lt := ENNReal.LpAddConst_lt_top q
  let C_tot : ℝ≥0∞ := ENNReal.LpAddConst q * max (C_core + C_tail0) (C_infB0 + C_hom) + 1
  have hC_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one le_add_self
  have hC_top : C_tot ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hCq_lt.ne
    (max_ne_top (ENNReal.add_ne_top.mpr ⟨hCc, hCt⟩) (ENNReal.add_ne_top.mpr ⟨hCi, hCh⟩)),
    ENNReal.one_ne_top⟩
  refine ⟨C_tot.toNNReal, ENNReal.toNNReal_pos hC_pos.ne' hC_top,
    fun Tf T0 Tinf f hTf hpt h0B h0T hinfB hinfT ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_top]
  let X := eLpNorm f p (μ.restrict (herzBall E 0))
  let Y := eFamLpNorm q fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))
  have hsplit : eInhomHerzNorm μ α r q Tf ≤
      ENNReal.LpAddConst q * (eInhomHerzNorm μ α r q T0 + eInhomHerzNorm μ α r q Tinf) := by
    have hmono : eInhomHerzNorm μ α r q Tf ≤ eInhomHerzNorm μ α r q (T0 + Tinf) :=
      eInhomHerzNorm_mono_ae hTf.aestronglyMeasurable
        (.of_forall fun x ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hpt x)
    have htri := eInhomHerzNorm_add_le' μ α r q T0 Tinf
    rw [ENNReal.LpAddConst_of_one_le hr1, mul_one] at htri
    exact hmono.trans htri
  have h0_norm : eInhomHerzNorm μ α r q T0 ≤ C_core * X + C_tail0 * X := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]; exact add_le_add h0B h0T
  have hinf_norm : eInhomHerzNorm μ α r q Tinf ≤ C_infB0 * Y + C_hom * Y := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]; exact add_le_add hinfB hinfT
  calc eInhomHerzNorm μ α r q Tf
    _ ≤ ENNReal.LpAddConst q * ((C_core * X + C_tail0 * X) + (C_infB0 * Y + C_hom * Y)) :=
        hsplit.trans (mul_le_mul_right (add_le_add h0_norm hinf_norm) _)
    _ = ENNReal.LpAddConst q * ((C_core + C_tail0) * X + (C_infB0 + C_hom) * Y) := by
        congr 1; ring
    _ ≤ ENNReal.LpAddConst q * (max (C_core + C_tail0) (C_infB0 + C_hom) * (X + Y)) := by
        refine mul_le_mul_right ?_ _
        rw [mul_add]
        exact add_le_add (mul_le_mul_left (le_max_left _ _) _)
          (mul_le_mul_left (le_max_right _ _) _)
    _ ≤ C_tot * (X + Y) := by rw [← mul_assoc]; exact mul_le_mul_left le_self_add _
    _ = C_tot * eInhomHerzNorm μ α p q f := by rw [eInhomHerzNorm_eq_add_eFamLpNorm]

end SharedMachinery

/-! ### 2. Axis-Parallel Cube Maximal Function on `EuclideanSpace ℝ ι` -/

section CubeMaximalFunction

variable {ι F : Type*} [Fintype ι] [ENorm F]

/-- The **axis-parallel cube maximal function** of `f : EuclideanSpace ℝ ι → F` with respect to
`μ`: the supremum of the averages of `‖f‖ₑ` over all open axis-parallel cubes
`WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r` containing `x`. -/
noncomputable def cubeMaximalFunction (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ⨆ (c : EuclideanSpace ℝ ι) (r : ℝ)
    (_ : x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r),
    ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r, ‖f z‖ₑ ∂μ

theorem cubeMaximalFunction_def (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    cubeMaximalFunction μ f x =
      ⨆ (c : EuclideanSpace ℝ ι) (r : ℝ)
        (_ : x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r),
        ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r, ‖f z‖ₑ ∂μ :=
  rfl

/-- The average of `‖f‖ₑ` over an open axis-parallel cube containing `x` is at most
`cubeMaximalFunction μ f x`. -/
theorem setLAverage_le_cubeMaximalFunction (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → F) {x c : EuclideanSpace ℝ ι} {r : ℝ}
    (hx : x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r) :
    ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r, ‖f z‖ₑ ∂μ ≤
      cubeMaximalFunction μ f x :=
  le_iSup₂_of_le c r
    (le_iSup (fun _ : x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r ↦ _) hx)

/-- Upper bound criterion for `cubeMaximalFunction`. -/
theorem cubeMaximalFunction_le {μ : Measure (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → F} {x : EuclideanSpace ℝ ι} {a : ℝ≥0∞}
    (h : ∀ (c : EuclideanSpace ℝ ι) (r : ℝ), x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r →
      ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r, ‖f z‖ₑ ∂μ ≤ a) :
    cubeMaximalFunction μ f x ≤ a :=
  iSup₂_le fun c r ↦ iSup_le (h c r)

/-- Characterization of strict superlevel sets of `cubeMaximalFunction`. -/
theorem lt_cubeMaximalFunction_iff {μ : Measure (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → F} {x : EuclideanSpace ℝ ι} {t : ℝ≥0∞} :
    t < cubeMaximalFunction μ f x ↔
      ∃ (c : EuclideanSpace ℝ ι) (r : ℝ), x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r ∧
        t < ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r, ‖f z‖ₑ ∂μ := by
  simp only [cubeMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- `cubeMaximalFunction` is lower semicontinuous. -/
theorem lowerSemicontinuous_cubeMaximalFunction (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → F) : LowerSemicontinuous (cubeMaximalFunction μ f) := by
  intro x t ht
  obtain ⟨c, r, hx, hlt⟩ := lt_cubeMaximalFunction_iff.mp ht
  have hopen : IsOpen (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r) :=
    isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  filter_upwards [hopen.mem_nhds hx] with z hz
  exact hlt.trans_le (setLAverage_le_cubeMaximalFunction μ f hz)

/-- `cubeMaximalFunction` is Borel measurable. -/
@[fun_prop]
theorem measurable_cubeMaximalFunction (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → F) : Measurable (cubeMaximalFunction μ f) :=
  (lowerSemicontinuous_cubeMaximalFunction μ f).measurable

/-- Replacing `f` by `‖f ·‖ₑ` leaves `cubeMaximalFunction` unchanged. -/
@[simp]
theorem cubeMaximalFunction_enorm (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → F) :
    cubeMaximalFunction μ (fun y ↦ ‖f y‖ₑ) = cubeMaximalFunction μ f := by
  ext x; simp [cubeMaximalFunction_def]

/-- Pointwise lower bound of `cubeMaximalFunction` by `TauCeti.maximalFunction` for any additive
Haar measure on `EuclideanSpace ℝ ι` (`[Nonempty ι]`). -/
theorem mul_maximalFunction_le_cubeMaximalFunction [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    (ENNReal.ofReal (√(Fintype.card ι : ℝ) ^ Fintype.card ι))⁻¹ *
        TauCeti.maximalFunction μ f x ≤ cubeMaximalFunction μ f x := by
  have hc_pos : 0 < √(Fintype.card ι : ℝ) ^ Fintype.card ι :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _
  rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top]
  refine TauCeti.maximalFunction_le fun r hr ↦ ?_
  have hsub : Metric.ball x r ⊆ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r :=
    PiLp.ball_subset_preimage_ofLp_ball x r
  have hx : x ∈ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r := by
    simp only [mem_preimage, Metric.mem_ball_self hr]
  have hvol_le : μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r) ≤
      ENNReal.ofReal (√(Fintype.card ι : ℝ) ^ Fintype.card ι) * μ (Metric.ball x r) :=
    (measure_mono (preimage_mono ball_subset_closedBall)).trans
      (EuclideanSpace.measure_preimage_ofLp_closedBall_le μ x r)
  have hfin : μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r) ≠ ∞ :=
    (hvol_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)).ne
  calc ⨍⁻ z in Metric.ball x r, ‖f z‖ₑ ∂μ
    _ ≤ μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r) / μ (Metric.ball x r) *
          ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r, ‖f z‖ₑ ∂μ :=
        TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub hfin
    _ ≤ ENNReal.ofReal (√(Fintype.card ι : ℝ) ^ Fintype.card ι) * cubeMaximalFunction μ f x :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hvol_le) (setLAverage_le_cubeMaximalFunction μ f hx)

/-- Pointwise upper bound of `cubeMaximalFunction` by `TauCeti.maximalFunction` for any additive
Haar measure on `EuclideanSpace ℝ ι` (`[Nonempty ι]`). -/
theorem cubeMaximalFunction_le_mul_maximalFunction [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    cubeMaximalFunction μ f x ≤
      ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) *
        TauCeti.maximalFunction μ f x := by
  refine cubeMaximalFunction_le fun c r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball (by simpa only [mem_preimage] using hx)
  set R : ℝ := 2 * √(Fintype.card ι : ℝ) * r
  have hsq : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hR_pos : 0 < R := by positivity
  have hsub : WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r ⊆ Metric.ball x R := by
    intro y hy
    have hxc : dist (WithLp.ofLp x) (WithLp.ofLp c) < r := Metric.mem_ball.mp hx
    have hyc : dist (WithLp.ofLp y) (WithLp.ofLp c) < r := Metric.mem_ball.mp hy
    have hsup : dist (WithLp.ofLp y) (WithLp.ofLp x) < 2 * r := by
      linarith [dist_triangle_right (WithLp.ofLp y) (WithLp.ofLp x) (WithLp.ofLp c)]
    rw [Metric.mem_ball]
    calc dist y x ≤ √(Fintype.card ι : ℝ) * dist (WithLp.ofLp y) (WithLp.ofLp x) :=
          PiLp.dist_le_sqrt_card_mul_dist_ofLp y x
      _ < √(Fintype.card ι : ℝ) * (2 * r) := mul_lt_mul_of_pos_left hsup hsq
      _ = R := by dsimp [R]; ring
  have hvol_le : μ (Metric.ball x R) ≤
      ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) *
        μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r) := by
    obtain ⟨a, _, _, he⟩ := EuclideanSpace.exists_map_toLp_symm_eq_smul μ
    calc μ (Metric.ball x R)
      _ ≤ μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) R) :=
          measure_mono (PiLp.ball_subset_preimage_ofLp_ball x R)
      _ = a * ENNReal.ofReal ((2 * R) ^ Fintype.card ι) :=
          EuclideanSpace.measure_preimage_ofLp_ball he _ hR_pos
      _ = ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) *
            (a * ENNReal.ofReal ((2 * r) ^ Fintype.card ι)) := by
          have hpow : (2 * R) ^ Fintype.card ι =
              (2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι * (2 * r) ^ Fintype.card ι := by
            rw [← mul_pow]; congr 1; dsimp [R]; ring
          rw [hpow, ENNReal.ofReal_mul (by positivity), mul_left_comm]
      _ = ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) *
            μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r) := by
          rw [EuclideanSpace.measure_preimage_ofLp_ball he _ hr]
  calc ⨍⁻ z in WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r, ‖f z‖ₑ ∂μ
    _ ≤ μ (Metric.ball x R) / μ (WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r) *
          ⨍⁻ z in Metric.ball x R, ‖f z‖ₑ ∂μ :=
        TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub measure_ball_lt_top.ne
    _ ≤ ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) *
          TauCeti.maximalFunction μ f x :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hvol_le)
          (TauCeti.setLAverage_le_maximalFunction μ f x hR_pos)

end CubeMaximalFunction

/-! ### 3. Hardy–Littlewood Maximal Boundedness on Herz Spaces (`thm:herz-maximal`) -/

section MaximalHerz

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F]
  [NormedAddCommGroup G]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma uncenteredMaximalFunction_enorm_eq (μ : Measure E) (f : E → F) :
    TauCeti.uncenteredMaximalFunction μ (fun x ↦ ‖f x‖ₑ) =
      TauCeti.uncenteredMaximalFunction μ f := by
  ext x; simp [TauCeti.uncenteredMaximalFunction_def]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma uncenteredMaximalFunction_add_le_ennreal (μ : Measure E) {u v : E → ℝ≥0∞}
    (hu : AEMeasurable u μ) (x : E) :
    TauCeti.uncenteredMaximalFunction μ (fun y ↦ u y + v y) x ≤
      TauCeti.uncenteredMaximalFunction μ u x + TauCeti.uncenteredMaximalFunction μ v x := by
  refine TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_
  have hadd : ⨍⁻ z in Metric.ball c r, (u z + v z) ∂μ =
      ⨍⁻ z in Metric.ball c r, u z ∂μ + ⨍⁻ z in Metric.ball c r, v z ∂μ := by
    rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hu.restrict,
      ENNReal.add_div]
  simpa only [eNorm_eq_self, hadd] using
    add_le_add (TauCeti.setLAverage_le_uncenteredMaximalFunction μ u hx)
      (TauCeti.setLAverage_le_uncenteredMaximalFunction μ v hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma uncenteredMaximalFunction_tsum_le_ennreal {ι : Type*} [Countable ι]
    (μ : Measure E) {u : ι → E → ℝ≥0∞} (hu : ∀ i, AEMeasurable (u i) μ) (x : E) :
    TauCeti.uncenteredMaximalFunction μ (fun y ↦ ∑' i, u i y) x ≤
      ∑' i, TauCeti.uncenteredMaximalFunction μ (u i) x := by
  refine TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_
  have hsum : ⨍⁻ z in Metric.ball c r, (∑' i, u i z) ∂μ =
      ∑' i, ⨍⁻ z in Metric.ball c r, u i z ∂μ := by
    simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul, lintegral_tsum fun i ↦ (hu i).restrict,
      ENNReal.tsum_mul_left]
  simpa only [eNorm_eq_self, hsum] using tsum_le_tsum fun i ↦
    TauCeti.setLAverage_le_uncenteredMaximalFunction μ (u i) hx

omit [Nontrivial E] in
private lemma uncenteredMaximalFunction_indicator_le_of_dist (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {g : E → ℝ≥0∞} {x : E} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ y ∈ S, d ≤ ‖x - y‖) :
    TauCeti.uncenteredMaximalFunction μ (S.indicator g) x ≤
      ENNReal.ofReal ((d / 2) ^ (-(finrank ℝ E : ℝ))) * (μ (Metric.ball (0 : E) 1))⁻¹ *
        ∫⁻ y in S, g y ∂μ := by
  refine TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_
  by_cases hne : (Metric.ball c r ∩ S).Nonempty
  · obtain ⟨y, hyB, hyS⟩ := hne
    have hr_gt : d / 2 < r := by
      have htri : d ≤ dist x y := by simpa only [dist_eq_norm] using hdist y hyS
      have hxy : dist x y < 2 * r := by
        linarith [dist_triangle_right x y c, Metric.mem_ball.mp hx, Metric.mem_ball.mp hyB]
      linarith
    have hvol : ENNReal.ofReal ((d / 2) ^ finrank ℝ E) * μ (Metric.ball (0 : E) 1) ≤
        μ (Metric.ball c r) := by
      rw [μ.addHaar_ball_of_pos c ((half_pos hd).trans hr_gt)]
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hr_gt.le _)) _
    have hinv_le : (μ (Metric.ball c r))⁻¹ ≤
        ENNReal.ofReal ((d / 2) ^ (-(finrank ℝ E : ℝ))) * (μ (Metric.ball (0 : E) 1))⁻¹ := by
      refine (ENNReal.inv_le_inv.mpr hvol).trans_eq ?_
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos (pow_pos (half_pos hd) _),
        ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    have hint : ∫⁻ z in Metric.ball c r, ‖S.indicator g z‖ₑ ∂μ ≤ ∫⁻ y in S, g y ∂μ := by
      calc ∫⁻ z in Metric.ball c r, ‖S.indicator g z‖ₑ ∂μ
        _ ≤ ∫⁻ z, ‖S.indicator g z‖ₑ ∂μ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z in S, g z ∂μ := by
            have heq : (fun z ↦ ‖S.indicator g z‖ₑ) = S.indicator g := by
              ext z; by_cases hz : z ∈ S <;> simp [hz]
            rw [heq, lintegral_indicator hS]
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    exact mul_le_mul' hinv_le hint
  · have hzero : ∫⁻ z in Metric.ball c r, ‖S.indicator g z‖ₑ ∂μ = 0 := by
      refine le_antisymm ?_ zero_le
      calc ∫⁻ z in Metric.ball c r, ‖S.indicator g z‖ₑ ∂μ
        _ ≤ ∫⁻ _ in Metric.ball c r, (0 : ℝ≥0∞) ∂μ := setLIntegral_mono' measurableSet_ball
            fun z hz ↦ by have hzS : z ∉ S := fun h ↦ hne ⟨z, hz, h⟩; simp [hzS]
        _ = 0 := by simp
    rw [setLAverage_eq, hzero, ENNReal.zero_div]
    exact zero_le

omit [Nontrivial E] in
private lemma eLpNorm_uncenteredMaximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ M_p : ℝ≥0, 0 < M_p ∧ ∀ g : E → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (TauCeti.uncenteredMaximalFunction μ g) p μ ≤ M_p * eLpNorm g p μ := by
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  let C_c : ℝ≥0∞ :=
    (ENNReal.ofReal (2 * p.toReal * 2 ^ (p.toReal - 1) / (p.toReal - 1)) *
      4 ^ finrank ℝ E) ^ (1 / p.toReal)
  have hCc_top : C_c ≠ ∞ := by finiteness
  have hM_pos : 0 < (2 : ℝ≥0∞) ^ finrank ℝ E * C_c := by
    refine ENNReal.mul_pos (pow_ne_zero _ two_ne_zero)
      (ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
        (div_pos (mul_pos (mul_pos two_pos (by positivity))
          (Real.rpow_pos_of_pos two_pos _)) (sub_pos.mpr hp_real))).ne'
        (pow_ne_zero _ (by norm_num))) (by finiteness)).ne'
  have hM_top : (2 : ℝ≥0∞) ^ finrank ℝ E * C_c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hCc_top
  refine ⟨((2 : ℝ≥0∞) ^ finrank ℝ E * C_c).toNNReal,
    ENNReal.toNNReal_pos hM_pos.ne' hM_top, fun g hg ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM_top]
  calc eLpNorm (TauCeti.uncenteredMaximalFunction μ g) p μ
    _ ≤ eLpNorm (fun x ↦ (2 : ℝ≥0∞) ^ finrank ℝ E * TauCeti.maximalFunction μ g x) p μ :=
        eLpNorm_mono_eNorm (TauCeti.measurable_uncenteredMaximalFunction μ g).aestronglyMeasurable
          fun x ↦ by
            simpa only [eNorm_eq_self] using
              TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ g x
    _ = (2 : ℝ≥0∞) ^ finrank ℝ E * eLpNorm (TauCeti.maximalFunction μ g) p μ := by
        rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]
    _ ≤ (2 : ℝ≥0∞) ^ finrank ℝ E * (C_c * eLpNorm g p μ) := by
        simpa only [TauCeti.maximalFunctionConst_def, C_c] using
          mul_le_mul_right (TauCeti.eLpNorm_maximalFunction_le μ (f := g)
            (by simpa only [eNorm_eq_self] using hg) hp hp_top) _
    _ = ((2 : ℝ≥0∞) ^ finrank ℝ E * C_c) * eLpNorm g p μ := (mul_assoc _ _ _).symm

omit [Nontrivial E] in
private lemma uncenteredMaximalFunction_offDiag_eLpNorm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T) {s t m : ℤ}
    (hμS : μ S ≤ ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1))
    (hμT : μ T ≤ ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1))
    (hdist : ∀ x ∈ T, ∀ y ∈ S, (2 : ℝ) ^ m ≤ ‖x - y‖)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ)) p (μ.restrict T) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ) + (s : ℝ) * (1 - 1 / p.toReal) +
        (t : ℝ) * (1 / p.toReal)) * finrank ℝ E)) * eLpNorm f p (μ.restrict S) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
  have h1p : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr (div_le_one_of_le₀ hpr.le hpr_pos.le)
  let n : ℝ := (finrank ℝ E : ℝ)
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  have hω_cancel : ω⁻¹ * (ω ^ (1 - 1 / p.toReal) * ω ^ (1 / p.toReal)) = 1 := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1p (by positivity), sub_add_cancel, ENNReal.rpow_one,
      ENNReal.inv_mul_cancel (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne]
  let c_pt : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ)) * n)) * ω⁻¹ *
    ∫⁻ y in S, ‖f y‖ₑ ∂μ
  have hpt_on (x : E) (hx : x ∈ T) :
      TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ) x ≤ c_pt := by
    refine (uncenteredMaximalFunction_indicator_le_of_dist μ hS (zpow_pos two_pos m)
      (hdist x hx)).trans_eq ?_
    have hpow : ((2 : ℝ) ^ m / 2) ^ (-n) = (2 : ℝ) ^ ((1 - (m : ℝ)) * n) := by
      have hd2 : (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ ((m : ℝ) - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_intCast, ← Real.rpow_neg_one, ← Real.rpow_add two_pos]
        rfl
      rw [hd2, ← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [hpow]
  have hpt_eLp : eLpNorm (TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ)) p
      (μ.restrict T) ≤ eLpNorm (fun _ : E ↦ c_pt) p (μ.restrict T) := by
    refine eLpNorm_mono_eNorm_ae
      (TauCeti.measurable_uncenteredMaximalFunction μ _).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hT] with x hx
    simpa only [eNorm_eq_self] using hpt_on x hx
  have hL1_le : ∫⁻ y in S, ‖f y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
        eLpNorm f p (μ.restrict S) :=
    setLIntegral_le_of_measure_le μ hμS hp.le hf
  have hconst_le := eLpNorm_const_le_of_measure_le μ hμT hp0 hp_top c_pt
  have hc_pt_le : c_pt ≤ ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ)) * n)) * ω⁻¹ *
      ((ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
        eLpNorm f p (μ.restrict S)) := mul_le_mul_right hL1_le _
  have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ)) * n)) *
      ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) ^ (1 - 1 / p.toReal) *
      ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) ^ (1 / p.toReal) =
      ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ) + (s : ℝ) * (1 - 1 / p.toReal) +
        (t : ℝ) * (1 / p.toReal)) * n)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 2; ring
  calc eLpNorm (TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ)) p (μ.restrict T)
    _ ≤ c_pt * (ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) * ω) ^ (1 / p.toReal) :=
        hpt_eLp.trans hconst_le
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ)) * n)) * ω⁻¹ *
          ((ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
            eLpNorm f p (μ.restrict S))) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) * ω) ^ (1 / p.toReal) :=
        mul_le_mul_left hc_pt_le _
    _ = (ENNReal.ofReal ((2 : ℝ) ^ ((1 - (m : ℝ)) * n)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) ^ (1 - 1 / p.toReal) *
          ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) ^ (1 / p.toReal)) *
          (ω⁻¹ * (ω ^ (1 - 1 / p.toReal) * ω ^ (1 / p.toReal))) *
          eLpNorm f p (μ.restrict S) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring
    _ = _ := by rw [h2_pow, hω_cancel, mul_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma eLpNorm_uncenteredMaximalFunction_indicator_le (μ : Measure E)
    {p : ℝ≥0∞} {M_p : ℝ≥0}
    (hMp : ∀ g : E → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (TauCeti.uncenteredMaximalFunction μ g) p μ ≤ M_p * eLpNorm g p μ)
    {S T : Set E} (hS : MeasurableSet S) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ)) p (μ.restrict T) ≤
      (M_p : ℝ≥0∞) * eLpNorm f p (μ.restrict S) := by
  have hg_meas : AEMeasurable (S.indicator fun y ↦ ‖f y‖ₑ) μ := hf.eNorm.indicator hS
  calc eLpNorm (TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ)) p (μ.restrict T)
    _ ≤ eLpNorm (TauCeti.uncenteredMaximalFunction μ (S.indicator fun y ↦ ‖f y‖ₑ)) p μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ (M_p : ℝ≥0∞) * eLpNorm (S.indicator fun y ↦ ‖f y‖ₑ) p μ := hMp _ hg_meas
    _ = (M_p : ℝ≥0∞) * eLpNorm f p (μ.restrict S) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, eLpNorm_eNorm _ hf.restrict]

/-- **Hardy–Littlewood maximal boundedness (uncentered, homogeneous)**: for `1 ≤ finrank ℝ E`,
`1 < p < ∞`, `0 < q ≤ ∞`, and `-(finrank ℝ E) / p.toReal < α < (finrank ℝ E) * (1 - 1 / p.toReal)`,
there exists `C : ℝ≥0` with `0 < C` such that for every `AEStronglyMeasurable f μ`,
`eHomHerzNorm μ α p q (TauCeti.uncenteredMaximalFunction μ f) ≤ C * eHomHerzNorm μ α p q f`. -/
theorem exists_eHomHerzNorm_uncenteredMaximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eHomHerzNorm μ α p q (TauCeti.uncenteredMaximalFunction μ f) ≤
        C * eHomHerzNorm μ α p q f := by
  let n : ℝ := (finrank ℝ E : ℝ)
  let θ₁ : ℝ := n * (1 - 1 / p.toReal) - α
  let θ₂ : ℝ := n / p.toReal + α
  have hθ₁ : 0 < θ₁ := sub_pos.mpr hα_high
  have hθ₂ : 0 < θ₂ := by dsimp [θ₂, n]; rw [neg_div] at hα_low; linarith
  obtain ⟨M_p, _, hMp⟩ := eLpNorm_uncenteredMaximalFunction_le μ hp hp_top
  let C_off : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (3 * n))
  let C_diag : ℝ≥0∞ := (M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ |α|)
  obtain ⟨C, hC_pos, hthree⟩ := eHomHerzNorm_le_of_three_zone (E := E) (μ := μ) (α := α)
    (r := p) (q := q) hp.le hp_top hq hθ₁ hθ₂ ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let u : ℤ → E → ℝ≥0∞ := fun j ↦
    TauCeti.uncenteredMaximalFunction μ ((herzShell E j).indicator fun y ↦ ‖f y‖ₑ)
  let ε : ℤ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E j))
  have hpt (x : E) : TauCeti.uncenteredMaximalFunction μ f x ≤ ∑' j : ℤ, u j x := by
    let g : ℤ → E → ℝ≥0∞ := fun j ↦ (herzShell E j).indicator fun y ↦ ‖f y‖ₑ
    have hae_eq : ∀ᵐ y ∂μ, ‖f y‖ₑ = ∑' j : ℤ, g j y := by
      filter_upwards [show ∀ᵐ y ∂μ, y ∈ ({0} : Set E)ᶜ by
        simp [ae_iff, measure_singleton]] with y hy
      rw [← iUnion_herzShell_eq_compl_zero] at hy
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hy
      rw [tsum_eq_single j₀ fun j hj ↦ by
        simp [g, Set.disjoint_left.mp (pairwiseDisjoint_herzShell trivial trivial hj).symm hj₀]]
      simp [g, hj₀]
    have hM_congr : TauCeti.uncenteredMaximalFunction μ f x =
        TauCeti.uncenteredMaximalFunction μ (fun y ↦ ∑' j : ℤ, g j y) x := by
      rw [← uncenteredMaximalFunction_enorm_eq μ f]
      refine le_antisymm (TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_)
        (TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_)
      · exact (setLAverage_mono_ae _ (hae_eq.mono fun _ hy ↦ by simp [hy])).trans
          (TauCeti.setLAverage_le_uncenteredMaximalFunction μ _ hx)
      · exact (setLAverage_mono_ae _ (hae_eq.mono fun _ hy ↦ by simp [hy])).trans
          (TauCeti.setLAverage_le_uncenteredMaximalFunction μ (fun y ↦ ‖f y‖ₑ) hx)
    rw [hM_congr]
    exact uncenteredMaximalFunction_tsum_le_ennreal μ
      (fun j ↦ hf.eNorm.indicator (measurableSet_herzShell j)) x
  have h_in (k j : ℤ) (hjk : j ≤ k - 2) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) p (μ.restrict (herzShell E k)) ≤
        C_off * ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) * ε j := by
    have hoff := uncenteredMaximalFunction_offDiag_eLpNorm_le μ (measurableSet_herzShell j)
      (measurableSet_herzShell k)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ j)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ k)
      (fun x hx y hy ↦ dist_herzShell_inner hjk hx hy) hp hp_top hf
    have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((k - 2 : ℤ) : ℝ) + (j : ℝ) * (1 - 1 / p.toReal) +
          (k : ℝ) * (1 / p.toReal)) * n)) =
        C_off * ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) := by
      dsimp [C_off, θ₁]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) p (μ.restrict (herzShell E k))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((k - 2 : ℤ) : ℝ) + (j : ℝ) * (1 - 1 / p.toReal) +
              (k : ℝ) * (1 / p.toReal)) * finrank ℝ E)) *
              eLpNorm f p (μ.restrict (herzShell E j))) := mul_le_mul_right hoff _
      _ = (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((k - 2 : ℤ) : ℝ) + (j : ℝ) * (1 - 1 / p.toReal) +
              (k : ℝ) * (1 / p.toReal)) * n))) *
            eLpNorm f p (μ.restrict (herzShell E j)) := (mul_assoc _ _ _).symm
      _ = C_off * ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) * ε j := by
          rw [h2_pow, mul_assoc]
  have h_diag (k j : ℤ) (hkj1 : k - 1 ≤ j) (hkj2 : j ≤ k + 1) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) p (μ.restrict (herzShell E k)) ≤
        C_diag * ε j := by
    have hpow_le : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ |α|) * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have hkj_abs : |(k : ℝ) - (j : ℝ)| ≤ 1 := abs_le.mpr
        ⟨by linarith [show (j : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast hkj2],
         by linarith [show (k : ℝ) - 1 ≤ (j : ℝ) by exact_mod_cast hkj1]⟩
      have hmul : ((k : ℝ) - (j : ℝ)) * α ≤ |(k : ℝ) - (j : ℝ)| * |α| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      linarith [hmul, mul_le_mul_of_nonneg_right hkj_abs (abs_nonneg α)]
    have hu_eLp := eLpNorm_uncenteredMaximalFunction_indicator_le μ hMp
      (T := herzShell E k) (measurableSet_herzShell j) hf
    exact (mul_le_mul' hpow_le hu_eLp).trans_eq (by dsimp [C_diag, ε]; ring)
  have h_out (k j : ℤ) (hkj : k + 2 ≤ j) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) p (μ.restrict (herzShell E k)) ≤
        C_off * ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) * ε j := by
    have hoff := uncenteredMaximalFunction_offDiag_eLpNorm_le μ (measurableSet_herzShell j)
      (measurableSet_herzShell k)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ j)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ k)
      (fun x hx y hy ↦ by
        simpa only [norm_sub_rev] using dist_herzShell_inner (by omega : k ≤ j - 2) hy hx)
      hp hp_top hf
    have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((j - 2 : ℤ) : ℝ) + (j : ℝ) * (1 - 1 / p.toReal) +
          (k : ℝ) * (1 / p.toReal)) * n)) =
        C_off * ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) := by
      dsimp [C_off, θ₂]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm (u j) p (μ.restrict (herzShell E k))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((j - 2 : ℤ) : ℝ) + (j : ℝ) * (1 - 1 / p.toReal) +
              (k : ℝ) * (1 / p.toReal)) * finrank ℝ E)) *
              eLpNorm f p (μ.restrict (herzShell E j))) := mul_le_mul_right hoff _
      _ = (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((j - 2 : ℤ) : ℝ) + (j : ℝ) * (1 - 1 / p.toReal) +
              (k : ℝ) * (1 / p.toReal)) * n))) *
            eLpNorm f p (μ.restrict (herzShell E j)) := (mul_assoc _ _ _).symm
      _ = C_off * ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) * ε j := by
          rw [h2_pow, mul_assoc]
  have hmain := hthree (TauCeti.uncenteredMaximalFunction μ f) u ε
    (TauCeti.measurable_uncenteredMaximalFunction μ f).aemeasurable
    (fun j ↦ (TauCeti.measurable_uncenteredMaximalFunction μ _).aemeasurable) hpt h_in h_diag h_out
  simpa only [eHomHerzNorm_eq_eFamLpNorm, eSeqLpNorm_eq_eLpNorm_count,
    ← eFamLpNorm_eq_eLpNorm_count] using hmain

omit [Nontrivial E] in
private lemma uncenteredMaximalFunction_ball_zero_tail_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q) {M_p : ℝ≥0}
    (hMp : ∀ g : E → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (TauCeti.uncenteredMaximalFunction μ g) p μ ≤ M_p * eLpNorm g p μ) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eFamLpNorm q (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.uncenteredMaximalFunction μ ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
          p (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
      (((M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) * (1 - 1 / p.toReal))) +
        ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ)))) *
        eFamLpNorm q fun m : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-((finrank ℝ E : ℝ) * (1 - 1 / p.toReal) - α))) ^ (m + 1)) *
        eLpNorm f p (μ.restrict (herzBall E 0)) := by
  let θ₁ : ℝ := (finrank ℝ E : ℝ) * (1 - 1 / p.toReal) - α
  let r₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-θ₁))
  let c₀ : ℝ≥0∞ := (M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (α + θ₁)) +
    ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ)))
  have hθ₁_eq : α + θ₁ = (finrank ℝ E : ℝ) * (1 - 1 / p.toReal) := by dsimp [θ₁]; ring
  have hterm (m : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.uncenteredMaximalFunction μ ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
          p (μ.restrict (herzShell E ((m : ℤ) + 1))) ≤
        c₀ * eLpNorm f p (μ.restrict (herzBall E 0)) * r₁ ^ (m + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · have hle_diag := eLpNorm_uncenteredMaximalFunction_indicator_le μ hMp
        (T := herzShell E 1) (measurableSet_herzBall 0) hf
      have h1_le : ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) * (M_p : ℝ≥0∞) ≤
          c₀ * r₁ ^ (0 + 1) := by
        have hpow : ENNReal.ofReal ((2 : ℝ) ^ α) * (M_p : ℝ≥0∞) =
            ((M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (α + θ₁))) * r₁ ^ (0 + 1) := by
          simp only [pow_one, zero_add, r₁]
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
            show α + θ₁ + -θ₁ = α by ring, mul_comm]
        simpa using hpow.le.trans (mul_le_mul_left (le_self_add : _ ≤ c₀) _)
      calc ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (TauCeti.uncenteredMaximalFunction μ ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
              p (μ.restrict (herzShell E 1))
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) * (M_p : ℝ≥0∞)) *
              eLpNorm f p (μ.restrict (herzBall E 0)) := by
            rw [mul_assoc]; exact mul_le_mul_right hle_diag _
        _ ≤ (c₀ * r₁ ^ (0 + 1)) * eLpNorm f p (μ.restrict (herzBall E 0)) :=
            mul_le_mul_left h1_le _
        _ = _ := by ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let k : ℤ := (m : ℤ) + 1
      have hμB0 : μ (herzBall E 0) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℤ) : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1) := by
        simp [herzBall_def]
      have hoff := uncenteredMaximalFunction_offDiag_eLpNorm_le μ (measurableSet_herzBall 0)
        (measurableSet_herzShell k) (s := 0) hμB0
        (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
          measure_herzShell_le μ k)
        (fun x hx y hy ↦ dist_herzBall_zero_herzShell (by omega) hx hy) hp hp_top hf
      have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((k - 2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (1 - 1 / p.toReal) +
            (k : ℝ) * (1 / p.toReal)) * finrank ℝ E)) =
          ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) * r₁ ^ (m + 1) := by
        have hr₁_pow : r₁ ^ (m + 1) = ENNReal.ofReal ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * θ₁)) := by
          dsimp [r₁]; rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le]; congr 2; ring
        rw [hr₁_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 2; dsimp [k, θ₁]; push_cast; ring
      calc ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (TauCeti.uncenteredMaximalFunction μ ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
              p (μ.restrict (herzShell E k))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((k - 2 : ℤ) : ℝ) +
                ((0 : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p.toReal)) * finrank ℝ E)) *
                  eLpNorm f p (μ.restrict (herzBall E 0))) := mul_le_mul_right hoff _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) * r₁ ^ (m + 1) *
              eLpNorm f p (μ.restrict (herzBall E 0)) := by rw [← mul_assoc, h2_pow]
        _ ≤ c₀ * eLpNorm f p (μ.restrict (herzBall E 0)) * r₁ ^ (m + 1) := by
            rw [mul_right_comm]
            exact mul_le_mul_left (mul_le_mul_left (le_add_self : _ ≤ c₀) _) _
  have hcm := eFamLpNorm_const_mul q (c₀ * eLpNorm f p (μ.restrict (herzBall E 0)))
    (fun m : ℕ ↦ r₁ ^ (m + 1))
  rw [ite_eq_right hq.ne'] at hcm
  refine (eFamLpNorm_mono hterm).trans (hcm.le.trans_eq ?_)
  dsimp only [c₀, r₁]; rw [hθ₁_eq, mul_right_comm]

omit [Nontrivial E] in
private lemma uncenteredMaximalFunction_tail_ball_zero_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q) {M_p : ℝ≥0}
    (hMp : ∀ g : E → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm (TauCeti.uncenteredMaximalFunction μ g) p μ ≤ M_p * eLpNorm g p μ)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (TauCeti.uncenteredMaximalFunction μ ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ))
        p (μ.restrict (herzBall E 0)) ≤
      ((ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) +
        (M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) / p.toReal))) *
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((finrank ℝ E : ℝ) / p.toReal + α))) ^ (m + 1)) *
        eFamLpNorm q (fun m : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) := by
  let θ₂ : ℝ := (finrank ℝ E : ℝ) / p.toReal + α
  let r₂ : ℝ := (2 : ℝ) ^ (-θ₂)
  let c_inf : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) +
    (M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (θ₂ - α))
  have hθ₂_eq : θ₂ - α = (finrank ℝ E : ℝ) / p.toReal := by dsimp [θ₂]; ring
  let B := eFamLpNorm q fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))
  let u_inf : ℕ → E → ℝ≥0∞ := fun m ↦
    TauCeti.uncenteredMaximalFunction μ ((herzShell E ((m : ℤ) + 1)).indicator fun y ↦ ‖f y‖ₑ)
  have hpt_inf (x : E) :
      TauCeti.uncenteredMaximalFunction μ ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) x ≤
        ∑' m : ℕ, u_inf m x := by
    let h_shell : ℕ → E → ℝ≥0∞ := fun m ↦ (herzShell E ((m : ℤ) + 1)).indicator fun y ↦ ‖f y‖ₑ
    have hae_inf (y : E) :
        ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) y = ∑' m : ℕ, h_shell m y := by
      by_cases hy : y ∈ (herzBall E 0)ᶜ
      · have hyU : y ∈ ⋃ m : ℕ, herzShell E ((m : ℤ) + 1) := by
          rwa [iUnion_herzShell_succ_eq_compl_herzBall_zero]
        obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hyU
        rw [tsum_eq_single m₀ fun m hm ↦ by
          have hne : (m : ℤ) + 1 ≠ (m₀ : ℤ) + 1 := by omega
          have hdisj := pairwiseDisjoint_herzShell (E := E) trivial trivial hne
          simp [h_shell, Set.disjoint_left.mp hdisj.symm hm₀]]
        simp [h_shell, hy, hm₀]
      · have h0 (m : ℕ) : h_shell m y = 0 := Set.indicator_of_notMem (fun hm ↦ hy <| by
          rw [← iUnion_herzShell_succ_eq_compl_herzBall_zero]
          exact subset_iUnion (fun k : ℕ ↦ herzShell E ((k : ℤ) + 1)) m hm) _
        simp [hy, h0]
    simp_rw [show ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) = fun y ↦ ∑' m : ℕ, h_shell m y
      from funext hae_inf]
    exact uncenteredMaximalFunction_tsum_le_ennreal μ
      (fun m ↦ hf.eNorm.indicator (measurableSet_herzShell _)) x
  have hterm_B0 (m : ℕ) : eLpNorm (u_inf m) p (μ.restrict (herzBall E 0)) ≤
      c_inf * ENNReal.ofReal r₂ ^ (m + 1) * B := by
    have hB_m : ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1))) ≤ B :=
      le_eFamLpNorm hq (fun i : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((i : ℤ) + 1)))) m
    rcases eq_or_ne m 0 with rfl | hm0
    · have hle_m0 := eLpNorm_uncenteredMaximalFunction_indicator_le μ hMp
        (T := herzBall E 0) (measurableSet_herzShell 1) hf
      have h1 : ENNReal.ofReal ((2 : ℝ) ^ (θ₂ - α)) * ENNReal.ofReal r₂ ^ (0 + 1) *
          ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) = 1 := by
        simp only [pow_one, zero_add, Nat.cast_one, one_mul, r₂]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
          show (θ₂ - α) + (-θ₂) + α = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
      calc eLpNorm (u_inf 0) p (μ.restrict (herzBall E 0))
        _ ≤ (M_p : ℝ≥0∞) * (1 * eLpNorm f p (μ.restrict (herzShell E 1))) := by
            simpa only [u_inf, Nat.cast_zero, zero_add, one_mul] using hle_m0
        _ = ((M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (θ₂ - α))) * ENNReal.ofReal r₂ ^ (0 + 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) *
                eLpNorm f p (μ.restrict (herzShell E 1))) := by rw [← h1]; ring
        _ ≤ c_inf * ENNReal.ofReal r₂ ^ (0 + 1) * B :=
            mul_le_mul' (mul_le_mul_left (le_add_self : _ ≤ c_inf) _) hB_m
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let j : ℤ := (m : ℤ) + 1
      have hμB0 : μ (herzBall E 0) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℤ) : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1) := by
        simp [herzBall_def]
      have hoff := uncenteredMaximalFunction_offDiag_eLpNorm_le μ (measurableSet_herzShell j)
        (measurableSet_herzBall 0) (t := 0)
        (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
          measure_herzShell_le μ j) hμB0
        (fun x hx y hy ↦ by
          simpa only [norm_sub_rev] using dist_herzBall_zero_herzShell (by omega) hy hx)
        hp hp_top hf
      have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((j - 2 : ℤ) : ℝ) +
            (j : ℝ) * (1 - 1 / p.toReal) + ((0 : ℤ) : ℝ) * (1 / p.toReal)) * finrank ℝ E)) =
          ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) * ENNReal.ofReal r₂ ^ (m + 1) *
            ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) := by
        have hr₂_pow : ENNReal.ofReal r₂ ^ (m + 1) =
            ENNReal.ofReal ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * θ₂)) := by
          dsimp [r₂]; rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le]; congr 2; ring
        rw [hr₂_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 2; dsimp [j, θ₂]; push_cast; ring
      calc eLpNorm (u_inf m) p (μ.restrict (herzBall E 0))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) * ENNReal.ofReal r₂ ^ (m + 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
                eLpNorm f p (μ.restrict (herzShell E j))) := by
            rw [← mul_assoc, ← h2_pow]; exact hoff
        _ ≤ c_inf * ENNReal.ofReal r₂ ^ (m + 1) * B :=
            mul_le_mul' (mul_le_mul_left (le_self_add : _ ≤ c_inf) _) hB_m
  calc eLpNorm (TauCeti.uncenteredMaximalFunction μ ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ))
        p (μ.restrict (herzBall E 0))
    _ ≤ eLpNorm (fun x ↦ ∑' m : ℕ, u_inf m x) p (μ.restrict (herzBall E 0)) :=
        eLpNorm_mono_eNorm
          (TauCeti.measurable_uncenteredMaximalFunction μ _).aestronglyMeasurable.restrict
          fun x ↦ by simpa only [eNorm_eq_self] using hpt_inf x
    _ ≤ ∑' m : ℕ, eLpNorm (u_inf m) p (μ.restrict (herzBall E 0)) :=
        eLpNorm_tsum_nat_le hp.le hp_top
          fun m ↦ (TauCeti.measurable_uncenteredMaximalFunction μ _).aemeasurable.restrict
    _ ≤ ∑' m : ℕ, c_inf * ENNReal.ofReal r₂ ^ (m + 1) * B := tsum_le_tsum hterm_B0
    _ = _ := by
        simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        dsimp only [c_inf, r₂, θ₂]; rw [hθ₂_eq]

/-- **Hardy–Littlewood maximal boundedness (uncentered, inhomogeneous)**: for `1 ≤ finrank ℝ E`,
`1 < p < ∞`, `0 < q ≤ ∞`, and `-(finrank ℝ E) / p.toReal < α < (finrank ℝ E) * (1 - 1 / p.toReal)`,
there exists `C : ℝ≥0` with `0 < C` such that for every `AEStronglyMeasurable f μ`,
`eInhomHerzNorm μ α p q (TauCeti.uncenteredMaximalFunction μ f) ≤ C * eInhomHerzNorm μ α p q f`. -/
theorem exists_eInhomHerzNorm_uncenteredMaximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eInhomHerzNorm μ α p q (TauCeti.uncenteredMaximalFunction μ f) ≤
        C * eInhomHerzNorm μ α p q f := by
  have hθ₁ : 0 < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal) - α := sub_pos.mpr hα_high
  have hθ₂ : 0 < (finrank ℝ E : ℝ) / p.toReal + α := by
    rw [neg_div] at hα_low; linarith
  obtain ⟨M_p, _, hMp⟩ := eLpNorm_uncenteredMaximalFunction_le μ hp hp_top
  obtain ⟨C_hom, _, hChom⟩ :=
    exists_eHomHerzNorm_uncenteredMaximalFunction_le (F := ℝ≥0∞) μ hp hp_top hq hα_low hα_high
  let r₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-((finrank ℝ E : ℝ) * (1 - 1 / p.toReal) - α)))
  have hr₁_lt : r₁ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ₁))
  let r₂ : ℝ := (2 : ℝ) ^ (-((finrank ℝ E : ℝ) / p.toReal + α))
  have hr₂_lt : ENNReal.ofReal r₂ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ₂))
  let S₂ : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal r₂ ^ (m + 1)
  have hS₂_lt : S₂ < ∞ := by
    rw [show S₂ = ENNReal.ofReal r₂ * (1 - ENNReal.ofReal r₂)⁻¹ from
      ENNReal.tsum_geometric_add_one (ENNReal.ofReal r₂)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr₂_lt))
  let C_tail0 : ℝ≥0∞ :=
    ((M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) * (1 - 1 / p.toReal))) +
      ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ)))) * eFamLpNorm q fun m : ℕ ↦ r₁ ^ (m + 1)
  let C_infB0 : ℝ≥0∞ :=
    (ENNReal.ofReal ((2 : ℝ) ^ (3 * (finrank ℝ E : ℝ))) +
      (M_p : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) / p.toReal))) * S₂
  obtain ⟨C, hC_pos, hwrap⟩ := eInhomHerzNorm_le_of_core_tail (E := E) (F := F) (μ := μ)
    (α := α) (p := p) (r := p) (q := q) hp.le ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (eFamLpNorm_geom_succ_lt_top hr₁_lt hq).ne)
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩)
      hS₂_lt.ne)
    ENNReal.coe_ne_top
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let g₀ : E → ℝ≥0∞ := (herzBall E 0).indicator fun y ↦ ‖f y‖ₑ
  let g_inf : E → ℝ≥0∞ := (herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ
  have hg₀_meas : AEMeasurable g₀ μ := hf.eNorm.indicator (measurableSet_herzBall 0)
  have hginf_meas : AEMeasurable g_inf μ := hf.eNorm.indicator (measurableSet_herzBall 0).compl
  have hpt_split (x : E) :
      TauCeti.uncenteredMaximalFunction μ f x ≤
        TauCeti.uncenteredMaximalFunction μ g₀ x + TauCeti.uncenteredMaximalFunction μ g_inf x := by
    have heq : (fun y ↦ ‖f y‖ₑ) = fun y ↦ g₀ y + g_inf y := by
      ext y; by_cases hy : y ∈ herzBall E 0 <;> simp [g₀, g_inf, hy]
    rw [← uncenteredMaximalFunction_enorm_eq μ f, heq]
    exact uncenteredMaximalFunction_add_le_ennreal μ hg₀_meas x
  have hg₀_B0 : eLpNorm (TauCeti.uncenteredMaximalFunction μ g₀) p (μ.restrict (herzBall E 0)) ≤
      (M_p : ℝ≥0∞) * eLpNorm f p (μ.restrict (herzBall E 0)) :=
    eLpNorm_uncenteredMaximalFunction_indicator_le μ hMp (measurableSet_herzBall 0) hf
  have hginf_tail : eFamLpNorm q (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.uncenteredMaximalFunction μ g_inf) p
          (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
      (C_hom : ℝ≥0∞) * eFamLpNorm q (fun m : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) :=
    (eFamLpNorm_tail_le_eHomHerzNorm μ α p q _).trans
      ((hChom g_inf hginf_meas.aestronglyMeasurable).trans
        (mul_le_mul_right (eHomHerzNorm_compl_ball_zero_le μ α p q hf) _))
  exact hwrap (TauCeti.uncenteredMaximalFunction μ f) (TauCeti.uncenteredMaximalFunction μ g₀)
    (TauCeti.uncenteredMaximalFunction μ g_inf) f
    (TauCeti.measurable_uncenteredMaximalFunction μ f).aemeasurable hpt_split hg₀_B0
    (uncenteredMaximalFunction_ball_zero_tail_le μ hp hp_top hq hMp hf)
    (uncenteredMaximalFunction_tail_ball_zero_le μ hp hp_top hq hMp hf) hginf_tail

/-- **Hardy–Littlewood maximal boundedness (centered, homogeneous)**. -/
theorem exists_eHomHerzNorm_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eHomHerzNorm μ α p q (TauCeti.maximalFunction μ f) ≤ C * eHomHerzNorm μ α p q f := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eHomHerzNorm_uncenteredMaximalFunction_le (F := F) μ hp hp_top hq hα_low hα_high
  refine ⟨C, hC_pos, fun f hf ↦ (eHomHerzNorm_mono_ae
    (TauCeti.measurable_maximalFunction μ f).aestronglyMeasurable
    (.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using
        TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x)).trans (hC f hf)⟩

/-- **Hardy–Littlewood maximal boundedness (centered, inhomogeneous)**. -/
theorem exists_eInhomHerzNorm_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eInhomHerzNorm μ α p q (TauCeti.maximalFunction μ f) ≤ C * eInhomHerzNorm μ α p q f := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eInhomHerzNorm_uncenteredMaximalFunction_le (F := F) μ hp hp_top hq hα_low hα_high
  refine ⟨C, hC_pos, fun f hf ↦ (eInhomHerzNorm_mono_ae
    (TauCeti.measurable_maximalFunction μ f).aestronglyMeasurable
    (.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using
        TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x)).trans (hC f hf)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma memHomHerz_toReal_of_le {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {T : E → ℝ≥0∞}
    (hT : Measurable T) {C : ℝ≥0} {f : E → G} (hf : MemHomHerz μ α p q f)
    (hbound : eHomHerzNorm μ α p q T ≤ C * eHomHerzNorm μ α p q f) :
    MemHomHerz μ α p q (fun x ↦ (T x).toReal) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (T x).toReal) μ :=
    hT.ennreal_toReal.aestronglyMeasurable
  refine ⟨hmeas, (eHomHerzNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma memInhomHerz_toReal_of_le {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {T : E → ℝ≥0∞}
    (hT : Measurable T) {C : ℝ≥0} {f : E → G} (hf : MemInhomHerz μ α p q f)
    (hbound : eInhomHerzNorm μ α p q T ≤ C * eInhomHerzNorm μ α p q f) :
    MemInhomHerz μ α p q (fun x ↦ (T x).toReal) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (T x).toReal) μ :=
    hT.ennreal_toReal.aestronglyMeasurable
  refine ⟨hmeas, (eInhomHerzNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

/-- Membership preservation under `TauCeti.uncenteredMaximalFunction` (homogeneous Herz space). -/
theorem MemHomHerz.uncenteredMaximalFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) {f : E → G}
    (hf : MemHomHerz μ α p q f) :
    MemHomHerz μ α p q (fun x ↦ (TauCeti.uncenteredMaximalFunction μ f x).toReal) := by
  obtain ⟨_, _, hC⟩ :=
    exists_eHomHerzNorm_uncenteredMaximalFunction_le (F := G) μ hp hp_top hq hα_low hα_high
  exact memHomHerz_toReal_of_le (TauCeti.measurable_uncenteredMaximalFunction μ f) hf (hC f hf.1)

/-- Membership preservation under `TauCeti.uncenteredMaximalFunction` (inhomogeneous Herz space). -/
theorem MemInhomHerz.uncenteredMaximalFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) {f : E → G}
    (hf : MemInhomHerz μ α p q f) :
    MemInhomHerz μ α p q (fun x ↦ (TauCeti.uncenteredMaximalFunction μ f x).toReal) := by
  obtain ⟨_, _, hC⟩ :=
    exists_eInhomHerzNorm_uncenteredMaximalFunction_le (F := G) μ hp hp_top hq hα_low hα_high
  exact memInhomHerz_toReal_of_le (TauCeti.measurable_uncenteredMaximalFunction μ f) hf (hC f hf.1)

/-- Membership preservation under `TauCeti.maximalFunction` (homogeneous Herz space). -/
theorem MemHomHerz.maximalFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) {f : E → G}
    (hf : MemHomHerz μ α p q f) :
    MemHomHerz μ α p q (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) := by
  obtain ⟨_, _, hC⟩ :=
    exists_eHomHerzNorm_maximalFunction_le (F := G) μ hp hp_top hq hα_low hα_high
  exact memHomHerz_toReal_of_le (TauCeti.measurable_maximalFunction μ f) hf (hC f hf.1)

/-- Membership preservation under `TauCeti.maximalFunction` (inhomogeneous Herz space). -/
theorem MemInhomHerz.maximalFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) {f : E → G}
    (hf : MemInhomHerz μ α p q f) :
    MemInhomHerz μ α p q (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) := by
  obtain ⟨_, _, hC⟩ :=
    exists_eInhomHerzNorm_maximalFunction_le (F := G) μ hp hp_top hq hα_low hα_high
  exact memInhomHerz_toReal_of_le (TauCeti.measurable_maximalFunction μ f) hf (hC f hf.1)

end MaximalHerz

section CubeMaximalHerz

variable {ι F G : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace F] [ContinuousENorm F]
  [NormedAddCommGroup G]

/-- **Hardy–Littlewood maximal boundedness for `cubeMaximalFunction` (homogeneous)** on
`EuclideanSpace ℝ ι`. -/
theorem exists_eHomHerzNorm_cubeMaximalFunction_le
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(Fintype.card ι : ℝ) / p.toReal < α)
    (hα_high : α < (Fintype.card ι : ℝ) * (1 - 1 / p.toReal)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ ι → F, AEStronglyMeasurable f μ →
      eHomHerzNorm μ α p q (cubeMaximalFunction μ f) ≤ C * eHomHerzNorm μ α p q f := by
  rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)] at hα_low hα_high
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_eHomHerzNorm_maximalFunction_le (E := EuclideanSpace ℝ ι) (F := F)
      μ hp hp_top hq hα_low hα_high
  let K : ℝ≥0 := ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι).toNNReal
  have hK_pos : 0 < K := Real.toNNReal_pos.mpr (pow_pos (mul_pos two_pos
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))) _)
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) := rfl
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun f hf ↦ ?_⟩
  have hmono : eHomHerzNorm μ α p q (cubeMaximalFunction μ f) ≤
      eHomHerzNorm μ α p q (fun x ↦ (K : ℝ≥0∞) * TauCeti.maximalFunction μ f x) :=
    eHomHerzNorm_mono_ae (measurable_cubeMaximalFunction μ f).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa only [eNorm_eq_self, hK_eq] using
        cubeMaximalFunction_le_mul_maximalFunction μ f x)
  have hmul : eHomHerzNorm μ α p q (fun x ↦ (K : ℝ≥0∞) * TauCeti.maximalFunction μ f x) =
      (K : ℝ≥0∞) * eHomHerzNorm μ α p q (TauCeti.maximalFunction μ f) := by
    simp_rw [eHomHerzNorm_eq_eFamLpNorm, eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp),
      mul_left_comm (ENNReal.ofReal _)]
    rw [eFamLpNorm_const_mul, ite_eq_right hq.ne']
  calc eHomHerzNorm μ α p q (cubeMaximalFunction μ f)
    _ ≤ (K : ℝ≥0∞) * eHomHerzNorm μ α p q (TauCeti.maximalFunction μ f) := hmono.trans_eq hmul
    _ ≤ (K : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * eHomHerzNorm μ α p q f) := mul_le_mul_right (hC₀ f hf) _
    _ = ((K * C₀ : ℝ≥0) : ℝ≥0∞) * eHomHerzNorm μ α p q f := by push_cast; ring

/-- **Hardy–Littlewood maximal boundedness for `cubeMaximalFunction` (inhomogeneous)** on
`EuclideanSpace ℝ ι`. -/
theorem exists_eInhomHerzNorm_cubeMaximalFunction_le
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(Fintype.card ι : ℝ) / p.toReal < α)
    (hα_high : α < (Fintype.card ι : ℝ) * (1 - 1 / p.toReal)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ ι → F, AEStronglyMeasurable f μ →
      eInhomHerzNorm μ α p q (cubeMaximalFunction μ f) ≤ C * eInhomHerzNorm μ α p q f := by
  rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)] at hα_low hα_high
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_eInhomHerzNorm_maximalFunction_le (E := EuclideanSpace ℝ ι) (F := F)
      μ hp hp_top hq hα_low hα_high
  let K : ℝ≥0 := ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι).toNNReal
  have hK_pos : 0 < K := Real.toNNReal_pos.mpr (pow_pos (mul_pos two_pos
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))) _)
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal ((2 * √(Fintype.card ι : ℝ)) ^ Fintype.card ι) := rfl
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun f hf ↦ ?_⟩
  have hmono : eInhomHerzNorm μ α p q (cubeMaximalFunction μ f) ≤
      eInhomHerzNorm μ α p q (fun x ↦ (K : ℝ≥0∞) * TauCeti.maximalFunction μ f x) :=
    eInhomHerzNorm_mono_ae (measurable_cubeMaximalFunction μ f).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa only [eNorm_eq_self, hK_eq] using
        cubeMaximalFunction_le_mul_maximalFunction μ f x)
  have hmul : eInhomHerzNorm μ α p q (fun x ↦ (K : ℝ≥0∞) * TauCeti.maximalFunction μ f x) =
      (K : ℝ≥0∞) * eInhomHerzNorm μ α p q (TauCeti.maximalFunction μ f) := by
    simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm,
      eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp), mul_left_comm (ENNReal.ofReal _)]
    rw [eFamLpNorm_const_mul, ite_eq_right hq.ne', mul_add]
  calc eInhomHerzNorm μ α p q (cubeMaximalFunction μ f)
    _ ≤ (K : ℝ≥0∞) * eInhomHerzNorm μ α p q (TauCeti.maximalFunction μ f) := hmono.trans_eq hmul
    _ ≤ (K : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * eInhomHerzNorm μ α p q f) := mul_le_mul_right (hC₀ f hf) _
    _ = ((K * C₀ : ℝ≥0) : ℝ≥0∞) * eInhomHerzNorm μ α p q f := by push_cast; ring

/-- Membership preservation under `cubeMaximalFunction` (homogeneous Herz space). -/
theorem MemHomHerz.cubeMaximalFunction
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(Fintype.card ι : ℝ) / p.toReal < α)
    (hα_high : α < (Fintype.card ι : ℝ) * (1 - 1 / p.toReal)) {f : EuclideanSpace ℝ ι → G}
    (hf : MemHomHerz μ α p q f) :
    MemHomHerz μ α p q (fun x ↦ (_root_.MeasureTheory.cubeMaximalFunction μ f x).toReal) := by
  obtain ⟨_, _, hC⟩ :=
    exists_eHomHerzNorm_cubeMaximalFunction_le (F := G) μ hp hp_top hq hα_low hα_high
  exact memHomHerz_toReal_of_le (_root_.MeasureTheory.measurable_cubeMaximalFunction μ f)
    hf (hC f hf.1)

/-- Membership preservation under `cubeMaximalFunction` (inhomogeneous Herz space). -/
theorem MemInhomHerz.cubeMaximalFunction
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 0 < q)
    (hα_low : -(Fintype.card ι : ℝ) / p.toReal < α)
    (hα_high : α < (Fintype.card ι : ℝ) * (1 - 1 / p.toReal)) {f : EuclideanSpace ℝ ι → G}
    (hf : MemInhomHerz μ α p q f) :
    MemInhomHerz μ α p q (fun x ↦ (_root_.MeasureTheory.cubeMaximalFunction μ f x).toReal) := by
  obtain ⟨_, _, hC⟩ :=
    exists_eInhomHerzNorm_cubeMaximalFunction_le (F := G) μ hp hp_top hq hα_low hα_high
  exact memInhomHerz_toReal_of_le (_root_.MeasureTheory.measurable_cubeMaximalFunction μ f)
    hf (hC f hf.1)

end CubeMaximalHerz

end MeasureTheory
