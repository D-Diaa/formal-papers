module

public import PaperLib.MeasureTheory.Integral.WeakL1

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Fejér Periodic Averaging and Weak-$L^1$ Homogenization of Periodic Step Interpolants

This module develops periodic ceiling step interpolants `MeasureTheory.stepConstCeil`, periodic
block indicators `MeasureTheory.periodicBlockIndicator`, and periodic harmonic means
`MeasureTheory.harmonicMeanPeriod`, proves Fejér's weak-$L^1_{\mathrm{loc}}(\mathbb{R})$
averaging theorem for oscillating $P$-periodic functions $s \mapsto g(s / \varepsilon)$ (including
fixed and moving interval endpoints), and derives weak-$L^1_{\mathrm{loc}}([0, \infty))$
homogenization for $N$-periodic ceiling step interpolants, their reciprocals, and periodic block
indicators.

## Main declarations

- `MeasureTheory.stepConstCeil`, `MeasureTheory.stepConstCeil_def`,
  `MeasureTheory.stepConstCeil_zero`, `MeasureTheory.stepConstCeil_of_mem_Ioc`,
  `MeasureTheory.integrableOn_stepConstCeil`, `MeasureTheory.integral_Icc_stepConstCeil_eq_sum`:
  piecewise-constant ceiling step interpolant and its integrability and sum-of-blocks formula.
- `MeasureTheory.periodicBlockIndicator`, `MeasureTheory.periodicBlockIndicator_def`,
  `MeasureTheory.sum_periodicBlockIndicator_eq_one`: periodic block indicator functions partitioning
  unity over a period `1, ..., N`.
- `MeasureTheory.harmonicMeanPeriod`, `MeasureTheory.harmonicMeanPeriod_def`,
  `MeasureTheory.inv_harmonicMeanPeriod`, `MeasureTheory.harmonicMeanPeriod_two`: periodic harmonic
  mean and its two-phase specialization `2 α β / (α + β)`.
- `Function.Periodic.tendsto_intervalIntegral_comp_div`,
  `Function.Periodic.tendsto_intervalIntegral_comp_div_moving`,
  `Function.Periodic.tendstoWeaklyL1LocOn_comp_div`: Fejér averaging for oscillating $P$-periodic
  $L^1_{\mathrm{loc}}$ functions on fixed intervals, moving intervals, and weakly in
  $L^1_{\mathrm{loc}}(\mathbb{R})$.
- `MeasureTheory.tendstoWeaklyL1LocOn_stepConstCeil_of_periodic`,
  `MeasureTheory.tendstoWeaklyL1LocOn_inv_stepConstCeil_of_periodic`,
  `MeasureTheory.tendstoWeaklyL1LocOn_periodicBlockIndicator`: weak-$L^1_{\mathrm{loc}}$
  homogenization on $[0, \infty)$ of $N$-periodic ceiling step interpolants, reciprocal weights,
  and block indicators.
- Non-vacuity and non-tautology witnesses: `MeasureTheory.exists_periodic_stepConstCeil_witness`,
  `MeasureTheory.not_tendstoWeaklyL1On_stepConstCeil_natCast`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Ceiling step interpolants, periodic block indicators, and harmonic means -/

/-- The piecewise-constant ceiling step interpolant of `c : ℕ → ℝ` at step size `τ : ℝ`,
evaluating to `c ⌈t / τ⌉₊` (so on `((n - 1) τ, n τ]` it takes the constant value `c n`). -/
noncomputable def stepConstCeil (τ : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  c ⌈t / τ⌉₊

lemma stepConstCeil_def (τ : ℝ) (c : ℕ → ℝ) (t : ℝ) :
    stepConstCeil τ c t = c ⌈t / τ⌉₊ := by
  rfl

@[simp, grind =]
lemma stepConstCeil_zero (τ : ℝ) (c : ℕ → ℝ) :
    stepConstCeil τ c 0 = c 0 := by
  simp [stepConstCeil]

lemma stepConstCeil_of_nonpos {τ : ℝ} (hτ : 0 < τ) (c : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    stepConstCeil τ c t = c 0 := by
  have hdiv : t / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hτ.le
  simp [stepConstCeil, Nat.ceil_eq_zero.2 hdiv]

lemma stepConstCeil_of_mem_Ioc {τ : ℝ} (hτ : 0 < τ) (c : ℕ → ℝ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) :
    stepConstCeil τ c t = c (n + 1) := by
  have h1 : (n : ℝ) < t / τ := (lt_div_iff₀ hτ).2 ht.1
  have h2 : t / τ ≤ (n + 1 : ℕ) := (div_le_iff₀ hτ).2 ht.2
  have hceil : ⌈t / τ⌉₊ = n + 1 :=
    le_antisymm (Nat.ceil_le.2 h2) (Nat.succ_le_of_lt (Nat.lt_ceil.2 h1))
  simp [stepConstCeil, hceil]

lemma stepConstCeil_of_mem_Ioc_sub_one {τ : ℝ} (hτ : 0 < τ) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ)) :
    stepConstCeil τ c t = c n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using stepConstCeil_of_mem_Ioc hτ c (n := m) ht

lemma measurable_stepConstCeil (τ : ℝ) (c : ℕ → ℝ) :
    Measurable (stepConstCeil τ c) := by
  have hceil : Measurable (fun t : ℝ ↦ ⌈t / τ⌉₊) := by
    by_cases hτ : 0 ≤ τ
    · exact Monotone.measurable fun x y hxy ↦
        Nat.ceil_mono (div_le_div_of_nonneg_right hxy hτ)
    · push Not at hτ
      exact Antitone.measurable fun x y hxy ↦ by
        refine Nat.ceil_mono ?_
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hxy (inv_nonpos.2 hτ.le)
  exact (measurable_of_countable c).comp hceil

/-- For `τ > 0`, the ceiling step interpolant `stepConstCeil τ c` is integrable on every compact
interval `[a, b]`. -/
theorem integrableOn_stepConstCeil {τ : ℝ} (hτ : 0 < τ) (c : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (stepConstCeil τ c) (Icc a b) := by
  let N : ℕ := ⌈max b 0 / τ⌉₊
  let B : ℝ := ∑ n ∈ Finset.range (N + 1), |c n|
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (measurable_stepConstCeil τ c).aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, stepConstCeil]
  have hle : ⌈t / τ⌉₊ ≤ N :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (ht.2.trans (le_max_left _ _)) hτ.le)
  have hmem : ⌈t / τ⌉₊ ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hle)
  exact Finset.single_le_sum (f := fun n ↦ |c n|) (fun _ _ ↦ abs_nonneg _) hmem

/-- Over `M` steps `[0, M τ]`, the integral of `stepConstCeil τ c` equals
`τ * ∑ i ∈ Finset.Icc 1 M, c i`. -/
theorem integral_Icc_stepConstCeil_eq_sum {τ : ℝ} (hτ : 0 < τ) (c : ℕ → ℝ) (M : ℕ) :
    ∫ t in Icc (0 : ℝ) ((M : ℝ) * τ), stepConstCeil τ c t =
      τ * ∑ i ∈ Finset.Icc 1 M, c i := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM0 : (0 : ℝ) ≤ (M : ℝ) * τ := by positivity
    have hM1 : (M : ℝ) * τ ≤ ((M + 1 : ℕ) : ℝ) * τ := by push_cast; linarith
    have h0M1 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * τ := hM0.trans hM1
    have hint1 : IntervalIntegrable (stepConstCeil τ c) volume 0 ((M : ℝ) * τ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM0).2
        (integrableOn_stepConstCeil hτ c 0 ((M : ℝ) * τ))
    have hint2 : IntervalIntegrable (stepConstCeil τ c) volume ((M : ℝ) * τ)
        (((M + 1 : ℕ) : ℝ) * τ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM1).2
        (integrableOn_stepConstCeil hτ c ((M : ℝ) * τ) (((M + 1 : ℕ) : ℝ) * τ))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0M1,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_of_le hM0, ← integral_Icc_eq_integral_Ioc, ih,
      intervalIntegral.integral_of_le hM1]
    have hblock : ∫ t in Ioc ((M : ℝ) * τ) (((M + 1 : ℕ) : ℝ) * τ), stepConstCeil τ c t =
        τ * c (M + 1) := by
      have hcongr : EqOn (stepConstCeil τ c) (fun _ ↦ c (M + 1))
          (Ioc ((M : ℝ) * τ) (((M + 1 : ℕ) : ℝ) * τ)) :=
        fun t ht ↦ stepConstCeil_of_mem_Ioc hτ c ht
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc]
      push_cast
      rw [show ((M : ℝ) + 1) * τ - (M : ℝ) * τ = τ by ring, ENNReal.toReal_ofReal hτ.le]
    rw [hblock]
    have hsum : ∑ i ∈ Finset.Icc 1 (M + 1), c i = (∑ i ∈ Finset.Icc 1 M, c i) + c (M + 1) := by
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    rw [hsum, mul_add]

/-- The `i`-th `N`-periodic block indicator of step size `τ`, taking value `1` on steps
`⌈t / τ⌉₊ ≡ i [MOD N]` and `0` elsewhere. -/
noncomputable def periodicBlockIndicator (N i : ℕ) (τ t : ℝ) : ℝ :=
  stepConstCeil τ (fun n ↦ if n % N = i % N then 1 else 0) t

lemma periodicBlockIndicator_def (N i : ℕ) (τ t : ℝ) :
    periodicBlockIndicator N i τ t =
      stepConstCeil τ (fun n ↦ if n % N = i % N then 1 else 0) t := by
  rfl

@[simp, grind =]
lemma periodicBlockIndicator_zero (N i : ℕ) (τ : ℝ) :
    periodicBlockIndicator N i τ 0 = if 0 = i % N then 1 else 0 := by
  rw [periodicBlockIndicator, stepConstCeil_zero, Nat.zero_mod]

lemma periodicBlockIndicator_nonneg (N i : ℕ) (τ t : ℝ) :
    0 ≤ periodicBlockIndicator N i τ t := by
  simp only [periodicBlockIndicator, stepConstCeil]
  split_ifs <;> norm_num

lemma periodicBlockIndicator_le_one (N i : ℕ) (τ t : ℝ) :
    periodicBlockIndicator N i τ t ≤ 1 := by
  simp only [periodicBlockIndicator, stepConstCeil]
  split_ifs <;> norm_num

lemma periodicBlockIndicator_of_mem_Ioc {N i k : ℕ} {τ t : ℝ} (hτ : 0 < τ) (hi : 1 ≤ i)
    (ht : t ∈ Ioc (((k * N + i - 1 : ℕ) : ℝ) * τ) (((k * N + i : ℕ) : ℝ) * τ)) :
    periodicBlockIndicator N i τ t = 1 := by
  rw [periodicBlockIndicator, stepConstCeil_of_mem_Ioc_sub_one hτ _ (by omega) ht]
  simp [Nat.add_mod, Nat.mul_mod_left]

private lemma sum_indicator_mod_Icc_eq_one {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (if m % N = i % N then (1 : ℝ) else 0) = 1 := by
  let i₀ : ℕ := if m % N = 0 then N else m % N
  have hi₀_mem : i₀ ∈ Finset.Icc 1 N := by
    simp only [Finset.mem_Icc, i₀]
    split_ifs with h0
    · exact ⟨hN, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt m hN).le⟩
  have hi₀_mod : m % N = i₀ % N := by
    simp only [i₀]
    split_ifs with h0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (Nat.mod_lt m hN)]
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀_mod]
  · intro i hi hne
    have hneq : m % N ≠ i % N := by
      intro hmod
      apply hne
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
      have hiN : i ≤ N := (Finset.mem_Icc.1 hi).2
      rcases eq_or_lt_of_le hiN with rfl | hlt
      · simp only [Nat.mod_self] at hmod
        simp [i₀, hmod]
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        have hi0 : i ≠ 0 := by omega
        simp [i₀, hmod, hi0]
    simp [hneq]
  · intro hnot
    exact absurd hi₀_mem hnot

/-- For `N > 0`, the `N`-periodic block indicators for `i ∈ {1, ..., N}` form a partition of
unity on `ℝ`. -/
theorem sum_periodicBlockIndicator_eq_one {N : ℕ} (hN : 0 < N) (τ t : ℝ) :
    ∑ i ∈ Finset.Icc 1 N, periodicBlockIndicator N i τ t = 1 := by
  simpa only [periodicBlockIndicator, stepConstCeil] using
    sum_indicator_mod_Icc_eq_one hN ⌈t / τ⌉₊

/-- The harmonic mean of the first `N` entries `a 1, ..., a N` of a sequence `a : ℕ → ℝ`,
defined as `N / ∑ i ∈ Finset.Icc 1 N, (a i)⁻¹`. -/
noncomputable def harmonicMeanPeriod (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  (N : ℝ) / ∑ i ∈ Finset.Icc 1 N, (a i)⁻¹

lemma harmonicMeanPeriod_def (N : ℕ) (a : ℕ → ℝ) :
    harmonicMeanPeriod N a = (N : ℝ) / ∑ i ∈ Finset.Icc 1 N, (a i)⁻¹ := by
  rfl

@[simp]
lemma inv_harmonicMeanPeriod (N : ℕ) (a : ℕ → ℝ) :
    (harmonicMeanPeriod N a)⁻¹ = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, (a i)⁻¹ := by
  rw [harmonicMeanPeriod, inv_div, div_eq_inv_mul]

lemma harmonicMeanPeriod_pos {N : ℕ} (hN : 0 < N) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 N, 0 < a i) :
    0 < harmonicMeanPeriod N a := by
  rw [harmonicMeanPeriod]
  refine div_pos (Nat.cast_pos.2 hN) ?_
  refine Finset.sum_pos (fun i hi ↦ inv_pos.2 (ha i hi)) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩

/-- For a two-phase sequence (`N = 2`), the harmonic mean specializes to
`2 * a 1 * a 2 / (a 1 + a 2)` whenever `a 1 ≠ 0` and `a 2 ≠ 0`. -/
theorem harmonicMeanPeriod_two {a : ℕ → ℝ} (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    harmonicMeanPeriod 2 a = 2 * a 1 * a 2 / (a 1 + a 2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [harmonicMeanPeriod, hIcc, Finset.sum_pair (by decide)]
  push_cast
  field_simp [h1, h2]
  ring

end MeasureTheory

/-! ### Fejér weak-$L^1$ averaging for continuous-variable periodic functions -/

namespace Function.Periodic

private lemma tendsto_mul_intervalIntegral_zero_div {ι : Type*} {l : Filter ι}
    {g : ℝ → ℝ} {P : ℝ} (hg : Periodic g P) (hP : 0 < P)
    (hint : IntervalIntegrable g volume 0 P)
    {c ε : ι → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀)) (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ε i * ∫ x in (0 : ℝ)..(c i / ε i), g x) l
      (𝓝 (c₀ * (P⁻¹ * ∫ x in (0 : ℝ)..P, g x))) := by
  set I : ℝ := ∫ x in (0 : ℝ)..P, g x
  set m : ℝ := sInf ((fun t ↦ ∫ x in (0 : ℝ)..t, g x) '' Icc 0 P)
  set M : ℝ := sSup ((fun t ↦ ∫ x in (0 : ℝ)..t, g x) '' Icc 0 P)
  have hε0 : Tendsto ε l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hfloor : Tendsto (fun i ↦ ε i * (⌊c i / ε i / P⌋ : ℝ)) l (𝓝 (c₀ * P⁻¹)) := by
    have hupper : Tendsto (fun i ↦ c i * P⁻¹) l (𝓝 (c₀ * P⁻¹)) := hc.mul_const P⁻¹
    have hlower : Tendsto (fun i ↦ c i * P⁻¹ - ε i) l (𝓝 (c₀ * P⁻¹)) := by
      simpa only [sub_zero] using hupper.sub hε0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [hε_pos] with i hi
      have hlt : c i / ε i / P - 1 < (⌊c i / ε i / P⌋ : ℝ) := Int.sub_one_lt_floor _
      have hmul := mul_le_mul_of_nonneg_left hlt.le hi.le
      have heq : ε i * (c i / ε i / P - 1) = c i * P⁻¹ - ε i := by
        field_simp [hi.ne', hP.ne']
      rwa [heq] at hmul
    · filter_upwards [hε_pos] with i hi
      have hle : (⌊c i / ε i / P⌋ : ℝ) ≤ c i / ε i / P := Int.floor_le _
      have hmul := mul_le_mul_of_nonneg_left hle hi.le
      have heq : ε i * (c i / ε i / P) = c i * P⁻¹ := by
        field_simp [hi.ne', hP.ne']
      rwa [heq] at hmul
  have hbound (K : ℝ) : Tendsto (fun i ↦ ε i * K + (ε i * (⌊c i / ε i / P⌋ : ℝ)) * I) l
      (𝓝 (c₀ * (P⁻¹ * I))) := by
    have h1 : Tendsto (fun i ↦ ε i * K) l (𝓝 0) := by
      simpa only [zero_mul] using hε0.mul_const K
    simpa only [zero_add, mul_assoc] using h1.add (hfloor.mul_const I)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbound m) (hbound M) ?_ ?_
  · filter_upwards [hε_pos] with i hi
    have h := hg.sInf_add_zsmul_le_integral_of_pos hint hP (c i / ε i)
    rw [zsmul_eq_mul] at h
    simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left h hi.le
  · filter_upwards [hε_pos] with i hi
    have h := hg.integral_le_sSup_add_zsmul_of_pos hint hP (c i / ε i)
    rw [zsmul_eq_mul] at h
    simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left h hi.le

/-- **Fejér averaging with moving endpoints**: for a `P`-periodic function `g` (`0 < P`) that is
interval integrable on `[0, P]`, if `a i → a₀`, `b i → b₀`, and `ε i → 0⁺`, then
`∫ s in a i..b i, g (s / ε i) → (b₀ - a₀) * (P⁻¹ * ∫ s in 0..P, g s)`. -/
theorem tendsto_intervalIntegral_comp_div_moving {ι : Type*} {l : Filter ι}
    {g : ℝ → ℝ} {P : ℝ} (hg : Periodic g P) (hP : 0 < P)
    (hint : IntervalIntegrable g volume 0 P)
    {a b ε : ι → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ∫ s in a i..b i, g (s / ε i)) l
      (𝓝 ((b₀ - a₀) * (P⁻¹ * ∫ s in (0 : ℝ)..P, g s))) := by
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hsub := (hg.tendsto_mul_intervalIntegral_zero_div hP hint hb hε).sub
    (hg.tendsto_mul_intervalIntegral_zero_div hP hint ha hε)
  rw [← sub_mul] at hsub
  refine hsub.congr' ?_
  filter_upwards [hε_pos] with i hi
  symm
  rw [intervalIntegral.integral_comp_div (f := g) hi.ne', smul_eq_mul, ← mul_sub,
    intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable₀ hP.ne' hint 0 (b i / ε i))
      (hg.intervalIntegrable₀ hP.ne' hint 0 (a i / ε i))]

/-- **Fejér averaging on a fixed interval**: for a `P`-periodic function `g` (`0 < P`) that is
interval integrable on `[0, P]`, `∫ s in a..b, g (s / ε) → (b - a) * (P⁻¹ * ∫ s in 0..P, g s)`
as `ε → 0⁺`. -/
theorem tendsto_intervalIntegral_comp_div {g : ℝ → ℝ} {P : ℝ}
    (hg : Periodic g P) (hP : 0 < P) (hint : IntervalIntegrable g volume 0 P) (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ s in a..b, g (s / ε)) (𝓝[>] 0)
      (𝓝 ((b - a) * (P⁻¹ * ∫ s in (0 : ℝ)..P, g s))) :=
  hg.tendsto_intervalIntegral_comp_div_moving hP hint tendsto_const_nhds tendsto_const_nhds
    tendsto_id

private lemma integrableOn_comp_div_Icc {g : ℝ → ℝ} {P : ℝ}
    (hg : Periodic g P) (hP : 0 < P) (hint : IntervalIntegrable g volume 0 P)
    {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    IntegrableOn (fun s ↦ g (s / ε)) (Icc a b) := by
  by_cases hab : a ≤ b
  · have hmul := IntervalIntegrable.comp_mul_right
      (hg.intervalIntegrable₀ hP.ne' hint (a / ε) (b / ε)) (c := ε⁻¹)
    have hdiv : IntervalIntegrable (fun s ↦ g (s / ε)) volume a b := by
      simpa only [div_eq_mul_inv, inv_inv, inv_mul_cancel_right₀ hε.ne'] using hmul
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hdiv.1
  · rw [Icc_eq_empty hab]
    exact integrableOn_empty

private lemma tendsto_sum_range {α : Type*} {l : Filter α} (n : ℕ)
    (F : ℕ → α → ℝ) (L : ℕ → ℝ) (hF : ∀ j < n, Tendsto (F j) l (𝓝 (L j))) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range n, F j k) l (𝓝 (∑ j ∈ Finset.range n, L j)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hF j (Nat.lt_succ_of_lt hj)).add (hF n (Nat.lt_succ_self n))

private lemma abs_sub_le_three (a b c d : ℝ) :
    |a - d| ≤ |a - b| + |b - c| + |d - c| := by
  have h1 := abs_add_le (a - b) (b - c)
  have h2 := abs_add_le (a - b + (b - c)) (c - d)
  rw [show a - b + (b - c) + (c - d) = a - d by ring, abs_sub_comm c d] at h2
  linarith

private lemma abs_avg_le_of_abs_le {g : ℝ → ℝ} {P R : ℝ} (hP : 0 < P) (hgR : ∀ x, |g x| ≤ R) :
    |P⁻¹ * ∫ x in (0 : ℝ)..P, g x| ≤ R := by
  have h1 : |∫ x in (0 : ℝ)..P, g x| ≤ R * |P - 0| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := 0) (b := P)
      (C := R) (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hgR x)
    rwa [Real.norm_eq_abs] at h
  rw [sub_zero, abs_of_pos hP] at h1
  rw [abs_mul, abs_inv, abs_of_pos hP]
  calc P⁻¹ * |∫ x in (0 : ℝ)..P, g x| ≤ P⁻¹ * (R * P) := by gcongr
    _ = R := by field_simp [hP.ne']

private lemma tendsto_integral_mul_continuous_of_bounded {g : ℝ → ℝ} {P R : ℝ}
    (hg : Periodic g P) (hP : 0 < P) (hint : IntervalIntegrable g volume 0 P)
    (hR : 0 ≤ R) (hgR : ∀ x, |g x| ≤ R)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hh : Continuous h) :
    Tendsto (fun k ↦ ∫ s in Icc a b, g (s / ε k) * h s) atTop
      (𝓝 (∫ s in Icc a b, (P⁻¹ * ∫ x in (0 : ℝ)..P, g x) * h s)) := by
  set avg : ℝ := P⁻¹ * ∫ x in (0 : ℝ)..P, g x
  have havg_abs : |avg| ≤ R := abs_avg_le_of_abs_le hP hgR
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Measure.restrict_singleton]
  have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Eventually.of_forall hε_pos)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hba : 0 < b - a := sub_pos.2 hlt
  have hR1 : 0 < R + 1 := by linarith
  have huc : UniformContinuousOn h (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc
    (η / (4 * (R + 1) * (b - a))) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn_pos : 0 < n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hn
    exact not_lt_of_ge (div_nonneg hba.le hδ.le) hn
  let step : ℝ := (b - a) / (n : ℝ)
  have hstep_pos : 0 < step := div_pos hba (Nat.cast_pos.2 hn_pos)
  have hns : (n : ℝ) * step = b - a := by
    simp only [step]; field_simp [(Nat.cast_pos.2 hn_pos).ne']
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hn_pos)]
    linarith [(div_lt_iff₀ hδ).1 hn]
  let x : ℕ → ℝ := fun j ↦ a + (j : ℝ) * step
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by simp only [x, hns]; ring
  have hx_mem : ∀ j ≤ n, x j ∈ Icc a b := fun j hj ↦ by
    refine ⟨by simp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) j, hstep_pos], ?_⟩
    have : (j : ℝ) * step ≤ (n : ℝ) * step :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hstep_pos.le
    simp only [x]; linarith [hns]
  have hsum_tendsto :
      Tendsto (fun k ↦ ∑ j ∈ Finset.range n, h (x j) * ∫ s in x j..x (j + 1), g (s / ε k)) atTop
        (𝓝 (∑ j ∈ Finset.range n, h (x j) * ((x (j + 1) - x j) * avg))) :=
    tendsto_sum_range n _ _ fun j _ ↦
      ((hg.tendsto_intervalIntegral_comp_div hP hint (x j) (x (j + 1))).comp hε_nhds).const_mul
        (h (x j))
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hsum_tendsto) (η / 2) (half_pos hη)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hdecomp (F : ℝ → ℝ) (hF : ∀ j < n, IntervalIntegrable F volume (x j) (x (j + 1))) :
      ∫ s in Icc a b, F s = ∑ j ∈ Finset.range n, ∫ s in x j..x (j + 1), F s := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, ← hx0, ← hxn]
    exact (intervalIntegral.sum_integral_adjacent_intervals hF).symm
  have hF1_int (j : ℕ) (_ : j < n) :
      IntervalIntegrable (fun s ↦ g (s / ε k) * h s) volume (x j) (x (j + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by simp only [x, Nat.cast_add, Nat.cast_one]; linarith)).2
      ((hg.integrableOn_comp_div_Icc hP hint (hε_pos k) (x j) (x (j + 1))).mul_continuousOn
        hh.continuousOn isCompact_Icc)
  have hF2_int (j : ℕ) (_ : j < n) :
      IntervalIntegrable (fun s ↦ avg * h s) volume (x j) (x (j + 1)) :=
    (continuous_const.mul hh).intervalIntegrable _ _
  have herr_piece (w : ℝ → ℝ) (hwR : ∀ s, |w s| ≤ R)
      (hw_int : ∀ j < n, IntervalIntegrable w volume (x j) (x (j + 1)))
      (hwh_int : ∀ j < n, IntervalIntegrable (fun s ↦ w s * h s) volume (x j) (x (j + 1))) :
      |(∑ j ∈ Finset.range n, ∫ s in x j..x (j + 1), w s * h s) -
        ∑ j ∈ Finset.range n, h (x j) * ∫ s in x j..x (j + 1), w s| ≤ η / 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        |(∫ s in x j..x (j + 1), w s * h s) - h (x j) * ∫ s in x j..x (j + 1), w s| ≤
          step * (R * (η / (4 * (R + 1) * (b - a)))) := by
      have hjlt : j < n := Finset.mem_range.1 hj
      have hle : x j ≤ x (j + 1) := by simp only [x, Nat.cast_add, Nat.cast_one]; linarith
      have hsub_eq : (∫ s in x j..x (j + 1), w s * h s) - h (x j) * ∫ s in x j..x (j + 1), w s =
          ∫ s in x j..x (j + 1), w s * (h s - h (x j)) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hwh_int j hjlt) ((hw_int j hjlt).const_mul _)]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hsub_eq]
      have hbd : ∀ s ∈ uIoc (x j) (x (j + 1)),
          ‖w s * (h s - h (x j))‖ ≤ R * (η / (4 * (R + 1) * (b - a))) := fun s hs ↦ by
        rw [uIoc_of_le hle] at hs
        have hs_mem : s ∈ Icc a b :=
          ⟨(hx_mem j hjlt.le).1.trans hs.1.le, hs.2.trans (hx_mem (j + 1) hjlt).2⟩
        have hdist : dist s (x j) < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
          have : x (j + 1) - x j = step := by simp only [x, Nat.cast_add, Nat.cast_one]; ring
          linarith [hs.2]
        have hh_diff : |h s - h (x j)| < η / (4 * (R + 1) * (b - a)) := by
          simpa [Real.dist_eq] using hδ_uc s hs_mem (x j) (hx_mem j hjlt.le) hdist
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hwR s) hh_diff.le (abs_nonneg _) hR
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |x (j + 1) - x j| = step := by
        have : x (j + 1) - x j = step := by simp only [x, Nat.cast_add, Nat.cast_one]; ring
        rw [this, abs_of_pos hstep_pos]
      rw [Real.norm_eq_abs, hlen] at hle_int
      linarith
    calc ∑ j ∈ Finset.range n,
          |(∫ s in x j..x (j + 1), w s * h s) - h (x j) * ∫ s in x j..x (j + 1), w s|
        ≤ ∑ _j ∈ Finset.range n, step * (R * (η / (4 * (R + 1) * (b - a)))) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (step * (R * (η / (4 * (R + 1) * (b - a))))) := by simp
      _ = (b - a) * (R * (η / (4 * (R + 1) * (b - a)))) := by rw [← mul_assoc, hns]
      _ = (R / (R + 1)) * (η / 4) := by field_simp [hR1.ne', hba.ne']
      _ ≤ 1 * (η / 4) := by gcongr; rw [div_le_one hR1]; linarith
      _ = η / 4 := one_mul _
  have herr1 := herr_piece (fun s ↦ g (s / ε k)) (fun s ↦ hgR _)
    (fun j _ ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by simp only [x, Nat.cast_add, Nat.cast_one]; linarith)).2
      (hg.integrableOn_comp_div_Icc hP hint (hε_pos k) (x j) (x (j + 1)))) hF1_int
  have herr2 := herr_piece (fun _ ↦ avg) (fun _ ↦ havg_abs)
    (fun _ _ ↦ intervalIntegrable_const) hF2_int
  have hconst_sum :
      ∑ j ∈ Finset.range n, h (x j) * ∫ _s in x j..x (j + 1), avg =
        ∑ j ∈ Finset.range n, h (x j) * ((x (j + 1) - x j) * avg) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst_sum] at herr2
  have hmid : |(∑ j ∈ Finset.range n, h (x j) * ∫ s in x j..x (j + 1), g (s / ε k)) -
      ∑ j ∈ Finset.range n, h (x j) * ((x (j + 1) - x j) * avg)| < η / 2 := by
    simpa [Real.dist_eq] using hK k hk
  rw [Real.dist_eq, hdecomp _ hF1_int, hdecomp _ hF2_int]
  linarith [abs_sub_le_three
    (∑ j ∈ Finset.range n, ∫ s in x j..x (j + 1), g (s / ε k) * h s)
    (∑ j ∈ Finset.range n, h (x j) * ∫ s in x j..x (j + 1), g (s / ε k))
    (∑ j ∈ Finset.range n, h (x j) * ((x (j + 1) - x j) * avg))
    (∑ j ∈ Finset.range n, ∫ s in x j..x (j + 1), avg * h s)]

private lemma tendstoWeaklyL1On_comp_div_of_bounded {g : ℝ → ℝ} {P R : ℝ}
    (hg : Periodic g P) (hP : 0 < P) (hint : IntervalIntegrable g volume 0 P)
    (hR : 0 ≤ R) (hgR : ∀ x, |g x| ≤ R)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) :
    TendstoWeaklyL1On (fun k s ↦ g (s / ε k))
      (fun _ ↦ P⁻¹ * ∫ x in (0 : ℝ)..P, g x) a b := by
  set avg : ℝ := P⁻¹ * ∫ x in (0 : ℝ)..P, g x
  have havg_abs : |avg| ≤ R := abs_avg_le_of_abs_le hP hgR
  rw [tendstoWeaklyL1On_iff]
  refine ⟨fun k ↦ hg.integrableOn_comp_div_Icc hP hint (hε_pos k) a b,
    integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
  intro φ hφ ⟨C, hC⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  have hR1 : 0 < R + 1 := by linarith
  have hφ_int : IntegrableOn φ (Icc a b) :=
    IntegrableOn.of_bound measure_Icc_lt_top hφ (max C 0)
      (hC.mono fun s hs ↦ by rw [Real.norm_eq_abs]; exact hs.trans (le_max_left _ _))
  have hφ_ind : Integrable ((Icc a b).indicator φ) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hφ_int
  obtain ⟨h, hh_supp, hh_dist, hh_cont, _⟩ :=
    hφ_ind.exists_hasCompactSupport_integral_sub_le (ε := η / (4 * (R + 1))) (by positivity)
  have hh_Icc : ∫ s in Icc a b, |φ s - h s| ≤ η / (4 * (R + 1)) := by
    have hle : ∫ s in Icc a b, |φ s - h s| = ∫ s in Icc a b, ‖(Icc a b).indicator φ s - h s‖ :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [hs, Real.norm_eq_abs]
    rw [hle]
    exact (setIntegral_le_integral
      (hφ_ind.sub (hh_cont.integrable_of_hasCompactSupport hh_supp)).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)).trans hh_dist
  have hcont_lim := hg.tendsto_integral_mul_continuous_of_bounded hP hint hR hgR hε_pos hε_lim
    hab hh_cont
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hcont_lim) (η / 2) (half_pos hη)
  refine ⟨K, fun k hk ↦ ?_⟩
  have happrox (w : ℝ → ℝ) (hwR : ∀ s, |w s| ≤ R) (hw_int : IntegrableOn w (Icc a b)) :
      |(∫ s in Icc a b, w s * φ s) - ∫ s in Icc a b, w s * h s| ≤ η / 4 := by
    have hi1 : IntegrableOn (fun s ↦ w s * φ s) (Icc a b) :=
      (hw_int.bdd_mul hφ (hC.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)).congr
        (ae_of_all _ fun s ↦ mul_comm _ _)
    have hi2 : IntegrableOn (fun s ↦ w s * h s) (Icc a b) :=
      hw_int.mul_continuousOn hh_cont.continuousOn isCompact_Icc
    rw [← integral_sub hi1 hi2]
    have hsub_eq : (fun s ↦ w s * φ s - w s * h s) = fun s ↦ w s * (φ s - h s) := by ext s; ring
    rw [hsub_eq]
    have hnorm : |∫ s in Icc a b, w s * (φ s - h s)| ≤ ∫ s in Icc a b, R * |φ s - h s| := by
      have hi3 : IntegrableOn (fun s ↦ R * |φ s - h s|) (Icc a b) :=
        (hφ_int.sub hh_cont.continuousOn.integrableOn_Icc).abs.const_mul R
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hi3 (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hwR s) (abs_nonneg _)
    rw [integral_const_mul] at hnorm
    calc |∫ s in Icc a b, w s * (φ s - h s)|
        ≤ R * ∫ s in Icc a b, |φ s - h s| := hnorm
      _ ≤ R * (η / (4 * (R + 1))) := mul_le_mul_of_nonneg_left hh_Icc hR
      _ = (R / (R + 1)) * (η / 4) := by field_simp [hR1.ne']
      _ ≤ 1 * (η / 4) := by gcongr; rw [div_le_one hR1]; linarith
      _ = η / 4 := one_mul _
  have he1 := happrox (fun s ↦ g (s / ε k)) (fun s ↦ hgR _)
    (hg.integrableOn_comp_div_Icc hP hint (hε_pos k) a b)
  have he2 := happrox (fun _ ↦ avg) (fun _ ↦ havg_abs)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hmid : |(∫ s in Icc a b, g (s / ε k) * h s) - ∫ s in Icc a b, avg * h s| < η / 2 := by
    simpa [Real.dist_eq] using hK k hk
  rw [Real.dist_eq]
  linarith [abs_sub_le_three
    (∫ s in Icc a b, g (s / ε k) * φ s) (∫ s in Icc a b, g (s / ε k) * h s)
    (∫ s in Icc a b, avg * h s) (∫ s in Icc a b, avg * φ s)]

private lemma abs_sub_clamp_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    |y - max (-R) (min R y)| ≤ |y| := by
  by_cases h1 : y ≤ -R
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · push Not at h1
    by_cases h2 : y ≤ R
    · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]
      exact abs_nonneg _
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith),
        abs_of_pos (by linarith)]
      linarith

/-- **Fejér weak-$L^1_{\mathrm{loc}}(\mathbb{R})$ averaging**: if `g : ℝ → ℝ` is `P`-periodic
(`0 < P`) and interval integrable on `[0, P]`, and `ε k → 0` with `0 < ε k`, then
`fun k s ↦ g (s / ε k)` converges weakly in `L¹_loc(ℝ)` to the constant average
`P⁻¹ * ∫ s in 0..P, g s`. -/
theorem tendstoWeaklyL1LocOn_comp_div {g : ℝ → ℝ} {P : ℝ}
    (hg : Periodic g P) (hP : 0 < P) (hint : IntervalIntegrable g volume 0 P)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    MeasureTheory.TendstoWeaklyL1LocOn (fun k s ↦ g (s / ε k))
      (fun _ ↦ P⁻¹ * ∫ s in (0 : ℝ)..P, g s) Set.univ := by
  rw [tendstoWeaklyL1LocOn_iff]
  intro a b hab _
  set avg : ℝ := P⁻¹ * ∫ x in (0 : ℝ)..P, g x
  rw [tendstoWeaklyL1On_iff]
  refine ⟨fun k ↦ hg.integrableOn_comp_div_Icc hP hint (hε_pos k) a b,
    integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
  intro φ hφ ⟨C, hC⟩
  have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Eventually.of_forall hε_pos)
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ᵐ s ∂volume.restrict (Icc a b), |φ s| ≤ C' :=
    hC.mono fun s hs ↦ hs.trans (le_max_left _ _)
  let gT : ℕ → ℝ → ℝ := fun R s ↦ max (-(R : ℝ)) (min (R : ℝ) (g s))
  have hgT_per : ∀ R, Periodic (gT R) P := fun R s ↦ by simp only [gT, hg s]
  have hgT_bdd : ∀ R s, |gT R s| ≤ (R : ℝ) := fun R s ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  have hgT_int : ∀ R, IntervalIntegrable (gT R) volume 0 P := fun R ↦ by
    have hmeas : AEStronglyMeasurable (gT R) (volume.restrict (Icc 0 P)) :=
      aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf
        ((integrableOn_Icc_iff_integrableOn_Ioc).2 hint.1).aestronglyMeasurable)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hP.le).2
      (IntegrableOn.of_bound measure_Icc_lt_top hmeas (R : ℝ)
        (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hgT_bdd R s))
  have hdiff_tendsto : Tendsto (fun R : ℕ ↦ ∫ s in (0 : ℝ)..P, |g s - gT R s|) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℕ ↦ ∫ s in (0 : ℝ)..P, |g s - gT R s|) atTop
        (𝓝 (∫ _ in (0 : ℝ)..P, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s ↦ |g s|)
        (Eventually.of_forall fun R ↦ ?_) (Eventually.of_forall fun R ↦ ?_) hint.abs ?_
      · exact (hint.sub (hgT_int R)).abs.1.aestronglyMeasurable.mono_set (by rw [uIoc_of_le hP.le])
      · refine ae_of_all _ fun s _ ↦ ?_
        simpa [Real.norm_eq_abs] using abs_sub_clamp_le (Nat.cast_nonneg R) (g s)
      · refine ae_of_all _ fun s _ ↦
          tendsto_atTop_of_eventually_const (i₀ := ⌈|g s|⌉₊) fun R hR ↦ ?_
        have habs : |g s| ≤ (R : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hR)
        simp only [gT, min_eq_right (abs_le.1 habs).2, max_eq_right (abs_le.1 habs).1, sub_self,
          abs_zero]
    simpa using hlim
  rw [Metric.tendsto_atTop]
  intro η hη
  have hba0 : 0 ≤ b - a := sub_nonneg.2 hab
  have hscale_lim : Tendsto (fun R : ℕ ↦
      (C' + 1) * ((b - a) * (P⁻¹ * ∫ s in (0 : ℝ)..P, |g s - gT R s|))) atTop (𝓝 0) := by
    simpa using (((hdiff_tendsto.const_mul P⁻¹).const_mul (b - a)).const_mul (C' + 1))
  obtain ⟨R, hR_small⟩ := (Metric.tendsto_atTop.1 hscale_lim) (η / 6) (by positivity)
  have hR_bound : (C' + 1) * ((b - a) * (P⁻¹ * ∫ s in (0 : ℝ)..P, |g s - gT R s|)) < η / 6 := by
    have hnn : 0 ≤ (C' + 1) * ((b - a) * (P⁻¹ * ∫ s in (0 : ℝ)..P, |g s - gT R s|)) := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..P, |g s - gT R s| :=
        intervalIntegral.integral_nonneg hP.le fun _ _ ↦ abs_nonneg _
      positivity
    have h := hR_small R le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  set avgR : ℝ := P⁻¹ * ∫ x in (0 : ℝ)..P, gT R x
  have hweakR := (hgT_per R).tendstoWeaklyL1On_comp_div_of_bounded hP (hgT_int R)
    (Nat.cast_nonneg R) (hgT_bdd R) hε_pos hε_lim hab
  obtain ⟨K1, hK1⟩ :=
    (Metric.tendsto_atTop.1 (hweakR.tendsto_mul hφ ⟨C, hC⟩)) (η / 3) (by positivity)
  have hper_diff : Periodic (fun s ↦ |g s - gT R s|) P := fun s ↦ by simp [hg s, hgT_per R s]
  have hint_diff : IntervalIntegrable (fun s ↦ |g s - gT R s|) volume 0 P :=
    (hint.sub (hgT_int R)).abs
  have hdiff_scaled :=
    ((hper_diff.tendsto_intervalIntegral_comp_div hP hint_diff a b).comp hε_nhds).const_mul (C' + 1)
  obtain ⟨K2, hK2⟩ := (Metric.tendsto_atTop.1 hdiff_scaled) (η / 6) (by positivity)
  refine ⟨max K1 K2, fun k hk ↦ ?_⟩
  have h1 : |(∫ s in Icc a b, gT R (s / ε k) * φ s) - ∫ s in Icc a b, avgR * φ s| < η / 3 := by
    simpa [Real.dist_eq] using hK1 k ((le_max_left _ _).trans hk)
  have h2_int : (C' + 1) * ∫ s in a..b, |g (s / ε k) - gT R (s / ε k)| < η / 3 := by
    have hdist : |(C' + 1) * (∫ s in a..b, |g (s / ε k) - gT R (s / ε k)|) -
        (C' + 1) * ((b - a) * (P⁻¹ * ∫ s in (0 : ℝ)..P, |g s - gT R s|))| < η / 6 := by
      simpa [Real.dist_eq] using hK2 k ((le_max_right _ _).trans hk)
    linarith [(abs_lt.1 hdist).2]
  have herr_k : |(∫ s in Icc a b, g (s / ε k) * φ s) - ∫ s in Icc a b, gT R (s / ε k) * φ s| ≤
      (C' + 1) * ∫ s in a..b, |g (s / ε k) - gT R (s / ε k)| := by
    have hi1 : IntegrableOn (fun s ↦ g (s / ε k) * φ s) (Icc a b) :=
      ((hg.integrableOn_comp_div_Icc hP hint (hε_pos k) a b).bdd_mul hφ
        (hC'.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)).congr
          (ae_of_all _ fun s ↦ mul_comm _ _)
    have hi2 : IntegrableOn (fun s ↦ gT R (s / ε k) * φ s) (Icc a b) :=
      (((hgT_per R).integrableOn_comp_div_Icc hP (hgT_int R) (hε_pos k) a b).bdd_mul hφ
        (hC'.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)).congr
          (ae_of_all _ fun s ↦ mul_comm _ _)
    rw [← integral_sub hi1 hi2]
    have hsub_eq : (fun s ↦ g (s / ε k) * φ s - gT R (s / ε k) * φ s) =
        fun s ↦ (g (s / ε k) - gT R (s / ε k)) * φ s := by ext s; ring
    rw [hsub_eq]
    have hidiff : IntegrableOn (fun s ↦ (C' + 1) * |g (s / ε k) - gT R (s / ε k)|) (Icc a b) :=
      (hper_diff.integrableOn_comp_div_Icc hP hint_diff (hε_pos k) a b).const_mul (C' + 1)
    have hnorm : |∫ s in Icc a b, (g (s / ε k) - gT R (s / ε k)) * φ s| ≤
        ∫ s in Icc a b, (C' + 1) * |g (s / ε k) - gT R (s / ε k)| := by
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hidiff ?_
      filter_upwards [hC'] with s hs
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [integral_const_mul] at hnorm
    conv_rhs at hnorm => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hnorm
  have herr_avg : |(∫ s in Icc a b, avg * φ s) - ∫ s in Icc a b, avgR * φ s| < η / 6 := by
    have havg_diff : |avg - avgR| ≤ P⁻¹ * ∫ s in (0 : ℝ)..P, |g s - gT R s| := by
      have heq : avg - avgR = P⁻¹ * ∫ s in (0 : ℝ)..P, (g s - gT R s) := by
        simp only [avg, avgR, ← mul_sub, ← intervalIntegral.integral_sub hint (hgT_int R)]
      rw [heq, abs_mul, abs_inv, abs_of_pos hP]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hP.le)
        (inv_nonneg.2 hP.le)
    have hi (c : ℝ) : IntegrableOn (fun s ↦ c * φ s) (Icc a b) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := c)).bdd_mul hφ
        (hC'.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)).congr
          (ae_of_all _ fun s ↦ mul_comm _ _)
    rw [← integral_sub (hi avg) (hi avgR)]
    have hsub_eq : (fun s ↦ avg * φ s - avgR * φ s) = fun s ↦ (avg - avgR) * φ s := by ext s; ring
    rw [hsub_eq]
    have hnorm : |∫ s in Icc a b, (avg - avgR) * φ s| ≤
        ∫ s in Icc a b, |avg - avgR| * (C' + 1) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      filter_upwards [hC'] with s hs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal hba0] at hnorm
    have hle : (b - a) * (|avg - avgR| * (C' + 1)) ≤
        (C' + 1) * ((b - a) * (P⁻¹ * ∫ s in (0 : ℝ)..P, |g s - gT R s|)) := by
      have hmul := mul_le_mul_of_nonneg_left havg_diff (by positivity : 0 ≤ (C' + 1) * (b - a))
      linarith
    exact (hnorm.trans hle).trans_lt hR_bound
  rw [Real.dist_eq]
  linarith [abs_sub_le_three
    (∫ s in Icc a b, g (s / ε k) * φ s) (∫ s in Icc a b, gT R (s / ε k) * φ s)
    (∫ s in Icc a b, avgR * φ s) (∫ s in Icc a b, avg * φ s)]

end Function.Periodic

/-! ### Weak-$L^1_{\mathrm{loc}}$ convergence of $N$-periodic ceiling step interpolants -/

namespace MeasureTheory

/-- **Weak-$L^1_{\mathrm{loc}}([0, \infty))$ homogenization of $N$-periodic ceiling step
interpolants**: if `0 < N`, `c : ℕ → ℝ` is `N`-periodic, and `0 < τ k` with `τ k → 0`, then
`stepConstCeil (τ k) c` converges weakly in `L¹_loc([0, ∞))` to the period average
`(N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, c i`. -/
theorem tendstoWeaklyL1LocOn_stepConstCeil_of_periodic {N : ℕ} (hN : 0 < N)
    {c : ℕ → ℝ} (hc : Function.Periodic c N) {τ : ℕ → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0)) :
    TendstoWeaklyL1LocOn (fun k t ↦ stepConstCeil (τ k) c t)
      (fun _ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, c i) (Ici 0) := by
  let g : ℝ → ℝ := fun s ↦ c (⌈s⌉ % (N : ℤ)).toNat
  have hg_per : Function.Periodic g (N : ℝ) := fun s ↦ by
    have hceil : ⌈s + (N : ℝ)⌉ = ⌈s⌉ + (N : ℤ) := by
      simpa only [Int.cast_natCast] using Int.ceil_add_intCast s (N : ℤ)
    simp only [g, hceil, Int.add_emod_right]
  have hc_mod : ∀ n : ℕ, c (n % N) = c n := fun n ↦ by
    have hper_mul : ∀ q : ℕ, c (n % N + q * N) = c (n % N) := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hc, ih]
    have h := hper_mul (n / N)
    rw [Nat.mul_comm (n / N) N, Nat.mod_add_div n N] at h
    exact h.symm
  have hg_pos : ∀ s : ℝ, 0 < s → g s = stepConstCeil 1 c s := fun s hs ↦ by
    have hceil : ⌈s⌉ = (⌈s⌉₊ : ℤ) := (Int.natCast_ceil_eq_ceil hs.le).symm
    have hmod : (⌈s⌉ % (N : ℤ)).toNat = ⌈s⌉₊ % N := by
      rw [hceil, ← Int.natCast_emod, Int.toNat_natCast]
    simp only [g, stepConstCeil, div_one, hmod, hc_mod]
  have hg_eq_Ioc : ∀ s ∈ Ioc (0 : ℝ) (N : ℝ), g s = stepConstCeil 1 c s :=
    fun s hs ↦ hg_pos s hs.1
  have hg_int : IntervalIntegrable g volume 0 (N : ℝ) := by
    have hstep_int : IntegrableOn (stepConstCeil 1 c) (Ioc 0 (N : ℝ)) :=
      (integrableOn_stepConstCeil one_pos c 0 (N : ℝ)).mono_set Ioc_subset_Icc_self
    have hg_Ioc : IntegrableOn g (Ioc 0 (N : ℝ)) :=
      hstep_int.congr_fun (fun s hs ↦ (hg_eq_Ioc s hs).symm) measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2 hg_Ioc
  have hg_integral : ∫ s in (0 : ℝ)..(N : ℝ), g s = ∑ i ∈ Finset.Icc 1 N, c i := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N),
      setIntegral_congr_fun measurableSet_Ioc hg_eq_Ioc, ← integral_Icc_eq_integral_Ioc]
    simpa using integral_Icc_stepConstCeil_eq_sum one_pos c N
  have hfejer := hg_per.tendstoWeaklyL1LocOn_comp_div (Nat.cast_pos.2 hN) hg_int hτ_pos hτ_lim
  rw [hg_integral] at hfejer
  rw [tendstoWeaklyL1LocOn_iff]
  intro a b hab hsub
  have ha0 : 0 ≤ a := hsub ⟨le_rfl, hab⟩
  refine ((tendstoWeaklyL1LocOn_iff.1 hfejer) a b hab (subset_univ _)).congr_ae (fun k ↦ ?_)
    EventuallyEq.rfl
  have hpos_ae : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < t := by
    have hne : ∀ᵐ t ∂volume.restrict (Icc a b), t ≠ 0 := by
      rw [ae_iff]
      have hsub0 : {t : ℝ | ¬ t ≠ 0} = {0} := by ext t; simp
      rw [hsub0, Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with t ht hne0
    exact lt_of_le_of_ne (ha0.trans ht.1) hne0.symm
  filter_upwards [hpos_ae] with t ht
  rw [hg_pos (t / τ k) (div_pos ht (hτ_pos k))]
  simp [stepConstCeil]

/-- **Weak-$L^1_{\mathrm{loc}}([0, \infty))$ homogenization of reciprocal periodic weights**:
if `0 < N`, `a : ℕ → ℝ` is `N`-periodic, and `0 < τ k` with `τ k → 0`, then
`(stepConstCeil (τ k) a ·)⁻¹` converges weakly in `L¹_loc([0, ∞))` to
`(harmonicMeanPeriod N a)⁻¹`. -/
theorem tendstoWeaklyL1LocOn_inv_stepConstCeil_of_periodic {N : ℕ} (hN : 0 < N)
    {a : ℕ → ℝ} (ha : Function.Periodic a N) {τ : ℕ → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0)) :
    TendstoWeaklyL1LocOn (fun k t ↦ (stepConstCeil (τ k) a t)⁻¹)
      (fun _ ↦ (harmonicMeanPeriod N a)⁻¹) (Ici 0) := by
  have hinv_per : Function.Periodic (fun n ↦ (a n)⁻¹) N := fun n ↦ by simp [ha n]
  simpa only [stepConstCeil, inv_harmonicMeanPeriod] using
    tendstoWeaklyL1LocOn_stepConstCeil_of_periodic hN hinv_per hτ_pos hτ_lim

/-- **Weak-$L^1_{\mathrm{loc}}([0, \infty))$ averaging of periodic block indicators**:
for any `0 < N`, `i : ℕ`, and step sizes `0 < τ k` with `τ k → 0`,
`periodicBlockIndicator N i (τ k)` converges weakly in `L¹_loc([0, ∞))` to `(N : ℝ)⁻¹`. -/
theorem tendstoWeaklyL1LocOn_periodicBlockIndicator {N : ℕ} (hN : 0 < N) (i : ℕ)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0)) :
    TendstoWeaklyL1LocOn (fun k t ↦ periodicBlockIndicator N i (τ k) t)
      (fun _ ↦ (N : ℝ)⁻¹) (Ici 0) := by
  let c : ℕ → ℝ := fun n ↦ if n % N = i % N then 1 else 0
  have hc_per : Function.Periodic c N := fun n ↦ by simp [c, Nat.add_mod_right]
  have hsum : ∑ j ∈ Finset.Icc 1 N, c j = 1 := by
    simpa only [c, eq_comm] using sum_indicator_mod_Icc_eq_one hN i
  simpa only [periodicBlockIndicator, c, hsum, mul_one] using
    tendstoWeaklyL1LocOn_stepConstCeil_of_periodic hN hc_per hτ_pos hτ_lim

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Nontrivial two-phase witness: for alternating weights `a(2m) = 2`, `a(2m+1) = 1` and step sizes
`τ k = (k + 1)⁻¹`, the harmonic mean equals `4 / 3`, the reciprocal step interpolants converge
weakly in `L¹_loc([0, ∞))` to `3 / 4`, and the first block indicator converges weakly to `1 / 2`. -/
theorem exists_periodic_stepConstCeil_witness :
    ∃ a : ℕ → ℝ, ∃ τ : ℕ → ℝ,
      harmonicMeanPeriod 2 a = 4 / 3 ∧
      TendstoWeaklyL1LocOn (fun k t ↦ (stepConstCeil (τ k) a t)⁻¹) (fun _ ↦ 3 / 4) (Ici 0) ∧
      TendstoWeaklyL1LocOn (fun k t ↦ periodicBlockIndicator 2 1 (τ k) t) (fun _ ↦ 1 / 2)
        (Ici 0) := by
  let a : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 2 else 1
  let τ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ha_per : Function.Periodic a 2 := fun n ↦ by simp [a]
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ inv_pos.2 (by positivity)
  have hτ_lim : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhm : harmonicMeanPeriod 2 a = 4 / 3 := by
    have h1 : a 1 = 1 := by simp [a]
    have h2 : a 2 = 2 := by simp [a]
    rw [harmonicMeanPeriod_two (by rw [h1]; norm_num) (by rw [h2]; norm_num), h1, h2]
    norm_num
  refine ⟨a, τ, hhm, ?_, ?_⟩
  · have hinv := tendstoWeaklyL1LocOn_inv_stepConstCeil_of_periodic (by decide : 0 < 2) ha_per
      hτ_pos hτ_lim
    rw [hhm] at hinv
    simpa [show ((4 : ℝ) / 3)⁻¹ = 3 / 4 by norm_num] using hinv
  · simpa [show ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num] using
      tendstoWeaklyL1LocOn_periodicBlockIndicator (by decide : 0 < 2) 1 hτ_pos hτ_lim

/-- Negative witness: without periodicity, the growing step interpolants
`stepConstCeil ((k + 1)⁻¹) (fun n ↦ (n : ℝ))` fail to converge weakly in `L¹([0, 1])` to any
function `f`. -/
theorem not_tendstoWeaklyL1On_stepConstCeil_natCast (f : ℝ → ℝ) :
    ¬ TendstoWeaklyL1On (fun k t ↦ stepConstCeil ((k + 1 : ℝ)⁻¹) (fun n ↦ (n : ℝ)) t) f 0 1 := by
  intro h
  have hlim := h.tendsto_integral_Icc
  have hsum : ∀ k : ℕ, ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 =
      ∑ i ∈ Finset.Icc 1 (k + 1), (i : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]
      push_cast; ring
  have hge : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤
      ∫ t in Icc (0 : ℝ) 1, stepConstCeil ((k + 1 : ℝ)⁻¹) (fun n ↦ (n : ℝ)) t := fun k ↦ by
    have hτ : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    have h1 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)⁻¹ = 1 := by
      push_cast
      field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']
    have heq := integral_Icc_stepConstCeil_eq_sum hτ (fun n ↦ (n : ℝ)) (k + 1)
    rw [h1] at heq
    rw [heq, ← hsum k]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [show ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) = ((k : ℝ) + 2) / 2 by
      field_simp [hpos.ne']]
    linarith
  have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const two_pos
  exact not_tendsto_atTop_of_tendsto_nhds hlim (tendsto_atTop_mono hge htop)

end MeasureTheory
