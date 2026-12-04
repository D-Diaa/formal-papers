module

public import PaperLib.Analysis.Nevanlinna.EntireOrderEquivalence
public import PaperLib.Analysis.Nevanlinna.IteratedOrderAsymptotics
public import PaperLib.Analysis.Nevanlinna.RadialMeasure

import PaperLib.Analysis.Complex.ThreeCircles
import Mathlib.Analysis.Complex.ValueDistribution.Cartan

/-!
# Infinite-Logarithmic-Measure Lower-Order and Lower-Type Level Sets

This module constructs unbounded subsets `S ⊆ Set.Ioi (1 : ℝ)` of infinite radial logarithmic
measure (`¬ MeasureTheory.HasFiniteRadialLogMeasure S`) realizing the `(p, q)`-lower order and
`(p, q)`-lower type as true limits along `Filter.atTop ⊓ Filter.principal S`, together with
strict pointwise iterated-exponential upper bounds on `S` when the invariant is finite.

## Main declarations

* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_of_liminf_eq`: abstract level-set
  realization and strict upper bound for monotone growth quotients with finite `liminf`.
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_entirePQLowerOrder`: level-set
  realization and strict pointwise `Real.iteratedExp` upper bound for the maximum-modulus
  `(p, q)`-lower order of an entire function (`p : ℕ`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_tendsto_entirePQLowerOrder`:
  unconditional level-set convergence to the maximum-modulus `(p, q)`-lower order of an entire
  function (`p : ℕ`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_tendsto_entirePQLowerType`:
  unconditional level-set convergence to the maximum-modulus `(p, q)`-lower type of an entire
  function of positive finite `(p, q)`-lower order (`p : ℕ`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_entirePQLowerType`: level-set
  convergence and strict pointwise `Real.iteratedExp` upper bound for finite maximum-modulus
  `(p, q)`-lower type (`p : ℕ`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_pqLowerOrder`: level-set realization and
  strict pointwise `Real.iteratedExp` upper bound for the Nevanlinna `(p, q)`-lower order of a
  meromorphic function (`1 ≤ p`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_tendsto_pqLowerOrder`: unconditional
  level-set convergence to the Nevanlinna `(p, q)`-lower order of a meromorphic function
  (`1 ≤ p`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_tendsto_pqLowerType`: unconditional
  level-set convergence to the Nevanlinna `(p, q)`-lower type of a meromorphic function of
  positive finite `(p, q)`-lower order (`p : ℕ`, `1 ≤ q`).
* `ValueDistribution.exists_not_hasFiniteRadialLogMeasure_pqLowerType`: level-set convergence and
  strict pointwise `Real.iteratedExp` upper bound for finite Nevanlinna `(p, q)`-lower type
  (`p : ℕ`, `1 ≤ q`).
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Abstract Interval-Sequence Realization and Ratio Asymptotics -/

private lemma exists_not_hasFiniteRadialLogMeasure_tendsto_of_liminf_eq_top
    (g : ℝ → ℝ≥0∞) (hg : liminf g atTop = ⊤) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ HasFiniteRadialLogMeasure S ∧
      Tendsto g (atTop ⊓ 𝓟 S) (𝓝 ⊤) := by
  refine ⟨Set.Ioi (1 : ℝ), Subset.rfl, not_hasFiniteRadialLogMeasure_Ioi_one, ?_⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
  rw [← hg]
  exact liminf_le_liminf_of_le inf_le_left

private lemma tendsto_iteratedLog_div_harmonic {m : ℕ} (hm : 1 ≤ m) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n : ℕ ↦
      iteratedLog m (R n) / iteratedLog m (R n / (1 + 1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hR2 : Tendsto (fun n : ℕ ↦ R n / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using hR.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hR_maj :
      Tendsto (fun n : ℕ ↦ iteratedLog m (R n) / iteratedLog m (R n / 2)) atTop (𝓝 1) := by
    have hcomp := (tendsto_iteratedLog_const_mul_div m hm two_pos).comp hR2
    refine hcomp.congr fun n ↦ ?_
    simp [mul_div_cancel₀]
  have hexp0 : 0 ≤ iteratedExp m 0 := by
    cases m with
    | zero => omega
    | succ k => exact (iteratedExp_pos (by omega) 0).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_maj ?_ ?_
  · filter_upwards [hR2.eventually_gt_atTop (iteratedExp m 0)] with n hn
    have hR2_pos : 0 < R n / 2 := hexp0.trans_lt hn
    have hRn_pos : 0 < R n := by linarith
    have hc1 : 1 ≤ c n := by
      dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hc2 : c n ≤ 2 := by
      dsimp [c]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hR2_le : R n / 2 ≤ R n / c n :=
      div_le_div_of_nonneg_left hRn_pos.le (by positivity) hc2
    have hc_le : R n / c n ≤ R n := div_le_self hRn_pos.le hc1
    have hlog_pos : 0 < iteratedLog m (R n / c n) :=
      iteratedLog_pos_of_iteratedExp_lt le_rfl (hn.trans_le hR2_le)
    have hlog_le : iteratedLog m (R n / c n) ≤ iteratedLog m (R n) :=
      monotoneOn_iteratedLog m (hn.trans_le hR2_le) (hn.trans_le (hR2_le.trans hc_le)) hc_le
    exact (one_le_div hlog_pos).mpr hlog_le
  · filter_upwards [hR2.eventually_gt_atTop (iteratedExp m 0)] with n hn
    have hR2_pos : 0 < R n / 2 := hexp0.trans_lt hn
    have hRn_pos : 0 < R n := by linarith
    have hc1 : 1 ≤ c n := by
      dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hc2 : c n ≤ 2 := by
      dsimp [c]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hR2_le : R n / 2 ≤ R n / c n :=
      div_le_div_of_nonneg_left hRn_pos.le (by positivity) hc2
    have hc_le : R n / c n ≤ R n := div_le_self hRn_pos.le hc1
    have hlog2_pos : 0 < iteratedLog m (R n / 2) := iteratedLog_pos_of_iteratedExp_lt le_rfl hn
    have hlogc_le : iteratedLog m (R n / 2) ≤ iteratedLog m (R n / c n) :=
      monotoneOn_iteratedLog m hn (hn.trans_le hR2_le) hR2_le
    have hlog_nn : 0 ≤ iteratedLog m (R n) :=
      (iteratedLog_pos_of_iteratedExp_lt le_rfl (hn.trans_le (hR2_le.trans hc_le))).le
    exact div_le_div_of_nonneg_left hlog_nn hlog2_pos hlogc_le

private lemma tendsto_iteratedLog_rpow_div_harmonic {q : ℕ} (hq : 1 ≤ q) (ρ : ℝ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (iteratedLog (q - 1) (R n)) ^ ρ /
        (iteratedLog (q - 1) (R n / (1 + 1 / ((n : ℝ) + 1)))) ^ ρ) atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun _ ↦ by dsimp [c]; positivity
  by_cases hq1 : q = 1
  · subst hq1
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnat
      simpa [c] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have hrpow_lim : Tendsto (fun n : ℕ ↦ (c n) ^ ρ) atTop (𝓝 1) := by
      have ht := hc_lim.rpow (tendsto_const_nhds (x := ρ)) (Or.inl one_ne_zero)
      simpa [Real.one_rpow] using ht
    refine hrpow_lim.congr' ?_
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    have hdc_pos : 0 < R n / c n := div_pos hn (hc_pos n)
    simp only [Nat.sub_self, iteratedLog_zero]
    rw [← Real.div_rpow hn.le hdc_pos.le ρ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn.ne']
  · have hq2 : 1 ≤ q - 1 := by omega
    have hbase := tendsto_iteratedLog_div_harmonic hq2 hR
    have hrpow_lim :
        Tendsto (fun n : ℕ ↦ (iteratedLog (q - 1) (R n) /
          iteratedLog (q - 1) (R n / c n)) ^ ρ) atTop (𝓝 1) := by
      have ht := hbase.rpow (tendsto_const_nhds (x := ρ)) (Or.inl one_ne_zero)
      simpa [c, Real.one_rpow] using ht
    refine hrpow_lim.congr' ?_
    have hR2 : Tendsto (fun n : ℕ ↦ R n / 2) atTop atTop := by
      simpa [div_eq_mul_inv] using hR.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    filter_upwards [hR2.eventually_gt_atTop (iteratedExp (q - 1) 0)] with n hn
    have hR2_pos : 0 < R n / 2 := (iteratedExp_pos (by omega) 0).trans hn
    have hRn_pos : 0 < R n := by linarith
    have hc1 : 1 ≤ c n := by
      dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hc2 : c n ≤ 2 := by
      dsimp [c]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hR2_le : R n / 2 ≤ R n / c n :=
      div_le_div_of_nonneg_left hRn_pos.le (hc_pos n) hc2
    have hc_le : R n / c n ≤ R n := div_le_self hRn_pos.le hc1
    have hlogc_pos : 0 < iteratedLog (q - 1) (R n / c n) :=
      iteratedLog_pos_of_iteratedExp_lt le_rfl (hn.trans_le hR2_le)
    have hlogR_pos : 0 < iteratedLog (q - 1) (R n) :=
      iteratedLog_pos_of_iteratedExp_lt le_rfl (hn.trans_le (hR2_le.trans hc_le))
    rw [Real.div_rpow hlogR_pos.le hlogc_pos.le ρ]

/-- Abstract level-set realization for a monotone growth quotient `iteratedPosLog k (u r) / v r`
with finite `liminf` equal to `μ` as `r → ∞`: assuming `v` has harmonic-step ratio tending to `1`
along rapidly growing sequences, for any `δ > 0` there exists `S ⊆ (B, ∞)` of infinite radial
logarithmic measure along which the quotient converges to `μ` and satisfies the strict bound
`iteratedPosLog k (u r) / v r < μ.toReal + δ` on `S`. -/
theorem exists_not_hasFiniteRadialLogMeasure_of_liminf_eq
    {u v : ℝ → ℝ} {k : ℕ} {B : ℝ} {μ : ℝ≥0∞} (hμ : μ < ⊤)
    (hu_mono : MonotoneOn u (Ici B)) (hu_nn : ∀ r ∈ Ici B, 0 ≤ u r)
    (hv_mono : MonotoneOn v (Ici B)) (hv_pos : ∀ r ∈ Ici B, 0 < v r)
    (hlim : liminf (fun r ↦ ENNReal.ofReal (iteratedPosLog k (u r) / v r)) atTop = μ)
    (hv_ratio : ∀ R : ℕ → ℝ, max 4 (2 * B) ≤ R 0 → (∀ n, 2 * R n < R (n + 1)) →
      Tendsto (fun n ↦ v (R n) / v (R n / (1 + 1 / ((n : ℝ) + 1)))) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S ⊆ Set.Ioi B,
      ¬ HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r ↦ ENNReal.ofReal (iteratedPosLog k (u r) / v r)) (atTop ⊓ 𝓟 S) (𝓝 μ) ∧
      ∀ r ∈ S, iteratedPosLog k (u r) / v r < μ.toReal + δ := by
  let F : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (iteratedPosLog k (u r) / v r)
  let μ₀ : ℝ := μ.toReal
  have hμ_eq : ENNReal.ofReal μ₀ = μ := ENNReal.ofReal_toReal hμ.ne
  have hstep : ∀ (n : ℕ) (M : ℝ), ∃ r ≥ M, F r < ENNReal.ofReal (μ₀ + 1 / ((n : ℝ) + 1)) := by
    intro n M
    have hpos : 0 < μ₀ + 1 / ((n : ℝ) + 1) := by positivity
    have hlt : liminf F atTop < ENNReal.ofReal (μ₀ + 1 / ((n : ℝ) + 1)) := by
      rw [show liminf F atTop = μ from hlim, ← hμ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    exact Filter.frequently_atTop.mp hfreq M
  let next : ℕ → ℝ → ℝ := fun n M ↦ (hstep n M).choose
  have hnext_ge : ∀ n M, M ≤ next n M := fun n M ↦ (hstep n M).choose_spec.1
  have hnext_lt : ∀ n M, F (next n M) < ENNReal.ofReal (μ₀ + 1 / ((n : ℝ) + 1)) :=
    fun n M ↦ (hstep n M).choose_spec.2
  let R : ℕ → ℝ :=
    Nat.rec (next 0 (max 4 (2 * B))) (fun n prev ↦ next (n + 1) (2 * prev + 1))
  have hR0 : max 4 (2 * B) ≤ R 0 := hnext_ge 0 (max 4 (2 * B))
  have hR_step : ∀ n, 2 * R n < R (n + 1) := fun n ↦
    lt_of_lt_of_le (by linarith) (hnext_ge (n + 1) (2 * R n + 1))
  have hR_val : ∀ n, F (R n) < ENNReal.ofReal (μ₀ + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    cases n with
    | zero => exact hnext_lt 0 (max 4 (2 * B))
    | succ n => exact hnext_lt (n + 1) (2 * R n + 1)
  have hR_lower : ∀ n : ℕ, 4 * ((n : ℝ) + 1) ≤ R n := by
    intro n
    induction n with
    | zero =>
      push_cast
      linarith [le_max_left 4 (2 * B), hR0]
    | succ n ih =>
      push_cast
      have hstep' := hR_step n
      linarith
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
    linarith [hR_lower n, show (0 : ℝ) < 4 * ((n : ℝ) + 1) by positivity]
  have hR_strictMono : StrictMono R :=
    strictMono_nat_of_lt_succ fun n ↦ by linarith [hR_pos n, hR_step n]
  have hR_ge : ∀ n : ℕ, max 4 (2 * B) ≤ R n := fun n ↦
    hR0.trans (hR_strictMono.monotone (Nat.zero_le n))
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  let r₀ : ℕ → ℝ := fun n ↦ R n / c n
  have hc_pos : ∀ n : ℕ, 0 < c n := fun _ ↦ by dsimp [c]; positivity
  have hc_ge1 : ∀ n : ℕ, 1 ≤ c n := fun n ↦ by
    dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hc_le2 : ∀ n : ℕ, c n ≤ 2 := fun n ↦ by
    dsimp [c]
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hr₀_ge_half : ∀ n : ℕ, R n / 2 ≤ r₀ n := fun n ↦
    div_le_div_of_nonneg_left (hR_pos n).le (hc_pos n) (hc_le2 n)
  have hr₀_ge_lin : ∀ n : ℕ, 2 * ((n : ℝ) + 1) ≤ r₀ n := fun n ↦ by
    linarith [hR_lower n, hr₀_ge_half n]
  have hr₀_ge1 : ∀ n : ℕ, 1 ≤ r₀ n := fun n ↦ by
    linarith [hr₀_ge_lin n, Nat.cast_nonneg (α := ℝ) n]
  have hr₀_geB : ∀ n : ℕ, B ≤ r₀ n := fun n ↦ by
    have h2B : 2 * B ≤ R n := (le_max_right 4 (2 * B)).trans (hR_ge n)
    linarith [hr₀_ge_half n]
  have hr₀_le_R : ∀ n : ℕ, r₀ n ≤ R n := fun n ↦
    div_le_self (hR_pos n).le (hc_ge1 n)
  have hR_lt_r₀_succ : ∀ n : ℕ, R n < r₀ (n + 1) := fun n ↦ by
    have h1 := hR_step n
    have h2 := hr₀_ge_half (n + 1)
    linarith
  have hSall_inf : ¬ HasFiniteRadialLogMeasure (⋃ n, Set.Icc (r₀ n) (R n)) :=
    not_hasFiniteRadialLogMeasure_iUnion_Icc_div_harmonic hr₀_ge1 hR_lt_r₀_succ
  let b : ℕ → ℝ := fun n ↦ (μ₀ + 1 / ((n : ℝ) + 1)) * (v (R n) / v (r₀ n))
  have hr_bound : ∀ n, ∀ r ∈ Set.Icc (r₀ n) (R n),
      iteratedPosLog k (u r) / v r < b n := by
    intro n r hr
    have hr_memB : r ∈ Ici B := (hr₀_geB n).trans hr.1
    have hr₀_memB : r₀ n ∈ Ici B := hr₀_geB n
    have hRn_memB : R n ∈ Ici B := (hr₀_geB n).trans (hr₀_le_R n)
    have hu_r_nn : 0 ≤ u r := hu_nn r hr_memB
    have hposlog_nn : 0 ≤ iteratedPosLog k (u r) := by
      cases k with
      | zero => simpa using hu_r_nn
      | succ m => exact iteratedPosLog_nonneg (by omega) _
    have hposlog_le : iteratedPosLog k (u r) ≤ iteratedPosLog k (u (R n)) :=
      iteratedPosLog_le_iteratedPosLog hu_r_nn (hu_mono hr_memB hRn_memB hr.2)
    have hvr₀_pos : 0 < v (r₀ n) := hv_pos (r₀ n) hr₀_memB
    have hvRn_pos : 0 < v (R n) := hv_pos (R n) hRn_memB
    have hdiv1 : iteratedPosLog k (u r) / v r ≤ iteratedPosLog k (u (R n)) / v (r₀ n) :=
      div_le_div₀ (hposlog_nn.trans hposlog_le) hposlog_le hvr₀_pos
        (hv_mono hr₀_memB hr_memB hr.1)
    have hdiv_eq : iteratedPosLog k (u (R n)) / v (r₀ n) =
        (iteratedPosLog k (u (R n)) / v (R n)) * (v (R n) / v (r₀ n)) := by
      field_simp [hvRn_pos.ne', hvr₀_pos.ne']
    have hFRn_lt : iteratedPosLog k (u (R n)) / v (R n) < μ₀ + 1 / ((n : ℝ) + 1) := by
      by_contra! hle
      exact (ENNReal.ofReal_le_ofReal hle).not_gt (hR_val n)
    have hratio_pos : 0 < v (R n) / v (r₀ n) := div_pos hvRn_pos hvr₀_pos
    exact hdiv1.trans_lt (hdiv_eq ▸ mul_lt_mul_of_pos_right hFRn_lt hratio_pos)
  have hb_tendsto : Tendsto b atTop (𝓝 μ₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ μ₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 μ₀) := by
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnat
      simpa using (tendsto_const_nhds (x := μ₀)).add hinv
    have h2 : Tendsto (fun n ↦ v (R n) / v (r₀ n)) atTop (𝓝 1) := hv_ratio R hR0 hR_step
    simpa [b] using h1.mul h2
  have hb_enn_tendsto : Tendsto (fun n ↦ ENNReal.ofReal (b n)) atTop (𝓝 μ) := by
    rw [← hμ_eq]
    exact ENNReal.tendsto_ofReal hb_tendsto
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hb_tendsto.eventually (Iio_mem_nhds (by linarith : μ₀ < μ₀ + δ)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / 2)
  let n₁ : ℕ := max N₀ N₁
  let S : Set ℝ := ⋃ m : ℕ, Set.Icc (r₀ (n₁ + m)) (R (n₁ + m))
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases mem_iUnion.mp hr with ⟨m, hm⟩
    have hN₁' : B < 2 * ((N₁ : ℝ) + 1) := by linarith
    have hn₁m : (N₁ : ℝ) ≤ ((n₁ + m : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right N₀ N₁).trans (Nat.le_add_right n₁ m)
    exact hN₁'.trans_le (by linarith [hr₀_ge_lin (n₁ + m), hm.1])
  · intro hS
    have hsub : (⋃ n, Set.Icc (r₀ n) (R n)) ⊆ Set.Iic (R n₁) ∪ S := by
      intro r hr
      rcases mem_iUnion.mp hr with ⟨n, hn⟩
      rcases le_or_gt n n₁ with hle | hlt
      · exact Or.inl (hn.2.trans (hR_strictMono.monotone hle))
      · refine Or.inr (mem_iUnion.mpr ⟨n - n₁, ?_⟩)
        rw [Nat.add_sub_cancel' hlt.le]
        exact hn
    exact hSall_inf (((hasFiniteRadialLogMeasure_Iic (R n₁)).union hS).mono hsub)
  · refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · rw [show μ = liminf F atTop from hlim.symm]
      exact liminf_le_liminf_of_le inf_le_left
    · by_contra! hgt
      obtain ⟨a, ha₁, ha₂⟩ := exists_between hgt
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hb_enn_tendsto.eventually (Iio_mem_nhds ha₁))
      have hev : ∀ᶠ r in atTop ⊓ 𝓟 S, F r ≤ a := by
        rw [Filter.eventually_inf_principal]
        filter_upwards [eventually_gt_atTop (R (n₁ + N₂))] with r hr_gt hrS
        rcases mem_iUnion.mp hrS with ⟨m, hm⟩
        have hlt_R : R (n₁ + N₂) < R (n₁ + m) := hr_gt.trans_le hm.2
        have hlt_idx : n₁ + N₂ < n₁ + m := hR_strictMono.lt_iff_lt.mp hlt_R
        have hm_ge : N₂ ≤ n₁ + m := by omega
        exact (ENNReal.ofReal_le_ofReal (hr_bound (n₁ + m) r hm).le).trans
          (hN₂ (n₁ + m) hm_ge).le
      exact (limsup_le_of_le (by isBoundedDefault) hev).not_gt ha₂
  · intro r hr
    rcases mem_iUnion.mp hr with ⟨m, hm⟩
    have hm_ge : N₀ ≤ n₁ + m := (le_max_left N₀ N₁).trans (Nat.le_add_right n₁ m)
    exact (hr_bound (n₁ + m) r hm).trans (hN₀ (n₁ + m) hm_ge)

private lemma tendsto_of_nat_rec_atTop {B : ℝ} {R : ℕ → ℝ} (hR0 : max 4 (2 * B) ≤ R 0)
    (hR_step : ∀ n, 2 * R n < R (n + 1)) : Tendsto R atTop atTop := by
  have hlower : ∀ n : ℕ, 4 * ((n : ℝ) + 1) ≤ R n := by
    intro n
    induction n with
    | zero =>
      push_cast
      linarith [le_max_left 4 (2 * B), hR0]
    | succ n ih =>
      push_cast
      have hstep := hR_step n
      linarith
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (M / 4)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [hlower n]

private lemma exists_not_hasFiniteRadialLogMeasure_lowerOrder_aux
    {u : ℝ → ℝ} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hu_mono : MonotoneOn u (Ici (max 1 (iteratedExp q 1))))
    (hu_nn : ∀ r ∈ Ici (max 1 (iteratedExp q 1)), 0 ≤ u r)
    {μ : ℝ≥0∞} (hμ : μ < ⊤)
    (hlim : liminf (fun r ↦ ENNReal.ofReal (iteratedPosLog k (u r) / iteratedLog q r)) atTop = μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog k (u r) / iteratedLog q r))
        (atTop ⊓ 𝓟 S) (𝓝 μ) ∧
      ∀ r ∈ S, u r < iteratedExp (k - 1) ((iteratedLog (q - 1) r) ^ (μ.toReal + ε)) := by
  let B : ℝ := max 1 (iteratedExp q 1)
  have hB : 1 ≤ B := le_max_left 1 _
  have hv_mono : MonotoneOn (iteratedLog q) (Ici B) :=
    (monotoneOn_iteratedLog q).mono fun r hr ↦
      (iteratedExp_zero_lt_one q).trans_le ((le_max_right 1 _).trans hr)
  have hv_pos : ∀ r ∈ Ici B, 0 < iteratedLog q r := fun r hr ↦
    iteratedLog_pos le_rfl ((le_max_right 1 _).trans hr)
  have hv_ratio : ∀ R : ℕ → ℝ, max 4 (2 * B) ≤ R 0 → (∀ n, 2 * R n < R (n + 1)) →
      Tendsto (fun n ↦ iteratedLog q (R n) /
        iteratedLog q (R n / (1 + 1 / ((n : ℝ) + 1)))) atTop (𝓝 1) :=
    fun R hR0 hR_step ↦ tendsto_iteratedLog_div_harmonic hq (tendsto_of_nat_rec_atTop hR0 hR_step)
  obtain ⟨S, hSB, hSinf, hStend, hSbd⟩ :=
    exists_not_hasFiniteRadialLogMeasure_of_liminf_eq hμ hu_mono hu_nn hv_mono hv_pos
      hlim hv_ratio hε
  refine ⟨S, hSB.trans (Ioi_subset_Ioi hB), hSinf, hStend, fun r hrS ↦ ?_⟩
  have hrB : B < r := hSB hrS
  have hr_exp1 : iteratedExp q 1 < r := (le_max_right 1 _).trans_lt hrB
  have hr_exp0 : iteratedExp (q - 1) 0 < r :=
    ((iteratedExp_zero_lt_one (q - 1)).trans_le (iteratedExp_le_of_le (Nat.sub_le q 1) 1)).trans
      hr_exp1
  have hqr_pos : 0 < iteratedLog q r := hv_pos r hrB.le
  have hr_mul : iteratedPosLog k (u r) < (μ.toReal + ε) * iteratedLog q r :=
    (div_lt_iff₀ hqr_pos).mp (hSbd r hrS)
  have hrhs_pos : 0 < (μ.toReal + ε) * iteratedLog q r :=
    mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) hqr_pos
  have hlt_exp : u r < iteratedExp k ((μ.toReal + ε) * iteratedLog q r) :=
    (iteratedPosLog_lt_iff_lt_iteratedExp (hu_nn r hrB.le) (Or.inr hrhs_pos)).mp hr_mul
  rwa [iteratedExp_mul_iteratedLog_eq hk hq (μ.toReal + ε) hr_exp0] at hlt_exp

private lemma exists_not_hasFiniteRadialLogMeasure_lowerType_aux
    {u : ℝ → ℝ} {k q : ℕ} (hq : 1 ≤ q)
    (hu_mono : MonotoneOn u (Ici (max 1 (iteratedExp q 1))))
    (hu_nn : ∀ r ∈ Ici (max 1 (iteratedExp q 1)), 0 ≤ u r)
    {ord μ : ℝ≥0∞} (hord_pos : 0 < ord) (hord_fin : ord < ⊤) (hμ : μ < ⊤)
    (hlim : liminf (fun r ↦ ENNReal.ofReal
      (iteratedPosLog k (u r) / (iteratedLog (q - 1) r) ^ ord.toReal)) atTop = μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (iteratedPosLog k (u r) / (iteratedLog (q - 1) r) ^ ord.toReal))
        (atTop ⊓ 𝓟 S) (𝓝 μ) ∧
      ∀ r ∈ S, u r < iteratedExp k ((μ.toReal + ε) * (iteratedLog (q - 1) r) ^ ord.toReal) := by
  let ord₀ : ℝ := ord.toReal
  have hord₀ : 0 < ord₀ := ENNReal.toReal_pos hord_pos.ne' hord_fin.ne
  let B : ℝ := max 1 (iteratedExp q 1)
  have hB : 1 ≤ B := le_max_left 1 _
  have hv_mono : MonotoneOn (fun r ↦ (iteratedLog (q - 1) r) ^ ord₀) (Ici B) := by
    intro r₁ hr₁ r₂ _ hr₁₂
    have hr₁_exp : iteratedExp (q - 1) 0 < r₁ :=
      ((iteratedExp_zero_lt_one (q - 1)).trans_le
        (iteratedExp_le_of_le (Nat.sub_le q 1) 1)).trans_le ((le_max_right 1 _).trans hr₁)
    have hr₂_exp : iteratedExp (q - 1) 0 < r₂ := hr₁_exp.trans_le hr₁₂
    have hlog_nn : 0 ≤ iteratedLog (q - 1) r₁ :=
      (iteratedLog_pos (Nat.sub_le q 1) ((le_max_right 1 _).trans hr₁)).le
    exact Real.rpow_le_rpow hlog_nn
      (monotoneOn_iteratedLog (q - 1) hr₁_exp hr₂_exp hr₁₂) hord₀.le
  have hv_pos : ∀ r ∈ Ici B, 0 < (iteratedLog (q - 1) r) ^ ord₀ := fun r hr ↦
    Real.rpow_pos_of_pos (iteratedLog_pos (Nat.sub_le q 1) ((le_max_right 1 _).trans hr)) ord₀
  have hv_ratio : ∀ R : ℕ → ℝ, max 4 (2 * B) ≤ R 0 → (∀ n, 2 * R n < R (n + 1)) →
      Tendsto (fun n ↦ (iteratedLog (q - 1) (R n)) ^ ord₀ /
        (iteratedLog (q - 1) (R n / (1 + 1 / ((n : ℝ) + 1)))) ^ ord₀) atTop (𝓝 1) :=
    fun R hR0 hR_step ↦
      tendsto_iteratedLog_rpow_div_harmonic hq ord₀ (tendsto_of_nat_rec_atTop hR0 hR_step)
  obtain ⟨S, hSB, hSinf, hStend, hSbd⟩ :=
    exists_not_hasFiniteRadialLogMeasure_of_liminf_eq hμ hu_mono hu_nn hv_mono hv_pos
      hlim hv_ratio hε
  refine ⟨S, hSB.trans (Ioi_subset_Ioi hB), hSinf, hStend, fun r hrS ↦ ?_⟩
  have hrB : B < r := hSB hrS
  have hden_pos : 0 < (iteratedLog (q - 1) r) ^ ord₀ := hv_pos r hrB.le
  have hr_mul : iteratedPosLog k (u r) < (μ.toReal + ε) * (iteratedLog (q - 1) r) ^ ord₀ :=
    (div_lt_iff₀ hden_pos).mp (hSbd r hrS)
  have hrhs_pos : 0 < (μ.toReal + ε) * (iteratedLog (q - 1) r) ^ ord₀ :=
    mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) hden_pos
  exact (iteratedPosLog_lt_iff_lt_iteratedExp (hu_nn r hrB.le) (Or.inr hrhs_pos)).mp hr_mul

private lemma circleMaxNorm_monotoneOn_Ici {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ}
    (hB : 1 ≤ B) :
    MonotoneOn (fun r ↦ Complex.circleMaxNorm f 0 r) (Ici B) := fun _ hr₁ _ _ hr₁₂ ↦
  Complex.circleMaxNorm_mono (zero_le_one.trans (hB.trans hr₁)) hr₁₂
    hf.continuous.continuousOn hf.differentiableOn

private lemma circleMaxNorm_nonneg_on_Ici {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ}
    (hB : 1 ≤ B) :
    ∀ r ∈ Ici B, 0 ≤ Complex.circleMaxNorm f 0 r := fun _ hr ↦
  Complex.circleMaxNorm_nonneg (zero_le_one.trans (hB.trans hr)) hf.continuous.continuousOn

/-! ### Level Sets for Entire Maximum-Modulus Lower Order and Lower Type -/

/-- For an entire function `f : ℂ → ℂ` of finite `(p, q)`-lower order (`1 ≤ q`) and any `ε > 0`,
there exists a subset `S ⊆ (1, ∞)` of infinite radial logarithmic measure along which the
maximum-modulus quotient converges to `entirePQLowerOrder p q f` and `circleMaxNorm f 0 r <
iteratedExp p ((iteratedLog (q - 1) r) ^ ((entirePQLowerOrder p q f).toReal + ε))` holds for
every `r ∈ S`. -/
theorem exists_not_hasFiniteRadialLogMeasure_entirePQLowerOrder
    {p q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfin : entirePQLowerOrder p q f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) / Real.iteratedLog q r))
        (atTop ⊓ 𝓟 S) (𝓝 (entirePQLowerOrder p q f)) ∧
      ∀ r ∈ S, Complex.circleMaxNorm f 0 r <
        Real.iteratedExp p ((Real.iteratedLog (q - 1) r) ^
          ((entirePQLowerOrder p q f).toReal + ε)) :=
  exists_not_hasFiniteRadialLogMeasure_lowerOrder_aux (Nat.le_add_left 1 p) hq
    (circleMaxNorm_monotoneOn_Ici hf (le_max_left 1 _))
    (circleMaxNorm_nonneg_on_Ici hf (le_max_left 1 _))
    hfin (entirePQLowerOrder_def p q f).symm hε

/-- Unconditional level-set convergence for the maximum-modulus `(p, q)`-lower order of an entire
function `f : ℂ → ℂ` with `1 ≤ q` (allowing `entirePQLowerOrder p q f = ⊤`). -/
theorem exists_not_hasFiniteRadialLogMeasure_tendsto_entirePQLowerOrder
    {p q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) / Real.iteratedLog q r))
        (atTop ⊓ 𝓟 S) (𝓝 (entirePQLowerOrder p q f)) := by
  by_cases hμ : entirePQLowerOrder p q f = ⊤
  · rw [hμ]
    refine exists_not_hasFiniteRadialLogMeasure_tendsto_of_liminf_eq_top _ ?_
    rw [← entirePQLowerOrder_def p q f, hμ]
  · obtain ⟨S, hS1, hSinf, hStend, _⟩ :=
      exists_not_hasFiniteRadialLogMeasure_entirePQLowerOrder hq hf
        (lt_top_iff_ne_top.mpr hμ) zero_lt_one
    exact ⟨S, hS1, hSinf, hStend⟩

/-- For an entire function `f : ℂ → ℂ` with `1 ≤ q` and finite positive `(p, q)`-lower order
`0 < entirePQLowerOrder p q f < ⊤` and finite `(p, q)`-lower type, given any `ε > 0`, there exists
a subset `S ⊆ (1, ∞)` of infinite radial logarithmic measure along which the type quotient
converges to `entirePQLowerType p q f` and `circleMaxNorm f 0 r < iteratedExp p
(((entirePQLowerType p q f).toReal + ε) * (iteratedLog (q - 1) r) ^
(entirePQLowerOrder p q f).toReal)` holds for every `r ∈ S`. -/
theorem exists_not_hasFiniteRadialLogMeasure_entirePQLowerType
    {p q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < entirePQLowerOrder p q f) (hfin : entirePQLowerOrder p q f < ⊤)
    (hτfin : entirePQLowerType p q f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
          (Real.iteratedLog (q - 1) r) ^ (entirePQLowerOrder p q f).toReal))
        (atTop ⊓ 𝓟 S) (𝓝 (entirePQLowerType p q f)) ∧
      ∀ r ∈ S, Complex.circleMaxNorm f 0 r <
        Real.iteratedExp p (((entirePQLowerType p q f).toReal + ε) *
          (Real.iteratedLog (q - 1) r) ^ (entirePQLowerOrder p q f).toReal) :=
  exists_not_hasFiniteRadialLogMeasure_lowerType_aux hq
    (circleMaxNorm_monotoneOn_Ici hf (le_max_left 1 _))
    (circleMaxNorm_nonneg_on_Ici hf (le_max_left 1 _))
    hpos hfin hτfin (entirePQLowerType_def p q f).symm hε

/-- Unconditional level-set convergence for the maximum-modulus `(p, q)`-lower type of an entire
function `f : ℂ → ℂ` with `1 ≤ q` and `0 < entirePQLowerOrder p q f < ⊤` (allowing
`entirePQLowerType p q f = ⊤`). -/
theorem exists_not_hasFiniteRadialLogMeasure_tendsto_entirePQLowerType
    {p q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < entirePQLowerOrder p q f) (hfin : entirePQLowerOrder p q f < ⊤) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
          (Real.iteratedLog (q - 1) r) ^ (entirePQLowerOrder p q f).toReal))
        (atTop ⊓ 𝓟 S) (𝓝 (entirePQLowerType p q f)) := by
  by_cases hτ : entirePQLowerType p q f = ⊤
  · rw [hτ]
    refine exists_not_hasFiniteRadialLogMeasure_tendsto_of_liminf_eq_top _ ?_
    rw [← entirePQLowerType_def p q f, hτ]
  · obtain ⟨S, hS1, hSinf, hStend, _⟩ :=
      exists_not_hasFiniteRadialLogMeasure_entirePQLowerType hq hf hpos hfin
        (lt_top_iff_ne_top.mpr hτ) zero_lt_one
    exact ⟨S, hS1, hSinf, hStend⟩

/-! ### Level Sets for Nevanlinna Characteristic Lower Order and Lower Type -/

/-- For a meromorphic function `f : ℂ → ℂ` of finite `(p, q)`-lower order (`1 ≤ p`, `1 ≤ q`) and
any `ε > 0`, there exists a subset `S ⊆ (1, ∞)` of infinite radial logarithmic measure along
which the Nevanlinna quotient converges to `pqLowerOrder p q f` and `characteristic f ⊤ r <
iteratedExp (p - 1) ((iteratedLog (q - 1) r) ^ ((pqLowerOrder p q f).toReal + ε))` holds for
every `r ∈ S`. -/
theorem exists_not_hasFiniteRadialLogMeasure_pqLowerOrder
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : pqLowerOrder p q f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog p (characteristic f ⊤ r) / Real.iteratedLog q r))
        (atTop ⊓ 𝓟 S) (𝓝 (pqLowerOrder p q f)) ∧
      ∀ r ∈ S, characteristic f ⊤ r <
        Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^
          ((pqLowerOrder p q f).toReal + ε)) :=
  exists_not_hasFiniteRadialLogMeasure_lowerOrder_aux hp hq
    ((characteristic_monotoneOn hf).mono fun _ hr ↦
      zero_lt_one.trans_le ((le_max_left 1 _).trans hr))
    (fun _ hr ↦ characteristic_nonneg ((le_max_left 1 _).trans hr))
    hfin (pqLowerOrder_def p q f).symm hε

/-- Unconditional level-set convergence for the Nevanlinna `(p, q)`-lower order of a meromorphic
function `f : ℂ → ℂ` with `1 ≤ p` and `1 ≤ q` (allowing `pqLowerOrder p q f = ⊤`). -/
theorem exists_not_hasFiniteRadialLogMeasure_tendsto_pqLowerOrder
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog p (characteristic f ⊤ r) / Real.iteratedLog q r))
        (atTop ⊓ 𝓟 S) (𝓝 (pqLowerOrder p q f)) := by
  by_cases hμ : pqLowerOrder p q f = ⊤
  · rw [hμ]
    refine exists_not_hasFiniteRadialLogMeasure_tendsto_of_liminf_eq_top _ ?_
    rw [← pqLowerOrder_def p q f, hμ]
  · obtain ⟨S, hS1, hSinf, hStend, _⟩ :=
      exists_not_hasFiniteRadialLogMeasure_pqLowerOrder hp hq hf
        (lt_top_iff_ne_top.mpr hμ) zero_lt_one
    exact ⟨S, hS1, hSinf, hStend⟩

/-- For a meromorphic function `f : ℂ → ℂ` with `1 ≤ q`, finite positive `(p, q)`-lower order
`0 < pqLowerOrder p q f < ⊤`, and finite `(p, q)`-lower type, given any `ε > 0`, there exists a
subset `S ⊆ (1, ∞)` of infinite radial logarithmic measure along which the Nevanlinna type
quotient converges to `pqLowerType p q f` and `characteristic f ⊤ r < iteratedExp (p - 1)
(((pqLowerType p q f).toReal + ε) * (iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal)` holds
for every `r ∈ S`. -/
theorem exists_not_hasFiniteRadialLogMeasure_pqLowerType
    {p q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hpos : 0 < pqLowerOrder p q f) (hfin : pqLowerOrder p q f < ⊤)
    (hτfin : pqLowerType p q f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog (p - 1) (characteristic f ⊤ r) /
          (Real.iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal))
        (atTop ⊓ 𝓟 S) (𝓝 (pqLowerType p q f)) ∧
      ∀ r ∈ S, characteristic f ⊤ r <
        Real.iteratedExp (p - 1) (((pqLowerType p q f).toReal + ε) *
          (Real.iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal) :=
  exists_not_hasFiniteRadialLogMeasure_lowerType_aux hq
    ((characteristic_monotoneOn hf).mono fun _ hr ↦
      zero_lt_one.trans_le ((le_max_left 1 _).trans hr))
    (fun _ hr ↦ characteristic_nonneg ((le_max_left 1 _).trans hr))
    hpos hfin hτfin (pqLowerType_def p q f).symm hε

/-- Unconditional level-set convergence for the Nevanlinna `(p, q)`-lower type of a meromorphic
function `f : ℂ → ℂ` with `1 ≤ q` and `0 < pqLowerOrder p q f < ⊤` (allowing
`pqLowerType p q f = ⊤`). -/
theorem exists_not_hasFiniteRadialLogMeasure_tendsto_pqLowerType
    {p q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hpos : 0 < pqLowerOrder p q f) (hfin : pqLowerOrder p q f < ⊤) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      ¬ MeasureTheory.HasFiniteRadialLogMeasure S ∧
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (Real.iteratedPosLog (p - 1) (characteristic f ⊤ r) /
          (Real.iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal))
        (atTop ⊓ 𝓟 S) (𝓝 (pqLowerType p q f)) := by
  by_cases hτ : pqLowerType p q f = ⊤
  · rw [hτ]
    refine exists_not_hasFiniteRadialLogMeasure_tendsto_of_liminf_eq_top _ ?_
    rw [← pqLowerType_def p q f, hτ]
  · obtain ⟨S, hS1, hSinf, hStend, _⟩ :=
      exists_not_hasFiniteRadialLogMeasure_pqLowerType hq hf hpos hfin
        (lt_top_iff_ne_top.mpr hτ) zero_lt_one
    exact ⟨S, hS1, hSinf, hStend⟩

end ValueDistribution
