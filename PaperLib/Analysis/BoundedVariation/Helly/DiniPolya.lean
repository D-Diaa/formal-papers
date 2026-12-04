module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TypeStar

/-!
# Dini–Pólya Uniform Convergence on Compact Intervals and on `ℝ`

This module develops compact-interval and whole-line Dini–Pólya uniform convergence theorems for
monotone and antitone real-valued functions along arbitrary filters, together with sharpness
counterexamples showing that neither continuity of the limit on compact intervals nor convergence
of the spatial limits at `±∞` on `ℝ` can be omitted.

## Main declarations

- `Filter.tendstoUniformlyOn_Icc_of_monotoneOn`, `Filter.tendstoUniformlyOn_Icc_of_antitoneOn`,
  `MonotoneOn.tendstoUniformlyOn_Icc`, `AntitoneOn.tendstoUniformlyOn_Icc`: compact-interval
  Dini–Pólya uniform convergence.
- `Filter.tendstoUniformly_of_monotone`, `Filter.tendstoUniformly_of_antitone`,
  `Monotone.tendstoUniformly`, `Antitone.tendstoUniformly`,
  `Monotone.tendstoUniformly_of_mapsTo_Icc`, `Antitone.tendstoUniformly_of_mapsTo_Icc`: whole-line
  Dini–Pólya uniform convergence.
- `Filter.monotoneOn_pow_succ_Icc_zero_one`, `Filter.continuousOn_pow_succ_Icc_zero_one`,
  `Filter.tendsto_pow_succ_Icc_zero_one`, `Filter.not_tendstoUniformlyOn_pow_succ_Icc_zero_one`:
  sharpness witness for continuity of the limit on `Set.Icc (0 : ℝ) 1`.
- `Filter.monotone_max_min_sub_nat`, `Filter.continuous_max_min_sub_nat`,
  `Filter.tendsto_max_min_sub_nat_pointwise`, `Filter.tendsto_max_min_sub_nat_atBot`,
  `Filter.tendsto_max_min_sub_nat_atTop`, `Filter.not_tendstoUniformly_max_min_sub_nat`: sharpness
  witness for convergence of the spatial asymptotic limits on `ℝ`.
-/

public section

open Set Filter
open scoped Topology

/-! ### Dini–Pólya Uniform Convergence on Compact Intervals and on `ℝ` -/

section DiniPolya

private lemma exists_grid_bound_of_monotoneOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_mono : MonotoneOn f (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (t : ℕ → ℝ), (∀ j ≤ N, t j ∈ Icc a b) ∧
      ∀ F : ℝ → ℝ, MonotoneOn F (Icc a b) → (∀ j ≤ N, |F (t j) - f (t j)| < η) →
        ∀ x ∈ Icc a b, |F x - f x| < 2 * η := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) η hη
  let N : ℕ := ⌈(b - a) / δ⌉₊ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos, mul_comm δ]
    exact (div_lt_iff₀ hδ_pos).mp
      ((Nat.le_ceil ((b - a) / δ)).trans_lt (by dsimp [N]; push_cast; linarith))
  let t : ℕ → ℝ := fun j ↦ a + (b - a) * (j : ℝ) / (N : ℝ)
  have ht_mem : ∀ j ≤ N, t j ∈ Icc a b := fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    have hdiv_nonneg : 0 ≤ (b - a) * (j : ℝ) / (N : ℝ) := by positivity
    have hdiv_le : (b - a) * (j : ℝ) / (N : ℝ) ≤ b - a :=
      (div_le_iff₀ hN_pos).mpr (by nlinarith)
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  refine ⟨N, t, ht_mem, fun F hF_mono hgrid x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · have htN : t N = b := by dsimp [t]; rw [mul_div_cancel_right₀ (b - a) hN_pos.ne']; ring
    have hbound := hgrid N le_rfl
    rw [htN, ← hx_eq] at hbound; linarith
  · let j : ℕ := ⌊(x - a) * (N : ℝ) / (b - a)⌋₊
    have hxN_nonneg : 0 ≤ (x - a) * (N : ℝ) / (b - a) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hN_pos.le) hba.le
    have hj_lt : j < N := by rw [Nat.floor_lt hxN_nonneg, div_lt_iff₀ hba]; nlinarith
    have hj_le : j ≤ N := hj_lt.le
    have hj1_le : j + 1 ≤ N := Nat.succ_le_of_lt hj_lt
    have hx_ge : t j ≤ x := by
      dsimp [t]
      have hmul : (b - a) * (j : ℝ) / (N : ℝ) ≤ x - a := by
        rw [div_le_iff₀ hN_pos, mul_comm (b - a), ← le_div_iff₀ hba]
        exact Nat.floor_le hxN_nonneg
      linarith
    have hx_le : x ≤ t (j + 1) := by
      dsimp [t]
      have hfl : (x - a) * (N : ℝ) / (b - a) ≤ (j : ℝ) + 1 := by
        exact_mod_cast (Nat.lt_floor_add_one ((x - a) * (N : ℝ) / (b - a))).le
      have hmul : x - a ≤ (b - a) * ((j : ℝ) + 1) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos, mul_comm (b - a), ← div_le_iff₀ hba]; exact hfl
      push_cast; linarith
    have hdist_grid : dist (t (j + 1)) (t j) < δ := by
      have hdiff : t (j + 1) - t j = (b - a) / (N : ℝ) := by dsimp [t]; push_cast; ring
      rw [Real.dist_eq, hdiff, abs_of_pos (div_pos hba hN_pos)]; exact hstep_lt
    have hf_diff : f (t (j + 1)) - f (t j) < η := by
      have h := hδ (t (j + 1)) (ht_mem (j + 1) hj1_le) (t j) (ht_mem j hj_le) hdist_grid
      rw [Real.dist_eq] at h; exact (le_abs_self _).trans_lt h
    have hF_lo := hF_mono (ht_mem j hj_le) hx hx_ge
    have hF_hi := hF_mono hx (ht_mem (j + 1) hj1_le) hx_le
    have hf_lo := hf_mono (ht_mem j hj_le) hx hx_ge
    have hf_hi := hf_mono hx (ht_mem (j + 1) hj1_le) hx_le
    have hgrid_j := abs_lt.mp (hgrid j hj_le)
    have hgrid_j1 := abs_lt.mp (hgrid (j + 1) hj1_le)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

namespace Filter

/-- **Dini–Pólya uniform convergence theorem on compact intervals (monotone case)**: along any
filter `l : Filter ι`, if `F i : ℝ → ℝ` is eventually monotone nondecreasing on `Set.Icc a b` and
converges pointwise on `Set.Icc a b` to a function `f` continuous on `Set.Icc a b`, then `F`
converges uniformly to `f` on `Set.Icc a b` along `l` (for arbitrary `a, b : ℝ`, without assuming
`a ≤ b`, continuity of `F i`, or monotonicity in `i`). -/
theorem tendstoUniformlyOn_Icc_of_monotoneOn {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF_mono : ∀ᶠ i in l, MonotoneOn (F i) (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hF_pt : ∀ x ∈ Icc a b, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l (Icc a b) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  have hf_mono : MonotoneOn f (Icc a b) := fun x hx y hy hxy ↦
    le_of_tendsto_of_tendsto (hF_pt x hx) (hF_pt y hy) (hF_mono.mono fun _ hi ↦ hi hx hy hxy)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have ha : ∀ᶠ i in l, dist (f a) (F i a) < ε := by
      simpa only [dist_comm] using Metric.tendsto_nhds.mp (hF_pt a ⟨le_rfl, le_rfl⟩) ε hε
    filter_upwards [ha] with i hi x hx
    rw [le_antisymm hx.2 hx.1]; exact hi
  · obtain ⟨N, t, ht_mem, hbound⟩ :=
      exists_grid_bound_of_monotoneOn_Icc hab_lt hf_mono hf_cont (half_pos hε)
    have hev_grid : ∀ᶠ i in l, ∀ j ∈ Finset.range (N + 1), |F i (t j) - f (t j)| < ε / 2 := by
      rw [eventually_all_finset]
      intro j hj
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simpa only [Real.dist_eq] using
        Metric.tendsto_nhds.mp (hF_pt (t j) (ht_mem j hj_le)) (ε / 2) (half_pos hε)
    filter_upwards [hF_mono, hev_grid] with i hFi_mono hgrid x hx
    rw [dist_comm, Real.dist_eq]
    have hlt := hbound (F i) hFi_mono
      (fun j hj ↦ hgrid j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) x hx
    linarith

/-- **Dini–Pólya uniform convergence theorem on compact intervals (antitone case)**: along any
filter `l : Filter ι`, if `F i : ℝ → ℝ` is eventually antitone on `Set.Icc a b` and converges
pointwise on `Set.Icc a b` to a function `f` continuous on `Set.Icc a b`, then `F` converges
uniformly to `f` on `Set.Icc a b` along `l`. -/
theorem tendstoUniformlyOn_Icc_of_antitoneOn {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF_anti : ∀ᶠ i in l, AntitoneOn (F i) (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hF_pt : ∀ x ∈ Icc a b, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l (Icc a b) := by
  have hneg : TendstoUniformlyOn (fun i x ↦ -F i x) (fun x ↦ -f x) l (Icc a b) :=
    tendstoUniformlyOn_Icc_of_monotoneOn (hF_anti.mono fun _ hi ↦ hi.neg) hf_cont.neg
      (fun x hx ↦ (hF_pt x hx).neg)
  rw [Metric.tendstoUniformlyOn_iff] at hneg ⊢
  intro ε hε
  filter_upwards [hneg ε hε] with i hi x hx
  simpa only [dist_neg_neg] using hi x hx

/-- **Whole-line Dini–Pólya uniform convergence theorem (monotone case)**: along any filter
`l : Filter ι`, if `F i : ℝ → ℝ` is eventually monotone nondecreasing on `ℝ`, converges pointwise
everywhere on `ℝ` to a continuous function `f`, and eventually admits finite limits `lBot i` at
`-∞` and `lTop i` at `+∞` converging along `l` to the corresponding finite spatial limits `bBot`
and `bTop` of `f`, then `F` converges uniformly to `f` on `ℝ` along `l`. -/
theorem tendstoUniformly_of_monotone {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {lBot lTop : ι → ℝ} {bBot bTop : ℝ}
    (hF_mono : ∀ᶠ i in l, Monotone (F i)) (hf_cont : Continuous f)
    (hF_pt : ∀ x : ℝ, Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hF_bot : ∀ᶠ i in l, Tendsto (F i) atBot (𝓝 (lBot i)))
    (hF_top : ∀ᶠ i in l, Tendsto (F i) atTop (𝓝 (lTop i)))
    (hf_bot : Tendsto f atBot (𝓝 bBot)) (hf_top : Tendsto f atTop (𝓝 bTop))
    (hl_bot : Tendsto lBot l (𝓝 bBot)) (hl_top : Tendsto lTop l (𝓝 bTop)) :
    TendstoUniformly F f l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp [Metric.tendstoUniformly_iff]
  have hf_mono : Monotone f := fun x y hxy ↦
    le_of_tendsto_of_tendsto (hF_pt x) (hF_pt y) (hF_mono.mono fun _ hi ↦ hi hxy)
  have hf_lo : ∀ x, bBot ≤ f x := fun x ↦
    le_of_tendsto hf_bot ((eventually_le_atBot x).mono fun _ hle ↦ hf_mono hle)
  have hf_hi : ∀ x, f x ≤ bTop := fun x ↦
    ge_of_tendsto hf_top ((eventually_ge_atTop x).mono fun _ hge ↦ hf_mono hge)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := (hf_bot.eventually (Metric.ball_mem_nhds bBot hε2)).exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hf_top.eventually (Metric.ball_mem_nhds bTop hε2))
  let b : ℝ := max a b₀
  have hfa_lt : f a - bBot < ε / 2 := by rw [Real.dist_eq] at ha; exact (le_abs_self _).trans_lt ha
  have hfb_lt : bTop - f b < ε / 2 := by
    have hbb₀ := hb₀ b (le_max_right a b₀)
    rw [Real.dist_eq, abs_sub_comm] at hbb₀; exact (le_abs_self _).trans_lt hbb₀
  have hIcc : TendstoUniformlyOn F f l (Icc a b) :=
    tendstoUniformlyOn_Icc_of_monotoneOn (hF_mono.mono fun _ hi ↦ hi.monotoneOn _)
      hf_cont.continuousOn (fun x _ ↦ hF_pt x)
  have hev_Icc := Metric.tendstoUniformlyOn_iff.mp hIcc ε hε
  have hev_a : ∀ᶠ i in l, |F i a - f a| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hF_pt a) (ε / 2) hε2
  have hev_b : ∀ᶠ i in l, |F i b - f b| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hF_pt b) (ε / 2) hε2
  have hev_lBot : ∀ᶠ i in l, |lBot i - bBot| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hl_bot (ε / 2) hε2
  have hev_lTop : ∀ᶠ i in l, |lTop i - bTop| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hl_top (ε / 2) hε2
  filter_upwards [hF_mono, hF_bot, hF_top, hev_Icc, hev_a, hev_b, hev_lBot, hev_lTop] with
    i hFi_mono hFi_bot hFi_top hi_Icc hi_a hi_b hi_lBot hi_lTop x
  by_cases hxa : x < a
  · rw [dist_comm, Real.dist_eq]
    have hFx_lo : lBot i ≤ F i x :=
      le_of_tendsto hFi_bot ((eventually_le_atBot x).mono fun _ hle ↦ hFi_mono hle)
    have hFx_hi : F i x ≤ F i a := hFi_mono hxa.le
    have hfx_lo : bBot ≤ f x := hf_lo x
    have hfx_hi : f x ≤ f a := hf_mono hxa.le
    have hFa_hi : F i a - f a < ε / 2 := (abs_lt.mp hi_a).2
    have hlBot_lo : -(ε / 2) < lBot i - bBot := (abs_lt.mp hi_lBot).1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · by_cases hbx : b < x
    · rw [dist_comm, Real.dist_eq]
      have hFx_lo : F i b ≤ F i x := hFi_mono hbx.le
      have hFx_hi : F i x ≤ lTop i :=
        ge_of_tendsto hFi_top ((eventually_ge_atTop x).mono fun _ hge ↦ hFi_mono hge)
      have hfx_lo : f b ≤ f x := hf_mono hbx.le
      have hfx_hi : f x ≤ bTop := hf_hi x
      have hFb_lo : -(ε / 2) < F i b - f b := (abs_lt.mp hi_b).1
      have hlTop_hi : lTop i - bTop < ε / 2 := (abs_lt.mp hi_lTop).2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact hi_Icc x ⟨not_lt.mp hxa, not_lt.mp hbx⟩

/-- **Whole-line Dini–Pólya uniform convergence theorem (antitone case)**: along any filter
`l : Filter ι`, if `F i : ℝ → ℝ` is eventually antitone on `ℝ`, converges pointwise everywhere on
`ℝ` to a continuous function `f`, and eventually admits finite limits `lBot i` at `-∞` and
`lTop i` at `+∞` converging along `l` to the corresponding finite spatial limits `bBot` and `bTop`
of `f`, then `F` converges uniformly to `f` on `ℝ` along `l`. -/
theorem tendstoUniformly_of_antitone {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {lBot lTop : ι → ℝ} {bBot bTop : ℝ}
    (hF_anti : ∀ᶠ i in l, Antitone (F i)) (hf_cont : Continuous f)
    (hF_pt : ∀ x : ℝ, Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hF_bot : ∀ᶠ i in l, Tendsto (F i) atBot (𝓝 (lBot i)))
    (hF_top : ∀ᶠ i in l, Tendsto (F i) atTop (𝓝 (lTop i)))
    (hf_bot : Tendsto f atBot (𝓝 bBot)) (hf_top : Tendsto f atTop (𝓝 bTop))
    (hl_bot : Tendsto lBot l (𝓝 bBot)) (hl_top : Tendsto lTop l (𝓝 bTop)) :
    TendstoUniformly F f l := by
  have hneg : TendstoUniformly (fun i x ↦ -F i x) (fun x ↦ -f x) l :=
    tendstoUniformly_of_monotone (hF_anti.mono fun _ hi ↦ hi.neg) hf_cont.neg
      (fun x ↦ (hF_pt x).neg) (hF_bot.mono fun _ hi ↦ hi.neg) (hF_top.mono fun _ hi ↦ hi.neg)
      hf_bot.neg hf_top.neg hl_bot.neg hl_top.neg
  rw [Metric.tendstoUniformly_iff] at hneg ⊢
  intro ε hε
  filter_upwards [hneg ε hε] with i hi x
  simpa only [dist_neg_neg] using hi x

end Filter

namespace MonotoneOn

/-- **Dini–Pólya uniform convergence on `Set.Icc a b`** for a family `F : ι → ℝ → ℝ` of functions
monotone nondecreasing on `Set.Icc a b` for every `i` converging pointwise to a continuous limit
`f`. -/
theorem tendstoUniformlyOn_Icc {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF_mono : ∀ i, MonotoneOn (F i) (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hF_pt : ∀ x ∈ Icc a b, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l (Icc a b) :=
  Filter.tendstoUniformlyOn_Icc_of_monotoneOn (Eventually.of_forall hF_mono) hf_cont hF_pt

end MonotoneOn

namespace AntitoneOn

/-- **Dini–Pólya uniform convergence on `Set.Icc a b`** for a family `F : ι → ℝ → ℝ` of functions
antitone on `Set.Icc a b` for every `i` converging pointwise to a continuous limit `f`. -/
theorem tendstoUniformlyOn_Icc {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF_anti : ∀ i, AntitoneOn (F i) (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hF_pt : ∀ x ∈ Icc a b, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l (Icc a b) :=
  Filter.tendstoUniformlyOn_Icc_of_antitoneOn (Eventually.of_forall hF_anti) hf_cont hF_pt

end AntitoneOn

namespace Monotone

/-- **Whole-line Dini–Pólya uniform convergence** for a family `F : ι → ℝ → ℝ` of globally monotone
nondecreasing functions with spatial limits `lBot i` at `-∞` and `lTop i` at `+∞` converging along
`l` to the spatial limits `bBot` and `bTop` of a continuous pointwise limit `f`. -/
theorem tendstoUniformly {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {lBot lTop : ι → ℝ} {bBot bTop : ℝ}
    (hF_mono : ∀ i, Monotone (F i)) (hf_cont : Continuous f)
    (hF_pt : ∀ x : ℝ, Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hF_bot : ∀ i, Tendsto (F i) atBot (𝓝 (lBot i)))
    (hF_top : ∀ i, Tendsto (F i) atTop (𝓝 (lTop i)))
    (hf_bot : Tendsto f atBot (𝓝 bBot)) (hf_top : Tendsto f atTop (𝓝 bTop))
    (hl_bot : Tendsto lBot l (𝓝 bBot)) (hl_top : Tendsto lTop l (𝓝 bTop)) :
    TendstoUniformly F f l :=
  Filter.tendstoUniformly_of_monotone (Eventually.of_forall hF_mono) hf_cont hF_pt
    (Eventually.of_forall hF_bot) (Eventually.of_forall hF_top) hf_bot hf_top hl_bot hl_top

/-- **Pólya's uniform convergence theorem for range-bounded monotone functions**: if each `F i` is
monotone nondecreasing and maps `ℝ` into `[bBot, bTop]`, and `F i` converges pointwise everywhere
to a continuous function `f` with `f x → bBot` as `x → -∞` and `f x → bTop` as `x → +∞`, then `F`
converges uniformly to `f` on `ℝ` along `l` (without needing explicit spatial limits of `F i`). -/
theorem tendstoUniformly_of_mapsTo_Icc {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {bBot bTop : ℝ}
    (hF_mono : ∀ i, Monotone (F i)) (hF_maps : ∀ i, MapsTo (F i) univ (Icc bBot bTop))
    (hf_cont : Continuous f) (hf_bot : Tendsto f atBot (𝓝 bBot))
    (hf_top : Tendsto f atTop (𝓝 bTop))
    (hF_pt : ∀ x : ℝ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformly F f l := by
  let lBot : ι → ℝ := fun i ↦ ⨅ x, F i x
  let lTop : ι → ℝ := fun i ↦ ⨆ x, F i x
  have hbdd_below : ∀ i, BddBelow (range (F i)) := fun i ↦
    ⟨bBot, by rintro _ ⟨x, rfl⟩; exact (hF_maps i (mem_univ x)).1⟩
  have hbdd_above : ∀ i, BddAbove (range (F i)) := fun i ↦
    ⟨bTop, by rintro _ ⟨x, rfl⟩; exact (hF_maps i (mem_univ x)).2⟩
  have hF_bot : ∀ i, Tendsto (F i) atBot (𝓝 (lBot i)) := fun i ↦
    tendsto_atBot_ciInf (hF_mono i) (hbdd_below i)
  have hF_top : ∀ i, Tendsto (F i) atTop (𝓝 (lTop i)) := fun i ↦
    tendsto_atTop_ciSup (hF_mono i) (hbdd_above i)
  have hl_bot : Tendsto lBot l (𝓝 bBot) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨x, hx⟩ := (hf_bot.eventually (Metric.ball_mem_nhds bBot (half_pos hε))).exists
    have hfx : f x - bBot < ε / 2 := by rw [Real.dist_eq] at hx; exact (le_abs_self _).trans_lt hx
    filter_upwards [Metric.tendsto_nhds.mp (hF_pt x) (ε / 2) (half_pos hε)] with i hi
    rw [Real.dist_eq] at hi ⊢
    have hlo : bBot ≤ lBot i := le_ciInf fun y ↦ (hF_maps i (mem_univ y)).1
    have hhi : lBot i ≤ F i x := ciInf_le (hbdd_below i) x
    have hFix : F i x - f x < ε / 2 := (abs_lt.mp hi).2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hl_top : Tendsto lTop l (𝓝 bTop) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨x, hx⟩ := (hf_top.eventually (Metric.ball_mem_nhds bTop (half_pos hε))).exists
    have hfx : bTop - f x < ε / 2 := by
      rw [Real.dist_eq, abs_sub_comm] at hx; exact (le_abs_self _).trans_lt hx
    filter_upwards [Metric.tendsto_nhds.mp (hF_pt x) (ε / 2) (half_pos hε)] with i hi
    rw [Real.dist_eq] at hi ⊢
    have hhi : lTop i ≤ bTop := ciSup_le fun y ↦ (hF_maps i (mem_univ y)).2
    have hlo : F i x ≤ lTop i := le_ciSup (hbdd_above i) x
    have hFix : -(ε / 2) < F i x - f x := (abs_lt.mp hi).1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact Monotone.tendstoUniformly hF_mono hf_cont hF_pt hF_bot hF_top hf_bot hf_top hl_bot hl_top

end Monotone

namespace Antitone

/-- **Whole-line Dini–Pólya uniform convergence** for a family `F : ι → ℝ → ℝ` of globally antitone
functions with spatial limits `lBot i` at `-∞` and `lTop i` at `+∞` converging along `l` to the
spatial limits `bBot` and `bTop` of a continuous pointwise limit `f`. -/
theorem tendstoUniformly {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {lBot lTop : ι → ℝ} {bBot bTop : ℝ}
    (hF_anti : ∀ i, Antitone (F i)) (hf_cont : Continuous f)
    (hF_pt : ∀ x : ℝ, Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hF_bot : ∀ i, Tendsto (F i) atBot (𝓝 (lBot i)))
    (hF_top : ∀ i, Tendsto (F i) atTop (𝓝 (lTop i)))
    (hf_bot : Tendsto f atBot (𝓝 bBot)) (hf_top : Tendsto f atTop (𝓝 bTop))
    (hl_bot : Tendsto lBot l (𝓝 bBot)) (hl_top : Tendsto lTop l (𝓝 bTop)) :
    TendstoUniformly F f l :=
  Filter.tendstoUniformly_of_antitone (Eventually.of_forall hF_anti) hf_cont hF_pt
    (Eventually.of_forall hF_bot) (Eventually.of_forall hF_top) hf_bot hf_top hl_bot hl_top

/-- **Pólya's uniform convergence theorem for range-bounded antitone functions**: if each `F i` is
antitone and maps `ℝ` into `[bTop, bBot]`, and `F i` converges pointwise everywhere to a continuous
function `f` with `f x → bBot` as `x → -∞` and `f x → bTop` as `x → +∞`, then `F` converges
uniformly to `f` on `ℝ` along `l`. -/
theorem tendstoUniformly_of_mapsTo_Icc {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {bBot bTop : ℝ}
    (hF_anti : ∀ i, Antitone (F i)) (hF_maps : ∀ i, MapsTo (F i) univ (Icc bTop bBot))
    (hf_cont : Continuous f) (hf_bot : Tendsto f atBot (𝓝 bBot))
    (hf_top : Tendsto f atTop (𝓝 bTop))
    (hF_pt : ∀ x : ℝ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformly F f l := by
  have hneg : TendstoUniformly (fun i x ↦ -F i x) (fun x ↦ -f x) l :=
    Monotone.tendstoUniformly_of_mapsTo_Icc (fun i ↦ (hF_anti i).neg)
      (fun i x hx ↦ ⟨neg_le_neg (hF_maps i hx).2, neg_le_neg (hF_maps i hx).1⟩)
      hf_cont.neg hf_bot.neg hf_top.neg (fun x ↦ (hF_pt x).neg)
  rw [Metric.tendstoUniformly_iff] at hneg ⊢
  intro ε hε
  filter_upwards [hneg ε hε] with i hi x
  simpa only [dist_neg_neg] using hi x

end Antitone

/-! ### Sharpness Witnesses for Dini–Pólya Uniform Convergence -/

namespace Filter

/-- Each power map `x ↦ x ^ (n + 1)` (`n : ℕ`) is monotone nondecreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem monotoneOn_pow_succ_Icc_zero_one (n : ℕ) :
    MonotoneOn (fun x : ℝ ↦ x ^ (n + 1)) (Icc (0 : ℝ) 1) :=
  fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy (n + 1)

/-- Each power map `x ↦ x ^ (n + 1)` (`n : ℕ`) is continuous on `Set.Icc (0 : ℝ) 1`. -/
theorem continuousOn_pow_succ_Icc_zero_one (n : ℕ) :
    ContinuousOn (fun x : ℝ ↦ x ^ (n + 1)) (Icc (0 : ℝ) 1) :=
  (continuous_pow (n + 1)).continuousOn

/-- On `Set.Icc (0 : ℝ) 1`, the sequence `n ↦ x ^ (n + 1)` converges pointwise as `n → ∞` to the
singleton indicator `Set.indicator {1} 1`. -/
theorem tendsto_pow_succ_Icc_zero_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ x ^ (n + 1)) atTop (𝓝 (Set.indicator {(1 : ℝ)} (1 : ℝ → ℝ) x)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp
  · rw [indicator_of_notMem (mem_singleton_iff.not.mpr hlt.ne)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hlt).comp (tendsto_add_atTop_nat 1)

/-- Sharpness of continuity of the limit in compact-interval Dini–Pólya: the monotone continuous
family `F n x = x ^ (n + 1)` converges pointwise on `Set.Icc (0 : ℝ) 1` to
`Set.indicator {1} 1`, yet fails to converge uniformly on `Set.Icc (0 : ℝ) 1`. -/
theorem not_tendstoUniformlyOn_pow_succ_Icc_zero_one :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x ^ (n + 1))
        (Set.indicator {(1 : ℝ)} (1 : ℝ → ℝ)) atTop (Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  push Not
  refine ⟨1 / 2, by norm_num, Frequently.of_forall fun n ↦ ?_⟩
  let s : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
  have hx_ne : 1 - s ≠ 1 := by linarith
  rw [indicator_of_notMem (mem_singleton_iff.not.mpr hx_ne), Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (pow_nonneg (by linarith) _)]
  have hbern := one_add_mul_le_pow (a := -s) (by linarith) (n + 1)
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hmul : ((n + 1 : ℕ) : ℝ) * (-s) = -(1 / 2) := by
    dsimp [s]; push_cast
    rw [mul_neg, mul_one_div, mul_comm (2 : ℝ), div_mul_eq_div_div, div_self hne]
  rw [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hbern
  linarith

/-- Each escaping-ramp function `x ↦ max 0 (min 1 (x - n))` (`n : ℕ`) is monotone nondecreasing on
`ℝ`. -/
theorem monotone_max_min_sub_nat (n : ℕ) :
    Monotone (fun x : ℝ ↦ max (0 : ℝ) (min 1 (x - (n : ℝ)))) :=
  fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hxy _))

/-- Each escaping-ramp function `x ↦ max 0 (min 1 (x - n))` (`n : ℕ`) is continuous on `ℝ`. -/
theorem continuous_max_min_sub_nat (n : ℕ) :
    Continuous (fun x : ℝ ↦ max (0 : ℝ) (min 1 (x - (n : ℝ)))) :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

/-- For every `x : ℝ`, the escaping-ramp sequence `n ↦ max 0 (min 1 (x - n))` converges pointwise
to `0` as `n → ∞`. -/
theorem tendsto_max_min_sub_nat_pointwise (x : ℝ) :
    Tendsto (fun n : ℕ ↦ max (0 : ℝ) (min 1 (x - (n : ℝ)))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  have hxn : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hn)
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Each escaping-ramp function `x ↦ max 0 (min 1 (x - n))` tends to `0` as `x → -∞`. -/
theorem tendsto_max_min_sub_nat_atBot (n : ℕ) :
    Tendsto (fun x : ℝ ↦ max (0 : ℝ) (min 1 (x - (n : ℝ)))) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (n : ℝ)] with x hx
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Each escaping-ramp function `x ↦ max 0 (min 1 (x - n))` tends to `1` as `x → +∞`. -/
theorem tendsto_max_min_sub_nat_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ max (0 : ℝ) (min 1 (x - (n : ℝ)))) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with x hx
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Sharpness of asymptotic limit convergence in whole-line Dini–Pólya: the monotone continuous
family `F n x = max 0 (min 1 (x - n))` converges pointwise everywhere on `ℝ` to the continuous
zero function `0` (which has finite limits `0` at `±∞`), yet fails to converge uniformly on `ℝ`
because `lim_{x → +∞} F n x = 1` does not converge to `0`. -/
theorem not_tendstoUniformly_max_min_sub_nat :
    ¬ TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ max (0 : ℝ) (min 1 (x - (n : ℝ)))) 0 atTop := by
  rw [Metric.tendstoUniformly_iff]
  push Not
  refine ⟨1 / 2, by norm_num, Frequently.of_forall fun n ↦ ⟨(n : ℝ) + 1, ?_⟩⟩
  have hval : max (0 : ℝ) (min 1 ((n : ℝ) + 1 - (n : ℝ))) = 1 := by simp
  rw [Pi.zero_apply, hval, Real.dist_eq]; norm_num

end Filter

end DiniPolya
