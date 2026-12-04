module

public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.StochasticCalculus.DelaySDE.LocalLipschitz
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import PaperLib.Probability.StochasticDifferentialEquation.LocalConvergence
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Predictable
import Mathlib.Topology.UniformSpace.Compact

/-!
# Radially Truncated Carathéodory Approximations for Multidimensional SDEs

Constructs the radially truncated Carathéodory approximation scheme $X^{(R, n)}$ on $[0, T]$ for
multidimensional Itô SDEs with Carathéodory coefficients $(b, \sigma)$ whose closed-ball suprema
`ProbabilityTheory.caratheodoryBallSup b σ R` are locally integrable on $[0, T]$, and proves under
standard Lean axioms:

1. **Strictly left-continuous uniform grid floor** (`caratheodoryGridPt`, `caratheodoryGridIdx`,
   `caratheodoryGridFloor`) partitioning $(0, T]$ into $(t_j, t_{j+1}]$ with $t_j = j T / n$.
2. **Radial truncation bounds** (`caratheodoryTruncDrift`, `caratheodoryTruncSigma`) dominated
   pointwise by `caratheodoryBallSup b σ R`.
3. **Recursive continuous adapted scheme and semimartingale representation** (`caratheodoryApprox`,
   `caratheodoryDelay`, `caratheodoryApprox_ae_eq`, `caratheodoryApprox_localIto_ae_eq`).
4. **Uniform-in-$R'$ stopped $L^1$ delay modulus** (`exists_nat_integral_stopped_delay_le`): for
   every $R > 0$ and $\varepsilon > 0$, there exists $N \ge 1$ such that for all $n \ge N$, all
   $R' \ge R$, and all $s \in [0, T]$,
   $\mathbb{E}[\mathbf{1}_{\{s \le \tau_R\}} \|X^{(R', n)}_s - \tilde X^{(R', n)}_s\|] \le
   \varepsilon$, where $\tau_R = \mathrm{exitBallTime}(X^{(R', n)}, R)$.
-/

public section

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability ProbabilityTheory
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Uniform Grid and Left-Continuous Floor -/

/-- The `j`-th grid point `j * T / n` of the uniform `n`-step partition of `[0, T]`. -/
noncomputable def caratheodoryGridPt (T : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) * T / (n : ℝ≥0)

lemma caratheodoryGridPt_def (T : ℝ≥0) (n j : ℕ) :
    caratheodoryGridPt T n j = (j : ℝ≥0) * T / (n : ℝ≥0) := by rfl

@[simp]
lemma caratheodoryGridPt_zero (T : ℝ≥0) (n : ℕ) : caratheodoryGridPt T n 0 = 0 := by
  simp [caratheodoryGridPt]

lemma caratheodoryGridPt_self {T : ℝ≥0} {n : ℕ} (hn : 0 < n) :
    caratheodoryGridPt T n n = T := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [caratheodoryGridPt, mul_div_cancel_left₀ _ hn']

lemma caratheodoryGridPt_mono (T : ℝ≥0) (n : ℕ) : Monotone (caratheodoryGridPt T n) :=
  fun _ _ hij ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

lemma caratheodoryGridPt_le_of_le {T : ℝ≥0} {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    caratheodoryGridPt T n j ≤ T := by
  simpa [caratheodoryGridPt_self hn] using caratheodoryGridPt_mono T n hj

lemma caratheodoryGridPt_succ_sub (T : ℝ≥0) (n j : ℕ) :
    (caratheodoryGridPt T n (j + 1) : ℝ) - caratheodoryGridPt T n j = (T : ℝ) / (n : ℝ) := by
  push_cast [caratheodoryGridPt]
  ring

/-- Strictly left-continuous delayed grid index on `[0, T]`: equals `0` at `s = 0` and picks the
unique `j < n` with `t_j < s ≤ t_{j+1}` for `0 < s ≤ T` (clamped to `n - 1` for `s > T`). -/
noncomputable def caratheodoryGridIdx (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) : ℕ :=
  if s = 0 ∨ n = 0 ∨ T = 0 then 0
  else min (⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ - 1) (n - 1)

lemma caratheodoryGridIdx_def (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) :
    caratheodoryGridIdx T n s =
      if s = 0 ∨ n = 0 ∨ T = 0 then 0
      else min (⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ - 1) (n - 1) := by rfl

@[simp]
lemma caratheodoryGridIdx_zero (T : ℝ≥0) (n : ℕ) : caratheodoryGridIdx T n 0 = 0 := by
  simp [caratheodoryGridIdx]

lemma caratheodoryGridIdx_lt {T : ℝ≥0} {n : ℕ} (hn : 0 < n) (s : ℝ≥0) :
    caratheodoryGridIdx T n s < n := by
  rw [caratheodoryGridIdx_def]
  split_ifs
  · exact hn
  · exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.zero_lt_one)

/-- Every `s ∈ (0, T]` lies in `(t_j, t_{j+1}]` for `j = caratheodoryGridIdx T n s`. -/
lemma mem_Ioc_caratheodoryGridPt {T : ℝ≥0} {n : ℕ} (hT : 0 < T) (hn : 0 < n)
    {s : ℝ≥0} (hs0 : 0 < s) (hsT : s ≤ T) :
    s ∈ Set.Ioc (caratheodoryGridPt T n (caratheodoryGridIdx T n s))
      (caratheodoryGridPt T n (caratheodoryGridIdx T n s + 1)) := by
  have hcond : ¬ (s = 0 ∨ n = 0 ∨ T = 0) := by push Not; exact ⟨hs0.ne', hn.ne', hT.ne'⟩
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs0
  have hx_pos : 0 < (s : ℝ) * (n : ℝ) / (T : ℝ) := div_pos (mul_pos hs_pos hn_pos) hT_pos
  have hx_le : (s : ℝ) * (n : ℝ) / (T : ℝ) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hT_pos]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT) hn_pos.le).trans_eq (mul_comm _ _)
  have hc_pos : 1 ≤ ⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hidx : caratheodoryGridIdx T n s = ⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ - 1 := by
    rw [caratheodoryGridIdx_def, ite_eq_right hcond]
    exact min_eq_left (Nat.sub_le_sub_right (Nat.ceil_le.mpr hx_le) 1)
  rw [hidx]
  constructor
  · rw [← NNReal.coe_lt_coe]
    simp only [caratheodoryGridPt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    rw [div_lt_iff₀ hn_pos]
    have hlt : ((⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ - 1 : ℕ) : ℝ) < (s : ℝ) * (n : ℝ) / (T : ℝ) := by
      rw [← Nat.lt_ceil]; exact Nat.sub_lt hc_pos Nat.zero_lt_one
    rwa [lt_div_iff₀ hT_pos] at hlt
  · rw [← NNReal.coe_le_coe]
    simp only [caratheodoryGridPt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    rw [le_div_iff₀ hn_pos, Nat.sub_add_cancel hc_pos]
    exact (div_le_iff₀ hT_pos).mp (Nat.le_ceil _)

/-- Uniqueness of the delayed grid index on each half-open grid cell `(t_j, t_{j+1}]`. -/
lemma caratheodoryGridIdx_eq_of_mem_Ioc {T : ℝ≥0} {n j : ℕ} (hT : 0 < T) (hn : 0 < n)
    (hj : j < n) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (caratheodoryGridPt T n j) (caratheodoryGridPt T n (j + 1))) :
    caratheodoryGridIdx T n s = j := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcond : ¬ (s = 0 ∨ n = 0 ∨ T = 0) := by
    push Not; exact ⟨(lt_of_le_of_lt zero_le hs.1).ne', hn.ne', hT.ne'⟩
  have h1 : (j : ℝ) < (s : ℝ) * (n : ℝ) / (T : ℝ) := by
    rw [lt_div_iff₀ hT_pos]
    have hlt : (caratheodoryGridPt T n j : ℝ) < (s : ℝ) := by exact_mod_cast hs.1
    simp only [caratheodoryGridPt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast] at hlt
    rwa [div_lt_iff₀ hn_pos] at hlt
  have h2 : (s : ℝ) * (n : ℝ) / (T : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hT_pos]
    have hle : (s : ℝ) ≤ (caratheodoryGridPt T n (j + 1) : ℝ) := by exact_mod_cast hs.2
    simp only [caratheodoryGridPt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast] at hle
    rwa [le_div_iff₀ hn_pos] at hle
  have hceil : ⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ = j + 1 :=
    le_antisymm (Nat.ceil_le.mpr h2) (Nat.lt_ceil.mpr h1)
  rw [caratheodoryGridIdx_def, ite_eq_right hcond, hceil, Nat.add_sub_cancel]
  exact min_eq_left (Nat.le_sub_one_of_lt hj)

/-- Strictly left-continuous delayed grid time `t_j` with `t_j < s ≤ t_{j+1}` on `(0, T]`. -/
noncomputable def caratheodoryGridFloor (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  caratheodoryGridPt T n (caratheodoryGridIdx T n s)

lemma caratheodoryGridFloor_def (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) :
    caratheodoryGridFloor T n s = caratheodoryGridPt T n (caratheodoryGridIdx T n s) := by rfl

@[simp]
lemma caratheodoryGridFloor_zero (T : ℝ≥0) (n : ℕ) : caratheodoryGridFloor T n 0 = 0 := by
  simp [caratheodoryGridFloor]

/-- The left-continuous grid floor is strictly smaller than `s` for every `s > 0`. -/
lemma caratheodoryGridFloor_lt {T : ℝ≥0} {n : ℕ} (hT : 0 < T) (hn : 0 < n)
    {s : ℝ≥0} (hs0 : 0 < s) :
    caratheodoryGridFloor T n s < s := by
  by_cases hsT : s ≤ T
  · exact (mem_Ioc_caratheodoryGridPt hT hn hs0 hsT).1
  · exact lt_of_le_of_lt (caratheodoryGridPt_le_of_le hn (caratheodoryGridIdx_lt hn s).le)
      (lt_of_not_ge hsT)

/-- The left-continuous grid floor satisfies `caratheodoryGridFloor T n s ≤ s`. -/
lemma caratheodoryGridFloor_le (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) :
    caratheodoryGridFloor T n s ≤ s := by
  by_cases h0 : s = 0 ∨ n = 0 ∨ T = 0
  · rw [caratheodoryGridFloor_def, caratheodoryGridIdx_def, ite_eq_left h0,
      caratheodoryGridPt_zero]
    exact zero_le
  · push Not at h0
    exact (caratheodoryGridFloor_lt (pos_iff_ne_zero.mpr h0.2.2)
      (Nat.pos_of_ne_zero h0.2.1) (pos_iff_ne_zero.mpr h0.1)).le

/-- On `(t_j, t_{j+1}]`, the delayed grid floor equals the left endpoint `t_j`. -/
lemma caratheodoryGridFloor_eq_of_mem_Ioc {T : ℝ≥0} {n j : ℕ} (hT : 0 < T) (hn : 0 < n)
    (hj : j < n) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (caratheodoryGridPt T n j) (caratheodoryGridPt T n (j + 1))) :
    caratheodoryGridFloor T n s = caratheodoryGridPt T n j := by
  rw [caratheodoryGridFloor_def, caratheodoryGridIdx_eq_of_mem_Ioc hT hn hj hs]

/-- The delayed grid floor is constant on `(caratheodoryGridFloor T n s, s]`. -/
lemma caratheodoryGridFloor_eq_of_mem_Ioc_self {T : ℝ≥0} {n : ℕ} (hT : 0 < T) (hn : 0 < n)
    {s u : ℝ≥0} (hs0 : 0 < s) (hsT : s ≤ T)
    (hu : u ∈ Set.Ioc (caratheodoryGridFloor T n s) s) :
    caratheodoryGridFloor T n u = caratheodoryGridFloor T n s :=
  caratheodoryGridFloor_eq_of_mem_Ioc hT hn (caratheodoryGridIdx_lt hn s)
    ⟨hu.1, hu.2.trans (mem_Ioc_caratheodoryGridPt hT hn hs0 hsT).2⟩

/-- The delay lag `s - caratheodoryGridFloor T n s` is at most the mesh size `T / n`. -/
lemma sub_caratheodoryGridFloor_le {T : ℝ≥0} {n : ℕ} (hT : 0 < T) (hn : 0 < n)
    {s : ℝ≥0} (hs : s ≤ T) :
    (s : ℝ) - caratheodoryGridFloor T n s ≤ (T : ℝ) / (n : ℝ) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [div_nonneg]
  · have hmem := mem_Ioc_caratheodoryGridPt hT hn (pos_iff_ne_zero.mpr hs0) hs
    have hle : (s : ℝ) ≤ caratheodoryGridPt T n (caratheodoryGridIdx T n s + 1) := by
      exact_mod_cast hmem.2
    rw [caratheodoryGridFloor_def]
    linarith [caratheodoryGridPt_succ_sub T n (caratheodoryGridIdx T n s)]

private lemma caratheodoryGridFloor_const_of_gt {T : ℝ≥0} {n : ℕ} (hT : 0 < T) (hn : 0 < n)
    {s : ℝ≥0} (hs : T < s) :
    caratheodoryGridFloor T n s = caratheodoryGridPt T n (n - 1) := by
  have hcond : ¬ (s = 0 ∨ n = 0 ∨ T = 0) := by
    push Not; exact ⟨(lt_of_le_of_lt zero_le hs).ne', hn.ne', hT.ne'⟩
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < (s : ℝ) * (n : ℝ) / (T : ℝ) := by
    rw [lt_div_iff₀ hT_pos]
    have hTs : (T : ℝ) < s := by exact_mod_cast hs
    nlinarith
  have hge : n ≤ ⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ - 1 := by
    have h1 : n < ⌈(s : ℝ) * (n : ℝ) / (T : ℝ)⌉₊ := Nat.lt_ceil.mpr hlt
    omega
  rw [caratheodoryGridFloor_def, caratheodoryGridIdx_def, ite_eq_right hcond,
    min_eq_right ((Nat.sub_le n 1).trans hge)]

private lemma isLeftContinuous_caratheodoryGridFloor {d : ℕ} {T : ℝ≥0} {n : ℕ}
    (hT : 0 < T) (hn : 0 < n) (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    IsLeftContinuous (fun s ↦ f (caratheodoryGridFloor T n s)) := by
  intro s
  by_cases hs0 : s = 0
  · subst hs0; simp [ContinuousWithinAt]
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
    by_cases hsT : s ≤ T
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (caratheodoryGridFloor_lt hT hn hspos)] with u hu
      rw [caratheodoryGridFloor_eq_of_mem_Ioc_self hT hn hspos hsT ⟨hu.1, hu.2.le⟩]
    · have hTs : T < s := lt_of_not_ge hsT
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTs] with u hu
      rw [caratheodoryGridFloor_const_of_gt hT hn hu.1,
        caratheodoryGridFloor_const_of_gt hT hn hTs]

/-! ### 2. Radially Truncated Coefficients -/

/-- Radially truncated drift `b_R(s, x) := b(s, radialBallProj R x)`. -/
noncomputable def caratheodoryTruncDrift {d : ℕ} (R : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  b s (radialBallProj R x)

lemma caratheodoryTruncDrift_def {d : ℕ} (R : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    caratheodoryTruncDrift R b = fun s x ↦ b s (radialBallProj R x) := by rfl

@[simp]
lemma caratheodoryTruncDrift_apply {d : ℕ} (R : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    caratheodoryTruncDrift R b s x = b s (radialBallProj R x) := by rfl

/-- The radially truncated drift agrees with `b` on the closed ball `‖x‖ ≤ R`. -/
lemma caratheodoryTruncDrift_eq_of_norm_le {d : ℕ} {R : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    caratheodoryTruncDrift R b s x = b s x := by
  rw [caratheodoryTruncDrift_apply, radialBallProj_eq_self hx]

/-- Radially truncated dispersion `σ_R(s, x) := σ(s, radialBallProj R x)`. -/
noncomputable def caratheodoryTruncSigma {d m : ℕ} (R : ℝ)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin m) ℝ :=
  σ s (radialBallProj R x)

lemma caratheodoryTruncSigma_def {d m : ℕ} (R : ℝ)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) :
    caratheodoryTruncSigma R σ = fun s x ↦ σ s (radialBallProj R x) := by rfl

@[simp]
lemma caratheodoryTruncSigma_apply {d m : ℕ} (R : ℝ)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    caratheodoryTruncSigma R σ s x = σ s (radialBallProj R x) := by rfl

/-- The radially truncated dispersion agrees with `σ` on the closed ball `‖x‖ ≤ R`. -/
lemma caratheodoryTruncSigma_eq_of_norm_le {d m : ℕ} {R : ℝ}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {s : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    caratheodoryTruncSigma R σ s x = σ s x := by
  rw [caratheodoryTruncSigma_apply, radialBallProj_eq_self hx]

section TruncBounds

variable {d m : ℕ} {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}

/-- Coupled ball-supremum domination for radially truncated drift and dispersion. -/
lemma caratheodoryTrunc_norm_add_frobeniusSq_le (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} (hR : 0 ≤ R) {s : ℝ≥0} (hs : s ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖caratheodoryTruncDrift R b s x‖ + sdeFrobeniusSq (caratheodoryTruncSigma R σ s x) ≤
      caratheodoryBallSup b σ R s :=
  le_caratheodoryBallSup hreg hs (norm_radialBallProj_le hR x)

/-- Norm bound for the radially truncated drift by `caratheodoryBallSup b σ R`. -/
lemma norm_caratheodoryTruncDrift_le (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} (hR : 0 ≤ R) {s : ℝ≥0} (hs : s ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖caratheodoryTruncDrift R b s x‖ ≤ caratheodoryBallSup b σ R s := by
  linarith [caratheodoryTrunc_norm_add_frobeniusSq_le hreg hR hs x,
    sdeFrobeniusSq_nonneg (caratheodoryTruncSigma R σ s x)]

/-- Squared Frobenius-norm bound for the radially truncated dispersion. -/
lemma sdeFrobeniusSq_caratheodoryTruncSigma_le (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} (hR : 0 ≤ R) {s : ℝ≥0} (hs : s ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    sdeFrobeniusSq (caratheodoryTruncSigma R σ s x) ≤ caratheodoryBallSup b σ R s := by
  linarith [caratheodoryTrunc_norm_add_frobeniusSq_le hreg hR hs x,
    norm_nonneg (caratheodoryTruncDrift R b s x)]

/-- Entrywise square bound for the radially truncated dispersion matrix. -/
lemma sq_caratheodoryTruncSigma_le (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} (hR : 0 ≤ R) {s : ℝ≥0} (hs : s ≤ T) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (k : Fin m) :
    (caratheodoryTruncSigma R σ s x i k) ^ 2 ≤ caratheodoryBallSup b σ R s := by
  have h1 : (caratheodoryTruncSigma R σ s x i k) ^ 2 ≤
      ∑ l : Fin m, (caratheodoryTruncSigma R σ s x i l) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ l : Fin m, (caratheodoryTruncSigma R σ s x i l) ^ 2 ≤
      sdeFrobeniusSq (caratheodoryTruncSigma R σ s x) := by
    rw [sdeFrobeniusSq_def]
    exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  exact (h1.trans h2).trans (sdeFrobeniusSq_caratheodoryTruncSigma_le hreg hR hs x)

private lemma continuous_radialBallProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : Continuous (radialBallProj R : E → E) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
    simpa [dist_eq_norm] using lipschitz_radialBallProj hR x y).continuous

private lemma measurable_uncurry_caratheodoryTruncDrift (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} (hR : 0 ≤ R) :
    Measurable (Function.uncurry (caratheodoryTruncDrift R b)) :=
  hreg.measurable_b.comp (measurable_id.prodMap (continuous_radialBallProj hR).measurable)

private lemma measurable_uncurry_caratheodoryTruncSigma (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} (hR : 0 ≤ R) :
    Measurable (Function.uncurry (caratheodoryTruncSigma R σ)) :=
  hreg.measurable_sigma.comp (measurable_id.prodMap (continuous_radialBallProj hR).measurable)

end TruncBounds

/-! ### 3. Pathwise Modification, Integral Continuity, and Predictability Helpers -/

private noncomputable def continuousZeroAfterMod {Ω : Type*} (a : ℝ≥0)
    (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  by classical exact
    if Continuous (fun s ↦ Y s ω) then (if t ≤ a then 0 else Y t ω - Y a ω) else 0

private lemma continuous_continuousZeroAfterMod {Ω : Type*} (a : ℝ≥0)
    (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous (fun t ↦ continuousZeroAfterMod a Y t ω) := by
  classical
  unfold continuousZeroAfterMod
  by_cases hc : Continuous (fun s ↦ Y s ω)
  · simp only [ite_eq_left hc]
    exact continuous_const.if_le (hc.sub continuous_const) continuous_id continuous_const
      fun t ht ↦ by simp [ht]
  · simp only [ite_eq_right hc]; exact continuous_const

private lemma continuousZeroAfterMod_eq_zero_of_le {Ω : Type*} (a : ℝ≥0)
    (Y : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : t ≤ a) (ω : Ω) :
    continuousZeroAfterMod a Y t ω = 0 := by
  classical
  unfold continuousZeroAfterMod
  split_ifs <;> rfl

private lemma continuousZeroAfterMod_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a : ℝ≥0} {Y : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hzero : ∀ᵐ ω ∂P, ∀ t ≤ a, Y t ω = 0) :
    continuousZeroAfterMod a Y ≡ᵐ[P] Y := by
  classical
  filter_upwards [hc, hzero] with ω hcω h0ω t
  unfold continuousZeroAfterMod
  rw [ite_eq_left hcω]
  split_ifs with ht
  · exact (h0ω t ht).symm
  · rw [h0ω a le_rfl, sub_zero]

private lemma setIntegral_Ioc_nnvolume_eq_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ≥0 → E) (a b : ℝ≥0) :
    ∫ s in Set.Ioc a b, f s ∂nnvolume = ∫ x in Set.Ioc (a : ℝ) (b : ℝ), f x.toNNReal := by
  have hsub : Set.Ioc (a : ℝ) (b : ℝ) ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦
    le_trans a.coe_nonneg hx.1.le
  have hmeas : volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
    ext s; simp [Set.mem_Ioc]
  rw [hmeas, NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map, hpre]
  exact (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp).symm

private lemma integrableOn_toNNReal {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} {T a c : ℝ≥0} (hf : IntegrableOn f (Set.Icc 0 T) nnvolume) (hcT : c ≤ T) :
    IntegrableOn (fun x : ℝ ↦ f x.toNNReal) (Set.Icc (a : ℝ) (c : ℝ)) volume := by
  have hsub : Set.Icc (a : ℝ) (c : ℝ) ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦
    le_trans a.coe_nonneg hx.1
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (a : ℝ) (c : ℝ) = Set.Icc a c := by
    ext s; simp [Set.mem_Icc]
  have hmeas : volume.restrict (Set.Icc (a : ℝ) (c : ℝ)) =
      (nnvolume.restrict (Set.Icc a c)).map ((↑) : ℝ≥0 → ℝ) := by
    have h1 : volume.restrict (Set.Icc (a : ℝ) (c : ℝ)) =
        (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Icc (a : ℝ) (c : ℝ)) := by
      rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr hsub]
    rw [h1, Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Icc, hpre]
  have hmp : MeasurePreserving Real.toNNReal
      ((nnvolume.restrict (Set.Icc a c)).map ((↑) : ℝ≥0 → ℝ))
      (nnvolume.restrict (Set.Icc a c)) := by
    refine ⟨continuous_real_toNNReal.measurable, ?_⟩
    rw [Measure.map_map continuous_real_toNNReal.measurable NNReal.continuous_coe.measurable]
    have hid : Real.toNNReal ∘ ((↑) : ℝ≥0 → ℝ) = id := by ext s; simp
    rw [hid, Measure.map_id]
  rw [IntegrableOn, hmeas]
  exact hmp.integrable_comp_of_integrable (hf.mono_set fun s hs ↦ ⟨zero_le, hs.2.trans hcT⟩)

private lemma continuous_setIntegral_Ioc_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ≥0 → E} {T a c : ℝ≥0} (hf : IntegrableOn f (Set.Icc 0 T) nnvolume)
    (hac : a ≤ c) (hcT : c ≤ T) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc a (min t c), f s ∂nnvolume) := by
  have heq : (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc a (min t c), f s ∂nnvolume) =
      fun t : ℝ≥0 ↦ ∫ x in Set.Ioc (a : ℝ) ((max a (min t c) : ℝ≥0) : ℝ), f x.toNNReal := by
    ext t
    have hIoc : Set.Ioc a (min t c) = Set.Ioc a (max a (min t c)) := by
      ext s; simp only [Set.mem_Ioc, le_max_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left h1.not_ge⟩⟩
    rw [hIoc, setIntegral_Ioc_nnvolume_eq_real]
  rw [heq]
  exact (intervalIntegral.continuousOn_primitive (integrableOn_toNNReal hf hcT)).comp_continuous
    (NNReal.continuous_coe.comp (continuous_const.max (continuous_id.min continuous_const)))
    fun t ↦ ⟨NNReal.coe_le_coe.mpr (le_max_left _ _),
      NNReal.coe_le_coe.mpr (max_le hac (min_le_right _ _))⟩

private lemma measurable_indicator_Ioc_predictable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [Zero E] {ℱ : Filtration ℝ≥0 mΩ} {a c : ℝ≥0} {ξ : Ω → E}
    (hξ : Measurable[ℱ a] ξ) :
    Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (Set.Ioc a c ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ ξ q.2) p) := by
  intro U hU
  have hrect : MeasurableSet[ℱ.predictable] (Set.Ioc a c ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod a c MeasurableSet.univ
  have hpre : MeasurableSet[ℱ.predictable] (Set.Ioc a c ×ˢ (ξ ⁻¹' U)) :=
    measurableSet_predictable_Ioc_prod a c (hξ hU)
  by_cases h0 : (0 : E) ∈ U
  · convert hpre.union hrect.compl using 1
    ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc a c <;> simp [hs, h0]
  · convert hpre using 1
    ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc a c <;> simp [hs, h0]

private lemma isStronglyPredictable_indicator_Ioc_comp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a c : ℝ≥0} {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable (Function.uncurry g)) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : StronglyMeasurable[ℱ a] ξ) :
    IsStronglyPredictable ℱ
      (fun s ω ↦ (Set.Ioc a c).indicator (fun s' ↦ g s' (ξ ω)) s) := by
  let ξ_ind : ℝ≥0 × Ω → EuclideanSpace ℝ (Fin d) :=
    (Set.Ioc a c ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ ξ q.2)
  have hcomp : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ g p.1 (ξ_ind p)) :=
    hg.comp (ℱ.measurable_fst_predictable.prodMk
      (measurable_indicator_Ioc_predictable hξ.measurable))
  have heq : Function.uncurry (fun s ω ↦ (Set.Ioc a c).indicator (fun s' ↦ g s' (ξ ω)) s) =
      (Set.Ioc a c ×ˢ (Set.univ : Set Ω)).indicator (fun p ↦ g p.1 (ξ_ind p)) := by
    ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc a c <;> simp [ξ_ind, hs]
  rw [IsStronglyPredictable, heq]
  exact hcomp.stronglyMeasurable.indicator
    (measurableSet_predictable_Ioc_prod a c MeasurableSet.univ)

private lemma brownianIntegrable_of_sq_le_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {M : ℝ≥0 → ℝ} (hM : IntegrableOn M (Set.Icc 0 T) nnvolume)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_le : ∀ s ≤ T, ∀ ω, (H s ω) ^ 2 ≤ M s)
    (hH_zero : ∀ s, T < s → ∀ ω, H s ω = 0) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hsm : AEStronglyMeasurable (Function.uncurry H) ((nnvolume.restrict (Set.Ioc 0 S)).prod P) :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hsm]
  have hM_int : Integrable (fun s : ℝ≥0 ↦ if s ≤ T then M s else 0)
      (nnvolume.restrict (Set.Ioc 0 S)) := by
    have hfun : (fun s : ℝ≥0 ↦ if s ≤ T then M s else 0) = (Set.Iic T).indicator M := by
      ext s; simp [Set.indicator]
    rw [hfun, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    exact hM.mono_set fun s hs ↦ ⟨zero_le, hs.1⟩
  refine (hM_int.mul_prod (integrable_const (1 : ℝ))).mono' (hsm.pow 2) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
  by_cases hs : s ≤ T
  · simpa [hs] using hH_le s hs ω
  · simp [hs, hH_zero s (lt_of_not_ge hs) ω]

/-! ### 4. Recursive Carathéodory Approximation Scheme -/

section Scheme

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

private noncomputable def caratheodoryStage
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ) :
    ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ _ ↦ x₀
  | k + 1 => fun t ω ↦
      let Xprev := caratheodoryStage hB T b σ x₀ R n k
      WithLp.toLp 2 fun i : Fin d ↦
        Xprev t ω i +
        (∫ s in Set.Ioc (caratheodoryGridPt T n k) (min t (caratheodoryGridPt T n (k + 1))),
          caratheodoryTruncDrift R b s (Xprev (caratheodoryGridPt T n k) ω) i ∂nnvolume) +
        ∑ l : Fin m, continuousZeroAfterMod (caratheodoryGridPt T n k)
          ((hB.coord_isFilteredPreBrownianReal l).itoIntegral
            (fun s ω' ↦ (Set.Ioc (caratheodoryGridPt T n k)
              (caratheodoryGridPt T n (k + 1))).indicator
              (fun s' ↦ caratheodoryTruncSigma R σ s'
                (Xprev (caratheodoryGridPt T n k) ω') i l) s))
          t ω

/-- Radially truncated Carathéodory approximation $X^{(R, n)}$ on $[0, T]$. -/
noncomputable def caratheodoryApprox (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  caratheodoryStage hB T b σ x₀ R n n

/-- Left-continuous delayed process $\tilde X^{(R, n)}_s := X^{(R, n)}_{\lfloor s \rfloor_{T, n}}$.
-/
noncomputable def caratheodoryDelay (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ)
    (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  caratheodoryApprox hB T b σ x₀ R n (caratheodoryGridFloor T n s) ω

lemma caratheodoryDelay_def (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ) :
    caratheodoryDelay hB T b σ x₀ R n =
      fun s ω ↦ caratheodoryApprox hB T b σ x₀ R n (caratheodoryGridFloor T n s) ω := by rfl

@[simp]
lemma caratheodoryDelay_apply (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    caratheodoryDelay hB T b σ x₀ R n s ω =
      caratheodoryApprox hB T b σ x₀ R n (caratheodoryGridFloor T n s) ω := by rfl

private lemma caratheodoryStage_succ_eq_of_le (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n k : ℕ)
    {t : ℝ≥0} (ht : t ≤ caratheodoryGridPt T n k) (ω : Ω) :
    caratheodoryStage hB T b σ x₀ R n (k + 1) t ω =
      caratheodoryStage hB T b σ x₀ R n k t ω := by
  ext i
  simp only [caratheodoryStage]
  have hIoc : Set.Ioc (caratheodoryGridPt T n k) (min t (caratheodoryGridPt T n (k + 1))) = ∅ :=
    Set.Ioc_eq_empty (not_lt.mpr ((min_le_left _ _).trans ht))
  rw [hIoc, Measure.restrict_empty, integral_zero_measure, add_zero,
    Finset.sum_eq_zero fun l _ ↦ continuousZeroAfterMod_eq_zero_of_le _ _ ht ω, add_zero]

private lemma caratheodoryStage_eq_of_le (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ) {j k : ℕ} (hjk : j ≤ k)
    {t : ℝ≥0} (ht : t ≤ caratheodoryGridPt T n j) (ω : Ω) :
    caratheodoryStage hB T b σ x₀ R n k t ω =
      caratheodoryStage hB T b σ x₀ R n j t ω := by
  induction k with
  | zero => cases Nat.eq_zero_of_le_zero hjk; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hjk' : j ≤ k := Nat.le_of_lt_succ hlt
      rw [caratheodoryStage_succ_eq_of_le hB T b σ x₀ R n k
        (ht.trans (caratheodoryGridPt_mono T n hjk')) ω, ih hjk']

private lemma caratheodoryStage_expand (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    caratheodoryStage hB T b σ x₀ R n k t ω i =
      x₀ i +
      (∑ j ∈ Finset.range k,
        ∫ s in Set.Ioc (caratheodoryGridPt T n j) (min t (caratheodoryGridPt T n (j + 1))),
          caratheodoryTruncDrift R b s
            (caratheodoryStage hB T b σ x₀ R n j (caratheodoryGridPt T n j) ω) i ∂nnvolume) +
      ∑ l : Fin m, ∑ j ∈ Finset.range k,
        continuousZeroAfterMod (caratheodoryGridPt T n j)
          ((hB.coord_isFilteredPreBrownianReal l).itoIntegral
            (fun s ω' ↦ (Set.Ioc (caratheodoryGridPt T n j)
              (caratheodoryGridPt T n (j + 1))).indicator
              (fun s' ↦ caratheodoryTruncSigma R σ s'
                (caratheodoryStage hB T b σ x₀ R n j (caratheodoryGridPt T n j) ω') i l) s))
          t ω := by
  induction k with
  | zero => simp [caratheodoryStage]
  | succ k ih =>
    simp only [caratheodoryStage]
    rw [ih, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    ring

/-- Every Carathéodory approximation starts identically at `x₀` at time `0`. -/
lemma caratheodoryApprox_zero (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : ℕ) (ω : Ω) :
    caratheodoryApprox hB T b σ x₀ R n 0 ω = x₀ := by
  simpa [caratheodoryApprox, caratheodoryStage] using
    caratheodoryStage_eq_of_le hB T b σ x₀ R n (Nat.zero_le n) (by simp) ω

variable {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}

private lemma integrableOn_truncDrift_coord_const
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    IntegrableOn (fun s ↦ caratheodoryTruncDrift R b s x i) (Set.Icc 0 T) nnvolume := by
  have hmeas : Measurable (fun s : ℝ≥0 ↦ caratheodoryTruncDrift R b s x) :=
    (measurable_uncurry_caratheodoryTruncDrift hreg hR).comp
      (measurable_id.prodMk measurable_const)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp <|
    hball.mono' hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        norm_caratheodoryTruncDrift_le hreg hR hs.2 x)

private lemma continuous_caratheodoryStage (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) (ω : Ω) :
    Continuous (fun t ↦ caratheodoryStage hB T b σ x₀ R n k t ω) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have h1 : Continuous (fun t ↦ caratheodoryStage hB T b σ x₀ R n k t ω i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ih (Nat.le_of_succ_le hk))
    have h2 := continuous_setIntegral_Ioc_min
      (integrableOn_truncDrift_coord_const hreg hR hball
        (caratheodoryStage hB T b σ x₀ R n k (caratheodoryGridPt T n k) ω) i)
      (caratheodoryGridPt_mono T n (Nat.le_succ k)) (caratheodoryGridPt_le_of_le hn hk)
    exact (h1.add h2).add
      (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_continuousZeroAfterMod _ _ ω)

/-- Every Carathéodory approximation has everywhere continuous sample paths. -/
lemma continuous_caratheodoryApprox (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    Continuous (fun t ↦ caratheodoryApprox hB T b σ x₀ R n t ω) :=
  continuous_caratheodoryStage hB hreg hR hball x₀ hn le_rfl ω

private lemma brownianIntegrable_step [IsProbabilityMeasure P]
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    {a c : ℝ≥0} (hcT : c ≤ T) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : StronglyMeasurable[ℱ a] ξ) (i : Fin d) (l : Fin m) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ (Set.Ioc a c).indicator
        (fun s' ↦ caratheodoryTruncSigma R σ s' (ξ ω) i l) s) := by
  have hg : Measurable (Function.uncurry (fun s x ↦ caratheodoryTruncSigma R σ s x i l)) :=
    (measurable_pi_apply l).comp
      ((measurable_pi_apply i).comp (measurable_uncurry_caratheodoryTruncSigma hreg hR))
  refine brownianIntegrable_of_sq_le_Icc hball
    (isStronglyPredictable_indicator_Ioc_comp hg hξ) ?_ ?_
  · intro s hs ω
    by_cases hmem : s ∈ Set.Ioc a c
    · rw [Set.indicator_of_mem hmem]
      exact sq_caratheodoryTruncSigma_le hreg hR hs (ξ ω) i l
    · rw [Set.indicator_of_notMem hmem, zero_pow two_ne_zero]
      linarith [caratheodoryTrunc_norm_add_frobeniusSq_le hreg hR hs 0,
        norm_nonneg (caratheodoryTruncDrift R b s 0),
        sdeFrobeniusSq_nonneg (caratheodoryTruncSigma R σ s 0)]
  · intro s hs ω
    exact Set.indicator_of_notMem (fun (hmem : s ∈ Set.Ioc a c) ↦
      (lt_of_le_of_lt hcT hs).not_ge hmem.2) _

private lemma itoIntegral_indicator_Ioc_zero_le {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a c : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P (fun s ω ↦ (Set.Ioc a c).indicator (fun s' ↦ g s' ω) s)) :
    ∀ᵐ ω ∂P, ∀ t ≤ a,
      hW.itoIntegral (fun s ω ↦ (Set.Ioc a c).indicator (fun s' ↦ g s' ω) s) t ω = 0 := by
  have hcut : (fun t ω ↦ if t ≤ a then
      (Set.Ioc a c).indicator (fun s' ↦ g s' ω) t else 0) = 0 := by
    ext t ω; by_cases ht : t ≤ a <;> simp [ht]
  have h0 : hW.itoIntegral (fun t ω ↦ if t ≤ a then
      (Set.Ioc a c).indicator (fun s' ↦ g s' ω) t else 0) ≡ᵐ[P] 0 := by
    rw [hcut]; exact hW.itoIntegral_zero_indist hW_cont
  filter_upwards [(hW.itoIntegral_indicator_Iic_indist hW_cont hH a).symm.trans h0] with ω hω t ht
  simpa [min_eq_left ht] using hω t

private lemma stronglyAdapted_caratheodoryStage
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    StronglyAdapted ℱ (caratheodoryStage hB T b σ x₀ R n k) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  induction k with
  | zero => intro t; exact stronglyMeasurable_const
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    intro t
    have hcoord : ∀ i : Fin d, StronglyMeasurable[ℱ t]
        (fun ω ↦ caratheodoryStage hB T b σ x₀ R n (k + 1) t ω i) := by
      intro i
      have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ caratheodoryStage hB T b σ x₀ R n k t ω i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable (hprev t)
      have h2 : StronglyMeasurable[ℱ t] (fun ω ↦
          ∫ s in Set.Ioc (caratheodoryGridPt T n k) (min t (caratheodoryGridPt T n (k + 1))),
            caratheodoryTruncDrift R b s
              (caratheodoryStage hB T b σ x₀ R n k (caratheodoryGridPt T n k) ω) i ∂nnvolume) := by
        by_cases htk : t ≤ caratheodoryGridPt T n k
        · have hIoc : Set.Ioc (caratheodoryGridPt T n k)
              (min t (caratheodoryGridPt T n (k + 1))) = ∅ :=
            Set.Ioc_eq_empty (not_lt.mpr ((min_le_left _ _).trans htk))
          simp only [hIoc, Measure.restrict_empty, integral_zero_measure]
          exact stronglyMeasurable_const
        · have hξt := (hprev (caratheodoryGridPt T n k)).mono (ℱ.mono (lt_of_not_ge htk).le)
          let _ : MeasurableSpace Ω := ℱ t
          have hf_meas : Measurable
              (fun p : ℝ≥0 × Ω ↦ caratheodoryTruncDrift R b p.1
                (caratheodoryStage hB T b σ x₀ R n k (caratheodoryGridPt T n k) p.2) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
              ((measurable_uncurry_caratheodoryTruncDrift hreg hR).comp
                (measurable_fst.prodMk (hξt.measurable.comp measurable_snd)))
          exact hf_meas.stronglyMeasurable.integral_prod_left
      have h3 : StronglyMeasurable[ℱ t] (fun ω ↦
          ∑ l : Fin m, continuousZeroAfterMod (caratheodoryGridPt T n k)
            ((hB.coord_isFilteredPreBrownianReal l).itoIntegral
              (fun s ω' ↦ (Set.Ioc (caratheodoryGridPt T n k)
                (caratheodoryGridPt T n (k + 1))).indicator
                (fun s' ↦ caratheodoryTruncSigma R σ s'
                  (caratheodoryStage hB T b σ x₀ R n k (caratheodoryGridPt T n k) ω') i l) s))
            t ω) := by
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦ ?_
        have hH := brownianIntegrable_step (P := P) hreg hR hball
          (caratheodoryGridPt_le_of_le hn hk) (hprev (caratheodoryGridPt T n k)) i l
        have hW := hB.coord_isFilteredPreBrownianReal l
        have hind := continuousZeroAfterMod_indist
          (hW.ae_continuous_itoIntegral (hB_cont l) hH)
          (itoIntegral_indicator_Ioc_zero_le hW (hB_cont l) hH)
        exact hℱ.stronglyMeasurable_of_ae_eq
          ((hW.isStronglyPredictable_itoIntegral (hB_cont l) hH).stronglyAdapted t)
          (hind.ae_eq_eval t)
      exact (h1.add h2).add h3
    let _ : MeasurableSpace Ω := ℱ t
    exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      (measurable_pi_iff.mpr fun i ↦ (hcoord i).measurable).stronglyMeasurable

/-- The Carathéodory approximation is strongly `ℱ`-adapted under the usual conditions. -/
lemma stronglyAdapted_caratheodoryApprox
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) :
    StronglyAdapted ℱ (caratheodoryApprox hB T b σ x₀ R n) :=
  stronglyAdapted_caratheodoryStage hℱ hB hB_cont hreg hR hball x₀ hn le_rfl

/-- The Carathéodory approximation is `ℱ`-adapted under the usual conditions. -/
lemma adapted_caratheodoryApprox
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) :
    Adapted ℱ (caratheodoryApprox hB T b σ x₀ R n) :=
  (stronglyAdapted_caratheodoryApprox hℱ hB hB_cont hreg hR hball x₀ hn).adapted

/-- The continuous Carathéodory approximation is strongly `ℱ`-predictable. -/
lemma isStronglyPredictable_caratheodoryApprox
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) :
    IsStronglyPredictable ℱ (caratheodoryApprox hB T b σ x₀ R n) :=
  (stronglyAdapted_caratheodoryApprox hℱ hB hB_cont hreg hR hball
    x₀ hn).isStronglyPredictable_of_continuous
    (continuous_caratheodoryApprox hB hreg hR hball x₀ hn)

/-- The left-continuous delayed Carathéodory process is strongly `ℱ`-predictable. -/
lemma isStronglyPredictable_caratheodoryDelay
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hT : 0 < T)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) :
    IsStronglyPredictable ℱ (caratheodoryDelay hB T b σ x₀ R n) := by
  have had : StronglyAdapted ℱ (caratheodoryDelay hB T b σ x₀ R n) := fun s ↦
    (stronglyAdapted_caratheodoryApprox hℱ hB hB_cont hreg hR hball x₀ hn
      (caratheodoryGridFloor T n s)).mono (ℱ.mono (caratheodoryGridFloor_le T n s))
  exact had.isStronglyPredictable_of_isLeftContinuous fun ω ↦
    isLeftContinuous_caratheodoryGridFloor hT hn
      (fun t ↦ caratheodoryApprox hB T b σ x₀ R n t ω)

/-- Each stopped delayed truncated dispersion entry is Brownian `L²`-integrable. -/
lemma brownianIntegrable_sigma_caratheodoryDelay
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hT : 0 < T)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) (i : Fin d) (k : Fin m) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then
        caratheodoryTruncSigma R σ s (caratheodoryDelay hB T b σ x₀ R n s ω) i k else 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hdel := isStronglyPredictable_caratheodoryDelay hℱ hB hB_cont hT hreg hR hball x₀ hn
  have hcomp : Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ caratheodoryTruncSigma R σ p.1
        (caratheodoryDelay hB T b σ x₀ R n p.1 p.2) i k) :=
    ((measurable_pi_apply k).comp
      ((measurable_pi_apply i).comp (measurable_uncurry_caratheodoryTruncSigma hreg hR))).comp
      (ℱ.measurable_fst_predictable.prodMk hdel.measurable)
  refine brownianIntegrable_of_sq_le_Icc hball
    (hcomp.isStronglyPredictable_ite_zero measurableSet_Iic) ?_
    (fun _ hs _ ↦ ite_eq_right hs.not_ge)
  intro s hs ω
  rw [ite_eq_left hs]
  exact sq_caratheodoryTruncSigma_le hreg hR hs _ i k

/-- Pathwise integrability of the delayed truncated drift on `[0, T]`. -/
lemma ae_integrable_drift_caratheodoryDelay
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hT : 0 < T)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    IntegrableOn (fun s ↦ caratheodoryTruncDrift R b s
      (caratheodoryDelay hB T b σ x₀ R n s ω)) (Set.Icc 0 T) nnvolume := by
  have hlc : IsLeftContinuous (fun s ↦ caratheodoryDelay hB T b σ x₀ R n s ω) :=
    isLeftContinuous_caratheodoryGridFloor hT hn
      (fun t ↦ caratheodoryApprox hB T b σ x₀ R n t ω)
  have hf_meas : Measurable (fun s ↦ caratheodoryTruncDrift R b s
      (caratheodoryDelay hB T b σ x₀ R n s ω)) :=
    (measurable_uncurry_caratheodoryTruncDrift hreg hR).comp
      (measurable_id.prodMk hlc.measurable)
  exact hball.mono' hf_meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦
      norm_caratheodoryTruncDrift_le hreg hR hs.2 _)

/-! ### 5. Exact Semimartingale Representation -/

private lemma brownianIntegrable_finsetSum {ι : Type*} (S : Finset ι)
    (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ j ∈ S, BrownianIntegrable ℱ P (H j)) :
    BrownianIntegrable ℱ P (fun s ω ↦ ∑ j ∈ S, H j s ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
  | @insert a s ha ih =>
    have heq : (fun u ω ↦ ∑ j ∈ insert a s, H j u ω) =
        H a + fun u ω ↦ ∑ j ∈ s, H j u ω := by ext u ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hH j (Finset.mem_insert_of_mem hj))

private lemma itoIntegral_finset_sum_indist {ι : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (S : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ j ∈ S, BrownianIntegrable ℱ P (H j)) :
    hW.itoIntegral (fun s ω ↦ ∑ j ∈ S, H j s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ j ∈ S, hW.itoIntegral (H j) t ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := rfl
    simpa [h0] using hW.itoIntegral_zero_indist hc
  | @insert a s ha ih =>
    have heq : (fun u ω ↦ ∑ j ∈ insert a s, H j u ω) =
        H a + fun u ω ↦ ∑ j ∈ s, H j u ω := by ext u ω; exact Finset.sum_insert ha
    rw [heq]
    refine (hW.itoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s))
      (brownianIntegrable_finsetSum s H fun j hj ↦
        hH j (Finset.mem_insert_of_mem hj))).trans ?_
    filter_upwards [ih fun j hj ↦ hH j (Finset.mem_insert_of_mem hj)] with ω hω t
    simp [Finset.sum_insert ha, hω t]

private lemma setIntegral_Ioc_partition_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {f : ℝ≥0 → E}
    (hf : IntegrableOn f (Set.Icc 0 T) nnvolume) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ k ≤ n, ∫ s in Set.Ioc 0 (min t (caratheodoryGridPt T n k)), f s ∂nnvolume =
      ∑ j ∈ Finset.range k,
        ∫ s in Set.Ioc (caratheodoryGridPt T n j) (min t (caratheodoryGridPt T n (j + 1))),
          f s ∂nnvolume := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
    by_cases htk : t ≤ caratheodoryGridPt T n k
    · rw [min_eq_left (htk.trans (caratheodoryGridPt_mono T n (Nat.le_succ k))),
        min_eq_left htk, Set.Ioc_eq_empty (not_lt.mpr htk),
        Measure.restrict_empty, integral_zero_measure, add_zero]
    · have hkt : caratheodoryGridPt T n k ≤ t := (lt_of_not_ge htk).le
      have hle : caratheodoryGridPt T n k ≤ min t (caratheodoryGridPt T n (k + 1)) :=
        le_min hkt (caratheodoryGridPt_mono T n (Nat.le_succ k))
      rw [min_eq_right hkt, ← Set.Ioc_union_Ioc_eq_Ioc zero_le hle,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      · exact hf.mono_set fun s hs ↦
          ⟨zero_le, hs.2.trans (caratheodoryGridPt_le_of_le hn (Nat.le_of_succ_le hk))⟩
      · exact hf.mono_set fun s hs ↦ ⟨zero_le, hs.2.trans ((min_le_left _ _).trans ht)⟩

/-- Almost-sure `L²` Itô integral representation of `caratheodoryApprox` on `[0, T]`. -/
lemma caratheodoryApprox_ae_eq
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hT : 0 < T)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      caratheodoryApprox hB T b σ x₀ R n t ω i =
        x₀ i +
        (∫ s in Set.Icc 0 t,
          caratheodoryTruncDrift R b s (caratheodoryDelay hB T b σ x₀ R n s ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ if s ≤ T then
            caratheodoryTruncSigma R σ s
              (caratheodoryDelay hB T b σ x₀ R n s ω') i k else 0) t ω := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X := caratheodoryApprox hB T b σ x₀ R n
  let Xd := caratheodoryDelay hB T b σ x₀ R n
  have hstage_eq : ∀ j < n, ∀ ω,
      caratheodoryStage hB T b σ x₀ R n j (caratheodoryGridPt T n j) ω =
        X (caratheodoryGridPt T n j) ω := fun j hj ω ↦
    (caratheodoryStage_eq_of_le hB T b σ x₀ R n hj.le le_rfl ω).symm
  have hmod_indist : ∀ (i : Fin d) (l : Fin m),
      (fun t ω ↦ ∑ j ∈ Finset.range n,
        continuousZeroAfterMod (caratheodoryGridPt T n j)
          ((hB.coord_isFilteredPreBrownianReal l).itoIntegral
            (fun s ω' ↦ (Set.Ioc (caratheodoryGridPt T n j)
              (caratheodoryGridPt T n (j + 1))).indicator
              (fun s' ↦ caratheodoryTruncSigma R σ s'
                (caratheodoryStage hB T b σ x₀ R n j (caratheodoryGridPt T n j) ω') i l) s))
          t ω) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal l).itoIntegral
        (fun s ω' ↦ if s ≤ T then caratheodoryTruncSigma R σ s (Xd s ω') i l else 0) := by
    intro i l
    let hW := hB.coord_isFilteredPreBrownianReal l
    let Hstep : ℕ → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
      (Set.Ioc (caratheodoryGridPt T n j) (caratheodoryGridPt T n (j + 1))).indicator
        (fun s' ↦ caratheodoryTruncSigma R σ s'
          (caratheodoryStage hB T b σ x₀ R n j (caratheodoryGridPt T n j) ω') i l) s
    have hHstep : ∀ j ∈ Finset.range n, BrownianIntegrable ℱ P (Hstep j) := fun j hj ↦ by
      have hjn : j < n := Finset.mem_range.mp hj
      exact brownianIntegrable_step (P := P) hreg hR hball
        (caratheodoryGridPt_le_of_le hn (Nat.succ_le_of_lt hjn))
        (stronglyAdapted_caratheodoryStage hℱ hB hB_cont hreg hR hball x₀ hn hjn.le _) i l
    have h1 : (fun t ω ↦ ∑ j ∈ Finset.range n,
        continuousZeroAfterMod (caratheodoryGridPt T n j) (hW.itoIntegral (Hstep j)) t ω) ≡ᵐ[P]
        (fun t ω ↦ ∑ j ∈ Finset.range n, hW.itoIntegral (Hstep j) t ω) := by
      have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j hj ↦
        continuousZeroAfterMod_indist (hW.ae_continuous_itoIntegral (hB_cont l) (hHstep j hj))
          (itoIntegral_indicator_Ioc_zero_le hW (hB_cont l) (hHstep j hj))
      filter_upwards [hall] with ω hω t
      exact Finset.sum_congr rfl fun j hj ↦ hω j hj t
    have h2 := (itoIntegral_finset_sum_indist hW (hB_cont l) (Finset.range n) Hstep hHstep).symm
    have hHfull := brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg hR hball
      x₀ hn i l
    have h3 : hW.itoIntegral (fun s ω' ↦ ∑ j ∈ Finset.range n, Hstep j s ω') ≡ᵐ[P]
        hW.itoIntegral (fun s ω' ↦ if s ≤ T then
          caratheodoryTruncSigma R σ s (Xd s ω') i l else 0) := by
      refine (hW.itoIntegral_congr_indist (hB_cont l) hHfull
        (brownianIntegrable_finsetSum (Finset.range n) Hstep hHstep).isStronglyPredictable ?_).symm
      intro S
      have hnull : ((timeMeasure S).prod P) ({0} ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω'⟩ hp
      have hs0 : 0 < s := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩
      dsimp only [Function.uncurry]; symm
      by_cases hsT : s ≤ T
      · rw [ite_eq_left hsT]
        have hidx_lt : caratheodoryGridIdx T n s < n := caratheodoryGridIdx_lt hn s
        rw [Finset.sum_eq_single (caratheodoryGridIdx T n s)]
        · simp only [Hstep, Set.indicator_of_mem (mem_Ioc_caratheodoryGridPt hT hn hs0 hsT),
            hstage_eq _ hidx_lt ω', X, caratheodoryDelay_apply, caratheodoryGridFloor_def]
        · intro j hj hne
          exact Set.indicator_of_notMem (fun hjmem ↦
            hne (caratheodoryGridIdx_eq_of_mem_Ioc hT hn (Finset.mem_range.mp hj) hjmem).symm) _
        · intro hnot; exact absurd (Finset.mem_range.mpr hidx_lt) hnot
      · rw [ite_eq_right hsT]
        refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hmem ↦ hsT ?_) _
        exact hmem.2.trans
          (caratheodoryGridPt_le_of_le hn (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    exact h1.trans (h2.trans h3)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun l ↦ hmod_indist i l] with ω hω t ht i
  change caratheodoryStage hB T b σ x₀ R n n t ω i = _
  rw [caratheodoryStage_expand hB T b σ x₀ R n n t ω i,
    Finset.sum_congr rfl fun l _ ↦ hω i l t]
  congr 2
  have hdrift_int : IntegrableOn
      (fun s ↦ caratheodoryTruncDrift R b s (Xd s ω) i) (Set.Icc 0 T) nnvolume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      (ae_integrable_drift_caratheodoryDelay hB hT hreg hR hball x₀ hn ω)
  have hpart : ∫ s in Set.Icc (0 : ℝ≥0) t,
      caratheodoryTruncDrift R b s (Xd s ω) i ∂nnvolume =
      ∑ j ∈ Finset.range n,
        ∫ s in Set.Ioc (caratheodoryGridPt T n j) (min t (caratheodoryGridPt T n (j + 1))),
          caratheodoryTruncDrift R b s (Xd s ω) i ∂nnvolume := by
    rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ := nnvolume) (a := (0 : ℝ≥0)) (b := t)).symm]
    simpa [min_eq_left (ht.trans_eq (caratheodoryGridPt_self hn).symm)] using
      setIntegral_Ioc_partition_sum hn hdrift_int ht n le_rfl
  rw [hpart]
  refine Finset.sum_congr rfl fun j hj ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hfl := caratheodoryGridFloor_eq_of_mem_Ioc hT hn hjn ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  rw [hstage_eq j hjn ω]
  simp only [X, Xd, caratheodoryDelay_apply, hfl]

/-- Simultaneous almost-sure localized Itô representation of `caratheodoryApprox` on `[0, T]`. -/
lemma caratheodoryApprox_localIto_ae_eq
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hT : 0 < T)
    (hreg : IsCaratheodoryCoeff T b σ) {R : ℝ} (hR : 0 ≤ R)
    (hball : IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) (i : Fin d) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (caratheodoryApprox hB T b σ x₀ R n t ω).ofLp i =
        (caratheodoryApprox hB T b σ x₀ R n 0 ω).ofLp i +
        multiLocalItoIntegral hB (fun k s ω' ↦ if s ≤ T then
          caratheodoryTruncSigma R σ s
            (caratheodoryDelay hB T b σ x₀ R n s ω') i k else 0) t ω +
        ∫ s in Set.Iic t,
          caratheodoryTruncDrift R b s (caratheodoryDelay hB T b σ x₀ R n s ω) i ∂nnvolume := by
  have hloc : ∀ k : Fin m,
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ if s ≤ T then
          caratheodoryTruncSigma R σ s
            (caratheodoryDelay hB T b σ x₀ R n s ω') i k else 0) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun s ω' ↦ if s ≤ T then
          caratheodoryTruncSigma R σ s
            (caratheodoryDelay hB T b σ x₀ R n s ω') i k else 0) := fun k ↦
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_indist (hB_cont k)
      (brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg hR hball x₀ hn i k)
  filter_upwards [caratheodoryApprox_ae_eq hℱ hB hB_cont hT hreg hR hball x₀ hn,
    ae_all_iff.mpr hloc] with ω hω hlocω t ht
  have hIic : Set.Iic t = Set.Icc (0 : ℝ≥0) t := by ext s; simp
  rw [caratheodoryApprox_zero, multiLocalItoIntegral_apply,
    Finset.sum_congr rfl fun k _ ↦ hlocω k t, hIic]
  linarith [hω t ht i]

/-! ### 6. Uniform-in-$R'$ Stopped $L^1$ Delay Modulus -/

private lemma exists_delta_setIntegral_Ioc_le {T : ℝ≥0} {M : ℝ≥0 → ℝ}
    (hM_int : IntegrableOn M (Set.Icc 0 T) nnvolume)
    (hM_nn : ∀ s ≤ T, 0 ≤ M s) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ≥0, a ≤ b → b ≤ T → (b : ℝ) - a < δ →
      ∫ u in Set.Ioc a b, M u ∂nnvolume ≤ η := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ∫ u in Set.Ioc (0 : ℝ) x, M u.toNNReal)
      (Set.Icc (0 : ℝ) (T : ℝ)) := by
    simpa using intervalIntegral.continuousOn_primitive (integrableOn_toNNReal (a :=
      0) hM_int le_rfl)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η hη
  refine ⟨δ, hδ, fun a b hab hbT hba ↦ ?_⟩
  have hd : dist (b : ℝ) (a : ℝ) < δ := by
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
  have hlt := hdist (b : ℝ) ⟨b.coe_nonneg, NNReal.coe_le_coe.mpr hbT⟩
    (a : ℝ) ⟨a.coe_nonneg, NNReal.coe_le_coe.mpr (hab.trans hbT)⟩ hd
  rw [Real.dist_eq] at hlt
  have hsub_eq : (∫ u in Set.Ioc (0 : ℝ) (b : ℝ), M u.toNNReal) -
      (∫ u in Set.Ioc (0 : ℝ) (a : ℝ), M u.toNNReal) = ∫ u in Set.Ioc a b, M u ∂nnvolume := by
    simp only [← NNReal.coe_zero, ← setIntegral_Ioc_nnvolume_eq_real]
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hab,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hM_int.mono_set fun s hs ↦ ⟨zero_le, hs.2.trans (hab.trans hbT)⟩)
        (hM_int.mono_set fun s hs ↦ ⟨zero_le, hs.2.trans hbT⟩)]
    ring
  rw [hsub_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    hM_nn s (hs.2.trans hbT))] at hlt
  exact hlt.le

private lemma integral_sq_itoIntegral_sub_eq_Ioc [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {a s : ℝ≥0} (has : a ≤ s) :
    ∫ ω, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ^ 2 ∂P =
      ∫ p, (H p.1 p.2) ^ 2 ∂((nnvolume.restrict (Set.Ioc a s)).prod P) := by
  rw [hW.integral_sq_itoIntegral_sub hc hH has]
  have htm : timeMeasure s = timeMeasure a + nnvolume.restrict (Set.Ioc a s) := by
    rw [timeMeasure_def, timeMeasure_def, ← nnvolume_def,
      ← Set.Ioc_union_Ioc_eq_Ioc zero_le has,
      Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hprod : (timeMeasure s).prod P =
      (timeMeasure a).prod P + (nnvolume.restrict (Set.Ioc a s)).prod P := by
    rw [htm, Measure.add_prod]
  have hint_s : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure s).prod P) := by
    have hm := hH.memLp s
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hm
    exact hm.integrable_sq
  rw [hprod, integral_add_measure
    (hint_s.mono_measure (by rw [hprod]; exact Measure.le_add_right le_rfl))
    (hint_s.mono_measure (by rw [hprod]; exact Measure.le_add_left le_rfl))]
  ring

private lemma integral_norm_le_sqrt_integral_sq {E : Type*} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (f ω))
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (by simpa [ENNReal.ofReal_ofNat] using hf.norm)
    (by simpa [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P))
  have hsq := pow_le_pow_left₀
    (integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg (f ω)) zero_le_one) h1 2
  rw [mul_pow] at hsq
  have hr1 : ((∫ ω, ‖f ω‖ ^ 2 ∂P) ^ (2 : ℝ)⁻¹) ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hcs : (∫ ω, ‖f ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    simpa [one_div, hr1, mul_one] using hsq
  exact Real.le_sqrt_of_sq_le hcs

/-- **Uniform-in-$R'$ stopped $L^1$ delay modulus**: for any radius $R > 0$ and tolerance
$\varepsilon > 0$, there exists $N \ge 1$ such that for all $n \ge N$, all truncation radii
$R' \ge R$, and all $s \in [0, T]$, the stopped $L^1$ distance between
$X^{(R', n)}_s$ and $\tilde X^{(R', n)}_s$ up to `exitBallTime X R` is at most $\varepsilon$. -/
theorem exists_nat_integral_stopped_delay_le
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hT : 0 < T)
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R > 0, IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ R' : ℝ, R ≤ R' → ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
      let X := caratheodoryApprox hB T b σ x₀ R' n
      let Xd := caratheodoryDelay hB T b σ x₀ R' n
      let τ := exitBallTime X R
      ∫ ω, (if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0) ∂P ≤ ε := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let M : ℝ≥0 → ℝ := caratheodoryBallSup b σ R
  have hM_int : IntegrableOn M (Set.Icc 0 T) nnvolume := hball R hR
  have hM_nn : ∀ s ≤ T, 0 ≤ M s := fun s hs ↦ by
    linarith [caratheodoryTrunc_norm_add_frobeniusSq_le hreg hR.le hs 0,
      norm_nonneg (caratheodoryTruncDrift R b s 0),
      sdeFrobeniusSq_nonneg (caratheodoryTruncSigma R σ s 0)]
  let η : ℝ := min (ε / 2) ((ε / 2) ^ 2 / ((m : ℝ) + 1))
  have hη : 0 < η := lt_min (half_pos hε) (div_pos (sq_pos_of_pos (half_pos hε)) (by positivity))
  obtain ⟨δ, hδ, hδ_int⟩ := exists_delta_setIntegral_Ioc_le hM_int hM_nn hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((T : ℝ) / δ)
  refine ⟨max N₀ 1, le_max_right _ _, fun n hn R' hRR' s hs ↦ ?_⟩
  dsimp only
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hR' : 0 < R' := lt_of_lt_of_le hR hRR'
  have hball' := hball R' hR'
  let X := caratheodoryApprox hB T b σ x₀ R' n
  let Xd := caratheodoryDelay hB T b σ x₀ R' n
  let τ := exitBallTime X R
  by_cases hs0 : s = 0
  · subst hs0; simp [caratheodoryDelay_apply, hε.le]
  · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
    let a : ℝ≥0 := caratheodoryGridFloor T n s
    have has_lt : a < s := caratheodoryGridFloor_lt hT hn_pos hs_pos
    have has : a ≤ s := has_lt.le
    have hδM : ∫ u in Set.Ioc a s, M u ∂nnvolume ≤ η := by
      refine hδ_int a s has hs.2 (lt_of_le_of_lt (sub_caratheodoryGridFloor_le hT hn_pos hs.2) ?_)
      have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hn
      have hn_pos' : (0 : ℝ) < n := by exact_mod_cast hn_pos
      rw [div_lt_iff₀ hn_pos']
      have hTlt : (T : ℝ) < δ * (N₀ : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN₀
      nlinarith
    have hX_cont := continuous_caratheodoryApprox hB hreg hR'.le hball' x₀ hn_pos
    have hX_ad := adapted_caratheodoryApprox hℱ hB hB_cont hreg hR'.le hball' x₀ hn_pos
    have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_exitBallTime hX_ad hX_cont R
    let H : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k u ω ↦
      if u ≤ T then caratheodoryTruncSigma R' σ u (Xd u ω) i k else 0
    have hH : ∀ i k, BrownianIntegrable ℱ P (H i k) := fun i k ↦
      brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg hR'.le hball' x₀ hn_pos i k
    let Hτ : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k u ω ↦
      if (u : WithTop ℝ≥0) ≤ τ ω then H i k u ω else 0
    have hHτ : ∀ i k, BrownianIntegrable ℱ P (Hτ i k) := fun i k ↦ (hH i k).ite_le hτ_st
    let J : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k ↦
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral (Hτ i k)
    let Minc : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      WithLp.toLp 2 fun i : Fin d ↦ ∑ k : Fin m, (J i k s ω - J i k a ω)
    have hstop : ∀ i k,
        stoppedProcess ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H i k)) τ ≡ᵐ[P]
          J i k := fun i k ↦
      (hB.coord_isFilteredPreBrownianReal k).stoppedProcess_itoIntegral_indist (hB_cont k)
        (hH i k) hτ_st
    have hJ_memLp : ∀ i k, MemLp (fun ω ↦ J i k s ω - J i k a ω) 2 P := fun i k ↦
      ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k) (hHτ i k) s).sub
        ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k) (hHτ i k) a)
    have hMinc_norm : (fun ω ↦ ‖Minc ω‖ ^ 2) =
        fun ω ↦ ∑ i : Fin d, (∑ k : Fin m, (J i k s ω - J i k a ω)) ^ 2 := by
      ext ω; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Minc, Real.norm_eq_abs, sq_abs]
    have hMinc_memLp : MemLp Minc 2 P := by
      have hcoord : ∀ i : Fin d, MemLp (fun ω ↦ ∑ k : Fin m, (J i k s ω - J i k a ω)) 2 P :=
        fun i ↦ memLp_finsetSum Finset.univ fun k _ ↦ hJ_memLp i k
      have hsm : AEStronglyMeasurable Minc P :=
        (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
          (aemeasurable_pi_iff.mpr fun i ↦
            (hcoord i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hsm, hMinc_norm]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable_sq
    have hpw : ∀ᵐ ω ∂P,
        (if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0) ≤
          (∫ u in Set.Ioc a s, M u ∂nnvolume) + ‖Minc ω‖ := by
      filter_upwards [caratheodoryApprox_ae_eq hℱ hB hB_cont hT hreg hR'.le hball' x₀ hn_pos,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hstop i k] with ω hω hstopω
      by_cases hst : (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left hst]
        have hdrift_int : IntegrableOn
            (fun u ↦ caratheodoryTruncDrift R' b u (Xd u ω)) (Set.Icc 0 T) nnvolume :=
          ae_integrable_drift_caratheodoryDelay hB hT hreg hR'.le hball' x₀ hn_pos ω
        let D : EuclideanSpace ℝ (Fin d) :=
          ∫ u in Set.Ioc a s, caratheodoryTruncDrift R' b u (Xd u ω) ∂nnvolume
        have hdecomp : X s ω - Xd s ω = D + Minc ω := by
          ext i
          have hIcc_diff :
              (∫ u in Set.Icc 0 s, caratheodoryTruncDrift R' b u (Xd u ω) i ∂nnvolume) -
              (∫ u in Set.Icc 0 a, caratheodoryTruncDrift R' b u (Xd u ω) i ∂nnvolume) =
              ∫ u in Set.Ioc a s, caratheodoryTruncDrift R' b u (Xd u ω) i ∂nnvolume := by
            have hdi : IntegrableOn (fun u ↦ caratheodoryTruncDrift R' b u (Xd u ω) i)
                (Set.Icc 0 T) nnvolume :=
              (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hdrift_int
            have hdisj : Disjoint (Set.Icc (0 : ℝ≥0) a) (Set.Ioc a s) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
            rw [← Set.Icc_union_Ioc_eq_Icc zero_le has,
              setIntegral_union hdisj measurableSet_Ioc
                (hdi.mono_set fun u (hu : u ∈ Set.Icc 0 a) ↦ ⟨zero_le, hu.2.trans (has.trans hs.2)⟩)
                (hdi.mono_set fun u (hu : u ∈ Set.Ioc a s) ↦ ⟨zero_le, hu.2.trans hs.2⟩)]
            ring
          have hDi : D i = ∫ u in Set.Ioc a s,
              caratheodoryTruncDrift R' b u (Xd u ω) i ∂nnvolume := by
            simpa [D] using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
              (hdrift_int.mono_set fun u (hu : u ∈ Set.Ioc a s) ↦ ⟨zero_le, hu.2.trans hs.2⟩)).symm
          have hsum_sub :
              (∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H i k) s ω) -
              (∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H i k) a ω) =
              ∑ k : Fin m, (J i k s ω - J i k a ω) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hs' := hstopω i k s; have ha' := hstopω i k a
            rw [stoppedProcess_eq_of_le hst] at hs'
            rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr has).trans hst)] at ha'
            rw [hs', ha']
          change X s ω i - X a ω i = D i + ∑ k : Fin m, (J i k s ω - J i k a ω)
          rw [hω s hs.2 i, hω a (has.trans hs.2) i, hDi, ← hIcc_diff]
          linarith [hsum_sub]
        have hD_le : ‖D‖ ≤ ∫ u in Set.Ioc a s, M u ∂nnvolume := by
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
            (hdrift_int.mono_set fun u (hu : u ∈ Set.Ioc a s) ↦ ⟨zero_le, hu.2.trans hs.2⟩).norm
            (hM_int.mono_set fun u (hu : u ∈ Set.Ioc a s) ↦ ⟨zero_le, hu.2.trans hs.2⟩)
            measurableSet_Ioc fun u hu ↦ ?_)
          have hfl := caratheodoryGridFloor_eq_of_mem_Ioc_self hT hn_pos hs_pos hs.2 hu
          have hnorm_a : ‖X a ω‖ ≤ R :=
            (norm_lt_of_lt_exitBallTime (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr has_lt) hst)).le
          have hXd_eq : Xd u ω = X a ω := by simp [X, Xd, caratheodoryDelay_apply, hfl, a]
          rw [hXd_eq, caratheodoryTruncDrift_eq_of_norm_le (hnorm_a.trans hRR')]
          linarith [le_caratheodoryBallSup hreg (hu.2.trans hs.2) hnorm_a,
            sdeFrobeniusSq_nonneg (σ u (X a ω))]
        exact (by rw [hdecomp] : ‖X s ω - Xd s ω‖ = ‖D + Minc ω‖).trans_le
          ((norm_add_le _ _).trans (add_le_add hD_le le_rfl))
      · rw [ite_eq_right hst]
        exact add_nonneg (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          hM_nn u (hu.2.trans hs.2)) (norm_nonneg _)
    have hlhs_meas : AEStronglyMeasurable
        (fun ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0) P := by
      have hset : MeasurableSet {ω : Ω | (s : WithTop ℝ≥0) ≤ τ ω} :=
        measurableSet_le measurable_const (measurable_exitBallTime
          (fun t ↦ (hX_ad t).mono (ℱ.le t) le_rfl) hX_cont R)
      exact ((((hX_ad s).mono (ℱ.le s) le_rfl).sub
        ((hX_ad a).mono (ℱ.le a) le_rfl)).norm.ite hset measurable_const).aestronglyMeasurable
    have hL2_Minc : ∫ ω, ‖Minc ω‖ ^ 2 ∂P ≤ (m : ℝ) * ∫ u in Set.Ioc a s, M u ∂nnvolume := by
      rw [hMinc_norm, integral_finsetSum Finset.univ fun i _ ↦
        (memLp_finsetSum Finset.univ fun k _ ↦ hJ_memLp i k).integrable_sq]
      let μ := (nnvolume.restrict (Set.Ioc a s)).prod P
      have hint_Hτ : ∀ i k, Integrable (fun p : ℝ≥0 × Ω ↦ (Hτ i k p.1 p.2) ^ 2) μ := fun i k ↦ by
        have hm := (hHτ i k).memLp s
        rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
        exact hm.integrable_sq.mono_measure (Measure.prod_mono
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl) le_rfl)
      calc ∑ i : Fin d, ∫ ω, (∑ k : Fin m, (J i k s ω - J i k a ω)) ^ 2 ∂P
          ≤ ∑ i : Fin d, ∫ ω, (m : ℝ) * ∑ k : Fin m, (J i k s ω - J i k a ω) ^ 2 ∂P :=
            Finset.sum_le_sum fun i _ ↦ integral_mono
              ((memLp_finsetSum Finset.univ fun k _ ↦ hJ_memLp i k).integrable_sq)
              ((integrable_finsetSum Finset.univ fun k _ ↦
                (hJ_memLp i k).integrable_sq).const_mul _)
              fun ω ↦ by
                simpa [Fintype.card_fin] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                  (fun _ : Fin m ↦ (1 : ℝ)) (fun k ↦ J i k s ω - J i k a ω)
        _ = (m : ℝ) * ∑ i : Fin d, ∑ k : Fin m, ∫ ω, (J i k s ω - J i k a ω) ^ 2 ∂P := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
              (hJ_memLp i k).integrable_sq]
        _ = (m : ℝ) * ∫ p, (∑ i : Fin d, ∑ k : Fin m, (Hτ i k p.1 p.2) ^ 2) ∂μ := by
            congr 1
            rw [integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun k _ ↦ hint_Hτ i k]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun k _ ↦ hint_Hτ i k]
            exact Finset.sum_congr rfl fun k _ ↦
              integral_sq_itoIntegral_sub_eq_Ioc (hB.coord_isFilteredPreBrownianReal k)
                (hB_cont k) (hHτ i k) has
        _ ≤ (m : ℝ) * ∫ u in Set.Ioc a s, M u ∂nnvolume := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
            have hM_prod : Integrable (fun p : ℝ≥0 × Ω ↦ M p.1 * (1 : ℝ)) μ :=
              (hM_int.mono_set fun u (hu : u ∈ Set.Ioc a s) ↦
                ⟨zero_le, hu.2.trans hs.2⟩).mul_prod (integrable_const (1 : ℝ))
            have hsum_int : Integrable (fun p : ℝ≥0 × Ω ↦
                ∑ i : Fin d, ∑ k : Fin m, (Hτ i k p.1 p.2) ^ 2) μ :=
              integrable_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum Finset.univ fun k _ ↦ hint_Hτ i k
            have hae_p : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ∈ Set.Ioc a s :=
              (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
                ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦
                  Filter.Eventually.of_forall fun _ ↦ hu)
            calc ∫ p, (∑ i : Fin d, ∑ k : Fin m, (Hτ i k p.1 p.2) ^ 2) ∂μ
                ≤ ∫ p, M p.1 * (1 : ℝ) ∂μ := by
                  refine integral_mono_ae hsum_int hM_prod (hae_p.mono fun ⟨u, ω⟩ hu ↦ ?_)
                  dsimp only; rw [mul_one]
                  by_cases hut : (u : WithTop ℝ≥0) ≤ τ ω
                  · have hfl := caratheodoryGridFloor_eq_of_mem_Ioc_self hT hn_pos hs_pos hs.2 hu
                    have hnorm_a : ‖X a ω‖ ≤ R := (norm_lt_of_lt_exitBallTime
                      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hu.1) hut)).le
                    have hXd_eq : Xd u ω = X a ω := by simp [X, Xd, caratheodoryDelay_apply, hfl, a]
                    have hsum_eq : ∑ i : Fin d, ∑ k : Fin m, (Hτ i k u ω) ^ 2 =
                        sdeFrobeniusSq (σ u (X a ω)) := by
                      rw [sdeFrobeniusSq_def]
                      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                      simp only [Hτ, H, ite_eq_left hut, ite_eq_left (hu.2.trans hs.2), hXd_eq,
                        caratheodoryTruncSigma_eq_of_norm_le (hnorm_a.trans hRR')]
                    rw [hsum_eq]
                    linarith [le_caratheodoryBallSup hreg (hu.2.trans hs.2) hnorm_a,
                      norm_nonneg (b u (X a ω))]
                  · rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
                      simp only [Hτ, ite_eq_right hut, zero_pow two_ne_zero]]
                    exact hM_nn u (hu.2.trans hs.2)
              _ = (∫ u in Set.Ioc a s, M u ∂nnvolume) * (∫ _ : Ω, (1 : ℝ) ∂P) :=
                  integral_prod_mul M (fun _ : Ω ↦ (1 : ℝ))
              _ = ∫ u in Set.Ioc a s, M u ∂nnvolume := by simp
    have hL1_Minc : ∫ ω, ‖Minc ω‖ ∂P ≤ Real.sqrt ((m : ℝ) * η) :=
      (integral_norm_le_sqrt_integral_sq hMinc_memLp).trans
        (Real.sqrt_le_sqrt (hL2_Minc.trans (mul_le_mul_of_nonneg_left hδM (Nat.cast_nonneg m))))
    have hrhs_int : Integrable (fun ω ↦ (∫ u in Set.Ioc a s, M u ∂nnvolume) + ‖Minc ω‖) P :=
      (integrable_const _).add (hMinc_memLp.integrable one_le_two).norm
    have hlhs_int : Integrable
        (fun ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0) P :=
      hrhs_int.mono' hlhs_meas <| hpw.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> [exact norm_nonneg _; exact le_rfl])]
        exact hω
    have hsqrt_le : Real.sqrt ((m : ℝ) * η) ≤ ε / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨(half_pos hε).le, ?_⟩
      have hm_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc (m : ℝ) * η ≤ (m : ℝ) * ((ε / 2) ^ 2 / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m)
        _ = ((m : ℝ) / ((m : ℝ) + 1)) * (ε / 2) ^ 2 := by ring
        _ ≤ 1 * (ε / 2) ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
        _ = (ε / 2) ^ 2 := one_mul _
    calc ∫ ω, (if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0) ∂P
        ≤ ∫ ω, ((∫ u in Set.Ioc a s, M u ∂nnvolume) + ‖Minc ω‖) ∂P :=
          integral_mono_ae hlhs_int hrhs_int hpw
      _ = (∫ u in Set.Ioc a s, M u ∂nnvolume) + ∫ ω, ‖Minc ω‖ ∂P := by
          rw [integral_add (integrable_const _) (hMinc_memLp.integrable one_le_two).norm]; simp
      _ ≤ η + Real.sqrt ((m : ℝ) * η) := add_le_add hδM hL1_Minc
      _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) hsqrt_le
      _ = ε := add_halves ε

end Scheme

end PaperLib.ProbabilityTheory
