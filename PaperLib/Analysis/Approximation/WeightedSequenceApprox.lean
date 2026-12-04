module

public import TauCeti.Topology.Order.DecreasingRearrangement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Basic.Countable.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.Rearrangement

/-!
# Weighted Sequence Spaces and Exact Coordinate $m$-Widths

This module formalizes sequence $\ell^p(\iota)$ quasi-norms, weighted sequence balls
$\Psi_{\ell^q}$, decreasing rearrangements of sequence weights, coordinate subspace and coordinate
projection $m$-widths, and individual best $m$-term approximation errors on countably infinite
index sets, proving the exact coordinate $m$-width formulas of Stepanets and Shidlich across all
exponent regimes.

## Main declarations

* `Approximation.seqLpNorm`: extended $\ell^p(\iota)$ functional on `ι → ℂ` for `p : ℝ≥0∞`.
* `Approximation.weightedSeqBall`: weighted sequence ball
  $\{x \in \mathbb{C}^\iota : \Psi_i = 0 \Rightarrow x_i = 0,\ \|x / \Psi\|_{\ell^q} \le 1\}$.
* `Approximation.seqDecreasingRearrangement`: $0$-indexed decreasing rearrangement
  $\bar{\Psi}_n$ of `i ↦ ‖Ψ i‖` via `TauCeti.decreasingRearrangement`.
* `Approximation.zeroOutFinset`, `Approximation.coordSubspaceSeqError`,
  `Approximation.coordProjSeqError`, `Approximation.coordSubspaceSeqWidth`,
  `Approximation.coordProjSeqWidth`, `Approximation.bestNTermSeqError`,
  `Approximation.bestNTermSeqClassError`: coordinate and nonlinear $m$-term errors and widths.
* `Approximation.coordSubspaceSeqError_eq_coordProjSeqError`,
  `Approximation.coordSubspaceSeqWidth_eq_coordProjSeqWidth`,
  `Approximation.bestNTermSeqError_eq_tsum`, `Approximation.bestNTermSeqError_top`:
  equivalence of coordinate subspace and coordinate projection errors/widths and rearrangement
  formulas for individual best $m$-term errors.
* `Approximation.iSup_coordProjSeqError_weightedSeqBall_of_le`,
  `Approximation.coordWidth_weightedSeqBall_of_le`, `Approximation.exists_topWeights_finset`,
  `Approximation.coordWidth_weightedSeqBall_of_lt`,
  `Approximation.iSup_coordSubspaceSeqError_eq_coordWidth_of_topWeights`,
  `Approximation.coordWidth_weightedSeqBall_top`: exact coordinate $m$-widths of weighted sequence
  balls for $0 < q \le p \le \infty$, $0 < p < q < \infty$, and $0 < p < q = \infty$.
-/

public section

open Filter Finset Topology
open scoped ENNReal NNReal

namespace Approximation

/-! ### 1. Sequence $\ell^p$ Functionals, Weighted Balls, and Widths -/

/-- Extended $\ell^p(\iota)$ quasi-norm on complex-valued families for `p : ℝ≥0∞`. -/
noncomputable def seqLpNorm {ι : Type*} (p : ℝ≥0∞) (x : ι → ℂ) : ℝ≥0∞ :=
  if p = 0 then 0
  else if p = ∞ then ⨆ i, ‖x i‖ₑ
  else (∑' i, ‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal)

theorem seqLpNorm_def {ι : Type*} (p : ℝ≥0∞) (x : ι → ℂ) :
    seqLpNorm p x =
      if p = 0 then 0
      else if p = ∞ then ⨆ i, ‖x i‖ₑ
      else (∑' i, ‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by rfl

@[simp, grind =]
theorem seqLpNorm_zero_exponent {ι : Type*} (x : ι → ℂ) : seqLpNorm 0 x = 0 := by
  simp [seqLpNorm_def]

@[simp, grind =]
theorem seqLpNorm_top {ι : Type*} (x : ι → ℂ) : seqLpNorm ∞ x = ⨆ i, ‖x i‖ₑ := by
  simp [seqLpNorm_def]

theorem seqLpNorm_eq_tsum {ι : Type*} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : ι → ℂ) :
    seqLpNorm p x = (∑' i, ‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  simp [seqLpNorm_def, hp0, hp]

/-- The weighted sequence unit ball
$\{x : \Psi_i = 0 \Rightarrow x_i = 0,\ \|x / \Psi\|_q \le 1\}$. -/
def weightedSeqBall {ι : Type*} (q : ℝ≥0∞) (Ψ : ι → ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, Ψ i = 0 → x i = 0) ∧ seqLpNorm q (fun i ↦ x i / Ψ i) ≤ 1}

theorem weightedSeqBall_def {ι : Type*} (q : ℝ≥0∞) (Ψ : ι → ℂ) :
    weightedSeqBall q Ψ =
      {x | (∀ i, Ψ i = 0 → x i = 0) ∧ seqLpNorm q (fun i ↦ x i / Ψ i) ≤ 1} := by rfl

@[simp, grind =]
theorem mem_weightedSeqBall_iff {ι : Type*} {q : ℝ≥0∞} {Ψ x : ι → ℂ} :
    x ∈ weightedSeqBall q Ψ ↔
      (∀ i, Ψ i = 0 → x i = 0) ∧ seqLpNorm q (fun i ↦ x i / Ψ i) ≤ 1 := by rfl

/-- Zero-indexed decreasing rearrangement of the coordinate moduli `i ↦ ‖Ψ i‖`. -/
noncomputable def seqDecreasingRearrangement {ι : Type*} (Ψ : ι → ℂ) (n : ℕ) : ℝ :=
  TauCeti.decreasingRearrangement (fun i ↦ ‖Ψ i‖) n

theorem seqDecreasingRearrangement_def {ι : Type*} (Ψ : ι → ℂ) (n : ℕ) :
    seqDecreasingRearrangement Ψ n = TauCeti.decreasingRearrangement (fun i ↦ ‖Ψ i‖) n := by rfl

/-- Zero out coordinates of `Ψ` belonging to a finite index set `γ`. -/
def zeroOutFinset {ι : Type*} [DecidableEq ι] (γ : Finset ι) (Ψ : ι → ℂ) (i : ι) : ℂ :=
  if i ∈ γ then 0 else Ψ i

theorem zeroOutFinset_def {ι : Type*} [DecidableEq ι] (γ : Finset ι) (Ψ : ι → ℂ) :
    zeroOutFinset γ Ψ = fun i ↦ if i ∈ γ then 0 else Ψ i := by rfl

@[simp, grind =]
theorem zeroOutFinset_apply {ι : Type*} [DecidableEq ι] (γ : Finset ι) (Ψ : ι → ℂ) (i : ι) :
    zeroOutFinset γ Ψ i = if i ∈ γ then 0 else Ψ i := by rfl

theorem zeroOutFinset_of_mem {ι : Type*} [DecidableEq ι] {γ : Finset ι} {i : ι} (hi : i ∈ γ)
    (Ψ : ι → ℂ) : zeroOutFinset γ Ψ i = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

theorem zeroOutFinset_of_notMem {ι : Type*} [DecidableEq ι] {γ : Finset ι} {i : ι} (hi : i ∉ γ)
    (Ψ : ι → ℂ) : zeroOutFinset γ Ψ i = Ψ i :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- Best $\ell^p$-error of approximating `x` from the coordinate subspace supported on `γ`. -/
noncomputable def coordSubspaceSeqError {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (γ : Finset ι) (x : ι → ℂ) : ℝ≥0∞ :=
  ⨅ (c : γ → ℂ), seqLpNorm p (fun i ↦ x i - if h : i ∈ γ then c ⟨i, h⟩ else 0)

theorem coordSubspaceSeqError_def {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (γ : Finset ι) (x : ι → ℂ) :
    coordSubspaceSeqError p γ x =
      ⨅ (c : γ → ℂ), seqLpNorm p (fun i ↦ x i - if h : i ∈ γ then c ⟨i, h⟩ else 0) := by rfl

/-- Coordinate projection $\ell^p$-error obtained by zeroing out the coordinates in `γ`. -/
noncomputable def coordProjSeqError {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (γ : Finset ι) (x : ι → ℂ) : ℝ≥0∞ :=
  seqLpNorm p (zeroOutFinset γ x)

theorem coordProjSeqError_def {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (γ : Finset ι) (x : ι → ℂ) :
    coordProjSeqError p γ x = seqLpNorm p (zeroOutFinset γ x) := by rfl

/-- Coordinate subspace $m$-width of a class `K` in $\ell^p(\iota)$. -/
noncomputable def coordSubspaceSeqWidth {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (K : Set (ι → ℂ)) : ℝ≥0∞ :=
  ⨅ (γ : {γ : Finset ι // γ.card = m}), ⨆ (x : K), coordSubspaceSeqError p γ.1 x.1

theorem coordSubspaceSeqWidth_def {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (K : Set (ι → ℂ)) :
    coordSubspaceSeqWidth p m K =
      ⨅ (γ : {γ : Finset ι // γ.card = m}), ⨆ (x : K), coordSubspaceSeqError p γ.1 x.1 := by rfl

/-- Coordinate projection $m$-width of a class `K` in $\ell^p(\iota)$. -/
noncomputable def coordProjSeqWidth {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (K : Set (ι → ℂ)) : ℝ≥0∞ :=
  ⨅ (γ : {γ : Finset ι // γ.card = m}), ⨆ (x : K), coordProjSeqError p γ.1 x.1

theorem coordProjSeqWidth_def {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (K : Set (ι → ℂ)) :
    coordProjSeqWidth p m K =
      ⨅ (γ : {γ : Finset ι // γ.card = m}), ⨆ (x : K), coordProjSeqError p γ.1 x.1 := by rfl

/-- Best $m$-term approximation error of `x` in $\ell^p(\iota)$. -/
noncomputable def bestNTermSeqError {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (x : ι → ℂ) : ℝ≥0∞ :=
  ⨅ (γ : {γ : Finset ι // γ.card ≤ m}), coordSubspaceSeqError p γ.1 x

theorem bestNTermSeqError_def {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (x : ι → ℂ) :
    bestNTermSeqError p m x =
      ⨅ (γ : {γ : Finset ι // γ.card ≤ m}), coordSubspaceSeqError p γ.1 x := by rfl

/-- Worst-case best $m$-term approximation error over a class `K` in $\ell^p(\iota)$. -/
noncomputable def bestNTermSeqClassError {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (K : Set (ι → ℂ)) : ℝ≥0∞ :=
  ⨆ (x : K), bestNTermSeqError p m x.1

theorem bestNTermSeqClassError_def {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0∞) (m : ℕ) (K : Set (ι → ℂ)) :
    bestNTermSeqClassError p m K = ⨆ (x : K), bestNTermSeqError p m x.1 := by rfl

/-! ### 2. Basic Properties of `seqLpNorm`, Weighted Balls, and Hölder Bounds -/

private lemma lt_exponent_props {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞) :
    p ≠ ∞ ∧ q ≠ 0 ∧ 0 < p.toReal ∧ 0 < q.toReal ∧ p.toReal < q.toReal := by
  have hp : p ≠ ∞ := ne_of_lt (lt_of_lt_of_le hpq le_top)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le hpq)
  exact ⟨hp, hq0, ENNReal.toReal_pos hp0 hp, ENNReal.toReal_pos hq0 hq,
    (ENNReal.toReal_lt_toReal hp hq).mpr hpq⟩

private theorem ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + ∑' i, f (k + i) = ∑' i, f i := by
  have h1 : ∑' n, (if n < k then f n else 0) = ∑ i ∈ Finset.range k, f i := by
    rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ by simp [by simpa using hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
  have h2 : ∑' n, (if n < k then 0 else f n) = ∑' i, f (k + i) := by
    have hsupp : Function.support (fun n ↦ if n < k then (0 : ℝ≥0∞) else f n) ⊆
        Set.range (fun i ↦ k + i) := fun n hn ↦ by
      by_contra hnot
      have hlt : n < k := by
        by_contra hge
        exact hnot ⟨n - k, Nat.add_sub_of_le (Nat.not_lt.mp hge)⟩
      simp [hlt] at hn
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let e : ℕ ≃ Set.range (fun i ↦ k + i) := Equiv.ofInjective _ (add_right_injective k)
    rw [← e.tsum_eq fun y ↦ if y.1 < k then (0 : ℝ≥0∞) else f y.1]
    refine tsum_congr fun i ↦ ?_
    have hnot : ¬ (k + i < k) := by omega
    simp [e, hnot]
  rw [← h1, ← h2, ← tsum_add]
  exact tsum_congr fun n ↦ by split_ifs <;> simp

/-- Pointwise norm domination implies `seqLpNorm` domination for `p ≠ 0`. -/
theorem seqLpNorm_mono_norm {ι : Type*} {p : ℝ≥0∞} (hp0 : p ≠ 0) {x y : ι → ℂ}
    (h : ∀ i, ‖x i‖ₑ ≤ ‖y i‖ₑ) : seqLpNorm p x ≤ seqLpNorm p y := by
  by_cases hp : p = ∞
  · subst hp; simpa only [seqLpNorm_top] using iSup_mono h
  · rw [seqLpNorm_eq_tsum hp0 hp, seqLpNorm_eq_tsum hp0 hp]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    exact ENNReal.rpow_le_rpow
      (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (h i) hp_pos.le) (by positivity)

/-- Each coordinate's extended norm is bounded by `seqLpNorm p x` when `p ≠ 0`. -/
theorem enorm_le_seqLpNorm {ι : Type*} {p : ℝ≥0∞} (hp0 : p ≠ 0) (x : ι → ℂ) (i : ι) :
    ‖x i‖ₑ ≤ seqLpNorm p x := by
  by_cases hp : p = ∞
  · subst hp; rw [seqLpNorm_top]; exact le_iSup (fun j ↦ ‖x j‖ₑ) i
  · rw [seqLpNorm_eq_tsum hp0 hp]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hle : ‖x i‖ₑ ^ p.toReal ≤ ∑' j, ‖x j‖ₑ ^ p.toReal := by
      simpa using sum_le_tsum (f := fun j ↦ ‖x j‖ₑ ^ p.toReal) {i}
    calc ‖x i‖ₑ = (‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ (∑' j, ‖x j‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hle (by positivity)

private theorem seqLpNorm_single {ι : Type*} [DecidableEq ι] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (i₀ : ι) (z : ℂ) : seqLpNorm p (Pi.single i₀ z) = ‖z‖ₑ := by
  by_cases hp : p = ∞
  · subst hp; rw [seqLpNorm_top]
    refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup_of_le i₀ (by simp))
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  · rw [seqLpNorm_eq_tsum hp0 hp]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hsum : ∑' i, ‖(Pi.single i₀ z : ι → ℂ) i‖ₑ ^ p.toReal = ‖z‖ₑ ^ p.toReal := by
      rw [tsum_eq_single i₀]
      · simp
      · intro i hi; simp [Pi.single_eq_of_ne hi, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hsum, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private theorem seqLpNorm_anti_exponent {ι : Type*} {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqp : q ≤ p)
    (x : ι → ℂ) : seqLpNorm p x ≤ seqLpNorm q x := by
  by_cases hp : p = ∞
  · subst hp; rw [seqLpNorm_top]; exact iSup_le fun i ↦ enorm_le_seqLpNorm hq0 x i
  · have hq : q ≠ ∞ := ne_of_lt (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp))
    have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hq0) hqp)
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hqp_real : q.toReal ≤ p.toReal := (ENNReal.toReal_le_toReal hq hp).mpr hqp
    set C := seqLpNorm q x
    by_cases hC : C = ∞
    · simp [hC]
    rw [seqLpNorm_eq_tsum hp0 hp]
    have hC_pow : ∑' i, ‖x i‖ₑ ^ q.toReal = C ^ q.toReal := by
      dsimp [C]
      rw [seqLpNorm_eq_tsum hq0 hq, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
        ENNReal.rpow_one]
    have hterm : ∀ i, ‖x i‖ₑ ^ p.toReal ≤ ‖x i‖ₑ ^ q.toReal * C ^ (p.toReal - q.toReal) := by
      intro i
      by_cases hxi : ‖x i‖ₑ = 0
      · simp [hxi, ENNReal.zero_rpow_of_pos hp_pos]
      · have hxi_le : ‖x i‖ₑ ≤ C := enorm_le_seqLpNorm hq0 x i
        have hsplit : p.toReal = q.toReal + (p.toReal - q.toReal) := by ring
        conv_lhs => rw [hsplit, ENNReal.rpow_add _ _ hxi (ne_top_of_le_ne_top hC hxi_le)]
        gcongr
    calc (∑' i, ‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((∑' i, ‖x i‖ₑ ^ q.toReal) * C ^ (p.toReal - q.toReal)) ^ (1 / p.toReal) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← ENNReal.tsum_mul_right]
          exact tsum_le_tsum hterm
      _ = (C ^ q.toReal * C ^ (p.toReal - q.toReal)) ^ (1 / p.toReal) := by rw [hC_pow]
      _ = (C ^ p.toReal) ^ (1 / p.toReal) := by
          by_cases hC0 : C = 0
          · rw [hC0]; simp [ENNReal.zero_rpow_of_pos hq_pos, ENNReal.zero_rpow_of_pos hp_pos]
          · rw [← ENNReal.rpow_add _ _ hC0 hC, add_sub_cancel]
      _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private theorem ennreal_tsum_inner_le_Lp_mul_Lq {ι : Type*} (f g : ι → ℝ≥0∞) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (ENNReal.inner_le_Lp_mul_Lq s f g hpq).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hpq.pos.le))
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hpq.symm.pos.le))

private theorem tendsto_norm_zeroOutFinset {ι : Type*} [DecidableEq ι] {x : ι → ℂ}
    (hx : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)) (γ : Finset ι) :
    Tendsto (fun i ↦ ‖zeroOutFinset γ x i‖) cofinite (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
    (fun _ ↦ norm_nonneg _) (fun i ↦ by by_cases hi : i ∈ γ <;> simp [hi])

private theorem bddAbove_norm_zeroOutFinset {ι : Type*} [DecidableEq ι] {Ψ : ι → ℂ}
    (hΨ : BddAbove (Set.range (fun i ↦ ‖Ψ i‖))) (γ : Finset ι) :
    BddAbove (Set.range (fun i ↦ ‖zeroOutFinset γ Ψ i‖)) := by
  obtain ⟨M, hM⟩ := hΨ
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ γ <;> simp [hi, (hM (Set.mem_range_self i)).trans (le_max_right _ _)]

/-- Elements of `weightedSeqBall q Ψ` vanish along `cofinite` when `Ψ` vanishes along `cofinite`. -/
theorem tendsto_norm_of_mem_weightedSeqBall {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    {Ψ x : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (hx : x ∈ weightedSeqBall q Ψ) : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΨ_lim
    (fun _ ↦ norm_nonneg _) (fun i ↦ by
      have hdiv : ‖x i / Ψ i‖ ≤ 1 := by
        have := (enorm_le_seqLpNorm hq0 (fun j ↦ x j / Ψ j) i).trans
          ((mem_weightedSeqBall_iff.mp hx).2)
        rwa [← ENNReal.ofReal_one, ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
      rw [show ‖x i‖ = ‖Ψ i‖ * ‖x i / Ψ i‖ by
        rw [← norm_mul, mul_div_cancel₀ _ (hΨ_ne i)]]
      exact mul_le_of_le_one_right (norm_nonneg _) hdiv)

private theorem tsum_enorm_div_rpow_le_one {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ψ x : ι → ℂ} (hx : x ∈ weightedSeqBall q Ψ) (σ : ℕ ≃ ι) :
    ∑' j, ‖x (σ j) / Ψ (σ j)‖ₑ ^ q.toReal ≤ 1 := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have h1 : (∑' j, ‖x (σ j) / Ψ (σ j)‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤ 1 := by
    rw [σ.tsum_eq fun i ↦ ‖x i / Ψ i‖ₑ ^ q.toReal, ← seqLpNorm_eq_tsum hq0 hq]
    exact (mem_weightedSeqBall_iff.mp hx).2
  calc ∑' j, ‖x (σ j) / Ψ (σ j)‖ₑ ^ q.toReal
      = ((∑' j, ‖x (σ j) / Ψ (σ j)‖ₑ ^ q.toReal) ^ (1 / q.toReal)) ^ q.toReal := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    _ ≤ 1 ^ q.toReal := ENNReal.rpow_le_rpow h1 hq_pos.le
    _ = 1 := ENNReal.one_rpow _

/-- Summability of `j ↦ ‖x (σ j) / Ψ (σ j)‖ ^ q.toReal` for `x ∈ weightedSeqBall q Ψ`. -/
theorem summable_norm_div_rpow {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ψ x : ι → ℂ} (hx : x ∈ weightedSeqBall q Ψ) (σ : ℕ ≃ ι) :
    Summable (fun j ↦ ‖x (σ j) / Ψ (σ j)‖ ^ q.toReal) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have heq : ∑' j, ENNReal.ofReal (‖x (σ j) / Ψ (σ j)‖ ^ q.toReal) =
      ∑' j, ‖x (σ j) / Ψ (σ j)‖ₑ ^ q.toReal :=
    tsum_congr fun j ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  have hne_top : ∑' j, ENNReal.ofReal (‖x (σ j) / Ψ (σ j)‖ ^ q.toReal) ≠ ∞ := by
    rw [heq]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_enorm_div_rpow_le_one hq0 hq hx σ)
  let f : ℕ → ℝ≥0 := fun j ↦
    ⟨‖x (σ j) / Ψ (σ j)‖ ^ q.toReal, Real.rpow_nonneg (norm_nonneg _) _⟩
  have hcoe_eq : (∑' j, (f j : ℝ≥0∞)) = ∑' j, ENNReal.ofReal (‖x (σ j) / Ψ (σ j)‖ ^ q.toReal) :=
    tsum_congr fun j ↦ (ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (norm_nonneg _) _)).symm
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := f)).mp (hcoe_eq ▸ hne_top)

/-- Infinite-sum unit bound for `x ∈ weightedSeqBall q Ψ` along any enumeration `σ : ℕ ≃ ι`. -/
theorem tsum_norm_div_rpow_le_one {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ψ x : ι → ℂ} (hx : x ∈ weightedSeqBall q Ψ) (σ : ℕ ≃ ι) :
    ∑' j, ‖x (σ j) / Ψ (σ j)‖ ^ q.toReal ≤ 1 := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hcoe : ENNReal.ofReal (∑' j, ‖x (σ j) / Ψ (σ j)‖ ^ q.toReal) ≤ 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (summable_norm_div_rpow hq0 hq hx σ)]
    calc ∑' j, ENNReal.ofReal (‖x (σ j) / Ψ (σ j)‖ ^ q.toReal)
        = ∑' j, ‖x (σ j) / Ψ (σ j)‖ₑ ^ q.toReal := tsum_congr fun j ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      _ ≤ 1 := tsum_enorm_div_rpow_le_one hq0 hq hx σ
  exact ENNReal.ofReal_le_one.mp hcoe

/-- Finite partial-sum unit bound for `x ∈ weightedSeqBall q Ψ` along `σ : ℕ ≃ ι`. -/
theorem sum_norm_div_rpow_le_one {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ψ x : ι → ℂ} (hx : x ∈ weightedSeqBall q Ψ) (σ : ℕ ≃ ι) (s : Finset ℕ) :
    ∑ j ∈ s, ‖x (σ j) / Ψ (σ j)‖ ^ q.toReal ≤ 1 :=
  ((summable_norm_div_rpow hq0 hq hx σ).sum_le_tsum s fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _).trans (tsum_norm_div_rpow_le_one hq0 hq hx σ)

private theorem ofReal_sum_rpow_neg_rpow {a : ℕ → ℝ} (ha_pos : ∀ j, 0 < a j)
    {q : ℝ} (hq_pos : 0 < q) {s : Finset ℕ} (hs : s.Nonempty) :
    (∑ j ∈ s, ENNReal.ofReal (a j) ^ (-q)) ^ (1 / q) =
      ENNReal.ofReal ((∑ j ∈ s, a j ^ (-q)) ^ (1 / q)) := by
  have hsum_pos : 0 < ∑ j ∈ s, a j ^ (-q) :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (ha_pos j) _) hs
  rw [← ENNReal.ofReal_rpow_of_nonneg hsum_pos.le (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Real.rpow_nonneg (ha_pos j).le _]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_rpow_of_pos (ha_pos j)

/-- Coordinate subspace approximation error coincides with coordinate projection error for all
`0 < p ≤ ∞`. -/
theorem coordSubspaceSeqError_eq_coordProjSeqError {ι : Type*} [DecidableEq ι]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (γ : Finset ι) (x : ι → ℂ) :
    coordSubspaceSeqError p γ x = coordProjSeqError p γ x := by
  apply le_antisymm
  · refine iInf_le_of_le (fun i ↦ x i.1) ?_
    have hfun : (fun i ↦ x i - if h : i ∈ γ then x i else 0) = zeroOutFinset γ x := by
      ext i; by_cases hi : i ∈ γ <;> simp [hi]
    rw [hfun, coordProjSeqError_def]
  · refine le_iInf fun c ↦ seqLpNorm_mono_norm hp0 fun i ↦ ?_
    by_cases hi : i ∈ γ <;> simp [hi]

/-- Coordinate subspace width and coordinate projection width coincide for all `0 < p ≤ ∞`. -/
theorem coordSubspaceSeqWidth_eq_coordProjSeqWidth {ι : Type*} [DecidableEq ι]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (m : ℕ) (K : Set (ι → ℂ)) :
    coordSubspaceSeqWidth p m K = coordProjSeqWidth p m K := by
  simp only [coordSubspaceSeqWidth_def, coordProjSeqWidth_def,
    coordSubspaceSeqError_eq_coordProjSeqError hp0]

/-! ### 3. Rearrangement Enumeration and Individual Best $m$-Term Error -/

private theorem seqDecreasingRearrangement_nonneg {ι : Type*} {Ψ : ι → ℂ}
    (_hΨ : BddAbove (Set.range (fun i ↦ ‖Ψ i‖))) (n : ℕ) :
    0 ≤ seqDecreasingRearrangement Ψ n :=
  TauCeti.decreasingRearrangement_nonneg n

/-- `seqDecreasingRearrangement Ψ` is antitone when `i ↦ ‖Ψ i‖` is bounded above. -/
theorem antitone_seqDecreasingRearrangement {ι : Type*} {Ψ : ι → ℂ}
    (hΨ : BddAbove (Set.range (fun i ↦ ‖Ψ i‖))) :
    Antitone (seqDecreasingRearrangement Ψ) :=
  let _ := hΨ; TauCeti.antitone_decreasingRearrangement

/-- Invariance of `TauCeti.decreasingRearrangement` under reindexing by `e : α ≃ β`. -/
theorem decreasingRearrangement_comp_equiv {α β : Type*} (e : α ≃ β) (r : β → ℝ)
    (hr : BddAbove (Set.range r)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun a ↦ r (e a)) n = TauCeti.decreasingRearrangement r n := by
  have hr' : BddAbove (Set.range (fun a ↦ r (e a))) := hr.mono (Set.range_comp_subset_range e r)
  have hiff (a : ℝ) (ha : 0 ≤ a) :
      a < TauCeti.decreasingRearrangement (fun x ↦ r (e x)) n ↔
        a < TauCeti.decreasingRearrangement r n := by
    rw [TauCeti.lt_decreasingRearrangement_iff hr' ha, TauCeti.lt_decreasingRearrangement_iff hr ha]
    refine ⟨fun ⟨s, hs, hsa⟩ ↦ ⟨s.map e.toEmbedding, by simp [hs], fun y hy ↦ ?_⟩,
      fun ⟨s, hs, hsa⟩ ↦ ⟨s.map e.symm.toEmbedding, by simp [hs], fun x hx ↦ ?_⟩⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy; exact hsa x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; simpa using hsa y hy
  rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun x ↦ r (e x)) n)
    (TauCeti.decreasingRearrangement r n) with h | h | h
  · exact absurd ((hiff _ (TauCeti.decreasingRearrangement_nonneg n)).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((hiff _ (TauCeti.decreasingRearrangement_nonneg n)).mp h) (lt_irrefl _)

private theorem le_seqDecreasingRearrangement_zeroOutFinset {ι : Type*} [DecidableEq ι]
    {Ψ : ι → ℂ} (hΨ : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)))
    {γ : Finset ι} {m : ℕ} (hγ : γ.card ≤ m) (k : ℕ) :
    seqDecreasingRearrangement Ψ (m + k) ≤
      seqDecreasingRearrangement (zeroOutFinset γ Ψ) k := by
  have hΨ₀ := bddAbove_norm_zeroOutFinset hΨ γ
  refine le_of_forall_lt fun a ha ↦ ?_
  by_cases ha0 : a < 0
  · exact ha0.trans_le (seqDecreasingRearrangement_nonneg hΨ₀ k)
  push Not at ha0
  obtain ⟨s, hs, hsa⟩ := (TauCeti.lt_decreasingRearrangement_iff hΨ ha0 (m + k)).mp ha
  obtain ⟨u, hus, hu⟩ := Finset.exists_subset_card_eq (by
    have := Finset.le_card_sdiff γ s; omega : k + 1 ≤ (s \ γ).card)
  rw [seqDecreasingRearrangement_def, TauCeti.lt_decreasingRearrangement_iff hΨ₀ ha0 k]
  refine ⟨u, hu, fun i hi ↦ ?_⟩
  have hiu := Finset.mem_sdiff.mp (hus hi)
  simpa [hiu.2] using hsa i hiu.1

private theorem exists_enum_of_infinite_pos {ι : Type*} [Infinite ι]
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) (hr_pos : ∀ i, 0 < r i) :
    ∃ σ : ℕ ≃ ι, ∀ n, r (σ n) = TauCeti.decreasingRearrangement r n := by
  classical
  have hr_bdd : BddAbove (Set.range r) := hr.bddAbove_range_of_cofinite
  have hstep : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      (∀ i ∈ S, ∀ j ∉ S, r j ≤ r i) →
      ∃ i₀ ∉ S, r i₀ = TauCeti.decreasingRearrangement r n ∧
        ∀ j ∉ insert i₀ S, r j ≤ r i₀ := by
    intro n S hScard hStop
    let r' : ι → ℝ := fun i ↦ if i ∈ S then 0 else r i
    have hr'_lim : Tendsto r' cofinite (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
        (fun i ↦ by dsimp [r']; split_ifs <;> simp [hr₀ i])
        (fun i ↦ by dsimp [r']; split_ifs <;> simp [hr₀ i])
    obtain ⟨i_any, hi_any⟩ := (Set.infinite_univ.sdiff S.finite_toSet).nonempty
    rw [Set.mem_sdiff, Finset.mem_coe] at hi_any
    have hr'_pos : 0 < TauCeti.decreasingRearrangement r' 0 :=
      lt_of_lt_of_le (hr_pos i_any)
        (TauCeti.le_decreasingRearrangement hr'_lim.bddAbove_range_of_cofinite
          (s := {i_any}) (by simp) (fun j hj ↦ by
            rw [Finset.mem_singleton] at hj; subst hj; simp [r', hi_any.2]))
    obtain ⟨i₀, hi₀_eq⟩ := TauCeti.exists_eq_decreasingRearrangement hr'_lim hr'_pos
    have hi₀_notMem : i₀ ∉ S := fun hmem ↦ by
      have : r' i₀ = 0 := by simp [r', hmem]
      linarith
    have hri₀ : r i₀ = TauCeti.decreasingRearrangement r' 0 := by
      simpa [r', hi₀_notMem] using hi₀_eq
    have hmax : ∀ j ∉ S, r j ≤ r i₀ := fun j hj ↦ by
      rw [hri₀]
      exact TauCeti.le_decreasingRearrangement hr'_lim.bddAbove_range_of_cofinite
        (s := {j}) (by simp) (fun y hy ↦ by
          rw [Finset.mem_singleton] at hy; subst hy; simp [r', hj])
    refine ⟨i₀, hi₀_notMem, le_antisymm
      (TauCeti.le_decreasingRearrangement hr_bdd (s := insert i₀ S)
        (by rw [Finset.card_insert_of_notMem hi₀_notMem, hScard]) fun y hy ↦ ?_)
      (TauCeti.decreasingRearrangement_le_of_card_le (hr₀ i₀) hScard.le hmax),
      fun j hj ↦ hmax j fun hjS ↦ hj (Finset.mem_insert_of_mem hjS)⟩
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact le_rfl
    · exact hStop y hyS i₀ hi₀_notMem
  let P : (n : ℕ) → {S : Finset ι // S.card = n ∧ ∀ i ∈ S, ∀ j ∉ S, r j ≤ r i} :=
    Nat.rec ⟨∅, by simp, by simp⟩ fun n ih ↦
      let h := hstep n ih.1 ih.2.1 ih.2.2
      ⟨insert h.choose ih.1,
        by rw [Finset.card_insert_of_notMem h.choose_spec.1, ih.2.1],
        fun i hi j hj ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact h.choose_spec.2.2 j hj
          · exact ih.2.2 i hiS j fun hjS ↦ hj (Finset.mem_insert_of_mem hjS)⟩
  let f : ℕ → ι := fun n ↦ (hstep n (P n).1 (P n).2.1 (P n).2.2).choose
  have hf_notMem : ∀ n, f n ∉ (P n).1 :=
    fun n ↦ (hstep n (P n).1 (P n).2.1 (P n).2.2).choose_spec.1
  have hf_eq : ∀ n, r (f n) = TauCeti.decreasingRearrangement r n :=
    fun n ↦ (hstep n (P n).1 (P n).2.1 (P n).2.2).choose_spec.2.1
  have hf_mem_P : ∀ {m n}, m < n → f m ∈ (P n).1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Finset.mem_insert_self _ _
    | succ k _ ih => exact Finset.mem_insert_of_mem ih
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    rcases lt_trichotomy m n with h | rfl | h
    · exact absurd (hmn ▸ hf_mem_P h) (hf_notMem n)
    · rfl
    · exact absurd (hmn.symm ▸ hf_mem_P h) (hf_notMem m)
  have hf_surj : Function.Surjective f := by
    intro i; by_contra! hi
    have hfin : {j | r i / 2 ≤ r j}.Finite := by
      have h1 := hr.eventually_lt_const (half_pos (hr_pos i))
      rw [Filter.eventually_cofinite] at h1
      exact h1.subset fun j hj ↦ by rw [Set.mem_ofPred_eq] at hj ⊢; exact not_lt.mpr hj
    have hi_notP : ∀ n, i ∉ (P n).1 := fun n ↦ by
      induction n with
      | zero => simp [P]
      | succ n ih =>
        rw [show (P (n + 1)).1 = insert (f n) (P n).1 from rfl, Finset.mem_insert]
        rintro (rfl | hi')
        · exact hi n rfl
        · exact ih hi'
    have hsub : Set.range f ⊆ {j | r i / 2 ≤ r j} := by
      rintro _ ⟨n, rfl⟩
      rw [Set.mem_ofPred_eq]
      have hle : r i ≤ r (f n) :=
        (P (n + 1)).2.2 (f n) (Finset.mem_insert_self _ _) i (hi_notP _)
      linarith [hr_pos i]
    exact (Set.infinite_range_of_injective hf_inj).not_finite (hfin.subset hsub)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_eq⟩

private theorem card_filter_fin_lt {N m : ℕ} (hNm : m < N) :
    (Finset.univ.filter fun k : Fin N ↦ k.1 < m).card = m := by
  have hset : (Finset.univ.filter fun k : Fin N ↦ k.1 < m) =
      (Finset.range m).attach.map ⟨fun k ↦ ⟨k.1, by
        have := Finset.mem_range.mp k.2; omega⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hlt ↦ ⟨k, hlt, rfl⟩, fun ⟨a, ha, h⟩ ↦ (Fin.mk.inj h) ▸ ha⟩
  rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]

private theorem exists_enum_support {ι : Type*} {x : ι → ℂ}
    (hx : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)) :
    (∃ (N : ℕ) (f : Fin N ↪ ι),
      (∀ k, seqDecreasingRearrangement x k = if h : k < N then ‖x (f ⟨k, h⟩)‖ else 0) ∧
      (∀ i ∉ Set.range f, x i = 0)) ∨
    (∃ (f : ℕ ↪ ι),
      (∀ k, seqDecreasingRearrangement x k = ‖x (f k)‖) ∧
      (∀ i ∉ Set.range f, x i = 0)) := by
  classical
  let S := {i : ι | x i ≠ 0}
  have hx_bdd : BddAbove (Set.range (fun i ↦ ‖x i‖)) := hx.bddAbove_range_of_cofinite
  by_cases hfin : S.Finite
  · left
    let N := hfin.toFinset.card
    let e : Fin N ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let σ := Tuple.sortDesc (fun k : Fin N ↦ ‖x (e k).1‖)
    let f : Fin N ↪ ι := σ.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
    have hf_anti : Antitone (fun k ↦ ‖x (f k)‖) :=
      fun i j hij ↦ Tuple.antitone_sortDesc (fun k : Fin N ↦ ‖x (e k).1‖) hij
    have hf_range : Set.range f = S := by
      ext i
      simp only [Set.mem_range, f, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Function.Embedding.coe_subtype, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ hfin.mem_toFinset.mp (e (σ k)).2,
        fun hi ↦ ⟨σ.symm (e.symm ⟨i, hfin.mem_toFinset.mpr hi⟩), by simp⟩⟩
    refine ⟨N, f, fun k ↦ ?_, fun i hi ↦ by by_contra hxi; exact hi (hf_range ▸ hxi)⟩
    split_ifs with hk
    · apply le_antisymm
      · let T : Finset ι := (Finset.univ.filter fun j : Fin N ↦ j.1 < k).image f
        have hTcard : T.card ≤ k := by
          rw [Finset.card_image_of_injective _ f.injective, card_filter_fin_lt hk]
        refine TauCeti.decreasingRearrangement_le_of_card_le (norm_nonneg _) hTcard fun i hi ↦ ?_
        by_cases hxi : x i = 0
        · simp [hxi]
        · have hiS : i ∈ Set.range f := hf_range.symm ▸ hxi
          obtain ⟨j, rfl⟩ := hiS
          refine hf_anti (Fin.mk_le_mk.mpr ?_)
          by_contra! hlt
          exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
      · let T : Finset ι := (Finset.univ.filter fun j : Fin N ↦ j.1 < k + 1).image f
        have hTcard : T.card = k + 1 := by
          by_cases hk1 : k + 1 = N
          · have huniv : (Finset.univ.filter fun j : Fin N ↦ j.1 < k + 1) = Finset.univ := by
              ext j; simp [hk1]
            rw [Finset.card_image_of_injective _ f.injective, huniv, Finset.card_univ,
              Fintype.card_fin, hk1]
          · rw [Finset.card_image_of_injective _ f.injective,
              card_filter_fin_lt (Nat.lt_of_le_of_ne hk hk1)]
        refine TauCeti.le_decreasingRearrangement hx_bdd hTcard fun i hi ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact hf_anti (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))
    · refine le_antisymm ?_ (seqDecreasingRearrangement_nonneg hx_bdd k)
      refine TauCeti.decreasingRearrangement_le_of_card_le le_rfl (Nat.le_of_not_lt hk)
        fun i hi ↦ ?_
      have hxi : x i = 0 := by by_contra hne; exact hi (hfin.mem_toFinset.mpr hne)
      simp [hxi]
  · right
    have hS_cnt : Countable S := by
      have hsub : S ⊆ ⋃ n : ℕ, {i : ι | (1 : ℝ) / (n + 1 : ℝ) ≤ ‖x i‖} := fun i hi ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hi)
        exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
      have hunion_cnt : (⋃ n : ℕ, {i : ι | (1 : ℝ) / (n + 1 : ℝ) ≤ ‖x i‖}).Countable := by
        refine Set.countable_iUnion fun n ↦ ?_
        have hfin_n : {i : ι | (1 : ℝ) / (n + 1 : ℝ) ≤ ‖x i‖}.Finite := by
          have h1 := hx.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
          rw [Filter.eventually_cofinite] at h1
          exact h1.subset fun i hi ↦ by rw [Set.mem_ofPred_eq] at hi ⊢; exact not_lt.mpr hi
        exact hfin_n.countable
      exact (hunion_cnt.mono hsub).to_subtype
    have : Infinite S := Set.infinite_coe_iff.mpr hfin
    obtain ⟨σ, hσ⟩ := exists_enum_of_infinite_pos (fun _ : S ↦ norm_nonneg _)
      (hx.comp Subtype.val_injective.tendsto_cofinite) (fun i : S ↦ norm_pos_iff.mpr i.2)
    let f : ℕ ↪ ι := σ.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨f, fun k ↦ ?_, fun i hi ↦ by
      by_contra hxi; exact hi ⟨σ.symm ⟨i, hxi⟩, by simp [f]⟩⟩
    rw [seqDecreasingRearrangement_def,
      ← TauCeti.decreasingRearrangement_comp_subtypeVal
        (fun j hj ↦ Set.mem_ofPred_eq.mpr (norm_pos_iff.mp hj)) k]
    exact (hσ k).symm

/-- Existence of `L` distinct indices in `ℕ` achieving the first `L` values of
`TauCeti.decreasingRearrangement y` whenever `TauCeti.decreasingRearrangement y (L - 1) > 0`. -/
theorem exists_distinct_indices_rearrangement {y : ℕ → ℝ}
    (hy_nonneg : ∀ j, 0 ≤ y j) (hy_lim : Tendsto y cofinite (𝓝 0))
    {L : ℕ} (hL_pos : 0 < L) (hlast : 0 < TauCeti.decreasingRearrangement y (L - 1)) :
    ∃ g : Fin L ↪ ℕ, ∀ k : Fin L, y (g k) = TauCeti.decreasingRearrangement y k.1 := by
  have hyc_lim : Tendsto (fun j : ℕ ↦ ‖(y j : ℂ)‖) cofinite (𝓝 0) :=
    hy_lim.congr fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy_nonneg j)]
  rcases exists_enum_support hyc_lim with ⟨N', f', hf'_eq, _⟩ | ⟨f', hf'_eq, _⟩
  · have hL_le_N' : L ≤ N' := by
      by_contra! hgt
      have h0 := hf'_eq (L - 1)
      rw [seqDecreasingRearrangement_def, dite_eq_right fun h ↦ absurd h (by omega)] at h0
      have heq : TauCeti.decreasingRearrangement (fun j : ℕ ↦ ‖(y j : ℂ)‖) (L - 1) =
          TauCeti.decreasingRearrangement y (L - 1) := by
        congr 1; ext j
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy_nonneg j)]
      rw [heq] at h0
      linarith
    refine ⟨(⟨Fin.castLE hL_le_N', Fin.castLE_injective hL_le_N'⟩ : Fin L ↪ Fin N').trans f',
      fun k ↦ ?_⟩
    have hk0 := hf'_eq k.1
    rw [seqDecreasingRearrangement_def, dite_eq_left (lt_of_lt_of_le k.2 hL_le_N')] at hk0
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy_nonneg _),
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] at hk0 ⊢
    exact hk0.symm
  · refine ⟨(Fin.valEmbedding).trans f', fun k ↦ ?_⟩
    have hk0 := hf'_eq k.1
    rw [seqDecreasingRearrangement_def] at hk0
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy_nonneg _),
      Function.Embedding.trans_apply, Fin.valEmbedding_apply] at hk0 ⊢
    exact hk0.symm

private theorem tsum_ennreal_rpow_eq_rearrangement {ι : Type*} {p : ℝ} (hp_pos : 0 < p)
    {x : ι → ℂ} (hx : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)) :
    ∑' i, ‖x i‖ₑ ^ p = ∑' j, ENNReal.ofReal (seqDecreasingRearrangement x j) ^ p := by
  rcases exists_enum_support hx with ⟨N, f, hf_eq, hf_zero⟩ | ⟨f, hf_eq, hf_zero⟩
  · have h1 : ∑' i, ‖x i‖ₑ ^ p = ∑ k : Fin N, ‖x (f k)‖ₑ ^ p := by
      rw [tsum_eq_sum (s := Finset.univ.map f)]
      · rw [Finset.sum_map]
      · intro i hi
        have hxi : x i = 0 := hf_zero i fun ⟨k, hk⟩ ↦
          hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩)
        rw [hxi, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
    have h2 : ∑' j, ENNReal.ofReal (seqDecreasingRearrangement x j) ^ p =
        ∑ j ∈ Finset.range N, ENNReal.ofReal (seqDecreasingRearrangement x j) ^ p := by
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [hf_eq j, dite_eq_right fun h ↦ absurd h (Nat.not_lt.mpr hj), ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp_pos]
    rw [h1, h2]
    have hfin_eq : ∑ k : Fin N, ‖x (f k)‖ₑ ^ p =
        ∑ k : Fin N, if hk : k.1 < N then ‖x (f ⟨k.1, hk⟩)‖ₑ ^ p else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    rw [hfin_eq, Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < N then ‖x (f ⟨k, hk⟩)‖ₑ ^ p else 0)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt := Finset.mem_range.mp hj
    simp [hlt, hf_eq j, ofReal_norm]
  · have hsupp : Function.support (fun i ↦ ‖x i‖ₑ ^ p) ⊆ Set.range f := fun i hi ↦ by
      by_contra hnot
      rw [Function.mem_support, hf_zero i hnot, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos] at hi
      exact hi rfl
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let e : ℕ ≃ Set.range f := Equiv.ofInjective f f.injective
    rw [← e.tsum_eq fun y ↦ ‖x y.1‖ₑ ^ p]
    refine tsum_congr fun j ↦ ?_
    simp [e, hf_eq j, ofReal_norm]

private theorem tsum_ennreal_rpow_zeroOut_eq_rearrangement {ι : Type*} [DecidableEq ι]
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0))
    {r : ℝ} (hr_pos : 0 < r) (γ : Finset ι) :
    ∑' i, ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ r =
      ∑' j, ENNReal.ofReal (seqDecreasingRearrangement (zeroOutFinset γ Ψ) j) ^ r := by
  have h := tsum_ennreal_rpow_eq_rearrangement hr_pos (tendsto_norm_zeroOutFinset hΨ_lim γ)
  refine Eq.trans ?_ h
  exact tsum_congr fun i ↦ by rw [ofReal_norm]

/-- Exact rearrangement formula for the individual best $m$-term error in $\ell^p$
(`0 < p < ∞`). -/
theorem bestNTermSeqError_eq_tsum {ι : Type*} [DecidableEq ι]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (m : ℕ) {x : ι → ℂ}
    (hx : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)) :
    bestNTermSeqError p m x =
      (∑' j, ENNReal.ofReal (seqDecreasingRearrangement x (m + j)) ^ p.toReal) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hx_bdd : BddAbove (Set.range (fun i ↦ ‖x i‖)) := hx.bddAbove_range_of_cofinite
  apply le_antisymm
  · rcases exists_enum_support hx with ⟨N, f, hf_eq, hf_zero⟩ | ⟨f, hf_eq, hf_zero⟩
    · by_cases hNm : N ≤ m
      · suffices h0 : bestNTermSeqError p m x = ⊥ from h0 ▸ bot_le
        rw [← le_bot_iff]
        refine iInf_le_of_le ⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]; exact hNm⟩ ?_
        rw [coordSubspaceSeqError_eq_coordProjSeqError hp0, coordProjSeqError_def,
          seqLpNorm_eq_tsum hp0 hp]
        have hsum0 : ∑' i, ‖zeroOutFinset (Finset.univ.image f) x i‖ₑ ^ p.toReal = 0 := by
          refine tsum_eq_zero_iff.mpr fun i ↦ ?_
          by_cases hi : i ∈ Finset.univ.image f
          · simp [hi, ENNReal.zero_rpow_of_pos hp_pos]
          · have hxi : x i = 0 := hf_zero i fun ⟨k, hk⟩ ↦
              hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
            rw [zeroOutFinset_of_notMem hi, hxi, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
        rw [hsum0, ENNReal.zero_rpow_of_pos (by positivity)]
        exact bot_le
      · push Not at hNm
        let γ : Finset ι := (Finset.univ.filter fun k : Fin N ↦ k.1 < m).image f
        refine iInf_le_of_le ⟨γ, by
          rw [Finset.card_image_of_injective _ f.injective, card_filter_fin_lt hNm]⟩ ?_
        rw [coordSubspaceSeqError_eq_coordProjSeqError hp0, coordProjSeqError_def,
          seqLpNorm_eq_tsum hp0 hp]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have h1 : ∑' i, ‖zeroOutFinset γ x i‖ₑ ^ p.toReal =
            ∑ k : Fin N, ‖zeroOutFinset γ x (f k)‖ₑ ^ p.toReal := by
          rw [tsum_eq_sum (s := Finset.univ.image f)]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ f.injective hab)]
          · intro i hi
            have hxi : x i = 0 := hf_zero i fun ⟨k, hk⟩ ↦
              hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
            by_cases hiγ : i ∈ γ <;> simp [hiγ, hxi, ENNReal.zero_rpow_of_pos hp_pos]
        have h2 : ∑' j, ENNReal.ofReal (seqDecreasingRearrangement x (m + j)) ^ p.toReal =
            ∑ j ∈ Finset.range (N - m),
              ENNReal.ofReal (seqDecreasingRearrangement x (m + j)) ^ p.toReal := by
          refine tsum_eq_sum fun j hj ↦ ?_
          rw [Finset.mem_range, not_lt] at hj
          rw [hf_eq (m + j), dite_eq_right fun h ↦ absurd h (by omega), ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hp_pos]
        rw [h1, h2]
        have hfin_eq : ∑ k : Fin N, ‖zeroOutFinset γ x (f k)‖ₑ ^ p.toReal =
            ∑ k : Fin N,
              if hk : k.1 < N then ‖zeroOutFinset γ x (f ⟨k.1, hk⟩)‖ₑ ^ p.toReal else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
        rw [hfin_eq, Fin.sum_univ_eq_sum_range
          (fun k ↦ if hk : k < N then ‖zeroOutFinset γ x (f ⟨k, hk⟩)‖ₑ ^ p.toReal else 0),
          ← Finset.sum_range_add_sum_Ico _ hNm.le]
        have hhead : ∑ k ∈ Finset.range m,
            (if hk : k < N then ‖zeroOutFinset γ x (f ⟨k, hk⟩)‖ₑ ^ p.toReal else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hklt := Finset.mem_range.mp hk
            have hmem : f ⟨k, by omega⟩ ∈ γ :=
              Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hklt⟩, rfl⟩
            simp [show k < N by omega, hmem, ENNReal.zero_rpow_of_pos hp_pos]
        rw [hhead, zero_add, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjlt := Finset.mem_range.mp hj
        have hnotMem : f ⟨m + j, by omega⟩ ∉ γ := by
          simp only [γ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            f.injective.eq_iff]
          rintro ⟨k, hk, hmk⟩
          have := Fin.mk.inj hmk
          omega
        rw [dite_eq_left (show m + j < N by omega), zeroOutFinset_of_notMem hnotMem, ← ofReal_norm,
          hf_eq (m + j), dite_eq_left (show m + j < N by omega)]
    · let γ : Finset ι := (Finset.range m).image f
      refine iInf_le_of_le ⟨γ, by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_range]⟩ ?_
      rw [coordSubspaceSeqError_eq_coordProjSeqError hp0, coordProjSeqError_def,
        seqLpNorm_eq_tsum hp0 hp]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hsupp : Function.support (fun i ↦ ‖zeroOutFinset γ x i‖ₑ ^ p.toReal) ⊆
          Set.range f := fun i hi ↦ by
        by_contra hnot
        have hxi : x i = 0 := hf_zero i hnot
        by_cases hiγ : i ∈ γ <;> simp [hiγ, hxi, ENNReal.zero_rpow_of_pos hp_pos] at hi
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let e : ℕ ≃ Set.range f := Equiv.ofInjective f f.injective
      rw [← e.tsum_eq fun y ↦ ‖zeroOutFinset γ x y.1‖ₑ ^ p.toReal,
        ← ennreal_sum_add_tsum_nat_add (fun k ↦ ‖zeroOutFinset γ x (e k).1‖ₑ ^ p.toReal) m]
      have hhead : ∑ k ∈ Finset.range m, ‖zeroOutFinset γ x (e k).1‖ₑ ^ p.toReal = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hmem : f k ∈ γ := Finset.mem_image.mpr ⟨k, hk, rfl⟩
          simp [e, hmem, ENNReal.zero_rpow_of_pos hp_pos]
      rw [hhead, zero_add]
      refine tsum_le_tsum fun j ↦ ?_
      have hnotMem : f (m + j) ∉ γ := by
        simp only [γ, Finset.mem_image, Finset.mem_range, f.injective.eq_iff]
        rintro ⟨k, hk, hkj⟩; omega
      simp [e, hnotMem, hf_eq (m + j), ofReal_norm]
  · refine le_iInf fun ⟨γ, hγ⟩ ↦ ?_
    rw [coordSubspaceSeqError_eq_coordProjSeqError hp0, coordProjSeqError_def,
      seqLpNorm_eq_tsum hp0 hp]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [tsum_ennreal_rpow_eq_rearrangement hp_pos (tendsto_norm_zeroOutFinset hx γ)]
    exact tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (le_seqDecreasingRearrangement_zeroOutFinset hx_bdd hγ j))
      hp_pos.le

/-- Exact rearrangement formula for the individual best $m$-term error in $\ell^\infty$. -/
theorem bestNTermSeqError_top {ι : Type*} [DecidableEq ι]
    (m : ℕ) {x : ι → ℂ} (hx : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)) :
    bestNTermSeqError ∞ m x = ENNReal.ofReal (seqDecreasingRearrangement x m) := by
  have hx_bdd : BddAbove (Set.range (fun i ↦ ‖x i‖)) := hx.bddAbove_range_of_cofinite
  apply le_antisymm
  · rcases exists_enum_support hx with ⟨N, f, hf_eq, hf_zero⟩ | ⟨f, hf_eq, hf_zero⟩
    · by_cases hNm : N ≤ m
      · refine iInf_le_of_le ⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]; exact hNm⟩ ?_
        rw [coordSubspaceSeqError_eq_coordProjSeqError ENNReal.top_ne_zero,
          coordProjSeqError_def, seqLpNorm_top]
        refine (iSup_le fun i ↦ ?_).trans bot_le
        by_cases hi : i ∈ Finset.univ.image f
        · simp [hi]
        · have hxi : x i = 0 := hf_zero i fun ⟨k, hk⟩ ↦
            hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
          simp [hi, hxi]
      · push Not at hNm
        let γ : Finset ι := (Finset.univ.filter fun k : Fin N ↦ k.1 < m).image f
        refine iInf_le_of_le ⟨γ, by
          rw [Finset.card_image_of_injective _ f.injective, card_filter_fin_lt hNm]⟩ ?_
        rw [coordSubspaceSeqError_eq_coordProjSeqError ENNReal.top_ne_zero,
          coordProjSeqError_def, seqLpNorm_top]
        refine iSup_le fun i ↦ ?_
        by_cases hiγ : i ∈ γ
        · simp [hiγ]
        · by_cases hxi : x i = 0
          · simp [hiγ, hxi]
          · obtain ⟨k, rfl⟩ : i ∈ Set.range f := by
              by_contra hnot; exact hxi (hf_zero i hnot)
            have hmk : m ≤ k.1 := by
              by_contra! hlt
              exact hiγ (Finset.mem_image.mpr
                ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
            rw [zeroOutFinset_of_notMem hiγ, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            have hfk : ‖x (f k)‖ = seqDecreasingRearrangement x k.1 := by simp [hf_eq k.1, k.2]
            rw [hfk]
            exact antitone_seqDecreasingRearrangement hx_bdd hmk
    · let γ : Finset ι := (Finset.range m).image f
      refine iInf_le_of_le ⟨γ, by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_range]⟩ ?_
      rw [coordSubspaceSeqError_eq_coordProjSeqError ENNReal.top_ne_zero,
        coordProjSeqError_def, seqLpNorm_top]
      refine iSup_le fun i ↦ ?_
      by_cases hiγ : i ∈ γ
      · simp [hiγ]
      · by_cases hxi : x i = 0
        · simp [hiγ, hxi]
        · obtain ⟨k, rfl⟩ : i ∈ Set.range f := by
            by_contra hnot; exact hxi (hf_zero i hnot)
          have hmk : m ≤ k := by
            by_contra! hlt
            exact hiγ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩)
          rw [zeroOutFinset_of_notMem hiγ, ← ofReal_norm, ← hf_eq k]
          exact ENNReal.ofReal_le_ofReal (antitone_seqDecreasingRearrangement hx_bdd hmk)
  · refine le_iInf fun ⟨γ, hγ⟩ ↦ ?_
    rw [coordSubspaceSeqError_eq_coordProjSeqError ENNReal.top_ne_zero,
      coordProjSeqError_def, seqLpNorm_top]
    have hle : seqDecreasingRearrangement x m ≤
        seqDecreasingRearrangement (zeroOutFinset γ x) 0 := by
      simpa using le_seqDecreasingRearrangement_zeroOutFinset hx_bdd hγ 0
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    by_cases h0 : seqDecreasingRearrangement (zeroOutFinset γ x) 0 ≤ 0
    · simp [ENNReal.ofReal_of_nonpos h0]
    · push Not at h0
      obtain ⟨i₀, hi₀⟩ := TauCeti.exists_eq_decreasingRearrangement
        (tendsto_norm_zeroOutFinset hx γ) h0
      rw [seqDecreasingRearrangement_def, ← hi₀, ofReal_norm]
      exact le_iSup (fun i ↦ ‖zeroOutFinset γ x i‖ₑ) i₀

/-! ### 4. Coordinate $m$-Widths of Weighted Sequence Balls -/

/-- Existence of a bijection `σ : ℕ ≃ ι` sorting the nonzero coordinate moduli `‖Ψ (σ n)‖`. -/
theorem exists_enum_nonzero_weight {ι : Type*} [Infinite ι]
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    ∃ σ : ℕ ≃ ι, ∀ n, ‖Ψ (σ n)‖ = seqDecreasingRearrangement Ψ n :=
  exists_enum_of_infinite_pos (fun _ ↦ norm_nonneg _) hΨ_lim (fun i ↦ norm_pos_iff.mpr (hΨ_ne i))

/-- Strict positivity of `seqDecreasingRearrangement Ψ n` on an infinite index set when
every `Ψ i` is nonzero. -/
theorem seqDecreasingRearrangement_pos {ι : Type*} [Infinite ι]
    {Ψ : ι → ℂ} (hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖))) (hΨ_ne : ∀ i, Ψ i ≠ 0) (n : ℕ) :
    0 < seqDecreasingRearrangement Ψ n := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (α := ι) (n + 1)
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  exact lt_of_lt_of_le
    ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ norm_pos_iff.mpr (hΨ_ne i))
    (TauCeti.le_decreasingRearrangement hΨ_bdd hs fun i hi ↦ Finset.inf'_le _ hi)

/-- Worst-case coordinate projection error on `weightedSeqBall q Ψ` when `0 < q ≤ p ≤ ∞`. -/
theorem iSup_coordProjSeqError_weightedSeqBall_of_le {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqp : q ≤ p)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (γ : Finset ι) :
    (⨆ x : weightedSeqBall q Ψ, coordProjSeqError p γ x.1) =
      ENNReal.ofReal (seqDecreasingRearrangement (zeroOutFinset γ Ψ) 0) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hq0) hqp)
  have hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)) := hΨ_lim.bddAbove_range_of_cofinite
  have hΨγ_lim := tendsto_norm_zeroOutFinset hΨ_lim γ
  have hΨγ_bdd := bddAbove_norm_zeroOutFinset hΨ_bdd γ
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [mem_weightedSeqBall_iff] at hx
    let u : ι → ℂ := fun i ↦ x i / Ψ i
    have hu_p : seqLpNorm p u ≤ 1 := (seqLpNorm_anti_exponent hq0 hqp u).trans hx.2
    rw [coordProjSeqError_def]
    have hpoint : ∀ i, ‖zeroOutFinset γ x i‖ₑ ≤
        ENNReal.ofReal (seqDecreasingRearrangement (zeroOutFinset γ Ψ) 0) * ‖u i‖ₑ := by
      intro i
      by_cases hi : i ∈ γ
      · simp [hi]
      · have hxi : x i = Ψ i * u i := by dsimp [u]; exact (mul_div_cancel₀ _ (hΨ_ne i)).symm
        rw [zeroOutFinset_of_notMem hi, hxi, eNorm_mul, ← ofReal_norm]
        gcongr
        exact TauCeti.le_decreasingRearrangement hΨγ_bdd (s := {i}) (by simp)
          (fun j hj ↦ by rw [Finset.mem_singleton] at hj; subst hj; simp [hi])
    have hnorm : seqLpNorm p (zeroOutFinset γ x) ≤
        ENNReal.ofReal (seqDecreasingRearrangement (zeroOutFinset γ Ψ) 0) * seqLpNorm p u := by
      by_cases hp : p = ∞
      · subst hp; rw [seqLpNorm_top, seqLpNorm_top, ENNReal.mul_iSup]; exact iSup_mono hpoint
      · rw [seqLpNorm_eq_tsum hp0 hp, seqLpNorm_eq_tsum hp0 hp]
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
        set M := ENNReal.ofReal (seqDecreasingRearrangement (zeroOutFinset γ Ψ) 0)
        calc (∑' i, ‖zeroOutFinset γ x i‖ₑ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (∑' i, (M * ‖u i‖ₑ) ^ p.toReal) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow
                (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (hpoint i) hp_pos.le) (by positivity)
          _ = (M ^ p.toReal * ∑' i, ‖u i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.tsum_mul_left]
          _ = M * (∑' i, ‖u i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    exact hnorm.trans (mul_le_of_le_one_right' hu_p)
  · have hpos : 0 < seqDecreasingRearrangement (zeroOutFinset γ Ψ) 0 :=
      lt_of_lt_of_le (seqDecreasingRearrangement_pos hΨ_bdd hΨ_ne γ.card)
        (by simpa using le_seqDecreasingRearrangement_zeroOutFinset hΨ_bdd le_rfl 0)
    obtain ⟨i₀, hi₀⟩ := TauCeti.exists_eq_decreasingRearrangement hΨγ_lim hpos
    have hi₀_notMem : i₀ ∉ γ := fun hmem ↦ by
      have : ‖zeroOutFinset γ Ψ i₀‖ = 0 := by simp [hmem]
      rw [seqDecreasingRearrangement_def] at hpos
      linarith
    let x₀ : ι → ℂ := Pi.single i₀ (Ψ i₀)
    have hx₀_mem : x₀ ∈ weightedSeqBall q Ψ := by
      rw [mem_weightedSeqBall_iff]
      refine ⟨fun i hΨi ↦ absurd hΨi (hΨ_ne i), ?_⟩
      have hdiv : (fun i ↦ x₀ i / Ψ i) = Pi.single i₀ (1 : ℂ) := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [x₀, div_self (hΨ_ne i)]
        · simp [x₀, Pi.single_eq_of_ne hi]
      rw [hdiv, seqLpNorm_single hq0]; simp
    refine le_iSup_of_le ⟨x₀, hx₀_mem⟩ ?_
    have hzero_x₀ : zeroOutFinset γ x₀ = x₀ := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp [hi₀_notMem]
      · by_cases hiγ : i ∈ γ <;> simp [x₀, hi, hiγ]
    rw [coordProjSeqError_def, hzero_x₀, seqLpNorm_single hp0, ← ofReal_norm,
      seqDecreasingRearrangement_def, ← hi₀, zeroOutFinset_of_notMem hi₀_notMem]

/-- Coordinate subspace and coordinate projection $m$-widths of `weightedSeqBall q Ψ` when
`0 < q ≤ p ≤ ∞` (Stepanets / Shidlich Theorem A). -/
theorem coordWidth_weightedSeqBall_of_le {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqp : q ≤ p) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    coordSubspaceSeqWidth p m (weightedSeqBall q Ψ) =
        ENNReal.ofReal (seqDecreasingRearrangement Ψ m) ∧
      coordProjSeqWidth p m (weightedSeqBall q Ψ) =
        ENNReal.ofReal (seqDecreasingRearrangement Ψ m) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hq0) hqp)
  have hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)) := hΨ_lim.bddAbove_range_of_cofinite
  suffices h : coordProjSeqWidth p m (weightedSeqBall q Ψ) =
      ENNReal.ofReal (seqDecreasingRearrangement Ψ m) from
    ⟨(coordSubspaceSeqWidth_eq_coordProjSeqWidth hp0 m _).trans h, h⟩
  rw [coordProjSeqWidth_def]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_enum_nonzero_weight hΨ_lim hΨ_ne
    let γ : Finset ι := (Finset.range m).image σ
    refine iInf_le_of_le ⟨γ, by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range]⟩ ?_
    rw [iSup_coordProjSeqError_weightedSeqBall_of_le hq0 hqp hΨ_lim hΨ_ne γ]
    refine ENNReal.ofReal_le_ofReal (TauCeti.decreasingRearrangement_le_of_card_le
      (seqDecreasingRearrangement_nonneg hΨ_bdd m) (s := ∅) (by simp) fun i _ ↦ ?_)
    by_cases hi : i ∈ γ
    · simp [hi, seqDecreasingRearrangement_nonneg hΨ_bdd m]
    · obtain ⟨k, rfl⟩ := σ.surjective i
      have hmk : m ≤ k := by
        by_contra! hlt
        exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩)
      rw [zeroOutFinset_of_notMem hi, hσ k]
      exact antitone_seqDecreasingRearrangement hΨ_bdd hmk
  · refine le_iInf fun ⟨γ, hγ⟩ ↦ ?_
    rw [iSup_coordProjSeqError_weightedSeqBall_of_le hq0 hqp hΨ_lim hΨ_ne γ]
    exact ENNReal.ofReal_le_ofReal
      (by simpa using le_seqDecreasingRearrangement_zeroOutFinset hΨ_bdd hγ.le 0)

/-- Existence of a finite set `γ` of cardinality `m` achieving the top `m` coordinate weights. -/
theorem exists_topWeights_finset {ι : Type*} [Infinite ι]
    (m : ℕ) {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0))
    (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    ∃ γ : Finset ι, γ.card = m ∧ ∀ i ∈ γ, ∀ j ∉ γ, ‖Ψ j‖ ≤ ‖Ψ i‖ := by
  classical
  obtain ⟨σ, hσ⟩ := exists_enum_nonzero_weight hΨ_lim hΨ_ne
  have hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)) := hΨ_lim.bddAbove_range_of_cofinite
  refine ⟨(Finset.range m).image σ, by
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range], ?_⟩
  intro i hi j hj
  obtain ⟨ki, hki, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨kj, rfl⟩ := σ.surjective j
  have hki_lt : ki < m := Finset.mem_range.mp hki
  have hkj_ge : m ≤ kj := by
    by_contra! hlt
    exact hj (Finset.mem_image.mpr ⟨kj, Finset.mem_range.mpr hlt, rfl⟩)
  rw [hσ ki, hσ kj]
  exact antitone_seqDecreasingRearrangement hΨ_bdd (by omega)

private theorem seqDecreasingRearrangement_zeroOutFinset_of_topWeights {ι : Type*} [DecidableEq ι]
    {Ψ : ι → ℂ} (hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)))
    {γ : Finset ι} {m : ℕ} (hγ_card : γ.card = m)
    (hγ_top : ∀ i ∈ γ, ∀ j ∉ γ, ‖Ψ j‖ ≤ ‖Ψ i‖) (k : ℕ) :
    seqDecreasingRearrangement (zeroOutFinset γ Ψ) k = seqDecreasingRearrangement Ψ (m + k) := by
  apply le_antisymm _ (le_seqDecreasingRearrangement_zeroOutFinset hΨ_bdd hγ_card.le k)
  have hΨγ_bdd := bddAbove_norm_zeroOutFinset hΨ_bdd γ
  refine le_of_forall_lt fun a ha ↦ ?_
  by_cases ha0 : a < 0
  · exact ha0.trans_le (seqDecreasingRearrangement_nonneg hΨ_bdd (m + k))
  push Not at ha0
  obtain ⟨t, ht_card, hta⟩ := (TauCeti.lt_decreasingRearrangement_iff hΨγ_bdd ha0 k).mp ha
  have ht_disj : Disjoint γ t := Finset.disjoint_left.mpr fun i hiγ hit ↦ by
    have := hta i hit; simp [hiγ] at this; linarith
  rw [seqDecreasingRearrangement_def, TauCeti.lt_decreasingRearrangement_iff hΨ_bdd ha0 (m + k)]
  refine ⟨γ ∪ t,
    by rw [Finset.card_union_of_disjoint ht_disj, hγ_card, ht_card]; omega, fun x hx ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hxγ | hxt
  · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    have hj₀_notγ : j₀ ∉ γ := Finset.disjoint_right.mp ht_disj hj₀
    exact (by simpa [hj₀_notγ] using hta j₀ hj₀ : a < ‖Ψ j₀‖).trans_le (hγ_top x hxγ j₀ hj₀_notγ)
  · have hx_notγ : x ∉ γ := Finset.disjoint_right.mp ht_disj hxt
    simpa [hx_notγ] using hta x hxt

private theorem iSup_coordProjSeqError_weightedSeqBall_of_lt {ι : Type*} [DecidableEq ι]
    [Infinite ι]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞)
    {Ψ : ι → ℂ} (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (hsum : Summable (fun i ↦ ‖Ψ i‖ ^ (p.toReal * q.toReal / (q.toReal - p.toReal))))
    (γ : Finset ι) :
    (⨆ x : weightedSeqBall q Ψ, coordProjSeqError p γ x.1) =
      (∑' i, ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^
        (p.toReal * q.toReal / (q.toReal - p.toReal))) ^
        ((q.toReal - p.toReal) / (p.toReal * q.toReal)) := by
  obtain ⟨hp, hq0, hp_pos, hq_pos, hpq_real⟩ := lt_exponent_props hp0 hpq hq
  set r := p.toReal * q.toReal / (q.toReal - p.toReal)
  have hr_pos : 0 < r := by positivity
  have hinv_r : 1 / r = (q.toReal - p.toReal) / (p.toReal * q.toReal) := by dsimp [r]; field_simp
  rw [← hinv_r]
  have hconj : Real.HolderConjugate (q.toReal / p.toReal) (r / p.toReal) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hp_pos).mpr hpq_real, ?_⟩
    dsimp [r]; field_simp; ring
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [mem_weightedSeqBall_iff] at hx
    let u : ι → ℂ := fun i ↦ x i / Ψ i
    rw [coordProjSeqError_def, seqLpNorm_eq_tsum hp0 hp]
    have hprod : ∀ i, ‖zeroOutFinset γ x i‖ₑ ^ p.toReal =
        (ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ p.toReal) * (‖u i‖ₑ ^ p.toReal) := fun i ↦ by
      by_cases hi : i ∈ γ
      · simp [hi, ENNReal.zero_rpow_of_pos hp_pos]
      · have hxi : ‖x i‖ₑ = ENNReal.ofReal ‖Ψ i‖ * ‖u i‖ₑ := by
          rw [ofReal_norm, ← eNorm_mul, mul_div_cancel₀ _ (hΨ_ne i)]
        simp only [zeroOutFinset_of_notMem hi, hxi, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    have hholder := ennreal_tsum_inner_le_Lp_mul_Lq
      (fun i ↦ ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ p.toReal)
      (fun i ↦ ‖u i‖ₑ ^ p.toReal) hconj.symm
    have hpow1 : ∀ i, (ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ p.toReal) ^ (r / p.toReal) =
        ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ r :=
      fun i ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']
    have hpow2 : ∀ i, (‖u i‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal) = ‖u i‖ₑ ^ q.toReal :=
      fun i ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']
    simp_rw [hprod, hpow1, hpow2] at hholder ⊢
    have hu_le1 : (∑' i, ‖u i‖ₑ ^ q.toReal) ^ (1 / (q.toReal / p.toReal)) ≤ 1 := by
      have hle : (∑' i, ‖u i‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤ 1 := by
        simpa only [seqLpNorm_eq_tsum hq0 hq] using hx.2
      rw [show 1 / (q.toReal / p.toReal) = (1 / q.toReal) * p.toReal by field_simp,
        ENNReal.rpow_mul]
      exact ENNReal.rpow_le_one hle hp_pos.le
    calc (∑' i, ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ p.toReal * ‖u i‖ₑ ^ p.toReal) ^
          (1 / p.toReal)
        ≤ ((∑' i, ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ r) ^ (1 / (r / p.toReal))) ^
            (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (hholder.trans (mul_le_of_le_one_right' hu_le1)) (by positivity)
      _ = (∑' i, ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ r) ^ (1 / r) := by
          rw [← ENNReal.rpow_mul]; congr 1; field_simp
  · have hsum_γ : Summable (fun i ↦ ‖zeroOutFinset γ Ψ i‖ ^ r) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (fun i ↦ by by_cases hi : i ∈ γ <;>
          simp [hi, Real.zero_rpow hr_pos.ne', Real.rpow_nonneg (norm_nonneg _) _]) hsum
    set S : ℝ := ∑' i, ‖zeroOutFinset γ Ψ i‖ ^ r
    have hS_pos : 0 < S := by
      obtain ⟨i₀, hi₀⟩ := (Set.infinite_univ.sdiff γ.finite_toSet).nonempty
      rw [Set.mem_sdiff, Finset.mem_coe] at hi₀
      have hterm0 : ‖zeroOutFinset γ Ψ i₀‖ ^ r = ‖Ψ i₀‖ ^ r := by rw [zeroOutFinset_of_notMem hi₀.2]
      exact lt_of_lt_of_le (hterm0 ▸ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hΨ_ne i₀)) r)
        (hsum_γ.le_tsum i₀ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    let α : ℝ := p.toReal / (q.toReal - p.toReal)
    let x₀ : ι → ℂ := fun i ↦
      if i ∈ γ then 0 else Ψ i * ((‖Ψ i‖ ^ α / S ^ (1 / q.toReal) : ℝ) : ℂ)
    have hx₀_mem : x₀ ∈ weightedSeqBall q Ψ := by
      rw [mem_weightedSeqBall_iff]
      refine ⟨fun i hΨi ↦ absurd hΨi (hΨ_ne i), ?_⟩
      rw [seqLpNorm_eq_tsum hq0 hq]
      have hnorm_q : ∀ i, ‖x₀ i / Ψ i‖ₑ ^ q.toReal =
          ENNReal.ofReal (‖zeroOutFinset γ Ψ i‖ ^ r / S) := fun i ↦ by
        by_cases hi : i ∈ γ
        · simp [x₀, hi, ENNReal.zero_rpow_of_pos hq_pos, Real.zero_rpow hr_pos.ne']
        · have hdiv : x₀ i / Ψ i = ((‖Ψ i‖ ^ α / S ^ (1 / q.toReal) : ℝ) : ℂ) := by
            simp [x₀, hi, mul_div_cancel_left₀ _ (hΨ_ne i)]
          have hnn : 0 ≤ ‖Ψ i‖ ^ α / S ^ (1 / q.toReal) :=
            div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS_pos.le _)
          rw [← ofReal_norm, hdiv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
            ENNReal.ofReal_rpow_of_nonneg hnn hq_pos.le]
          congr 1
          rw [zeroOutFinset_of_notMem hi,
            Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS_pos.le _),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hS_pos.le,
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          congr 2; dsimp [α, r]; ring
      simp_rw [hnorm_q]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_γ.div_const S),
        tsum_div_const, div_self hS_pos.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
    refine le_iSup_of_le ⟨x₀, hx₀_mem⟩ ?_
    rw [coordProjSeqError_def, seqLpNorm_eq_tsum hp0 hp]
    have hnorm_p : ∀ i, ‖zeroOutFinset γ x₀ i‖ₑ ^ p.toReal =
        ENNReal.ofReal (‖zeroOutFinset γ Ψ i‖ ^ r / S ^ (p.toReal / q.toReal)) := fun i ↦ by
      by_cases hi : i ∈ γ
      · simp [hi, ENNReal.zero_rpow_of_pos hp_pos, Real.zero_rpow hr_pos.ne']
      · have hnn : 0 ≤ ‖Ψ i‖ ^ α / S ^ (1 / q.toReal) :=
          div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS_pos.le _)
        have hnorm_x : ‖x₀ i‖ = ‖Ψ i‖ ^ (1 + α) / S ^ (1 / q.toReal) := by
          simp only [x₀, hi, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hnn]
          rw [mul_div_assoc', ← Real.rpow_one_add' (norm_nonneg _) (by positivity)]
        have hnn2 : 0 ≤ ‖Ψ i‖ ^ (1 + α) / S ^ (1 / q.toReal) :=
          div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS_pos.le _)
        rw [zeroOutFinset_of_notMem hi, ← ofReal_norm, hnorm_x,
          ENNReal.ofReal_rpow_of_nonneg hnn2 hp_pos.le]
        congr 1
        rw [zeroOutFinset_of_notMem hi,
          Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hS_pos.le _),
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hS_pos.le, one_div_mul_eq_div]
        congr 2; dsimp [α, r]; field_simp; ring
    simp_rw [hnorm_p]
    have htsum_p : ∑' i, ENNReal.ofReal (‖zeroOutFinset γ Ψ i‖ ^ r / S ^ (p.toReal / q.toReal)) =
        ENNReal.ofReal (S ^ (p.toReal / r)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_γ.div_const _),
        tsum_div_const]
      change ENNReal.ofReal (S / S ^ (p.toReal / q.toReal)) = ENNReal.ofReal (S ^ (p.toReal / r))
      rw [show S / S ^ (p.toReal / q.toReal) = S ^ (1 : ℝ) / S ^ (p.toReal / q.toReal) by
        rw [Real.rpow_one], ← Real.rpow_sub hS_pos]
      congr 2; dsimp [r]; field_simp
    have hS_coe : ∑' i, ENNReal.ofReal ‖zeroOutFinset γ Ψ i‖ ^ r = ENNReal.ofReal S := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_γ]
      exact tsum_congr fun i ↦ ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le
    rw [htsum_p, hS_coe,
      ENNReal.ofReal_rpow_of_nonneg hS_pos.le (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hS_pos.le _) (by positivity),
      ← Real.rpow_mul hS_pos.le]
    field_simp; exact le_rfl

/-- Coordinate subspace and coordinate projection $m$-widths of `weightedSeqBall q Ψ` when
`0 < p < q < ∞` (Stepanets / Shidlich Theorem 1). -/
theorem coordWidth_weightedSeqBall_of_lt {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (hsum : Summable (fun i ↦ ‖Ψ i‖ ^ (p.toReal * q.toReal / (q.toReal - p.toReal)))) :
    coordSubspaceSeqWidth p m (weightedSeqBall q Ψ) =
        (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^
          (p.toReal * q.toReal / (q.toReal - p.toReal))) ^
          ((q.toReal - p.toReal) / (p.toReal * q.toReal)) ∧
      coordProjSeqWidth p m (weightedSeqBall q Ψ) =
        (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^
          (p.toReal * q.toReal / (q.toReal - p.toReal))) ^
          ((q.toReal - p.toReal) / (p.toReal * q.toReal)) := by
  obtain ⟨_, _, hp_pos, hq_pos, hpq_real⟩ := lt_exponent_props hp0 hpq hq
  set r := p.toReal * q.toReal / (q.toReal - p.toReal)
  have hr_pos : 0 < r := by positivity
  have hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)) := hΨ_lim.bddAbove_range_of_cofinite
  suffices h : coordProjSeqWidth p m (weightedSeqBall q Ψ) =
      (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^
        (p.toReal * q.toReal / (q.toReal - p.toReal))) ^
        ((q.toReal - p.toReal) / (p.toReal * q.toReal)) from
    ⟨(coordSubspaceSeqWidth_eq_coordProjSeqWidth hp0 m _).trans h, h⟩
  rw [coordProjSeqWidth_def]
  apply le_antisymm
  · obtain ⟨γ₀, hγ₀_card, hγ₀_top⟩ := exists_topWeights_finset m hΨ_lim hΨ_ne
    refine iInf_le_of_le ⟨γ₀, hγ₀_card⟩ ?_
    rw [iSup_coordProjSeqError_weightedSeqBall_of_lt hp0 hpq hq hΨ_ne hsum γ₀,
      tsum_ennreal_rpow_zeroOut_eq_rearrangement hΨ_lim hr_pos γ₀]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ?_) (by positivity)
    rw [seqDecreasingRearrangement_zeroOutFinset_of_topWeights hΨ_bdd hγ₀_card hγ₀_top j]
  · refine le_iInf fun ⟨γ, hγ⟩ ↦ ?_
    rw [iSup_coordProjSeqError_weightedSeqBall_of_lt hp0 hpq hq hΨ_ne hsum γ,
      tsum_ennreal_rpow_zeroOut_eq_rearrangement hΨ_lim hr_pos γ]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ?_) (by positivity)
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (le_seqDecreasingRearrangement_zeroOutFinset hΨ_bdd hγ.le j))
      hr_pos.le

/-- Attainment of the coordinate subspace $m$-width when `γ` selects the `m` largest weights. -/
theorem iSup_coordSubspaceSeqError_eq_coordWidth_of_topWeights {ι : Type*} [DecidableEq ι]
    [Infinite ι]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (hsum : Summable (fun i ↦ ‖Ψ i‖ ^ (p.toReal * q.toReal / (q.toReal - p.toReal))))
    {γ : Finset ι} (hγ_card : γ.card = m) (hγ_top : ∀ i ∈ γ, ∀ j ∉ γ, ‖Ψ j‖ ≤ ‖Ψ i‖) :
    (⨆ x : weightedSeqBall q Ψ, coordSubspaceSeqError p γ x.1) =
      coordSubspaceSeqWidth p m (weightedSeqBall q Ψ) := by
  obtain ⟨_, _, hp_pos, hq_pos, hpq_real⟩ := lt_exponent_props hp0 hpq hq
  set r := p.toReal * q.toReal / (q.toReal - p.toReal)
  have hr_pos : 0 < r := by positivity
  have hΨ_bdd : BddAbove (Set.range (fun i ↦ ‖Ψ i‖)) := hΨ_lim.bddAbove_range_of_cofinite
  simp_rw [coordSubspaceSeqError_eq_coordProjSeqError hp0]
  rw [iSup_coordProjSeqError_weightedSeqBall_of_lt hp0 hpq hq hΨ_ne hsum γ,
    (coordWidth_weightedSeqBall_of_lt hp0 hpq hq m hΨ_lim hΨ_ne hsum).1,
    tsum_ennreal_rpow_zeroOut_eq_rearrangement hΨ_lim hr_pos γ]
  congr 1
  exact tsum_congr fun j ↦ by
    rw [seqDecreasingRearrangement_zeroOutFinset_of_topWeights hΨ_bdd hγ_card hγ_top j]

/-- Coordinate subspace and coordinate projection $m$-widths of `weightedSeqBall ∞ Ψ` when
`0 < p < ∞`. -/
theorem coordWidth_weightedSeqBall_top {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    coordSubspaceSeqWidth p m (weightedSeqBall ∞ Ψ) =
        (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^ p.toReal) ^
          (1 / p.toReal) ∧
      coordProjSeqWidth p m (weightedSeqBall ∞ Ψ) =
        (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^ p.toReal) ^
          (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  suffices h : coordProjSeqWidth p m (weightedSeqBall ∞ Ψ) =
      (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^ p.toReal) ^
        (1 / p.toReal) from
    ⟨(coordSubspaceSeqWidth_eq_coordProjSeqWidth hp0 m _).trans h, h⟩
  have hΨ_mem : Ψ ∈ weightedSeqBall ∞ Ψ := by
    rw [mem_weightedSeqBall_iff]
    refine ⟨fun _ h ↦ h, ?_⟩
    rw [seqLpNorm_top]
    exact iSup_le fun i ↦ by simp [div_self (hΨ_ne i)]
  apply le_antisymm
  · rw [coordProjSeqWidth_def]
    obtain ⟨σ, hσ⟩ := exists_enum_nonzero_weight hΨ_lim hΨ_ne
    let γ : Finset ι := (Finset.range m).image σ
    have hγ_card : γ.card = m := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range]
    refine iInf_le_of_le ⟨γ, hγ_card⟩ ?_
    refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [mem_weightedSeqBall_iff] at hx
    have hle_Ψ : ∀ i, ‖zeroOutFinset γ x i‖ₑ ≤ ‖zeroOutFinset γ Ψ i‖ₑ := fun i ↦ by
      by_cases hi : i ∈ γ
      · simp [hi]
      · have hdiv : ‖x i / Ψ i‖ₑ ≤ 1 :=
          (enorm_le_seqLpNorm ENNReal.top_ne_zero (fun j ↦ x j / Ψ j) i).trans hx.2
        have hxi : ‖x i‖ₑ = ‖Ψ i‖ₑ * ‖x i / Ψ i‖ₑ := by
          rw [← eNorm_mul, mul_div_cancel₀ _ (hΨ_ne i)]
        rw [zeroOutFinset_of_notMem hi, zeroOutFinset_of_notMem hi, hxi]
        exact mul_le_of_le_one_right' hdiv
    refine (seqLpNorm_mono_norm hp0 hle_Ψ).trans ?_
    rw [seqLpNorm_eq_tsum hp0 hp, ← σ.tsum_eq fun i ↦ ‖zeroOutFinset γ Ψ i‖ₑ ^ p.toReal,
      ← ennreal_sum_add_tsum_nat_add (fun j ↦ ‖zeroOutFinset γ Ψ (σ j)‖ₑ ^ p.toReal) m]
    have hhead : ∑ j ∈ Finset.range m, ‖zeroOutFinset γ Ψ (σ j)‖ₑ ^ p.toReal = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hmem : σ j ∈ γ := Finset.mem_image.mpr ⟨j, hj, rfl⟩
        simp [hmem, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hhead, zero_add]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ?_) (by positivity)
    have hnot : σ (m + j) ∉ γ := by
      simp only [γ, Finset.mem_image, Finset.mem_range, σ.injective.eq_iff]
      rintro ⟨k, hk, hkj⟩; omega
    rw [zeroOutFinset_of_notMem hnot, ← ofReal_norm, hσ (m + j)]
  · rw [coordProjSeqWidth_def]
    refine le_iInf fun ⟨γ, hγ⟩ ↦ le_iSup_of_le ⟨Ψ, hΨ_mem⟩ ?_
    rw [← coordSubspaceSeqError_eq_coordProjSeqError hp0]
    exact (bestNTermSeqError_eq_tsum hp0 hp m hΨ_lim).symm.trans_le
      (iInf_le (fun γ' : {γ' : Finset ι // γ'.card ≤ m} ↦ coordSubspaceSeqError p γ'.1 Ψ)
        ⟨γ, hγ.le⟩)

end Approximation
