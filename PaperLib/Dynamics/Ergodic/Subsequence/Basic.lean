/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Pointwise Universally Good and Ergodic Subsequences, Lacunary Reduction, and Abel Summation

Foundational API for ergodic averages along integer subsequences, pointwise universally $L^p$-good,
pointwise universally $L^p$-ergodic, and mean $L^2$-ergodic sequences, together with nontrivial
witnesses, the lacunary subsequence convergence trick (Frantzikinakis--Lesigne--Wierdl
Corollary A.2), and power-weighted Cesàro / Abel summation (Frantzikinakis--Lesigne--Wierdl
Lemma A.3) with its pointwise ergodic consequence.

## Main declarations

- `PaperLib.Dynamics.ergodicSubseqAverage`
  (`_def`, `_zero`, `_id`, `_add`, `_sub`, `_smul`, `_const`).
- `PaperLib.Dynamics.IsPointwiseUniversallyGood` (`_def`, `_iff`, `.mono`),
  `PaperLib.Dynamics.IsPointwiseUniversallyErgodic` (`_def`, `_iff`, `.mono`),
  `PaperLib.Dynamics.IsMeanErgodicSeq` (`_def`, `_iff`),
  `PaperLib.Dynamics.isPointwiseUniversallyGood_of_isPointwiseUniversallyErgodic`,
  `PaperLib.Dynamics.isMeanErgodicSeq_of_isPointwiseUniversallyErgodic`.
- `PaperLib.Dynamics.isPointwiseUniversallyErgodic_id_one`,
  `PaperLib.Dynamics.not_isPointwiseUniversallyErgodic_zero`,
  `PaperLib.Dynamics.not_isMeanErgodicSeq_zero`,
  `PaperLib.Dynamics.exists_isPointwiseUniversallyErgodic`,
  `PaperLib.Dynamics.exists_not_isPointwiseUniversallyErgodic`,
  `PaperLib.Dynamics.exists_isPointwiseUniversallyGood`,
  `PaperLib.Dynamics.exists_not_isPointwiseUniversallyGood`,
  `PaperLib.Dynamics.exists_isMeanErgodicSeq`, `PaperLib.Dynamics.exists_not_isMeanErgodicSeq`.
- `PaperLib.Dynamics.tendsto_div_sum_Icc_of_lacunary`,
  `PaperLib.Dynamics.tendsto_div_sum_Icc_atTop_of_lacunary`,
  `PaperLib.Dynamics.tendsto_div_sum_Icc_ennreal_of_lacunary`,
  `PaperLib.Dynamics.ae_tendsto_div_sum_Icc_of_lacunary`,
  `PaperLib.Dynamics.ae_tendsto_div_sum_Icc_ennreal_of_lacunary`,
  `PaperLib.Dynamics.tendsto_limsup_rpow_lacunary_ratio`.
- `PaperLib.Dynamics.tendsto_rpow_neg_sum_div_rpow`,
  `PaperLib.Dynamics.tendsto_power_weighted_sum_of_cesaro`,
  `PaperLib.Dynamics.ae_tendsto_power_weighted_birkhoff_condExp`.
-/

public section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.Dynamics

universe u

/-! ### 1. Subsequence Ergodic Averages and Universal Ergodicity Predicates -/

section ErgodicSubseqAverage

/-- The $N$-th ergodic average $\frac{1}{N} \sum_{k=0}^{N-1} f(T^{a_k} x)$ of $f : X \to \mathbb{R}$
along $a : \mathbb{N} \to \mathbb{N}$ under $T : X \to X$. -/
noncomputable def ergodicSubseqAverage {X : Type*} (a : ℕ → ℕ) (T : X → X) (f : X → ℝ)
    (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (T^[a k] x)

lemma ergodicSubseqAverage_def {X : Type*} (a : ℕ → ℕ) (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    ergodicSubseqAverage a T f N x = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (T^[a k] x) :=
  Eq.symm rfl

@[simp, grind =]
lemma ergodicSubseqAverage_zero {X : Type*} (a : ℕ → ℕ) (T : X → X) (f : X → ℝ) (x : X) :
    ergodicSubseqAverage a T f 0 x = 0 := by simp [ergodicSubseqAverage_def]

/-- Along `id`, `ergodicSubseqAverage` coincides with Mathlib's `birkhoffAverage`. -/
lemma ergodicSubseqAverage_id {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    ergodicSubseqAverage id T f N x = birkhoffAverage ℝ T f N x := by
  simp [ergodicSubseqAverage_def, birkhoffAverage, birkhoffSum, smul_eq_mul]

lemma ergodicSubseqAverage_add {X : Type*} (a : ℕ → ℕ) (T : X → X) (f g : X → ℝ) (N : ℕ) (x : X) :
    ergodicSubseqAverage a T (f + g) N x =
      ergodicSubseqAverage a T f N x + ergodicSubseqAverage a T g N x := by
  simp [ergodicSubseqAverage_def, Finset.sum_add_distrib, mul_add]

lemma ergodicSubseqAverage_sub {X : Type*} (a : ℕ → ℕ) (T : X → X) (f g : X → ℝ) (N : ℕ) (x : X) :
    ergodicSubseqAverage a T (f - g) N x =
      ergodicSubseqAverage a T f N x - ergodicSubseqAverage a T g N x := by
  simp [ergodicSubseqAverage_def, Finset.sum_sub_distrib, mul_sub]

lemma ergodicSubseqAverage_smul {X : Type*} (a : ℕ → ℕ) (T : X → X) (c : ℝ) (f : X → ℝ)
    (N : ℕ) (x : X) :
    ergodicSubseqAverage a T (c • f) N x = c * ergodicSubseqAverage a T f N x := by
  simp only [ergodicSubseqAverage_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma ergodicSubseqAverage_const {X : Type*} (a : ℕ → ℕ) (T : X → X) (c : ℝ) {N : ℕ} (hN : N ≠ 0)
    (x : X) : ergodicSubseqAverage a T (fun _ ↦ c) N x = c := by
  rw [ergodicSubseqAverage_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN) c

end ErgodicSubseqAverage

section Predicates

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ is *pointwise universally $L^p$-good* if for every
probability-preserving dynamical system $(X, \mu, T)$ in universe `u` and every $f \in L^p(\mu)$,
the ergodic averages along $a$ converge $\mu$-almost everywhere to a finite real limit. -/
def IsPointwiseUniversallyGood (p : ENNReal) (a : ℕ → ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f p μ →
      ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ergodicSubseqAverage a T f N x) atTop (nhds L)

lemma isPointwiseUniversallyGood_def (p : ENNReal) (a : ℕ → ℕ) :
    IsPointwiseUniversallyGood.{u} p a =
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
        MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f p μ →
          ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ergodicSubseqAverage a T f N x) atTop (nhds L) :=
  propext Iff.rfl

lemma isPointwiseUniversallyGood_iff (p : ENNReal) (a : ℕ → ℕ) :
    IsPointwiseUniversallyGood.{u} p a ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
        MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f p μ →
          ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ergodicSubseqAverage a T f N x) atTop (nhds L) :=
  Iff.rfl

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ is *pointwise universally $L^p$-ergodic* if for
every probability-preserving dynamical system $(X, \mu, T)$ in universe `u` and every
$f \in L^p(\mu)$, the ergodic averages along $a$ converge $\mu$-almost everywhere to
$\mu[f \mid \mathcal{I}_T]$. -/
def IsPointwiseUniversallyErgodic (p : ENNReal) (a : ℕ → ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f p μ →
      ∀ᵐ x ∂μ, Tendsto (fun N ↦ ergodicSubseqAverage a T f N x) atTop
        (nhds (μ[f | MeasurableSpace.invariants T] x))

lemma isPointwiseUniversallyErgodic_def (p : ENNReal) (a : ℕ → ℕ) :
    IsPointwiseUniversallyErgodic.{u} p a =
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
        MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f p μ →
          ∀ᵐ x ∂μ, Tendsto (fun N ↦ ergodicSubseqAverage a T f N x) atTop
            (nhds (μ[f | MeasurableSpace.invariants T] x)) := propext Iff.rfl

lemma isPointwiseUniversallyErgodic_iff (p : ENNReal) (a : ℕ → ℕ) :
    IsPointwiseUniversallyErgodic.{u} p a ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
        MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f p μ →
          ∀ᵐ x ∂μ, Tendsto (fun N ↦ ergodicSubseqAverage a T f N x) atTop
            (nhds (μ[f | MeasurableSpace.invariants T] x)) := Iff.rfl

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ is *mean $L^2$-ergodic* if for every
probability-preserving dynamical system $(X, \mu, T)$ in universe `u` and every $f \in L^2(\mu)$,
the ergodic averages along $a$ converge in $L^2(\mu)$ to $\mu[f \mid \mathcal{I}_T]$. -/
def IsMeanErgodicSeq (a : ℕ → ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f 2 μ →
      Tendsto (fun N ↦ eLpNorm
        (fun x ↦ ergodicSubseqAverage a T f N x - μ[f | MeasurableSpace.invariants T] x) 2 μ)
        atTop (nhds 0)

lemma isMeanErgodicSeq_def (a : ℕ → ℕ) :
    IsMeanErgodicSeq.{u} a =
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
        MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f 2 μ →
          Tendsto (fun N ↦ eLpNorm
            (fun x ↦ ergodicSubseqAverage a T f N x - μ[f | MeasurableSpace.invariants T] x) 2 μ)
            atTop (nhds 0) := propext Iff.rfl

lemma isMeanErgodicSeq_iff (a : ℕ → ℕ) :
    IsMeanErgodicSeq.{u} a ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
        MeasurePreserving T μ μ → ∀ f : X → ℝ, MemLp f 2 μ →
          Tendsto (fun N ↦ eLpNorm
            (fun x ↦ ergodicSubseqAverage a T f N x - μ[f | MeasurableSpace.invariants T] x) 2 μ)
            atTop (nhds 0) := Iff.rfl

/-- Monotonicity of `IsPointwiseUniversallyGood` in $p \le q$. -/
theorem IsPointwiseUniversallyGood.mono {p q : ENNReal} {a : ℕ → ℕ} (hpq : p ≤ q)
    (h : IsPointwiseUniversallyGood.{u} p a) : IsPointwiseUniversallyGood.{u} q a :=
  fun μ _ T hT f hf ↦ h μ T hT f (hf.mono_exponent hpq)

/-- Monotonicity of `IsPointwiseUniversallyErgodic` in $p \le q$. -/
theorem IsPointwiseUniversallyErgodic.mono {p q : ENNReal} {a : ℕ → ℕ} (hpq : p ≤ q)
    (h : IsPointwiseUniversallyErgodic.{u} p a) : IsPointwiseUniversallyErgodic.{u} q a :=
  fun μ _ T hT f hf ↦ h μ T hT f (hf.mono_exponent hpq)

/-- Every pointwise universally $L^p$-ergodic sequence is pointwise universally $L^p$-good. -/
theorem isPointwiseUniversallyGood_of_isPointwiseUniversallyErgodic {p : ENNReal} {a : ℕ → ℕ}
    (h : IsPointwiseUniversallyErgodic.{u} p a) : IsPointwiseUniversallyGood.{u} p a :=
  fun μ _ T hT f hf ↦ (h μ T hT f hf).mono fun _ hx ↦ ⟨_, hx⟩

private lemma eLpNorm_ergodicSubseqAverage_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) (a : ℕ → ℕ) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (N : ℕ) :
    eLpNorm (fun x ↦ ergodicSubseqAverage a T f N x) 2 μ ≤ eLpNorm f 2 μ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [ergodicSubseqAverage_zero]
  · rw [show (fun x ↦ ergodicSubseqAverage a T f N x) =
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (fun x ↦ f (T^[a k] x))) by
      ext x; simp [ergodicSubseqAverage_def, smul_eq_mul], eLpNorm_const_smul]
    have htri : eLpNorm (∑ k ∈ Finset.range N, fun x ↦ f (T^[a k] x)) 2 μ ≤
        (N : ℝ≥0∞) * eLpNorm f 2 μ := by
      refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
      have hsum : ∑ k ∈ Finset.range N, eLpNorm (fun x ↦ f (T^[a k] x)) 2 μ =
          ∑ _k ∈ Finset.range N, eLpNorm f 2 μ := Finset.sum_congr rfl fun k _ ↦
        eLpNorm_comp_measurePreserving (g := f) (p := 2) hf (hT.iterate (a k))
      simp [hsum]
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)), ENNReal.ofReal_natCast]
    exact (mul_le_mul_right htri _).trans_eq <| by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN)
        (ENNReal.natCast_ne_top N), one_mul]

private lemma tendsto_eLpNorm_ergodicSubseqAverage_of_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {a : ℕ → ℕ} {g : X → ℝ} (hg_meas : AEStronglyMeasurable g μ) {M : ℕ}
    (hg_bdd : ∀ x, |g x| ≤ (M : ℝ))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun N ↦ ergodicSubseqAverage a T g N x) atTop
      (nhds (μ[g | MeasurableSpace.invariants T] x))) :
    Tendsto (fun N ↦ eLpNorm
      (fun x ↦ ergodicSubseqAverage a T g N x - μ[g | MeasurableSpace.invariants T] x) 2 μ)
      atTop (nhds 0) := by
  have havg_meas (N : ℕ) : AEStronglyMeasurable (fun x ↦ ergodicSubseqAverage a T g N x) μ := by
    simpa [ergodicSubseqAverage_def] using (Finset.aestronglyMeasurable_fun_sum (Finset.range N)
      fun k _ ↦ hg_meas.comp_measurePreserving (hT.iterate (a k))).const_mul (N : ℝ)⁻¹
  have havg_bdd (N : ℕ) (x : X) : |ergodicSubseqAverage a T g N x| ≤ (M : ℝ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [ergodicSubseqAverage_zero]
    · rw [ergodicSubseqAverage_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ hg_bdd _)) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN) (M : ℝ)
  have hce_bdd : ∀ᵐ x ∂μ, |μ[g | MeasurableSpace.invariants T] x| ≤ (M : ℝ) :=
    hae.mono fun x hx ↦ le_of_tendsto hx.abs (Eventually.of_forall fun N ↦ havg_bdd N x)
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) (by norm_num)
    (Eventually.of_forall havg_meas) (memLp_const (1 : ℝ)) (C := (2 * M : ℕ))
    (Eventually.of_forall fun N ↦ hce_bdd.mono fun x hx ↦ ?_) hae
  rw [Real.eNorm_eq_ofReal_abs, eNorm_one, mul_one, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal <| (abs_sub _ _).trans (by push_cast; linarith [havg_bdd N x, hx])

/-- Every pointwise universally $L^p$-ergodic sequence (for any $p \in [0, \infty]$) is mean
$L^2$-ergodic via bounded truncation, dominated convergence, and $L^2$-contractivity. -/
theorem isMeanErgodicSeq_of_isPointwiseUniversallyErgodic {p : ENNReal} {a : ℕ → ℕ}
    (h : IsPointwiseUniversallyErgodic.{u} p a) : IsMeanErgodicSeq.{u} a := by
  intro X _ μ _ T hT f hf
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let g : ℕ → X → ℝ := fun M x ↦ max (-(M : ℝ)) (min (M : ℝ) (f x))
  have hg_meas (M : ℕ) : AEStronglyMeasurable (g M) μ :=
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hf.aestronglyMeasurable)
  have hg_bdd (M : ℕ) (x : X) : |g M x| ≤ (M : ℝ) := abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hg_diff (M : ℕ) (x : X) : |g M x - f x| ≤ 2 * |f x| := by
    have hgle : |g M x| ≤ |f x| := abs_le.mpr ⟨by
      dsimp only [g]; rcases le_total (f x) (M : ℝ) with h1 | h1
      · rcases le_total (-(M : ℝ)) (f x) with h2 | h2
        · rw [min_eq_right h1, max_eq_right h2]; exact neg_abs_le _
        · rw [min_eq_right h1, max_eq_left h2]; linarith [neg_abs_le (f x)]
      · rw [min_eq_left h1, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M])]
        linarith [abs_nonneg (f x), Nat.cast_nonneg (α := ℝ) M],
      max_le (by linarith [abs_nonneg (f x), Nat.cast_nonneg (α := ℝ) M])
        ((min_le_right _ _).trans (le_abs_self _))⟩
    linarith [abs_sub (g M x) (f x)]
  have hg_tend : ∀ᵐ x ∂μ, Tendsto (fun M ↦ g M x) atTop (nhds (f x)) :=
    Eventually.of_forall fun x ↦ by
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge |f x|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
      have hfx := abs_le.mp (hM₀.trans (Nat.cast_le.mpr hM))
      simp [g, min_eq_right hfx.2, max_eq_right hfx.1]
  have htrunc : Tendsto (fun M ↦ eLpNorm (g M - f) 2 μ) atTop (nhds 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) (by norm_num)
      (Eventually.of_forall hg_meas) hf (C := 2) (Eventually.of_forall fun M ↦
        Eventually.of_forall fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact ENNReal.ofReal_le_ofReal (hg_diff M x)) hg_tend
  obtain ⟨M, hM_lt⟩ : ∃ M : ℕ, eLpNorm (f - g M) 2 μ < ε / 3 := by
    obtain ⟨M, hM⟩ := ((ENNReal.tendsto_nhds_zero.mp htrunc) (ε / 4)
      (ENNReal.div_pos hε.ne' (by norm_num))).exists
    rw [← eLpNorm_neg (g M - f), neg_sub] at hM
    exact ⟨M, lt_of_le_of_lt hM (ENNReal.div_lt_div_left hε.ne' hε_top (by norm_num))⟩
  have hg_memLp (q : ENNReal) : MemLp (g M) q μ := MemLp.of_bound (hg_meas M) (M : ℝ)
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd M x)
  have hg_L2 := tendsto_eLpNorm_ergodicSubseqAverage_of_bounded hT (hg_meas M) (hg_bdd M)
    (h μ T hT (g M) (hg_memLp p))
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hg_L2) (ε / 3)
    (ENNReal.div_pos hε.ne' (by norm_num))] with N hN
  have hcond_sub : (fun x ↦ μ[f | MeasurableSpace.invariants T] x -
      μ[g M | MeasurableSpace.invariants T] x) =ᵐ[μ] μ[f - g M | MeasurableSpace.invariants T] :=
    (condExp_sub (m := MeasurableSpace.invariants T)
      (hf.integrable (by norm_num)) ((hg_memLp 2).integrable (by norm_num))).symm
  have hsplit : (fun x ↦ ergodicSubseqAverage a T f N x - μ[f | MeasurableSpace.invariants T] x) =
      (fun x ↦ ergodicSubseqAverage a T (f - g M) N x) +
      ((fun x ↦ ergodicSubseqAverage a T (g M) N x - μ[g M | MeasurableSpace.invariants T] x) -
        (fun x ↦ μ[f | MeasurableSpace.invariants T] x -
          μ[g M | MeasurableSpace.invariants T] x)) := by
    ext x; simp only [Pi.add_apply, Pi.sub_apply, ergodicSubseqAverage_sub]; ring
  have h1 := eLpNorm_ergodicSubseqAverage_le hT a (hf.aestronglyMeasurable.sub (hg_meas M)) N
  have h3 : eLpNorm (fun x ↦ μ[f | MeasurableSpace.invariants T] x -
      μ[g M | MeasurableSpace.invariants T] x) 2 μ ≤ eLpNorm (f - g M) 2 μ :=
    (eLpNorm_congr_ae hcond_sub).trans_le (eLpNorm_condExp_le_eLpNorm (f - g M) (by norm_num))
  refine ((hsplit ▸ eLpNorm_add_le (by norm_num)).trans
      (add_le_add_right (eLpNorm_sub_le (by norm_num)) _)).trans ?_
  refine (add_le_add (h1.trans hM_lt.le) (add_le_add hN (h3.trans hM_lt.le))).trans_eq ?_
  rw [← add_assoc, ← ENNReal.add_div, ← ENNReal.add_div,
    show ε + ε + ε = ε * 3 by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one],
    ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end Predicates

/-! ### 2. Nontrivial Witnesses -/

section Witnesses

/-- By Birkhoff's pointwise ergodic theorem, `id` is pointwise universally $L^1$-ergodic. -/
theorem isPointwiseUniversallyErgodic_id_one : IsPointwiseUniversallyErgodic.{u} 1 id :=
  fun _ _ T hT _ hf ↦ (hT.ae_tendsto_birkhoffAverage_condExp (hf.integrable le_rfl)).mono
    fun _ hx ↦ by simpa [ergodicSubseqAverage_id] using hx

private abbrev SwapTwo := ULift.{u} (Fin 2)

private noncomputable def swapTwoMeasure : Measure SwapTwo.{u} :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨0⟩ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨1⟩

private def swapTwoMap : SwapTwo.{u} → SwapTwo.{u} := fun x ↦ ⟨x.down + 1⟩

private def swapTwoObs : SwapTwo.{u} → ℝ := fun x ↦ if x.down = 0 then 1 else 0

private lemma isProbabilityMeasure_swapTwoMeasure : IsProbabilityMeasure swapTwoMeasure.{u} := by
  refine ⟨?_⟩
  simp only [swapTwoMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma measurable_swapTwo {α : Type*} [MeasurableSpace α] (f : SwapTwo.{u} → α) :
    Measurable f := fun _ _ ↦ trivial

private lemma measurePreserving_swapTwoMap :
    MeasurePreserving swapTwoMap.{u} swapTwoMeasure.{u} swapTwoMeasure.{u} := by
  have hmeas : Measurable swapTwoMap.{u} := measurable_swapTwo _
  refine ⟨hmeas, ?_⟩
  ext s hs; rw [Measure.map_apply hmeas hs]
  simp only [swapTwoMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hmeas hs), smul_eq_mul]
  by_cases h0 : (⟨0⟩ : SwapTwo.{u}) ∈ s <;> by_cases h1 : (⟨1⟩ : SwapTwo.{u}) ∈ s <;>
    simp [swapTwoMap, h0, h1, add_comm]

private lemma swapTwoMeasure_singleton_ne_zero (x : SwapTwo.{u}) : swapTwoMeasure.{u} {x} ≠ 0 := by
  rcases x with ⟨i⟩; fin_cases i <;> simp [swapTwoMeasure]

private lemma swapTwo_condExp_ne_obs :
    ¬ ∀ x : SwapTwo.{u},
        swapTwoMeasure.{u}[swapTwoObs.{u} | MeasurableSpace.invariants swapTwoMap.{u}] x =
          swapTwoObs.{u} x := by
  intro heq
  have hmeas : Measurable[MeasurableSpace.invariants swapTwoMap.{u}]
      (swapTwoMeasure.{u}[swapTwoObs.{u} | MeasurableSpace.invariants swapTwoMap.{u}]) :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.invariants swapTwoMap.{u})
      (μ := swapTwoMeasure.{u}) (f := swapTwoObs.{u})).measurable
  have hinv := congr_fun (MeasurableSpace.comp_eq_of_measurable_invariants hmeas)
    (⟨0⟩ : SwapTwo.{u})
  rw [Function.comp_apply, heq, heq] at hinv; simp [swapTwoObs, swapTwoMap] at hinv

private lemma ergodicSubseqAverage_zero_seq {X : Type*} (T : X → X) (f : X → ℝ) {N : ℕ}
    (hN : N ≠ 0) (x : X) : ergodicSubseqAverage (fun _ ↦ 0) T f N x = f x := by
  simp only [ergodicSubseqAverage_def, Function.iterate_zero, id_eq, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN) (f x)

private lemma memLp_swapTwoObs (p : ENNReal) : MemLp swapTwoObs.{u} p swapTwoMeasure.{u} := by
  have : IsProbabilityMeasure swapTwoMeasure.{u} := isProbabilityMeasure_swapTwoMeasure
  exact MemLp.of_bound (measurable_swapTwo swapTwoObs.{u}).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by dsimp [swapTwoObs]; split_ifs <;> norm_num)

/-- The constant-zero sequence fails to be pointwise universally $L^p$-ergodic for every
$p \in [0, \infty]$, witnessed by the swap map on `ULift (Fin 2)`. -/
theorem not_isPointwiseUniversallyErgodic_zero (p : ENNReal) :
    ¬ IsPointwiseUniversallyErgodic.{u} p (fun _ ↦ 0) := by
  intro h; have : IsProbabilityMeasure swapTwoMeasure.{u} := isProbabilityMeasure_swapTwoMeasure
  have hae := h swapTwoMeasure.{u} swapTwoMap.{u} measurePreserving_swapTwoMap.{u} swapTwoObs.{u}
    (memLp_swapTwoObs p)
  apply swapTwo_condExp_ne_obs.{u}; intro x
  have hx : Tendsto (fun N ↦ ergodicSubseqAverage (fun _ ↦ 0) swapTwoMap.{u} swapTwoObs.{u} N x)
      atTop (nhds (swapTwoMeasure.{u}[swapTwoObs.{u} |
        MeasurableSpace.invariants swapTwoMap.{u}] x)) := by
    by_contra hnot
    exact swapTwoMeasure_singleton_ne_zero x
      (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hae)
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
    (ergodicSubseqAverage_zero_seq swapTwoMap.{u} swapTwoObs.{u} (by omega) x).symm))

/-- The constant-zero sequence fails to be mean $L^2$-ergodic, witnessed by `ULift (Fin 2)`. -/
theorem not_isMeanErgodicSeq_zero : ¬ IsMeanErgodicSeq.{u} (fun _ ↦ 0) := by
  intro h; have : IsProbabilityMeasure swapTwoMeasure.{u} := isProbabilityMeasure_swapTwoMeasure
  have htend := h swapTwoMeasure.{u} swapTwoMap.{u} measurePreserving_swapTwoMap.{u} swapTwoObs.{u}
    (memLp_swapTwoObs 2)
  let g := swapTwoMeasure.{u}[swapTwoObs.{u} | MeasurableSpace.invariants swapTwoMap.{u}]
  have hconst : Tendsto (fun N ↦ eLpNorm (fun x ↦ ergodicSubseqAverage (fun _ ↦ 0) swapTwoMap.{u}
      swapTwoObs.{u} N x - g x) 2 swapTwoMeasure.{u}) atTop
      (nhds (eLpNorm (fun x ↦ swapTwoObs.{u} x - g x) 2 swapTwoMeasure.{u})) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
      congr 1; ext x; rw [ergodicSubseqAverage_zero_seq swapTwoMap.{u} swapTwoObs.{u} (by omega) x])
  have hae : (fun x ↦ swapTwoObs.{u} x - g x) =ᵐ[swapTwoMeasure.{u}] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num)).mp (tendsto_nhds_unique hconst htend)
  apply swapTwo_condExp_ne_obs.{u}; intro x; by_contra hne
  exact swapTwoMeasure_singleton_ne_zero x
    (measure_mono_null (Set.singleton_subset_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) hae)

/-- Non-vacuity witness for `IsPointwiseUniversallyErgodic` ($p \ge 1$). -/
theorem exists_isPointwiseUniversallyErgodic (p : ENNReal) (hp : 1 ≤ p) :
    ∃ a : ℕ → ℕ, IsPointwiseUniversallyErgodic.{u} p a :=
  ⟨id, isPointwiseUniversallyErgodic_id_one.mono hp⟩

/-- Non-tautology witness for `IsPointwiseUniversallyErgodic`. -/
theorem exists_not_isPointwiseUniversallyErgodic (p : ENNReal) :
    ∃ a : ℕ → ℕ, ¬ IsPointwiseUniversallyErgodic.{u} p a :=
  ⟨fun _ ↦ 0, not_isPointwiseUniversallyErgodic_zero p⟩

/-- Non-vacuity witness for `IsPointwiseUniversallyGood` ($p \ge 1$). -/
theorem exists_isPointwiseUniversallyGood (p : ENNReal) (hp : 1 ≤ p) :
    ∃ a : ℕ → ℕ, IsPointwiseUniversallyGood.{u} p a :=
  ⟨id, isPointwiseUniversallyGood_of_isPointwiseUniversallyErgodic
    (isPointwiseUniversallyErgodic_id_one.mono hp)⟩

private def oscBlockSeq (k : ℕ) : ℕ := if Even (Nat.log 4 (k + 1)) then 0 else 1

private lemma oscBlockSeq_eq_zero_of_mem {m k : ℕ} (hlo : 4 ^ (2 * m) - 1 ≤ k)
    (hhi : k < 4 ^ (2 * m + 1) - 1) : oscBlockSeq k = 0 := by
  have hpow : 4 ^ (2 * m) ≤ k + 1 := by
    have : 1 ≤ 4 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hpow_hi : k + 1 < 4 ^ (2 * m + 1) := by omega
  have hlog : Nat.log 4 (k + 1) = 2 * m :=
    (Nat.log_eq_iff (by norm_num)).mpr ⟨hpow, hpow_hi⟩
  simp [oscBlockSeq, hlog]

private lemma oscBlockSeq_eq_one_of_mem {m k : ℕ} (hlo : 4 ^ (2 * m + 1) - 1 ≤ k)
    (hhi : k < 4 ^ (2 * m + 2) - 1) : oscBlockSeq k = 1 := by
  have hpow : 4 ^ (2 * m + 1) ≤ k + 1 := by
    have : 1 ≤ 4 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hpow_hi : k + 1 < 4 ^ (2 * m + 2) := by omega
  have hlog : Nat.log 4 (k + 1) = 2 * m + 1 :=
    (Nat.log_eq_iff (by norm_num)).mpr ⟨hpow, hpow_hi⟩
  simp [oscBlockSeq, hlog, Nat.not_even_bit1]

private lemma oscBlockSeq_even_avg_ge (m : ℕ) :
    (3 / 4 : ℝ) ≤ ergodicSubseqAverage oscBlockSeq swapTwoMap.{u} swapTwoObs.{u}
      (4 ^ (2 * m + 1) - 1) ⟨0⟩ := by
  set a : ℕ := 4 ^ (2 * m)
  set N : ℕ := 4 ^ (2 * m + 1) - 1
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by norm_num)
  have hN_eq : N = 4 * a - 1 := by dsimp only [N, a]; rw [pow_succ']
  have hN_pos : 0 < N := by omega
  have hsub : Finset.Ico (a - 1) N ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hnn : ∀ k ∈ Finset.range N, 0 ≤ swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) :=
    fun k _ ↦ by dsimp [swapTwoObs]; split_ifs <;> norm_num
  have hsum_ge : ((N - (a - 1) : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range N, swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) := by
    have hconst : ∑ k ∈ Finset.Ico (a - 1) N,
        swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) = ((N - (a - 1) : ℕ) : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico (a - 1) N,
          swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) = 1 := fun k hk ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
        rw [oscBlockSeq_eq_zero_of_mem h1 h2]; simp [swapTwoObs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact hconst.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hnn k hk)
  rw [ergodicSubseqAverage_def]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hdiff : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - (a - 1) : ℕ) : ℝ) := by
    have : N - (a - 1) = 3 * a := by omega
    rw [this]; push_cast
    have hN1 : (N : ℝ) + 1 = 4 * (a : ℝ) := by exact_mod_cast (by omega : N + 1 = 4 * a)
    linarith
  rw [le_inv_mul_iff₀ hN_real, mul_comm]
  exact hdiff.trans hsum_ge

private lemma oscBlockSeq_odd_avg_le (m : ℕ) :
    ergodicSubseqAverage oscBlockSeq swapTwoMap.{u} swapTwoObs.{u}
      (4 ^ (2 * m + 2) - 1) ⟨0⟩ ≤ 1 / 4 := by
  set b : ℕ := 4 ^ (2 * m + 1)
  set N : ℕ := 4 ^ (2 * m + 2) - 1
  have hb1 : 1 ≤ b := Nat.one_le_pow _ _ (by norm_num)
  have hN_eq : N = 4 * b - 1 := by
    dsimp only [N, b]; rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ']
  have hN_pos : 0 < N := by omega
  have hle1 : ∀ k, swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) ≤ 1 := fun k ↦ by
    dsimp [swapTwoObs]; split_ifs <;> norm_num
  have hzero : ∀ k ∈ Finset.Ico (b - 1) N,
      swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) = 0 := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    rw [oscBlockSeq_eq_one_of_mem h1 h2]; simp [swapTwoMap, swapTwoObs]
  have hsplit : Finset.range N = Finset.range (b - 1) ∪ Finset.Ico (b - 1) N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (b - 1)) (Finset.Ico (b - 1) N) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  have hsum_le : ∑ k ∈ Finset.range N, swapTwoObs.{u} (swapTwoMap.{u}^[oscBlockSeq k] ⟨0⟩) ≤
      ((b - 1 : ℕ) : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hzero, add_zero]
    exact (Finset.sum_le_sum fun k _ ↦ hle1 k).trans_eq (by simp)
  rw [ergodicSubseqAverage_def]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hbound : ((b - 1 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) := by
    have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
      exact_mod_cast (by omega : (b - 1) + 1 = b)
    have hN1 : (N : ℝ) + 1 = 4 * (b : ℝ) := by exact_mod_cast (by omega : N + 1 = 4 * b)
    linarith
  rw [inv_mul_le_iff₀ hN_real, mul_comm]
  exact hsum_le.trans hbound

/-- Non-tautology witness for `IsPointwiseUniversallyGood`: there exists a sequence that fails
to be pointwise universally $L^p$-good for every $p \in [0, \infty]$. -/
theorem exists_not_isPointwiseUniversallyGood (p : ENNReal) :
    ∃ a : ℕ → ℕ, ¬ IsPointwiseUniversallyGood.{u} p a := by
  refine ⟨oscBlockSeq, fun h ↦ ?_⟩
  have : IsProbabilityMeasure swapTwoMeasure.{u} := isProbabilityMeasure_swapTwoMeasure
  have hae := h swapTwoMeasure.{u} swapTwoMap.{u} measurePreserving_swapTwoMap.{u} swapTwoObs.{u}
    (memLp_swapTwoObs p)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto
      (fun N ↦ ergodicSubseqAverage oscBlockSeq swapTwoMap.{u} swapTwoObs.{u} N ⟨0⟩)
      atTop (nhds L) := by
    by_contra hnot
    exact swapTwoMeasure_singleton_ne_zero ⟨0⟩
      (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hae)
  have hge : (3 / 4 : ℝ) ≤ L := by
    have hsub : Tendsto
        (fun m : ℕ ↦ ergodicSubseqAverage oscBlockSeq swapTwoMap.{u} swapTwoObs.{u}
          (4 ^ (2 * m + 1) - 1) ⟨0⟩) atTop (nhds L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun m hm ↦ by
        have : 2 * m + 1 ≤ 4 ^ (2 * m + 1) := Nat.lt_pow_self (by norm_num : 1 < 4) |>.le
        omega⟩)
    exact ge_of_tendsto hsub (Eventually.of_forall oscBlockSeq_even_avg_ge)
  have hle : L ≤ 1 / 4 := by
    have hsub : Tendsto
        (fun m : ℕ ↦ ergodicSubseqAverage oscBlockSeq swapTwoMap.{u} swapTwoObs.{u}
          (4 ^ (2 * m + 2) - 1) ⟨0⟩) atTop (nhds L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun m hm ↦ by
        have : 2 * m + 2 ≤ 4 ^ (2 * m + 2) := Nat.lt_pow_self (by norm_num : 1 < 4) |>.le
        omega⟩)
    exact le_of_tendsto hsub (Eventually.of_forall oscBlockSeq_odd_avg_le)
  linarith

/-- Non-vacuity witness for `IsMeanErgodicSeq`. -/
theorem exists_isMeanErgodicSeq : ∃ a : ℕ → ℕ, IsMeanErgodicSeq.{u} a :=
  ⟨id, isMeanErgodicSeq_of_isPointwiseUniversallyErgodic isPointwiseUniversallyErgodic_id_one⟩

/-- Non-tautology witness for `IsMeanErgodicSeq`. -/
theorem exists_not_isMeanErgodicSeq : ∃ a : ℕ → ℕ, ¬ IsMeanErgodicSeq.{u} a :=
  ⟨fun _ ↦ 0, not_isMeanErgodicSeq_zero⟩

end Witnesses

/-! ### 3. Lacunary Subsequence Convergence Trick (FLW Corollary A.2) -/

section LacunaryTrick

private lemma one_le_floor_pow {γ : ℝ} (hγ : 1 < γ) (m : ℕ) : 1 ≤ ⌊γ ^ m⌋₊ :=
  Nat.le_floor (by simpa using one_le_pow₀ hγ.le (n := m))

private lemma exists_lacunary_bracket {γ : ℝ} (hγ : 1 < γ) (M : ℕ) {N : ℕ} (hN : ⌊γ ^ M⌋₊ ≤ N) :
    ∃ m : ℕ, M ≤ m ∧ ⌊γ ^ m⌋₊ ≤ N ∧ N ≤ ⌊γ ^ (m + 1)⌋₊ := by
  classical
  have hex : ∃ m : ℕ, N < ⌊γ ^ m⌋₊ := by
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hγ).eventually
      (eventually_ge_atTop ((N + 1 : ℕ) : ℝ))).exists
    exact ⟨m, Nat.lt_of_succ_le (Nat.le_floor hm)⟩
  let s := Nat.find hex
  have hs_gt : N < ⌊γ ^ s⌋₊ := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra h0
    have hM_le : ⌊γ ^ 0⌋₊ ≤ ⌊γ ^ M⌋₊ := Nat.floor_mono (by simpa using one_le_pow₀ hγ.le (n := M))
    rw [show s = 0 by omega] at hs_gt; omega
  refine ⟨s - 1, ?_, ?_, Nat.sub_add_cancel hs_pos ▸ hs_gt.le⟩
  · by_contra hlt; push Not at hlt
    have hmono : ⌊γ ^ s⌋₊ ≤ ⌊γ ^ M⌋₊ := Nat.floor_mono (pow_le_pow_right₀ hγ.le (by omega))
    omega
  · have hnot : ¬ N < ⌊γ ^ (s - 1)⌋₊ := Nat.find_min hex (Nat.sub_lt hs_pos Nat.one_pos); omega

private lemma eventually_ratio_lt_of_limsup_lt {u : ℕ → ℝ} {B : ℝ}
    (hlim_pos : 0 < limsup u atTop) (hlim_lt : limsup u atTop < B) :
    ∀ᶠ m in atTop, u m < B := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := by
    by_contra hnot
    have hempty : {a : ℝ | ∀ᶠ m in atTop, u m ≤ a} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ha ↦ hnot ⟨a, ha⟩
    rw [limsup_eq, hempty, Real.sInf_empty] at hlim_pos; exact lt_irrefl 0 hlim_pos
  exact eventually_lt_of_limsup_lt hlim_lt hbdd

private lemma lacunary_sandwich {f W : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → 0 ≤ f n)
    (hW_mono : Monotone W) (hW_pos : ∀ n, 1 ≤ n → 0 < W n)
    {a N b : ℕ} (ha : 1 ≤ a) (hle : a ≤ N) (hge : N ≤ b) :
    (W a / W b) * ((∑ n ∈ Finset.Icc 1 a, f n) / W a) ≤ (∑ n ∈ Finset.Icc 1 N, f n) / W N ∧
    (∑ n ∈ Finset.Icc 1 N, f n) / W N ≤
      (W b / W a) * ((∑ n ∈ Finset.Icc 1 b, f n) / W b) := by
  have hWa := hW_pos a ha; have hWN := hW_pos N (ha.trans hle)
  have hWb := hW_pos b ((ha.trans hle).trans hge)
  have hnn (k : ℕ) : 0 ≤ ∑ n ∈ Finset.Icc 1 k, f n :=
    Finset.sum_nonneg fun n hn ↦ hf n (Finset.mem_Icc.mp hn).1
  have hsub {j k : ℕ} (hjk : j ≤ k) : ∑ n ∈ Finset.Icc 1 j, f n ≤ ∑ n ∈ Finset.Icc 1 k, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjk)
      fun n hn _ ↦ hf n (Finset.mem_Icc.mp hn).1
  exact ⟨(by field_simp [hWa.ne', hWb.ne'] :
      (W a / W b) * ((∑ n ∈ Finset.Icc 1 a, f n) / W a) =
        (∑ n ∈ Finset.Icc 1 a, f n) / W b).trans_le
      (div_le_div₀ (hnn N) (hsub hle) hWN (hW_mono hge)),
    (div_le_div₀ (hnn b) (hsub hge) hWa (hW_mono hle)).trans_eq (by field_simp [hWa.ne', hWb.ne'])⟩

/-- **Lacunary subsequence convergence trick (finite real limit)**: if partial sums normalized by
monotone positive weights $W_N$ with
$\lim_{\gamma \to 1^+} \limsup_m W_{\lfloor \gamma^{m+1}\rfloor} / W_{\lfloor \gamma^m\rfloor} = 1$
converge to $L$ along every subsequence $\lfloor \gamma_k^m \rfloor$ with $\gamma_k \to 1^+$, then
the full sequence converges to $L$. -/
theorem tendsto_div_sum_Icc_of_lacunary {f W : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → 0 ≤ f n)
    (hW_mono : Monotone W) (hW_pos : ∀ n, 1 ≤ n → 0 < W n)
    (hW_ratio : Tendsto (fun γ : ℝ ↦ limsup (fun m : ℕ ↦ W ⌊γ ^ (m + 1)⌋₊ / W ⌊γ ^ m⌋₊) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1))
    {γ : ℕ → ℝ} (hγ_gt : ∀ k, 1 < γ k) (hγ_tend : Tendsto γ atTop (nhds 1))
    {L : ℝ} (hsub : ∀ k, Tendsto
      (fun m : ℕ ↦ (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n) / W ⌊(γ k) ^ m⌋₊) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / W N) atTop (nhds L) := by
  have hL_nonneg : 0 ≤ L := ge_of_tendsto (hsub 0) (Eventually.of_forall fun m ↦
    div_nonneg (Finset.sum_nonneg fun n hn ↦ hf n (Finset.mem_Icc.mp hn).1)
      (hW_pos _ (one_le_floor_pow (hγ_gt 0) m)).le)
  have hcomp := hW_ratio.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend
    (Eventually.of_forall hγ_gt))
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := min 1 (ε / (4 * (L + 2)))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_bound : η * (L + 2) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
  obtain ⟨k, hk_pos, hk_lt⟩ := ((hcomp.eventually (Ioi_mem_nhds one_pos)).and
    (hcomp.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + η)))).exists
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (hsub k) η hη_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ratio_lt_of_limsup_lt hk_pos hk_lt).and
    (eventually_atTop.mpr ⟨M₀, fun m hm ↦ by simpa [Real.dist_eq] using hM₀ m hm⟩))
  refine ⟨⌊(γ k) ^ M⌋₊, fun N hN ↦ ?_⟩
  obtain ⟨m, hmM, hle, hge⟩ := exists_lacunary_bracket (hγ_gt k) M hN
  have h1m := one_le_floor_pow (hγ_gt k) m
  have hWm := hW_pos _ h1m; have hWm1 := hW_pos _ (one_le_floor_pow (hγ_gt k) (m + 1))
  have ⟨hlow, hup⟩ := lacunary_sandwich hf hW_mono hW_pos h1m hle hge
  have hratio := (hM m hmM).1; have hAm := abs_sub_lt_iff.mp (hM m hmM).2
  have hAm1 := abs_sub_lt_iff.mp (hM (m + 1) (hmM.trans (Nat.le_succ m))).2
  have hupper : (∑ n ∈ Finset.Icc 1 N, f n) / W N < L + ε := by
    have h3 := mul_le_mul hratio.le (by linarith :
        (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ (m + 1)⌋₊, f n) / W ⌊(γ k) ^ (m + 1)⌋₊ ≤ L + η)
      (div_nonneg (Finset.sum_nonneg fun n hn ↦ hf n (Finset.mem_Icc.mp hn).1) hWm1.le)
      (by linarith)
    nlinarith
  have hlower : L - ε < (∑ n ∈ Finset.Icc 1 N, f n) / W N := by
    by_cases hLη : L - η ≤ 0
    · have h0 : 0 ≤ (∑ n ∈ Finset.Icc 1 N, f n) / W N := div_nonneg
        (Finset.sum_nonneg fun n hn ↦ hf n (Finset.mem_Icc.mp hn).1) (hW_pos _ (h1m.trans hle)).le
      nlinarith
    · push Not at hLη
      have hinv : (1 + η)⁻¹ < W ⌊(γ k) ^ m⌋₊ / W ⌊(γ k) ^ (m + 1)⌋₊ := by
        rw [show W ⌊(γ k) ^ m⌋₊ / W ⌊(γ k) ^ (m + 1)⌋₊ =
            (W ⌊(γ k) ^ (m + 1)⌋₊ / W ⌊(γ k) ^ m⌋₊)⁻¹ by field_simp]
        exact inv_strictAnti₀ (div_pos hWm1 hWm) hratio
      have h3 := (mul_lt_mul'' hinv (by linarith) (by positivity) hLη.le).trans_le hlow
      have h4 : L - ε < (1 + η)⁻¹ * (L - η) := by
        rw [lt_inv_mul_iff₀ (by linarith : (0 : ℝ) < 1 + η)]; nlinarith
      linarith
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- **Lacunary subsequence convergence trick (divergence to $+\infty$ in $\mathbb{R}$)**. -/
theorem tendsto_div_sum_Icc_atTop_of_lacunary {f W : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → 0 ≤ f n)
    (hW_mono : Monotone W) (hW_pos : ∀ n, 1 ≤ n → 0 < W n)
    (hW_ratio : Tendsto (fun γ : ℝ ↦ limsup (fun m : ℕ ↦ W ⌊γ ^ (m + 1)⌋₊ / W ⌊γ ^ m⌋₊) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1))
    {γ : ℕ → ℝ} (hγ_gt : ∀ k, 1 < γ k) (hγ_tend : Tendsto γ atTop (nhds 1))
    (hsub : ∀ k, Tendsto
      (fun m : ℕ ↦ (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n) / W ⌊(γ k) ^ m⌋₊) atTop atTop) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / W N) atTop atTop := by
  have hcomp := hW_ratio.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend
    (Eventually.of_forall hγ_gt))
  obtain ⟨k, hk_pos, hk_lt⟩ := ((hcomp.eventually (Ioi_mem_nhds one_pos)).and
    (hcomp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ratio_lt_of_limsup_lt hk_pos hk_lt).and
    ((hsub k).eventually (eventually_ge_atTop (2 * max B 0))))
  refine ⟨⌊(γ k) ^ M⌋₊, fun N hN ↦ ?_⟩
  obtain ⟨m, hmM, hle, hge⟩ := exists_lacunary_bracket (hγ_gt k) M hN
  have h1m := one_le_floor_pow (hγ_gt k) m
  have hWm := hW_pos _ h1m; have hWm1 := hW_pos _ (one_le_floor_pow (hγ_gt k) (m + 1))
  have hinv : (2 : ℝ)⁻¹ < W ⌊(γ k) ^ m⌋₊ / W ⌊(γ k) ^ (m + 1)⌋₊ := by
    rw [show W ⌊(γ k) ^ m⌋₊ / W ⌊(γ k) ^ (m + 1)⌋₊ =
        (W ⌊(γ k) ^ (m + 1)⌋₊ / W ⌊(γ k) ^ m⌋₊)⁻¹ by field_simp]
    exact inv_strictAnti₀ (div_pos hWm1 hWm) (hM m hmM).1
  have hmid := (mul_le_mul hinv.le (hM m hmM).2 (by positivity) (div_nonneg hWm.le hWm1.le)).trans
    (lacunary_sandwich hf hW_mono hW_pos h1m hle hge).1
  linarith [le_max_left B 0]

/-- **Lacunary subsequence convergence trick in $\mathbb{R}_{\ge 0}^\infty$**. -/
theorem tendsto_div_sum_Icc_ennreal_of_lacunary {f W : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → 0 ≤ f n)
    (hW_mono : Monotone W) (hW_pos : ∀ n, 1 ≤ n → 0 < W n)
    (hW_ratio : Tendsto (fun γ : ℝ ↦ limsup (fun m : ℕ ↦ W ⌊γ ^ (m + 1)⌋₊ / W ⌊γ ^ m⌋₊) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1))
    {γ : ℕ → ℝ} (hγ_gt : ∀ k, 1 < γ k) (hγ_tend : Tendsto γ atTop (nhds 1))
    {L : ℝ≥0∞} (hsub : ∀ k, Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n) / W ⌊(γ k) ^ m⌋₊))
      atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 N, f n) / W N)) atTop (nhds L) := by
  rcases eq_or_ne L ⊤ with rfl | hL_top
  · have hsub_atTop (k : ℕ) : Tendsto
        (fun m : ℕ ↦ (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n) / W ⌊(γ k) ^ m⌋₊) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (hsub k)) ⟨max B 0, le_max_right B 0⟩)
      refine ⟨M, fun m hm ↦ ?_⟩
      have hlt : ENNReal.ofReal (max B 0) <
          ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n) / W ⌊(γ k) ^ m⌋₊) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (le_max_right B 0)]; exact hM m hm
      exact (le_max_left B 0).trans
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right B 0)).mp hlt).le
    have hall := tendsto_div_sum_Icc_atTop_of_lacunary hf hW_mono hW_pos hW_ratio hγ_gt hγ_tend
      hsub_atTop
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro b
    filter_upwards [hall.eventually (eventually_gt_atTop (b : ℝ))] with N hN
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).mpr hN
  · have hsub_real (k : ℕ) : Tendsto
        (fun m : ℕ ↦ (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n) / W ⌊(γ k) ^ m⌋₊)
        atTop (nhds L.toReal) :=
      ((ENNReal.continuousAt_toReal hL_top).tendsto.comp (hsub k)).congr fun m ↦
        ENNReal.toReal_ofReal (div_nonneg
          (Finset.sum_nonneg fun n hn ↦ hf n (Finset.mem_Icc.mp hn).1)
          (hW_pos _ (one_le_floor_pow (hγ_gt k) m)).le)
    rw [← ENNReal.ofReal_toReal hL_top]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_div_sum_Icc_of_lacunary hf hW_mono hW_pos hW_ratio hγ_gt hγ_tend hsub_real)

/-- **Almost-everywhere lacunary subsequence convergence trick (real-valued limit)**. -/
theorem ae_tendsto_div_sum_Icc_of_lacunary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {W : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ f n ω)
    (hW_mono : Monotone W) (hW_pos : ∀ n, 1 ≤ n → 0 < W n)
    (hW_ratio : Tendsto (fun γ : ℝ ↦ limsup (fun m : ℕ ↦ W ⌊γ ^ (m + 1)⌋₊ / W ⌊γ ^ m⌋₊) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1))
    {γ : ℕ → ℝ} (hγ_gt : ∀ k, 1 < γ k) (hγ_tend : Tendsto γ atTop (nhds 1))
    {g : Ω → ℝ} (hsub : ∀ k, ∀ᵐ ω ∂μ, Tendsto
      (fun m : ℕ ↦ (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n ω) / W ⌊(γ k) ^ m⌋₊)
      atTop (nhds (g ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n ω) / W N) atTop (nhds (g ω)) := by
  have hf_all : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → 0 ≤ f n ω := ae_all_iff.mpr fun n ↦
    if hn : 1 ≤ n then (hf n hn).mono fun _ hω _ ↦ hω
    else Eventually.of_forall fun _ h ↦ (hn h).elim
  filter_upwards [hf_all, ae_all_iff.mpr hsub] with ω hω_nn hω_sub
  exact tendsto_div_sum_Icc_of_lacunary hω_nn hW_mono hW_pos hW_ratio hγ_gt hγ_tend hω_sub

/-- **Almost-everywhere lacunary subsequence convergence trick ($\mathbb{R}_{\ge 0}^\infty$-valued
limit)**. -/
theorem ae_tendsto_div_sum_Icc_ennreal_of_lacunary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {W : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ f n ω)
    (hW_mono : Monotone W) (hW_pos : ∀ n, 1 ≤ n → 0 < W n)
    (hW_ratio : Tendsto (fun γ : ℝ ↦ limsup (fun m : ℕ ↦ W ⌊γ ^ (m + 1)⌋₊ / W ⌊γ ^ m⌋₊) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1))
    {γ : ℕ → ℝ} (hγ_gt : ∀ k, 1 < γ k) (hγ_tend : Tendsto γ atTop (nhds 1))
    {g : Ω → ℝ≥0∞} (hsub : ∀ k, ∀ᵐ ω ∂μ, Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ m⌋₊, f n ω) / W ⌊(γ k) ^ m⌋₊))
      atTop (nhds (g ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 N, f n ω) / W N))
      atTop (nhds (g ω)) := by
  have hf_all : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → 0 ≤ f n ω := ae_all_iff.mpr fun n ↦
    if hn : 1 ≤ n then (hf n hn).mono fun _ hω _ ↦ hω
    else Eventually.of_forall fun _ h ↦ (hn h).elim
  filter_upwards [hf_all, ae_all_iff.mpr hsub] with ω hω_nn hω_sub
  exact tendsto_div_sum_Icc_ennreal_of_lacunary hω_nn hW_mono hW_pos hW_ratio hγ_gt hγ_tend hω_sub

private lemma tendsto_floor_pow_div_pow {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun m : ℕ ↦ (⌊γ ^ m⌋₊ : ℝ) / γ ^ m) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ ↦ 1 - (γ ^ m)⁻¹)
    (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hγ))
  · intro m; dsimp only; have hpos : 0 < γ ^ m := pow_pos (by linarith) m
    rw [show 1 - (γ ^ m)⁻¹ = (γ ^ m - 1) / γ ^ m by field_simp [hpos.ne']]
    exact (div_le_div_iff_of_pos_right hpos).mpr (Nat.sub_one_lt_floor (γ ^ m)).le
  · intro m; exact (div_le_one (pow_pos (by linarith) m)).mpr (Nat.floor_le (by positivity))

/-- Power weights $W(N) = N^\alpha$ satisfy the lacunary ratio condition
$\lim_{\gamma \to 1^+} \limsup_{m \to \infty}
\lfloor \gamma^{m+1}\rfloor^\alpha / \lfloor \gamma^m\rfloor^\alpha = 1$. -/
theorem tendsto_limsup_rpow_lacunary_ratio (α : ℝ) :
    Tendsto (fun γ : ℝ ↦ limsup
      (fun m : ℕ ↦ ((⌊γ ^ (m + 1)⌋₊ : ℝ) ^ α) / ((⌊γ ^ m⌋₊ : ℝ) ^ α)) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have heq : Set.EqOn (fun γ : ℝ ↦ limsup
      (fun m : ℕ ↦ ((⌊γ ^ (m + 1)⌋₊ : ℝ) ^ α) / ((⌊γ ^ m⌋₊ : ℝ) ^ α)) atTop)
      (fun γ : ℝ ↦ γ ^ α) (Set.Ioi 1) := by
    intro γ hγ; simp only [Set.mem_Ioi] at hγ
    have h1 := tendsto_floor_pow_div_pow hγ
    have hquot : Tendsto (fun m : ℕ ↦ (⌊γ ^ (m + 1)⌋₊ : ℝ) / (⌊γ ^ m⌋₊ : ℝ)) atTop (nhds γ) := by
      have hprod := (((h1.comp (tendsto_add_atTop_nat 1)).mul
        (tendsto_const_nhds (x := γ))).div h1 one_ne_zero)
      rw [one_mul, div_one] at hprod
      refine hprod.congr fun m ↦ ?_
      have hfl : (0 : ℝ) < (⌊γ ^ m⌋₊ : ℝ) := Nat.cast_pos.mpr (one_le_floor_pow hγ m)
      have hp : 0 < γ ^ m := pow_pos (by linarith) m
      dsimp only [Pi.div_apply, Function.comp_apply]
      rw [pow_succ]; field_simp [hfl.ne', hp.ne', (by linarith : γ ≠ 0)]
    exact (((Real.continuousAt_rpow_const γ α (Or.inl (by linarith))).tendsto.comp hquot).congr
      fun m ↦ Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) α).limsup_eq
  exact (by simpa [Real.one_rpow] using (Real.continuousAt_rpow_const 1 α
      (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun γ : ℝ ↦ γ ^ α) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1)).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (heq hx).symm)

end LacunaryTrick

/-! ### 4. Power-Weighted Cesàro / Abel Summation (FLW Lemma A.3) -/

section PowerWeightedCesaro

private lemma sum_Icc_rpow_neg_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    (((N + 1 : ℕ) : ℝ) ^ (1 - a) - 1) / (1 - a) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) ∧
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) ≤ (N : ℝ) ^ (1 - a) / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let g : ℝ → ℝ := fun t ↦ t ^ (1 - a) / (1 - a)
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt g (t ^ (-a)) t := by
    convert (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl ht.ne')).div_const (1 - a) using 1
    rw [show 1 - a - 1 = -a by ring, mul_div_cancel_left₀ _ h1a.ne']
  have hcont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_rpow_const h1a.le).continuousOn.div_const (1 - a)
  have hmv {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
      ∃ c ∈ Set.Ioo u v, c ^ (-a) = (g v - g u) / (v - u) :=
    exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-a)) huv (hcont.mono fun _ ht ↦ hu.trans ht.1)
      (fun t ht ↦ hderiv t (lt_of_le_of_lt hu ht.1))
  constructor
  · induction N with
    | zero => simp [Real.one_rpow]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), sub_div]; rw [sub_div] at ih
      obtain ⟨c, hc, hce⟩ := hmv (u := ((N + 1 : ℕ) : ℝ)) (v := ((N + 2 : ℕ) : ℝ))
        (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_self (N + 1))
      rw [show ((N + 2 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = 1 by push_cast; ring, div_one] at hce
      have hl : g (N + 2 : ℕ) - g (N + 1 : ℕ) ≤ ((N + 1 : ℕ) : ℝ) ^ (-a) := hce ▸
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.succ_pos N)) hc.1.le (neg_nonpos.mpr ha0)
      dsimp [g] at hl; linarith
  · induction N with
    | zero => simp [Real.zero_rpow h1a.ne']
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
      obtain ⟨c, hc, hce⟩ := hmv (u := (N : ℝ)) (v := ((N + 1 : ℕ) : ℝ))
        (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_self N)
      rw [show ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 by push_cast; ring, div_one] at hce
      have hu : ((N + 1 : ℕ) : ℝ) ^ (-a) ≤ g (N + 1 : ℕ) - g N := hce ▸
        Real.rpow_le_rpow_of_nonpos (lt_of_le_of_lt (Nat.cast_nonneg N) hc.1) hc.2.le
          (neg_nonpos.mpr ha0)
      dsimp [g] at hu; linarith

/-- Asymptotic normalization of power-law sums: for $0 \le a < 1$,
$\frac{1}{N^{1-a}} \sum_{n=1}^N n^{-a} \to (1 - a)^{-1}$ as $N \to \infty$. -/
theorem tendsto_rpow_neg_sum_div_rpow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a)) / (N : ℝ) ^ (1 - a))
      atTop (nhds ((1 - a)⁻¹)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hlower : Tendsto
      (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) ^ (1 - a) - 1) / (1 - a)) / (N : ℝ) ^ (1 - a))
      atTop (nhds ((1 - a)⁻¹)) := by
    have hbase : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h1 : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹) ^ (1 - a)) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (1 - a) (Or.inl one_ne_zero)).tendsto.comp hbase
    have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (1 - a))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop h1a).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h3 : Tendsto (fun N : ℕ ↦ ((1 + (N : ℝ)⁻¹) ^ (1 - a) - ((N : ℝ) ^ (1 - a))⁻¹) / (1 - a))
        atTop (nhds ((1 - a)⁻¹)) := by simpa [sub_zero, one_div] using (h1.sub h2).div_const (1 - a)
    refine h3.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrew : ((N + 1 : ℕ) : ℝ) ^ (1 - a) / (N : ℝ) ^ (1 - a) = (1 + (N : ℝ)⁻¹) ^ (1 - a) := by
      rw [← Real.div_rpow (Nat.cast_nonneg _) hNp.le]; congr 1; push_cast; field_simp [hNp.ne']
    rw [← hrew, ← one_div, ← sub_div, div_right_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun N _ ↦ div_le_div_of_nonneg_right
      (sum_Icc_rpow_neg_bounds ha0 ha1 N).1 (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
      exact (div_le_div_of_nonneg_right (sum_Icc_rpow_neg_bounds ha0 ha1 N).2 hpow.le).trans_eq
        (by field_simp [hpow.ne', h1a.ne']))

private lemma abel_sum_Icc (w c : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, w n * c n =
      w N * (∑ k ∈ Finset.Icc 1 N, c k) +
        ∑ n ∈ Finset.Icc 1 (N - 1), (w n - w (n + 1)) * (∑ k ∈ Finset.Icc 1 n, c k) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.add_sub_cancel]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (w n - w (n + 1)) * (∑ k ∈ Finset.Icc 1 n, c k) =
        (∑ n ∈ Finset.Icc 1 (N - 1), (w n - w (n + 1)) * (∑ k ∈ Finset.Icc 1 n, c k)) +
          (w N - w (N + 1)) * (∑ k ∈ Finset.Icc 1 N, c k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1), Nat.sub_add_cancel hN]
    rw [hsplit, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]; ring

private lemma tendsto_power_weighted_zero_of_cesaro_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {d : ℕ → ℝ} (hd : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, d n) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ ((1 - a) / (N : ℝ) ^ (1 - a)) *
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * d n) atTop (nhds 0) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hd δ hδ
  let M₁ : ℕ := max M 1
  have hdiff_nn (n : ℕ) (hn : 1 ≤ n) : 0 ≤ (n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn)
      (by exact_mod_cast Nat.le_succ n) (neg_nonpos.mpr ha0))
  let C : ℝ := ∑ n ∈ Finset.Icc 1 M₁,
    ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * |∑ k ∈ Finset.Icc 1 n, d k|
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun n hn ↦ mul_nonneg (hdiff_nn n (Finset.mem_Icc.mp hn).1) (abs_nonneg _)
  have htail : Tendsto (fun N : ℕ ↦ ((1 - a) / (N : ℝ) ^ (1 - a)) * C) atTop (nhds 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop h1a).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [div_eq_mul_inv, mul_assoc] using (hinv.const_mul (1 - a)).mul_const C
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 4) (by positivity)
  refine ⟨max (M₁ + 1) N₁, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos hNp _
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (div_pos h1a hpow)]
  have hterm1 : (N : ℝ) ^ (-a) * |∑ k ∈ Finset.Icc 1 N, d k| ≤ (N : ℝ) ^ (1 - a) * δ := by
    have hbd : |(N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, d k| < δ := by
      simpa [Real.dist_eq] using hM N (by omega)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNp), inv_mul_lt_iff₀ hNp] at hbd
    refine (mul_le_mul_of_nonneg_left hbd.le (Real.rpow_nonneg hNp.le _)).trans_eq ?_
    rw [← mul_assoc]; congr 1
    rw [show (N : ℝ) ^ (-a) * (N : ℝ) = (N : ℝ) ^ (-a) * (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hNp]; congr 1; ring
  have hsum_abs : |∑ n ∈ Finset.Icc 1 (N - 1),
      ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * (∑ k ∈ Finset.Icc 1 n, d k)| ≤
      C + δ * ∑ n ∈ Finset.Icc 1 (N - 1),
        ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * (n : ℝ) := by
    have hsplit : Finset.Icc 1 (N - 1) = Finset.Icc 1 M₁ ∪ Finset.Icc (M₁ + 1) (N - 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M₁) (Finset.Icc (M₁ + 1) (N - 1)) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
    have h1 : |∑ n ∈ Finset.Icc 1 (N - 1),
        ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * (∑ k ∈ Finset.Icc 1 n, d k)| ≤
        C + ∑ n ∈ Finset.Icc (M₁ + 1) (N - 1),
          ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * |∑ k ∈ Finset.Icc 1 n, d k| := by
      rw [← Finset.sum_union hdisj, ← hsplit]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ by
        rw [abs_mul, abs_of_nonneg (hdiff_nn n (Finset.mem_Icc.mp hn).1)])
    have h2 : ∑ n ∈ Finset.Icc (M₁ + 1) (N - 1),
        ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * |∑ k ∈ Finset.Icc 1 n, d k| ≤
        δ * ∑ n ∈ Finset.Icc 1 (N - 1),
          ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * (n : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
          fun n hn _ ↦ mul_nonneg hδ.le (mul_nonneg (hdiff_nn n (Finset.mem_Icc.mp hn).1)
            (Nat.cast_nonneg n)))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hbd : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, d k| < δ := by
        simpa [Real.dist_eq] using hM n (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnp), inv_mul_lt_iff₀ hnp] at hbd
      exact (mul_le_mul_of_nonneg_left hbd.le (hdiff_nn n hn1)).trans_eq (by ring)
    linarith
  have hweight_sum : ∑ n ∈ Finset.Icc 1 (N - 1),
      ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * (n : ℝ) ≤ (N : ℝ) ^ (1 - a) / (1 - a) := by
    have h1 := abel_sum_Icc (fun n : ℕ ↦ (n : ℝ) ^ (-a)) (fun _ ↦ (1 : ℝ)) N hN1
    simp only [mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    have hnn : 0 ≤ (N : ℝ) ^ (-a) * (N : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg N)
    exact (by linarith : ∑ n ∈ Finset.Icc 1 (N - 1),
      ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) * (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a)).trans (sum_Icc_rpow_neg_bounds ha0 ha1 N).2
  have hC_lt : ((1 - a) / (N : ℝ) ^ (1 - a)) * C < ε / 4 := by
    have hbd := hN₁ N (le_trans (le_max_right _ _) hN)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (div_nonneg h1a.le hpow.le) hC_nn)] at hbd
  have htri : |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * d n| ≤
      (N : ℝ) ^ (1 - a) * δ + C + δ * ((N : ℝ) ^ (1 - a) / (1 - a)) := by
    rw [abel_sum_Icc (fun n : ℕ ↦ (n : ℝ) ^ (-a)) d N hN1]
    have habs1 : |(N : ℝ) ^ (-a) * (∑ k ∈ Finset.Icc 1 N, d k)| =
        (N : ℝ) ^ (-a) * |∑ k ∈ Finset.Icc 1 N, d k| := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hNp.le _)]
    linarith [(abs_add_le _ _).trans (add_le_add (habs1 ▸ hterm1)
      (hsum_abs.trans (add_le_add_right (mul_le_mul_of_nonneg_left hweight_sum hδ.le) C)))]
  have hle : (1 - a) * δ ≤ δ := by nlinarith
  have hbd := (mul_le_mul_of_nonneg_left htri (div_nonneg h1a.le hpow.le)).trans_eq
    (by field_simp [hpow.ne', h1a.ne'] : ((1 - a) / (N : ℝ) ^ (1 - a)) *
      ((N : ℝ) ^ (1 - a) * δ + C + δ * ((N : ℝ) ^ (1 - a) / (1 - a))) =
      (1 - a) * δ + ((1 - a) / (N : ℝ) ^ (1 - a)) * C + δ)
  dsimp [δ] at hle hbd; linarith

/-- **Power-weighted Cesàro / Abel summation**:
if $\frac{1}{N} \sum_{n=1}^N c_n \to L$, then for $a \in [0, 1)$,
$\frac{1-a}{N^{1-a}} \sum_{n=1}^N n^{-a} c_n \to L$. -/
theorem tendsto_power_weighted_sum_of_cesaro {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {c : ℕ → ℝ} {L : ℝ}
    (hc : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, c n) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((1 - a) / (N : ℝ) ^ (1 - a)) *
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * c n) atTop (nhds L) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let d : ℕ → ℝ := fun n ↦ c n - L
  have hd : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, d n) atTop (nhds 0) := by
    have hsub := hc.sub (tendsto_const_nhds (x := L)); rw [sub_self] at hsub
    refine hsub.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_sub]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))]
  have hmain : Tendsto (fun N : ℕ ↦ ((1 - a) / (N : ℝ) ^ (1 - a)) *
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a)) * L) atTop (nhds L) := by
    have hnorm := (tendsto_rpow_neg_sum_div_rpow ha0 ha1).const_mul (1 - a)
    rw [mul_inv_cancel₀ h1a.ne'] at hnorm
    simpa [one_mul] using (hnorm.congr fun N ↦ by ring : Tendsto
      (fun N : ℕ ↦ ((1 - a) / (N : ℝ) ^ (1 - a)) * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a)))
      atTop (nhds 1)).mul_const L
  have hcomb := (tendsto_power_weighted_zero_of_cesaro_zero ha0 ha1 hd).add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr fun N ↦ ?_
  rw [mul_assoc, ← mul_add]; congr 1
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by dsimp [d]; ring

/-- **Power-weighted Birkhoff pointwise ergodic theorem**: for a measure-preserving transformation
$T$ on a finite measure space $(X, \mu)$, an integrable observable $f : X \to \mathbb{R}$, and
$a \in [0, 1)$, $\frac{1-a}{N^{1-a}} \sum_{n=1}^N n^{-a} f(T^n x) \to \mu[f \mid \mathcal{I}_T](x)$
$\mu$-almost everywhere. -/
theorem ae_tendsto_power_weighted_birkhoff_condExp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ((1 - a) / (N : ℝ) ^ (1 - a)) *
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * f (T^[n] x))
      atTop (nhds (μ[f | MeasurableSpace.invariants T] x)) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf] with x hx
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    refine (by simpa using tendsto_const_nhds.add hinv :
      Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)⁻¹) atTop (nhds 1)).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hNp]
  have hcomb := (hrat.mul (hx.comp (tendsto_add_atTop_nat 1))).sub
    (by simpa using hinv.mul_const (f x) : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * f x) _ (nhds 0))
  rw [one_mul, sub_zero] at hcomb
  refine tendsto_power_weighted_sum_of_cesaro ha0 ha1 (hcomb.congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_))
  have hNp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1p : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hsum_split : ∑ k ∈ Finset.range (N + 1), f (T^[k] x) =
      f x + ∑ n ∈ Finset.Icc 1 N, f (T^[n] x) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), Function.iterate_zero, id_eq]; congr 1
  dsimp only [Function.comp_apply]; rw [birkhoffAverage, birkhoffSum, smul_eq_mul, hsum_split]
  field_simp [hNp, hN1p]; ring

end PowerWeightedCesaro

end PaperLib.Dynamics
