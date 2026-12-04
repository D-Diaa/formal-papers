/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.LatticeRegularity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.Tight

import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

/-!
# Tightness and Compact Containment for Piecewise-Linear Lattice Paths

This module constructs piecewise-linear continuous-time paths from the discrete lattice branching
Markov chains of `LatticeBranching` and proves:

1. Piecewise-linear interpolation `piecewiseLinear` and `chainInterp`, together with continuity,
   measurability, linearity, monotonicity, past-dependence, and horizon slices `chainPathSlice`
   valued in `C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ)`.
2. Uniform-in-`n` fourth-moment bounds on both marginal values and time increments of
   `chainInterp d n μ C_g h (testFnEval c)`.
3. An elementary rational-arithmetic Kolmogorov continuity-modulus bound on `C([0, B], ℝ)` from
   fourth-moment increment control `E[(γ t - γ s)^4] ≤ K * (t - s)^2`.
4. Tightness of the sequence of path-slice laws on `C([0, T + 1], ℝ)` via
   `TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus`.
5. Uniform-in-`n` compact containment in `L¹` for the supremum norm `‖chainPathSlice ...‖` of the
   radial cutoff processes `testFnEval (.cutoff R)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Piecewise-Linear Interpolation and Path Slices -/

section Interpolation

/-- Piecewise-linear interpolation of a sequence `a : ℕ → ℝ` on `[0, ∞)`, extended constantly
by `a 0` for `u ≤ 0`. -/
noncomputable def piecewiseLinear (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  let v := max u 0
  let k := Nat.floor v
  let θ := v - (k : ℝ)
  (1 - θ) * a k + θ * a (k + 1)

@[simp]
lemma piecewiseLinear_nat (a : ℕ → ℝ) (k : ℕ) : piecewiseLinear a (k : ℝ) = a k := by
  unfold piecewiseLinear
  simp

lemma piecewiseLinear_zero (a : ℕ → ℝ) : piecewiseLinear a 0 = a 0 := by
  simpa using piecewiseLinear_nat a 0

lemma piecewiseLinear_eq_of_nonpos (a : ℕ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    piecewiseLinear a u = a 0 := by
  unfold piecewiseLinear
  have h0 : max u 0 = 0 := max_eq_right hu
  simp [h0]

lemma piecewiseLinear_eq_on_Icc (a : ℕ → ℝ) (k : ℕ) {u : ℝ}
    (h1 : (k : ℝ) ≤ u) (h2 : u ≤ (k : ℝ) + 1) :
    piecewiseLinear a u = (1 - (u - (k : ℝ))) * a k + (u - (k : ℝ)) * a (k + 1) := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, piecewiseLinear_nat]
    push_cast
    ring
  · unfold piecewiseLinear
    have hu0 : 0 ≤ u := (Nat.cast_nonneg k).trans h1
    have hmax : max u 0 = u := max_eq_left hu0
    have hfl : Nat.floor u = k := Nat.floor_eq_iff hu0 |>.mpr ⟨h1, hlt⟩
    simp [hmax, hfl]

lemma continuous_piecewiseLinear (a : ℕ → ℝ) : Continuous (piecewiseLinear a) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hneg : u₀ < 0
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 u₀ := Iio_mem_nhds hneg
    exact (continuousAt_const (y := a 0)).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio 0, hmem,
        fun u hu ↦ (piecewiseLinear_eq_of_nonpos a (le_of_lt hu)).symm⟩)
  · push Not at hneg
    set k := Nat.floor u₀
    have hk_le : (k : ℝ) ≤ u₀ := Nat.floor_le hneg
    have hk_lt : u₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one u₀
    rcases eq_or_lt_of_le hk_le with heq | hgt
    · rw [continuousAt_iff_continuous_left_right]
      constructor
      · by_cases hk0 : k = 0
        · have hu0 : u₀ = 0 := by rw [hk0] at heq; simpa using heq.symm
          subst hu0
          refine (continuousWithinAt_const (b := a 0)).congr ?_ (piecewiseLinear_zero a)
          intro u hu
          exact piecewiseLinear_eq_of_nonpos a hu
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hcont : Continuous (fun u : ℝ ↦
              (1 - (u - (m : ℝ))) * a m + (u - (m : ℝ)) * a (m + 1)) := by fun_prop
          have hu0 : u₀ = (m : ℝ) + 1 := by rw [hm] at heq; push_cast at heq; linarith
          refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [Icc_mem_nhdsLE (show (m : ℝ) < u₀ by linarith)] with u hu
            exact piecewiseLinear_eq_on_Icc a m hu.1 (hu.2.trans_eq hu0)
          · exact piecewiseLinear_eq_on_Icc a m (by linarith) (le_of_eq hu0)
      · have hcont : Continuous (fun u : ℝ ↦
            (1 - (u - (k : ℝ))) * a k + (u - (k : ℝ)) * a (k + 1)) := by fun_prop
        refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Icc_mem_nhdsGE (show u₀ < (k : ℝ) + 1 by linarith)] with u hu
          exact piecewiseLinear_eq_on_Icc a k (heq.trans_le hu.1) hu.2
        · exact piecewiseLinear_eq_on_Icc a k (le_of_eq heq) (le_of_lt hk_lt)
    · have hcont : Continuous (fun u : ℝ ↦
          (1 - (u - (k : ℝ))) * a k + (u - (k : ℝ)) * a (k + 1)) := by fun_prop
      exact hcont.continuousAt.congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (k : ℝ) ((k : ℝ) + 1),
          Ioo_mem_nhds hgt hk_lt, fun u hu ↦
            (piecewiseLinear_eq_on_Icc a k hu.1.le hu.2.le).symm⟩)

private lemma piecewiseLinear_weights_nonneg (u : ℝ) :
    let v := max u 0
    0 ≤ 1 - (v - (Nat.floor v : ℝ)) ∧ 0 ≤ v - (Nat.floor v : ℝ) := by
  refine ⟨?_, sub_nonneg.mpr (Nat.floor_le (le_max_right u 0))⟩
  linarith [Nat.lt_floor_add_one (max u 0)]

lemma piecewiseLinear_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (u : ℝ) :
    0 ≤ piecewiseLinear a u := by
  obtain ⟨hθ1, hθ0⟩ := piecewiseLinear_weights_nonneg u
  exact add_nonneg (mul_nonneg hθ1 (ha _)) (mul_nonneg hθ0 (ha _))

lemma piecewiseLinear_mono {a b : ℕ → ℝ} (hab : ∀ k, a k ≤ b k) (u : ℝ) :
    piecewiseLinear a u ≤ piecewiseLinear b u := by
  obtain ⟨hθ1, hθ0⟩ := piecewiseLinear_weights_nonneg u
  exact add_le_add (mul_le_mul_of_nonneg_left (hab _) hθ1)
    (mul_le_mul_of_nonneg_left (hab _) hθ0)

lemma piecewiseLinear_add (a b : ℕ → ℝ) (u : ℝ) :
    piecewiseLinear (fun k ↦ a k + b k) u = piecewiseLinear a u + piecewiseLinear b u := by
  unfold piecewiseLinear; ring

lemma piecewiseLinear_smul (c : ℝ) (a : ℕ → ℝ) (u : ℝ) :
    piecewiseLinear (fun k ↦ c * a k) u = c * piecewiseLinear a u := by
  unfold piecewiseLinear; ring

lemma abs_piecewiseLinear_le {a : ℕ → ℝ} {B : ℝ} (hB : ∀ k, |a k| ≤ B) (u : ℝ) :
    |piecewiseLinear a u| ≤ B := by
  obtain ⟨hθ1, hθ0⟩ := piecewiseLinear_weights_nonneg u
  set v := max u 0
  unfold piecewiseLinear
  calc |(1 - (v - (Nat.floor v : ℝ))) * a (Nat.floor v) +
        (v - (Nat.floor v : ℝ)) * a (Nat.floor v + 1)|
      ≤ |(1 - (v - (Nat.floor v : ℝ))) * a (Nat.floor v)| +
        |(v - (Nat.floor v : ℝ)) * a (Nat.floor v + 1)| := abs_add_le _ _
    _ = (1 - (v - (Nat.floor v : ℝ))) * |a (Nat.floor v)| +
        (v - (Nat.floor v : ℝ)) * |a (Nat.floor v + 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
    _ ≤ (1 - (v - (Nat.floor v : ℝ))) * B + (v - (Nat.floor v : ℝ)) * B :=
          add_le_add (mul_le_mul_of_nonneg_left (hB _) hθ1)
            (mul_le_mul_of_nonneg_left (hB _) hθ0)
    _ = B := by ring

lemma piecewiseLinear_le_partialSups {a : ℕ → ℝ} {N : ℕ} {u : ℝ} (hu : u ≤ (N : ℝ)) :
    piecewiseLinear a u ≤ partialSups a N := by
  by_cases hu0 : u ≤ 0
  · rw [piecewiseLinear_eq_of_nonpos a hu0]
    exact le_partialSups_of_le a (Nat.zero_le N)
  · push Not at hu0
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [piecewiseLinear_nat]
      exact le_partialSups a N
    · unfold piecewiseLinear
      have hmax : max u 0 = u := max_eq_left hu0.le
      set k := Nat.floor u
      have hk_lt : k < N := (Nat.floor_lt hu0.le).mpr hlt
      have hk_le : k ≤ N := hk_lt.le
      have hk1_le : k + 1 ≤ N := hk_lt
      have hθ0 : 0 ≤ u - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le hu0.le)
      have hθ1 : 0 ≤ 1 - (u - (k : ℝ)) := by linarith [Nat.lt_floor_add_one u]
      simp only [hmax]
      calc (1 - (u - (k : ℝ))) * a k + (u - (k : ℝ)) * a (k + 1)
          ≤ (1 - (u - (k : ℝ))) * partialSups a N + (u - (k : ℝ)) * partialSups a N :=
            add_le_add (mul_le_mul_of_nonneg_left (le_partialSups_of_le a hk_le) hθ1)
              (mul_le_mul_of_nonneg_left (le_partialSups_of_le a hk1_le) hθ0)
        _ = partialSups a N := by ring

/-- Piecewise-linear continuous-time interpolation of `chainPair d n μ C_g h f · ω` at time
`t : ℝ`, with grid spacing `timeStep d n C_g`. -/
noncomputable def chainInterp (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (ω : ChainΩ d n) : ℝ :=
  piecewiseLinear (fun k ↦ chainPair d n μ C_g h f k ω) (t / timeStep d n C_g)

@[simp]
lemma chainInterp_zero (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    chainInterp d n μ C_g h f 0 ω = chainPair d n μ C_g h f 0 ω := by
  simp [chainInterp, piecewiseLinear_zero]

@[simp]
lemma chainInterp_grid (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (ω : ChainΩ d n) :
    chainInterp d n μ C_g h f ((k : ℝ) * timeStep d n C_g) ω =
      chainPair d n μ C_g h f k ω := by
  have hδ : timeStep d n C_g ≠ 0 := (timeStep_pos d n C_g).ne'
  simp [chainInterp, mul_div_cancel_right₀ _ hδ]

lemma continuous_chainInterp (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    Continuous (fun t : ℝ ↦ chainInterp d n μ C_g h f t ω) :=
  (continuous_piecewiseLinear _).comp (continuous_id.div_const _)

lemma measurable_chainInterp (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    Measurable (chainInterp d n μ C_g h f t) := by
  unfold chainInterp piecewiseLinear
  exact (measurable_const.mul (measurable_chainPair d n μ C_g h f _)).add
    (measurable_const.mul (measurable_chainPair d n μ C_g h f _))

lemma chainInterp_nonneg {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) (ω : ChainΩ d n) :
    0 ≤ chainInterp d n μ C_g h f t ω :=
  piecewiseLinear_nonneg (fun k ↦ chainPair_nonneg hsum hf k ω) _

lemma chainInterp_mono {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h12 : ∀ x, f₁ x ≤ f₂ x)
    (t : ℝ) (ω : ChainΩ d n) :
    chainInterp d n μ C_g h f₁ t ω ≤ chainInterp d n μ C_g h f₂ t ω :=
  piecewiseLinear_mono (fun k ↦ chainPair_mono hsum h12 k ω) _

lemma chainInterp_add (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (ω : ChainΩ d n) :
    chainInterp d n μ C_g h (fun x ↦ f₁ x + f₂ x) t ω =
      chainInterp d n μ C_g h f₁ t ω + chainInterp d n μ C_g h f₂ t ω := by
  have hpair : (fun k ↦ chainPair d n μ C_g h (fun x ↦ f₁ x + f₂ x) k ω) =
      fun k ↦ chainPair d n μ C_g h f₁ k ω + chainPair d n μ C_g h f₂ k ω :=
    funext fun k ↦ chainPair_add d n μ C_g h f₁ f₂ k ω
  simpa only [chainInterp, hpair] using piecewiseLinear_add _ _ _

lemma chainInterp_smul (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (ω : ChainΩ d n) :
    chainInterp d n μ C_g h (fun x ↦ c * f x) t ω =
      c * chainInterp d n μ C_g h f t ω := by
  have hpair : (fun k ↦ chainPair d n μ C_g h (fun x ↦ c * f x) k ω) =
      fun k ↦ c * chainPair d n μ C_g h f k ω :=
    funext fun k ↦ chainPair_smul d n μ C_g h c f k ω
  simpa only [chainInterp, hpair] using piecewiseLinear_smul c _ _

lemma chainInterp_depends_on_past (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {k : ℕ} {t : ℝ}
    (ht : t ≤ (k : ℝ) * timeStep d n C_g)
    {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < k, ω₁ i = ω₂ i) :
    chainInterp d n μ C_g h f t ω₁ = chainInterp d n μ C_g h f t ω₂ := by
  have hδ : 0 < timeStep d n C_g := timeStep_pos d n C_g
  have hu : t / timeStep d n C_g ≤ (k : ℝ) := (div_le_iff₀ hδ).mpr ht
  by_cases ht0 : t / timeStep d n C_g ≤ 0
  · simp only [chainInterp, piecewiseLinear_eq_of_nonpos _ ht0]
    exact chainPair_depends_on_past d n μ C_g h f 0 fun i hi ↦ (Nat.not_lt_zero i hi).elim
  · push Not at ht0
    rcases eq_or_lt_of_le hu with heq_u | hlt_u
    · simp only [chainInterp, heq_u, piecewiseLinear_nat]
      exact chainPair_depends_on_past d n μ C_g h f k heq
    · unfold chainInterp piecewiseLinear
      have hmax : max (t / timeStep d n C_g) 0 = t / timeStep d n C_g := max_eq_left ht0.le
      set m := Nat.floor (t / timeStep d n C_g)
      have hm_lt : m < k := (Nat.floor_lt ht0.le).mpr hlt_u
      simp only [hmax]
      rw [chainPair_depends_on_past d n μ C_g h f m (fun i hi ↦ heq i (lt_trans hi hm_lt)),
        chainPair_depends_on_past d n μ C_g h f (m + 1)
          (fun i hi ↦ heq i (lt_of_lt_of_le hi hm_lt))]

lemma exists_abs_chainInterp_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, |chainInterp d n μ C_g h f t ω| ≤ B := by
  set v := max (t / timeStep d n C_g) 0
  set k := Nat.floor v
  obtain ⟨B₁, hB₁, h1⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum f k
  obtain ⟨B₂, hB₂, h2⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum f (k + 1)
  refine ⟨max B₁ B₂, le_trans hB₁ (le_max_left _ _), fun ω ↦ ?_⟩
  unfold chainInterp piecewiseLinear
  have hv : 0 ≤ v := le_max_right _ 0
  have hθ0 : 0 ≤ v - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le hv)
  have hθ1 : 0 ≤ 1 - (v - (k : ℝ)) := by linarith [Nat.lt_floor_add_one v]
  calc |(1 - (v - (k : ℝ))) * chainPair d n μ C_g h f k ω +
        (v - (k : ℝ)) * chainPair d n μ C_g h f (k + 1) ω|
      ≤ (1 - (v - (k : ℝ))) * |chainPair d n μ C_g h f k ω| +
        (v - (k : ℝ)) * |chainPair d n μ C_g h f (k + 1) ω| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
    _ ≤ (1 - (v - (k : ℝ))) * max B₁ B₂ + (v - (k : ℝ)) * max B₁ B₂ :=
          add_le_add (mul_le_mul_of_nonneg_left ((h1 ω).trans (le_max_left _ _)) hθ1)
            (mul_le_mul_of_nonneg_left ((h2 ω).trans (le_max_right _ _)) hθ0)
    _ = max B₁ B₂ := by ring

/-- Restriction of the piecewise-linear trajectory `chainInterp d n μ C_g h f · ω` to the compact
horizon interval `[0, T + 1]`, viewed as an element of `C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ)`. -/
noncomputable def chainPathSlice (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ) (ω : ChainΩ d n) :
    C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ) :=
  ⟨fun t ↦ chainInterp d n μ C_g h f t.1 ω,
    (continuous_chainInterp d n μ C_g h f ω).comp continuous_subtype_val⟩

@[simp]
lemma chainPathSlice_apply (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ) (ω : ChainΩ d n)
    (t : Set.Icc (0 : ℝ) ((T : ℝ) + 1)) :
    chainPathSlice d n μ C_g h f T ω t = chainInterp d n μ C_g h f t.1 ω := rfl

lemma measurable_chainPathSlice (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ) :
    Measurable (chainPathSlice d n μ C_g h f T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ measurable_chainInterp d n μ C_g h f t.1

lemma norm_chainPathSlice_le_partialSups {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, 0 ≤ f x) (T : ℕ) (ω : ChainΩ d n) :
    ‖chainPathSlice d n μ C_g h f T ω‖ ≤
      partialSups (fun k ↦ chainPair d n μ C_g h f k ω)
        ((T + 1) * stepCount d n C_g + 1) := by
  set N := (T + 1) * stepCount d n C_g + 1
  have hps_nn : 0 ≤ partialSups (fun k ↦ chainPair d n μ C_g h f k ω) N :=
    (chainPair_nonneg (μ := μ) hsum hf 0 ω).trans
      (le_partialSups_of_le (fun k ↦ chainPair d n μ C_g h f k ω) (Nat.zero_le N))
  rw [ContinuousMap.norm_le _ hps_nn]
  intro t
  rw [Real.norm_eq_abs, chainPathSlice_apply,
    abs_of_nonneg (chainInterp_nonneg hsum hf t.1 ω)]
  have hδ : 0 < timeStep d n C_g := timeStep_pos d n C_g
  have hsc : ((stepCount d n C_g : ℕ) : ℝ) * timeStep d n C_g = 1 :=
    stepCount_mul_timeStep d n C_g
  have ht_le : t.1 / timeStep d n C_g ≤ (N : ℝ) := by
    rw [div_le_iff₀ hδ]
    have hN_eq : (N : ℝ) * timeStep d n C_g = ((T : ℝ) + 1) + timeStep d n C_g := by
      simp only [N]
      push_cast
      calc (((T : ℝ) + 1) * (stepCount d n C_g : ℝ) + 1) * timeStep d n C_g
          = ((T : ℝ) + 1) * ((stepCount d n C_g : ℝ) * timeStep d n C_g) + timeStep d n C_g := by
            ring
        _ = ((T : ℝ) + 1) + timeStep d n C_g := by rw [hsc, mul_one]
    linarith [t.2.2, hδ]
  exact piecewiseLinear_le_partialSups ht_le

end Interpolation

/-! ### 2. Uniform Fourth-Moment Bounds on Interpolated Paths -/

section UniformFourthMoments

private lemma pow_four_add_two_le (x y : ℝ) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h3 : (x + y) ^ 4 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
    have hnn : 0 ≤ (x + y) ^ 2 := sq_nonneg _; nlinarith
  nlinarith

private lemma pow_four_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≤ 3 * (x ^ 4 + y ^ 4 + z ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]
  have h3 : (x + y + z) ^ 4 ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := by
    have hnn : 0 ≤ (x + y + z) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

private lemma integral_pow_four_two_combo {α : Type*} [MeasurableSpace α] {P : Measure α}
    {W X Y : α → ℝ} {c₁ c₂ A B : ℝ}
    (hW : ∀ ω, W ω = c₁ * X ω + c₂ * Y ω)
    (iW : Integrable (fun ω ↦ (W ω) ^ 4) P)
    (iX : Integrable (fun ω ↦ (X ω) ^ 4) P)
    (iY : Integrable (fun ω ↦ (Y ω) ^ 4) P)
    (hX : ∫ ω, (X ω) ^ 4 ∂P ≤ A) (hY : ∫ ω, (Y ω) ^ 4 ∂P ≤ B) :
    ∫ ω, (W ω) ^ 4 ∂P ≤ 8 * (c₁ ^ 4 * A + c₂ ^ 4 * B) := by
  have hpw : ∀ ω, (W ω) ^ 4 ≤ 8 * (c₁ ^ 4 * (X ω) ^ 4 + c₂ ^ 4 * (Y ω) ^ 4) := fun ω ↦ by
    rw [hW ω]
    refine (pow_four_add_two_le (c₁ * X ω) (c₂ * Y ω)).trans_eq ?_
    ring
  have i1 : Integrable (fun ω ↦ c₁ ^ 4 * (X ω) ^ 4) P := iX.const_mul _
  have i2 : Integrable (fun ω ↦ c₂ ^ 4 * (Y ω) ^ 4) P := iY.const_mul _
  have i12 : Integrable (fun ω ↦ c₁ ^ 4 * (X ω) ^ 4 + c₂ ^ 4 * (Y ω) ^ 4) P := i1.add i2
  calc ∫ ω, (W ω) ^ 4 ∂P
      ≤ ∫ ω, 8 * (c₁ ^ 4 * (X ω) ^ 4 + c₂ ^ 4 * (Y ω) ^ 4) ∂P :=
        integral_mono iW (i12.const_mul 8) hpw
    _ = 8 * (c₁ ^ 4 * (∫ ω, (X ω) ^ 4 ∂P) + c₂ ^ 4 * (∫ ω, (Y ω) ^ 4 ∂P)) := by
        rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ 8 * (c₁ ^ 4 * A + c₂ ^ 4 * B) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hX (by positivity))
          (mul_le_mul_of_nonneg_left hY (by positivity))) (by norm_num)

private lemma integral_pow_four_three_combo {α : Type*} [MeasurableSpace α] {P : Measure α}
    {W X Y Z : α → ℝ} {c₁ c₂ A B C : ℝ}
    (hW : ∀ ω, W ω = c₁ * X ω + Y ω + c₂ * Z ω)
    (iW : Integrable (fun ω ↦ (W ω) ^ 4) P)
    (iX : Integrable (fun ω ↦ (X ω) ^ 4) P)
    (iY : Integrable (fun ω ↦ (Y ω) ^ 4) P)
    (iZ : Integrable (fun ω ↦ (Z ω) ^ 4) P)
    (hX : ∫ ω, (X ω) ^ 4 ∂P ≤ A) (hY : ∫ ω, (Y ω) ^ 4 ∂P ≤ B)
    (hZ : ∫ ω, (Z ω) ^ 4 ∂P ≤ C) :
    ∫ ω, (W ω) ^ 4 ∂P ≤ 27 * (c₁ ^ 4 * A + B + c₂ ^ 4 * C) := by
  have hpw : ∀ ω, (W ω) ^ 4 ≤ 27 * (c₁ ^ 4 * (X ω) ^ 4 + (Y ω) ^ 4 + c₂ ^ 4 * (Z ω) ^ 4) :=
    fun ω ↦ by
      rw [hW ω]
      refine (pow_four_add_three_le (c₁ * X ω) (Y ω) (c₂ * Z ω)).trans_eq ?_
      ring
  have i1 : Integrable (fun ω ↦ c₁ ^ 4 * (X ω) ^ 4) P := iX.const_mul _
  have i3 : Integrable (fun ω ↦ c₂ ^ 4 * (Z ω) ^ 4) P := iZ.const_mul _
  have i12 : Integrable (fun ω ↦ c₁ ^ 4 * (X ω) ^ 4 + (Y ω) ^ 4) P := i1.add iY
  have i123 : Integrable (fun ω ↦ c₁ ^ 4 * (X ω) ^ 4 + (Y ω) ^ 4 + c₂ ^ 4 * (Z ω) ^ 4) P :=
    i12.add i3
  calc ∫ ω, (W ω) ^ 4 ∂P
      ≤ ∫ ω, 27 * (c₁ ^ 4 * (X ω) ^ 4 + (Y ω) ^ 4 + c₂ ^ 4 * (Z ω) ^ 4) ∂P :=
        integral_mono iW (i123.const_mul 27) hpw
    _ = 27 * (c₁ ^ 4 * (∫ ω, (X ω) ^ 4 ∂P) + (∫ ω, (Y ω) ^ 4 ∂P) +
          c₂ ^ 4 * (∫ ω, (Z ω) ^ 4 ∂P)) := by
        rw [integral_const_mul, integral_add i12 i3, integral_add i1 iY, integral_const_mul,
          integral_const_mul]
    _ ≤ 27 * (c₁ ^ 4 * A + B + c₂ ^ 4 * C) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hX (by positivity)) hY)
          (mul_le_mul_of_nonneg_left hZ (by positivity))) (by norm_num)

/-- Uniform-in-`n` fourth-moment bound on marginal values of `chainInterp (testFnEval c)`. -/
theorem exists_uniform_chainInterp_pow_four_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (T : ℕ) :
    ∃ B ≥ 0, ∀ (n : ℕ) (t : Set.Icc (0 : ℝ) ((T : ℝ) + 1)),
      ∫ ω, (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 ∂chainP d n ≤ B := by
  obtain ⟨M_f, hMf⟩ := (isBoundedC2_testFnEval c).2.1
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hB₄ : 0 < massMomentBound μ C_g T := massMomentBound_pos μ C_g T
  refine ⟨16 * M_f ^ 4 * massMomentBound μ C_g T, by positivity, fun n t ↦ ?_⟩
  set δ := timeStep d n C_g
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  set u := t.1 / δ
  have hu0 : 0 ≤ u := div_nonneg t.2.1 hδ.le
  set k := Nat.floor u
  have hk_le : (k : ℝ) * δ ≤ (T : ℝ) + 2 := by
    have h1 : (k : ℝ) ≤ u := Nat.floor_le hu0
    have h2 : (k : ℝ) * δ ≤ t.1 := (le_div_iff₀ hδ).mp h1
    linarith [t.2.2]
  have hk1_le : ((k + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
    push_cast
    have h1 : (k : ℝ) * δ ≤ t.1 := (le_div_iff₀ hδ).mp (Nat.floor_le hu0)
    linarith [t.2.2, hδ1]
  have hpw : ∀ ω : ChainΩ d n,
      (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 ≤
        8 * M_f ^ 4 * ((1 + (chainMass d n μ C_g h k ω) ^ 4) +
          (1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4)) := fun ω ↦ by
    have hθ0 : 0 ≤ u - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le hu0)
    have hθ1 : 0 ≤ 1 - (u - (k : ℝ)) := by linarith [Nat.lt_floor_add_one u]
    have hbd : ∀ j : ℕ, |chainPair d n μ C_g h (testFnEval c) j ω| ≤
        M_f * chainMass d n μ C_g h j ω := fun j ↦
      abs_chainPair_le (μ := μ) hsum hMf j ω
    have habs : |chainInterp d n μ C_g h (testFnEval c) t.1 ω| ≤
        M_f * chainMass d n μ C_g h k ω + M_f * chainMass d n μ C_g h (k + 1) ω := by
      have heq : chainInterp d n μ C_g h (testFnEval c) t.1 ω =
          (1 - (u - (k : ℝ))) * chainPair d n μ C_g h (testFnEval c) k ω +
            (u - (k : ℝ)) * chainPair d n μ C_g h (testFnEval c) (k + 1) ω :=
        piecewiseLinear_eq_on_Icc _ k (Nat.floor_le hu0) (Nat.lt_floor_add_one u).le
      rw [heq]
      calc |(1 - (u - (k : ℝ))) * chainPair d n μ C_g h (testFnEval c) k ω +
            (u - (k : ℝ)) * chainPair d n μ C_g h (testFnEval c) (k + 1) ω|
          ≤ (1 - (u - (k : ℝ))) * |chainPair d n μ C_g h (testFnEval c) k ω| +
            (u - (k : ℝ)) * |chainPair d n μ C_g h (testFnEval c) (k + 1) ω| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
        _ ≤ 1 * (M_f * chainMass d n μ C_g h k ω) +
            1 * (M_f * chainMass d n μ C_g h (k + 1) ω) :=
              add_le_add (mul_le_mul (by linarith) (hbd k) (abs_nonneg _) zero_le_one)
                (mul_le_mul (by linarith) (hbd (k + 1)) (abs_nonneg _) zero_le_one)
        _ = M_f * chainMass d n μ C_g h k ω + M_f * chainMass d n μ C_g h (k + 1) ω := by
              simp only [one_mul]
    have h4 : (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 ≤
        (M_f * chainMass d n μ C_g h k ω + M_f * chainMass d n μ C_g h (k + 1) ω) ^ 4 := by
      rw [show (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 =
        |chainInterp d n μ C_g h (testFnEval c) t.1 ω| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    have hadd := pow_four_add_two_le (M_f * chainMass d n μ C_g h k ω)
      (M_f * chainMass d n μ C_g h (k + 1) ω)
    refine h4.trans (hadd.trans ?_)
    have hnn : 0 ≤ 8 * M_f ^ 4 := by positivity
    nlinarith [mul_pow M_f (chainMass d n μ C_g h k ω) 4,
      mul_pow M_f (chainMass d n μ C_g h (k + 1) ω) 4]
  obtain ⟨Bk, _, hbk⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  obtain ⟨Bk1, _, hbk1⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum (k + 1)
  have hint_k : Integrable (fun ω ↦ 1 + (chainMass d n μ C_g h k ω) ^ 4) (chainP d n) :=
    Integrable.of_bound
      (measurable_const.add ((measurable_chainMass d n μ C_g h k).pow_const 4)).aestronglyMeasurable
      (1 + Bk ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum k ω) (hbk ω) 4))
  have hint_k1 : Integrable (fun ω ↦ 1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4) (chainP d n) :=
    Integrable.of_bound
      (measurable_const.add
        ((measurable_chainMass d n μ C_g h (k + 1)).pow_const 4)).aestronglyMeasurable
      (1 + Bk1 ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum (k + 1) ω) (hbk1 ω) 4))
  have hint_rhs : Integrable (fun ω ↦
      8 * M_f ^ 4 * ((1 + (chainMass d n μ C_g h k ω) ^ 4) +
        (1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4))) (chainP d n) :=
    (hint_k.add hint_k1).const_mul (8 * M_f ^ 4)
  obtain ⟨Bi, _, hbi⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) t.1
  have hint_lhs : Integrable (fun ω ↦ (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4)
      (chainP d n) :=
    Integrable.of_bound
      ((measurable_chainInterp d n μ C_g h (testFnEval c) t.1).pow_const 4).aestronglyMeasurable
      (Bi ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbi ω) 4)
  calc ∫ ω, (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 ∂chainP d n
      ≤ ∫ ω, 8 * M_f ^ 4 * ((1 + (chainMass d n μ C_g h k ω) ^ 4) +
          (1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4)) ∂chainP d n :=
        integral_mono hint_lhs hint_rhs hpw
    _ = 8 * M_f ^ 4 * ((∫ ω, (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n) +
          (∫ ω, (1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4) ∂chainP d n)) := by
        rw [integral_const_mul, integral_add hint_k hint_k1]
    _ ≤ 8 * M_f ^ 4 * (massMomentBound μ C_g T + massMomentBound μ C_g T) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hk_le)
            (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hk1_le)) (by positivity)
    _ = 16 * M_f ^ 4 * massMomentBound μ C_g T := by ring

/-- Uniform-in-`n` fourth-moment increment bound for `chainInterp (testFnEval c)` on `[0, T + 1]`:
`E[(Y_t - Y_s)^4] ≤ K * (t - s)^2` for all `s, t ∈ [0, T + 1]`. -/
theorem exists_uniform_chainInterp_sub_four_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (T : ℕ) :
    ∃ K ≥ 0, ∀ (n : ℕ) (s t : Set.Icc (0 : ℝ) ((T : ℝ) + 1)),
      ∫ ω, (chainInterp d n μ C_g h (testFnEval c) t.1 ω -
          chainInterp d n μ C_g h (testFnEval c) s.1 ω) ^ 4 ∂chainP d n ≤
        K * (t.1 - s.1) ^ 2 := by
  obtain ⟨K₀, hK₀, hpair4⟩ := exists_uniform_chainPair_sub_four_bound μ hsum htrunc c T
  refine ⟨81 * K₀, by positivity, fun n s t ↦ ?_⟩
  suffices hord : ∀ (a b : Set.Icc (0 : ℝ) ((T : ℝ) + 1)), a.1 ≤ b.1 →
      ∫ ω, (chainInterp d n μ C_g h (testFnEval c) b.1 ω -
          chainInterp d n μ C_g h (testFnEval c) a.1 ω) ^ 4 ∂chainP d n ≤
        81 * K₀ * (b.1 - a.1) ^ 2 by
    rcases le_total s.1 t.1 with hst | hts
    · exact hord s t hst
    · have heq : (fun ω ↦ (chainInterp d n μ C_g h (testFnEval c) t.1 ω -
          chainInterp d n μ C_g h (testFnEval c) s.1 ω) ^ 4) =
          fun ω ↦ (chainInterp d n μ C_g h (testFnEval c) s.1 ω -
            chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 := by ext ω; ring
      rw [heq, show (t.1 - s.1) ^ 2 = (s.1 - t.1) ^ 2 by ring]
      exact hord t s hts
  intro a b hab
  set δ := timeStep d n C_g
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  set u₁ := a.1 / δ
  set u₂ := b.1 / δ
  have hu₁ : 0 ≤ u₁ := div_nonneg a.2.1 hδ.le
  have hu₂ : 0 ≤ u₂ := div_nonneg b.2.1 hδ.le
  have hu12 : u₁ ≤ u₂ := div_le_div_of_nonneg_right hab hδ.le
  set k₁ := Nat.floor u₁
  set k₂ := Nat.floor u₂
  have hk12 : k₁ ≤ k₂ := Nat.floor_mono hu12
  set θ₁ := u₁ - (k₁ : ℝ)
  set θ₂ := u₂ - (k₂ : ℝ)
  have hθ₁0 : 0 ≤ θ₁ := sub_nonneg.mpr (Nat.floor_le hu₁)
  have hθ₁1 : θ₁ < 1 := by linarith [Nat.lt_floor_add_one u₁]
  have hθ₂0 : 0 ≤ θ₂ := sub_nonneg.mpr (Nat.floor_le hu₂)
  have hθ₂1 : θ₂ < 1 := by linarith [Nat.lt_floor_add_one u₂]
  have hk₁1_le : ((k₁ + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
    push_cast
    have h1 : (k₁ : ℝ) * δ ≤ a.1 := (le_div_iff₀ hδ).mp (Nat.floor_le hu₁)
    linarith [a.2.2, hδ1]
  have hk₂1_le : ((k₂ + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
    push_cast
    have h1 : (k₂ : ℝ) * δ ≤ b.1 := (le_div_iff₀ hδ).mp (Nat.floor_le hu₂)
    linarith [b.2.2, hδ1]
  have hk₂_le : (k₂ : ℝ) * δ ≤ (T : ℝ) + 2 := by
    have h1 : (k₂ : ℝ) * δ ≤ b.1 := (le_div_iff₀ hδ).mp (Nat.floor_le hu₂)
    linarith [b.2.2]
  have hpair_int : ∀ j₁ j₂ : ℕ, Integrable (fun ω ↦
      (chainPair d n μ C_g h (testFnEval c) j₂ ω -
        chainPair d n μ C_g h (testFnEval c) j₁ ω) ^ 4) (chainP d n) := fun j₁ j₂ ↦ by
    obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) j₁
    obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) j₂
    exact Integrable.of_bound
      (((measurable_chainPair d n μ C_g h (testFnEval c) j₂).sub
        (measurable_chainPair d n μ C_g h (testFnEval c) j₁)).pow_const 4).aestronglyMeasurable
      ((B₂ + B₁) ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hb₂ ω) (hb₁ ω))) 4)
  have hint_lhs : Integrable (fun ω ↦
      (chainInterp d n μ C_g h (testFnEval c) b.1 ω -
        chainInterp d n μ C_g h (testFnEval c) a.1 ω) ^ 4) (chainP d n) := by
    obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) a.1
    obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) b.1
    exact Integrable.of_bound
      (((measurable_chainInterp d n μ C_g h (testFnEval c) b.1).sub
        (measurable_chainInterp d n μ C_g h (testFnEval c) a.1)).pow_const 4).aestronglyMeasurable
      ((B₂ + B₁) ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hb₂ ω) (hb₁ ω))) 4)
  have hba_eq : (u₂ - u₁) * δ = b.1 - a.1 := by
    simp only [u₁, u₂]; field_simp [hδ.ne']
  have heq_a : ∀ ω : ChainΩ d n, chainInterp d n μ C_g h (testFnEval c) a.1 ω =
      (1 - θ₁) * chainPair d n μ C_g h (testFnEval c) k₁ ω +
        θ₁ * chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω := fun ω ↦
    piecewiseLinear_eq_on_Icc _ k₁ (Nat.floor_le hu₁) (Nat.lt_floor_add_one u₁).le
  have heq_b : ∀ ω : ChainΩ d n, chainInterp d n μ C_g h (testFnEval c) b.1 ω =
      (1 - θ₂) * chainPair d n μ C_g h (testFnEval c) k₂ ω +
        θ₂ * chainPair d n μ C_g h (testFnEval c) (k₂ + 1) ω := fun ω ↦
    piecewiseLinear_eq_on_Icc _ k₂ (Nat.floor_le hu₂) (Nat.lt_floor_add_one u₂).le
  -- Split by `k₂ = k₁`, `k₂ = k₁ + 1`, or `k₁ + 2 ≤ k₂`.
  by_cases hcase1 : k₁ = k₂
  · have hdiff : ∀ ω : ChainΩ d n,
        chainInterp d n μ C_g h (testFnEval c) b.1 ω -
          chainInterp d n μ C_g h (testFnEval c) a.1 ω =
        (u₂ - u₁) * (chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω -
          chainPair d n μ C_g h (testFnEval c) k₁ ω) := fun ω ↦ by
      rw [heq_b ω, heq_a ω, ← hcase1]
      have hθ_eq : θ₂ - θ₁ = u₂ - u₁ := by simp only [θ₁, θ₂, hcase1]; ring
      linear_combination (chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω -
        chainPair d n μ C_g h (testFnEval c) k₁ ω) * hθ_eq
    have heq4 : (fun ω ↦ (chainInterp d n μ C_g h (testFnEval c) b.1 ω -
          chainInterp d n μ C_g h (testFnEval c) a.1 ω) ^ 4) =
        fun ω ↦ (u₂ - u₁) ^ 4 * (chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω -
          chainPair d n μ C_g h (testFnEval c) k₁ ω) ^ 4 := by
      ext ω; rw [hdiff ω, mul_pow]
    rw [heq4, integral_const_mul]
    have hstep := hpair4 n k₁ (k₁ + 1) (Nat.le_succ k₁) hk₁1_le
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hstep
    have hu_le1 : u₂ - u₁ ≤ 1 := by
      have : θ₂ - θ₁ = u₂ - u₁ := by simp only [θ₁, θ₂, hcase1]; ring
      linarith
    have hu_nn : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hu12
    have hpow4_le2 : (u₂ - u₁) ^ 4 ≤ (u₂ - u₁) ^ 2 := by
      have hsq1 : (u₂ - u₁) ^ 2 ≤ 1 := pow_le_one₀ hu_nn hu_le1
      calc (u₂ - u₁) ^ 4 = (u₂ - u₁) ^ 2 * (u₂ - u₁) ^ 2 := by ring
        _ ≤ (u₂ - u₁) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = (u₂ - u₁) ^ 2 := mul_one _
    calc (u₂ - u₁) ^ 4 * ∫ ω, (chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω -
            chainPair d n μ C_g h (testFnEval c) k₁ ω) ^ 4 ∂chainP d n
        ≤ (u₂ - u₁) ^ 4 * (K₀ * δ ^ 2) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ (u₂ - u₁) ^ 2 * (K₀ * δ ^ 2) := mul_le_mul_of_nonneg_right hpow4_le2 (by positivity)
      _ = K₀ * ((u₂ - u₁) * δ) ^ 2 := by ring
      _ = K₀ * (b.1 - a.1) ^ 2 := by rw [hba_eq]
      _ ≤ 81 * K₀ * (b.1 - a.1) ^ 2 := by
          have : 0 ≤ K₀ * (b.1 - a.1) ^ 2 := by positivity
          linarith
  · by_cases hcase2 : k₂ = k₁ + 1
    · have hdiff : ∀ ω : ChainΩ d n,
          chainInterp d n μ C_g h (testFnEval c) b.1 ω -
            chainInterp d n μ C_g h (testFnEval c) a.1 ω =
          θ₂ * (chainPair d n μ C_g h (testFnEval c) (k₂ + 1) ω -
            chainPair d n μ C_g h (testFnEval c) k₂ ω) +
          (1 - θ₁) * (chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω -
            chainPair d n μ C_g h (testFnEval c) k₁ ω) := fun ω ↦ by
        rw [heq_b ω, heq_a ω, hcase2]; ring
      have hstep1 := hpair4 n k₂ (k₂ + 1) (Nat.le_succ k₂) hk₂1_le
      have hstep2 := hpair4 n k₁ (k₁ + 1) (Nat.le_succ k₁) hk₁1_le
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hstep1 hstep2
      have hgap : u₂ - u₁ = θ₂ + (1 - θ₁) := by
        simp only [θ₁, θ₂, hcase2]; push_cast; ring
      have hθ₂_pow : θ₂ ^ 4 ≤ (u₂ - u₁) ^ 2 := by
        have hsq1 : θ₂ ^ 2 ≤ 1 := pow_le_one₀ hθ₂0 hθ₂1.le
        have h1 : θ₂ ^ 4 ≤ θ₂ ^ 2 := by
          calc θ₂ ^ 4 = θ₂ ^ 2 * θ₂ ^ 2 := by ring
            _ ≤ θ₂ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
            _ = θ₂ ^ 2 := mul_one _
        exact h1.trans (pow_le_pow_left₀ hθ₂0 (by linarith) 2)
      have hθ₁_pow : (1 - θ₁) ^ 4 ≤ (u₂ - u₁) ^ 2 := by
        have h10 : 0 ≤ 1 - θ₁ := by linarith
        have h11 : 1 - θ₁ ≤ 1 := by linarith
        have hsq1 : (1 - θ₁) ^ 2 ≤ 1 := pow_le_one₀ h10 h11
        have h1 : (1 - θ₁) ^ 4 ≤ (1 - θ₁) ^ 2 := by
          calc (1 - θ₁) ^ 4 = (1 - θ₁) ^ 2 * (1 - θ₁) ^ 2 := by ring
            _ ≤ (1 - θ₁) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
            _ = (1 - θ₁) ^ 2 := mul_one _
        exact h1.trans (pow_le_pow_left₀ h10 (by linarith) 2)
      have hcombo := integral_pow_four_two_combo hdiff hint_lhs (hpair_int k₂ (k₂ + 1))
        (hpair_int k₁ (k₁ + 1)) hstep1 hstep2
      calc ∫ ω, (chainInterp d n μ C_g h (testFnEval c) b.1 ω -
              chainInterp d n μ C_g h (testFnEval c) a.1 ω) ^ 4 ∂chainP d n
          ≤ 8 * (θ₂ ^ 4 * (K₀ * δ ^ 2) + (1 - θ₁) ^ 4 * (K₀ * δ ^ 2)) := hcombo
        _ ≤ 8 * ((u₂ - u₁) ^ 2 * (K₀ * δ ^ 2) + (u₂ - u₁) ^ 2 * (K₀ * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hθ₂_pow (by positivity))
              (mul_le_mul_of_nonneg_right hθ₁_pow (by positivity))) (by norm_num)
        _ = 16 * K₀ * ((u₂ - u₁) * δ) ^ 2 := by ring
        _ = 16 * K₀ * (b.1 - a.1) ^ 2 := by rw [hba_eq]
        _ ≤ 81 * K₀ * (b.1 - a.1) ^ 2 := by
            have : 0 ≤ K₀ * (b.1 - a.1) ^ 2 := by positivity
            linarith
    · have hk_gap : k₁ + 2 ≤ k₂ := by omega
      have hdiff : ∀ ω : ChainΩ d n,
          chainInterp d n μ C_g h (testFnEval c) b.1 ω -
            chainInterp d n μ C_g h (testFnEval c) a.1 ω =
          θ₂ * (chainPair d n μ C_g h (testFnEval c) (k₂ + 1) ω -
            chainPair d n μ C_g h (testFnEval c) k₂ ω) +
          (chainPair d n μ C_g h (testFnEval c) k₂ ω -
            chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω) +
          (1 - θ₁) * (chainPair d n μ C_g h (testFnEval c) (k₁ + 1) ω -
            chainPair d n μ C_g h (testFnEval c) k₁ ω) := fun ω ↦ by
        rw [heq_b ω, heq_a ω]; ring
      have hstep1 := hpair4 n k₂ (k₂ + 1) (Nat.le_succ k₂) hk₂1_le
      have hstep2 := hpair4 n (k₁ + 1) k₂ (by omega) hk₂_le
      have hstep3 := hpair4 n k₁ (k₁ + 1) (Nat.le_succ k₁) hk₁1_le
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hstep1 hstep3
      have hu_ge1 : 1 ≤ u₂ - u₁ := by
        have h1 : (k₁ + 2 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk_gap
        have : u₂ - u₁ = ((k₂ : ℝ) - (k₁ : ℝ)) + θ₂ - θ₁ := by simp only [θ₁, θ₂]; ring
        linarith
      have hmid_le : ((k₂ - (k₁ + 1) : ℕ) : ℝ) ≤ u₂ - u₁ := by
        have hcast : ((k₂ - (k₁ + 1) : ℕ) : ℝ) = (k₂ : ℝ) - ((k₁ : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have : u₂ - u₁ = ((k₂ : ℝ) - ((k₁ : ℝ) + 1)) + θ₂ + (1 - θ₁) := by
          simp only [θ₁, θ₂]; ring
        linarith
      have hθ₂_pow : θ₂ ^ 4 ≤ (u₂ - u₁) ^ 2 :=
        (pow_le_one₀ hθ₂0 hθ₂1.le).trans (one_le_pow₀ hu_ge1)
      have hθ₁_pow : (1 - θ₁) ^ 4 ≤ (u₂ - u₁) ^ 2 :=
        (pow_le_one₀ (by linarith) (by linarith)).trans (one_le_pow₀ hu_ge1)
      have hmid_sq : (((k₂ - (k₁ + 1) : ℕ) : ℝ) * δ) ^ 2 ≤ ((u₂ - u₁) * δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hmid_le hδ.le) 2
      have hcombo := integral_pow_four_three_combo hdiff hint_lhs (hpair_int k₂ (k₂ + 1))
        (hpair_int (k₁ + 1) k₂) (hpair_int k₁ (k₁ + 1)) hstep1 hstep2 hstep3
      calc ∫ ω, (chainInterp d n μ C_g h (testFnEval c) b.1 ω -
              chainInterp d n μ C_g h (testFnEval c) a.1 ω) ^ 4 ∂chainP d n
          ≤ 27 * (θ₂ ^ 4 * (K₀ * δ ^ 2) + K₀ * (((k₂ - (k₁ + 1) : ℕ) : ℝ) * δ) ^ 2 +
              (1 - θ₁) ^ 4 * (K₀ * δ ^ 2)) := hcombo
        _ ≤ 27 * ((u₂ - u₁) ^ 2 * (K₀ * δ ^ 2) + K₀ * ((u₂ - u₁) * δ) ^ 2 +
              (u₂ - u₁) ^ 2 * (K₀ * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right hθ₂_pow (by positivity))
              (mul_le_mul_of_nonneg_left hmid_sq hK₀))
              (mul_le_mul_of_nonneg_right hθ₁_pow (by positivity))) (by norm_num)
        _ = 81 * K₀ * ((u₂ - u₁) * δ) ^ 2 := by ring
        _ = 81 * K₀ * (b.1 - a.1) ^ 2 := by rw [hba_eq]

end UniformFourthMoments

/-! ### 3. Elementary Kolmogorov Continuity Modulus Bound -/

section KolmogorovModulus

private noncomputable def dyadPt {B : ℝ} (hB : 0 < B) (m j : ℕ) (hj : j ≤ 2 ^ m) :
    Set.Icc (0 : ℝ) B :=
  ⟨B * (j : ℝ) / (2 : ℝ) ^ m, by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hjr : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_left hjr hB.le⟩

private lemma dyadPt_double {B : ℝ} (hB : 0 < B) (m j : ℕ) (hj : j ≤ 2 ^ m)
    (h2j : 2 * j ≤ 2 ^ (m + 1)) :
    dyadPt hB (m + 1) (2 * j) h2j = dyadPt hB m j hj := by
  ext
  simp only [dyadPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

private lemma dyadPt_sub_next {B : ℝ} (hB : 0 < B) (m j : ℕ) (hj : j < 2 ^ m) :
    (dyadPt hB m (j + 1) hj).1 - (dyadPt hB m j hj.le).1 = B / (2 : ℝ) ^ m := by
  simp only [dyadPt, Nat.cast_add, Nat.cast_one]
  ring

private lemma geom_sum_nine_tenths_le (r : ℕ) :
    ∑ i ∈ Finset.range r, (9 / 10 : ℝ) ^ (i + 1) ≤ 9 := by
  have h1 : ∑ i ∈ Finset.range r, (9 / 10 : ℝ) ^ (i + 1) =
      (9 / 10 : ℝ) * ∑ i ∈ Finset.range r, (9 / 10 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
  have hpow : 0 ≤ (9 / 10 : ℝ) ^ r := by positivity
  have hsimp : (9 / 10 : ℝ) * (((9 / 10 : ℝ) ^ r - 1) / (9 / 10 - 1)) =
      9 * (1 - (9 / 10 : ℝ) ^ r) := by ring
  linarith

private lemma dyadic_chaining {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (m₀ : ℕ)
    (γ : C(Set.Icc (0 : ℝ) B, ℝ))
    (hgood : ∀ r : ℕ, ∀ j : ℕ, (hj : j < 2 ^ (m₀ + r)) →
      |γ (dyadPt hB (m₀ + r) (j + 1) hj) - γ (dyadPt hB (m₀ + r) j hj.le)| ≤
        (η / 22) * (9 / 10 : ℝ) ^ r) :
    ∀ r : ℕ, ∀ j₀ : ℕ, (hj₀ : j₀ < 2 ^ m₀) → ∀ k : ℕ, (hk : k < 2 ^ r) →
      (hidx : j₀ * 2 ^ r + k ≤ 2 ^ (m₀ + r)) →
      |γ (dyadPt hB (m₀ + r) (j₀ * 2 ^ r + k) hidx) - γ (dyadPt hB m₀ j₀ hj₀.le)| ≤
        ∑ i ∈ Finset.range r, (η / 22) * (9 / 10 : ℝ) ^ (i + 1) := by
  intro r
  induction r with
  | zero =>
    intro j₀ hj₀ k hk hidx
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    have heq : dyadPt hB (m₀ + 0) (j₀ * 2 ^ 0 + 0) hidx = dyadPt hB m₀ j₀ hj₀.le := by
      ext; simp [dyadPt]
    rw [heq, sub_self, abs_zero]
    simp
  | succ r ih =>
    intro j₀ hj₀ k hk hidx
    set q := k / 2
    have hq_lt : q < 2 ^ r := by
      rw [Nat.div_lt_iff_lt_mul two_pos]
      simpa [pow_succ] using hk
    have hp_lt : j₀ * 2 ^ r + q < 2 ^ (m₀ + r) := by
      have h1 : j₀ * 2 ^ r + 2 ^ r ≤ 2 ^ m₀ * 2 ^ r := by
        have := Nat.mul_le_mul_right (2 ^ r) (Nat.succ_le_of_lt hj₀)
        simpa [Nat.succ_mul] using this
      rw [pow_add]
      omega
    have hih := ih j₀ hj₀ q hq_lt hp_lt.le
    have hj0_mul : j₀ * 2 ^ (r + 1) = 2 * (j₀ * 2 ^ r) := by rw [pow_succ]; ring
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hqm : q = m := by omega
      have h2eq : j₀ * 2 ^ (r + 1) + k = 2 * (j₀ * 2 ^ r + q) := by omega
      have hpt : dyadPt hB (m₀ + (r + 1)) (j₀ * 2 ^ (r + 1) + k) hidx =
          dyadPt hB (m₀ + r) (j₀ * 2 ^ r + q) hp_lt.le := by
        have h2le : 2 * (j₀ * 2 ^ r + q) ≤ 2 ^ (m₀ + r + 1) := by omega
        have h1 := dyadPt_double hB (m₀ + r) (j₀ * 2 ^ r + q) hp_lt.le h2le
        refine Eq.trans ?_ h1
        ext; simp only [dyadPt, h2eq]; ring
      rw [hpt, Finset.sum_range_succ]
      exact hih.trans (le_add_of_nonneg_right (by positivity))
    · have hqm : q = m := by omega
      have h2eq : j₀ * 2 ^ (r + 1) + k = 2 * (j₀ * 2 ^ r + q) + 1 := by omega
      have h2lt : 2 * (j₀ * 2 ^ r + q) < 2 ^ (m₀ + (r + 1)) := by
        rw [← add_assoc, pow_succ]; omega
      have hstep := hgood (r + 1) (2 * (j₀ * 2 ^ r + q)) h2lt
      have hpt1 : dyadPt hB (m₀ + (r + 1)) (j₀ * 2 ^ (r + 1) + k) hidx =
          dyadPt hB (m₀ + (r + 1)) (2 * (j₀ * 2 ^ r + q) + 1) h2lt := by
        ext; simp only [dyadPt, h2eq]
      have hpt0 : dyadPt hB (m₀ + (r + 1)) (2 * (j₀ * 2 ^ r + q)) h2lt.le =
          dyadPt hB (m₀ + r) (j₀ * 2 ^ r + q) hp_lt.le := by
        have h2le : 2 * (j₀ * 2 ^ r + q) ≤ 2 ^ (m₀ + r + 1) := by omega
        have h1 := dyadPt_double hB (m₀ + r) (j₀ * 2 ^ r + q) hp_lt.le h2le
        refine Eq.trans ?_ h1
        ext; simp only [dyadPt]; ring
      rw [hpt1, Finset.sum_range_succ]
      calc |γ (dyadPt hB (m₀ + (r + 1)) (2 * (j₀ * 2 ^ r + q) + 1) h2lt) -
              γ (dyadPt hB m₀ j₀ hj₀.le)|
          ≤ |γ (dyadPt hB (m₀ + (r + 1)) (2 * (j₀ * 2 ^ r + q) + 1) h2lt) -
              γ (dyadPt hB (m₀ + (r + 1)) (2 * (j₀ * 2 ^ r + q)) h2lt.le)| +
            |γ (dyadPt hB (m₀ + (r + 1)) (2 * (j₀ * 2 ^ r + q)) h2lt.le) -
              γ (dyadPt hB m₀ j₀ hj₀.le)| := abs_sub_le _ _ _
        _ ≤ (η / 22) * (9 / 10 : ℝ) ^ (r + 1) +
              ∑ i ∈ Finset.range r, (η / 22) * (9 / 10 : ℝ) ^ (i + 1) := by
            refine add_le_add hstep ?_; rwa [hpt0]
        _ = (∑ i ∈ Finset.range r, (η / 22) * (9 / 10 : ℝ) ^ (i + 1)) +
              (η / 22) * (9 / 10 : ℝ) ^ (r + 1) := add_comm _ _

private lemma good_interval_oscillation {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (m₀ : ℕ)
    (γ : C(Set.Icc (0 : ℝ) B, ℝ))
    (hgood : ∀ r : ℕ, ∀ j : ℕ, (hj : j < 2 ^ (m₀ + r)) →
      |γ (dyadPt hB (m₀ + r) (j + 1) hj) - γ (dyadPt hB (m₀ + r) j hj.le)| ≤
        (η / 22) * (9 / 10 : ℝ) ^ r)
    (j₀ : ℕ) (hj₀ : j₀ < 2 ^ m₀) (t : Set.Icc (0 : ℝ) B)
    (ht1 : (dyadPt hB m₀ j₀ hj₀.le).1 ≤ t.1)
    (ht2 : t.1 ≤ (dyadPt hB m₀ (j₀ + 1) hj₀).1) :
    |γ t - γ (dyadPt hB m₀ j₀ hj₀.le)| ≤ (10 / 22) * η := by
  rcases eq_or_lt_of_le ht2 with heq | hlt
  · have ht_eq : t = dyadPt hB m₀ (j₀ + 1) hj₀ := Subtype.ext heq
    rw [ht_eq]
    have h0 := hgood 0 j₀ (by simpa using hj₀)
    have hpt1 : dyadPt hB (m₀ + 0) (j₀ + 1) (by simpa using hj₀) = dyadPt hB m₀ (j₀ + 1) hj₀ := by
      ext; simp [dyadPt]
    have hpt0 : dyadPt hB (m₀ + 0) j₀ (by simpa using hj₀.le) = dyadPt hB m₀ j₀ hj₀.le := by
      ext; simp [dyadPt]
    rw [hpt1, hpt0] at h0
    simp only [pow_zero, mul_one] at h0
    linarith
  · -- Approximate `t` from below by dyadic points at scale `m₀ + r`.
    let k : ℕ → ℕ := fun r ↦
      Nat.floor ((t.1 - (dyadPt hB m₀ j₀ hj₀.le).1) * (2 : ℝ) ^ (m₀ + r) / B)
    have hk_lt : ∀ r : ℕ, k r < 2 ^ r := fun r ↦ by
      have hdiff_nn : 0 ≤ t.1 - (dyadPt hB m₀ j₀ hj₀.le).1 := sub_nonneg.mpr ht1
      have harg_nn : 0 ≤ (t.1 - (dyadPt hB m₀ j₀ hj₀.le).1) * (2 : ℝ) ^ (m₀ + r) / B := by
        positivity
      rw [Nat.floor_lt harg_nn]
      have hgap : t.1 - (dyadPt hB m₀ j₀ hj₀.le).1 < B / (2 : ℝ) ^ m₀ := by
        linarith [dyadPt_sub_next hB m₀ j₀ hj₀]
      rw [div_lt_iff₀ hB]
      calc (t.1 - (dyadPt hB m₀ j₀ hj₀.le).1) * (2 : ℝ) ^ (m₀ + r)
          < (B / (2 : ℝ) ^ m₀) * (2 : ℝ) ^ (m₀ + r) :=
            mul_lt_mul_of_pos_right hgap (by positivity)
        _ = ((2 ^ r : ℕ) : ℝ) * B := by
            rw [pow_add]; push_cast; field_simp
    have hidx : ∀ r : ℕ, j₀ * 2 ^ r + k r ≤ 2 ^ (m₀ + r) := fun r ↦ by
      have h1 : j₀ * 2 ^ r + 2 ^ r ≤ 2 ^ m₀ * 2 ^ r := by
        have := Nat.mul_le_mul_right (2 ^ r) (Nat.succ_le_of_lt hj₀)
        simpa [Nat.succ_mul] using this
      rw [pow_add]
      have := hk_lt r
      omega
    let u : ℕ → Set.Icc (0 : ℝ) B := fun r ↦ dyadPt hB (m₀ + r) (j₀ * 2 ^ r + k r) (hidx r)
    have hu_tend : Tendsto u atTop (𝓝 t) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (div_pos hε hB) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨R, fun r hr ↦ ?_⟩
      rw [Real.dist_eq]
      have hu_eq : (u r).1 = (dyadPt hB m₀ j₀ hj₀.le).1 +
          B * (k r : ℝ) / (2 : ℝ) ^ (m₀ + r) := by
        simp only [u, dyadPt, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
        field_simp
      have harg_nn : 0 ≤ (t.1 - (dyadPt hB m₀ j₀ hj₀.le).1) * (2 : ℝ) ^ (m₀ + r) / B := by
        have := sub_nonneg.mpr ht1; positivity
      have hfl_le : (k r : ℝ) ≤ (t.1 - (dyadPt hB m₀ j₀ hj₀.le).1) * (2 : ℝ) ^ (m₀ + r) / B :=
        Nat.floor_le harg_nn
      have hlt_fl : (t.1 - (dyadPt hB m₀ j₀ hj₀.le).1) * (2 : ℝ) ^ (m₀ + r) / B <
          (k r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlow : (u r).1 ≤ t.1 := by
        rw [hu_eq]
        have hmul : B * (k r : ℝ) / (2 : ℝ) ^ (m₀ + r) ≤ t.1 - (dyadPt hB m₀ j₀ hj₀.le).1 := by
          rw [div_le_iff₀ (by positivity)]
          have := (le_div_iff₀ hB).mp hfl_le
          linarith
        linarith
      have hhi : t.1 - (u r).1 < B / (2 : ℝ) ^ (m₀ + r) := by
        rw [hu_eq]
        have hmul : t.1 - (dyadPt hB m₀ j₀ hj₀.le).1 <
            B * ((k r : ℝ) + 1) / (2 : ℝ) ^ (m₀ + r) := by
          rw [lt_div_iff₀ (by positivity)]
          have := (div_lt_iff₀ hB).mp hlt_fl
          linarith
        have hrew : B * ((k r : ℝ) + 1) / (2 : ℝ) ^ (m₀ + r) =
            B * (k r : ℝ) / (2 : ℝ) ^ (m₀ + r) + B / (2 : ℝ) ^ (m₀ + r) := by ring
        linarith
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlow)]
      have hpow_le : (1 / 2 : ℝ) ^ (m₀ + r) ≤ (1 / 2 : ℝ) ^ R :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hdiv_eq : B / (2 : ℝ) ^ (m₀ + r) = B * (1 / 2 : ℝ) ^ (m₀ + r) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      rw [hdiv_eq] at hhi
      have hBε : B * (1 / 2 : ℝ) ^ R < ε := by
        have := (lt_div_iff₀' hB).mp hR
        linarith
      exact hhi.trans_le ((mul_le_mul_of_nonneg_left hpow_le hB.le).trans hBε.le)
    have hval_tend : Tendsto (fun r ↦ |γ (u r) - γ (dyadPt hB m₀ j₀ hj₀.le)|) atTop
        (𝓝 |γ t - γ (dyadPt hB m₀ j₀ hj₀.le)|) :=
      ((γ.continuous.tendsto t).comp hu_tend |>.sub tendsto_const_nhds).abs
    refine le_of_tendsto hval_tend (Eventually.of_forall fun r ↦ ?_)
    have hch := dyadic_chaining hB hη m₀ γ hgood r j₀ hj₀ (k r) (hk_lt r) (hidx r)
    have hsum_le : ∑ i ∈ Finset.range r, (η / 22) * (9 / 10 : ℝ) ^ (i + 1) ≤ (10 / 22) * η := by
      rw [← Finset.mul_sum]
      have hg := geom_sum_nine_tenths_le r
      nlinarith
    exact hch.trans hsum_le

/-- Elementary rational-arithmetic Kolmogorov continuity-modulus bound on `C([0, B], ℝ)`:
if a probability measure `Q` on `C([0, B], ℝ)` has fourth-moment increment bound
`E_Q[(γ t - γ s)^4] ≤ K * (t - s)^2`, then the probability of having modulus of continuity
exceeding `η` at scale `δ` is at most `ε`, with `δ` depending only on `(B, K, η, ε)`. -/
theorem kolmogorov_continuity_modulus_bound {B K η ε : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q : Measure C(Set.Icc (0 : ℝ) B, ℝ)) [IsProbabilityMeasure Q],
      (∀ s t : Set.Icc (0 : ℝ) B,
        Integrable (fun γ : C(Set.Icc (0 : ℝ) B, ℝ) ↦ (γ t - γ s) ^ 4) Q) →
      (∀ s t : Set.Icc (0 : ℝ) B,
        ∫ γ, (γ t - γ s) ^ 4 ∂Q ≤ K * (t.1 - s.1) ^ 2) →
      Q {γ | ∃ s t : Set.Icc (0 : ℝ) B, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤
        ENNReal.ofReal ε := by
  set C₀ : ℝ := K * B ^ 2 * 22 ^ 4 / η ^ 4
  have hC₀ : 0 ≤ C₀ := by positivity
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, 5 * C₀ * (1 / 2 : ℝ) ^ m₀ ≤ ε := by
    by_cases hC0 : C₀ = 0
    · exact ⟨0, by simp [hC0, hε.le]⟩
    · have hCpos : 0 < 5 * C₀ := by
        have : 0 < C₀ := lt_of_le_of_ne hC₀ (Ne.symm hC0); positivity
      obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hε hCpos)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨m₀, ?_⟩
      have := (lt_div_iff₀' hCpos).mp hm₀
      linarith
  refine ⟨B / (2 : ℝ) ^ m₀, by positivity, fun Q _ hint hmom ↦ ?_⟩
  let Bad : (r : ℕ) → Fin (2 ^ (m₀ + r)) → Set C(Set.Icc (0 : ℝ) B, ℝ) := fun r j ↦
    {γ | (η / 22) * (9 / 10 : ℝ) ^ r <
      |γ (dyadPt hB (m₀ + r) (j.1 + 1) j.2) - γ (dyadPt hB (m₀ + r) j.1 j.2.le)|}
  have hsub : {γ : C(Set.Icc (0 : ℝ) B, ℝ) |
      ∃ s t : Set.Icc (0 : ℝ) B, dist s t < B / (2 : ℝ) ^ m₀ ∧ η ≤ dist (γ s) (γ t)} ⊆
      ⋃ (r : ℕ) (j : Fin (2 ^ (m₀ + r))), Bad r j := by
    intro γ ⟨s, t, hst, hγst⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Bad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hgood : ∀ r : ℕ, ∀ j : ℕ, (hj : j < 2 ^ (m₀ + r)) →
        |γ (dyadPt hB (m₀ + r) (j + 1) hj) - γ (dyadPt hB (m₀ + r) j hj.le)| ≤
          (η / 22) * (9 / 10 : ℝ) ^ r := fun r j hj ↦ hnot r ⟨j, hj⟩
    have hcell : ∀ x : Set.Icc (0 : ℝ) B, ∃ j : ℕ, ∃ hj : j < 2 ^ m₀,
        (dyadPt hB m₀ j hj.le).1 ≤ x.1 ∧ x.1 ≤ (dyadPt hB m₀ (j + 1) hj).1 := fun x ↦ by
      set idx := min (Nat.floor (x.1 * (2 : ℝ) ^ m₀ / B)) (2 ^ m₀ - 1)
      have hpos : 0 < 2 ^ m₀ := by positivity
      have hidx_lt : idx < 2 ^ m₀ := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hpos one_pos)
      refine ⟨idx, hidx_lt, ?_, ?_⟩
      · simp only [dyadPt]
        rw [div_le_iff₀ (by positivity)]
        have hle1 : (idx : ℝ) ≤ (Nat.floor (x.1 * (2 : ℝ) ^ m₀ / B) : ℝ) :=
          Nat.cast_le.mpr (min_le_left _ _)
        have hfl : (Nat.floor (x.1 * (2 : ℝ) ^ m₀ / B) : ℝ) ≤ x.1 * (2 : ℝ) ^ m₀ / B :=
          Nat.floor_le (by have := x.2.1; positivity)
        have := (le_div_iff₀ hB).mp (hle1.trans hfl)
        linarith
      · simp only [dyadPt]
        by_cases hmin : Nat.floor (x.1 * (2 : ℝ) ^ m₀ / B) ≤ 2 ^ m₀ - 1
        · have hidx_eq : idx = Nat.floor (x.1 * (2 : ℝ) ^ m₀ / B) := min_eq_left hmin
          rw [hidx_eq, le_div_iff₀ (by positivity)]
          have hlt := Nat.lt_floor_add_one (x.1 * (2 : ℝ) ^ m₀ / B)
          have := (div_lt_iff₀ hB).mp hlt
          push_cast; linarith
        · push Not at hmin
          have hidx_eq : idx = 2 ^ m₀ - 1 := min_eq_right (le_of_lt hmin)
          have hsucc : idx + 1 = 2 ^ m₀ := by omega
          rw [hsucc]
          push_cast
          rw [mul_div_cancel_right₀ _ (by positivity)]
          exact x.2.2
    obtain ⟨j_s, hjs, hs1, hs2⟩ := hcell s
    obtain ⟨j_t, hjt, ht1, ht2⟩ := hcell t
    have hosc_s := good_interval_oscillation hB hη m₀ γ hgood j_s hjs s hs1 hs2
    have hosc_t := good_interval_oscillation hB hη m₀ γ hgood j_t hjt t ht1 ht2
    have hdist_st : |s.1 - t.1| < B / (2 : ℝ) ^ m₀ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hst
    have hgap_nat : j_s ≤ j_t + 1 ∧ j_t ≤ j_s + 1 := by
      constructor
      · by_contra hgt; push Not at hgt
        have hle1 : (dyadPt hB m₀ (j_t + 1) hjt).1 ≤ (dyadPt hB m₀ j_s hjs.le).1 := by
          simp only [dyadPt]
          have : ((j_t + 1 : ℕ) : ℝ) + 1 ≤ (j_s : ℝ) := by exact_mod_cast hgt
          have h1 : B * ((j_t + 1 : ℕ) : ℝ) ≤ B * (j_s : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) hB.le
          exact div_le_div_of_nonneg_right h1 (by positivity)
        have hstep : B / (2 : ℝ) ^ m₀ ≤ (dyadPt hB m₀ j_s hjs.le).1 -
            (dyadPt hB m₀ (j_t + 1) hjt).1 := by
          simp only [dyadPt]
          have h2 : ((j_t + 1 : ℕ) : ℝ) + 1 ≤ (j_s : ℝ) := by exact_mod_cast hgt
          rw [← sub_div, ← mul_sub]
          exact div_le_div_of_nonneg_right
            (by nlinarith) (by positivity)
        have hdiff : B / (2 : ℝ) ^ m₀ ≤ s.1 - t.1 := by linarith
        linarith [le_abs_self (s.1 - t.1)]
      · by_contra hgt; push Not at hgt
        have hstep : B / (2 : ℝ) ^ m₀ ≤ (dyadPt hB m₀ j_t hjt.le).1 -
            (dyadPt hB m₀ (j_s + 1) hjs).1 := by
          simp only [dyadPt]
          have h2 : ((j_s + 1 : ℕ) : ℝ) + 1 ≤ (j_t : ℝ) := by exact_mod_cast hgt
          rw [← sub_div, ← mul_sub]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have hdiff : B / (2 : ℝ) ^ m₀ ≤ t.1 - s.1 := by linarith
        linarith [neg_le_abs (s.1 - t.1)]
    have hγ_lt : |γ s - γ t| < η := by
      rcases lt_trichotomy j_s j_t with hlt | rfl | hgt
      · have hjt_eq : j_t = j_s + 1 := by omega
        have hstep := hgood 0 j_s (by simpa using hjs)
        have hpt1 : dyadPt hB (m₀ + 0) (j_s + 1) (by simpa using hjs) =
            dyadPt hB m₀ j_t hjt.le := by ext; simp [dyadPt, hjt_eq]
        have hpt0 : dyadPt hB (m₀ + 0) j_s (by simpa using hjs.le) =
            dyadPt hB m₀ j_s hjs.le := by ext; simp [dyadPt]
        rw [hpt1, hpt0] at hstep
        simp only [pow_zero, mul_one] at hstep
        have htri : |γ s - γ t| ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
            |γ (dyadPt hB m₀ j_t hjt.le) - γ (dyadPt hB m₀ j_s hjs.le)| +
            |γ t - γ (dyadPt hB m₀ j_t hjt.le)| := by
          calc |γ s - γ t|
              ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
                |γ (dyadPt hB m₀ j_s hjs.le) - γ t| := abs_sub_le _ _ _
            _ ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
                (|γ (dyadPt hB m₀ j_s hjs.le) - γ (dyadPt hB m₀ j_t hjt.le)| +
                  |γ (dyadPt hB m₀ j_t hjt.le) - γ t|) :=
                add_le_add le_rfl (abs_sub_le _ _ _)
            _ = _ := by
                rw [abs_sub_comm (γ (dyadPt hB m₀ j_s hjs.le)) (γ (dyadPt hB m₀ j_t hjt.le)),
                  abs_sub_comm (γ (dyadPt hB m₀ j_t hjt.le)) (γ t)]
                ring
        linarith
      · have htri : |γ s - γ t| ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
            |γ t - γ (dyadPt hB m₀ j_s hjs.le)| := by
          rw [abs_sub_comm (γ t)]
          exact abs_sub_le _ _ _
        linarith
      · have hjs_eq : j_s = j_t + 1 := by omega
        have hstep := hgood 0 j_t (by simpa using hjt)
        have hpt1 : dyadPt hB (m₀ + 0) (j_t + 1) (by simpa using hjt) =
            dyadPt hB m₀ j_s hjs.le := by ext; simp [dyadPt, hjs_eq]
        have hpt0 : dyadPt hB (m₀ + 0) j_t (by simpa using hjt.le) =
            dyadPt hB m₀ j_t hjt.le := by ext; simp [dyadPt]
        rw [hpt1, hpt0] at hstep
        simp only [pow_zero, mul_one] at hstep
        have htri : |γ s - γ t| ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
            |γ (dyadPt hB m₀ j_s hjs.le) - γ (dyadPt hB m₀ j_t hjt.le)| +
            |γ t - γ (dyadPt hB m₀ j_t hjt.le)| := by
          calc |γ s - γ t|
              ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
                |γ (dyadPt hB m₀ j_s hjs.le) - γ t| := abs_sub_le _ _ _
            _ ≤ |γ s - γ (dyadPt hB m₀ j_s hjs.le)| +
                (|γ (dyadPt hB m₀ j_s hjs.le) - γ (dyadPt hB m₀ j_t hjt.le)| +
                  |γ (dyadPt hB m₀ j_t hjt.le) - γ t|) :=
                add_le_add le_rfl (abs_sub_le _ _ _)
            _ = _ := by
                rw [abs_sub_comm (γ (dyadPt hB m₀ j_t hjt.le)) (γ t)]
                ring
        linarith
    rw [Real.dist_eq] at hγst
    linarith
  -- Bound each dyadic bad event by Markov's inequality.
  have hbad_le : ∀ (r : ℕ) (j : Fin (2 ^ (m₀ + r))),
      Q (Bad r j) ≤ ENNReal.ofReal (C₀ * (1 / 4 : ℝ) ^ (m₀ + r) / ((9 / 10 : ℝ) ^ r) ^ 4) := by
    intro r j
    set a := (η / 22) * (9 / 10 : ℝ) ^ r
    have ha : 0 < a := by positivity
    set s₁ := dyadPt hB (m₀ + r) j.1 j.2.le
    set s₂ := dyadPt hB (m₀ + r) (j.1 + 1) j.2
    have hsub_ge : Bad r j ⊆ {γ | a ^ 4 ≤ (γ s₂ - γ s₁) ^ 4} := fun γ hγ ↦ by
      have hlt : a < |γ s₂ - γ s₁| := hγ
      have hpow : a ^ 4 ≤ |γ s₂ - γ s₁| ^ 4 := pow_le_pow_left₀ ha.le hlt.le 4
      rwa [show |γ s₂ - γ s₁| ^ 4 = (γ s₂ - γ s₁) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at hpow
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all Q fun γ ↦ by positivity : 0 ≤ᵐ[Q] fun γ ↦ (γ s₂ - γ s₁) ^ 4)
      (hint s₁ s₂) (a ^ 4)
    have hreal : Q.real {γ | a ^ 4 ≤ (γ s₂ - γ s₁) ^ 4} ≤
        C₀ * (1 / 4 : ℝ) ^ (m₀ + r) / ((9 / 10 : ℝ) ^ r) ^ 4 := by
      have h1 : Q.real {γ | a ^ 4 ≤ (γ s₂ - γ s₁) ^ 4} ≤
          (∫ γ, (γ s₂ - γ s₁) ^ 4 ∂Q) / a ^ 4 :=
        (le_div_iff₀' (by positivity)).mpr hmarkov
      have h2 := hmom s₁ s₂
      rw [dyadPt_sub_next hB (m₀ + r) j.1 j.2] at h2
      have h3 : (∫ γ, (γ s₂ - γ s₁) ^ 4 ∂Q) / a ^ 4 ≤
          K * (B / (2 : ℝ) ^ (m₀ + r)) ^ 2 / a ^ 4 :=
        div_le_div_of_nonneg_right h2 (by positivity)
      refine (h1.trans h3).trans_eq ?_
      simp only [C₀, a]
      have h4pow : ((2 : ℝ) ^ (m₀ + r)) ^ 2 = (4 : ℝ) ^ (m₀ + r) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, h4pow, one_div, inv_pow, mul_pow]
      field_simp [hη.ne']
    have hQeq : Q {γ | a ^ 4 ≤ (γ s₂ - γ s₁) ^ 4} =
        ENNReal.ofReal (Q.real {γ | a ^ 4 ≤ (γ s₂ - γ s₁) ^ 4}) :=
      (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
    exact (measure_mono hsub_ge).trans (hQeq.le.trans (ENNReal.ofReal_le_ofReal hreal))
  -- Union bound over `r : ℕ` and `j : Fin (2 ^ (m₀ + r))`.
  calc Q {γ | ∃ s t : Set.Icc (0 : ℝ) B, dist s t < B / (2 : ℝ) ^ m₀ ∧ η ≤ dist (γ s) (γ t)}
      ≤ Q (⋃ (r : ℕ) (j : Fin (2 ^ (m₀ + r))), Bad r j) := measure_mono hsub
    _ ≤ ∑' r : ℕ, Q (⋃ j : Fin (2 ^ (m₀ + r)), Bad r j) := measure_iUnion_le _
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (C₀ * (1 / 2 : ℝ) ^ m₀ * (4 / 5 : ℝ) ^ r) := by
        refine tsum_le_tsum fun r ↦ ?_
        calc Q (⋃ j : Fin (2 ^ (m₀ + r)), Bad r j)
            ≤ ∑ j : Fin (2 ^ (m₀ + r)), Q (Bad r j) := measure_iUnion_fintype_le Q _
          _ ≤ ∑ _j : Fin (2 ^ (m₀ + r)),
                ENNReal.ofReal (C₀ * (1 / 4 : ℝ) ^ (m₀ + r) / ((9 / 10 : ℝ) ^ r) ^ 4) :=
              Finset.sum_le_sum fun j _ ↦ hbad_le r j
          _ = ENNReal.ofReal ((2 ^ (m₀ + r) : ℕ) *
                (C₀ * (1 / 4 : ℝ) ^ (m₀ + r) / ((9 / 10 : ℝ) ^ r) ^ 4)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (C₀ * (1 / 2 : ℝ) ^ m₀ * (4 / 5 : ℝ) ^ r) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hrew : ((2 ^ (m₀ + r) : ℕ) : ℝ) *
                  (C₀ * (1 / 4 : ℝ) ^ (m₀ + r) / ((9 / 10 : ℝ) ^ r) ^ 4) =
                  C₀ * (1 / 2 : ℝ) ^ m₀ * (5000 / 6561 : ℝ) ^ r := by
                push_cast
                have h24 : (2 : ℝ) ^ (m₀ + r) * (1 / 4 : ℝ) ^ (m₀ + r) =
                    (1 / 2 : ℝ) ^ (m₀ + r) := by
                  rw [← mul_pow]; norm_num
                have h94 : ((9 / 10 : ℝ) ^ r) ^ 4 = (6561 / 10000 : ℝ) ^ r := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                have hdiv : (1 / 2 : ℝ) ^ r / (6561 / 10000 : ℝ) ^ r =
                    (5000 / 6561 : ℝ) ^ r := by
                  rw [← div_pow]; norm_num
                calc (2 : ℝ) ^ (m₀ + r) * (C₀ * (1 / 4 : ℝ) ^ (m₀ + r) /
                      ((9 / 10 : ℝ) ^ r) ^ 4)
                    = C₀ * ((2 : ℝ) ^ (m₀ + r) * (1 / 4 : ℝ) ^ (m₀ + r)) /
                        ((9 / 10 : ℝ) ^ r) ^ 4 := by ring
                  _ = C₀ * (1 / 2 : ℝ) ^ (m₀ + r) / (6561 / 10000 : ℝ) ^ r := by rw [h24, h94]
                  _ = C₀ * (1 / 2 : ℝ) ^ m₀ * ((1 / 2 : ℝ) ^ r / (6561 / 10000 : ℝ) ^ r) := by
                      rw [pow_add]; ring
                  _ = C₀ * (1 / 2 : ℝ) ^ m₀ * (5000 / 6561 : ℝ) ^ r := by rw [hdiv]
              rw [hrew]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by norm_num) r) (by positivity)
    _ = ENNReal.ofReal (C₀ * (1 / 2 : ℝ) ^ m₀) * ∑' r : ℕ, (ENNReal.ofReal (4 / 5 : ℝ)) ^ r := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun r ↦ ?_
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (5 * C₀ * (1 / 2 : ℝ) ^ m₀) := by
        rw [ENNReal.tsum_geometric]
        have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal (4 / 5 : ℝ) = ENNReal.ofReal (1 / 5 : ℝ) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
        rw [h1sub, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        have hinv : ((1 / 5 : ℝ)⁻¹) = (5 : ℝ) := by norm_num
        rw [hinv, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hm₀

end KolmogorovModulus

/-! ### 4. Tightness of Path-Slice Laws and Uniform Compact Containment -/

section TightnessAndContainment

/-- Tightness of the sequence of path-slice laws `(chainP d n).map (chainPathSlice ... c T)` on
`C([0, T + 1], ℝ)`. -/
theorem isTightMeasureSet_chainPathSlice {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (T : ℕ) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (chainP d n).map (chainPathSlice d n μ C_g h (testFnEval c) T)) := by
  let S : Set (Measure C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ)) :=
    Set.range fun n : ℕ ↦ (chainP d n).map (chainPathSlice d n μ C_g h (testFnEval c) T)
  obtain ⟨Bm, hBm, hmarg4⟩ := exists_uniform_chainInterp_pow_four_bound μ hsum htrunc c T
  obtain ⟨Ki, hKi, hinc4⟩ := exists_uniform_chainInterp_sub_four_bound μ hsum htrunc c T
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus (D := Set.univ) dense_univ
    ?_ ?_
  · -- Tightness of 1D marginals at every `t ∈ [0, T + 1]`.
    intro t _
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      set R : ℝ := max 1 (Bm / ε.toReal + 1)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hBR : Bm / R ^ 4 ≤ ε.toReal := by
        have hR_ge : Bm / ε.toReal < R := by linarith [le_max_right (1 : ℝ) (Bm / ε.toReal + 1)]
        have hR4 : R ≤ R ^ 4 := by
          have h2 : R ≤ R ^ 2 := by nlinarith
          have h3 : R ^ 2 ≤ R ^ 4 := by nlinarith
          exact h2.trans h3
        have h1 : Bm / R ^ 4 ≤ Bm / R :=
          div_le_div_of_nonneg_left hBm hR_pos hR4
        have h2 : Bm / R ≤ ε.toReal := by
          rw [div_le_iff₀ hR_pos]
          have := (div_lt_iff₀ hε_pos).mp hR_ge
          linarith
        exact h1.trans h2
      refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have hm_slice := measurable_chainPathSlice d n μ C_g h (testFnEval c) T
      have hm_eval : Measurable (fun γ : C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ) ↦ γ t) :=
        ContinuousMap.measurable_eval t
      dsimp only
      rw [Measure.map_map hm_eval hm_slice,
        Measure.map_apply (hm_eval.comp hm_slice) isClosed_Icc.measurableSet.compl]
      have hsub : (fun ω ↦ chainPathSlice d n μ C_g h (testFnEval c) T ω t) ⁻¹'
          (Set.Icc (-R) R)ᶜ ⊆
          {ω | R ^ 4 ≤ (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4} := by
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le,
          chainPathSlice_apply] at hω
        have habs : R < |chainInterp d n μ C_g h (testFnEval c) t.1 ω| := by
          rcases hω with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hpow := pow_le_pow_left₀ hR_pos.le habs.le 4
        rwa [show |chainInterp d n μ C_g h (testFnEval c) t.1 ω| ^ 4 =
          (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at hpow
      obtain ⟨Bi, _, hbi⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) t.1
      have hint : Integrable (fun ω ↦ (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4)
          (chainP d n) :=
        Integrable.of_bound
          ((measurable_chainInterp d n μ C_g h (testFnEval c) t.1).pow_const 4).aestronglyMeasurable
          (Bi ^ 4) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbi ω) 4)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all (chainP d n) fun ω ↦ by positivity) hint (R ^ 4)
      have hreal : (chainP d n).real
          {ω | R ^ 4 ≤ (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4} ≤ ε.toReal :=
        ((le_div_iff₀' (by positivity)).mpr hmarkov).trans
          ((div_le_div_of_nonneg_right (hmarg4 n t) (by positivity)).trans hBR)
      calc (chainP d n) ((fun ω ↦ chainPathSlice d n μ C_g h (testFnEval c) T ω t) ⁻¹'
              (Set.Icc (-R) R)ᶜ)
          ≤ (chainP d n) {ω | R ^ 4 ≤ (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4} :=
            measure_mono hsub
        _ = ENNReal.ofReal ((chainP d n).real
              {ω | R ^ 4 ≤ (chainInterp d n μ C_g h (testFnEval c) t.1 ω) ^ 4}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal
        _ = ε := ENNReal.ofReal_toReal hεtop
  · -- Uniform continuity modulus via `kolmogorov_continuity_modulus_bound`.
    intro η hη ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨1, one_pos, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      obtain ⟨δ, hδ, hkol⟩ := kolmogorov_continuity_modulus_bound
        (B := (T : ℝ) + 1) (K := Ki) (by positivity) hKi hη hε_pos
      refine ⟨δ, hδ, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hm_slice := measurable_chainPathSlice d n μ C_g h (testFnEval c) T
      have hprob : IsProbabilityMeasure
          ((chainP d n).map (chainPathSlice d n μ C_g h (testFnEval c) T)) :=
        (Measure.isProbabilityMeasure_map_iff hm_slice.aemeasurable).mpr inferInstance
      have hint_Q : ∀ s t : Set.Icc (0 : ℝ) ((T : ℝ) + 1),
          Integrable (fun γ : C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ) ↦ (γ t - γ s) ^ 4)
            ((chainP d n).map (chainPathSlice d n μ C_g h (testFnEval c) T)) := fun s t ↦ by
        have hcont : Continuous (fun γ : C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ) ↦ (γ t - γ s) ^ 4) :=
          ((continuous_eval_const t).sub (continuous_eval_const s)).pow 4
        rw [integrable_map_measure hcont.aestronglyMeasurable hm_slice.aemeasurable]
        obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) s.1
        obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) t.1
        exact Integrable.of_bound
          (((measurable_chainInterp d n μ C_g h (testFnEval c) t.1).sub
            (measurable_chainInterp d n μ C_g h (testFnEval c) s.1)).pow_const
            4).aestronglyMeasurable
          ((B₂ + B₁) ^ 4) (ae_of_all _ fun ω ↦ by
            dsimp only [Function.comp_apply, chainPathSlice_apply]
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sub _ _).trans (add_le_add (hb₂ ω) (hb₁ ω))) 4)
      have hmom_Q : ∀ s t : Set.Icc (0 : ℝ) ((T : ℝ) + 1),
          ∫ γ, (γ t - γ s) ^ 4 ∂((chainP d n).map (chainPathSlice d n μ C_g h (testFnEval c) T)) ≤
            Ki * (t.1 - s.1) ^ 2 := fun s t ↦ by
        have hcont : Continuous (fun γ : C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ) ↦ (γ t - γ s) ^ 4) :=
          ((continuous_eval_const t).sub (continuous_eval_const s)).pow 4
        rw [integral_map hm_slice.aemeasurable hcont.aestronglyMeasurable]
        exact hinc4 n s t
      have hres := @hkol ((chainP d n).map (chainPathSlice d n μ C_g h (testFnEval c) T))
        hprob hint_Q hmom_Q
      rwa [ENNReal.ofReal_toReal hεtop] at hres

/-- Uniform-in-`n` compact containment for the supremum norm of the interpolated radial-cutoff
path slices `chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T`. -/
theorem uniform_compact_containment {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ n : ℕ,
      ∫ ω, ‖chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T ω‖ ∂chainP d n ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := discrete_uniform_compact_containment μ hsum htrunc T hε
  refine ⟨R₀, fun R hR n ↦ ?_⟩
  set N := (T + 1) * stepCount d n C_g + 1
  have hcut_nn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ testFnEval (.cutoff R) x := fun x ↦ by
    rw [testFnEval_cutoff]; exact covRadialCutoff_nonneg _ x
  have hle : ∀ ω : ChainΩ d n,
      ‖chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T ω‖ ≤
        partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) N := fun ω ↦
    norm_chainPathSlice_le_partialSups hsum hcut_nn T ω
  -- Integrability of the discrete running maximum.
  have hps_bdd : ∃ B ≥ 0, ∀ ω : ChainΩ d n,
      |partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) N| ≤ B := by
    have hstep : ∀ m : ℕ, ∃ B ≥ 0, ∀ ω : ChainΩ d n,
        |partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) m| ≤ B := by
      intro m
      induction m with
      | zero =>
        obtain ⟨B0, hB0, hb0⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum
          (testFnEval (.cutoff R)) 0
        exact ⟨B0, hB0, fun ω ↦ by simpa using hb0 ω⟩
      | succ m ih =>
        obtain ⟨B1, hB1, hb1⟩ := ih
        obtain ⟨B2, hB2, hb2⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum
          (testFnEval (.cutoff R)) (m + 1)
        refine ⟨max B1 B2, le_trans hB1 (le_max_left _ _), fun ω ↦ ?_⟩
        rw [show m + 1 = Order.succ m from rfl, partialSups_succ]
        change |max
          (partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) m)
          (chainPair d n μ C_g h (testFnEval (.cutoff R)) (m + 1) ω)| ≤ max B1 B2
        rcases le_total
            (partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) m)
            (chainPair d n μ C_g h (testFnEval (.cutoff R)) (m + 1) ω) with h | h
        · rw [max_eq_right h]; exact (hb2 ω).trans (le_max_right _ _)
        · rw [max_eq_left h]; exact (hb1 ω).trans (le_max_left _ _)
    exact hstep N
  have hps_meas : Measurable (fun ω : ChainΩ d n ↦
      partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) N) := by
    have hstep : ∀ m : ℕ, Measurable (fun ω : ChainΩ d n ↦
        partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) m) := by
      intro m
      induction m with
      | zero =>
        simp only [partialSups_zero]
        exact measurable_chainPair d n μ C_g h (testFnEval (.cutoff R)) 0
      | succ m ih =>
        have : (fun ω ↦ partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω)
            (m + 1)) = fun ω ↦ max
              (partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) m)
              (chainPair d n μ C_g h (testFnEval (.cutoff R)) (m + 1) ω) := by
          ext ω; exact partialSups_succ _ m
        rw [this]
        exact ih.max (measurable_chainPair d n μ C_g h (testFnEval (.cutoff R)) (m + 1))
    exact hstep N
  obtain ⟨Bps, _, hbps⟩ := hps_bdd
  have hint_ps : Integrable (fun ω ↦
      partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) N) (chainP d n) :=
    Integrable.of_bound hps_meas.aestronglyMeasurable Bps
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbps ω)
  have hint_norm : Integrable (fun ω ↦
      ‖chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T ω‖) (chainP d n) :=
    Integrable.of_bound
      ((continuous_norm.measurable.comp
        (measurable_chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T)).aestronglyMeasurable)
      Bps (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (hle ω).trans ((le_abs_self _).trans (hbps ω)))
  exact (integral_mono hint_norm hint_ps hle).trans (hR₀ R hR n)

end TightnessAndContainment

end ProbabilityTheory
