/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.BorelCantelli

/-!
# Kolmogorov–Chentsov Continuous and Hölder Modification on Compact Intervals

Unconditional proof under standard Lean axioms of the Kolmogorov–Chentsov continuous and
Hölder-continuous modification theorem on an arbitrary compact interval `[a, b]` (`a ≤ b`) for
stochastic processes valued in a complete metric space `E`, under an arbitrary measure `P` and
general moment exponents `p > 0`, `q > 1` (requiring neither `[Nonempty E]` nor separability or a
measurable-space structure on `E`).

## Main results

- `PaperLib.ProbabilityTheory.exists_holder_modification_kolmogorov_Icc`: existence of an
  everywhere-continuous modification `Y` of a process `X : Set.Icc a b → Ω → E` satisfying
  `∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q` (`0 < p`, `1 < q`), whose sample paths
  are simultaneously `β`-Hölder continuous on `Set.Icc a b` for all `0 < β` with
  `(β : ℝ) < (q - 1) / p`.
- `PaperLib.ProbabilityTheory.exists_continuous_modification_kolmogorov_Icc`: continuous
  modification on `Set.Icc a b` for general `a ≤ b`, `0 < p`, and `1 < q`.
- `PaperLib.ProbabilityTheory.exists_continuous_modification_kolmogorov_Icc_four_two`:
  specialization to `[0, T]` (`0 < T`) under the `(4, 2)` moment condition.

## References

- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 4.23
  (DOI: 10.1007/978-3-030-61871-1).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1998,
  Theorem 2.2.8 (DOI: 10.1007/978-1-4612-0949-2).
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999
  (DOI: 10.1002/9780470316962).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section KolmogorovChentsov

private noncomputable def dyadicPt {a b : ℝ} (hab : a ≤ b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    Set.Icc a b :=
  ⟨a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n,
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hab))
      (by positivity)),
    by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      have hk' : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
      nlinarith [sub_nonneg.mpr hab]⟩

private lemma dyadicPt_val {a b : ℝ} (hab : a ≤ b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    ((dyadicPt hab n k hk : Set.Icc a b) : ℝ) = a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n := rfl

private lemma dyadicPt_lift {a b : ℝ} (hab : a ≤ b) (n r k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicPt hab (n + r) (k * 2 ^ r) (by rw [pow_add]; exact Nat.mul_le_mul_right _ hk) =
      dyadicPt hab n k hk := by
  ext
  simp only [dyadicPt_val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

private lemma edist_dyadicPt_succ {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k + 1 ≤ 2 ^ n) :
    edist (dyadicPt hab.le n k (by omega)) (dyadicPt hab.le n (k + 1) hk) =
      ENNReal.ofReal ((b - a) / (2 : ℝ) ^ n) := by
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq, dyadicPt_val, dyadicPt_val]
  have hsub : (a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n) -
      (a + ((k + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ n) = -((b - a) / (2 : ℝ) ^ n) := by
    push_cast; ring
  rw [hsub, abs_neg, abs_of_pos (div_pos (sub_pos.mpr hab) (by positivity))]

private lemma dyadic_descent_dist {E : Type*} [MetricSpace E] {a b β : ℝ} (hab : a < b)
    (f : Set.Icc a b → E) {n₀ : ℕ}
    (hstep : ∀ n ≥ n₀, ∀ k : ℕ, ∀ hk : k + 1 ≤ 2 ^ n,
      dist (f (dyadicPt hab.le n (k + 1) hk)) (f (dyadicPt hab.le n k (by omega))) ≤
        ((b - a) / (2 : ℝ) ^ n) ^ β)
    {n : ℕ} (hn : n₀ ≤ n) :
    ∀ (r j : ℕ) (hj : j ≤ 2 ^ (n + r)),
      dist (f (dyadicPt hab.le (n + r) j hj))
        (f (dyadicPt hab.le n (j / 2 ^ r)
          (Nat.div_le_of_le_mul (by rwa [pow_add, mul_comm] at hj)))) ≤
        ∑ i ∈ Finset.range r, ((b - a) / (2 : ℝ) ^ (n + i + 1)) ^ β := by
  intro r
  induction r with
  | zero =>
    intro j hj
    simp
  | succ r ih =>
    intro j hj
    have hj' : j / 2 ≤ 2 ^ (n + r) := by
      rw [← add_assoc, pow_succ, mul_comm] at hj
      exact Nat.div_le_of_le_mul hj
    have hdiv : (j / 2) / 2 ^ r = j / 2 ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hih := ih (j / 2) hj'
    rw [Finset.sum_range_succ]
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hm : 2 * m / 2 = m := Nat.mul_div_right m two_pos
      have hpt : dyadicPt hab.le (n + (r + 1)) (2 * m) hj =
          dyadicPt hab.le (n + r) (2 * m / 2) hj' := by
        ext; simp only [dyadicPt_val, hm, Nat.cast_mul, Nat.cast_ofNat, ← add_assoc, pow_succ]
        field_simp
      rw [hpt]
      have hpos : 0 ≤ ((b - a) / (2 : ℝ) ^ (n + r + 1)) ^ β :=
        Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hab.le) (by positivity)) β
      calc dist (f (dyadicPt hab.le (n + r) (2 * m / 2) hj'))
            (f (dyadicPt hab.le n (2 * m / 2 ^ (r + 1)) _))
          = dist (f (dyadicPt hab.le (n + r) (2 * m / 2) hj'))
              (f (dyadicPt hab.le n ((2 * m / 2) / 2 ^ r) _)) := by simp only [hdiv]
        _ ≤ ∑ i ∈ Finset.range r, ((b - a) / (2 : ℝ) ^ (n + i + 1)) ^ β := hih
        _ ≤ _ := le_add_of_nonneg_right hpos
    · have hm : (2 * m + 1) / 2 = m := by omega
      have h2m_le : 2 * m + 1 ≤ 2 ^ (n + r + 1) := by rwa [add_assoc]
      have hstep' := hstep (n + r + 1) (by omega) (2 * m) h2m_le
      have hpt1 : dyadicPt hab.le (n + (r + 1)) (2 * m + 1) hj =
          dyadicPt hab.le (n + r + 1) (2 * m + 1) h2m_le := by
        ext; simp [dyadicPt_val, add_assoc]
      have hpt2 : dyadicPt hab.le (n + r + 1) (2 * m) (by omega) =
          dyadicPt hab.le (n + r) ((2 * m + 1) / 2) hj' := by
        ext; simp only [dyadicPt_val, hm, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
        field_simp
      rw [hpt1]
      calc dist (f (dyadicPt hab.le (n + r + 1) (2 * m + 1) h2m_le))
            (f (dyadicPt hab.le n ((2 * m + 1) / 2 ^ (r + 1)) _))
          ≤ dist (f (dyadicPt hab.le (n + r + 1) (2 * m + 1) h2m_le))
              (f (dyadicPt hab.le (n + r + 1) (2 * m) (by omega))) +
            dist (f (dyadicPt hab.le (n + r + 1) (2 * m) (by omega)))
              (f (dyadicPt hab.le n ((2 * m + 1) / 2 ^ (r + 1)) _)) := dist_triangle _ _ _
        _ ≤ ((b - a) / (2 : ℝ) ^ (n + r + 1)) ^ β +
            ∑ i ∈ Finset.range r, ((b - a) / (2 : ℝ) ^ (n + i + 1)) ^ β := by
            gcongr
            rw [hpt2]
            simpa only [hdiv] using hih
        _ = _ := add_comm _ _

private lemma dyadic_geom_sum_le {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) (n r : ℕ) :
    ∑ i ∈ Finset.range r, (L / (2 : ℝ) ^ (n + i + 1)) ^ β ≤
      (L / (2 : ℝ) ^ n) ^ β / (1 - ((1 : ℝ) / 2) ^ β) := by
  set ρ : ℝ := ((1 : ℝ) / 2) ^ β
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hterm : ∀ i : ℕ, (L / (2 : ℝ) ^ (n + i + 1)) ^ β = (L / (2 : ℝ) ^ n) ^ β * ρ ^ (i + 1) := by
    intro i
    have h1 : L / (2 : ℝ) ^ (n + i + 1) = (L / (2 : ℝ) ^ n) * ((1 : ℝ) / 2) ^ (i + 1) := by
      rw [pow_add, pow_add, pow_one, one_div, inv_pow, pow_succ]
      field_simp
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ρ,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm β,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range r, ρ ^ (i + 1) ≤ (1 - ρ)⁻¹ := by
    calc ∑ i ∈ Finset.range r, ρ ^ (i + 1)
        = ρ * ∑ i ∈ Finset.range r, ρ ^ i := by
          simp_rw [pow_succ', ← Finset.mul_sum]
      _ ≤ 1 * ∑ i ∈ Finset.range r, ρ ^ i :=
          mul_le_mul_of_nonneg_right hρ1.le (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _)
      _ = (1 - ρ ^ r) / (1 - ρ) := by
          rw [one_mul, geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ 1 / (1 - ρ) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 r]) (by linarith)
      _ = (1 - ρ)⁻¹ := one_div _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma dyadic_approx_dist {a b : ℝ} (hab : a < b) (t : Set.Icc a b) (m : ℕ) :
    dist (dyadicPt hab.le m (min (2 ^ m) ⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊)
      (Nat.min_le_left _ _)) t ≤ (b - a) / (2 : ℝ) ^ m := by
  rw [Subtype.dist_eq, Real.dist_eq, dyadicPt_val]
  have hL : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ (t : ℝ) - a := sub_nonneg.mpr t.property.1
  have htL : (t : ℝ) - a ≤ b - a := sub_le_sub_right t.property.2 a
  have hfl_le : (⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ : ℝ) ≤
      ((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a) := Nat.floor_le (by positivity)
  have hlt_fl : ((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a) <
      (⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfl_le2 : ⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ ≤ 2 ^ m := by
    refine Nat.floor_le_of_le ?_
    have : ((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a) ≤ (2 : ℝ) ^ m := by
      rw [div_le_iff₀ hL]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
    exact_mod_cast this
  rw [Nat.min_eq_right hfl_le2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hle1 : (⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ : ℝ) * (b - a) / (2 : ℝ) ^ m ≤
      (t : ℝ) - a := by
    rw [div_le_iff₀ hpos]; have := (le_div_iff₀ hL).mp hfl_le; linarith
  have hle2 : ((t : ℝ) - a) -
      (⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ : ℝ) * (b - a) / (2 : ℝ) ^ m ≤
      (b - a) / (2 : ℝ) ^ m := by
    have := (div_lt_iff₀ hL).mp hlt_fl
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]; nlinarith
  have hrew : a + (⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ : ℝ) * (b - a) / (2 : ℝ) ^ m -
      (t : ℝ) = (⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊ : ℝ) * (b - a) / (2 : ℝ) ^ m -
      ((t : ℝ) - a) := by ring
  rw [hrew, abs_of_nonpos (by linarith), neg_sub]
  exact hle2

private lemma dense_dyadicSet {a b : ℝ} (hab : a < b) :
    Dense {t : Set.Icc a b | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), t = dyadicPt hab.le n k hk} := by
  rw [Metric.dense_iff]
  intro t ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  have h2n : (b - a) / ε < (2 : ℝ) ^ n := hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have hstep : (b - a) / (2 : ℝ) ^ n < ε := (div_lt_iff₀ (by positivity)).mpr <| by
    rwa [div_lt_iff₀ hε, mul_comm] at h2n
  refine ⟨dyadicPt hab.le n (min (2 ^ n) ⌊((t : ℝ) - a) * (2 : ℝ) ^ n / (b - a)⌋₊)
    (Nat.min_le_left _ _), ?_, ⟨n, _, Nat.min_le_left _ _, rfl⟩⟩
  rw [Metric.mem_ball]
  exact (dyadic_approx_dist hab t n).trans_lt hstep

private lemma dyadic_chaining_bound {E : Type*} [MetricSpace E] {a b β : ℝ} (hab : a < b)
    (hβ : 0 < β) (f : Set.Icc a b → E) {n₀ : ℕ}
    (hstep : ∀ n ≥ n₀, ∀ k : ℕ, ∀ hk : k + 1 ≤ 2 ^ n,
      dist (f (dyadicPt hab.le n (k + 1) hk)) (f (dyadicPt hab.le n k (by omega))) ≤
        ((b - a) / (2 : ℝ) ^ n) ^ β)
    {n : ℕ} (hn_ge : n₀ ≤ n) {u v : Set.Icc a b}
    (hu : u ∈ {t : Set.Icc a b | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), t = dyadicPt hab.le n k hk})
    (hv : v ∈ {t : Set.Icc a b | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), t = dyadicPt hab.le n k hk})
    (huv : dist u v < (b - a) / (2 : ℝ) ^ n) :
    dist (f u) (f v) ≤ (1 + 2 / (1 - ((1 : ℝ) / 2) ^ β)) * ((b - a) / (2 : ℝ) ^ n) ^ β := by
  have hL : 0 < b - a := sub_pos.mpr hab
  obtain ⟨n₁, k₁, hk₁, rfl⟩ := hu
  obtain ⟨n₂, k₂, hk₂, rfl⟩ := hv
  let m : ℕ := max n (max n₁ n₂)
  let r : ℕ := m - n
  have hmn : n + r = m := Nat.add_sub_of_le (le_max_left _ _)
  let j₁ : ℕ := k₁ * 2 ^ (m - n₁)
  let j₂ : ℕ := k₂ * 2 ^ (m - n₂)
  have hm1 : n₁ + (m - n₁) = m := Nat.add_sub_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hm2 : n₂ + (m - n₂) = m := Nat.add_sub_of_le ((le_max_right _ _).trans (le_max_right _ _))
  have hj₁ : j₁ ≤ 2 ^ (n + r) := by
    rw [hmn, ← hm1, pow_add]; exact Nat.mul_le_mul_right _ hk₁
  have hj₂ : j₂ ≤ 2 ^ (n + r) := by
    rw [hmn, ← hm2, pow_add]; exact Nat.mul_le_mul_right _ hk₂
  have hu' : dyadicPt hab.le n₁ k₁ hk₁ = dyadicPt hab.le (n + r) j₁ hj₁ := by
    rw [← dyadicPt_lift hab.le n₁ (m - n₁) k₁ hk₁]; ext; simp [dyadicPt_val, j₁, hmn, hm1]
  have hv' : dyadicPt hab.le n₂ k₂ hk₂ = dyadicPt hab.le (n + r) j₂ hj₂ := by
    rw [← dyadicPt_lift hab.le n₂ (m - n₂) k₂ hk₂]; ext; simp [dyadicPt_val, j₂, hmn, hm2]
  let q₁ : ℕ := j₁ / 2 ^ r
  let q₂ : ℕ := j₂ / 2 ^ r
  have hq₁ : q₁ ≤ 2 ^ n := Nat.div_le_of_le_mul (by rwa [pow_add, mul_comm] at hj₁)
  have hq₂ : q₂ ≤ 2 ^ n := Nat.div_le_of_le_mul (by rwa [pow_add, mul_comm] at hj₂)
  have hd1 := (dyadic_descent_dist hab f hstep hn_ge r j₁ hj₁).trans
    (dyadic_geom_sum_le hL hβ n r)
  have hd2 := (dyadic_descent_dist hab f hstep hn_ge r j₂ hj₂).trans
    (dyadic_geom_sum_le hL hβ n r)
  have hdiff_j : |(j₁ : ℝ) - (j₂ : ℝ)| < (2 : ℝ) ^ r := by
    rw [hu', hv', Subtype.dist_eq, Real.dist_eq, dyadicPt_val, dyadicPt_val] at huv
    have hsub : (a + (j₁ : ℝ) * (b - a) / (2 : ℝ) ^ (n + r)) -
        (a + (j₂ : ℝ) * (b - a) / (2 : ℝ) ^ (n + r)) =
        ((j₁ : ℝ) - (j₂ : ℝ)) * ((b - a) / (2 : ℝ) ^ (n + r)) := by ring
    rw [hsub, abs_mul, abs_of_pos (div_pos hL (by positivity)), pow_add] at huv
    have hpos_fac : 0 < (b - a) / ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := div_pos hL (by positivity)
    have heq_rhs : (b - a) / (2 : ℝ) ^ n =
        (2 : ℝ) ^ r * ((b - a) / ((2 : ℝ) ^ n * (2 : ℝ) ^ r)) := by field_simp
    rw [heq_rhs] at huv
    exact lt_of_mul_lt_mul_right huv hpos_fac.le
  have hq_adj : q₁ = q₂ ∨ q₁ + 1 = q₂ ∨ q₂ + 1 = q₁ := by
    have h2r : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    rw [abs_sub_lt_iff] at hdiff_j
    have hj1_lt : j₁ < j₂ + 2 ^ r := by
      have : (j₁ : ℝ) < ((j₂ + 2 ^ r : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hj2_lt : j₂ < j₁ + 2 ^ r := by
      have : (j₂ : ℝ) < ((j₁ + 2 ^ r : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h1 : q₁ ≤ q₂ + 1 := by
      have := Nat.div_le_div_right (c := 2 ^ r) hj1_lt.le
      rwa [Nat.add_div_right _ h2r] at this
    have h2 : q₂ ≤ q₁ + 1 := by
      have := Nat.div_le_div_right (c := 2 ^ r) hj2_lt.le
      rwa [Nat.add_div_right _ h2r] at this
    omega
  have hq_dist : dist (f (dyadicPt hab.le n q₁ hq₁)) (f (dyadicPt hab.le n q₂ hq₂)) ≤
      ((b - a) / (2 : ℝ) ^ n) ^ β := by
    rcases hq_adj with h | h | h
    · have hpt : dyadicPt hab.le n q₁ hq₁ = dyadicPt hab.le n q₂ hq₂ := by
        ext; simp [dyadicPt_val, h]
      rw [hpt, dist_self]
      exact Real.rpow_nonneg (div_nonneg hL.le (by positivity)) β
    · have hpt : dyadicPt hab.le n q₂ hq₂ = dyadicPt hab.le n (q₁ + 1) (by omega) := by
        ext; simp [dyadicPt_val, h]
      rw [hpt, dist_comm]; exact hstep n hn_ge q₁ (by omega)
    · have hpt : dyadicPt hab.le n q₁ hq₁ = dyadicPt hab.le n (q₂ + 1) (by omega) := by
        ext; simp [dyadicPt_val, h]
      rw [hpt]; exact hstep n hn_ge q₂ (by omega)
  rw [hu', hv']
  calc dist (f (dyadicPt hab.le (n + r) j₁ hj₁)) (f (dyadicPt hab.le (n + r) j₂ hj₂))
      ≤ dist (f (dyadicPt hab.le (n + r) j₁ hj₁)) (f (dyadicPt hab.le n q₁ hq₁)) +
        dist (f (dyadicPt hab.le n q₁ hq₁)) (f (dyadicPt hab.le n q₂ hq₂)) +
        dist (f (dyadicPt hab.le n q₂ hq₂)) (f (dyadicPt hab.le (n + r) j₂ hj₂)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ((b - a) / (2 : ℝ) ^ n) ^ β / (1 - ((1 : ℝ) / 2) ^ β) +
        ((b - a) / (2 : ℝ) ^ n) ^ β +
        ((b - a) / (2 : ℝ) ^ n) ^ β / (1 - ((1 : ℝ) / 2) ^ β) := by
        rw [dist_comm (f (dyadicPt hab.le n q₂ hq₂))]
        exact add_le_add (add_le_add hd1 hq_dist) hd2
    _ = (1 + 2 / (1 - ((1 : ℝ) / 2) ^ β)) * ((b - a) / (2 : ℝ) ^ n) ^ β := by ring

private lemma holderWith_of_dyadic_step {E : Type*} [MetricSpace E] {a b β : ℝ} (hab : a < b)
    (hβ : 0 < β) {f g : Set.Icc a b → E} (hg_cont : Continuous g)
    (hg_eq : ∀ u ∈ {t : Set.Icc a b | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), t = dyadicPt hab.le n k hk},
      g u = f u)
    {n₀ : ℕ}
    (hstep : ∀ n ≥ n₀, ∀ k : ℕ, ∀ hk : k + 1 ≤ 2 ^ n,
      dist (f (dyadicPt hab.le n (k + 1) hk)) (f (dyadicPt hab.le n k (by omega))) ≤
        ((b - a) / (2 : ℝ) ^ n) ^ β) :
    ∃ C : ℝ≥0, HolderWith C (Real.toNNReal β) g := by
  classical
  have hL : 0 < b - a := sub_pos.mpr hab
  let D : Set (Set.Icc a b) :=
    {t | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), t = dyadicPt hab.le n k hk}
  let C₀ : ℝ := 1 + 2 / (1 - ((1 : ℝ) / 2) ^ β)
  let C₁ : ℝ := C₀ * (2 : ℝ) ^ β
  have hρ1 : ((1 : ℝ) / 2) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hC₀_pos : 0 < C₀ := by
    have : 0 < 2 / (1 - ((1 : ℝ) / 2) ^ β) := div_pos (by norm_num) (sub_pos.mpr hρ1)
    linarith
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hC₀_pos.le (by positivity)
  have hd_loc : ∀ {u v : Set.Icc a b}, u ∈ D → v ∈ D →
      dist u v < (b - a) / (2 : ℝ) ^ n₀ → dist (g u) (g v) ≤ C₁ * dist u v ^ β := by
    intro u v hu hv huv
    rcases eq_or_ne u v with rfl | hne
    · simp [Real.zero_rpow hβ.ne']
    · have hpos_d : 0 < dist u v := dist_pos.mpr hne
      have hex_m : ∃ k : ℕ, n₀ + 1 ≤ k ∧ (b - a) / (2 : ℝ) ^ k ≤ dist u v := by
        have htend : Tendsto (fun k : ℕ ↦ (b - a) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : ((1 : ℝ) / 2) < 1))
        obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop (n₀ + 1)).and
          (htend.eventually (gt_mem_nhds hpos_d))).exists
        exact ⟨k, hk1, hk2.le⟩
      let m := Nat.find hex_m
      have hm_spec := Nat.find_spec hex_m
      have hm_ge : n₀ + 1 ≤ m := hm_spec.1
      have hm_le : (b - a) / (2 : ℝ) ^ m ≤ dist u v := hm_spec.2
      let n : ℕ := m - 1
      have hn_ge : n₀ ≤ n := by omega
      have hmn : m = n + 1 := by omega
      have hlt_n : dist u v < (b - a) / (2 : ℝ) ^ n := by
        rcases eq_or_lt_of_le hn_ge with hn_eq | hn_gt
        · rwa [← hn_eq]
        · by_contra hle
          push Not at hle
          have hfind := Nat.find_min hex_m (show n < m by omega)
          exact hfind ⟨by omega, hle⟩
      have hchain := dyadic_chaining_bound hab hβ f hstep hn_ge hu hv hlt_n
      rw [hg_eq u hu, hg_eq v hv]
      calc dist (f u) (f v)
          ≤ C₀ * ((b - a) / (2 : ℝ) ^ n) ^ β := hchain
        _ = C₀ * (2 : ℝ) ^ β * ((b - a) / (2 : ℝ) ^ m) ^ β := by
            have hpow : (b - a) / (2 : ℝ) ^ n = 2 * ((b - a) / (2 : ℝ) ^ m) := by
              rw [hmn, pow_succ']; field_simp
            rw [hpow, Real.mul_rpow (by norm_num) (by positivity)]
            ring
        _ ≤ C₁ * dist u v ^ β := by
            gcongr
  have hloc : ∀ {s t : Set.Icc a b}, dist s t < (b - a) / (2 : ℝ) ^ n₀ →
      dist (g s) (g t) ≤ C₁ * dist s t ^ β := by
    intro s t hst
    let u : ℕ → Set.Icc a b := fun k ↦
      dyadicPt hab.le k (min (2 ^ k) ⌊((s : ℝ) - a) * (2 : ℝ) ^ k / (b - a)⌋₊)
        (Nat.min_le_left _ _)
    let v : ℕ → Set.Icc a b := fun k ↦
      dyadicPt hab.le k (min (2 ^ k) ⌊((t : ℝ) - a) * (2 : ℝ) ^ k / (b - a)⌋₊)
        (Nat.min_le_left _ _)
    have hu_mem : ∀ k, u k ∈ D := fun k ↦ ⟨k, _, Nat.min_le_left _ _, rfl⟩
    have hv_mem : ∀ k, v k ∈ D := fun k ↦ ⟨k, _, Nat.min_le_left _ _, rfl⟩
    have h0 : Tendsto (fun k : ℕ ↦ (b - a) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : ((1 : ℝ) / 2) < 1))
    have hu_tend : Tendsto u atTop (𝓝 s) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε))
      exact ⟨N, fun k hk ↦ (dyadic_approx_dist hab s k).trans_lt (hN k hk)⟩
    have hv_tend : Tendsto v atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε))
      exact ⟨N, fun k hk ↦ (dyadic_approx_dist hab t k).trans_lt (hN k hk)⟩
    have hdist_tend : Tendsto (fun k ↦ dist (u k) (v k)) atTop (𝓝 (dist s t)) :=
      hu_tend.dist hv_tend
    have hlhs_tend : Tendsto (fun k ↦ dist (g (u k)) (g (v k))) atTop (𝓝 (dist (g s) (g t))) :=
      (hg_cont.continuousAt.tendsto.comp hu_tend).dist (hg_cont.continuousAt.tendsto.comp hv_tend)
    have hrhs_tend : Tendsto (fun k ↦ C₁ * dist (u k) (v k) ^ β) atTop
        (𝓝 (C₁ * dist s t ^ β)) :=
      tendsto_const_nhds.mul
        (((Real.continuous_rpow_const hβ.le).continuousAt.tendsto).comp hdist_tend)
    have hev : ∀ᶠ k in atTop, dist (g (u k)) (g (v k)) ≤ C₁ * dist (u k) (v k) ^ β := by
      filter_upwards [hdist_tend.eventually (gt_mem_nhds hst)] with k hk
      exact hd_loc (hu_mem k) (hv_mem k) hk
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev
  let K : ℕ := 2 ^ n₀ + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  let C : ℝ := (K : ℝ) ^ (1 - β) * C₁
  have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hK_pos.le _) hC₁_nn
  refine ⟨NNReal.mk C hC_nn, fun s t ↦ ?_⟩
  rw [edist_dist, edist_dist]
  have hglob : dist (g s) (g t) ≤ C * dist s t ^ β := by
    let θ : ℕ → ℝ := fun i ↦ ((min i K : ℕ) : ℝ) / (K : ℝ)
    have hθ0 : ∀ i, 0 ≤ θ i := fun i ↦ by positivity
    have hθ1 : ∀ i, θ i ≤ 1 := fun i ↦
      (div_le_one hK_pos).mpr (by exact_mod_cast Nat.min_le_right i K)
    let pt : ℕ → Set.Icc a b := fun i ↦
      ⟨(1 - θ i) * (s : ℝ) + θ i * (t : ℝ),
        by nlinarith [s.property.1, t.property.1, hθ0 i, hθ1 i],
        by nlinarith [s.property.2, t.property.2, hθ0 i, hθ1 i]⟩
    have hpt0 : pt 0 = s := by ext; simp [pt, θ]
    have hptK : pt K = t := by ext; simp [pt, θ, hK_pos.ne']
    have hstep_pt : ∀ i ∈ Finset.range K, dist (g (pt i)) (g (pt (i + 1))) ≤
        C₁ * (dist s t / (K : ℝ)) ^ β := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hdist_pt : dist (pt i) (pt (i + 1)) = dist s t / (K : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
        have hmi : min i K = i := Nat.min_eq_left hi.le
        have hmi1 : min (i + 1) K = i + 1 := Nat.min_eq_left hi
        have hrew : ((pt i : Set.Icc a b) : ℝ) - (pt (i + 1) : Set.Icc a b) =
            ((s : ℝ) - (t : ℝ)) / (K : ℝ) := by
          simp only [pt, θ, hmi, hmi1, Nat.cast_add, Nat.cast_one]
          field_simp; ring
        rw [hrew, abs_div, abs_of_pos hK_pos]
      have hdist_lt : dist (pt i) (pt (i + 1)) < (b - a) / (2 : ℝ) ^ n₀ := by
        rw [hdist_pt]
        have hst_le : dist s t ≤ b - a := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_le]
          constructor <;> linarith [s.property.1, s.property.2, t.property.1, t.property.2]
        have hK_gt : (2 : ℝ) ^ n₀ < K := by
          change (2 : ℝ) ^ n₀ < ((2 ^ n₀ + 1 : ℕ) : ℝ)
          push_cast; linarith
        calc dist s t / (K : ℝ)
            ≤ (b - a) / (K : ℝ) := div_le_div_of_nonneg_right hst_le hK_pos.le
          _ < (b - a) / (2 : ℝ) ^ n₀ :=
              div_lt_div_of_pos_left hL (by positivity) hK_gt
      rw [← hdist_pt]
      exact hloc hdist_lt
    calc dist (g s) (g t)
        = dist (g (pt 0)) (g (pt K)) := by rw [hpt0, hptK]
      _ ≤ ∑ i ∈ Finset.range K, dist (g (pt i)) (g (pt (i + 1))) :=
          dist_le_range_sum_dist (fun i ↦ g (pt i)) K
      _ ≤ ∑ _i ∈ Finset.range K, (C₁ * (dist s t / (K : ℝ)) ^ β) := Finset.sum_le_sum hstep_pt
      _ = (K : ℝ) * (C₁ * (dist s t / (K : ℝ)) ^ β) := by simp
      _ = C * dist s t ^ β := by
          rw [Real.div_rpow dist_nonneg hK_pos.le]
          have hpow : (K : ℝ) / (K : ℝ) ^ β = (K : ℝ) ^ (1 - β) := by
            rw [Real.rpow_sub hK_pos, Real.rpow_one]
          dsimp only [C]
          calc (K : ℝ) * (C₁ * (dist s t ^ β / (K : ℝ) ^ β))
              = C₁ * ((K : ℝ) / (K : ℝ) ^ β) * dist s t ^ β := by ring
            _ = (K : ℝ) ^ (1 - β) * C₁ * dist s t ^ β := by rw [hpow, mul_comm C₁]
  refine (ENNReal.ofReal_le_ofReal hglob).trans_eq ?_
  rw [ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le,
    ← ENNReal.ofReal_coe_nnreal (p := NNReal.mk C hC_nn), NNReal.coe_mk,
    Real.coe_toNNReal β hβ.le]

/-- **Kolmogorov–Chentsov Hölder Modification Theorem on `[a, b]`**: for `a ≤ b`, `0 < p`,
`1 < q`, and an arbitrary measure `P` on `Ω`, any stochastic process `X : Set.Icc a b → Ω → E`
valued in a complete metric space `E` with `P`-almost everywhere measurable pairwise extended
distances satisfying `∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q` admits a
modification `Y` whose sample paths are everywhere continuous on `Set.Icc a b` and simultaneously
`β`-Hölder continuous on `Set.Icc a b` for every `0 < β` with `(β : ℝ) < (q - 1) / p`. -/
theorem exists_holder_modification_kolmogorov_Icc
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    {X : Set.Icc a b → Ω → E}
    (hX_meas : ∀ s t, AEMeasurable (fun ω ↦ edist (X s ω) (X t ω)) P)
    {M : ℝ≥0}
    (hkol : ∀ s t : Set.Icc a b,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) :
    ∃ Y : Set.Icc a b → Ω → E,
      (∀ t : Set.Icc a b, X t =ᵐ[P] Y t) ∧
      (∀ ω : Ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ (ω : Ω) (β : ℝ≥0), 0 < β → (β : ℝ) < (q - 1) / p →
        ∃ C : ℝ≥0, HolderWith C β (fun t ↦ Y t ω)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hsub : Subsingleton (Set.Icc a a) := ⟨fun x y ↦ Subtype.ext <|
      le_antisymm (x.property.2.trans y.property.1) (y.property.2.trans x.property.1)⟩
    have _ : DiscreteTopology (Set.Icc a a) := Subsingleton.discreteTopology
    refine ⟨X, fun _ ↦ EventuallyEq.rfl, fun _ ↦ continuous_of_discreteTopology,
      fun ω β _ _ ↦ ⟨0, fun s t ↦ by rw [Subsingleton.elim s t, edist_self]; simp⟩⟩
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨X, fun _ ↦ EventuallyEq.rfl, fun ω ↦ (IsEmpty.false ω).elim,
      fun ω ↦ (IsEmpty.false ω).elim⟩
  let ω₀ : Ω := Classical.choice hΩ
  let t₀ : Set.Icc a b := ⟨a, le_rfl, hlt.le⟩
  let e₀ : E := X t₀ ω₀
  have hL : 0 < b - a := sub_pos.mpr hlt
  let βseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℝ) / (m + 2 : ℝ)) * ((q - 1) / p)
  have hβ_pos : ∀ m : ℕ, 0 < βseq m := fun m ↦
    mul_pos (by positivity) (div_pos (sub_pos.mpr hq) hp)
  have hβ_lt : ∀ m : ℕ, βseq m < (q - 1) / p := fun m ↦
    mul_lt_of_lt_one_left (div_pos (sub_pos.mpr hq) hp)
      ((div_lt_one (by positivity)).mpr (by linarith))
  let δ : ℕ → ℕ → ℝ := fun m n ↦ ((b - a) / (2 : ℝ) ^ n) ^ (βseq m)
  let A : ℕ → ℕ → Set Ω := fun m n ↦
    ⋃ k : Fin (2 ^ n),
      {ω : Ω | ENNReal.ofReal (δ m n) ≤
        edist (X (dyadicPt hlt.le n (k.1 + 1) k.2) ω) (X (dyadicPt hlt.le n k.1 k.2.le) ω)}
  have hA_bound : ∀ m n : ℕ, P (A m n) ≤
      (M : ℝ≥0∞) * ENNReal.ofReal ((b - a) ^ (q - p * βseq m)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(q - 1 - p * βseq m))) ^ n := by
    intro m n
    have hpβ_lt : p * βseq m < q - 1 := (lt_div_iff₀' hp).mp (hβ_lt m)
    have hq_exp : 0 < q - p * βseq m := by linarith
    have hstep : ∀ k : Fin (2 ^ n),
        P {ω : Ω | ENNReal.ofReal (δ m n) ≤
          edist (X (dyadicPt hlt.le n (k.1 + 1) k.2) ω)
            (X (dyadicPt hlt.le n k.1 k.2.le) ω)} ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (q - p * βseq m)) := by
      intro k
      let s := dyadicPt hlt.le n k.1 k.2.le
      let t := dyadicPt hlt.le n (k.1 + 1) k.2
      have hpos : 0 < (b - a) / (2 : ℝ) ^ n := div_pos hL (by positivity)
      have hδpos : 0 < δ m n := Real.rpow_pos_of_pos hpos _
      have hδp : (ENNReal.ofReal (δ m n)) ^ p =
          ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) := by
        rw [ENNReal.ofReal_rpow_of_pos hδpos]
        congr 1
        rw [← Real.rpow_mul hpos.le, mul_comm (βseq m) p]
      have hsub : {ω : Ω | ENNReal.ofReal (δ m n) ≤ edist (X t ω) (X s ω)} ⊆
          {ω : Ω | (ENNReal.ofReal (δ m n)) ^ p ≤ edist (X t ω) (X s ω) ^ p} :=
        fun ω hω ↦ ENNReal.rpow_le_rpow hω hp.le
      have hmarkov : (ENNReal.ofReal (δ m n)) ^ p *
          P {ω : Ω | (ENNReal.ofReal (δ m n)) ^ p ≤ edist (X t ω) (X s ω) ^ p} ≤
          ∫⁻ ω, edist (X t ω) (X s ω) ^ p ∂P :=
        mul_meas_ge_le_lintegral₀ ((hX_meas t s).pow_const p) _
      have hkol' : ∫⁻ ω, edist (X t ω) (X s ω) ^ p ∂P ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ q) := by
        have hed : edist t s = ENNReal.ofReal ((b - a) / (2 : ℝ) ^ n) := by
          rw [edist_comm]; exact edist_dyadicPt_succ hlt n k.1 k.2
        have hkol_ts := hkol t s
        rwa [hed, ENNReal.ofReal_rpow_of_pos hpos] at hkol_ts
      have hmul : ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) *
          P {ω : Ω | ENNReal.ofReal (δ m n) ≤ edist (X t ω) (X s ω)} ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ q) :=
        calc ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) *
              P {ω : Ω | ENNReal.ofReal (δ m n) ≤ edist (X t ω) (X s ω)}
            ≤ (ENNReal.ofReal (δ m n)) ^ p *
              P {ω : Ω | (ENNReal.ofReal (δ m n)) ^ p ≤ edist (X t ω) (X s ω) ^ p} := by
              rw [← hδp]; exact mul_le_mul_right (P.mono hsub) _
          _ ≤ ∫⁻ ω, edist (X t ω) (X s ω) ^ p ∂P := hmarkov
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ q) := hkol'
      have hne0 : ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hneT : ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) ≠ ∞ :=
        ENNReal.ofReal_ne_top
      have hsplit : ((b - a) / (2 : ℝ) ^ n) ^ q =
          ((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m) *
            ((b - a) / (2 : ℝ) ^ n) ^ (q - p * βseq m) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hmul' : P {ω : Ω | ENNReal.ofReal (δ m n) ≤ edist (X t ω) (X s ω)} *
            ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (q - p * βseq m)) *
            ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) := by
        calc P {ω : Ω | ENNReal.ofReal (δ m n) ≤ edist (X t ω) (X s ω)} *
              ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m))
            = ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) *
                P {ω : Ω | ENNReal.ofReal (δ m n) ≤ edist (X t ω) (X s ω)} := mul_comm _ _
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ q) := hmul
          _ = (M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (q - p * βseq m)) *
                ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m)) := by
                rw [hsplit, ENNReal.ofReal_mul (by positivity), mul_assoc, mul_comm
                  (ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (p * βseq m))), ← mul_assoc]
      exact (ENNReal.mul_le_mul_iff_left hne0 hneT).mp hmul'
    calc P (A m n)
        ≤ ∑ k : Fin (2 ^ n), P {ω : Ω | ENNReal.ofReal (δ m n) ≤
            edist (X (dyadicPt hlt.le n (k.1 + 1) k.2) ω)
              (X (dyadicPt hlt.le n k.1 k.2.le) ω)} :=
          measure_iUnion_fintype_le P _
      _ ≤ ∑ _k : Fin (2 ^ n),
            ((M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (q - p * βseq m))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (2 ^ n : ℝ≥0∞) *
            ((M : ℝ≥0∞) * ENNReal.ofReal (((b - a) / (2 : ℝ) ^ n) ^ (q - p * βseq m))) := by
          simp
      _ = (M : ℝ≥0∞) * ENNReal.ofReal ((b - a) ^ (q - p * βseq m)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(q - 1 - p * βseq m))) ^ n := by
          have h2n : (2 ^ n : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]; simp
          rw [h2n, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_pow (by positivity), mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.div_rpow hL.le (by positivity), mul_div_left_comm,
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring_nf
  have hBC : ∀ m : ℕ, P (limsup (A m) atTop) = 0 := fun m ↦ by
    have hpβ_lt : p * βseq m < q - 1 := (lt_div_iff₀' hp).mp (hβ_lt m)
    have hlt_top : ∑' n, P (A m n) < ∞ := by
      calc ∑' n, P (A m n)
          ≤ ∑' n, ((M : ℝ≥0∞) * ENNReal.ofReal ((b - a) ^ (q - p * βseq m)) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(q - 1 - p * βseq m))) ^ n) :=
            tsum_le_tsum (hA_bound m)
        _ = (M : ℝ≥0∞) * ENNReal.ofReal ((b - a) ^ (q - p * βseq m)) *
              ∑' n, ENNReal.ofReal ((2 : ℝ) ^ (-(q - 1 - p * βseq m))) ^ n :=
            ENNReal.tsum_mul_left
        _ < ∞ := by
            refine ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) ?_
            rw [ENNReal.tsum_geometric]
            refine ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
              (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    exact measure_limsup_atTop_eq_zero hlt_top.ne
  let D : Set (Set.Icc a b) :=
    {t | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), t = dyadicPt hlt.le n k hk}
  have hD_dense : DenseRange ((↑) : D → Set.Icc a b) := by
    simpa [DenseRange, Subtype.range_coe] using dense_dyadicSet hlt
  have hD_di : IsDenseInducing ((↑) : D → Set.Icc a b) :=
    ⟨Topology.IsInducing.subtypeVal, hD_dense⟩
  have hD_ui : IsUniformInducing ((↑) : D → Set.Icc a b) := ⟨rfl⟩
  let G : Set Ω := (⋃ m : ℕ, limsup (A m) atTop)ᶜ
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    simp only [G, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    exact measure_iUnion_null hBC
  have hstep_good : ∀ ω ∈ G, ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, ∀ hk : k + 1 ≤ 2 ^ n,
      dist (X (dyadicPt hlt.le n (k + 1) hk) ω) (X (dyadicPt hlt.le n k (by omega)) ω) ≤ δ m n := by
    intro ω hω m
    have hnot_lim : ω ∉ limsup (A m) atTop := fun h ↦ hω (mem_iUnion.mpr ⟨m, h⟩)
    have hev : ∀ᶠ n in atTop, ω ∉ A m n := by
      simpa [limsup_eq_iInf_iSup_of_nat] using hnot_lim
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨n₀, fun n hn k hk ↦ ?_⟩
    have hnot : ω ∉ A m n := hn₀ n hn
    simp only [A, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hlt_ed := hnot ⟨k, hk⟩
    rw [edist_dist] at hlt_ed
    exact ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (div_pos hL (by positivity)) _)).mp
      hlt_ed).le
  have hUC : ∀ ω ∈ G, UniformContinuous (fun d : D ↦ X d.1 ω) := by
    intro ω hω
    obtain ⟨n₀, hstep⟩ := hstep_good ω hω 0
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    let C : ℝ := 1 + 2 / (1 - ((1 : ℝ) / 2) ^ (βseq 0))
    have htend : Tendsto (fun n : ℕ ↦ C * δ 0 n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : ((1 : ℝ) / 2) < 1))
      have h1 : Tendsto (δ 0) atTop (𝓝 0) := by
        have hcomp := (Real.continuous_rpow_const (hβ_pos 0).le).continuousAt.tendsto.comp h0
        simpa only [Function.comp_def, δ, Real.zero_rpow (hβ_pos 0).ne'] using hcomp
      simpa using tendsto_const_nhds.mul h1
    obtain ⟨n, hn_ge, hn_lt⟩ := ((eventually_ge_atTop n₀).and
      (htend.eventually (gt_mem_nhds hε))).exists
    refine ⟨(b - a) / (2 : ℝ) ^ n, div_pos hL (by positivity), ?_⟩
    intro u v huv
    exact (dyadic_chaining_bound hlt (hβ_pos 0) (fun t ↦ X t ω) hstep hn_ge u.2 v.2 huv).trans_lt
      hn_lt
  have hcont_ext : ∀ ω ∈ G, Continuous (hD_di.extend (fun d : D ↦ X d.1 ω)) := fun ω hω ↦
    hD_di.continuous_extend fun b' ↦
      CompleteSpace.complete (((cauchy_nhds (a := b')).comap' hD_ui.comap_uniformity.ge
        (hD_di.comap_nhds_neBot b')).map (hUC ω hω))
  classical
  let Y : Set.Icc a b → Ω → E := fun t ω ↦
    if ω ∈ G then hD_di.extend (fun d : D ↦ X d.1 ω) t else e₀
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    let dseq : ℕ → Set.Icc a b := fun m ↦
      dyadicPt hlt.le m (min (2 ^ m) ⌊((t : ℝ) - a) * (2 : ℝ) ^ m / (b - a)⌋₊)
        (Nat.min_le_left _ _)
    have hd_mem : ∀ m, dseq m ∈ D := fun m ↦ ⟨m, _, Nat.min_le_left _ _, rfl⟩
    have hd_dist : ∀ m, dist (dseq m) t ≤ (b - a) / (2 : ℝ) ^ m := dyadic_approx_dist hlt t
    have hd_tend : Tendsto dseq atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Tendsto (fun m : ℕ ↦ (b - a) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : ((1 : ℝ) / 2) < 1))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε))
      exact ⟨N, fun m hm ↦ (hd_dist m).trans_lt (hN m hm)⟩
    have hsum_lint : ∫⁻ ω, (∑' m : ℕ, edist (X (dseq m) ω) (X t ω) ^ p) ∂P < ∞ := by
      rw [lintegral_tsum (fun m ↦ (hX_meas (dseq m) t).pow_const p)]
      calc ∑' m : ℕ, ∫⁻ ω, edist (X (dseq m) ω) (X t ω) ^ p ∂P
          ≤ ∑' m : ℕ, ((M : ℝ≥0∞) * ENNReal.ofReal ((b - a) ^ q) *
              ENNReal.ofReal (((1 : ℝ) / 2) ^ q) ^ m) := by
            refine tsum_le_tsum fun m ↦ (hkol (dseq m) t).trans ?_
            rw [edist_dist, mul_assoc]
            refine mul_le_mul_right ?_ _
            rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by linarith),
              ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le q)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc dist (dseq m) t ^ q
                ≤ ((b - a) / (2 : ℝ) ^ m) ^ q :=
                  Real.rpow_le_rpow dist_nonneg (hd_dist m) (by linarith)
              _ = (b - a) ^ q * (((1 : ℝ) / 2) ^ q) ^ m := by
                  rw [Real.div_rpow hL.le (by positivity), div_eq_mul_inv,
                    ← Real.rpow_natCast (((1 : ℝ) / 2) ^ q) m,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
                    one_div, Real.inv_rpow (by norm_num),
                    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_natCast (2 : ℝ) m,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 1; congr 1; ring
        _ = (M : ℝ≥0∞) * ENNReal.ofReal ((b - a) ^ q) *
              ∑' m : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ q) ^ m := ENNReal.tsum_mul_left
        _ < ∞ := by
            refine ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) ?_
            rw [ENNReal.tsum_geometric]
            refine ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
              (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
    have hae_fin : ∀ᵐ ω ∂P, ∑' m : ℕ, edist (X (dseq m) ω) (X t ω) ^ p < ∞ :=
      ae_lt_top' (AEMeasurable.tsum fun m ↦ (hX_meas (dseq m) t).pow_const p)
        hsum_lint.ne
    filter_upwards [hG_ae, hae_fin] with ω hωG hωfin
    have hY_cont : Continuous (fun u ↦ Y u ω) := by
      have hfun : (fun u ↦ Y u ω) = hD_di.extend (fun d : D ↦ X d.1 ω) := by
        ext u; exact ite_eq_left_iff.mpr fun h ↦ absurd hωG h
      rw [hfun]; exact hcont_ext ω hωG
    have hY_eq_X : ∀ m, Y (dseq m) ω = X (dseq m) ω := fun m ↦ by
      have h1 : Y (dseq m) ω = hD_di.extend (fun d : D ↦ X d.1 ω) (dseq m) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hωG h
      rw [h1]
      exact hD_di.extend_eq ((hUC ω hωG).continuous) ⟨dseq m, hd_mem m⟩
    have htendY : Tendsto (fun m ↦ X (dseq m) ω) atTop (𝓝 (Y t ω)) := by
      have h1 : Tendsto (fun m ↦ Y (dseq m) ω) atTop (𝓝 (Y t ω)) :=
        hY_cont.continuousAt.tendsto.comp hd_tend
      simpa only [hY_eq_X] using h1
    have htend0 : Tendsto (fun m ↦ edist (X (dseq m) ω) (X t ω) ^ p) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hωfin.ne
    have htendX : Tendsto (fun m ↦ X (dseq m) ω) atTop (𝓝 (X t ω)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hpow := (ENNReal.continuous_rpow_const
        (y := 1 / p)).continuousAt.tendsto.comp htend0
      have h0 : (0 : ℝ≥0∞) ^ (1 / p) = 0 := ENNReal.zero_rpow_of_pos (div_pos one_pos hp)
      rw [h0] at hpow
      have hed : Tendsto (fun m ↦ edist (X (dseq m) ω) (X t ω)) atTop (𝓝 0) :=
        hpow.congr fun m ↦ by
          dsimp only [Function.comp_apply]
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed
      simpa only [Function.comp_def, ENNReal.toReal_zero, dist_edist] using hreal
    exact tendsto_nhds_unique htendX htendY
  · intro ω
    by_cases hω : ω ∈ G
    · have hfun : (fun u ↦ Y u ω) = hD_di.extend (fun d : D ↦ X d.1 ω) := by
        ext u; exact ite_eq_left_iff.mpr fun h ↦ absurd hω h
      rw [hfun]; exact hcont_ext ω hω
    · have hfun : (fun u ↦ Y u ω) = fun _ ↦ e₀ := by
        ext u; exact ite_eq_right_iff.mpr fun h ↦ absurd h hω
      rw [hfun]; exact continuous_const
  · intro ω β _hβ0 hβ_lt'
    by_cases hω : ω ∈ G
    · have hY_cont : Continuous (fun u ↦ Y u ω) := by
        have hfun : (fun u ↦ Y u ω) = hD_di.extend (fun d : D ↦ X d.1 ω) := by
          ext u; exact ite_eq_left_iff.mpr fun h ↦ absurd hω h
        rw [hfun]; exact hcont_ext ω hω
      have hY_eq_X : ∀ u ∈ D, Y u ω = X u ω := fun u hu ↦ by
        have h1 : Y u ω = hD_di.extend (fun d : D ↦ X d.1 ω) u :=
          ite_eq_left_iff.mpr fun h ↦ absurd hω h
        rw [h1]
        exact hD_di.extend_eq ((hUC ω hω).continuous) ⟨u, hu⟩
      have hdiff_pos : 0 < (q - 1) / p - (β : ℝ) := sub_pos.mpr hβ_lt'
      obtain ⟨m, hm⟩ := exists_nat_gt (((q - 1) / p) / ((q - 1) / p - (β : ℝ)))
      have hβ_le : (β : ℝ) ≤ βseq m := by
        have hpos_m : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        rw [show βseq m = ((m + 1 : ℝ) / (m + 2 : ℝ)) * ((q - 1) / p) by rfl,
          div_mul_eq_mul_div, le_div_iff₀ hpos_m]
        have hm1 : (q - 1) / p < (m : ℝ) * ((q - 1) / p - (β : ℝ)) :=
          (div_lt_iff₀ hdiff_pos).mp hm
        nlinarith
      obtain ⟨n₀, hstep⟩ := hstep_good ω hω m
      obtain ⟨Cₘ, hCₘ⟩ := holderWith_of_dyadic_step hlt (hβ_pos m) hY_cont hY_eq_X hstep
      have hdiam : ∀ s t : Set.Icc a b, edist s t ≤ ↑(Real.toNNReal (b - a)) := fun s t ↦ by
        rw [← ENNReal.ofReal_coe_nnreal (p := Real.toNNReal (b - a)),
          Real.coe_toNNReal (b - a) hL.le, edist_dist, Subtype.dist_eq, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_le]
        constructor <;> linarith [s.property.1, s.property.2, t.property.1, t.property.2]
      have hle_nn : β ≤ Real.toNNReal (βseq m) := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hβ_pos m).le]
        exact hβ_le
      exact ⟨_, hCₘ.of_le hdiam hle_nn⟩
    · have hfun : (fun u ↦ Y u ω) = fun _ ↦ e₀ := by
        ext u; exact ite_eq_right_iff.mpr fun h ↦ absurd h hω
      rw [hfun]
      exact ⟨0, HolderWith.const⟩

/-- **Kolmogorov–Chentsov Continuous Modification Theorem on `[a, b]`**: for `a ≤ b`, `0 < p`,
`1 < q`, and an arbitrary measure `P` on `Ω`, any stochastic process `X : Set.Icc a b → Ω → E`
valued in a complete metric space `E` with `P`-almost everywhere measurable pairwise extended
distances satisfying `∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q` admits a
modification `Y` with everywhere-continuous sample paths on `Set.Icc a b`. -/
theorem exists_continuous_modification_kolmogorov_Icc
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    {X : Set.Icc a b → Ω → E}
    (hX_meas : ∀ s t, AEMeasurable (fun ω ↦ edist (X s ω) (X t ω)) P)
    {M : ℝ≥0}
    (hkol : ∀ s t : Set.Icc a b,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) :
    ∃ Y : Set.Icc a b → Ω → E,
      (∀ t : Set.Icc a b, X t =ᵐ[P] Y t) ∧ (∀ ω : Ω, Continuous (fun t ↦ Y t ω)) := by
  obtain ⟨Y, hmod, hcont, _⟩ :=
    exists_holder_modification_kolmogorov_Icc hab hp hq hX_meas hkol
  exact ⟨Y, hmod, hcont⟩

/-- **Kolmogorov–Chentsov continuous modification theorem on `[0, T]`** under the `(4, 2)` moment
condition: specialization of `exists_continuous_modification_kolmogorov_Icc` to `[0, T]`
(`0 < T`) with `p = 4` and `q = 2`. -/
theorem exists_continuous_modification_kolmogorov_Icc_four_two
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {X : Set.Icc (0 : ℝ) T → Ω → E}
    (hX_meas : ∀ s t, AEMeasurable (fun ω ↦ edist (X s ω) (X t ω)) P)
    {M : ℝ≥0}
    (hkol : ∀ s t : Set.Icc (0 : ℝ) T,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) ∂P ≤ M * edist s t ^ (2 : ℝ)) :
    ∃ Y : Set.Icc (0 : ℝ) T → Ω → E,
      (∀ t : Set.Icc (0 : ℝ) T, X t =ᵐ[P] Y t) ∧ (∀ ω : Ω, Continuous (fun t ↦ Y t ω)) :=
  exists_continuous_modification_kolmogorov_Icc (p := 4) (q := 2)
    hT.le (by norm_num) (by norm_num) hX_meas hkol

example :
    ∃ Y : Set.Icc (0 : ℝ) 1 → Unit → ℝ,
      (∀ t : Set.Icc (0 : ℝ) 1, (fun _ : Unit ↦ (t : ℝ)) =ᵐ[Measure.dirac ()] Y t) ∧
      (∀ ω : Unit, Continuous (fun t ↦ Y t ω)) ∧
      (∀ (ω : Unit) (β : ℝ≥0), 0 < β → (β : ℝ) < (2 - 1) / 2 →
        ∃ C : ℝ≥0, HolderWith C β (fun t ↦ Y t ω)) := by
  let _ : MeasurableSpace Unit := ⊤
  have _ : MeasurableSingletonClass Unit := ⟨fun _ ↦ trivial⟩
  refine exists_holder_modification_kolmogorov_Icc (P := Measure.dirac ())
    (a := (0 : ℝ)) (b := 1) (p := 2) (q := 2) zero_le_one (by norm_num) (by norm_num)
    (fun _ _ ↦ aemeasurable_const) (M := 1) (fun s t ↦ ?_)
  rw [MeasureTheory.lintegral_dirac]
  simp [Subtype.edist_eq]

end KolmogorovChentsov

end PaperLib.ProbabilityTheory
