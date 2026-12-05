/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.CubeMomentCancel
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Atomic Discrete Hardy Spaces $H^p(\mathbb{Z}^N)$ ($0 < p \le 1$)

This module defines atomic decompositions, the discrete Hardy $p$-norm and quasi-norm, and the
quasi-Banach space `DiscreteAtomicHardy` on $\mathbb{Z}^N$ for $0 < p \le 1$, proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.DiscreteHardy.IsDiscreteAtomicDecomp`: $\ell^p$-summable representation of a
  lattice function as a series of discrete $(p, q, s)$-atoms.
* `PaperLib.DiscreteHardy.MemDiscreteAtomicHardy`: membership predicate for
  $H^p_{q,s}(\mathbb{Z}^N)$.
* `PaperLib.DiscreteHardy.eDiscreteHardyPNorm`,
  `PaperLib.DiscreteHardy.eDiscreteHardyQuasiNorm`: extended $p$-norm and $H^p$ quasi-norm.
* `PaperLib.DiscreteHardy.DiscreteAtomicHardy`: the complete metric space $H^p_{q,s}(\mathbb{Z}^N)$.

## Main results

* `PaperLib.DiscreteHardy.IsDiscreteAtomicDecomp.tsum_abs_rpow_le`: continuous $\ell^p$
  embedding $\sum_{k \in \mathbb{Z}^N} |f(k)|^p \le \sum_j |\lambda_j|^p$.
* `PaperLib.DiscreteHardy.IsDiscreteAtomicDecomp.tsum_eq_zero`: zero-mean conservation
  $\sum_{k \in \mathbb{Z}^N} f(k) = 0$.
* `PaperLib.DiscreteHardy.eDiscreteHardyPNorm_add_le`: subadditivity of the $p$-norm.
* `PaperLib.DiscreteHardy.eDiscreteHardyQuasiNorm_add_le`: quasi-triangle inequality with
  sharp constant $2^{1/p - 1}$ (and triangle inequality for $p = 1$).
* `PaperLib.DiscreteHardy.DiscreteAtomicHardy.instCompleteSpace`: completeness of
  `DiscreteAtomicHardy`.
* `PaperLib.DiscreteHardy.not_memDiscreteAtomicHardy_single`: the Kronecker delta does not
  belong to $H^p_{q,s}(\mathbb{Z}^N)$.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. **83** (1977), 569--645]
* [E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press, 1993, Chapter III]

## Tags

discrete Hardy space, atomic decomposition, quasi-Banach space, completeness, Kronecker delta
-/

public section

open Filter MeasureTheory Finset Topology
open scoped ENNReal

namespace PaperLib.DiscreteHardy

/-! ### Elementary `rpow` inequalities for $0 < p \le 1$ -/

private lemma rpow_add_le_of_le_one {p a b : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [Real.zero_rpow (ne_of_gt hp)]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hpow_pos : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hab_pos p
    have hu1 : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hv1 : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hu_nn : 0 ≤ a / (a + b) := div_nonneg ha (le_of_lt hab_pos)
    have hv_nn : 0 ≤ b / (a + b) := div_nonneg hb (le_of_lt hab_pos)
    have hu_rpow : a / (a + b) ≤ (a / (a + b)) ^ p := by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow (ne_of_gt hp)]
      · have ha_pos : 0 < a / (a + b) := div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hab_pos
        simpa using Real.rpow_le_rpow_of_exponent_ge ha_pos hu1 hp1
    have hv_rpow : b / (a + b) ≤ (b / (a + b)) ^ p := by
      by_cases hb0 : b = 0
      · simp [hb0, Real.zero_rpow (ne_of_gt hp)]
      · have hb_pos : 0 < b / (a + b) := div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hab_pos
        simpa using Real.rpow_le_rpow_of_exponent_ge hb_pos hv1 hp1
    rw [Real.div_rpow ha (le_of_lt hab_pos)] at hu_rpow
    rw [Real.div_rpow hb (le_of_lt hab_pos)] at hv_rpow
    have hsum1 : (1 : ℝ) ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
      calc
        (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [ne_of_gt hab_pos]
        _ ≤ a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := add_le_add hu_rpow hv_rpow
        _ = (a ^ p + b ^ p) / (a + b) ^ p := (add_div _ _ _).symm
    exact (one_le_div hpow_pos).mp hsum1

private lemma finset_sum_rpow_le_of_le_one {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, f i) ^ p ≤ ∑ i ∈ S, f i ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow (ne_of_gt hp)]
  | insert a S ha ihS =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS_nn : 0 ≤ ∑ i ∈ S, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact le_trans (rpow_add_le_of_le_one hp hp1 ha_nn hS_nn)
      (add_le_add le_rfl (ihS fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma add_rpow_le_two_rpow_sub_one {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ r ≤ (2 : ℝ) ^ (r - 1) * (x ^ r + y ^ r) := by
  have hconv := convexOn_rpow hr
  have hhalf : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hsum1 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  have hmid := hconv.2 hx hy hhalf hhalf hsum1
  simp only [smul_eq_mul] at hmid
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmid (le_of_lt h2r)
  have hl : (2 : ℝ) ^ r * (2⁻¹ * x + 2⁻¹ * y) ^ r = (x + y) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  have hrhs :
      (2 : ℝ) ^ r * (2⁻¹ * x ^ r + 2⁻¹ * y ^ r) = (2 : ℝ) ^ (r - 1) * (x ^ r + y ^ r) := by
    rw [show (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r * (2 : ℝ)⁻¹ by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one]]
    ring
  rw [← hl, ← hrhs]
  exact hmul

private lemma summable_of_le_one_rpow_summable {ι : Type*} {f : ι → ℝ} {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hf : Summable fun i => |f i| ^ p) :
    Summable (fun i => |f i|) ∧ (∑' i, |f i|) ^ p ≤ ∑' i, |f i| ^ p := by
  have hbound : ∀ S : Finset ι, (∑ i ∈ S, |f i|) ^ p ≤ ∑' i, |f i| ^ p := by
    intro S
    refine le_trans (finset_sum_rpow_le_of_le_one S (fun i => |f i|) hp hp1
      (fun _ _ => abs_nonneg _)) ?_
    exact hf.sum_le_tsum S (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_bd : ∀ S : Finset ι, ∑ i ∈ S, |f i| ≤ (∑' i, |f i| ^ p) ^ (1 / p) := by
    intro S
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
      (hbound S) (one_div_nonneg.mpr (le_of_lt hp))
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      mul_one_div_cancel (ne_of_gt hp), Real.rpow_one] at h1
  have hsumm : Summable fun i => |f i| :=
    summable_of_sum_le (fun _ => abs_nonneg _) hsum_bd
  have hle : ∑' i, |f i| ≤ (∑' i, |f i| ^ p) ^ (1 / p) :=
    hsumm.tsum_le_of_sum_le hsum_bd
  have htsum_nn : 0 ≤ ∑' i, |f i| ^ p := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hp_le : (∑' i, |f i|) ^ p ≤ ∑' i, |f i| ^ p := by
    have h1 := Real.rpow_le_rpow (tsum_nonneg fun _ => abs_nonneg _) hle (le_of_lt hp)
    rwa [← Real.rpow_mul htsum_nn, one_div_mul_cancel (ne_of_gt hp), Real.rpow_one] at h1
  exact ⟨hsumm, hp_le⟩

/-! ### Atomic decomposition predicate and extended quasi-norm -/

/-- An atomic $(p, q, s)$-decomposition of `f : (Fin N → ℤ) → ℝ`:
$f(k) = \sum_{j=0}^\infty \lambda_j a_j(k)$ pointwise with each $a_j$ a discrete
$(p, q, s)$-atom and $\sum_{j=0}^\infty |\lambda_j|^p < \infty$. -/
@[expose]
def IsDiscreteAtomicDecomp {N : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) (lam : ℕ → ℝ) (a : ℕ → (Fin N → ℤ) → ℝ) : Prop :=
  IsAdmissibleAtomParams N p q s ∧
  (∀ j, IsDiscreteHardyAtom p q s (a j)) ∧
  Summable (fun j => |lam j| ^ p) ∧
  (∀ k, Summable (fun j => lam j * a j k) ∧ f k = ∑' j, lam j * a j k)

/-- Membership in the atomic discrete Hardy space $H^p_{q,s}(\mathbb{Z}^N)$. -/
@[expose]
def MemDiscreteAtomicHardy {N : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) : Prop :=
  ∃ lam a, IsDiscreteAtomicDecomp p q s f lam a

/-- The extended $p$-norm $\inf \sum_j |\lambda_j|^p$ over all atomic $(p, q, s)$-decompositions
of `f`. -/
noncomputable def eDiscreteHardyPNorm {N : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℝ) (a : ℕ → (Fin N → ℤ) → ℝ) (_ : IsDiscreteAtomicDecomp p q s f lam a),
    ENNReal.ofReal (∑' j, |lam j| ^ p)

/-- The extended discrete Hardy quasi-norm
$\|f\|_{H^p_{q,s}(\mathbb{Z}^N)} = \bigl(\inf \sum_j |\lambda_j|^p\bigr)^{1/p}$. -/
noncomputable def eDiscreteHardyQuasiNorm {N : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) : ℝ≥0∞ :=
  (eDiscreteHardyPNorm p q s f) ^ (1 / p)

namespace IsDiscreteAtomicDecomp

variable {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {f : (Fin N → ℤ) → ℝ}
  {lam : ℕ → ℝ} {a : ℕ → (Fin N → ℤ) → ℝ}

lemma atom_abs_le_one (ha : IsDiscreteHardyAtom p q s (a 0)) (k : Fin N → ℤ) :
    |a 0 k| ≤ 1 := by
  rcases ha with ⟨Q, hQ⟩
  by_cases hk : k ∈ Q.toFinset
  · have hp := hQ.admissible.1
    have h1 := hQ.lp_sum_le_one
    have hle : |a 0 k| ^ p ≤ 1 := by
      have hk_le : |a 0 k| ^ p ≤ ∑ m ∈ Q.toFinset, |a 0 m| ^ p :=
        Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hk
      exact le_trans hk_le h1
    by_contra hgt
    push Not at hgt
    have : 1 < |a 0 k| ^ p := Real.one_lt_rpow hgt hp
    linarith
  · simp [hQ.eq_zero_of_notMem hk]

private lemma atom_tsum_abs_rpow_le_one {b : (Fin N → ℤ) → ℝ}
    (hb : IsDiscreteHardyAtom p q s b) :
    Summable (fun k => |b k| ^ p) ∧ ∑' k, |b k| ^ p ≤ 1 := by
  rcases hb with ⟨Q, hQ⟩
  have hp := hQ.admissible.1
  have hzero : ∀ k ∉ Q.toFinset, |b k| ^ p = 0 := fun k hk => by
    simp [hQ.eq_zero_of_notMem hk, Real.zero_rpow (ne_of_gt hp)]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum (s := Q.toFinset) hzero]
  exact hQ.lp_sum_le_one

private lemma atom_abs_le_one_general {b : (Fin N → ℤ) → ℝ}
    (hb : IsDiscreteHardyAtom p q s b) (k : Fin N → ℤ) : |b k| ≤ 1 := by
  rcases hb with ⟨Q, hQ⟩
  by_cases hk : k ∈ Q.toFinset
  · have hp := hQ.admissible.1
    have hle : |b k| ^ p ≤ 1 :=
      le_trans (Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hk)
        hQ.lp_sum_le_one
    by_contra hgt
    push Not at hgt
    have : 1 < |b k| ^ p := Real.one_lt_rpow hgt hp
    linarith
  · simp [hQ.eq_zero_of_notMem hk]

lemma summable_abs_lam (hf : IsDiscreteAtomicDecomp p q s f lam a) :
    Summable fun j => |lam j| :=
  (summable_of_le_one_rpow_summable hf.1.1 hf.1.2.1 hf.2.2.1).1

lemma summable_abs_pointwise (hf : IsDiscreteAtomicDecomp p q s f lam a) (k : Fin N → ℤ) :
    Summable fun j => |lam j * a j k| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hf.summable_abs_lam
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (atom_abs_le_one_general (hf.2.1 j) k)

private lemma decomp_finset_rpow_le (hf : IsDiscreteAtomicDecomp p q s f lam a)
    (S : Finset (Fin N → ℤ)) :
    ∑ k ∈ S, |f k| ^ p ≤ ∑' j, |lam j| ^ p := by
  have hp := hf.1.1
  have hp1 := hf.1.2.1
  have hS_lim : ∀ M : ℕ,
      ∑ k ∈ S, |∑ j ∈ Finset.range M, lam j * a j k| ^ p ≤ ∑' j, |lam j| ^ p := by
    intro M
    calc
      ∑ k ∈ S, |∑ j ∈ Finset.range M, lam j * a j k| ^ p
        ≤ ∑ k ∈ S, (∑ j ∈ Finset.range M, |lam j * a j k|) ^ p := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hp)
      _ ≤ ∑ k ∈ S, ∑ j ∈ Finset.range M, |lam j * a j k| ^ p := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact finset_sum_rpow_le_of_le_one _ _ hp hp1 (fun _ _ => abs_nonneg _)
      _ = ∑ j ∈ Finset.range M, |lam j| ^ p * ∑ k ∈ S, |a j k| ^ p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      _ ≤ ∑ j ∈ Finset.range M, |lam j| ^ p * 1 := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          rcases atom_tsum_abs_rpow_le_one (hf.2.1 j) with ⟨hsumm, hle⟩
          exact le_trans (hsumm.sum_le_tsum S (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hle
      _ = ∑ j ∈ Finset.range M, |lam j| ^ p := by simp
      _ ≤ ∑' j, |lam j| ^ p :=
          hf.2.2.1.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have htend :
      Tendsto (fun M => ∑ k ∈ S, |∑ j ∈ Finset.range M, lam j * a j k| ^ p)
        atTop (𝓝 (∑ k ∈ S, |f k| ^ p)) := by
    have hterm : ∀ k ∈ S, Tendsto (fun M => |∑ j ∈ Finset.range M, lam j * a j k| ^ p)
        atTop (𝓝 (|f k| ^ p)) := fun k _ => by
      have hk_tend := (hf.2.2.2 k).1.hasSum.tendsto_sum_nat
      rw [← (hf.2.2.2 k).2] at hk_tend
      exact (Continuous.rpow_const (continuous_abs.comp continuous_id)
        (fun _ => Or.inr (le_of_lt hp))).continuousAt.tendsto.comp hk_tend
    clear hS_lim
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ihS =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a (Finset.mem_insert_self a S)).add
        (ihS fun k hk => hterm k (Finset.mem_insert_of_mem hk))
  exact le_of_tendsto htend (Eventually.of_forall hS_lim)

lemma summable_abs_rpow (hf : IsDiscreteAtomicDecomp p q s f lam a) :
    Summable fun k => |f k| ^ p :=
  summable_of_sum_le (c := ∑' j, |lam j| ^ p)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (decomp_finset_rpow_le hf)

lemma tsum_abs_rpow_le (hf : IsDiscreteAtomicDecomp p q s f lam a) :
    ∑' k, |f k| ^ p ≤ ∑' j, |lam j| ^ p :=
  hf.summable_abs_rpow.tsum_le_of_sum_le (decomp_finset_rpow_le hf)

lemma summable_abs (hf : IsDiscreteAtomicDecomp p q s f lam a) :
    Summable fun k => |f k| :=
  (summable_of_le_one_rpow_summable hf.1.1 hf.1.2.1 hf.summable_abs_rpow).1

lemma summable (hf : IsDiscreteAtomicDecomp p q s f lam a) : Summable f :=
  hf.summable_abs.of_abs

lemma tsum_eq_zero (hf : IsDiscreteAtomicDecomp p q s f lam a) :
    ∑' k, f k = 0 := by
  have hp := hf.1.1
  have hp1 := hf.1.2.1
  have hprod_abs : Summable fun p' : (Fin N → ℤ) × ℕ => |lam p'.2 * a p'.2 p'.1| := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    constructor
    · intro k
      exact hf.summable_abs_pointwise k
    · have hswap :
          Summable fun p' : ℕ × (Fin N → ℤ) => |lam p'.1 * a p'.1 p'.2| := by
        rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
        constructor
        · intro j
          rcases hf.2.1 j with ⟨Q, hQ⟩
          have hzero : ∀ k ∉ Q.toFinset, |lam j * a j k| = 0 := fun k hk => by
            simp [hQ.eq_zero_of_notMem hk]
          exact summable_of_ne_finset_zero hzero
        · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
            (fun j => ?_) hf.summable_abs_lam
          rcases hf.2.1 j with ⟨Q, hQ⟩
          have hzero : ∀ k ∉ Q.toFinset, |lam j * a j k| = 0 := fun k hk => by
            simp [hQ.eq_zero_of_notMem hk]
          rw [tsum_eq_sum (s := Q.toFinset) hzero]
          calc
            ∑ k ∈ Q.toFinset, |lam j * a j k|
              = |lam j| * ∑ k ∈ Q.toFinset, |a j k| := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ |lam j| * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hpow : (∑ k ∈ Q.toFinset, |a j k|) ^ p ≤ 1 :=
                  le_trans (finset_sum_rpow_le_of_le_one Q.toFinset (fun k => |a j k|) hp hp1
                    (fun _ _ => abs_nonneg _)) hQ.lp_sum_le_one
                by_contra hgt
                push Not at hgt
                have : 1 < (∑ k ∈ Q.toFinset, |a j k|) ^ p := Real.one_lt_rpow hgt hp
                linarith
            _ = |lam j| := mul_one _
      have hswap' := (Equiv.prodComm (Fin N → ℤ) ℕ).summable_iff.mpr hswap
      exact ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hswap').2
  have hprod_summ :
      Summable (Function.uncurry fun (j : ℕ) (k : Fin N → ℤ) => lam j * a j k) :=
    ((Equiv.prodComm ℕ (Fin N → ℤ)).summable_iff.mpr hprod_abs).of_abs
  calc
    ∑' k : Fin N → ℤ, f k
      = ∑' k : Fin N → ℤ, ∑' j : ℕ, lam j * a j k := tsum_congr fun k => (hf.2.2.2 k).2
    _ = ∑' j : ℕ, ∑' k : Fin N → ℤ, lam j * a j k :=
        hprod_summ.tsum_comm'
          (fun j => by
            rcases hf.2.1 j with ⟨Q, hQ⟩
            exact summable_of_ne_finset_zero (s := Q.toFinset)
              fun k hk => by simp [hQ.eq_zero_of_notMem hk])
          (fun k => (hf.2.2.2 k).1)
    _ = 0 := by
      have h0 : ∀ j : ℕ, ∑' k : Fin N → ℤ, lam j * a j k = 0 := fun j => by
        rcases hf.2.1 j with ⟨Q, hQ⟩
        have hzero : ∀ k ∉ Q.toFinset, lam j * a j k = 0 := fun k hk => by
          simp [hQ.eq_zero_of_notMem hk]
        rw [tsum_eq_sum (s := Q.toFinset) hzero, ← Finset.mul_sum]
        have hmom := hQ.moment_eq_zero (P := 1) (by simp)
        simp only [discretePolyEval_apply, map_one, mul_one] at hmom
        rw [hmom, mul_zero]
      simp [h0]

lemma neg (hf : IsDiscreteAtomicDecomp p q s f lam a) :
    IsDiscreteAtomicDecomp p q s (-f) (-lam) a :=
  ⟨hf.1, hf.2.1, by simpa using hf.2.2.1, fun k =>
    ⟨(hf.2.2.2 k).1.neg.congr fun j => by dsimp; ring, by
      simp [(hf.2.2.2 k).2, tsum_neg]⟩⟩

lemma const_smul (hf : IsDiscreteAtomicDecomp p q s f lam a) (c : ℝ) :
    IsDiscreteAtomicDecomp p q s (c • f) (fun j => c * lam j) a := by
  refine ⟨hf.1, hf.2.1, ?_, fun k => ⟨?_, ?_⟩⟩
  · have heq : (fun j => |c * lam j| ^ p) = fun j => |c| ^ p * |lam j| ^ p := by
      ext j; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq]
    exact hf.2.2.1.mul_left _
  · exact ((hf.2.2.2 k).1.mul_left c).congr fun j => by ring
  · simp only [Pi.smul_apply, smul_eq_mul, (hf.2.2.2 k).2, ← tsum_mul_left]
    refine tsum_congr fun j => by ring

private lemma even_odd_summable_of {u : ℕ → ℝ} (hu₀ : Summable (fun j => u (2 * j)))
    (hu₁ : Summable (fun j => u (2 * j + 1))) :
    Summable u ∧ ∑' n, u n = (∑' j, u (2 * j)) + ∑' j, u (2 * j + 1) := by
  let v : ℕ ⊕ ℕ → ℝ := fun n => match n with | Sum.inl j => u (2 * j) | Sum.inr j => u (2 * j + 1)
  have hv_eq : v = u ∘ Equiv.natSumNatEquivNat := by
    ext x; cases x <;> rfl
  have hsum : Summable (u ∘ Equiv.natSumNatEquivNat) := by
    rw [← hv_eq]
    exact Summable.sum v hu₀ hu₁
  have hu : Summable u := Equiv.natSumNatEquivNat.summable_iff.mp hsum
  exact ⟨hu, (tsum_even_add_odd hu₀ hu₁).symm⟩

private def pairInterleave {α : Type*} (x y : ℕ → α) (j : ℕ) : α :=
  if Even j then x (j / 2) else y (j / 2)

private lemma pairInterleave_two_mul {α : Type*} (x y : ℕ → α) (j : ℕ) :
    pairInterleave x y (2 * j) = x j := by
  dsimp [pairInterleave]
  have h1 : Even (2 * j) := ⟨j, by omega⟩
  have h2 : (2 * j) / 2 = j := by omega
  simp [h1, h2]

private lemma pairInterleave_two_mul_add_one {α : Type*} (x y : ℕ → α) (j : ℕ) :
    pairInterleave x y (2 * j + 1) = y j := by
  dsimp [pairInterleave]
  have h1 : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [h1, h2]

lemma add {g : (Fin N → ℤ) → ℝ} {lam₂ : ℕ → ℝ} {a₂ : ℕ → (Fin N → ℤ) → ℝ}
    (hf : IsDiscreteAtomicDecomp p q s f lam a) (hg : IsDiscreteAtomicDecomp p q s g lam₂ a₂) :
    IsDiscreteAtomicDecomp p q s (f + g)
      (fun j => if Even j then lam (j / 2) else lam₂ (j / 2))
      (fun j => if Even j then a (j / 2) else a₂ (j / 2)) := by
  change IsDiscreteAtomicDecomp p q s (f + g) (pairInterleave lam lam₂) (pairInterleave a a₂)
  refine ⟨hf.1, fun j => ?_, ?_, fun k => ?_⟩
  · dsimp [pairInterleave]
    split_ifs
    · exact hf.2.1 _
    · exact hg.2.1 _
  · have h0 : Summable fun j => |pairInterleave lam lam₂ (2 * j)| ^ p :=
      hf.2.2.1.congr fun j => by rw [pairInterleave_two_mul]
    have h1 : Summable fun j => |pairInterleave lam lam₂ (2 * j + 1)| ^ p :=
      hg.2.2.1.congr fun j => by rw [pairInterleave_two_mul_add_one]
    exact (even_odd_summable_of
      (u := fun j => |pairInterleave lam lam₂ j| ^ p) h0 h1).1
  · have h0s : Summable fun j => pairInterleave lam lam₂ (2 * j) * pairInterleave a a₂ (2 * j) k :=
      (hf.2.2.2 k).1.congr fun j => by rw [pairInterleave_two_mul, pairInterleave_two_mul]
    have h1s :
        Summable fun j =>
          pairInterleave lam lam₂ (2 * j + 1) * pairInterleave a a₂ (2 * j + 1) k :=
      (hg.2.2.2 k).1.congr fun j => by
        rw [pairInterleave_two_mul_add_one, pairInterleave_two_mul_add_one]
    rcases even_odd_summable_of
      (u := fun j => pairInterleave lam lam₂ j * pairInterleave a a₂ j k) h0s h1s with
      ⟨hsumm, htsum⟩
    refine ⟨hsumm, ?_⟩
    have h0eq :
        (∑' j, pairInterleave lam lam₂ (2 * j) * pairInterleave a a₂ (2 * j) k) =
          ∑' j, lam j * a j k :=
      tsum_congr fun j => by rw [pairInterleave_two_mul, pairInterleave_two_mul]
    have h1eq :
        (∑' j, pairInterleave lam lam₂ (2 * j + 1) * pairInterleave a a₂ (2 * j + 1) k) =
          ∑' j, lam₂ j * a₂ j k :=
      tsum_congr fun j => by rw [pairInterleave_two_mul_add_one, pairInterleave_two_mul_add_one]
    rw [Pi.add_apply, (hf.2.2.2 k).2, (hg.2.2.2 k).2, htsum, h0eq, h1eq]

end IsDiscreteAtomicDecomp

/-! ### Membership, norms, and quasi-norm bounds -/

namespace MemDiscreteAtomicHardy

variable {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {f g : (Fin N → ℤ) → ℝ}

lemma of_atom {a : (Fin N → ℤ) → ℝ} (ha : IsDiscreteHardyAtom p q s a) :
    MemDiscreteAtomicHardy p q s a := by
  rcases ha with ⟨Q, hQ⟩
  let lam : ℕ → ℝ := fun j => if j = 0 then 1 else 0
  let atoms : ℕ → (Fin N → ℤ) → ℝ := fun j => if j = 0 then a else 0
  refine ⟨lam, atoms, hQ.admissible, fun j => ?_, ?_, fun k => ?_⟩
  · dsimp [atoms]; split_ifs
    · exact ⟨Q, hQ⟩
    · exact isDiscreteHardyAtom_zero hQ.admissible
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    simp [lam, hj0, Real.zero_rpow (ne_of_gt hQ.admissible.1)]
  · refine ⟨summable_of_ne_finset_zero (s := {0}) fun j hj => by
        have hj0 : j ≠ 0 := by simpa using hj
        simp [lam, hj0], ?_⟩
    rw [tsum_eq_single 0 (fun j hj => by simp [lam, hj])]
    simp [lam, atoms]

lemma zero (hadm : IsAdmissibleAtomParams N p q s) :
    MemDiscreteAtomicHardy p q s (0 : (Fin N → ℤ) → ℝ) :=
  of_atom (isDiscreteHardyAtom_zero hadm)

lemma neg (hf : MemDiscreteAtomicHardy p q s f) :
    MemDiscreteAtomicHardy p q s (-f) :=
  let ⟨lam, a, h⟩ := hf; ⟨-lam, a, h.neg⟩

lemma const_smul (hf : MemDiscreteAtomicHardy p q s f) (c : ℝ) :
    MemDiscreteAtomicHardy p q s (c • f) :=
  let ⟨lam, a, h⟩ := hf; ⟨fun j => c * lam j, a, h.const_smul c⟩

lemma add (hf : MemDiscreteAtomicHardy p q s f) (hg : MemDiscreteAtomicHardy p q s g) :
    MemDiscreteAtomicHardy p q s (f + g) :=
  let ⟨_, _, h₁⟩ := hf
  let ⟨_, _, h₂⟩ := hg
  ⟨_, _, h₁.add h₂⟩

lemma sub (hf : MemDiscreteAtomicHardy p q s f) (hg : MemDiscreteAtomicHardy p q s g) :
    MemDiscreteAtomicHardy p q s (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma summable_abs_rpow (hf : MemDiscreteAtomicHardy p q s f) :
    Summable fun k => |f k| ^ p :=
  let ⟨_, _, h⟩ := hf; h.summable_abs_rpow

lemma summable (hf : MemDiscreteAtomicHardy p q s f) : Summable f :=
  let ⟨_, _, h⟩ := hf; h.summable

lemma tsum_eq_zero (hf : MemDiscreteAtomicHardy p q s f) : ∑' k, f k = 0 :=
  let ⟨_, _, h⟩ := hf; h.tsum_eq_zero

lemma mono_exponent {q₁ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hpq₁ : ENNReal.ofReal p < q₁)
    (hq : q₁ ≤ q) (hf : MemDiscreteAtomicHardy p q s f) :
    MemDiscreteAtomicHardy p q₁ s f := by
  rcases hf with ⟨lam, a, hadm, ha, hsum, hpt⟩
  refine ⟨lam, a, hadm.mono_exponent hq₁ hpq₁, fun j => ?_, hsum, hpt⟩
  rcases ha j with ⟨Q, hQ⟩
  exact ⟨Q, hQ.mono_exponent hq₁ hpq₁ hq⟩

lemma mono_moment {s₁ : ℕ} (hs₁ : criticalMomentOrder N p ≤ s₁) (hs : s₁ ≤ s)
    (hf : MemDiscreteAtomicHardy p q s f) :
    MemDiscreteAtomicHardy p q s₁ f := by
  rcases hf with ⟨lam, a, hadm, ha, hsum, hpt⟩
  refine ⟨lam, a, ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hs₁⟩, fun j => ?_, hsum, hpt⟩
  rcases ha j with ⟨Q, hQ⟩
  exact ⟨Q, hQ.mono_moment hs₁ hs⟩

end MemDiscreteAtomicHardy

lemma eDiscreteHardyPNorm_zero {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) :
    eDiscreteHardyPNorm p q s (0 : (Fin N → ℤ) → ℝ) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf₂_le_of_le (fun _ => (0 : ℝ)) (fun _ => (0 : (Fin N → ℤ) → ℝ)) ?_
  have hdec : IsDiscreteAtomicDecomp p q s (0 : (Fin N → ℤ) → ℝ)
      (fun _ => (0 : ℝ)) (fun _ => (0 : (Fin N → ℤ) → ℝ)) :=
    ⟨hadm, fun _ => isDiscreteHardyAtom_zero hadm,
      by simp [Real.zero_rpow (ne_of_gt hadm.1)], fun k => ⟨by simp, by simp⟩⟩
  refine iInf_le_of_le hdec ?_
  simp [Real.zero_rpow (ne_of_gt hadm.1)]

lemma eDiscreteHardyPNorm_lt_top {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin N → ℤ) → ℝ} (hf : MemDiscreteAtomicHardy p q s f) :
    eDiscreteHardyPNorm p q s f < ⊤ := by
  rcases hf with ⟨lam, a, hdec⟩
  exact lt_of_le_of_lt (iInf₂_le_of_le lam a (iInf_le _ hdec)) ENNReal.ofReal_lt_top

lemma eDiscreteHardyPNorm_le_of_decomp {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin N → ℤ) → ℝ} {lam : ℕ → ℝ} {a : ℕ → (Fin N → ℤ) → ℝ}
    (hdec : IsDiscreteAtomicDecomp p q s f lam a) :
    eDiscreteHardyPNorm p q s f ≤ ENNReal.ofReal (∑' j, |lam j| ^ p) :=
  iInf₂_le_of_le lam a (iInf_le _ hdec)

lemma le_eDiscreteHardyPNorm {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin N → ℤ) → ℝ} {c : ℝ≥0∞}
    (hc : ∀ lam a, IsDiscreteAtomicDecomp p q s f lam a →
      c ≤ ENNReal.ofReal (∑' j, |lam j| ^ p)) :
    c ≤ eDiscreteHardyPNorm p q s f :=
  le_iInf₂ fun lam a => le_iInf (hc lam a)

lemma eDiscreteHardyPNorm_neg {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (f : (Fin N → ℤ) → ℝ) :
    eDiscreteHardyPNorm p q s (-f) = eDiscreteHardyPNorm p q s f := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun lam a => le_iInf fun hdec => ?_
    refine iInf₂_le_of_le (-lam) a (iInf_le_of_le hdec.neg ?_)
    simp
  · refine le_iInf₂ fun lam a => le_iInf fun hdec => ?_
    have hneg : IsDiscreteAtomicDecomp p q s f (-lam) a := by
      simpa [neg_neg] using hdec.neg
    refine iInf₂_le_of_le (-lam) a (iInf_le_of_le hneg ?_)
    simp

lemma eDiscreteHardyPNorm_add_le {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (f g : (Fin N → ℤ) → ℝ) :
    eDiscreteHardyPNorm p q s (f + g) ≤
      eDiscreteHardyPNorm p q s f + eDiscreteHardyPNorm p q s g := by
  by_cases hf : MemDiscreteAtomicHardy p q s f
  · by_cases hg : MemDiscreteAtomicHardy p q s g
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hf_lt := eDiscreteHardyPNorm_lt_top hf
      have hg_lt := eDiscreteHardyPNorm_lt_top hg
      have hlt1 : eDiscreteHardyPNorm p q s f <
          eDiscreteHardyPNorm p q s f + ENNReal.ofReal ((ε : ℝ) / 2) :=
        ENNReal.lt_add_right (ne_of_lt hf_lt) (by positivity)
      have hlt2 : eDiscreteHardyPNorm p q s g <
          eDiscreteHardyPNorm p q s g + ENNReal.ofReal ((ε : ℝ) / 2) :=
        ENNReal.lt_add_right (ne_of_lt hg_lt) (by positivity)
      rcases iInf_lt_iff.mp hlt1 with ⟨lam₁, h1⟩
      rcases iInf_lt_iff.mp h1 with ⟨a₁, h1'⟩
      rcases iInf_lt_iff.mp h1' with ⟨hdec₁, hbd₁⟩
      rcases iInf_lt_iff.mp hlt2 with ⟨lam₂, h2⟩
      rcases iInf_lt_iff.mp h2 with ⟨a₂, h2'⟩
      rcases iInf_lt_iff.mp h2' with ⟨hdec₂, hbd₂⟩
      have hadd := hdec₁.add hdec₂
      refine le_trans (iInf₂_le_of_le _ _ (iInf_le _ hadd)) ?_
      have h0 :
          (fun j =>
              |if Even (2 * j) then lam₁ ((2 * j) / 2) else lam₂ ((2 * j) / 2)| ^ p) =
            fun j => |lam₁ j| ^ p := by
        ext j; simp
      have h1_odd :
          (fun j =>
              |if Even (2 * j + 1) then lam₁ ((2 * j + 1) / 2) else lam₂ ((2 * j + 1) / 2)| ^ p) =
            fun j => |lam₂ j| ^ p := by
        ext j
        have hnot : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
        simp [hnot, Nat.add_div]
      have htsum_eq :
          ∑' j : ℕ, |if Even j then lam₁ (j / 2) else lam₂ (j / 2)| ^ p =
            (∑' j, |lam₁ j| ^ p) + ∑' j, |lam₂ j| ^ p := by
        have h' := IsDiscreteAtomicDecomp.even_odd_summable_of
          (u := fun j => |if Even j then lam₁ (j / 2) else lam₂ (j / 2)| ^ p)
          (h0.symm ▸ hdec₁.2.2.1) (h1_odd.symm ▸ hdec₂.2.2.1)
        rw [h'.2, h0, h1_odd]
      rw [htsum_eq, ENNReal.ofReal_add (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      have hhalf : ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) =
          (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_coe_nnreal]
      calc
        ENNReal.ofReal (∑' j, |lam₁ j| ^ p) + ENNReal.ofReal (∑' j, |lam₂ j| ^ p)
          ≤ (eDiscreteHardyPNorm p q s f + ENNReal.ofReal ((ε : ℝ) / 2)) +
              (eDiscreteHardyPNorm p q s g + ENNReal.ofReal ((ε : ℝ) / 2)) :=
            add_le_add (le_of_lt hbd₁) (le_of_lt hbd₂)
        _ = eDiscreteHardyPNorm p q s f + eDiscreteHardyPNorm p q s g + (ε : ℝ≥0∞) := by
            rw [← hhalf]; ring
    · have htop : eDiscreteHardyPNorm p q s g = ⊤ := by
        simp [eDiscreteHardyPNorm, show ∀ lam a, ¬ IsDiscreteAtomicDecomp p q s g lam a from
          fun lam a h => hg ⟨lam, a, h⟩]
      simp [htop]
  · have htop : eDiscreteHardyPNorm p q s f = ⊤ := by
      simp [eDiscreteHardyPNorm, show ∀ lam a, ¬ IsDiscreteAtomicDecomp p q s f lam a from
        fun lam a h => hf ⟨lam, a, h⟩]
    simp [htop]

lemma eDiscreteHardyPNorm_const_smul {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) (c : ℝ) (f : (Fin N → ℤ) → ℝ) :
    eDiscreteHardyPNorm p q s (c • f) = ENNReal.ofReal (|c| ^ p) * eDiscreteHardyPNorm p q s f := by
  by_cases hc : c = 0
  · subst hc
    simp [Real.zero_rpow (ne_of_gt hadm.1), eDiscreteHardyPNorm_zero hadm]
  · have hcp_pos : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
    refine le_antisymm ?_ ?_
    · rw [mul_comm (ENNReal.ofReal (|c| ^ p)),
        ← ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hcp_pos)))
          (Or.inl ENNReal.ofReal_ne_top)]
      refine le_iInf₂ fun lam a => le_iInf fun hdec => ?_
      have hinf : eDiscreteHardyPNorm p q s (c • f) ≤
          ENNReal.ofReal (∑' j, |c * lam j| ^ p) :=
        iInf_le_of_le (fun j => c * lam j) (iInf_le_of_le a (iInf_le _ (hdec.const_smul c)))
      refine le_trans (ENNReal.div_le_div_right hinf (ENNReal.ofReal (|c| ^ p))) (le_of_eq ?_)
      have heq :
          ∑' j, |c * lam j| ^ p = |c| ^ p * ∑' j, |lam j| ^ p := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [heq, ENNReal.ofReal_mul (le_of_lt hcp_pos), mul_comm,
        ENNReal.mul_div_cancel_right (ne_of_gt (ENNReal.ofReal_pos.mpr hcp_pos))
          ENNReal.ofReal_ne_top]
    · refine le_iInf₂ fun lam a => le_iInf fun hdec => ?_
      have hinv : IsDiscreteAtomicDecomp p q s f (fun j => c⁻¹ * lam j) a := by
        have := hdec.const_smul c⁻¹
        simpa [inv_smul_smul₀ hc] using this
      have hinf : eDiscreteHardyPNorm p q s f ≤
          ENNReal.ofReal (∑' j, |c⁻¹ * lam j| ^ p) :=
        iInf_le_of_le (fun j => c⁻¹ * lam j) (iInf_le_of_le a (iInf_le _ hinv))
      have h1 := mul_le_mul_of_nonneg_left hinf
        (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (|c| ^ p))
      refine le_trans h1 ?_
      have heq : |c| ^ p * ∑' j, |c⁻¹ * lam j| ^ p = ∑' j, |lam j| ^ p := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_assoc,
          ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_inv,
          mul_inv_cancel₀ (abs_ne_zero.mpr hc), Real.one_rpow, one_mul]
      rw [← ENNReal.ofReal_mul (le_of_lt hcp_pos), heq]

lemma tsum_abs_rpow_le_eDiscreteHardyPNorm {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin N → ℤ) → ℝ} (_hf : MemDiscreteAtomicHardy p q s f) :
    ENNReal.ofReal (∑' k, |f k| ^ p) ≤ eDiscreteHardyPNorm p q s f := by
  refine le_iInf₂ fun lam a => le_iInf fun hdec => ?_
  exact ENNReal.ofReal_le_ofReal hdec.tsum_abs_rpow_le

lemma eDiscreteHardyPNorm_eq_zero_iff {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) {f : (Fin N → ℤ) → ℝ} :
    eDiscreteHardyPNorm p q s f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hf : MemDiscreteAtomicHardy p q s f := by
      by_contra hnot
      have htop : eDiscreteHardyPNorm p q s f = ⊤ := by
        simp [eDiscreteHardyPNorm, show ∀ lam a, ¬ IsDiscreteAtomicDecomp p q s f lam a from
          fun lam a h => hnot ⟨lam, a, h⟩]
      simp [htop] at h0
    have hle := tsum_abs_rpow_le_eDiscreteHardyPNorm hf
    rw [h0, le_zero_iff, ENNReal.ofReal_eq_zero] at hle
    have htsum0 : ∑' k, |f k| ^ p = 0 :=
      le_antisymm hle (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    ext k
    have hk_le : |f k| ^ p ≤ 0 := by
      calc
        |f k| ^ p ≤ ∑' m, |f m| ^ p :=
          hf.summable_abs_rpow.le_tsum k (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        _ = 0 := htsum0
    have hk0 : |f k| ^ p = 0 :=
      le_antisymm hk_le (Real.rpow_nonneg (abs_nonneg _) _)
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (ne_of_gt hadm.1)).mp hk0)
  · rintro rfl
    exact eDiscreteHardyPNorm_zero hadm

lemma eDiscreteHardyQuasiNorm_add_le {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) (f g : (Fin N → ℤ) → ℝ) :
    eDiscreteHardyQuasiNorm p q s (f + g) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1)) *
        (eDiscreteHardyQuasiNorm p q s f + eDiscreteHardyQuasiNorm p q s g) := by
  by_cases hf : MemDiscreteAtomicHardy p q s f
  · by_cases hg : MemDiscreteAtomicHardy p q s g
    · have hf_lt := eDiscreteHardyPNorm_lt_top hf
      have hg_lt := eDiscreteHardyPNorm_lt_top hg
      have hadd_lt := eDiscreteHardyPNorm_lt_top (hf.add hg)
      have hp := hadm.1
      have hp1 := hadm.2.1
      have hr : 1 ≤ 1 / p := one_le_one_div hp hp1
      have hle := eDiscreteHardyPNorm_add_le (p := p) (q := q) (s := s) f g
      have hle_real :
          (eDiscreteHardyPNorm p q s (f + g)).toReal ≤
            (eDiscreteHardyPNorm p q s f).toReal + (eDiscreteHardyPNorm p q s g).toReal := by
        rw [← ENNReal.toReal_add (ne_of_lt hf_lt) (ne_of_lt hg_lt)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_of_lt hf_lt, ne_of_lt hg_lt⟩) hle
      have hpow :
          ((eDiscreteHardyPNorm p q s (f + g)).toReal) ^ (1 / p) ≤
            (2 : ℝ) ^ (1 / p - 1) *
              (((eDiscreteHardyPNorm p q s f).toReal) ^ (1 / p) +
                ((eDiscreteHardyPNorm p q s g).toReal) ^ (1 / p)) := by
        calc
          ((eDiscreteHardyPNorm p q s (f + g)).toReal) ^ (1 / p)
            ≤ ((eDiscreteHardyPNorm p q s f).toReal +
                (eDiscreteHardyPNorm p q s g).toReal) ^ (1 / p) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg hle_real (by positivity)
          _ ≤ (2 : ℝ) ^ (1 / p - 1) *
                (((eDiscreteHardyPNorm p q s f).toReal) ^ (1 / p) +
                  ((eDiscreteHardyPNorm p q s g).toReal) ^ (1 / p)) :=
              add_rpow_le_two_rpow_sub_one hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      dsimp [eDiscreteHardyQuasiNorm]
      rw [← ENNReal.ofReal_toReal (ne_of_lt hadd_lt),
        ← ENNReal.ofReal_toReal (ne_of_lt hf_lt),
        ← ENNReal.ofReal_toReal (ne_of_lt hg_lt),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr (le_of_lt hp)),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr (le_of_lt hp)),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr (le_of_lt hp)),
        ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hpow
    · have htop : eDiscreteHardyPNorm p q s g = ⊤ := by
        simp [eDiscreteHardyPNorm, show ∀ lam a, ¬ IsDiscreteAtomicDecomp p q s g lam a from
          fun lam a h => hg ⟨lam, a, h⟩]
      have hp := hadm.1
      have hpos : (0 : ℝ) < 1 / p := by positivity
      have h2pos : ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1)) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
      dsimp [eDiscreteHardyQuasiNorm]
      rw [htop, ENNReal.top_rpow_of_pos hpos, add_top, ENNReal.mul_top h2pos]
      exact le_top
  · have htop : eDiscreteHardyPNorm p q s f = ⊤ := by
      simp [eDiscreteHardyPNorm, show ∀ lam a, ¬ IsDiscreteAtomicDecomp p q s f lam a from
        fun lam a h => hf ⟨lam, a, h⟩]
    have hp := hadm.1
    have hpos : (0 : ℝ) < 1 / p := by positivity
    have h2pos : ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    dsimp [eDiscreteHardyQuasiNorm]
    rw [htop, ENNReal.top_rpow_of_pos hpos, top_add, ENNReal.mul_top h2pos]
    exact le_top

lemma eDiscreteHardyQuasiNorm_one_add_le {N : ℕ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N 1 q s) (f g : (Fin N → ℤ) → ℝ) :
    eDiscreteHardyQuasiNorm 1 q s (f + g) ≤
      eDiscreteHardyQuasiNorm 1 q s f + eDiscreteHardyQuasiNorm 1 q s g := by
  simpa using eDiscreteHardyQuasiNorm_add_le hadm f g

/-! ### Complete quasi-Banach space `DiscreteAtomicHardy` -/

/-- The atomic discrete Hardy space $H^p_{q,s}(\mathbb{Z}^N)$ equipped with the complete
$p$-metric $d_p(f, g) = \inf \sum_j |\lambda_j|^p$ and quasi-norm $\|f\|_{H^p_{q,s}}$. -/
@[ext]
structure DiscreteAtomicHardy (N : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (hadm : IsAdmissibleAtomParams N p q s) where
  /-- The underlying lattice function on $\mathbb{Z}^N$. -/
  toFun : (Fin N → ℤ) → ℝ
  /-- Proof that `toFun` admits an $\ell^p$-summable $(p, q, s)$-atomic decomposition. -/
  mem : MemDiscreteAtomicHardy p q s toFun

namespace DiscreteAtomicHardy

variable {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {hadm : IsAdmissibleAtomParams N p q s}

instance : CoeFun (DiscreteAtomicHardy N p q s hadm) (fun _ => (Fin N → ℤ) → ℝ) where
  coe f := f.toFun

instance : Zero (DiscreteAtomicHardy N p q s hadm) where
  zero := ⟨0, MemDiscreteAtomicHardy.zero hadm⟩

instance : Add (DiscreteAtomicHardy N p q s hadm) where
  add f g := ⟨f.toFun + g.toFun, f.mem.add g.mem⟩

instance : Neg (DiscreteAtomicHardy N p q s hadm) where
  neg f := ⟨-f.toFun, f.mem.neg⟩

instance : Sub (DiscreteAtomicHardy N p q s hadm) where
  sub f g := ⟨f.toFun - g.toFun, f.mem.sub g.mem⟩

instance : SMul ℝ (DiscreteAtomicHardy N p q s hadm) where
  smul c f := ⟨c • f.toFun, f.mem.const_smul c⟩

@[simp] lemma coe_zero : ((0 : DiscreteAtomicHardy N p q s hadm) : (Fin N → ℤ) → ℝ) = 0 := rfl

@[simp] lemma coe_add (f g : DiscreteAtomicHardy N p q s hadm) :
    ((f + g : DiscreteAtomicHardy N p q s hadm) : (Fin N → ℤ) → ℝ) = f + g := rfl

@[simp] lemma coe_neg (f : DiscreteAtomicHardy N p q s hadm) :
    ((-f : DiscreteAtomicHardy N p q s hadm) : (Fin N → ℤ) → ℝ) = -f := rfl

@[simp] lemma coe_sub (f g : DiscreteAtomicHardy N p q s hadm) :
    ((f - g : DiscreteAtomicHardy N p q s hadm) : (Fin N → ℤ) → ℝ) = f - g := rfl

@[simp] lemma coe_smul (c : ℝ) (f : DiscreteAtomicHardy N p q s hadm) :
    ((c • f : DiscreteAtomicHardy N p q s hadm) : (Fin N → ℤ) → ℝ) = c • f := rfl

instance : AddCommGroup (DiscreteAtomicHardy N p q s hadm) where
  add_assoc f g h := by ext k; simp [add_assoc]
  zero_add f := by ext k; simp
  add_zero f := by ext k; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext k; simp
  add_comm f g := by ext k; simp [add_comm]
  sub_eq_add_neg f g := by ext k; simp [sub_eq_add_neg]

instance : Module ℝ (DiscreteAtomicHardy N p q s hadm) where
  one_smul f := by ext k; simp
  mul_smul c d f := by ext k; simp [mul_assoc]
  smul_zero c := by ext k; simp
  smul_add c f g := by ext k; simp [mul_add]
  add_smul c d f := by ext k; simp [add_mul]
  zero_smul f := by ext k; simp

/-- The $p$-norm functional $d_p(f, 0) = \inf \sum_j |\lambda_j|^p$. -/
noncomputable def pNorm (f : DiscreteAtomicHardy N p q s hadm) : ℝ :=
  (eDiscreteHardyPNorm p q s f.toFun).toReal

/-- The $H^p_{q,s}(\mathbb{Z}^N)$ quasi-norm $\|f\|_{H^p_{q,s}}$. -/
noncomputable def quasiNorm (f : DiscreteAtomicHardy N p q s hadm) : ℝ :=
  (eDiscreteHardyQuasiNorm p q s f.toFun).toReal

lemma pNorm_nonneg (f : DiscreteAtomicHardy N p q s hadm) : 0 ≤ f.pNorm :=
  ENNReal.toReal_nonneg

lemma quasiNorm_nonneg (f : DiscreteAtomicHardy N p q s hadm) : 0 ≤ f.quasiNorm :=
  ENNReal.toReal_nonneg

lemma pNorm_eq_quasiNorm_rpow (f : DiscreteAtomicHardy N p q s hadm) :
    f.pNorm = f.quasiNorm ^ p := by
  dsimp [pNorm, quasiNorm, eDiscreteHardyQuasiNorm]
  rw [ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt hadm.1), ENNReal.rpow_one]

lemma pNorm_neg (f : DiscreteAtomicHardy N p q s hadm) : (-f).pNorm = f.pNorm := by
  simp [pNorm, eDiscreteHardyPNorm_neg]

lemma pNorm_add_le (f g : DiscreteAtomicHardy N p q s hadm) :
    (f + g).pNorm ≤ f.pNorm + g.pNorm := by
  dsimp [pNorm]
  rw [← ENNReal.toReal_add (ne_of_lt (eDiscreteHardyPNorm_lt_top f.mem))
    (ne_of_lt (eDiscreteHardyPNorm_lt_top g.mem))]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ne_of_lt (eDiscreteHardyPNorm_lt_top f.mem),
      ne_of_lt (eDiscreteHardyPNorm_lt_top g.mem)⟩)
    (eDiscreteHardyPNorm_add_le f.toFun g.toFun)

lemma pNorm_eq_zero_iff (f : DiscreteAtomicHardy N p q s hadm) : f.pNorm = 0 ↔ f = 0 := by
  dsimp [pNorm]
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (ne_of_lt (eDiscreteHardyPNorm_lt_top f.mem)),
    eDiscreteHardyPNorm_eq_zero_iff hadm]
  exact ⟨fun h => by ext k; simpa using congrFun h k, fun h => by subst h; rfl⟩

noncomputable instance : MetricSpace (DiscreteAtomicHardy N p q s hadm) where
  dist f g := (f - g).pNorm
  dist_self f := by rw [sub_self, pNorm_eq_zero_iff]
  dist_comm f g := by rw [← pNorm_neg (f - g), neg_sub]
  dist_triangle f g h := by
    have hsub : f - h = (f - g) + (g - h) := by abel
    rw [hsub]
    exact pNorm_add_le (f - g) (g - h)
  eq_of_dist_eq_zero {f g} h := sub_eq_zero.mp ((pNorm_eq_zero_iff (f - g)).mp h)
  edist f g := eDiscreteHardyPNorm p q s (f - g).toFun
  edist_dist f g := by
    dsimp [pNorm]
    change eDiscreteHardyPNorm p q s (f - g).toFun =
      ENNReal.ofReal (eDiscreteHardyPNorm p q s (f - g).toFun).toReal
    rw [ENNReal.ofReal_toReal (ne_of_lt (eDiscreteHardyPNorm_lt_top (f - g).mem))]

lemma dist_eq_pNorm_sub (f g : DiscreteAtomicHardy N p q s hadm) :
    dist f g = (f - g).pNorm :=
  rfl

lemma tsum_abs_rpow_le_pNorm (f : DiscreteAtomicHardy N p q s hadm) :
    ∑' k, |f k| ^ p ≤ f.pNorm := by
  have h1 := tsum_abs_rpow_le_eDiscreteHardyPNorm f.mem
  have h2 := ENNReal.toReal_mono (ne_of_lt (eDiscreteHardyPNorm_lt_top f.mem)) h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)] at h2

lemma tsum_abs_rpow_le_quasiNorm_rpow (f : DiscreteAtomicHardy N p q s hadm) :
    ∑' k, |f k| ^ p ≤ f.quasiNorm ^ p := by
  rw [← f.pNorm_eq_quasiNorm_rpow]
  exact f.tsum_abs_rpow_le_pNorm

lemma tsum_eq_zero (f : DiscreteAtomicHardy N p q s hadm) : ∑' k, f k = 0 :=
  f.mem.tsum_eq_zero

lemma quasiNorm_smul (c : ℝ) (f : DiscreteAtomicHardy N p q s hadm) :
    (c • f).quasiNorm = |c| * f.quasiNorm := by
  dsimp [quasiNorm, eDiscreteHardyQuasiNorm]
  rw [eDiscreteHardyPNorm_const_smul hadm,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (le_of_lt hadm.1)),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (one_div_nonneg.mpr (le_of_lt hadm.1)),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hadm.1), Real.rpow_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

lemma quasiNorm_add_le (f g : DiscreteAtomicHardy N p q s hadm) :
    (f + g).quasiNorm ≤ (2 : ℝ) ^ (1 / p - 1) * (f.quasiNorm + g.quasiNorm) := by
  dsimp [quasiNorm]
  have h1 := eDiscreteHardyQuasiNorm_add_le hadm f.toFun g.toFun
  have hf_lt : eDiscreteHardyQuasiNorm p q s f.toFun < ⊤ := by
    dsimp [eDiscreteHardyQuasiNorm]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (le_of_lt hadm.1))
      (ne_of_lt (eDiscreteHardyPNorm_lt_top f.mem))
  have hg_lt : eDiscreteHardyQuasiNorm p q s g.toFun < ⊤ := by
    dsimp [eDiscreteHardyQuasiNorm]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (le_of_lt hadm.1))
      (ne_of_lt (eDiscreteHardyPNorm_lt_top g.mem))
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ne_of_lt hf_lt, ne_of_lt hg_lt⟩))
    h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (ne_of_lt hf_lt) (ne_of_lt hg_lt)] at h2

private lemma eDiscreteHardyPNorm_lt_of_pNorm_lt {f : DiscreteAtomicHardy N p q s hadm}
    {r : ℝ} (hr : 0 < r) (hf : f.pNorm < r) :
    ∃ lam a, IsDiscreteAtomicDecomp p q s f.toFun lam a ∧ ∑' j, |lam j| ^ p < r := by
  have hlt : eDiscreteHardyPNorm p q s f.toFun < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt (eDiscreteHardyPNorm_lt_top f.mem))]
    exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr hf
  rcases iInf_lt_iff.mp hlt with ⟨lam, h1⟩
  rcases iInf_lt_iff.mp h1 with ⟨a, h2⟩
  rcases iInf_lt_iff.mp h2 with ⟨hdec, hbd⟩
  refine ⟨lam, a, hdec, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hbd

private def subseqFrom (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | k + 1 => max (subseqFrom M k + 1) (M (k + 1))

private lemma subseqFrom_strictMono (M : ℕ → ℕ) : StrictMono (subseqFrom M) :=
  strictMono_nat_of_lt_succ fun _ =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma subseqFrom_le (M : ℕ → ℕ) : ∀ k : ℕ, M k ≤ subseqFrom M k
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private def rowCons {α : Type*} (x₀ : α) (xs : ℕ → α) : ℕ → α
  | 0 => x₀
  | k + 1 => xs k

private def unpairDiag {α : Type*} (g : ℕ → ℕ → α) (m : ℕ) : α :=
  g (Nat.unpair m).1 (Nat.unpair m).2

private lemma unpairDiag_pairEquiv {α : Type*} (g : ℕ → ℕ → α) (q' : ℕ × ℕ) :
    unpairDiag g (Nat.pairEquiv q') = g q'.1 q'.2 := by
  dsimp [unpairDiag]
  have h : Nat.unpair (Nat.pairEquiv q') = q' := Nat.pairEquiv.left_inv q'
  rw [h]

private lemma prod_rpow_summable {p : ℝ} {lam_r : ℕ → ℕ → ℝ}
    (hrow : ∀ r : ℕ, Summable fun j : ℕ => |lam_r r j| ^ p)
    (houter : Summable fun r : ℕ => ∑' j : ℕ, |lam_r r j| ^ p) :
    Summable fun m : ℕ => |unpairDiag lam_r m| ^ p := by
  have hprod : Summable fun q' : ℕ × ℕ => |lam_r q'.1 q'.2| ^ p := by
    rw [summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ⟨hrow, houter⟩
  rw [← Nat.pairEquiv.summable_iff]
  exact hprod.congr fun q' => by
    change |lam_r q'.1 q'.2| ^ p = |unpairDiag lam_r (Nat.pairEquiv q')| ^ p
    rw [unpairDiag_pairEquiv]

private lemma unpairDiag_tsum_prod {g : ℕ → ℕ → ℝ}
    (habs : Summable fun m : ℕ => |unpairDiag g m|)
    (hrow : ∀ r : ℕ, Summable fun j : ℕ => g r j) :
    ∑' m : ℕ, unpairDiag g m = ∑' r : ℕ, ∑' j : ℕ, g r j := by
  have hprod_abs : Summable fun q' : ℕ × ℕ => |g q'.1 q'.2| := by
    have h1 := Nat.pairEquiv.summable_iff.mpr habs
    exact h1.congr fun q' => by
      change |unpairDiag g (Nat.pairEquiv q')| = |g q'.1 q'.2|
      rw [unpairDiag_pairEquiv]
  have hprod : Summable fun q' : ℕ × ℕ => g q'.1 q'.2 := hprod_abs.of_abs
  rw [← Nat.pairEquiv.tsum_eq (unpairDiag g)]
  have heq :
      (∑' q' : ℕ × ℕ, unpairDiag g (Nat.pairEquiv q')) = ∑' q' : ℕ × ℕ, g q'.1 q'.2 :=
    tsum_congr fun q' => unpairDiag_pairEquiv g q'
  rw [heq]
  exact hprod.tsum_prod' hrow

private lemma row_tsum_summable_of_prod {g : ℕ → ℕ → ℝ}
    (habs : Summable fun m : ℕ => |unpairDiag g m|)
    (hrow : ∀ r : ℕ, Summable fun j : ℕ => g r j) :
    Summable fun r : ℕ => ∑' j : ℕ, g r j := by
  have hprod_abs : Summable fun q' : ℕ × ℕ => |g q'.1 q'.2| := by
    have h1 := Nat.pairEquiv.summable_iff.mpr habs
    exact h1.congr fun q' => by
      change |unpairDiag g (Nat.pairEquiv q')| = |g q'.1 q'.2|
      rw [unpairDiag_pairEquiv]
  have houter : Summable fun r : ℕ => ∑' j : ℕ, |g r j| :=
    ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hprod_abs).2
  have hnorm_row : ∀ r : ℕ, Summable fun j : ℕ => ‖g r j‖ := fun r =>
    (hrow r).abs.congr fun j => (Real.norm_eq_abs (g r j)).symm
  have houter_norm : Summable fun r : ℕ => ∑' j : ℕ, ‖g r j‖ :=
    houter.congr fun r => tsum_congr fun j => (Real.norm_eq_abs (g r j)).symm
  refine Summable.of_norm_bounded houter_norm fun r => ?_
  exact norm_tsum_le_tsum_norm (hnorm_row r)

instance instCompleteSpace : CompleteSpace (DiscreteAtomicHardy N p q s hadm) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcauchy : ∀ k : ℕ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → M ≤ n →
      dist (u m) (u n) < (2⁻¹ : ℝ) ^ (k + 2) := by
    intro k
    rcases Metric.cauchySeq_iff.mp hu ((2⁻¹ : ℝ) ^ (k + 2)) (by positivity) with ⟨M, hM⟩
    exact ⟨M, fun m n hm hn => hM m hm n hn⟩
  choose M hM using hcauchy
  let φ : ℕ → ℕ := subseqFrom M
  have hφ_strict : StrictMono φ := subseqFrom_strictMono M
  have hφ_dist : ∀ k : ℕ, dist (u (φ (k + 1))) (u (φ k)) < (2⁻¹ : ℝ) ^ (k + 2) := fun k =>
    hM k (φ (k + 1)) (φ k)
      (le_trans (subseqFrom_le M k) (le_of_lt (hφ_strict (Nat.lt_succ_self k))))
      (subseqFrom_le M k)
  obtain ⟨lam₀, a₀, h0⟩ := (u (φ 0)).mem
  have hstep_dec : ∀ k : ℕ, ∃ lam_k a_k,
      IsDiscreteAtomicDecomp p q s (u (φ (k + 1)) - u (φ k)).toFun lam_k a_k ∧
        ∑' j, |lam_k j| ^ p < (2⁻¹ : ℝ) ^ (k + 2) :=
    fun k => eDiscreteHardyPNorm_lt_of_pNorm_lt (by positivity) (hφ_dist k)
  choose lam_s a_s h_s h_s_bd using hstep_dec
  have hrow_p_summ : Summable fun r : ℕ => ∑' j : ℕ, |rowCons lam₀ lam_s r j| ^ p := by
    have hsucc : Summable fun k : ℕ => ∑' j : ℕ, |lam_s k j| ^ p :=
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (fun k => le_of_lt (h_s_bd k))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).of_nonneg_of_le
          (fun _ => by positivity) (fun k =>
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
    exact (summable_nat_add_iff 1).mp (by simpa [rowCons] using hsucc)
  have hrow_each : ∀ r : ℕ, Summable fun j : ℕ => |rowCons lam₀ lam_s r j| ^ p := fun r => by
    cases r with
    | zero => exact h0.2.2.1
    | succ k => exact (h_s k).2.2.1
  have hlam_all_summ : Summable fun m : ℕ => |unpairDiag (rowCons lam₀ lam_s) m| ^ p :=
    prod_rpow_summable hrow_each hrow_p_summ
  have hlam_all_abs_summ : Summable fun m : ℕ => |unpairDiag (rowCons lam₀ lam_s) m| :=
    (summable_of_le_one_rpow_summable hadm.1 hadm.2.1 hlam_all_summ).1
  have ha_all_atom : ∀ m : ℕ, IsDiscreteHardyAtom p q s (unpairDiag (rowCons a₀ a_s) m) :=
    fun m => by
      dsimp [unpairDiag, rowCons]
      cases (Nat.unpair m).1 with
      | zero => exact h0.2.1 _
      | succ k => exact (h_s k).2.1 _
  have hpt_abs_summ :
      ∀ x : Fin N → ℤ,
        Summable fun m : ℕ =>
          |unpairDiag (fun r j => rowCons lam₀ lam_s r j * rowCons a₀ a_s r j x) m| := by
    intro x
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hlam_all_abs_summ
    dsimp [unpairDiag]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (IsDiscreteAtomicDecomp.atom_abs_le_one_general (ha_all_atom m) x)
  have hpt_summ :
      ∀ x : Fin N → ℤ,
        Summable fun m : ℕ =>
          unpairDiag (rowCons lam₀ lam_s) m * unpairDiag (rowCons a₀ a_s) m x := by
    intro x
    exact (hpt_abs_summ x).of_abs.congr fun m => rfl
  let fFun : (Fin N → ℤ) → ℝ :=
    fun x => ∑' m : ℕ, unpairDiag (rowCons lam₀ lam_s) m * unpairDiag (rowCons a₀ a_s) m x
  have hf_mem : MemDiscreteAtomicHardy p q s fFun :=
    ⟨unpairDiag (rowCons lam₀ lam_s), unpairDiag (rowCons a₀ a_s),
      hadm, ha_all_atom, hlam_all_summ, fun x => ⟨hpt_summ x, rfl⟩⟩
  let f : DiscreteAtomicHardy N p q s hadm := ⟨fFun, hf_mem⟩
  refine ⟨f, ?_⟩
  have h_sub_tend : Tendsto (fun K => u (φ K)) atTop (𝓝 f) := by
    refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
    obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨K₀, fun K hK => ?_⟩
    have htail_row_summ : Summable fun r : ℕ => ∑' j : ℕ, |lam_s (r + K) j| ^ p := by
      refine Summable.of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (fun r => le_of_lt (h_s_bd (r + K))) ?_
      exact ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (2⁻¹ : ℝ) < 1))).of_nonneg_of_le
        (fun _ => by positivity) (fun r =>
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have htail_p_summ : Summable fun m : ℕ => |unpairDiag (fun r j => lam_s (r + K) j) m| ^ p :=
      prod_rpow_summable (fun r => (h_s (r + K)).2.2.1) htail_row_summ
    have htail_abs_summ : Summable fun m : ℕ => |unpairDiag (fun r j => lam_s (r + K) j) m| :=
      (summable_of_le_one_rpow_summable hadm.1 hadm.2.1 htail_p_summ).1
    have htail_atom :
        ∀ m : ℕ, IsDiscreteHardyAtom p q s (unpairDiag (fun r j => a_s (r + K) j) m) :=
      fun m => (h_s ((Nat.unpair m).1 + K)).2.1 (Nat.unpair m).2
    have htail_pt_summ :
        ∀ x : Fin N → ℤ,
          Summable fun m : ℕ =>
            unpairDiag (fun r j => lam_s (r + K) j * a_s (r + K) j x) m := by
      intro x
      refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
        htail_abs_summ).of_abs
      dsimp [unpairDiag]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (IsDiscreteAtomicDecomp.atom_abs_le_one_general (htail_atom m) x)
    have htail_eq : ∀ x : Fin N → ℤ,
        (u (φ K) - f) x =
          ∑' m : ℕ, (-unpairDiag (fun r j => lam_s (r + K) j) m) *
            unpairDiag (fun r j => a_s (r + K) j) m x := by
      intro x
      have hrow_x : ∀ r : ℕ,
        Summable fun j : ℕ => rowCons lam₀ lam_s r j * rowCons a₀ a_s r j x := by
        intro r; cases r with
        | zero => exact (h0.2.2.2 x).1
        | succ k => exact ((h_s k).2.2.2 x).1
      have hrow_sum_x :
          Summable fun r : ℕ => ∑' j : ℕ, rowCons lam₀ lam_s r j * rowCons a₀ a_s r j x :=
        row_tsum_summable_of_prod (hpt_abs_summ x) hrow_x
      have hfx : f x = ∑' r : ℕ, ∑' j : ℕ, rowCons lam₀ lam_s r j * rowCons a₀ a_s r j x :=
        unpairDiag_tsum_prod (hpt_abs_summ x) hrow_x
      have htel : ∀ M : ℕ,
          ∑ r ∈ Finset.range (M + 1),
              (∑' j : ℕ, rowCons lam₀ lam_s r j * rowCons a₀ a_s r j x) = u (φ M) x := by
        intro M
        induction M with
        | zero =>
          rw [zero_add, Finset.sum_range_one]
          dsimp [rowCons]
          exact (h0.2.2.2 x).2.symm
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          dsimp [rowCons]
          rw [← ((h_s k).2.2.2 x).2]
          change (u (φ k)).toFun x + ((u (φ (k + 1))).toFun x - (u (φ k)).toFun x) =
            (u (φ (k + 1))).toFun x
          ring
      have htail_abs_x :
          Summable fun m : ℕ =>
            |unpairDiag (fun r j => lam_s (r + K) j * a_s (r + K) j x) m| := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) htail_abs_summ
        dsimp [unpairDiag]
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (IsDiscreteAtomicDecomp.atom_abs_le_one_general (htail_atom m) x)
      have htail_sum_x :
          ∑' m : ℕ, unpairDiag (fun r j => lam_s (r + K) j * a_s (r + K) j x) m =
            ∑' r : ℕ, ∑' j : ℕ,
              rowCons lam₀ lam_s (r + (K + 1)) j * rowCons a₀ a_s (r + (K + 1)) j x :=
        unpairDiag_tsum_prod htail_abs_x fun r => ((h_s (r + K)).2.2.2 x).1
      have hsplit_f :
          f x = u (φ K) x +
            ∑' m : ℕ, unpairDiag (fun r j => lam_s (r + K) j * a_s (r + K) j x) m := by
        rw [hfx, ← hrow_sum_x.sum_add_tsum_nat_add (K + 1), htel K, htail_sum_x]
      change u (φ K) x - f x = _
      rw [hsplit_f, sub_add_cancel_left, ← tsum_neg]
      refine tsum_congr fun m => by dsimp [unpairDiag]; ring
    have hdec_tail :
        IsDiscreteAtomicDecomp p q s (u (φ K) - f).toFun
          (fun m => -unpairDiag (fun r j => lam_s (r + K) j) m)
          (unpairDiag (fun r j => a_s (r + K) j)) := by
      refine ⟨hadm, htail_atom, by simpa using htail_p_summ, fun x => ?_⟩
      refine ⟨(htail_pt_summ x).neg.congr fun m => by dsimp [unpairDiag]; ring, htail_eq x⟩
    have hpNorm_le :
        dist (u (φ K)) f ≤ ∑' m : ℕ, |-unpairDiag (fun r j => lam_s (r + K) j) m| ^ p := by
      have hinf : eDiscreteHardyPNorm p q s (u (φ K) - f).toFun ≤
          ENNReal.ofReal (∑' m : ℕ, |-unpairDiag (fun r j => lam_s (r + K) j) m| ^ p) :=
        iInf_le_of_le (fun m => -unpairDiag (fun r j => lam_s (r + K) j) m)
          (iInf_le_of_le (unpairDiag (fun r j => a_s (r + K) j)) (iInf_le _ hdec_tail))
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf
      rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)] at h2
    have htail_tsum_lt :
        ∑' m : ℕ, |-unpairDiag (fun r j => lam_s (r + K) j) m| ^ p < (2⁻¹ : ℝ) ^ K := by
      have htsum_eq :
          ∑' m : ℕ, |-unpairDiag (fun r j => lam_s (r + K) j) m| ^ p =
            ∑' r : ℕ, ∑' j : ℕ, |lam_s (r + K) j| ^ p := by
        have hpos_eq :
            (fun m : ℕ => |-unpairDiag (fun r j => lam_s (r + K) j) m| ^ p) =
              unpairDiag (fun r j => |lam_s (r + K) j| ^ p) := by
          ext m; simp [unpairDiag]
        rw [hpos_eq]
        exact unpairDiag_tsum_prod
          (htail_p_summ.congr fun m => by
            dsimp [unpairDiag]
            exact (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).symm)
          fun r => (h_s (r + K)).2.2.1
      rw [htsum_eq]
      have hfact :
          (fun r : ℕ => (2⁻¹ : ℝ) ^ (r + K + 2)) =
            fun r => (2⁻¹ : ℝ) ^ (K + 2) * (2⁻¹ : ℝ) ^ r := by
        ext r; rw [show r + K + 2 = (K + 2) + r by ring, pow_add]
      have hgeom_summ : Summable fun r : ℕ => (2⁻¹ : ℝ) ^ (r + K + 2) := by
        rw [hfact]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left _
      have hgeom_sum : ∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 2) = (2⁻¹ : ℝ) ^ (K + 1) := by
        rw [hfact, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)]
        norm_num [pow_succ']
        ring
      have hstrict :
          ∑' r : ℕ, ∑' j : ℕ, |lam_s (r + K) j| ^ p < ∑' r : ℕ, (2⁻¹ : ℝ) ^ (r + K + 2) :=
        Summable.tsum_lt_tsum (fun r => le_of_lt (h_s_bd (r + K))) (h_s_bd (0 + K))
          htail_row_summ hgeom_summ
      refine lt_trans hstrict ?_
      rw [hgeom_sum]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self K)
    have hK_lt : (2⁻¹ : ℝ) ^ K < δ :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK) hK₀
    exact lt_trans (lt_of_le_of_lt hpNorm_le htail_tsum_lt) hK_lt
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop h_sub_tend

/-! ### Non-degeneracy and Kronecker delta separation -/

/-- For `N ≥ 1` and admissible `(N, p, q, s)`, `DiscreteAtomicHardy N p q s hadm` contains a
nonzero element with strictly positive `pNorm`. -/
theorem exists_discreteAtomicHardy_ne_zero {N : ℕ} (hN : 0 < N) {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (hadm : IsAdmissibleAtomParams N p q s) :
    ∃ f : DiscreteAtomicHardy N p q s hadm, f ≠ 0 ∧ 0 < f.pNorm := by
  rcases exists_discreteHardyAtom hN hadm with ⟨a, ha_ne, ha_atom⟩
  let f : DiscreteAtomicHardy N p q s hadm := ⟨a, MemDiscreteAtomicHardy.of_atom ha_atom⟩
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    apply ha_ne
    have := congrArg (fun g : DiscreteAtomicHardy N p q s hadm => g.toFun) hf0
    exact this
  · exact lt_of_le_of_ne f.pNorm_nonneg (Ne.symm (mt (f.pNorm_eq_zero_iff).mp (by
      intro hf0; apply ha_ne; exact congrArg (fun g => g.toFun) hf0)))

/-- The Kronecker delta `Pi.single k₀ 1` does not belong to `MemDiscreteAtomicHardy p q s`. -/
theorem not_memDiscreteAtomicHardy_single {N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (k₀ : Fin N → ℤ) :
    ¬ MemDiscreteAtomicHardy p q s (Pi.single k₀ (1 : ℝ)) := by
  intro hf
  have hsum := hf.tsum_eq_zero
  rw [tsum_eq_single k₀ (fun k hk => Pi.single_eq_of_ne hk 1), Pi.single_eq_same] at hsum
  norm_num at hsum

end DiscreteAtomicHardy

end PaperLib.DiscreteHardy
