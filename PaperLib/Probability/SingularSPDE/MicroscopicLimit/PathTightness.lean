/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Path-Space Tightness and Subsequential Weak Convergence

Develops a textbook-general toolkit for tightness and weak convergence in spaces of space-time
continuous functions:

* 2D dyadic chaining and Arzelà–Ascoli compactness on $[0, 1]^2$ and affine boxes
  $[a, b] \times [-K, K]$ for arbitrary summable dyadic edge-increment bounds and their geometric
  decay specialization;
* Markov $L^p$ tail bounds for general exponents $p > 0$ on $[0, 1]^2$ and anisotropic
  $(\alpha, \beta)$ increment bounds ($1 \le \alpha \le \beta$) on $[a, b] \times [-K, K]$;
* closed exhaustion embeddings $C(X, \mathbb{R}) \hookrightarrow \prod_n C(B_n, \mathbb{R})$,
  Polishness of $C([0, T], C(\mathbb{R}))$ and $C((0, T], C(\mathbb{R}))$, and Prokhorov tightness
  with subsequential and full-sequence weak convergence.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.MicroscopicLimit.unitDyadic`:
  level-$n$ dyadic coordinate $k / 2^n \in [0, 1]$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.dyadicEdgeMax`:
  maximum adjacent level-$n$ dyadic edge increment of a function on $[0, 1]^2$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.unitSquareModulusSet`:
  equicontinuous modulus set in $C([0, 1]^2, \mathbb{R})$ determined by an origin bound and a
  sequence of dyadic edge bounds.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.boxAffineHomeo` and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.boxModulusSet`:
  affine homeomorphism $[0, 1]^2 \simeq_t [a, b] \times [-K, K]$ and transported box modulus set.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.restrictSeq`:
  coordinate restriction map $C(X, \mathbb{R}) \to \prod_n C(B_n, \mathbb{R})$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.NearStatBox` and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.NarrowWedgeBox`:
  compact exhaustion boxes for $[0, T] \times \mathbb{R}$ and $(0, T] \times \mathbb{R}$.

## Main results

* `PaperLib.ProbabilityTheory.MicroscopicLimit.isCompact_unitSquareModulusSet` and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.isCompact_unitSquareModulusSet_geom`:
  compactness of unit-square modulus sets for arbitrary summable and geometric dyadic bounds.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.probReal_unitSquareModulusSet_compl_le` and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.probReal_unitSquareModulusSet_geom_compl_le`:
  Markov $L^p$ tail bounds on $[0, 1]^2$ for general summable and geometric thresholds.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.isCompact_boxModulusSet`,
  `PaperLib.ProbabilityTheory.MicroscopicLimit.isCompact_boxModulusSet_geom`,
  `PaperLib.ProbabilityTheory.MicroscopicLimit.probReal_boxModulusSet_compl_le`, and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.probReal_boxModulusSet_geom_compl_le`:
  compactness and anisotropic $(\alpha, \beta)$ Markov $L^p$ tail bounds on $[a, b] \times [-K, K]$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.isClosedEmbedding_restrictSeq`,
  `PaperLib.ProbabilityTheory.MicroscopicLimit.isCompact_restrictSeq_pi`, and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.isTightMeasureSet_of_exhaustion_stages`:
  closed exhaustion embeddings and stage-wise tightness on $C(I, C(\mathbb{R}))$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.instPolishSpaceNearStatCont`,
  `PaperLib.ProbabilityTheory.MicroscopicLimit.instPolishSpaceNarrowWedgeCont`, and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.polishSpace_narrowWedgeCont`:
  Polishness of $C([0, T], C(\mathbb{R}))$ and $C((0, T], C(\mathbb{R}))$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.exists_subseq_tendsto_of_isTightMeasureSet` and
  `PaperLib.ProbabilityTheory.MicroscopicLimit.tendsto_of_isTightMeasureSet_unique_subseq`:
  Prokhorov subsequential and unique-limit weak convergence on Polish spaces.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999.
  DOI: 10.1002/9780470316962.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Wiley, 1986. DOI: 10.1002/9780470316658.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed.,
  Springer, 2003. DOI: 10.1007/978-3-662-05265-5.

## Tags

Arzelà-Ascoli, dyadic chaining, tightness, Prokhorov theorem, Polish space, weak convergence
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory.MicroscopicLimit

section DyadicCompactness

/-- Level-$n$ dyadic coordinate $k / 2^n \in [0, 1]$ for $k \le 2^n$. -/
noncomputable def unitDyadic (n k : ℕ) (hk : k ≤ 2 ^ n) : Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩

/-- Definitional formula for `unitDyadic`. -/
lemma unitDyadic_def (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadic n k hk : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := by rfl

private lemma coe_unitDyadic (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadic n k hk : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := rfl

private lemma div_two_pow_le {N d i : ℕ} (hi : i ≤ 2 ^ (N + d)) : i / 2 ^ d ≤ 2 ^ N :=
  Nat.div_le_of_le_mul (by rw [mul_comm, ← pow_add]; exact hi)

private def unitSquareDyadic : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
  {p | ∃ (n i j : ℕ) (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n),
    p = (unitDyadic n i hi, unitDyadic n j hj)}

private lemma dense_unitSquareDyadic : Dense unitSquareDyadic := by
  rw [Metric.dense_iff]
  intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have h2n_gt : 2 / r < (2 : ℝ) ^ n := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    linarith
  have hstep : 1 / (2 : ℝ) ^ n < r / 2 := by
    have hlt : 2 < (2 : ℝ) ^ n * r := (div_lt_iff₀ hr).mp h2n_gt
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  let i : ℕ := min (Nat.floor (x * (2 : ℝ) ^ n)) (2 ^ n)
  let j : ℕ := min (Nat.floor (y * (2 : ℝ) ^ n)) (2 ^ n)
  have hi : i ≤ 2 ^ n := min_le_right _ _
  have hj : j ≤ 2 ^ n := min_le_right _ _
  have hcoord : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) 1 →
      |((min (Nat.floor (z * (2 : ℝ) ^ n)) (2 ^ n) : ℕ) : ℝ) / (2 : ℝ) ^ n - z| < r := by
    intro z hz
    have hfl : Nat.floor (z * (2 : ℝ) ^ n) ≤ 2 ^ n :=
      Nat.floor_le_of_le (by exact_mod_cast mul_le_of_le_one_left (by positivity) hz.2)
    rw [min_eq_left hfl]
    have h1 := Nat.floor_le (mul_nonneg hz.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
    have h2 := Nat.lt_floor_add_one (z * (2 : ℝ) ^ n)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [abs_lt]; constructor
    · have hgt : -(1 / (2 : ℝ) ^ n) <
          ((Nat.floor (z * (2 : ℝ) ^ n) : ℝ) - z * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hpos
      have heq : (Nat.floor (z * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n - z =
          ((Nat.floor (z * (2 : ℝ) ^ n) : ℝ) - z * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        field_simp [hpos.ne']
      rw [heq]; linarith
    · have hle0 : (Nat.floor (z * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ z :=
        (div_le_iff₀ hpos).mpr h1
      linarith
  refine ⟨(unitDyadic n i hi, unitDyadic n j hj), ⟨?_, n, i, j, hi, hj, rfl⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq, coe_unitDyadic, i] using hcoord hx,
    by simpa [Subtype.dist_eq, Real.dist_eq, coe_unitDyadic, j] using hcoord hy⟩

/-- Maximum level-$n$ adjacent dyadic edge increment of a function on $[0, 1]^2$. -/
noncomputable def dyadicEdgeMax
    (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) : ℝ :=
  max
    ((Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).sup' Finset.univ_nonempty fun p ↦
      |f (unitDyadic n (p.1.1 + 1) p.1.2, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2)) -
        f (unitDyadic n p.1.1 p.1.2.le, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2))|)
    ((Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).sup' Finset.univ_nonempty fun p ↦
      |f (unitDyadic n p.1.1 (Nat.le_of_lt_succ p.1.2), unitDyadic n (p.2.1 + 1) p.2.2) -
        f (unitDyadic n p.1.1 (Nat.le_of_lt_succ p.1.2), unitDyadic n p.2.1 p.2.2.le)|)

/-- Definitional formula for `dyadicEdgeMax`. -/
lemma dyadicEdgeMax_def (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) :
    dyadicEdgeMax f n =
      max
        ((Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).sup' Finset.univ_nonempty fun p ↦
          |f (unitDyadic n (p.1.1 + 1) p.1.2, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2)) -
            f (unitDyadic n p.1.1 p.1.2.le, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2))|)
        ((Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).sup' Finset.univ_nonempty fun p ↦
          |f (unitDyadic n p.1.1 (Nat.le_of_lt_succ p.1.2), unitDyadic n (p.2.1 + 1) p.2.2) -
            f (unitDyadic n p.1.1 (Nat.le_of_lt_succ p.1.2),
              unitDyadic n p.2.1 p.2.2.le)|) := by rfl

private lemma dyadicEdgeMax_nonneg (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) :
    0 ≤ dyadicEdgeMax f n := by
  refine le_trans ?_ (le_max_left _ _)
  exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
    |f (unitDyadic n (p.1.1 + 1) p.1.2, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2)) -
      f (unitDyadic n p.1.1 p.1.2.le, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2))|)
    (Finset.mem_univ (⟨0, Nat.two_pow_pos n⟩, ⟨0, Nat.succ_pos _⟩)))

private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ g i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
      have heq : (fun x ↦ Finset.sup' (Finset.cons a s has) (Finset.cons_nonempty has)
            (fun i ↦ g i x)) =
          fun x ↦ max (g a x) (s.sup' hs (fun i ↦ g i x)) := by
        ext x; exact Finset.sup'_cons hs (f := fun i ↦ g i x)
      rw [heq]
      exact (hg a (Finset.mem_cons_self a s)).max
        (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma continuous_dyadicEdgeMax (n : ℕ) :
    Continuous (fun f : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) ↦ dyadicEdgeMax f n) := by
  refine Continuous.max ?_ ?_ <;>
    exact continuous_finset_sup'_real Finset.univ Finset.univ_nonempty _ fun _ _ ↦
      continuous_abs.comp ((continuous_eval_const _).sub (continuous_eval_const _))

private lemma abs_sub_le_dyadicEdgeMax_horiz (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (n : ℕ) {i₁ i₂ j : ℕ} (hi₁ : i₁ ≤ 2 ^ n) (hi₂ : i₂ ≤ 2 ^ n)
    (hj : j ≤ 2 ^ n) (hadj : i₁ + 1 = i₂ ∨ i₂ + 1 = i₁) :
    |f (unitDyadic n i₁ hi₁, unitDyadic n j hj) -
        f (unitDyadic n i₂ hi₂, unitDyadic n j hj)| ≤
      dyadicEdgeMax f n := by
  let H : Fin (2 ^ n) × Fin (2 ^ n + 1) → ℝ := fun p ↦
    |f (unitDyadic n (p.1.1 + 1) p.1.2, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2)) -
      f (unitDyadic n p.1.1 p.1.2.le, unitDyadic n p.2.1 (Nat.le_of_lt_succ p.2.2))|
  rcases hadj with rfl | rfl
  · rw [abs_sub_comm]
    exact (Finset.le_sup' (f := H) (Finset.mem_univ (⟨i₁, hi₂⟩, ⟨j, Nat.lt_succ_of_le hj⟩))).trans
      (le_max_left _ _)
  · exact (Finset.le_sup' (f := H) (Finset.mem_univ (⟨i₂, hi₁⟩, ⟨j, Nat.lt_succ_of_le hj⟩))).trans
      (le_max_left _ _)

private lemma abs_sub_le_dyadicEdgeMax_vert (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (n : ℕ) {i j₁ j₂ : ℕ} (hi : i ≤ 2 ^ n) (hj₁ : j₁ ≤ 2 ^ n)
    (hj₂ : j₂ ≤ 2 ^ n) (hadj : j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) :
    |f (unitDyadic n i hi, unitDyadic n j₁ hj₁) -
        f (unitDyadic n i hi, unitDyadic n j₂ hj₂)| ≤
      dyadicEdgeMax f n := by
  let V : Fin (2 ^ n + 1) × Fin (2 ^ n) → ℝ := fun p ↦
    |f (unitDyadic n p.1.1 (Nat.le_of_lt_succ p.1.2), unitDyadic n (p.2.1 + 1) p.2.2) -
      f (unitDyadic n p.1.1 (Nat.le_of_lt_succ p.1.2), unitDyadic n p.2.1 p.2.2.le)|
  rcases hadj with rfl | rfl
  · rw [abs_sub_comm]
    exact (Finset.le_sup' (f := V) (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j₁, hj₂⟩))).trans
      (le_max_right _ _)
  · exact (Finset.le_sup' (f := V) (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j₂, hj₁⟩))).trans
      (le_max_right _ _)

private lemma abs_sub_le_two_mul_dyadicEdgeMax (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (n : ℕ) {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ ≤ 2 ^ n) (hi₂ : i₂ ≤ 2 ^ n)
    (hj₁ : j₁ ≤ 2 ^ n) (hj₂ : j₂ ≤ 2 ^ n)
    (hi : i₁ = i₂ ∨ i₁ + 1 = i₂ ∨ i₂ + 1 = i₁)
    (hj : j₁ = j₂ ∨ j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) :
    |f (unitDyadic n i₁ hi₁, unitDyadic n j₁ hj₁) -
      f (unitDyadic n i₂ hi₂, unitDyadic n j₂ hj₂)| ≤ 2 * dyadicEdgeMax f n := by
  have h1 : |f (unitDyadic n i₁ hi₁, unitDyadic n j₁ hj₁) -
      f (unitDyadic n i₂ hi₂, unitDyadic n j₁ hj₁)| ≤ dyadicEdgeMax f n := by
    rcases hi with rfl | hadj
    · simp [sub_self, dyadicEdgeMax_nonneg]
    · exact abs_sub_le_dyadicEdgeMax_horiz f n hi₁ hi₂ hj₁ hadj
  have h2 : |f (unitDyadic n i₂ hi₂, unitDyadic n j₁ hj₁) -
      f (unitDyadic n i₂ hi₂, unitDyadic n j₂ hj₂)| ≤ dyadicEdgeMax f n := by
    rcases hj with rfl | hadj
    · simp [sub_self, dyadicEdgeMax_nonneg]
    · exact abs_sub_le_dyadicEdgeMax_vert f n hi₂ hj₁ hj₂ hadj
  linarith [abs_sub_le (f (unitDyadic n i₁ hi₁, unitDyadic n j₁ hj₁))
    (f (unitDyadic n i₂ hi₂, unitDyadic n j₁ hj₁))
    (f (unitDyadic n i₂ hi₂, unitDyadic n j₂ hj₂))]

private lemma unitDyadic_double (n k : ℕ) (hk : k ≤ 2 ^ n) :
    unitDyadic (n + 1) (2 * k) (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk) =
      unitDyadic n k hk := by
  ext; simp only [coe_unitDyadic, Nat.cast_mul, Nat.cast_ofNat, pow_succ']; field_simp

private lemma dyadic_chain_down (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (N d : ℕ) {i j : ℕ} (hi : i ≤ 2 ^ (N + d)) (hj : j ≤ 2 ^ (N + d)) :
    |f (unitDyadic (N + d) i hi, unitDyadic (N + d) j hj) -
      f (unitDyadic N (i / 2 ^ d) (div_two_pow_le hi),
        unitDyadic N (j / 2 ^ d) (div_two_pow_le hj))| ≤
      2 * ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k := by
  induction d generalizing i j with
  | zero => simp
  | succ d ih =>
    have hi_half : i / 2 ≤ 2 ^ (N + d) :=
      Nat.div_le_of_le_mul (by rw [mul_comm, ← pow_succ]; exact hi)
    have hj_half : j / 2 ≤ 2 ^ (N + d) :=
      Nat.div_le_of_le_mul (by rw [mul_comm, ← pow_succ]; exact hj)
    have hstep : |f (unitDyadic (N + (d + 1)) i hi, unitDyadic (N + (d + 1)) j hj) -
        f (unitDyadic (N + d) (i / 2) hi_half, unitDyadic (N + d) (j / 2) hj_half)| ≤
        2 * dyadicEdgeMax f (N + d + 1) := by
      rw [(unitDyadic_double (N + d) (i / 2) hi_half).symm,
        (unitDyadic_double (N + d) (j / 2) hj_half).symm]
      refine abs_sub_le_two_mul_dyadicEdgeMax f (N + d + 1) hi _ hj _ ?_ ?_
      · have := Nat.div_add_mod i 2
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega))
      · have := Nat.div_add_mod j 2
        rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega))
    have hih := ih hi_half hj_half
    have hdiv_i : (i / 2) / 2 ^ d = i / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hdiv_j : (j / 2) / 2 ^ d = j / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hsum : ∑ k ∈ Finset.Ioc N (N + (d + 1)), dyadicEdgeMax f k =
        (∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k) + dyadicEdgeMax f (N + d + 1) := by
      rw [show N + (d + 1) = (N + d) + 1 by ring,
        Finset.sum_Ioc_succ_top (Nat.le_add_right N d)]
    have hpt_eq :
        (unitDyadic N ((i / 2) / 2 ^ d) (div_two_pow_le hi_half),
          unitDyadic N ((j / 2) / 2 ^ d) (div_two_pow_le hj_half)) =
        (unitDyadic N (i / 2 ^ (d + 1)) (div_two_pow_le hi),
          unitDyadic N (j / 2 ^ (d + 1)) (div_two_pow_le hj)) := by
      ext <;> simp only [coe_unitDyadic, hdiv_i, hdiv_j]
    rw [hpt_eq] at hih
    rw [hsum]
    linarith [abs_sub_le (f (unitDyadic (N + (d + 1)) i hi, unitDyadic (N + (d + 1)) j hj))
      (f (unitDyadic (N + d) (i / 2) hi_half, unitDyadic (N + d) (j / 2) hj_half))
      (f (unitDyadic N (i / 2 ^ (d + 1)) (div_two_pow_le hi),
        unitDyadic N (j / 2 ^ (d + 1)) (div_two_pow_le hj)))]

private lemma dyadic_chain_close (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hsum : Summable (dyadicEdgeMax f)) (N : ℕ)
    {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hp : p ∈ unitSquareDyadic) (hq : q ∈ unitSquareDyadic)
    (hdist1 : |p.1.1 - q.1.1| < 1 / (2 : ℝ) ^ N) (hdist2 : |p.2.1 - q.2.1| < 1 / (2 : ℝ) ^ N) :
    |f p - f q| ≤ 4 * ∑' k : ℕ, dyadicEdgeMax f (N + k) := by
  rcases hp with ⟨n₁, i₁, j₁, hi₁, hj₁, rfl⟩
  rcases hq with ⟨n₂, i₂, j₂, hi₂, hj₂, rfl⟩
  let K : ℕ := max N (max n₁ n₂)
  have hK_1 : n₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_2 : n₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let d : ℕ := K - N
  have hK_eq : K = N + d := (Nat.add_sub_of_le (le_max_left _ _)).symm
  have lift : ∀ {n k : ℕ} (hk : k ≤ 2 ^ n) (hnK : n ≤ K),
      k * 2 ^ (K - n) ≤ 2 ^ K ∧
        unitDyadic K (k * 2 ^ (K - n))
          (by calc k * 2 ^ (K - n) ≤ 2 ^ n * 2 ^ (K - n) := Nat.mul_le_mul_right _ hk
                _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hnK]) = unitDyadic n k hk := by
    intro n k hk hnK
    refine ⟨by calc k * 2 ^ (K - n) ≤ 2 ^ n * 2 ^ (K - n) := Nat.mul_le_mul_right _ hk
              _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hnK], ?_⟩
    ext; simp only [coe_unitDyadic, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ K = (2 : ℝ) ^ n * (2 : ℝ) ^ (K - n) by
      rw [← pow_add, Nat.add_sub_of_le hnK]]; field_simp
  let I₁ := i₁ * 2 ^ (K - n₁); let J₁ := j₁ * 2 ^ (K - n₁)
  let I₂ := i₂ * 2 ^ (K - n₂); let J₂ := j₂ * 2 ^ (K - n₂)
  have hI₁ : I₁ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hi₁ hK_1).1
  have hJ₁ : J₁ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hj₁ hK_1).1
  have hI₂ : I₂ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hi₂ hK_2).1
  have hJ₂ : J₂ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hj₂ hK_2).1
  have hp_eq : (unitDyadic n₁ i₁ hi₁, unitDyadic n₁ j₁ hj₁) =
      (unitDyadic (N + d) I₁ hI₁, unitDyadic (N + d) J₁ hJ₁) := by
    ext <;> simp only [← (lift hi₁ hK_1).2, ← (lift hj₁ hK_1).2, coe_unitDyadic, I₁, J₁, hK_eq]
  have hq_eq : (unitDyadic n₂ i₂ hi₂, unitDyadic n₂ j₂ hj₂) =
      (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂) := by
    ext <;> simp only [← (lift hi₂ hK_2).2, ← (lift hj₂ hK_2).2, coe_unitDyadic, I₂, J₂, hK_eq]
  have hclose_div : ∀ {a b : ℕ}
      (hab : |(a : ℝ) / (2 : ℝ) ^ (N + d) - (b : ℝ) / (2 : ℝ) ^ (N + d)| < 1 / (2 : ℝ) ^ N),
      a / 2 ^ d = b / 2 ^ d ∨ a / 2 ^ d + 1 = b / 2 ^ d ∨ b / 2 ^ d + 1 = a / 2 ^ d := by
    intro a b hab
    have hmul : |((a : ℝ) - (b : ℝ))| < (2 : ℝ) ^ d := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + d) := by positivity
      rw [← sub_div, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, pow_add] at hab
      rwa [show 1 / (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (2 : ℝ) ^ d) = (2 : ℝ) ^ d by
        field_simp [(by positivity : (2 : ℝ) ^ N ≠ 0)]] at hab
    have hlt_nat : a < b + 2 ^ d ∧ b < a + 2 ^ d := by
      rw [abs_lt] at hmul
      exact ⟨by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + (2 : ℝ) ^ d),
        by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + (2 : ℝ) ^ d)⟩
    have h1 : a / 2 ^ d ≤ b / 2 ^ d + 1 := by
      have := Nat.div_le_div_right (c := 2 ^ d) hlt_nat.1.le
      rwa [Nat.add_div_right b (Nat.two_pow_pos d)] at this
    have h2 : b / 2 ^ d ≤ a / 2 ^ d + 1 := by
      have := Nat.div_le_div_right (c := 2 ^ d) hlt_nat.2.le
      rwa [Nat.add_div_right a (Nat.two_pow_pos d)] at this
    omega
  rw [hp_eq, hq_eq] at hdist1 hdist2 ⊢
  let p₁ := (unitDyadic (N + d) I₁ hI₁, unitDyadic (N + d) J₁ hJ₁)
  let p₂ := (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂)
  let q₁ := (unitDyadic N (I₁ / 2 ^ d) (div_two_pow_le hI₁),
    unitDyadic N (J₁ / 2 ^ d) (div_two_pow_le hJ₁))
  let q₂ := (unitDyadic N (I₂ / 2 ^ d) (div_two_pow_le hI₂),
    unitDyadic N (J₂ / 2 ^ d) (div_two_pow_le hJ₂))
  have hc1 : |f p₁ - f q₁| ≤ 2 * ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k :=
    dyadic_chain_down f N d hI₁ hJ₁
  have hc2 : |f p₂ - f q₂| ≤ 2 * ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k :=
    dyadic_chain_down f N d hI₂ hJ₂
  have hcN : |f q₁ - f q₂| ≤ 2 * dyadicEdgeMax f N := abs_sub_le_two_mul_dyadicEdgeMax f N
    (div_two_pow_le hI₁) (div_two_pow_le hI₂) (div_two_pow_le hJ₁) (div_two_pow_le hJ₂)
    (hclose_div (by simpa only [coe_unitDyadic] using hdist1))
    (hclose_div (by simpa only [coe_unitDyadic] using hdist2))
  have htail : dyadicEdgeMax f N + 2 * ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k ≤
      2 * ∑' k : ℕ, dyadicEdgeMax f (N + k) := by
    have hsum_eq : dyadicEdgeMax f N + ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k =
        ∑ k ∈ Finset.range (d + 1), dyadicEdgeMax f (N + k) := by
      rw [Finset.sum_range_succ', add_zero, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - N - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ioc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨N + j + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ioc] at hk; congr 1; omega
    have hle_tsum := (hsum.comp_injective (add_right_injective N)).sum_le_tsum
      (Finset.range (d + 1)) (fun k _ ↦ dyadicEdgeMax_nonneg f (N + k))
    linarith [dyadicEdgeMax_nonneg f N]
  have htri : |f p₁ - f p₂| ≤ |f p₁ - f q₁| + |f q₁ - f q₂| + |f p₂ - f q₂| := by
    have h1 := abs_sub_le (f p₁) (f q₁) (f p₂)
    have h2 := abs_sub_le (f q₁) (f q₂) (f p₂)
    rw [abs_sub_comm (f q₂) (f p₂)] at h2
    linarith
  change |f p₁ - f p₂| ≤ _
  linarith

private lemma dyadic_chain_from_zero (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hsum : Summable (dyadicEdgeMax f))
    {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : p ∈ unitSquareDyadic) :
    |f p - f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ≤
      2 * ∑' k : ℕ, dyadicEdgeMax f k := by
  rcases hp with ⟨n, i, j, hi, hj, rfl⟩
  have hi' : i ≤ 2 ^ (0 + n) := by simpa using hi
  have hj' : j ≤ 2 ^ (0 + n) := by simpa using hj
  have hc := dyadic_chain_down f 0 n hi' hj'
  have h0_eq : (unitDyadic 0 0 (Nat.zero_le _), unitDyadic 0 0 (Nat.zero_le _)) =
      (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) := by
    ext <;> simp [coe_unitDyadic]
  have hi0 : i / 2 ^ n = 0 ∨ i / 2 ^ n = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using div_two_pow_le hi')
  have hj0 : j / 2 ^ n = 0 ∨ j / 2 ^ n = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using div_two_pow_le hj')
  have hc0 := abs_sub_le_two_mul_dyadicEdgeMax f 0
    (div_two_pow_le hi') (Nat.zero_le _) (div_two_pow_le hj') (Nat.zero_le _)
    (by rcases hi0 with h | h <;> simp [h]) (by rcases hj0 with h | h <;> simp [h])
  have hsum_le : dyadicEdgeMax f 0 + ∑ k ∈ Finset.Ioc 0 n, dyadicEdgeMax f k ≤
      ∑' k : ℕ, dyadicEdgeMax f k := by
    have heq : dyadicEdgeMax f 0 + ∑ k ∈ Finset.Ioc 0 n, dyadicEdgeMax f k =
        ∑ k ∈ Finset.range (n + 1), dyadicEdgeMax f k := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ioc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨Nat.succ_pos j, hj⟩, Nat.add_sub_cancel j 1⟩
      · intro k hk; rw [Finset.mem_Ioc] at hk; congr 1; omega
    rw [heq]; exact hsum.sum_le_tsum (Finset.range (n + 1)) (fun k _ ↦ dyadicEdgeMax_nonneg f k)
  rw [h0_eq] at hc0
  have hpt : (unitDyadic (0 + n) i hi', unitDyadic (0 + n) j hj') =
      (unitDyadic n i hi, unitDyadic n j hj) := by
    ext <;> simp [coe_unitDyadic]
  rw [hpt, zero_add] at hc
  linarith [abs_sub_le (f (unitDyadic n i hi, unitDyadic n j hj))
    (f (unitDyadic 0 (i / 2 ^ n) (div_two_pow_le hi'),
      unitDyadic 0 (j / 2 ^ n) (div_two_pow_le hj')))
    (f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩))]

/-- Equicontinuous modulus subset of $C([0, 1]^2, \mathbb{R})$ with origin value bounded by `M₀`
and level-$n$ adjacent dyadic edge increments bounded by `c n`. -/
def unitSquareModulusSet (M₀ : ℝ) (c : ℕ → ℝ) :
    Set (C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ)) :=
  {f : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) |
    |f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ≤ M₀ ∧
    ∀ n : ℕ, dyadicEdgeMax f n ≤ c n}

/-- Definitional formula for `unitSquareModulusSet`. -/
lemma unitSquareModulusSet_def (M₀ : ℝ) (c : ℕ → ℝ) :
    unitSquareModulusSet M₀ c =
      {f : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) |
        |f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ≤ M₀ ∧
        ∀ n : ℕ, dyadicEdgeMax f n ≤ c n} := by rfl

/-- Compactness of `unitSquareModulusSet` in $C([0, 1]^2, \mathbb{R})$ via Arzelà–Ascoli for any
summable sequence `c` of dyadic edge bounds. -/
theorem isCompact_unitSquareModulusSet (M₀ : ℝ) {c : ℕ → ℝ} (hc : Summable c) :
    IsCompact (unitSquareModulusSet M₀ c) := by
  by_cases hnonneg : 0 ≤ M₀ ∧ ∀ n : ℕ, 0 ≤ c n
  · rcases hnonneg with ⟨hM₀, hc_nn⟩
    let Φ := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ℝ
    have hcompB : IsCompact (Φ '' unitSquareModulusSet M₀ c) := by
      have hclosedA : IsClosed (unitSquareModulusSet M₀ c) := by
        rw [unitSquareModulusSet_def, Set.ofPred_and, Set.ofPred_forall]
        refine IsClosed.inter ?_ (isClosed_iInter fun n ↦ ?_)
        · exact isClosed_le (continuous_abs.comp (continuous_eval_const
            ((⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) :
              Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1))) continuous_const
        · exact isClosed_le (continuous_dyadicEdgeMax n) continuous_const
      have hclosedB : IsClosed (Φ '' unitSquareModulusSet M₀ c) :=
        Φ.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp hclosedA
      let S : ℝ := ∑' k : ℕ, c k
      refine BoundedContinuousFunction.arzela_ascoli₂
        (Icc (-(M₀ + 2 * S)) (M₀ + 2 * S)) isCompact_Icc _ hclosedB ?_ ?_
      · intro g p ⟨f, hf, hfg⟩
        subst hfg
        change f p ∈ Icc (-(M₀ + 2 * S)) (M₀ + 2 * S)
        have hsum_f : Summable (dyadicEdgeMax f) :=
          Summable.of_nonneg_of_le (dyadicEdgeMax_nonneg f) hf.2 hc
        have htsum_f : ∑' k : ℕ, dyadicEdgeMax f k ≤ S := hsum_f.tsum_le_tsum hf.2 hc
        have hdy : ∀ q ∈ unitSquareDyadic, |f q| ≤ M₀ + 2 * S := fun q hq ↦ by
          have hc_zero := dyadic_chain_from_zero f hsum_f hq
          have htri := abs_sub_abs_le_abs_sub (f q)
            (f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩))
          linarith [hf.1]
        have hcl_bd : IsClosed ((fun q ↦ |f q|) ⁻¹' Iic (M₀ + 2 * S)) :=
          isClosed_Iic.preimage (continuous_abs.comp f.continuous)
        exact abs_le.mp (hcl_bd.closure_subset_iff.mpr hdy (dense_unitSquareDyadic p))
      · simp_rw [Equicontinuous, Metric.equicontinuousAt_iff_pair]
        intro p ε hε
        have htail_tendsto : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, c (N + k)) atTop (𝓝 0) := by
          have hsub_eq : (fun N : ℕ ↦ ∑' k : ℕ, c (N + k)) =
              fun N : ℕ ↦ (∑' k : ℕ, c k) - ∑ k ∈ Finset.range N, c k := by
            ext N
            have hsplit := hc.sum_add_tsum_nat_add N
            have hcomm : (∑' k : ℕ, c (k + N)) = ∑' k : ℕ, c (N + k) := by
              congr 1 with k; rw [add_comm]
            linarith
          rw [hsub_eq]
          simpa only [sub_self] using
            (tendsto_const_nhds (x := ∑' k : ℕ, c k)).sub hc.hasSum.tendsto_sum_nat
        obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, 4 * ∑' k : ℕ, c (N + k) < ε / 2 := by
          have ht : Tendsto (fun N : ℕ ↦ 4 * ∑' k : ℕ, c (N + k)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul htail_tendsto
          exact (Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)).exists.imp fun N hN ↦ by
            have hnn : 0 ≤ 4 * ∑' k : ℕ, c (N + k) :=
              mul_nonneg (by norm_num) (tsum_nonneg fun k ↦ hc_nn (N + k))
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN
            exact hN
        refine ⟨Metric.ball p ((1 / (2 : ℝ) ^ N) / 2),
          Metric.ball_mem_nhds p (by positivity),
          fun q₁ hq₁ q₂ hq₂ ⟨g, ⟨f, hf, hfg⟩⟩ ↦ ?_⟩
        subst hfg
        change |f q₁ - f q₂| < ε
        have hsum_f : Summable (dyadicEdgeMax f) :=
          Summable.of_nonneg_of_le (dyadicEdgeMax_nonneg f) hf.2 hc
        have hdist_q₁₂ : dist q₁ q₂ < 1 / (2 : ℝ) ^ N := by
          calc dist q₁ q₂ ≤ dist q₁ p + dist p q₂ := dist_triangle _ _ _
            _ = dist q₁ p + dist q₂ p := by rw [dist_comm p q₂]
            _ < (1 / (2 : ℝ) ^ N) / 2 + (1 / (2 : ℝ) ^ N) / 2 := add_lt_add hq₁ hq₂
            _ = 1 / (2 : ℝ) ^ N := by ring
        have hrem : (1 / (2 : ℝ) ^ N - dist q₁ q₂) / 2 > 0 :=
          sub_pos.mpr hdist_q₁₂ |> half_pos
        let η := (1 / (2 : ℝ) ^ N - dist q₁ q₂) / 2
        have hp_cont := Metric.continuous_iff.mp f.continuous q₁ (ε / 4) (by positivity)
        have hq_cont := Metric.continuous_iff.mp f.continuous q₂ (ε / 4) (by positivity)
        let δp := min η hp_cont.choose
        let δq := min η hq_cont.choose
        have hδp : 0 < δp := lt_min hrem hp_cont.choose_spec.1
        have hδq : 0 < δq := lt_min hrem hq_cont.choose_spec.1
        obtain ⟨p', hdp', hp'_dy⟩ := Metric.dense_iff.mp dense_unitSquareDyadic q₁ δp hδp
        obtain ⟨q', hdq', hq'_dy⟩ := Metric.dense_iff.mp dense_unitSquareDyadic q₂ δq hδq
        have hp_val : |f p' - f q₁| < ε / 4 := by
          simpa [Real.dist_eq] using
            hp_cont.choose_spec.2 p' (lt_of_lt_of_le hdp' (min_le_right _ _))
        have hq_val : |f q' - f q₂| < ε / 4 := by
          simpa [Real.dist_eq] using
            hq_cont.choose_spec.2 q' (lt_of_lt_of_le hdq' (min_le_right _ _))
        have hdist_pq' : dist p' q' < 1 / (2 : ℝ) ^ N := by
          have hp'_η : dist p' q₁ < η := lt_of_lt_of_le hdp' (min_le_left _ _)
          have hq'_η : dist q' q₂ < η := lt_of_lt_of_le hdq' (min_le_left _ _)
          have ht1 := dist_triangle p' q₁ q'
          have ht2 := dist_triangle q₁ q₂ q'
          have hc2 := dist_comm q₂ q'
          have hη : η + dist q₁ q₂ + η = 1 / (2 : ℝ) ^ N := by dsimp [η]; ring
          linarith
        have hd1 : |p'.1.1 - q'.1.1| < 1 / (2 : ℝ) ^ N := by
          calc |p'.1.1 - q'.1.1| = dist p'.1 q'.1 := rfl
            _ ≤ max (dist p'.1 q'.1) (dist p'.2 q'.2) := le_max_left _ _
            _ = dist p' q' := Prod.dist_eq.symm
            _ < 1 / (2 : ℝ) ^ N := hdist_pq'
        have hd2 : |p'.2.1 - q'.2.1| < 1 / (2 : ℝ) ^ N := by
          calc |p'.2.1 - q'.2.1| = dist p'.2 q'.2 := rfl
            _ ≤ max (dist p'.1 q'.1) (dist p'.2 q'.2) := le_max_right _ _
            _ = dist p' q' := Prod.dist_eq.symm
            _ < 1 / (2 : ℝ) ^ N := hdist_pq'
        have hchain := dyadic_chain_close f hsum_f N hp'_dy hq'_dy hd1 hd2
        have hshift_sum : ∑' k : ℕ, dyadicEdgeMax f (N + k) ≤ ∑' k : ℕ, c (N + k) :=
          (hsum_f.comp_injective (add_right_injective N)).tsum_le_tsum
            (fun k ↦ hf.2 (N + k)) (hc.comp_injective (add_right_injective N))
        have htri := abs_sub_le (f q₁) (f p') (f q₂)
        have htri2 := abs_sub_le (f p') (f q') (f q₂)
        rw [abs_sub_comm (f q₁) (f p')] at htri
        linarith
    have heq : unitSquareModulusSet M₀ c = Φ.symm '' (Φ '' unitSquareModulusSet M₀ c) := by
      ext f; constructor
      · intro hf; exact ⟨Φ f, ⟨f, hf, rfl⟩, Φ.symm_apply_apply f⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; simpa using hf
    rw [heq]
    exact hcompB.image Φ.symm.continuous
  · have hempty : unitSquareModulusSet M₀ c = ∅ := by
      ext f; simp only [mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1⟩
      exact hnonneg ⟨(abs_nonneg _).trans h0,
        fun n ↦ (dyadicEdgeMax_nonneg f n).trans (h1 n)⟩
    rw [hempty]; exact isCompact_empty

/-- Compactness of `unitSquareModulusSet` for geometrically decaying dyadic bounds `L * r ^ n`
with `0 ≤ r < 1`. -/
theorem isCompact_unitSquareModulusSet_geom (M₀ L r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsCompact (unitSquareModulusSet M₀ (fun n ↦ L * r ^ n)) :=
  isCompact_unitSquareModulusSet M₀ ((summable_geometric_of_lt_one hr0 hr1).mul_left L)

end DyadicCompactness

section BoxMarkovAndAffineTransport

private lemma dyadicEdgeMax_rpow_le {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ}
    {p : ℝ} (_hp : 0 ≤ p) (n : ℕ) :
    dyadicEdgeMax f n ^ p ≤
      (∑ q : Fin (2 ^ n) × Fin (2 ^ n + 1),
        |f (unitDyadic n (q.1.1 + 1) q.1.2, unitDyadic n q.2.1 (Nat.le_of_lt_succ q.2.2)) -
          f (unitDyadic n q.1.1 q.1.2.le, unitDyadic n q.2.1 (Nat.le_of_lt_succ q.2.2))| ^ p) +
      (∑ q : Fin (2 ^ n + 1) × Fin (2 ^ n),
        |f (unitDyadic n q.1.1 (Nat.le_of_lt_succ q.1.2), unitDyadic n (q.2.1 + 1) q.2.2) -
          f (unitDyadic n q.1.1 (Nat.le_of_lt_succ q.1.2), unitDyadic n q.2.1 q.2.2.le)| ^ p) := by
  let H : Fin (2 ^ n) × Fin (2 ^ n + 1) → ℝ := fun q ↦
    |f (unitDyadic n (q.1.1 + 1) q.1.2, unitDyadic n q.2.1 (Nat.le_of_lt_succ q.2.2)) -
      f (unitDyadic n q.1.1 q.1.2.le, unitDyadic n q.2.1 (Nat.le_of_lt_succ q.2.2))|
  let V : Fin (2 ^ n + 1) × Fin (2 ^ n) → ℝ := fun q ↦
    |f (unitDyadic n q.1.1 (Nat.le_of_lt_succ q.1.2), unitDyadic n (q.2.1 + 1) q.2.2) -
      f (unitDyadic n q.1.1 (Nat.le_of_lt_succ q.1.2), unitDyadic n q.2.1 q.2.2.le)|
  have hs1 : (Finset.univ.sup' Finset.univ_nonempty H) ^ p ≤ ∑ q, H q ^ p := by
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty H
    rw [hu]
    exact Finset.single_le_sum (f := fun q ↦ H q ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ u)
  have hs2 : (Finset.univ.sup' Finset.univ_nonempty V) ^ p ≤ ∑ q, V q ^ p := by
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty V
    rw [hu]
    exact Finset.single_le_sum (f := fun q ↦ V q ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ u)
  rcases le_total (Finset.univ.sup' Finset.univ_nonempty H)
      (Finset.univ.sup' Finset.univ_nonempty V) with h | h
  · rw [dyadicEdgeMax, max_eq_right h]
    exact hs2.trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
  · rw [dyadicEdgeMax, max_eq_left h]
    exact hs1.trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p))

private lemma geom_rpow_summable_and_tsum {p γ L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hr_sub : (2 : ℝ) ^ (2 - γ) < r ^ p) :
    Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (2 - γ)) ^ n / (L * r ^ n) ^ p) ∧
      ∑' n : ℕ, ((2 : ℝ) ^ (2 - γ)) ^ n / (L * r ^ n) ^ p =
        (L ^ p * (1 - (2 : ℝ) ^ (2 - γ) / r ^ p))⁻¹ := by
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have h2_pos : 0 < (2 : ℝ) ^ (2 - γ) := Real.rpow_pos_of_pos two_pos _
  have hq0 : 0 ≤ (2 : ℝ) ^ (2 - γ) / r ^ p := div_nonneg h2_pos.le hrp_pos.le
  have hq1 : (2 : ℝ) ^ (2 - γ) / r ^ p < 1 := (div_lt_one hrp_pos).mpr hr_sub
  have hrew : (fun n : ℕ ↦ ((2 : ℝ) ^ (2 - γ)) ^ n / (L * r ^ n) ^ p) =
      fun n : ℕ ↦ (L ^ p)⁻¹ * ((2 : ℝ) ^ (2 - γ) / r ^ p) ^ n := by
    ext n
    have hrn_p : (r ^ n) ^ p = (r ^ p) ^ n := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_comm (n : ℝ) p,
        Real.rpow_mul hr.le, Real.rpow_natCast]
    rw [Real.mul_rpow hL.le (pow_nonneg hr.le n), hrn_p, div_pow]
    ring
  rw [hrew]
  refine ⟨(summable_geometric_of_lt_one hq0 hq1).mul_left (L ^ p)⁻¹, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, mul_inv]

private lemma rpow_add_le_add_rpow {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hα : 1 ≤ α) :
    u ^ α + v ^ α ≤ (u + v) ^ α := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hα_pos.ne']
  · have hs_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
    have hdiv_le : ∀ {w : ℝ}, 0 ≤ w → w ≤ u + v → (w / (u + v)) ^ α ≤ w / (u + v) := by
      intro w hw0 hwle
      rcases eq_or_lt_of_le hw0 with rfl | hw_pos
      · simp [Real.zero_rpow hα_pos.ne']
      · calc (w / (u + v)) ^ α
            ≤ (w / (u + v)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (div_pos hw_pos hs_pos)
                ((div_le_one hs_pos).mpr hwle) hα
          _ = w / (u + v) := Real.rpow_one _
    have hsum_le : (u / (u + v)) ^ α + (v / (u + v)) ^ α ≤ 1 := by
      calc (u / (u + v)) ^ α + (v / (u + v)) ^ α
          ≤ u / (u + v) + v / (u + v) := add_le_add (hdiv_le hu (le_add_of_nonneg_right hv))
              (hdiv_le hv (le_add_of_nonneg_left hu))
        _ = (u + v) / (u + v) := (add_div u v (u + v)).symm
        _ = 1 := div_self hs_pos.ne'
    have hsα_pos : 0 < (u + v) ^ α := Real.rpow_pos_of_pos hs_pos α
    have hmul := mul_le_mul_of_nonneg_right hsum_le hsα_pos.le
    rw [one_mul, add_mul, Real.div_rpow hu hs_pos.le, Real.div_rpow hv hs_pos.le,
      div_mul_cancel₀ _ hsα_pos.ne', div_mul_cancel₀ _ hsα_pos.ne'] at hmul
    exact hmul

/-- Markov tail bound for `unitSquareModulusSet` from general $L^p$ origin and $\gamma$-order
increment moments on $[0, 1]^2$. -/
theorem probReal_unitSquareModulusSet_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ)} (hZ : AEMeasurable Z μ)
    {p γ C₀ A M₀ : ℝ} (hp : 0 < p) (_hγ : 0 ≤ γ) (_hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hM₀ : 0 < M₀)
    {c : ℕ → ℝ} (hc_pos : ∀ n : ℕ, 0 < c n)
    (hc_sum : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p))
    (h_val_int : Integrable (fun om ↦
      |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p) μ)
    (h_val_bd : ∫ om,
      |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p ∂μ ≤ C₀)
    (h_inc_int : ∀ p₁ p₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      Integrable (fun om ↦ |Z om p₂ - Z om p₁| ^ p) μ)
    (h_inc_bd : ∀ p₁ p₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫ om, |Z om p₂ - Z om p₁| ^ p ∂μ ≤
        A * (|p₂.1.1 - p₁.1.1| + |p₂.2.1 - p₁.2.1|) ^ γ) :
    μ.real {om | Z om ∉ unitSquareModulusSet M₀ c} ≤
      C₀ / M₀ ^ p + 4 * A * ∑' n : ℕ, ((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p := by
  have hsub : {om | Z om ∉ unitSquareModulusSet M₀ c} ⊆
      {om | M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|} ∪
      ⋃ n : ℕ, {om | c n < dyadicEdgeMax (Z om) n} := by
    intro om hom
    change ¬ (|Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ≤ M₀ ∧
      ∀ n : ℕ, dyadicEdgeMax (Z om) n ≤ c n) at hom
    push Not at hom
    by_cases h0 : M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|
    · exact Or.inl h0
    · obtain ⟨n, hn⟩ := hom (not_lt.mp h0)
      exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  have h0_le :
      μ.real {om | M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|} ≤
        C₀ / M₀ ^ p := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (.of_forall fun om ↦ Real.rpow_nonneg (abs_nonneg _) p) h_val_int (M₀ ^ p)
    have hsub0 :
        {om | M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|} ⊆
          {om | M₀ ^ p ≤
            |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p} :=
      fun om hom ↦ Real.rpow_le_rpow hM₀.le (show M₀ < _ from hom).le hp.le
    have hpow_pos : (0 : ℝ) < M₀ ^ p := Real.rpow_pos_of_pos hM₀ p
    calc μ.real {om | M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|}
        ≤ μ.real {om | M₀ ^ p ≤
            |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p} :=
          measureReal_mono hsub0
      _ ≤ (∫ om, |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p ∂μ) /
            M₀ ^ p := (le_div_iff₀' hpow_pos).mpr hmk
      _ ≤ C₀ / M₀ ^ p := by gcongr
  have hn_le : ∀ n : ℕ,
      μ.real {om | c n < dyadicEdgeMax (Z om) n} ≤
        4 * A * (((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p) := fun n ↦ by
    let H : Ω → Fin (2 ^ n) × Fin (2 ^ n + 1) → ℝ := fun om q ↦
      |Z om (unitDyadic n (q.1.1 + 1) q.1.2, unitDyadic n q.2.1 (Nat.le_of_lt_succ q.2.2)) -
        Z om (unitDyadic n q.1.1 q.1.2.le, unitDyadic n q.2.1 (Nat.le_of_lt_succ q.2.2))| ^ p
    let V : Ω → Fin (2 ^ n + 1) × Fin (2 ^ n) → ℝ := fun om q ↦
      |Z om (unitDyadic n q.1.1 (Nat.le_of_lt_succ q.1.2), unitDyadic n (q.2.1 + 1) q.2.2) -
        Z om (unitDyadic n q.1.1 (Nat.le_of_lt_succ q.1.2), unitDyadic n q.2.1 q.2.2.le)| ^ p
    have hmeas_E : AEMeasurable (fun om ↦ dyadicEdgeMax (Z om) n ^ p) μ :=
      ((continuous_dyadicEdgeMax n).measurable.comp_aemeasurable hZ).pow_const p
    have hrhs_int : Integrable (fun om ↦ (∑ q, H om q) + (∑ q, V om q)) μ :=
      (integrable_finsetSum _ fun _ _ ↦ h_inc_int _ _).add
        (integrable_finsetSum _ fun _ _ ↦ h_inc_int _ _)
    have hE_int : Integrable (fun om ↦ dyadicEdgeMax (Z om) n ^ p) μ :=
      hrhs_int.mono' hmeas_E.aestronglyMeasurable (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (dyadicEdgeMax_nonneg _ n) p)]
        exact dyadicEdgeMax_rpow_le hp.le n)
    have hstep_horiz : ∀ q, ∫ om, H om q ∂μ ≤ A * (((2 : ℝ) ^ n)⁻¹) ^ γ := fun q ↦ by
      refine (h_inc_bd _ _).trans_eq ?_
      have hx : |(unitDyadic n (q.1.1 + 1) q.1.2 : ℝ) - (unitDyadic n q.1.1 q.1.2.le : ℝ)| =
          ((2 : ℝ) ^ n)⁻¹ := by
        simp only [coe_unitDyadic, Nat.cast_add, Nat.cast_one]
        rw [show ((q.1.1 : ℝ) + 1) / (2 : ℝ) ^ n - (q.1.1 : ℝ) / (2 : ℝ) ^ n =
          ((2 : ℝ) ^ n)⁻¹ by ring, abs_of_pos (by positivity)]
      rw [hx, sub_self, abs_zero, add_zero]
    have hstep_vert : ∀ q, ∫ om, V om q ∂μ ≤ A * (((2 : ℝ) ^ n)⁻¹) ^ γ := fun q ↦ by
      refine (h_inc_bd _ _).trans_eq ?_
      have hy : |(unitDyadic n (q.2.1 + 1) q.2.2 : ℝ) - (unitDyadic n q.2.1 q.2.2.le : ℝ)| =
          ((2 : ℝ) ^ n)⁻¹ := by
        simp only [coe_unitDyadic, Nat.cast_add, Nat.cast_one]
        rw [show ((q.2.1 : ℝ) + 1) / (2 : ℝ) ^ n - (q.2.1 : ℝ) / (2 : ℝ) ^ n =
          ((2 : ℝ) ^ n)⁻¹ by ring, abs_of_pos (by positivity)]
      rw [sub_self, abs_zero, zero_add, hy]
    have hcard_le : ((2 ^ n : ℕ) : ℝ) * ((2 ^ n + 1 : ℕ) : ℝ) +
        ((2 ^ n + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ 4 * ((2 : ℝ) ^ n) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 2 zero_lt_two
      push_cast; nlinarith
    have hpow_id : ((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ γ = ((2 : ℝ) ^ (2 - γ)) ^ n := by
      have h2nn : (0 : ℝ) ≤ 2 := by norm_num
      have h1 : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * (n : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (n * 2), Nat.cast_mul, Nat.cast_ofNat,
          mul_comm]
      have h2 : (((2 : ℝ) ^ n)⁻¹) ^ γ = (2 : ℝ) ^ (-(γ * (n : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg h2nn, ← Real.rpow_mul h2nn]
        congr 1; ring
      rw [h1, h2, ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (2 - γ)) n,
        ← Real.rpow_mul h2nn]
      congr 1; ring
    have hE_bd : ∫ om, dyadicEdgeMax (Z om) n ^ p ∂μ ≤ 4 * A * ((2 : ℝ) ^ (2 - γ)) ^ n := by
      calc ∫ om, dyadicEdgeMax (Z om) n ^ p ∂μ
          ≤ ∫ om, ((∑ q, H om q) + (∑ q, V om q)) ∂μ :=
            integral_mono hE_int hrhs_int (fun _ ↦ dyadicEdgeMax_rpow_le hp.le n)
        _ = (∑ q, ∫ om, H om q ∂μ) + (∑ q, ∫ om, V om q ∂μ) := by
            rw [integral_add (integrable_finsetSum _ fun _ _ ↦ h_inc_int _ _)
              (integrable_finsetSum _ fun _ _ ↦ h_inc_int _ _),
              integral_finsetSum _ fun _ _ ↦ h_inc_int _ _,
              integral_finsetSum _ fun _ _ ↦ h_inc_int _ _]
        _ ≤ (∑ _ : Fin (2 ^ n) × Fin (2 ^ n + 1), A * (((2 : ℝ) ^ n)⁻¹) ^ γ) +
            (∑ _ : Fin (2 ^ n + 1) × Fin (2 ^ n), A * (((2 : ℝ) ^ n)⁻¹) ^ γ) :=
            add_le_add (Finset.sum_le_sum fun q _ ↦ hstep_horiz q)
              (Finset.sum_le_sum fun q _ ↦ hstep_vert q)
        _ = (((2 ^ n : ℕ) : ℝ) * ((2 ^ n + 1 : ℕ) : ℝ) +
              ((2 ^ n + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ)) *
              (A * (((2 : ℝ) ^ n)⁻¹) ^ γ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ (4 * ((2 : ℝ) ^ n) ^ 2) * (A * (((2 : ℝ) ^ n)⁻¹) ^ γ) :=
            mul_le_mul_of_nonneg_right hcard_le
              (mul_nonneg hA (Real.rpow_nonneg (by positivity) γ))
        _ = 4 * A * ((2 : ℝ) ^ (2 - γ)) ^ n := by
            rw [show (4 * ((2 : ℝ) ^ n) ^ 2) * (A * (((2 : ℝ) ^ n)⁻¹) ^ γ) =
              4 * A * (((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ γ) by ring, hpow_id]
    have hthr_pos : (0 : ℝ) < c n ^ p := Real.rpow_pos_of_pos (hc_pos n) p
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (.of_forall fun om ↦ Real.rpow_nonneg (dyadicEdgeMax_nonneg _ n) p) hE_int (c n ^ p)
    have hsub_n : {om | c n < dyadicEdgeMax (Z om) n} ⊆
        {om | c n ^ p ≤ dyadicEdgeMax (Z om) n ^ p} := fun om hom ↦
      Real.rpow_le_rpow (hc_pos n).le (show _ < _ from hom).le hp.le
    calc μ.real {om | c n < dyadicEdgeMax (Z om) n}
        ≤ μ.real {om | c n ^ p ≤ dyadicEdgeMax (Z om) n ^ p} := measureReal_mono hsub_n
      _ ≤ (∫ om, dyadicEdgeMax (Z om) n ^ p ∂μ) / c n ^ p := (le_div_iff₀' hthr_pos).mpr hmk
      _ ≤ (4 * A * ((2 : ℝ) ^ (2 - γ)) ^ n) / c n ^ p := by gcongr
      _ = 4 * A * (((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p) := by ring
  have hterm_nn : ∀ n : ℕ, 0 ≤ 4 * A * (((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p) := fun n ↦
    mul_nonneg (by positivity) (div_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) n)
      (Real.rpow_nonneg (hc_pos n).le p))
  have hUnion_le :
      μ.real (⋃ n : ℕ, {om | c n < dyadicEdgeMax (Z om) n}) ≤
        4 * A * ∑' n : ℕ, ((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p := by
    have h_enn : μ (⋃ n : ℕ, {om | c n < dyadicEdgeMax (Z om) n}) ≤
        ENNReal.ofReal (4 * A * ∑' n : ℕ, ((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p) := by
      refine (measure_iUnion_le _).trans ?_
      have hterm : ∀ n : ℕ, μ {om | c n < dyadicEdgeMax (Z om) n} ≤
          ENNReal.ofReal (4 * A * (((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p)) := fun n ↦ by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hn_le n)
      refine (tsum_le_tsum hterm).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (hc_sum.mul_left (4 * A)), tsum_mul_left]
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (tsum_nonneg fun n ↦
        div_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) n)
          (Real.rpow_nonneg (hc_pos n).le p))) h_enn
  calc μ.real {om | Z om ∉ unitSquareModulusSet M₀ c}
      ≤ μ.real ({om | M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|} ∪
            ⋃ n : ℕ, {om | c n < dyadicEdgeMax (Z om) n}) := measureReal_mono hsub
    _ ≤ μ.real {om | M₀ < |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)|} +
          μ.real (⋃ n : ℕ, {om | c n < dyadicEdgeMax (Z om) n}) := measureReal_union_le _ _
    _ ≤ C₀ / M₀ ^ p + 4 * A * ∑' n : ℕ, ((2 : ℝ) ^ (2 - γ)) ^ n / c n ^ p :=
        add_le_add h0_le hUnion_le

/-- Geometric-threshold Markov tail bound for `unitSquareModulusSet` with `c n = L * r ^ n`
when `2 ^ (2 - γ) < r ^ p`. -/
theorem probReal_unitSquareModulusSet_geom_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ)} (hZ : AEMeasurable Z μ)
    {p γ C₀ A M₀ L r : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A)
    (hM₀ : 0 < M₀) (hL : 0 < L) (hr : 0 < r) (hr_sub : (2 : ℝ) ^ (2 - γ) < r ^ p)
    (h_val_int : Integrable (fun om ↦
      |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p) μ)
    (h_val_bd : ∫ om,
      |Z om (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ^ p ∂μ ≤ C₀)
    (h_inc_int : ∀ p₁ p₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      Integrable (fun om ↦ |Z om p₂ - Z om p₁| ^ p) μ)
    (h_inc_bd : ∀ p₁ p₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫ om, |Z om p₂ - Z om p₁| ^ p ∂μ ≤
        A * (|p₂.1.1 - p₁.1.1| + |p₂.2.1 - p₁.2.1|) ^ γ) :
    μ.real {om | Z om ∉ unitSquareModulusSet M₀ (fun n ↦ L * r ^ n)} ≤
      C₀ / M₀ ^ p + 4 * A / (L ^ p * (1 - (2 : ℝ) ^ (2 - γ) / r ^ p)) := by
  obtain ⟨hsumm, htsum⟩ := geom_rpow_summable_and_tsum hL hr hr_sub
  have hbd := probReal_unitSquareModulusSet_compl_le hZ hp hγ hC₀ hA hM₀
    (fun n ↦ mul_pos hL (pow_pos hr n)) hsumm h_val_int h_val_bd h_inc_int h_inc_bd
  rw [htsum, ← div_eq_mul_inv] at hbd
  exact hbd

/-- Affine homeomorphism from $[0, 1]^2$ onto $[a, b] \times [-K, K]$. -/
noncomputable def boxAffineHomeo {a b K : ℝ} (hab : a < b) (hK : 0 < K) :
    (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ≃ₜ (Icc a b × Icc (-K) K) where
  toFun p :=
    (⟨a + (b - a) * p.1.1, by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩,
     ⟨-K + 2 * K * p.2.1, by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩)
  invFun q :=
    (⟨(q.1.1 - a) / (b - a), div_nonneg (sub_nonneg.mpr q.1.2.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [q.1.2.2])⟩,
     ⟨(q.2.1 + K) / (2 * K), div_nonneg (by linarith [q.2.2.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [q.2.2.2])⟩)
  left_inv p := by
    ext <;> dsimp <;> field_simp [(sub_pos.mpr hab).ne', hK.ne'] <;> ring
  right_inv q := by
    ext <;> dsimp <;> field_simp [(sub_pos.mpr hab).ne', hK.ne'] <;> ring
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;> refine Continuous.subtype_mk ?_ _
    · exact continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    · exact continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;> refine Continuous.subtype_mk ?_ _
    · exact ((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const _
    · exact ((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const _

/-- Definitional formula for `boxAffineHomeo`. -/
lemma boxAffineHomeo_def {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    boxAffineHomeo hab hK p =
      (⟨a + (b - a) * p.1.1, by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩,
       ⟨-K + 2 * K * p.2.1, by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩) := by rfl

/-- Modulus set on $C([a, b] \times [-K, K], \mathbb{R})$ transported from
`unitSquareModulusSet`. -/
noncomputable def boxModulusSet {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    (M₀ : ℝ) (c : ℕ → ℝ) : Set (C(Icc a b × Icc (-K) K, ℝ)) :=
  {g | g.comp ⟨boxAffineHomeo hab hK, (boxAffineHomeo hab hK).continuous⟩ ∈
    unitSquareModulusSet M₀ c}

/-- Definitional formula for `boxModulusSet`. -/
lemma boxModulusSet_def {a b K : ℝ} (hab : a < b) (hK : 0 < K) (M₀ : ℝ) (c : ℕ → ℝ) :
    boxModulusSet hab hK M₀ c =
      {g | g.comp ⟨boxAffineHomeo hab hK, (boxAffineHomeo hab hK).continuous⟩ ∈
        unitSquareModulusSet M₀ c} := by rfl

/-- Compactness of `boxModulusSet` in $C([a, b] \times [-K, K], \mathbb{R})$ for any summable
sequence `c` of dyadic edge bounds. -/
theorem isCompact_boxModulusSet {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    (M₀ : ℝ) {c : ℕ → ℝ} (hc : Summable c) :
    IsCompact (boxModulusSet hab hK M₀ c) := by
  let fwd : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Icc a b × Icc (-K) K) :=
    ⟨boxAffineHomeo hab hK, (boxAffineHomeo hab hK).continuous⟩
  let bwd : C(Icc a b × Icc (-K) K, Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
    ⟨(boxAffineHomeo hab hK).symm, (boxAffineHomeo hab hK).symm.continuous⟩
  let ψ : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) → C(Icc a b × Icc (-K) K, ℝ) :=
    fun f ↦ f.comp bwd
  have hcont : Continuous ψ := ContinuousMap.continuous_precomp bwd
  have heq : boxModulusSet hab hK M₀ c = ψ '' unitSquareModulusSet M₀ c := by
    ext g; constructor
    · intro hg
      refine ⟨g.comp fwd, hg, ?_⟩
      ext q; simp [ψ, fwd, bwd]
    · rintro ⟨f, hf, rfl⟩
      have heq' : (ψ f).comp fwd = f := by
        ext p; simp [ψ, fwd, bwd]
      rw [boxModulusSet_def]
      change (ψ f).comp fwd ∈ unitSquareModulusSet M₀ c
      rw [heq']
      exact hf
  rw [heq]; exact (isCompact_unitSquareModulusSet M₀ hc).image hcont

/-- Compactness of `boxModulusSet` for geometrically decaying dyadic bounds `L * r ^ n`
with `0 ≤ r < 1`. -/
theorem isCompact_boxModulusSet_geom {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    (M₀ L r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsCompact (boxModulusSet hab hK M₀ (fun n ↦ L * r ^ n)) :=
  isCompact_boxModulusSet hab hK M₀ ((summable_geometric_of_lt_one hr0 hr1).mul_left L)

/-- Markov tail bound for `boxModulusSet` from general $L^p$ moment and anisotropic
$(\alpha, \beta)$ increment bounds ($1 \le \alpha \le \beta$) on $[a, b] \times [-K, K]$. -/
theorem probReal_boxModulusSet_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    {Z : Ω → C(Icc a b × Icc (-K) K, ℝ)} (hZ : AEMeasurable Z μ)
    {p α β C₀ A_st M₀ : ℝ} (hp : 0 < p) (hα : 1 ≤ α) (hαβ : α ≤ β)
    (hC₀ : 0 ≤ C₀) (hAst : 0 ≤ A_st) (hM₀ : 0 < M₀)
    {c : ℕ → ℝ} (hc_pos : ∀ n : ℕ, 0 < c n)
    (hc_sum : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (2 - α)) ^ n / c n ^ p))
    (h_val_int : ∀ q : Icc a b × Icc (-K) K, Integrable (fun om ↦ |Z om q| ^ p) μ)
    (h_val_bd : ∀ q : Icc a b × Icc (-K) K, ∫ om, |Z om q| ^ p ∂μ ≤ C₀)
    (h_inc_int : ∀ q₁ q₂ : Icc a b × Icc (-K) K,
      Integrable (fun om ↦ |Z om q₂ - Z om q₁| ^ p) μ)
    (h_inc_bd : ∀ q₁ q₂ : Icc a b × Icc (-K) K,
      ∫ om, |Z om q₂ - Z om q₁| ^ p ∂μ ≤
        A_st * (|q₂.1.1 - q₁.1.1| ^ α + |q₂.2.1 - q₁.2.1| ^ β)) :
    μ.real {om | Z om ∉ boxModulusSet hab hK M₀ c} ≤
      C₀ / M₀ ^ p +
        4 * (max ((b - a) ^ α) ((2 * K) ^ β) * A_st) *
          ∑' n : ℕ, ((2 : ℝ) ^ (2 - α)) ^ n / c n ^ p := by
  let fwd : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Icc a b × Icc (-K) K) :=
    ⟨boxAffineHomeo hab hK, (boxAffineHomeo hab hK).continuous⟩
  let Z0 : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) :=
    fun om ↦ (Z om).comp fwd
  have hZ0 : AEMeasurable Z0 μ :=
    (ContinuousMap.continuous_precomp fwd).measurable.comp_aemeasurable hZ
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos hαβ
  let A₀ : ℝ := max ((b - a) ^ α) ((2 * K) ^ β) * A_st
  have hA₀ : 0 ≤ A₀ := mul_nonneg (le_max_of_le_left
    (Real.rpow_nonneg (sub_pos.mpr hab).le α)) hAst
  refine probReal_unitSquareModulusSet_compl_le hZ0 hp hα_pos.le hC₀ hA₀ hM₀
    hc_pos hc_sum (h_val_int _) (h_val_bd _) (fun p₁ p₂ ↦ h_inc_int _ _) fun p₁ p₂ ↦ ?_
  refine (h_inc_bd _ _).trans ?_
  have ht_eq : |(boxAffineHomeo hab hK p₂).1.1 - (boxAffineHomeo hab hK p₁).1.1| =
      (b - a) * |p₂.1.1 - p₁.1.1| := by
    simp only [boxAffineHomeo_def]
    rw [show a + (b - a) * p₂.1.1 - (a + (b - a) * p₁.1.1) =
          (b - a) * (p₂.1.1 - p₁.1.1) by ring,
      abs_mul, abs_of_pos (sub_pos.mpr hab)]
  have hx_eq : |(boxAffineHomeo hab hK p₂).2.1 - (boxAffineHomeo hab hK p₁).2.1| =
      (2 * K) * |p₂.2.1 - p₁.2.1| := by
    simp only [boxAffineHomeo_def]
    rw [show -K + 2 * K * p₂.2.1 - (-K + 2 * K * p₁.2.1) =
          (2 * K) * (p₂.2.1 - p₁.2.1) by ring,
      abs_mul, abs_of_pos (by positivity)]
  have hp2_le : |p₂.2.1 - p₁.2.1| ≤ 1 := abs_le.mpr ⟨by linarith [p₁.2.2.2, p₂.2.2.1],
    by linarith [p₁.2.2.1, p₂.2.2.2]⟩
  have hβ_le_α : |p₂.2.1 - p₁.2.1| ^ β ≤ |p₂.2.1 - p₁.2.1| ^ α := by
    rcases eq_or_lt_of_le (abs_nonneg (p₂.2.1 - p₁.2.1)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hβ_pos.ne', Real.zero_rpow hα_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hp2_le hαβ
  have hsum_α : |p₂.1.1 - p₁.1.1| ^ α + |p₂.2.1 - p₁.2.1| ^ α ≤
      (|p₂.1.1 - p₁.1.1| + |p₂.2.1 - p₁.2.1|) ^ α :=
    rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα
  dsimp only [fwd]
  change A_st * (|(boxAffineHomeo hab hK p₂).1.1 - (boxAffineHomeo hab hK p₁).1.1| ^ α +
    |(boxAffineHomeo hab hK p₂).2.1 - (boxAffineHomeo hab hK p₁).2.1| ^ β) ≤ _
  rw [ht_eq, hx_eq, Real.mul_rpow (sub_pos.mpr hab).le (abs_nonneg _),
    Real.mul_rpow (by positivity) (abs_nonneg _)]
  calc A_st * ((b - a) ^ α * |p₂.1.1 - p₁.1.1| ^ α + (2 * K) ^ β * |p₂.2.1 - p₁.2.1| ^ β)
      ≤ A_st * (max ((b - a) ^ α) ((2 * K) ^ β) * |p₂.1.1 - p₁.1.1| ^ α +
          max ((b - a) ^ α) ((2 * K) ^ β) * |p₂.2.1 - p₁.2.1| ^ β) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = A₀ * (|p₂.1.1 - p₁.1.1| ^ α + |p₂.2.1 - p₁.2.1| ^ β) := by dsimp [A₀]; ring
    _ ≤ A₀ * (|p₂.1.1 - p₁.1.1| + |p₂.2.1 - p₁.2.1|) ^ α := by gcongr; linarith

/-- Geometric-threshold Markov tail bound for `boxModulusSet` with `c n = L * r ^ n`
when `2 ^ (2 - α) < r ^ p`. -/
theorem probReal_boxModulusSet_geom_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    {Z : Ω → C(Icc a b × Icc (-K) K, ℝ)} (hZ : AEMeasurable Z μ)
    {p α β C₀ A_st M₀ L r : ℝ} (hp : 0 < p) (hα : 1 ≤ α) (hαβ : α ≤ β)
    (hC₀ : 0 ≤ C₀) (hAst : 0 ≤ A_st) (hM₀ : 0 < M₀) (hL : 0 < L) (hr : 0 < r)
    (hr_sub : (2 : ℝ) ^ (2 - α) < r ^ p)
    (h_val_int : ∀ q : Icc a b × Icc (-K) K, Integrable (fun om ↦ |Z om q| ^ p) μ)
    (h_val_bd : ∀ q : Icc a b × Icc (-K) K, ∫ om, |Z om q| ^ p ∂μ ≤ C₀)
    (h_inc_int : ∀ q₁ q₂ : Icc a b × Icc (-K) K,
      Integrable (fun om ↦ |Z om q₂ - Z om q₁| ^ p) μ)
    (h_inc_bd : ∀ q₁ q₂ : Icc a b × Icc (-K) K,
      ∫ om, |Z om q₂ - Z om q₁| ^ p ∂μ ≤
        A_st * (|q₂.1.1 - q₁.1.1| ^ α + |q₂.2.1 - q₁.2.1| ^ β)) :
    μ.real {om | Z om ∉ boxModulusSet hab hK M₀ (fun n ↦ L * r ^ n)} ≤
      C₀ / M₀ ^ p +
        4 * (max ((b - a) ^ α) ((2 * K) ^ β) * A_st) /
          (L ^ p * (1 - (2 : ℝ) ^ (2 - α) / r ^ p)) := by
  obtain ⟨hsumm, htsum⟩ := geom_rpow_summable_and_tsum hL hr hr_sub
  have hbd := probReal_boxModulusSet_compl_le hab hK hZ hp hα hαβ hC₀ hAst hM₀
    (fun n ↦ mul_pos hL (pow_pos hr n)) hsumm h_val_int h_val_bd h_inc_int h_inc_bd
  rw [htsum, ← div_eq_mul_inv] at hbd
  exact hbd

end BoxMarkovAndAffineTransport

section ExhaustionAndTightness

/-- `Set.Ioc (0 : ℝ) T` is locally compact as an intersection of an open and a closed subset
of $\mathbb{R}$. -/
scoped instance instLocallyCompactSpaceIoc (T : ℝ) : LocallyCompactSpace (Ioc (0 : ℝ) T) := by
  have h : Ioc (0 : ℝ) T = Ioi (0 : ℝ) ∩ Iic T := Ioi_inter_Iic.symm
  rw [h]
  exact ((isOpen_Ioi.isLocallyClosed).inter isClosed_Iic.isLocallyClosed).locallyCompactSpace

/-- Coordinate restriction map $C(X, \mathbb{R}) \to \prod_{n \in \mathbb{N}} C(B_n, \mathbb{R})$
induced by a family of continuous maps $\iota_n : B_n \to X$. -/
def restrictSeq {X : Type*} [TopologicalSpace X] {B : ℕ → Type*}
    [∀ n, TopologicalSpace (B n)] (ι : ∀ n, B n → X) (hι : ∀ n, Continuous (ι n))
    (f : C(X, ℝ)) (n : ℕ) : C(B n, ℝ) :=
  f.comp ⟨ι n, hι n⟩

/-- Definitional formula for `restrictSeq`. -/
lemma restrictSeq_def {X : Type*} [TopologicalSpace X] {B : ℕ → Type*}
    [∀ n, TopologicalSpace (B n)] (ι : ∀ n, B n → X) (hι : ∀ n, Continuous (ι n))
    (f : C(X, ℝ)) (n : ℕ) :
    restrictSeq ι hι f n = f.comp ⟨ι n, hι n⟩ := by rfl

/-- When compact spaces $B_n$ inject continuously into a $T_2$ space $X$ with monotone ranges
whose interiors cover $X$, `restrictSeq ι hι` is a closed topological embedding into
$\prod_n C(B_n, \mathbb{R})$. -/
theorem isClosedEmbedding_restrictSeq {X : Type*} [TopologicalSpace X] [T2Space X]
    {B : ℕ → Type*} [∀ n, TopologicalSpace (B n)] [∀ n, CompactSpace (B n)]
    (ι : ∀ n, B n → X) (hι_cont : ∀ n, Continuous (ι n))
    (hι_inj : ∀ n, Function.Injective (ι n))
    (hι_mono : Monotone fun n ↦ range (ι n))
    (hι_cov : ∀ x : X, ∃ n, range (ι n) ∈ 𝓝 x) :
    Topology.IsClosedEmbedding (restrictSeq ι hι_cont) := by
  have hcont : Continuous (restrictSeq ι hι_cont) :=
    continuous_pi fun n ↦ ContinuousMap.continuous_precomp ⟨ι n, hι_cont n⟩
  have hinj : Function.Injective (restrictSeq ι hι_cont) := by
    intro f g hfg
    ext x
    obtain ⟨n, hn⟩ := hι_cov x
    obtain ⟨y, rfl⟩ := mem_of_mem_nhds hn
    exact congrArg (fun h ↦ h n y) hfg
  have hind : Topology.IsInducing (restrictSeq ι hι_cont) := by
    rw [Topology.isInducing_iff_nhds]
    intro f
    refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
    have hco : (inferInstance : TopologicalSpace C(X, ℝ)) =
        TopologicalSpace.generateFrom (image2 (fun K U ↦ {g : C(X, ℝ) | MapsTo g K U})
          {K | IsCompact K} {t | IsOpen t}) := ContinuousMap.compactOpen_eq
    have hnhds_eq : 𝓝 f = @nhds C(X, ℝ)
        (TopologicalSpace.generateFrom (image2 (fun K U ↦ {g : C(X, ℝ) | MapsTo g K U})
          {K | IsCompact K} {t | IsOpen t})) f :=
      congrArg (fun τ ↦ @nhds C(X, ℝ) τ f) hco
    rw [hnhds_eq, nhds_generateFrom]
    refine le_iInf₂ fun s ⟨hfs, ⟨K, hK, U, hU, hs⟩⟩ ↦ ?_
    subst hs
    have hcov_K : K ⊆ ⋃ n, interior (range (ι n)) := fun x _ ↦
      mem_iUnion.mpr (let ⟨n, hn⟩ := hι_cov x; ⟨n, mem_interior_iff_mem_nhds.mpr hn⟩)
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun n ↦ interior (range (ι n)))
      (fun _ ↦ isOpen_interior) hcov_K
    let m : ℕ := T.sup id
    have hKm : K ⊆ range (ι m) := by
      intro x hx
      obtain ⟨n, hnT, hxn⟩ := mem_iUnion₂.mp (hT hx)
      exact hι_mono (Finset.le_sup (f := id) hnT) (interior_subset hxn)
    let K' : Set (B m) := (ι m) ⁻¹' K
    have hK'_comp : IsCompact K' := (hK.isClosed.preimage (hι_cont m)).isCompact
    let V : Set C(B m, ℝ) := {h | MapsTo h K' U}
    have hV_open : IsOpen V := by
      have hco_m : (inferInstance : TopologicalSpace C(B m, ℝ)) =
          TopologicalSpace.generateFrom (image2 (fun K U ↦ {g : C(B m, ℝ) | MapsTo g K U})
            {K | IsCompact K} {t | IsOpen t}) := ContinuousMap.compactOpen_eq
      have hopen_eq : IsOpen V = @IsOpen C(B m, ℝ)
          (TopologicalSpace.generateFrom (image2 (fun K U ↦ {g : C(B m, ℝ) | MapsTo g K U})
            {K | IsCompact K} {t | IsOpen t})) V :=
        congrArg (fun τ ↦ @IsOpen C(B m, ℝ) τ V) hco_m
      rw [hopen_eq]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨K', hK'_comp, U, hU, rfl⟩
    have hfV : restrictSeq ι hι_cont f m ∈ V := fun y hy ↦ hfs hy
    have hpre_nhds :
        (fun z : ∀ n, C(B n, ℝ) ↦ z m) ⁻¹' V ∈ 𝓝 (restrictSeq ι hι_cont f) :=
      (hV_open.preimage (continuous_apply m)).mem_nhds hfV
    refine le_principal_iff.mpr (mem_comap.mpr ⟨(fun z : ∀ n, C(B n, ℝ) ↦ z m) ⁻¹' V,
      hpre_nhds, ?_⟩)
    intro g hg x hx
    obtain ⟨y, hy_eq⟩ := hKm hx
    rw [← hy_eq]
    exact hg (by simpa only [K', mem_preimage, hy_eq] using hx)
  have hclosed : IsClosed (range (restrictSeq ι hι_cont)) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hcompat : ∀ (n m : ℕ) (u : B n) (v : B m), ι n u = ι m v → z n u = z m v := by
      intro n m u v huv
      let φ : (∀ k, C(B k, ℝ)) → ℝ := fun w ↦ w n u - w m v
      have hφ_cont : Continuous φ := by fun_prop
      have hsub : range (restrictSeq ι hι_cont) ⊆ φ ⁻¹' {0} := by
        rintro _ ⟨g, rfl⟩
        simp only [mem_preimage, mem_singleton_iff, φ, restrictSeq_def, ContinuousMap.coe_comp,
          ContinuousMap.coe_mk, Function.comp_apply, huv, sub_self]
      have hz_mem : z ∈ φ ⁻¹' {0} :=
        (isClosed_singleton.preimage hφ_cont).closure_subset_iff.mpr hsub hz
      exact sub_eq_zero.mp hz_mem
    have hchoice : ∀ x : X, ∃ n, ∃ u : B n, ι n u = x := fun x ↦
      let ⟨n, hn⟩ := hι_cov x
      ⟨n, mem_of_mem_nhds hn⟩
    let fFun : X → ℝ := fun x ↦ z (hchoice x).choose (hchoice x).choose_spec.choose
    have hf_eq : ∀ (m : ℕ) (w : B m), fFun (ι m w) = z m w := fun m w ↦
      hcompat _ m _ w (hchoice (ι m w)).choose_spec.choose_spec
    have hf_cont : Continuous fFun := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨m, hm⟩ := hι_cov x
      obtain ⟨v, rfl⟩ := mem_of_mem_nhds hm
      have hv_eq : fFun (ι m v) = z m v := hf_eq m v
      have hce_m : Topology.IsClosedEmbedding (ι m) := (hι_cont m).isClosedEmbedding (hι_inj m)
      rw [ContinuousAt, hv_eq, Metric.tendsto_nhds]
      intro ε hε
      have hnhds : (z m) ⁻¹' Metric.ball (z m v) ε ∈ 𝓝 v :=
        (z m).continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
      rw [hce_m.isInducing.nhds_eq_comap, mem_comap] at hnhds
      obtain ⟨W, hW, hW_sub⟩ := hnhds
      filter_upwards [Filter.inter_mem hW hm] with y ⟨hyW, hy_mem⟩
      obtain ⟨u, rfl⟩ := hy_mem
      rw [hf_eq m u]
      exact hW_sub hyW
    refine ⟨⟨fFun, hf_cont⟩, funext fun m ↦ ?_⟩
    ext w
    exact hf_eq m w
  exact ⟨⟨hind, hinj⟩, hclosed⟩

/-- Preimages of coordinate-wise compact sets under `restrictSeq` are compact when
`restrictSeq` is a closed embedding. -/
lemma isCompact_restrictSeq_pi {X : Type*} [TopologicalSpace X] {B : ℕ → Type*}
    [∀ n, TopologicalSpace (B n)] (ι : ∀ n, B n → X) (hι : ∀ n, Continuous (ι n))
    (hce : Topology.IsClosedEmbedding (restrictSeq ι hι)) (S : ∀ n, Set C(B n, ℝ))
    (hS : ∀ n, IsCompact (S n)) :
    IsCompact {f : C(X, ℝ) | ∀ n, restrictSeq ι hι f n ∈ S n} := by
  have heq : {f : C(X, ℝ) | ∀ n, restrictSeq ι hι f n ∈ S n} =
      restrictSeq ι hι ⁻¹' (univ.pi S) := by ext f; simp
  rw [heq]
  exact hce.isProperMap.isCompact_preimage (isCompact_univ_pi hS)

/-- Tightness criterion on $C(I, C(\mathbb{R}))$ from coordinate-wise compact modulus sets
controlling all sufficiently large indices $N \ge N_0(n)$ at each exhaustion stage $n$. -/
theorem isTightMeasureSet_of_exhaustion_stages
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {I : Type*} [TopologicalSpace I] [LocallyCompactSpace I]
    {B : ℕ → Type*} [∀ n, TopologicalSpace (B n)]
    [∀ n, PolishSpace C(B n, ℝ)]
    (ι : ∀ n, B n → I × ℝ) (hι : ∀ n, Continuous (ι n))
    (hce : Topology.IsClosedEmbedding (restrictSeq ι hι))
    {Z : ∀ N : ℕ, Ω N → C(I, C(ℝ, ℝ))} (hZ : ∀ N, AEMeasurable (Z N) (P N))
    (hstages : ∀ (ε : ℝ), 0 < ε → ∀ n : ℕ, ∃ (N₀ : ℕ) (S₀ : Set C(B n, ℝ)),
      IsCompact S₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (P N).real {om | restrictSeq ι hι
          ((@Homeomorph.curry I ℝ ℝ _ _ _ _ inferInstance).symm (Z N om)) n ∉ S₀} ≤
          ε * (1 / 2 : ℝ) ^ (n + 1)) :
    IsTightMeasureSet {μ | ∃ N : ℕ, (((P N).map (Z N)) : Measure C(I, C(ℝ, ℝ))) = μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε_enn hε_enn
  let ε : ℝ := if ε_enn = ⊤ then 1 else ε_enn.toReal
  have hε_pos : 0 < ε := by
    by_cases htop : ε_enn = ⊤
    · simp [ε, htop]
    · simp only [ε, htop, ite_false]
      exact ENNReal.toReal_pos hε_enn.ne' htop
  have hε_le : ENNReal.ofReal ε ≤ ε_enn := by
    by_cases htop : ε_enn = ⊤
    · simp [htop]
    · simp only [ε, htop, ite_false, ENNReal.ofReal_toReal htop, le_rfl]
  let curryH : C(I × ℝ, ℝ) ≃ₜ C(I, C(ℝ, ℝ)) :=
    @Homeomorph.curry I ℝ ℝ _ _ _ _ inferInstance
  let restMap : (n : ℕ) → C(I, C(ℝ, ℝ)) → C(B n, ℝ) := fun n f ↦
    restrictSeq ι hι (curryH.symm f) n
  have hrest_cont : ∀ n, Continuous (restMap n) := fun n ↦
    (ContinuousMap.continuous_precomp ⟨ι n, hι n⟩).comp curryH.symm.continuous
  have hstage_n : ∀ n : ℕ, ∃ S : Set C(B n, ℝ), IsCompact S ∧ ∀ N : ℕ,
      (P N).map (Z N) ((restMap n) ⁻¹' Sᶜ) ≤
        ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨N₀, S₀, hS₀_comp, hS₀_bd⟩ := hstages ε hε_pos n
    have hfin : ∀ N : ℕ, ∃ F : Set C(B n, ℝ), IsCompact F ∧
        (P N).map (Z N) ((restMap n) ⁻¹' Fᶜ) ≤
          ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
      intro N
      have haem_n : AEMeasurable (fun om ↦ restMap n (Z N om)) (P N) :=
        (hrest_cont n).measurable.comp_aemeasurable (hZ N)
      let μn : Measure C(B n, ℝ) := (P N).map (fun om ↦ restMap n (Z N om))
      have hprob_n : IsProbabilityMeasure μn :=
        (Measure.isProbabilityMeasure_map_iff haem_n).mpr inferInstance
      have htight_n : IsTightMeasureSet ({μn} : Set (Measure C(B n, ℝ))) :=
        MeasureTheory.isTightMeasureSet_singleton
      obtain ⟨F, hF_comp, hF_bd⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        htight_n (ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)))
        (ENNReal.ofReal_pos.mpr (by positivity))
      refine ⟨F, hF_comp, ?_⟩
      have hmap_eq : (P N).map (Z N) ((restMap n) ⁻¹' Fᶜ) = μn Fᶜ := by
        rw [Measure.map_apply_of_aemeasurable (hZ N)
              (hF_comp.measurableSet.compl.preimage (hrest_cont n).measurable),
          Measure.map_apply_of_aemeasurable haem_n hF_comp.measurableSet.compl]
        rfl
      rw [hmap_eq]
      exact hF_bd μn (mem_singleton _)
    choose F hF_comp hF_bd using hfin
    let S : Set C(B n, ℝ) := S₀ ∪ ⋃ N ∈ Finset.range N₀, F N
    have hS_comp : IsCompact S :=
      hS₀_comp.union ((Finset.range N₀).isCompact_biUnion fun N _ ↦ hF_comp N)
    refine ⟨S, hS_comp, fun N ↦ ?_⟩
    by_cases hN : N₀ ≤ N
    · have hsub : Sᶜ ⊆ S₀ᶜ := compl_subset_compl.mpr subset_union_left
      have hle1 : (P N).map (Z N) ((restMap n) ⁻¹' Sᶜ) ≤
          (P N).map (Z N) ((restMap n) ⁻¹' S₀ᶜ) :=
        measure_mono (preimage_mono hsub)
      have hmap_eq : (P N).map (Z N) ((restMap n) ⁻¹' S₀ᶜ) =
          P N {om | restMap n (Z N om) ∉ S₀} := by
        rw [Measure.map_apply_of_aemeasurable (hZ N)
          (hS₀_comp.measurableSet.compl.preimage (hrest_cont n).measurable)]
        rfl
      have hreal_enn : P N {om | restMap n (Z N om) ∉ S₀} =
          ENNReal.ofReal ((P N).real {om | restMap n (Z N om) ∉ S₀}) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (P N) _)]
      rw [hmap_eq, hreal_enn] at hle1
      exact hle1.trans (ENNReal.ofReal_le_ofReal (hS₀_bd N hN))
    · have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr (lt_of_not_ge hN)
      have hsub : Sᶜ ⊆ (F N)ᶜ := compl_subset_compl.mpr
        (subset_union_of_subset_right (subset_biUnion_of_mem hmem) _)
      exact (measure_mono (preimage_mono hsub)).trans (hF_bd N)
  choose S hS_comp hS_bd using hstage_n
  let K₀ : Set C(I × ℝ, ℝ) := {f | ∀ n, restrictSeq ι hι f n ∈ S n}
  have hK₀_comp : IsCompact K₀ := isCompact_restrictSeq_pi ι hι hce S hS_comp
  let K : Set C(I, C(ℝ, ℝ)) := curryH '' K₀
  refine ⟨K, hK₀_comp.image curryH.continuous, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hK_compl : Kᶜ = ⋃ n : ℕ, (restMap n) ⁻¹' (S n)ᶜ := by
    ext g
    simp only [mem_compl_iff, mem_image, K, K₀, mem_ofPred_eq, mem_iUnion, mem_preimage, restMap]
    constructor
    · intro hg
      by_contra! hall
      exact hg ⟨curryH.symm g, hall, curryH.apply_symm_apply g⟩
    · rintro ⟨n, hn⟩ ⟨f, hf, rfl⟩
      exact hn (by simpa only [Homeomorph.symm_apply_apply] using hf n)
  rw [hK_compl]
  refine (measure_iUnion_le _).trans ?_
  refine (tsum_le_tsum fun n ↦ hS_bd n N).trans ?_
  have hsum_real : Summable (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).comp_injective
      Nat.succ_injective
  have htsum_eq : ∑' n : ℕ, ε * (1 / 2 : ℝ) ^ (n + 1) = ε := by
    have hrew : (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ (n + 1)) =
        fun n ↦ (ε * (1 / 2)) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real, htsum_eq]
  exact hε_le

/-- Exhaustion boxes $B^{\mathrm{ns}}_n = [0, T] \times [-(n+1), n+1]$ for
$C([0, T], C(\mathbb{R}))$. -/
abbrev NearStatBox (T : ℝ) (n : ℕ) : Type :=
  Icc (0 : ℝ) T × Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)

/-- Canonical inclusion `NearStatBox T n → Icc (0 : ℝ) T × ℝ`. -/
def nearStatBoxIncl (T : ℝ) (n : ℕ) : NearStatBox T n → Icc (0 : ℝ) T × ℝ :=
  fun p ↦ (p.1, p.2.1)

/-- Definitional formula for `nearStatBoxIncl`. -/
lemma nearStatBoxIncl_def (T : ℝ) (n : ℕ) (p : NearStatBox T n) :
    nearStatBoxIncl T n p = (p.1, p.2.1) := by rfl

/-- Continuity of `nearStatBoxIncl`. -/
@[fun_prop]
lemma continuous_nearStatBoxIncl (T : ℝ) (n : ℕ) : Continuous (nearStatBoxIncl T n) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

/-- Closed exhaustion embedding for $C([0, T] \times \mathbb{R}, \mathbb{R})$. -/
lemma isClosedEmbedding_restrictSeq_nearStat (T : ℝ) :
    Topology.IsClosedEmbedding
      (restrictSeq (nearStatBoxIncl T) (continuous_nearStatBoxIncl T)) := by
  refine isClosedEmbedding_restrictSeq (nearStatBoxIncl T) (continuous_nearStatBoxIncl T)
    (fun n p q hpq ↦ Prod.ext (Prod.ext_iff.mp hpq).1 (Subtype.ext (Prod.ext_iff.mp hpq).2))
    (fun m n hmn p ⟨q, hq⟩ ↦ ?_) (fun ⟨t, x⟩ ↦ ?_)
  · refine ⟨(q.1, ⟨q.2.1, ?_, ?_⟩), hq⟩
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith [q.2.2.1]
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith [q.2.2.2]
  · obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have h_nhds : (univ : Set (Icc (0 : ℝ) T)) ×ˢ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) ∈
        𝓝 (t, x) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem
        (Icc_mem_nhds (a := -(n + 1 : ℝ)) (b := (n + 1 : ℝ))
          (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))
    refine ⟨n, Filter.mem_of_superset h_nhds ?_⟩
    rintro ⟨s, y⟩ ⟨_, hy1, hy2⟩
    exact ⟨(s, ⟨y, hy1, hy2⟩), rfl⟩

/-- `C(Icc (0 : ℝ) T, C(ℝ, ℝ))` is a Polish space. -/
scoped instance instPolishSpaceNearStatCont (T : ℝ) : PolishSpace C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := by
  let hce := isClosedEmbedding_restrictSeq_nearStat T
  have hpol_dom : PolishSpace C(Icc (0 : ℝ) T × ℝ, ℝ) := hce.polishSpace
  let curryH : C(Icc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
    @Homeomorph.curry (Icc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
  exact curryH.symm.isClosedEmbedding.polishSpace

/-- Exhaustion boxes $B^{\mathrm{nw}}_n = [T/(n+2), T] \times [-(n+1), n+1]$ for
$C((0, T], C(\mathbb{R}))$. -/
abbrev NarrowWedgeBox (T : ℝ) (n : ℕ) : Type :=
  Icc (T / ((n : ℝ) + 2)) T × Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)

/-- Canonical inclusion `NarrowWedgeBox T n → Ioc (0 : ℝ) T × ℝ` when `0 < T`. -/
def narrowWedgeBoxIncl {T : ℝ} (hT : 0 < T) (n : ℕ) :
    NarrowWedgeBox T n → Ioc (0 : ℝ) T × ℝ :=
  fun p ↦ (⟨p.1.1, lt_of_lt_of_le (div_pos hT (by positivity)) p.1.2.1, p.1.2.2⟩, p.2.1)

/-- Definitional formula for `narrowWedgeBoxIncl`. -/
lemma narrowWedgeBoxIncl_def {T : ℝ} (hT : 0 < T) (n : ℕ) (p : NarrowWedgeBox T n) :
    narrowWedgeBoxIncl hT n p =
      (⟨p.1.1, lt_of_lt_of_le (div_pos hT (by positivity)) p.1.2.1, p.1.2.2⟩, p.2.1) := by rfl

/-- Continuity of `narrowWedgeBoxIncl`. -/
@[fun_prop]
lemma continuous_narrowWedgeBoxIncl {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Continuous (narrowWedgeBoxIncl hT n) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- Closed exhaustion embedding for $C((0, T] \times \mathbb{R}, \mathbb{R})$ when $T > 0$. -/
lemma isClosedEmbedding_restrictSeq_narrowWedge {T : ℝ} (hT : 0 < T) :
    Topology.IsClosedEmbedding
      (restrictSeq (narrowWedgeBoxIncl hT) (continuous_narrowWedgeBoxIncl hT)) := by
  refine isClosedEmbedding_restrictSeq (narrowWedgeBoxIncl hT) (continuous_narrowWedgeBoxIncl hT)
    ?_ (fun m n hmn p ⟨q, hq⟩ ↦ ?_) (fun ⟨t, x⟩ ↦ ?_)
  · rintro n ⟨⟨t₁, _⟩, ⟨x₁, _⟩⟩ ⟨⟨t₂, _⟩, ⟨x₂, _⟩⟩ hpq
    simp only [narrowWedgeBoxIncl_def, Prod.mk.injEq] at hpq
    have ht_eq : t₁ = t₂ := congrArg Subtype.val hpq.1
    exact Prod.ext (Subtype.ext ht_eq) (Subtype.ext hpq.2)
  · have hdiv : T / ((n : ℝ) + 2) ≤ T / ((m : ℝ) + 2) := by
      have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 ≤ n + 2)
      exact div_le_div_of_nonneg_left hT.le (by positivity) hmn'
    refine ⟨(⟨q.1.1, hdiv.trans q.1.2.1, q.1.2.2⟩, ⟨q.2.1, ?_, ?_⟩), ?_⟩
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith [q.2.2.1]
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith [q.2.2.2]
    · ext <;> simp [← hq, narrowWedgeBoxIncl_def]
  · obtain ⟨k₁, hk₁⟩ := exists_nat_gt (T / t.1)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt |x|
    let n : ℕ := max k₁ k₂
    have ht_lo : T / ((n : ℝ) + 2) < t.1 := by
      have hk1' : T / t.1 < (n : ℝ) + 2 := by
        have hkn : (k₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left k₁ k₂
        linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
        ((div_lt_iff₀ t.2.1).mp hk1' |>.trans_eq (mul_comm _ _))
    have h_nhds : (Subtype.val ⁻¹' Ici (T / ((n : ℝ) + 2)) : Set (Ioc (0 : ℝ) T)) ×ˢ
        Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) ∈ 𝓝 (t, x) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (Ici_mem_nhds ht_lo))
        (Icc_mem_nhds (a := -(n + 1 : ℝ)) (b := (n + 1 : ℝ))
          (by have hkn : (k₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right k₁ k₂
              linarith [neg_abs_le x])
          (by have hkn : (k₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right k₁ k₂
              linarith [le_abs_self x]))
    refine ⟨n, Filter.mem_of_superset h_nhds ?_⟩
    rintro ⟨⟨s, hs⟩, y⟩ ⟨hs1, hy1, hy2⟩
    refine ⟨(⟨s, hs1, hs.2⟩, ⟨y, hy1, hy2⟩), rfl⟩

/-- `C(Ioc (0 : ℝ) T, C(ℝ, ℝ))` is a Polish space given an explicit proof `0 < T`. -/
lemma polishSpace_narrowWedgeCont {T : ℝ} (hT : 0 < T) :
    PolishSpace C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := by
  let hce := isClosedEmbedding_restrictSeq_narrowWedge hT
  have hpol_dom : PolishSpace C(Ioc (0 : ℝ) T × ℝ, ℝ) := hce.polishSpace
  let curryH : C(Ioc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
    @Homeomorph.curry (Ioc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
  exact curryH.symm.isClosedEmbedding.polishSpace

/-- `C(Ioc (0 : ℝ) T, C(ℝ, ℝ))` is a Polish space when `0 < T`. -/
scoped instance instPolishSpaceNarrowWedgeCont {T : ℝ} [Fact (0 < T)] :
    PolishSpace C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  polishSpace_narrowWedgeCont Fact.out

/-- Existence of a weakly convergent subsequence on a Polish space from tightness. -/
theorem exists_subseq_tendsto_of_isTightMeasureSet {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [PolishSpace M] [BorelSpace M] (μ : ℕ → ProbabilityMeasure M)
    (h_tight : IsTightMeasureSet {x | ∃ N : ℕ, (μ N : Measure M) = x}) :
    ∃ (ν : ProbabilityMeasure M) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hcomp : IsCompact (closure (range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    simpa only [mem_range, exists_exists_eq_and] using h_tight
  obtain ⟨ν, _, φ, hφ, hlim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
  exact ⟨ν, φ, hφ, hlim⟩

/-- Full-sequence weak convergence from tightness on a Polish space when every subsequential
limit equals a fixed probability measure `ν`. -/
theorem tendsto_of_isTightMeasureSet_unique_subseq {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [PolishSpace M] [BorelSpace M] (μ : ℕ → ProbabilityMeasure M)
    {ν : ProbabilityMeasure M}
    (h_tight : IsTightMeasureSet {x | ∃ N : ℕ, (μ N : Measure M) = x})
    (h_uniq : ∀ (φ : ℕ → ℕ) (ν' : ProbabilityMeasure M),
      StrictMono φ → Tendsto (μ ∘ φ) atTop (𝓝 ν') → ν' = ν) :
    Tendsto μ atTop (𝓝 ν) := by
  by_contra hnot
  rw [tendsto_atTop'] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hU_freq⟩ := hnot
  obtain ⟨V, hUV, hV_open, hνV⟩ := mem_nhds_iff.mp hU_nhds
  have hfreq_V : ∀ m : ℕ, ∃ n ≥ m, μ n ∉ V := fun m ↦
    let ⟨n, hn, hnotU⟩ := hU_freq m
    ⟨n, hn, fun hnV ↦ hnotU (hUV hnV)⟩
  let ψ : ℕ → ℕ := Nat.rec (hfreq_V 0).choose fun _ p ↦ (hfreq_V (p + 1)).choose
  have hψ_step : ∀ k, ψ k < ψ (k + 1) := fun k ↦
    (hfreq_V (ψ k + 1)).choose_spec.1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_step
  have hψ_notV : ∀ k, μ (ψ k) ∈ Vᶜ := by
    intro k
    cases k with
    | zero => exact (hfreq_V 0).choose_spec.2
    | succ k => exact (hfreq_V (ψ k + 1)).choose_spec.2
  have hcomp : IsCompact (closure (range μ) ∩ Vᶜ) := by
    refine IsCompact.inter_right ?_ hV_open.isClosed_compl
    refine isCompact_closure_of_isTightMeasureSet ?_
    simpa only [mem_range, exists_exists_eq_and] using h_tight
  obtain ⟨ν', hν'_mem, χ, hχ, hlim⟩ := hcomp.isSeqCompact fun k ↦
    ⟨subset_closure (mem_range_self (ψ k)), hψ_notV k⟩
  have hν'_eq : ν' = ν := h_uniq (ψ ∘ χ) ν' (hψ_mono.comp hχ) hlim
  exact hν'_mem.2 (hν'_eq ▸ hνV)

end ExhaustionAndTightness

end PaperLib.ProbabilityTheory.MicroscopicLimit
