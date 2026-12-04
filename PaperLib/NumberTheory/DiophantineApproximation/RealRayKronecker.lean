/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Sequences
import PaperLib.NumberTheory.DiophantineApproximation.LinearKronecker

/-!
# Continuous-Ray Kronecker Approximation

This module proves the continuous-time (ray) inhomogeneous Kronecker approximation theorem for
any finite `ℚ`-linearly independent family `v : ι → ℝ`: given any target `α : ι → ℝ`, threshold
`T : ℝ`, and tolerance `ε > 0`, there exist `t > T` and `p : ι → ℤ` such that
`|t * v i - p i - α i| < ε` for all `i : ι`.

The proof proceeds in three steps:
1. Choose a positive scalar `τ > 0` outside the countable union of rational hyperplanes
   `{τ > 0 | r₀ + τ ∑ i, rᵢ vᵢ = 0}` so that `{1} ∪ {τ * v i}` is `ℚ`-linearly independent.
2. Apply `Matrix.exists_int_add_mulVec_abs_sub_lt` to the single-column matrix `(τ * v i)` at
   tolerance `ε / 2` to obtain `(p₀, m₀) ∈ (ι → ℤ) × ℤ` approximating `α`.
3. Use sequential compactness of the unit torus `ι → UnitAddCircle` on multiples of a large step
   `N` to find `q ≥ N` such that `q * (τ * v i)` lies within `ε / 2` of `ℤ` simultaneously for
   all `i`, shifting `m₀` into `t = (m₀ + q) * τ > T`.

## Main results

- `Real.exists_gt_int_mul_sub_lt`: continuous-ray inhomogeneous Kronecker approximation `t > T`
  for `LinearIndependent ℚ v`.
- `Real.exists_gt_int_mul_sub_lt_of_forall`: explicit finite-sum rational independence
  formulation.
- `Real.exists_gt_int_mul_sub_lt_one_sqrt_two`: continuous-ray approximation for `(1, √2)`.
- `Real.not_exists_gt_int_mul_sub_lt_one_two`: counterexample for the rationally dependent
  frequencies `(1, 2)`.

## References

- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag, Berlin, 1980, `doi:10.1007/bfb0087376`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., revised by
  D. R. Heath-Brown and J. H. Silverman, Oxford University Press, 2008,
  `doi:10.1093/oso/9780199219858.001.0001`.
- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer-Verlag, Berlin, 1959,
  `doi:10.1007/978-3-642-62035-5`.

## Tags

Kronecker approximation, Diophantine approximation, continuous ray, torus
-/

public section

open Filter Metric Set Topology
open scoped Cardinal

namespace Real

section RealRayKronecker

private lemma sum_ratCast_mul_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : LinearIndependent ℚ v) (r : ι → ℚ) :
    (∑ i : ι, (r i : ℝ) * v i = 0) ↔ r = 0 := by
  constructor
  · intro hr
    ext i
    exact Fintype.linearIndependent_iff.mp hv r (by simpa only [Rat.smul_def] using hr) i
  · rintro rfl
    simp

private lemma exists_pos_ratIndep_one_mul {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : LinearIndependent ℚ v) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (r₀ : ℚ) (r : ι → ℚ),
      (r₀ : ℝ) + ∑ i : ι, (r i : ℝ) * (τ * v i) = 0 → r₀ = 0 ∧ r = 0 := by
  let bad : {p : ℚ × (ι → ℚ) // p ≠ 0} → Set ℝ := fun p ↦
    {τ : ℝ | (p.1.1 : ℝ) + ∑ i : ι, (p.1.2 i : ℝ) * (τ * v i) = 0}
  -- Step 1: each nonzero rational linear relation cuts out at most one `τ ∈ ℝ`.
  have hbad_ctbl : ∀ p : {p : ℚ × (ι → ℚ) // p ≠ 0}, (bad p).Countable := by
    rintro ⟨⟨r₀, r⟩, hp⟩
    by_cases hr : r = 0
    · have hr₀ : r₀ ≠ 0 := fun h0 ↦ hp (Prod.ext h0 hr)
      have hemp : bad ⟨(r₀, r), hp⟩ = ∅ := by
        ext τ
        simp [bad, hr, Rat.cast_ne_zero.mpr hr₀]
      rw [hemp]
      exact countable_empty
    · have hsum_ne : ∑ i : ι, (r i : ℝ) * v i ≠ 0 :=
        mt (sum_ratCast_mul_eq_zero_iff hv r).mp hr
      have hsub : (bad ⟨(r₀, r), hp⟩).Subsingleton := by
        intro τ₁ h₁ τ₂ h₂
        have hmul : ∀ τ : ℝ, ∑ i : ι, (r i : ℝ) * (τ * v i) =
            τ * ∑ i : ι, (r i : ℝ) * v i := fun τ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [bad, mem_ofPred_eq, hmul] at h₁ h₂
        have hdiff : (τ₁ - τ₂) * ∑ i : ι, (r i : ℝ) * v i = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_ne)
      exact hsub.countable
  -- Step 2: the countable union of these fibers cannot cover the uncountable ray `(0, ∞)`.
  have hunion_ctbl : (⋃ p, bad p).Countable := countable_iUnion hbad_ctbl
  have hIoi_unctbl : ¬ (Ioi (0 : ℝ)).Countable := by
    intro h
    have hcard : #(Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr (h.mono Ioo_subset_Ioi_self)
    rw [Cardinal.mk_Ioo_real zero_lt_one] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  have hdiff_nonempty : (Ioi (0 : ℝ) \ ⋃ p, bad p).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hIoi_unctbl (hunion_ctbl.mono hemp)
  obtain ⟨τ, hτ_pos, hτ_not_mem⟩ := hdiff_nonempty
  refine ⟨τ, hτ_pos, fun r₀ r heq ↦ ?_⟩
  by_contra hne
  have hp_ne : (r₀, r) ≠ 0 := fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  exact hτ_not_mem (mem_iUnion.mpr ⟨⟨(r₀, r), hp_ne⟩, heq⟩)

private lemma exists_pos_nat_mul_addCircle_near_zero {ι : Type*} [Finite ι]
    (a : ι → ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, N ≤ q ∧ ∀ i : ι, ∃ s : ℤ, |(q : ℝ) * a i - (s : ℝ)| < δ := by
  -- Step 1: form an open neighborhood of `0` in `UnitAddTorus ι` from the `δ`-ball in `ℝ`.
  let W₁ : Set UnitAddCircle := (↑) '' Metric.ball (0 : ℝ) δ
  have hW₁_open : IsOpen W₁ :=
    QuotientAddGroup.isOpenMap_coe (Metric.ball (0 : ℝ) δ) Metric.isOpen_ball
  have hW₁_mem : (0 : UnitAddCircle) ∈ W₁ := ⟨0, Metric.mem_ball_self hδ, rfl⟩
  let W : Set (UnitAddTorus ι) := Set.univ.pi fun _ ↦ W₁
  have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ fun _ _ ↦ hW₁_open
  have hW_mem : (0 : UnitAddTorus ι) ∈ W := fun _ _ ↦ hW₁_mem
  -- Step 2: extract a convergent subsequence of multiples of `N` and take a close difference.
  let ψ : ℕ → UnitAddTorus ι := fun k i ↦ (((k * N : ℕ) : ℝ) * a i : UnitAddCircle)
  obtain ⟨z, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq ψ
  have hdiff_lim :
      Tendsto (fun k ↦ ψ (φ (k + 1)) - ψ (φ k)) atTop (𝓝 (0 : UnitAddTorus ι)) := by
    simpa only [Function.comp_apply, sub_self] using
      (hφ_lim.comp (tendsto_add_atTop_nat 1)).sub hφ_lim
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hdiff_lim (hW_open.mem_nhds hW_mem))
  have hdiff_mem : ψ (φ (k₀ + 1)) - ψ (φ k₀) ∈ W := hk₀ k₀ le_rfl
  have hφ_lt : φ k₀ < φ (k₀ + 1) := hφ_mono (Nat.lt_succ_self k₀)
  let q : ℕ := (φ (k₀ + 1) - φ k₀) * N
  have hq_ge : N ≤ q := by
    simpa [q, one_mul] using Nat.mul_le_mul_right N (Nat.sub_pos_of_lt hφ_lt)
  -- Step 3: lift each coordinate from `UnitAddCircle` back to `ℝ` modulo `ℤ`.
  refine ⟨q, hq_ge, fun i ↦ ?_⟩
  obtain ⟨y, hy_ball, hy_coe⟩ := hdiff_mem i (mem_univ i)
  have hcoe_q : ((q : ℝ) * a i : UnitAddCircle) = (y : UnitAddCircle) := by
    have hq_sub : (q : ℝ) * a i =
        (((φ (k₀ + 1) * N : ℕ) : ℝ) * a i) - (((φ k₀ * N : ℕ) : ℝ) * a i) := by
      simp only [q, Nat.cast_mul, Nat.cast_sub hφ_lt.le]
      ring
    rw [hq_sub]
    exact hy_coe.symm
  obtain ⟨s, hs⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe_q.symm)
  refine ⟨s, ?_⟩
  have hsub : (q : ℝ) * a i - (s : ℝ) = y := by
    have hs1 : (s : ℝ) = -y + (q : ℝ) * a i := by simpa [zsmul_one] using hs
    linarith
  rw [hsub]
  simpa [Metric.mem_ball, Real.dist_eq] using hy_ball

/-- **Continuous-ray inhomogeneous Kronecker approximation.**
If `v : ι → ℝ` is linearly independent over `ℚ`, then for any target `α : ι → ℝ`, threshold
`T : ℝ`, and tolerance `ε > 0`, there exist `t > T` and an integer vector `p : ι → ℤ` such that
`|t * v i - p i - α i| < ε` for every `i : ι`. -/
theorem exists_gt_int_mul_sub_lt {ι : Type*} [Finite ι] {v : ι → ℝ}
    (hv : LinearIndependent ℚ v) (α : ι → ℝ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, T < t ∧ ∃ p : ι → ℤ, ∀ i : ι, |t * v i - (p i : ℝ) - α i| < ε := by
  have : Fintype ι := Fintype.ofFinite ι
  -- Step 1: pick a generic step `τ > 0` keeping `{1} ∪ {τ * v i}` `ℚ`-linearly independent.
  obtain ⟨τ, hτ_pos, hτ_indep⟩ := exists_pos_ratIndep_one_mul hv
  let A : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ τ * v i
  have hA : ∀ r : ι → ℚ,
      (∀ j : Fin 1, (A.transpose.mulVec (fun i ↦ (r i : ℝ))) j ∈ Set.range ((↑) : ℚ → ℝ)) →
        r = 0 := by
    intro r hr
    obtain ⟨q, hq⟩ := hr 0
    have heq : ((-q : ℚ) : ℝ) + ∑ i : ι, (r i : ℝ) * (τ * v i) = 0 := by
      have hq' : ∑ i : ι, (r i : ℝ) * (τ * v i) = (q : ℝ) := by
        simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hq.symm
      push_cast
      linarith
    exact (hτ_indep (-q) r heq).2
  -- Step 2: approximate `α` to tolerance `ε / 2` via linear-form Kronecker approximation.
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨x, y, hxy⟩ := Matrix.exists_int_add_mulVec_abs_sub_lt A hA α hε2
  let m₀ : ℤ := y 0
  have hm₀ : ∀ i : ι, |(x i : ℝ) + (m₀ : ℝ) * (τ * v i) - α i| < ε / 2 := fun i ↦ by
    simpa [A, Matrix.mulVec, dotProduct, m₀, mul_comm] using hxy i
  -- Step 3: add a large almost-period `q ≥ N` on the torus to push `t = (m₀ + q) * τ` past `T`.
  let N : ℕ := Int.toNat (⌈T / τ⌉ - m₀) + 1
  obtain ⟨q, hq_ge, hq_approx⟩ :=
    exists_pos_nat_mul_addCircle_near_zero (fun i ↦ τ * v i) N hε2
  choose s hs using hq_approx
  let t : ℝ := ((m₀ + (q : ℤ) : ℤ) : ℝ) * τ
  have ht_gt : T < t := by
    have hq_gt : (⌈T / τ⌉ : ℝ) - (m₀ : ℝ) < (q : ℝ) := by
      have h1 : ((Int.toNat (⌈T / τ⌉ - m₀) : ℤ) : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast hq_ge
      have h2 : (⌈T / τ⌉ : ℝ) - (m₀ : ℝ) ≤ ((Int.toNat (⌈T / τ⌉ - m₀) : ℤ) : ℝ) := by
        exact_mod_cast Int.self_le_toNat (⌈T / τ⌉ - m₀)
      linarith
    have hm_gt : T / τ < ((m₀ + (q : ℤ) : ℤ) : ℝ) := by
      have hceil : T / τ ≤ (⌈T / τ⌉ : ℝ) := Int.le_ceil _
      push_cast
      linarith
    exact (div_lt_iff₀ hτ_pos).mp hm_gt
  refine ⟨t, ht_gt, fun i ↦ -x i + s i, fun i ↦ ?_⟩
  have heq : t * v i - ((-x i + s i : ℤ) : ℝ) - α i =
      ((x i : ℝ) + (m₀ : ℝ) * (τ * v i) - α i) + ((q : ℝ) * (τ * v i) - (s i : ℝ)) := by
    simp only [t, Int.cast_add, Int.cast_neg, Int.cast_natCast]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans_lt (by linarith [hm₀ i, hs i])

/-- **Continuous-ray Kronecker approximation (rational-relation hypothesis).** -/
theorem exists_gt_int_mul_sub_lt_of_forall {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ r : ι → ℚ, (∑ i : ι, (r i : ℝ) * v i = 0) → r = 0)
    (α : ι → ℝ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, T < t ∧ ∃ p : ι → ℤ, ∀ i : ι, |t * v i - (p i : ℝ) - α i| < ε := by
  have hlin : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.mpr fun r hr i ↦ ?_
    have hr0 : r = 0 := hv r (by simpa only [Rat.smul_def] using hr)
    simp [hr0]
  exact exists_gt_int_mul_sub_lt hlin α T hε

/-! ### Examples -/

/-- The rationally independent frequencies `(1, √2)` admit arbitrarily large ray approximations
for any target `(α₀, α₁)` and tolerance `ε > 0`. -/
theorem exists_gt_int_mul_sub_lt_one_sqrt_two (α : Fin 2 → ℝ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, T < t ∧ ∃ p : Fin 2 → ℤ,
      ∀ i : Fin 2, |t * (![(1 : ℝ), Real.sqrt 2] i) - (p i : ℝ) - α i| < ε := by
  refine exists_gt_int_mul_sub_lt_of_forall (fun r hr ↦ ?_) α T hε
  have hsum : (r 0 : ℝ) + (r 1 : ℝ) * Real.sqrt 2 = 0 := by
    simpa [Fin.sum_univ_two] using hr
  have hr1 : r 1 = 0 := by
    by_contra hne
    have hne_real : (r 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hsqrt : Real.sqrt 2 = ((-r 0 / r 1 : ℚ) : ℝ) := by
      push_cast
      exact (eq_div_iff hne_real).mpr (by linarith)
    exact irrational_sqrt_two.ne_rat (-r 0 / r 1) hsqrt
  have hr0 : r 0 = 0 := by
    have : (r 0 : ℝ) = 0 := by simpa [hr1] using hsum
    exact Rat.cast_eq_zero.mp this
  ext i
  fin_cases i <;> simp [hr0, hr1]

/-- The rationally dependent frequencies `(1, 2)` fail simultaneous approximation toward
`(0, 1/2)` at tolerance `1/6`. -/
theorem not_exists_gt_int_mul_sub_lt_one_two :
    ¬ ∃ t : ℝ, 0 < t ∧ ∃ p : Fin 2 → ℤ,
      ∀ i : Fin 2, |t * (![(1 : ℝ), (2 : ℝ)] i) - (p i : ℝ) - ![0, (1 / 2 : ℝ)] i| < 1 / 6 := by
  rintro ⟨t, _, p, hp⟩
  have h0 : |t - (p 0 : ℝ)| < 1 / 6 := by simpa using hp 0
  have h1 : |2 * t - (p 1 : ℝ) - 1 / 2| < 1 / 6 := by simpa [mul_comm] using hp 1
  have hcomb : |2 * (t - (p 0 : ℝ)) - (2 * t - (p 1 : ℝ) - 1 / 2)| < 1 / 2 := by
    calc |2 * (t - (p 0 : ℝ)) - (2 * t - (p 1 : ℝ) - 1 / 2)|
        ≤ |2 * (t - (p 0 : ℝ))| + |2 * t - (p 1 : ℝ) - 1 / 2| := abs_sub _ _
      _ = 2 * |t - (p 0 : ℝ)| + |2 * t - (p 1 : ℝ) - 1 / 2| := by rw [abs_mul]; norm_num
      _ < 2 * (1 / 6) + 1 / 6 := by linarith
      _ = 1 / 2 := by norm_num
  have hid : 2 * (t - (p 0 : ℝ)) - (2 * t - (p 1 : ℝ) - 1 / 2) =
      (((p 1 - 2 * p 0 : ℤ) : ℝ) + 1 / 2) := by
    push_cast
    ring
  rw [hid] at hcomb
  set n : ℤ := p 1 - 2 * p 0
  rcases abs_lt.mp hcomb with ⟨hlo, hhi⟩
  have hn_gt : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
  have hn_lt : n < (0 : ℤ) := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
  omega

end RealRayKronecker

end Real
