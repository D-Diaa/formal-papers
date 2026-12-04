/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Closed Walks, Spectral Measures, Cycle Asymptotics, and Catalan Path Walks

This module develops spectral and enumerative closed-walk formulas on finite simple graphs, cycle
graphs `cycleGraph N`, and path graphs `pathGraph N` on top of
`Mathlib.Combinatorics.SimpleGraph.AdjMatrix`, `PaperLib.Combinatorics.SimpleGraph.Spectrum`,
`PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra`,
`PaperLib.Combinatorics.SpectralGraph.OddCycleMoments`, and
`Mathlib.Combinatorics.Enumerative.DyckWord`.

## Main declarations

- **General finite-graph closed walks and spectral measure**:
  `SimpleGraph.card_walk_eq_adjMatrix_pow`,
  `SimpleGraph.sum_card_closedWalk_eq_sum_adjEigenvalues_pow`,
  `SimpleGraph.adjMatrix_pow_diag_eq_sum_sq_mul_pow`,
  `SimpleGraph.sum_sq_orthonormalBasis_apply`, `SimpleGraph.walkSpectralMeasure`,
  `SimpleGraph.walkSpectralMeasure_def`, `SimpleGraph.walkSpectralMeasure_apply`,
  `SimpleGraph.isProbabilityMeasure_walkSpectralMeasure`,
  `SimpleGraph.integral_pow_walkSpectralMeasure` (together with
  `SimpleGraph.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow` re-exported from
  `PaperLib.Combinatorics.SpectralGraph.OddCycleMoments`).
- **Cycle graphs `cycleGraph N`**: `SimpleGraph.adjMatrix_pow_cycleGraph_diag_eq`,
  `SimpleGraph.card_closedWalk_cycleGraph_eq`,
  `SimpleGraph.adjMatrix_pow_cycleGraph_diag_odd_eq_zero`,
  `SimpleGraph.tendsto_adjMatrix_pow_cycleGraph_div_of_odd`,
  `SimpleGraph.tendsto_adjMatrix_pow_cycleGraph_even_div_of_even`,
  `SimpleGraph.adjMatrix_pow_cycleGraph_diag_of_lt`,
  `SimpleGraph.adjMatrix_pow_cycleGraph_diag_even_of_lt`.
- **Path graphs `pathGraph N`**: `SimpleGraph.pathFourierVec`, `SimpleGraph.pathFourierVec_def`,
  `SimpleGraph.pathFourierVec_apply`, `SimpleGraph.adjMatrix_mulVec_pathFourierVec`,
  `SimpleGraph.dotProduct_pathFourierVec`, `SimpleGraph.pathFourierBasis`,
  `SimpleGraph.pathFourierBasis_def`, `SimpleGraph.pathFourierBasis_apply`,
  `SimpleGraph.adjMatrix_pow_pathGraph_diag_eq`, `SimpleGraph.adjMatrix_pow_pathGraph_zero_of_lt`,
  `SimpleGraph.adjMatrix_pow_pathGraph_zero_even_of_lt`.
- **Sharpness and non-vacuity witnesses**: `SimpleGraph.cycleGraph_three_walk_three`,
  `SimpleGraph.pathGraph_two_walk_four`, `SimpleGraph.pathGraph_two_walk_four_ne_catalan`,
  `SimpleGraph.walkSpectralMeasure_cycleGraph_four_witness`.
-/

public section

open Filter Finset MeasureTheory
open scoped Matrix Topology

namespace SimpleGraph

/-! ### 1. General Finite-Graph Closed Walks and Spectral Measure -/

section GeneralWalks

section SpectralMeasure

variable {V : Type*} [Fintype V]

private lemma single_eq_sum_orthonormalBasis [DecidableEq V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (u : V) :
    Pi.single u (1 : ℝ) = ∑ i : ι, b i u • ⇑(b i) := by
  have hlp := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 (Pi.single u (1 : ℝ)))).symm
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  refine hlp.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  rw [PiLp.inner_apply]
  simp [Pi.single_apply]

/-- Parseval identity at a vertex `u` for any orthonormal basis `b` of `EuclideanSpace ℝ V`:
the squared `u`-coordinates of the basis vectors sum to `1`. -/
theorem sum_sq_orthonormalBasis_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (u : V) :
    ∑ i : ι, (b i u) ^ 2 = 1 := by
  classical
  have hu := congrFun (single_eq_sum_orthonormalBasis b u) u
  simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sq] at hu
  exact hu.symm

/-- The walk spectral probability measure at vertex `u` associated with an orthonormal basis `b` of
`EuclideanSpace ℝ V` and eigenvalue map `μ : ι → ℝ`. -/
noncomputable def walkSpectralMeasure {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ) (u : V) :
    MeasureTheory.Measure ℝ :=
  ∑ i : ι, ENNReal.ofReal ((b i u) ^ 2) • MeasureTheory.Measure.dirac (μ i)

/-- Definitional expansion of `SimpleGraph.walkSpectralMeasure`. -/
theorem walkSpectralMeasure_def {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ) (u : V) :
    walkSpectralMeasure b μ u =
      ∑ i : ι, ENNReal.ofReal ((b i u) ^ 2) • MeasureTheory.Measure.dirac (μ i) := by
  rfl

/-- Evaluation of `SimpleGraph.walkSpectralMeasure` on a set `s : Set ℝ`. -/
@[simp, grind =]
theorem walkSpectralMeasure_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ) (u : V) (s : Set ℝ) :
    walkSpectralMeasure b μ u s =
      ∑ i : ι, ENNReal.ofReal ((b i u) ^ 2) * MeasureTheory.Measure.dirac (μ i) s := by
  rw [walkSpectralMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp [smul_eq_mul]

/-- The walk spectral measure `SimpleGraph.walkSpectralMeasure b μ u` is a probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_walkSpectralMeasure {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ) (u : V) :
    MeasureTheory.IsProbabilityMeasure (walkSpectralMeasure b μ u) := by
  refine ⟨?_⟩
  rw [walkSpectralMeasure_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), sum_sq_orthonormalBasis_apply,
    ENNReal.ofReal_one]

end SpectralMeasure

section GraphMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real `(u, v)` entry of `(G.adjMatrix ℝ) ^ k` counts the number of length-`k` walks from
`u` to `v` in `G`. -/
theorem card_walk_eq_adjMatrix_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (k : ℕ) :
    (Fintype.card { p : G.Walk u v | p.length = k } : ℝ) = ((G.adjMatrix ℝ) ^ k) u v :=
  (G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) k u v).symm

/-- The total number of closed walks of length `k` in a finite simple graph `G` equals the `k`-th
spectral moment `∑ i, G.adjEigenvalues i ^ k`. -/
theorem sum_card_closedWalk_eq_sum_adjEigenvalues_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    (∑ v : V, Fintype.card { p : G.Walk v v | p.length = k } : ℝ) =
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ k := by
  simp_rw [card_walk_eq_adjMatrix_pow]
  exact G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow k

private lemma adjMatrix_pow_mulVec_of_eig (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → ℝ} {θ : ℝ} (hv : G.adjMatrix ℝ *ᵥ v = θ • v) (k : ℕ) :
    (G.adjMatrix ℝ) ^ k *ᵥ v = θ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
      pow_succ']

/-- Diagonal entry `((G.adjMatrix ℝ) ^ k) u u` expanded in any orthonormal eigenbasis `b` with
eigenvalue function `μ`. -/
theorem adjMatrix_pow_diag_eq_sum_sq_mul_pow {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (u : V) (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k) u u = ∑ i : ι, (b i u) ^ 2 * μ i ^ k := by
  have hcol : ((G.adjMatrix ℝ) ^ k) u u = ((G.adjMatrix ℝ) ^ k *ᵥ Pi.single u 1) u := by
    simp
  rw [hcol, single_eq_sum_orthonormalBasis b u, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjMatrix_pow_mulVec_of_eig G (heig i) k]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The `k`-th moment of `walkSpectralMeasure b μ u` equals `((G.adjMatrix ℝ) ^ k) u u` whenever
`b` is an orthonormal eigenbasis of `G.adjMatrix ℝ` with eigenvalues `μ`. -/
theorem integral_pow_walkSpectralMeasure {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (u : V) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(walkSpectralMeasure b μ u) = ((G.adjMatrix ℝ) ^ k) u u := by
  rw [walkSpectralMeasure_def, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    exact (adjMatrix_pow_diag_eq_sum_sq_mul_pow G b μ heig u k).symm
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end GraphMoments

end GeneralWalks

/-! ### 2. Cycle Graphs `SimpleGraph.cycleGraph N` -/

section CycleGraphWalks

private lemma adjMatrix_mulVec_cycleFourierBasis {N : ℕ} (hN : 3 ≤ N) (j : Fin N) :
    (cycleGraph N).adjMatrix ℝ *ᵥ ⇑(cycleFourierBasis N j) =
      (2 * Real.cos (2 * Real.pi * (cycleFourierFreq N j : ℝ) / (N : ℝ))) •
        ⇑(cycleFourierBasis N j) := by
  rw [cycleFourierBasis_apply]
  change (cycleGraph N).adjMatrix ℝ *ᵥ (_ • ⇑(cycleFourierVec N j)) =
    _ • (_ • ⇑(cycleFourierVec N j))
  rw [Matrix.mulVec_smul, adjMatrix_mulVec_cycleFourierVec hN j, smul_comm]

private lemma cos_cycleFourierFreq_eq {N : ℕ} (hN : 3 ≤ N) (j : Fin N) :
    Real.cos (2 * Real.pi * (cycleFourierFreq N j : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [cycleFourierFreq_apply]
  split_ifs with hj
  · rfl
  · rw [Nat.cast_sub j.isLt.le, show 2 * Real.pi * ((N : ℝ) - (j.val : ℝ)) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) by field_simp [hN0],
      Real.cos_two_pi_sub]

private lemma cos_cycleNeg_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (j : Fin N) :
    Real.cos (2 * Real.pi * ((-j).val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  by_cases hj : j = 0
  · simp [hj]
  · have hneg : (-j).val = N - j.val := by simp [Fin.val_neg, hj]
    rw [hneg, Nat.cast_sub j.isLt.le, show 2 * Real.pi * ((N : ℝ) - (j.val : ℝ)) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) by field_simp [hN0],
      Real.cos_two_pi_sub]

private lemma cycleFourierBasis_sq_add_neg {N : ℕ} [NeZero N] (hN : 3 ≤ N) (j v : Fin N) :
    (cycleFourierBasis N j v) ^ 2 + (cycleFourierBasis N (-j) v) ^ 2 = 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsq_inv : (1 / Real.sqrt (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
  have hsq_two : (Real.sqrt (2 / (N : ℝ))) ^ 2 = 2 / (N : ℝ) := Real.sq_sqrt (by positivity)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [neg_zero, cycleFourierBasis_apply, Fin.val_zero, true_or, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul, cycleFourierVec_apply, mul_zero, Nat.zero_le,
      cycleCosVec_apply, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_pow, hsq_inv]
    ring
  · have hjval0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext (by simpa using h))
    have hneg_val : (-j).val = N - j.val := by simp [Fin.val_neg, hj0]
    by_cases hjh : 2 * j.val = N
    · have hjneg : -j = j := Fin.ext (by rw [hneg_val]; omega)
      have harg : 2 * Real.pi * (j.val : ℝ) * (v.val : ℝ) / (N : ℝ) = (v.val : ℝ) * Real.pi := by
        have h2j : (2 : ℝ) * (j.val : ℝ) = (N : ℝ) := by exact_mod_cast hjh
        calc
          2 * Real.pi * (j.val : ℝ) * (v.val : ℝ) / (N : ℝ)
              = ((2 * (j.val : ℝ)) / (N : ℝ)) * (v.val : ℝ) * Real.pi := by ring
          _ = (v.val : ℝ) * Real.pi := by rw [h2j, div_self hNne, one_mul]
      rw [hjneg]
      simp only [cycleFourierBasis_apply, hjh, or_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        cycleFourierVec_apply, le_rfl, cycleCosVec_apply, mul_pow, hsq_inv, harg,
        Real.cos_nat_mul_pi]
      rw [← pow_mul, mul_comm v.val 2, pow_mul, neg_one_sq, one_pow]
      ring
    · have hjlt := j.isLt
      have hnot0 : N - j.val ≠ 0 := by omega
      have hnoth : 2 * (N - j.val) ≠ N := by omega
      by_cases hle : 2 * j.val ≤ N
      · have hneg_nle : ¬ 2 * (N - j.val) ≤ N := by omega
        have hneg_sub : N - (N - j.val) = j.val := by omega
        simp only [cycleFourierBasis_apply, hjval0, hjh, hnot0, hnoth, or_self, ↓reduceIte,
          PiLp.smul_apply, smul_eq_mul, cycleFourierVec_apply, hneg_val, hle, hneg_nle, hneg_sub,
          cycleCosVec_apply, cycleSinVec_apply, mul_pow, hsq_two]
        rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      · have hneg_le : 2 * (N - j.val) ≤ N := by omega
        simp only [cycleFourierBasis_apply, hjval0, hjh, hnot0, hnoth, or_self, ↓reduceIte,
          PiLp.smul_apply, smul_eq_mul, cycleFourierVec_apply, hneg_val, hle, hneg_le,
          cycleCosVec_apply, cycleSinVec_apply, mul_pow, hsq_two]
        rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]

/-- Exact spectral formula for diagonal entries of `(cycleGraph N).adjMatrix ℝ ^ k` (`3 ≤ N`). -/
theorem adjMatrix_pow_cycleGraph_diag_eq {N : ℕ} (hN : 3 ≤ N) (v : Fin N) (k : ℕ) :
    ((cycleGraph N).adjMatrix ℝ ^ k) v v =
      (1 / (N : ℝ)) * ∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k := by
  have : NeZero N := ⟨by omega⟩
  let μ : Fin N → ℝ := fun j ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq N j : ℝ) / (N : ℝ))
  let c : Fin N → ℝ := fun j ↦ 2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))
  have hdiag := adjMatrix_pow_diag_eq_sum_sq_mul_pow (cycleGraph N) (cycleFourierBasis N) μ
    (adjMatrix_mulVec_cycleFourierBasis hN) v k
  have hμc : ∀ j : Fin N, μ j = c j := fun j ↦ by
    change 2 * Real.cos (2 * Real.pi * (cycleFourierFreq N j : ℝ) / (N : ℝ)) =
      2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))
    rw [cos_cycleFourierFreq_eq hN j]
  simp_rw [hμc] at hdiag
  rw [hdiag]
  have hdouble :
      2 * ∑ j : Fin N, (cycleFourierBasis N j v) ^ 2 * c j ^ k =
        2 * ((1 / (N : ℝ)) * ∑ j : Fin N, c j ^ k) := by
    have hneg_sum :
        ∑ j : Fin N, (cycleFourierBasis N j v) ^ 2 * c j ^ k =
          ∑ j : Fin N, (cycleFourierBasis N (-j) v) ^ 2 * c (-j) ^ k :=
      (Equiv.sum_comp (Equiv.neg (Fin N))
        (fun j ↦ (cycleFourierBasis N j v) ^ 2 * c j ^ k)).symm
    calc
      2 * ∑ j : Fin N, (cycleFourierBasis N j v) ^ 2 * c j ^ k
          = (∑ j : Fin N, (cycleFourierBasis N j v) ^ 2 * c j ^ k) +
              (∑ j : Fin N, (cycleFourierBasis N (-j) v) ^ 2 * c (-j) ^ k) := by
            conv_lhs => rw [two_mul]; arg 2; rw [hneg_sum]
      _ = ∑ j : Fin N,
            ((cycleFourierBasis N j v) ^ 2 * c j ^ k +
              (cycleFourierBasis N (-j) v) ^ 2 * c (-j) ^ k) :=
            Finset.sum_add_distrib.symm
      _ = ∑ j : Fin N, (2 / (N : ℝ)) * c j ^ k := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcn : c (-j) = c j := by
              change 2 * Real.cos _ = 2 * Real.cos _
              rw [cos_cycleNeg_eq hN j]
            rw [hcn, ← add_mul, cycleFourierBasis_sq_add_neg hN j v]
      _ = (2 / (N : ℝ)) * ∑ j : Fin N, c j ^ k := (Finset.mul_sum ..).symm
      _ = 2 * ((1 / (N : ℝ)) * ∑ j : Fin N, c j ^ k) := by ring
  linarith

/-- Exact spectral formula for the number of closed walks of length `k` at vertex `v` in
`cycleGraph N` (`3 ≤ N`). -/
theorem card_closedWalk_cycleGraph_eq {N : ℕ} (hN : 3 ≤ N) (v : Fin N) (k : ℕ) :
    (Fintype.card { p : (cycleGraph N).Walk v v | p.length = k } : ℝ) =
      (1 / (N : ℝ)) * ∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k := by
  rw [card_walk_eq_adjMatrix_pow, adjMatrix_pow_cycleGraph_diag_eq hN]

private lemma isBipartite_cycleGraph_of_even {N : ℕ} (hNeven : Even N) :
    (cycleGraph N).IsBipartite := by
  rcases N with _ | _ | m
  · exact ⟨Coloring.mk (fun v : Fin 0 ↦ v.elim0) fun {u} ↦ u.elim0⟩
  · exact absurd hNeven Nat.not_even_one
  · refine ⟨Coloring.mk (fun v : Fin (m + 2) ↦ ⟨v.val % 2, Nat.mod_lt _ zero_lt_two⟩) ?_⟩
    have hpar : ∀ {a b : Fin (m + 2)}, a - b = 1 →
        (⟨a.val % 2, Nat.mod_lt _ zero_lt_two⟩ : Fin 2) ≠
          ⟨b.val % 2, Nat.mod_lt _ zero_lt_two⟩ := by
      intro a b hab hcol
      have ha : a = b + 1 := (eq_add_of_sub_eq hab).trans (add_comm 1 b)
      have hval := congrArg Fin.val hcol
      dsimp at hval
      rw [ha, Fin.val_add, Fin.val_one, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hNeven)] at hval
      omega
    intro u v huv
    rw [cycleGraph_adj] at huv
    rcases huv with huv | hvu
    · exact hpar huv
    · exact (hpar hvu).symm

/-- In an even cycle graph `cycleGraph N`, every diagonal entry of `(cycleGraph N).adjMatrix ℝ ^ k`
vanishes for odd `k`. -/
theorem adjMatrix_pow_cycleGraph_diag_odd_eq_zero {N : ℕ} (hNeven : Even N) (v : Fin N)
    {k : ℕ} (hk : Odd k) :
    ((cycleGraph N).adjMatrix ℝ ^ k) v v = 0 := by
  rw [← card_walk_eq_adjMatrix_pow, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ (Nat.not_even_iff_odd.mpr (hp ▸ hk))
    (isBipartite_iff_forall_walk_even.mp (isBipartite_cycleGraph_of_even hNeven) v p)⟩

private lemma abs_cos_cycle_lt_one {N : ℕ} (hN : 3 ≤ N) (j : Fin N) (hj0 : j.val ≠ 0)
    (hjhalf : 2 * j.val ≠ N) :
    |Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))| < 1 := by
  set θ : ℝ := 2 * Real.pi * (j.val : ℝ) / (N : ℝ)
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨m, hm⟩ := hsin
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have heqR : (2 : ℝ) * (j.val : ℝ) = (m : ℝ) * (N : ℝ) := by
      have h1 := congrArg (· * (N : ℝ)) hm.symm
      dsimp [θ] at h1
      rw [div_mul_cancel₀ _ hN0] at h1
      exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have heqZ : (2 : ℤ) * (j.val : ℤ) = m * (N : ℤ) := by exact_mod_cast heqR
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    have hjlt : j.val < N := j.isLt
    have hm_pos : 0 < m := by nlinarith
    have hm_lt : m < 2 := by nlinarith
    have hm1 : m = 1 := by omega
    subst hm1
    omega
  have hsq : Real.cos θ ^ 2 < 1 := by
    have := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_pos_iff.mpr hsin_ne]
  nlinarith [abs_nonneg (Real.cos θ), sq_abs (Real.cos θ)]

/-- Asymptotic closed-walk count on an odd cycle `cycleGraph N` (`3 ≤ N`, `Odd N`):
the ratio `((cycleGraph N).adjMatrix ℝ ^ k) v v / (2 ^ k / N)` converges to `1` as `k → ∞`. -/
theorem tendsto_adjMatrix_pow_cycleGraph_div_of_odd {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (v : Fin N) :
    Tendsto (fun k : ℕ ↦ ((cycleGraph N).adjMatrix ℝ ^ k) v v / ((2 : ℝ) ^ k / (N : ℝ)))
      atTop (𝓝 1) := by
  have : NeZero N := ⟨by omega⟩
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have heq :
      (fun k : ℕ ↦ ((cycleGraph N).adjMatrix ℝ ^ k) v v / ((2 : ℝ) ^ k / (N : ℝ))) =
        fun k : ℕ ↦ ∑ j : Fin N, (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k := by
    ext k
    rw [adjMatrix_pow_cycleGraph_diag_eq hN v k]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    calc
      ((1 / (N : ℝ)) * ∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k) /
          ((2 : ℝ) ^ k / (N : ℝ))
          = (∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k) /
              (2 : ℝ) ^ k := by field_simp [hNne, h2k]
      _ = ∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k / (2 : ℝ) ^ k :=
            Finset.sum_div _ _ _
      _ = ∑ j : Fin N, (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k :=
            Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_div_cancel_left₀ _ h2k]
  rw [heq]
  have hlim :
      Tendsto
        (fun k : ℕ ↦ ∑ j : Fin N, (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ k)
        atTop (𝓝 (∑ j : Fin N, if j = (0 : Fin N) then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero, ↓reduceIte]
      exact tendsto_const_nhds.congr fun k ↦ (one_pow k).symm
    · simp only [hj, ↓reduceIte]
      have hj0' : j.val ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using h))
      have hjhalf : 2 * j.val ≠ N := fun h ↦ (Nat.not_even_iff_odd.mpr hNodd) ⟨j.val, by omega⟩
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_cos_cycle_lt_one hN j hj0' hjhalf)
  simpa using hlim

/-- Asymptotic even-length closed-walk count on an even cycle `cycleGraph N` (`3 ≤ N`, `Even N`):
the ratio `((cycleGraph N).adjMatrix ℝ ^ (2 * k)) v v / (2 ^ (2 * k + 1) / N)` converges to `1`. -/
theorem tendsto_adjMatrix_pow_cycleGraph_even_div_of_even {N : ℕ} (hN : 3 ≤ N) (hNeven : Even N)
    (v : Fin N) :
    Tendsto
      (fun k : ℕ ↦ ((cycleGraph N).adjMatrix ℝ ^ (2 * k)) v v / ((2 : ℝ) ^ (2 * k + 1) / (N : ℝ)))
      atTop (𝓝 1) := by
  have : NeZero N := ⟨by omega⟩
  have hNne : (N : ℝ) ≠ 0 := by positivity
  let jHalf : Fin N := ⟨N / 2, Nat.div_lt_self (by omega) (by omega)⟩
  have hjHalf_ne : jHalf ≠ 0 := Fin.ne_of_val_ne (by dsimp [jHalf]; simp; omega)
  have heq :
      (fun k : ℕ ↦
          ((cycleGraph N).adjMatrix ℝ ^ (2 * k)) v v / ((2 : ℝ) ^ (2 * k + 1) / (N : ℝ))) =
        fun k : ℕ ↦
          (1 / 2 : ℝ) *
            ∑ j : Fin N, (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ (2 * k) := by
    ext k
    rw [adjMatrix_pow_cycleGraph_diag_eq hN v (2 * k), pow_succ']
    have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    calc
      ((1 / (N : ℝ)) *
            ∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ (2 * k)) /
          ((2 : ℝ) * (2 : ℝ) ^ (2 * k) / (N : ℝ))
          = (1 / 2 : ℝ) *
              ((∑ j : Fin N, (2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ (2 * k)) /
                (2 : ℝ) ^ (2 * k)) := by field_simp [hNne, h2k]
      _ = (1 / 2 : ℝ) *
            ∑ j : Fin N, (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ (2 * k) := by
            rw [Finset.sum_div]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_div_cancel_left₀ _ h2k]
  rw [heq]
  have hlim :
      Tendsto
        (fun k : ℕ ↦ ∑ j : Fin N, (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) ^ (2 * k))
        atTop (𝓝 (∑ j : Fin N, if j = (0 : Fin N) ∨ j = jHalf then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero, true_or,
        ↓reduceIte]
      exact tendsto_const_nhds.congr fun k ↦ (one_pow _).symm
    · by_cases hjh : j = jHalf
      · subst hjh
        simp only [or_true, ↓reduceIte]
        obtain ⟨m, hm⟩ := hNeven
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : 2 * Real.pi * (jHalf.val : ℝ) / (N : ℝ) = Real.pi := by
          dsimp [jHalf]
          rw [show N = 2 * m by omega, show 2 * m / 2 = m by omega]
          push_cast; field_simp [hm_ne]
        have hval : ∀ k : ℕ, (Real.cos (2 * Real.pi * (jHalf.val : ℝ) / (N : ℝ))) ^ (2 * k) = 1 :=
          fun k ↦ by rw [harg, Real.cos_pi, pow_mul, neg_one_sq, one_pow]
        simp_rw [hval]
        exact tendsto_const_nhds
      · simp only [hj0, hjh, or_self, ↓reduceIte]
        have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext (by simpa using h))
        have hjhalf' : 2 * j.val ≠ N := fun h ↦ hjh (Fin.ext (by dsimp [jHalf]; omega))
        have h2k_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
        exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
          (abs_cos_cycle_lt_one hN j hj0' hjhalf')).comp h2k_atTop
  have hsum2 : (∑ j : Fin N, if j = (0 : Fin N) ∨ j = jHalf then (1 : ℝ) else 0) = 2 := by
    have hsplit : (fun j : Fin N ↦ if j = (0 : Fin N) ∨ j = jHalf then (1 : ℝ) else 0) =
        fun j : Fin N ↦ (if j = 0 then (1 : ℝ) else 0) + (if j = jHalf then 1 else 0) := by
      ext j
      by_cases h1 : j = 0 <;> by_cases h2 : j = jHalf <;> simp_all [hjHalf_ne.symm]
    rw [hsplit, Finset.sum_add_distrib]
    norm_num
  simpa [hsum2] using hlim.const_mul (1 / 2 : ℝ)

private lemma cycleGraph_add_one_ne_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N) :
    u + 1 ≠ u - 1 := by
  intro h
  have h2 : (u + 1) - (u - 1) = 0 := h ▸ sub_self (u - 1)
  have h2' : (1 : Fin N) + 1 = 0 := by rw [← h2]; abel
  have hval := congrArg Fin.val h2'
  have h1lt : 1 < N := by omega
  have h2lt : 2 < N := by omega
  simp [Fin.val_add, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hval

private def cycleStepTarget (N : ℕ) [NeZero N] (u : Fin N) : List Bool → Fin N
  | [] => u
  | b :: bs => cycleStepTarget N (if b then u + 1 else u - 1) bs

private lemma cycleStepTarget_eq {N : ℕ} [NeZero N] (u : Fin N) (l : List Bool) :
    cycleStepTarget N u l =
      u + (Fin.ofNat N (l.count true) - Fin.ofNat N (l.count false)) := by
  have hsucc : ∀ k : ℕ, Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := fun k ↦ by
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, show (1 : Fin N).val = 1 % N by simp,
      Nat.add_mod]
  induction l generalizing u with
  | nil => simp only [cycleStepTarget, List.count_nil, Fin.ofNat_zero, sub_self, add_zero]
  | cons b bs ih =>
    cases b
    · simp only [cycleStepTarget, Bool.false_eq_true, ↓reduceIte, ih, List.count_cons,
        beq_self_eq_true]
      simp only [show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hsucc]; abel
    · simp only [cycleStepTarget, ↓reduceIte, ih, List.count_cons, beq_self_eq_true]
      simp only [show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hsucc]; abel

private def cycleWalkToSteps {N : ℕ} [NeZero N] :
    ∀ {u w : Fin N}, (cycleGraph N).Walk u w → List Bool
  | _, _, .nil => []
  | u, _, .cons (v := v) _ p => decide (v = u + 1) :: cycleWalkToSteps p

private lemma cycleWalkToSteps_length {N : ℕ} [NeZero N] {u w : Fin N}
    (p : (cycleGraph N).Walk u w) : (cycleWalkToSteps p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [cycleWalkToSteps, ih]

private lemma cycleGraph_adj_step_cases {N : ℕ} [NeZero N] (hN : 3 ≤ N) {u v : Fin N}
    (h : (cycleGraph N).Adj u v) :
    v = if decide (v = u + 1) then u + 1 else u - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hmem : v ∈ ({u - 1, u + 1} : Finset (Fin (m + 3))) := by
    rw [← cycleGraph_neighborFinset, mem_neighborFinset]; exact h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  by_cases h1 : v = u + 1
  · simp [h1]
  · rw [ite_eq_right_iff.mpr fun hd ↦ absurd (of_decide_eq_true hd) h1]
    exact hmem.resolve_right h1

private lemma cycleWalkToSteps_injective {N : ℕ} [NeZero N] (hN : 3 ≤ N) {u w : Fin N} :
    Function.Injective (cycleWalkToSteps (N := N) (u := u) (w := w)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil => cases p₂ <;> simp_all [cycleWalkToSteps]
  | @cons u v₁ w h₁ q₁ ih =>
    cases p₂ with
    | nil => simp [cycleWalkToSteps] at h
    | @cons _ v₂ _ h₂ q₂ =>
      simp only [cycleWalkToSteps, List.cons.injEq] at h
      have hv : v₁ = v₂ := by
        rw [cycleGraph_adj_step_cases hN h₁, cycleGraph_adj_step_cases hN h₂, h.1]
      subst hv
      congr 1
      exact ih h.2

private def cycleWalkOfSteps {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ∀ (u : Fin N) (l : List Bool), (cycleGraph N).Walk u (cycleStepTarget N u l)
  | _, [] => .nil
  | u, b :: bs =>
    have hadj : (cycleGraph N).Adj u (if b then u + 1 else u - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
      rw [← mem_neighborFinset, cycleGraph_neighborFinset]
      cases b <;> simp
    .cons hadj (cycleWalkOfSteps hN (if b then u + 1 else u - 1) bs)

private lemma cycleWalkToSteps_ofSteps {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N)
    (l : List Bool) : cycleWalkToSteps (cycleWalkOfSteps hN u l) = l := by
  induction l generalizing u with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change decide (u - 1 = u + 1) :: cycleWalkToSteps (cycleWalkOfSteps hN (u - 1) bs) =
        false :: bs
      rw [ih (u - 1), decide_eq_false (cycleGraph_add_one_ne_sub_one hN u).symm]
    · change decide (u + 1 = u + 1) :: cycleWalkToSteps (cycleWalkOfSteps hN (u + 1) bs) =
        true :: bs
      rw [ih (u + 1), decide_eq_true rfl]

private lemma cycleStepTarget_toSteps {N : ℕ} [NeZero N] (hN : 3 ≤ N) {u w : Fin N}
    (p : (cycleGraph N).Walk u w) : cycleStepTarget N u (cycleWalkToSteps p) = w := by
  induction p with
  | nil => rfl
  | @cons u v w h q ih =>
    simp only [cycleWalkToSteps, cycleStepTarget]
    rw [← cycleGraph_adj_step_cases hN h]
    exact ih

private lemma cycleWalkToSteps_copy {N : ℕ} [NeZero N] {u w₁ w₂ : Fin N} (hw : w₁ = w₂)
    (p : (cycleGraph N).Walk u w₁) :
    cycleWalkToSteps (p.copy rfl hw) = cycleWalkToSteps p := by
  subst hw; rfl

private lemma count_true_add_count_false_bool (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

private lemma card_filter_getElem_eq_count {k : ℕ} (l : List Bool) (hl : l.length = k) :
    #(Finset.univ.filter fun i : Fin k ↦ l[i.val]'(hl ▸ i.isLt) = true) = l.count true := by
  have hof : l = List.ofFn fun i : Fin k ↦ l[i.val]'(hl ▸ i.isLt) :=
    List.ext_getElem (by simp [hl]) fun i hi _ ↦ by simp
  calc
    #(Finset.univ.filter fun i : Fin k ↦ l[i.val]'(hl ▸ i.isLt) = true)
        = (List.ofFn fun i : Fin k ↦ l[i.val]'(hl ▸ i.isLt)).count true := by
          rw [List.count_ofFn]
    _ = l.count true := by rw [← hof]

/-- Exact binomial count of closed walks of length `k < N` in `cycleGraph N` (`3 ≤ N`). -/
theorem adjMatrix_pow_cycleGraph_diag_of_lt {N : ℕ} (hN : 3 ≤ N) (v : Fin N)
    {k : ℕ} (hk : k < N) :
    ((cycleGraph N).adjMatrix ℕ ^ k) v v =
      if Even k then Nat.choose k (k / 2) else 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  have hcnt_eq : ∀ p : { p : (cycleGraph N).Walk v v | p.length = k },
      (cycleWalkToSteps p.1).count true = (cycleWalkToSteps p.1).count false := fun p ↦ by
    have hlen : (cycleWalkToSteps p.1).length = k := (cycleWalkToSteps_length p.1).trans p.2
    have htarg := cycleStepTarget_toSteps hN p.1
    rw [cycleStepTarget_eq, add_eq_left, sub_eq_zero] at htarg
    have hval := congrArg Fin.val htarg
    have ht_lt : (cycleWalkToSteps p.1).count true < N :=
      (List.count_le_length.trans_eq hlen).trans_lt hk
    have hf_lt : (cycleWalkToSteps p.1).count false < N :=
      (List.count_le_length.trans_eq hlen).trans_lt hk
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt hf_lt] at hval
    exact hval
  by_cases hkeven : Even k
  · simp only [hkeven, ↓reduceIte]
    let toFun : { p : (cycleGraph N).Walk v v | p.length = k } →
        ↥(Finset.powersetCard (k / 2) (Finset.univ : Finset (Fin k))) := fun p ↦
      have hlen : (cycleWalkToSteps p.1).length = k := (cycleWalkToSteps_length p.1).trans p.2
      ⟨Finset.univ.filter fun i : Fin k ↦
          (cycleWalkToSteps p.1)[i.val]'(i.isLt.trans_eq hlen.symm) = true,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [card_filter_getElem_eq_count _ hlen]
          have hsum := count_true_add_count_false_bool (cycleWalkToSteps p.1)
          have hcf := hcnt_eq p
          omega⟩⟩
    have hinj : Function.Injective toFun := fun p₁ p₂ h ↦ by
      apply Subtype.ext
      apply cycleWalkToSteps_injective hN
      have hlen₁ : (cycleWalkToSteps p₁.1).length = k := (cycleWalkToSteps_length p₁.1).trans p₁.2
      have hlen₂ : (cycleWalkToSteps p₂.1).length = k := (cycleWalkToSteps_length p₂.1).trans p₂.2
      refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ _ ↦ ?_
      have hmem := Finset.ext_iff.mp (congrArg Subtype.val h) ⟨i, hlen₁ ▸ hi₁⟩
      simp only [toFun, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    have hsurj : Function.Surjective toFun := fun S ↦ by
      let l : List Bool := List.ofFn fun i : Fin k ↦ decide (i ∈ S.1)
      have hlen : l.length = k := by simp [l]
      have hcntT : l.count true = k / 2 := by
        rw [List.count_ofFn]
        simpa [Finset.card_filter] using (Finset.mem_powersetCard.mp S.2).2
      have hcntF : l.count false = k / 2 := by
        have hsum := count_true_add_count_false_bool l
        obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hkeven
        omega
      have htarg : cycleStepTarget N v l = v := by
        rw [cycleStepTarget_eq, hcntT, hcntF, sub_self, add_zero]
      let p : (cycleGraph N).Walk v v := (cycleWalkOfSteps hN v l).copy rfl htarg
      have hsteps : cycleWalkToSteps p = l := by
        rw [cycleWalkToSteps_copy htarg, cycleWalkToSteps_ofSteps]
      have hp_len : p.length = k := by rw [← cycleWalkToSteps_length p, hsteps, hlen]
      refine ⟨⟨p, hp_len⟩, Subtype.ext ?_⟩
      ext i
      simp only [toFun, Finset.mem_filter, Finset.mem_univ, true_and]
      have hget : (cycleWalkToSteps p)[i.val]'(by rw [hsteps, hlen]; exact i.isLt) =
          l[i.val]'(by rw [hlen]; exact i.isLt) := by
        simp [hsteps]
      rw [hget]
      simp [l]
    rw [Fintype.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩), Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · simp only [hkeven, ↓reduceIte, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hsum := count_true_add_count_false_bool (cycleWalkToSteps p)
    have hlen : (cycleWalkToSteps p).length = k := (cycleWalkToSteps_length p).trans hp
    have hcf : (cycleWalkToSteps p).count true = (cycleWalkToSteps p).count false :=
      hcnt_eq ⟨p, hp⟩
    exact hkeven ⟨(cycleWalkToSteps p).count true, by omega⟩

/-- For `2 * m < N` (`3 ≤ N`), the number of closed walks of length `2 * m` at any vertex `v` in
`cycleGraph N` equals the central binomial coefficient `Nat.choose (2 * m) m`. -/
theorem adjMatrix_pow_cycleGraph_diag_even_of_lt {N : ℕ} (hN : 3 ≤ N) (v : Fin N)
    {m : ℕ} (hm : 2 * m < N) :
    ((cycleGraph N).adjMatrix ℕ ^ (2 * m)) v v = Nat.choose (2 * m) m := by
  rw [adjMatrix_pow_cycleGraph_diag_of_lt hN v hm]
  simp [Nat.mul_div_right m zero_lt_two]

end CycleGraphWalks

/-! ### 3. Path Graphs `SimpleGraph.pathGraph N` -/

section PathGraphWalks

/-- The `i`-th normalized sine Fourier eigenvector coordinate of `pathGraph N` at vertex `v`. -/
noncomputable def pathFourierVec (N : ℕ) (i v : Fin N) : ℝ :=
  Real.sqrt (2 / ((N : ℝ) + 1)) *
    Real.sin (((i.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1))

/-- Definitional expansion of `SimpleGraph.pathFourierVec`. -/
theorem pathFourierVec_def (N : ℕ) (i : Fin N) :
    pathFourierVec N i = fun v : Fin N ↦
      Real.sqrt (2 / ((N : ℝ) + 1)) *
        Real.sin (((i.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) := by
  rfl

/-- Evaluation of `SimpleGraph.pathFourierVec` at vertex `v : Fin N`. -/
@[simp, grind =]
theorem pathFourierVec_apply (N : ℕ) (i v : Fin N) :
    pathFourierVec N i v =
      Real.sqrt (2 / ((N : ℝ) + 1)) *
        Real.sin (((i.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) := by
  rfl

private lemma pathGraph_neighborFinset_sum {N : ℕ} (v : Fin N) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) (hfN : f (N + 1) = 0) :
    ∑ w ∈ (pathGraph N).neighborFinset v, f (w.val + 1) = f v.val + f (v.val + 2) := by
  have hvlt := v.isLt
  have hmem : ∀ w : Fin N,
      w ∈ (pathGraph N).neighborFinset v ↔ v.val + 1 = w.val ∨ w.val + 1 = v.val := fun w ↦ by
    rw [mem_neighborFinset, pathGraph_adj]
  by_cases hv0 : v.val = 0 <;> by_cases hvN : v.val + 1 = N
  · have hemp : (pathGraph N).neighborFinset v = ∅ := by
      ext w; simp only [hmem, notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, hv0, hf0, show 0 + 2 = N + 1 by omega, hfN, add_zero]
  · let wR : Fin N := ⟨v.val + 1, by omega⟩
    have hset : (pathGraph N).neighborFinset v = {wR} := by
      ext w; simp only [hmem, Finset.mem_singleton, Fin.ext_iff]; dsimp [wR]; omega
    rw [hset, Finset.sum_singleton, hv0, hf0, zero_add]
    dsimp [wR]; rw [hv0]
  · let wL : Fin N := ⟨v.val - 1, by omega⟩
    have hset : (pathGraph N).neighborFinset v = {wL} := by
      ext w; simp only [hmem, Finset.mem_singleton, Fin.ext_iff]; dsimp [wL]; omega
    rw [hset, Finset.sum_singleton, show v.val + 2 = N + 1 by omega, hfN, add_zero]
    dsimp [wL]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)]
  · let wL : Fin N := ⟨v.val - 1, by omega⟩
    let wR : Fin N := ⟨v.val + 1, by omega⟩
    have hne : wL ≠ wR := by intro h; have := congrArg Fin.val h; dsimp [wL, wR] at this; omega
    have hset : (pathGraph N).neighborFinset v = {wL, wR} := by
      ext w; simp only [hmem, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      dsimp [wL, wR]; omega
    rw [hset, Finset.sum_pair hne]
    dsimp [wL, wR]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)]

/-- Eigenvector equation for `SimpleGraph.pathFourierVec` on `pathGraph N`. -/
theorem adjMatrix_mulVec_pathFourierVec (N : ℕ) (i : Fin N) :
    (pathGraph N).adjMatrix ℝ *ᵥ pathFourierVec N i =
      pathAdjEigenvalue N i • pathFourierVec N i := by
  ext v
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, pathAdjEigenvalue_apply]
  let c : ℝ := Real.sqrt (2 / ((N : ℝ) + 1))
  let α : ℝ := ((i.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)
  let f : ℕ → ℝ := fun m ↦ c * Real.sin (α * (m : ℝ))
  have hf0 : f 0 = 0 := by simp [f]
  have hfN : f (N + 1) = 0 := by
    dsimp [f, α]
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((i.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) * ((N + 1 : ℕ) : ℝ) =
        ((i.val + 1 : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hden],
      Real.sin_nat_mul_pi, mul_zero]
  have hterm : ∀ w : Fin N, pathFourierVec N i w = f (w.val + 1) := fun w ↦ by
    rw [pathFourierVec_apply]; dsimp [f, c, α]; push_cast; ring_nf
  simp_rw [hterm]
  rw [pathGraph_neighborFinset_sum v f hf0 hfN]
  dsimp [f]
  rw [show α * (v.val : ℝ) = α * ((v.val : ℝ) + 1) - α by ring,
    show α * ((v.val + 2 : ℕ) : ℝ) = α * ((v.val : ℝ) + 1) + α by push_cast; ring,
    Real.sin_sub, Real.sin_add]
  dsimp [α]
  push_cast
  ring

private lemma sum_cos_root_of_unity {m : ℕ} (hm : 0 < m) (r : ℤ) :
    ∑ x ∈ Finset.range m, Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ r then (m : ℝ) else 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdvd : (m : ℤ) ∣ r
  · obtain ⟨q, rfl⟩ := hdvd
    have harg : ∀ x : ℕ, 2 * Real.pi * (((m : ℤ) * q : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
        ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := fun x ↦ by
      push_cast; field_simp [hm_ne]
    simp only [dvd_mul_right, ↓reduceIte]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [harg x, Real.cos_int_mul_two_pi]]
    simp
  · simp only [hdvd, ↓reduceIte]
    set θ : ℝ := 2 * Real.pi * (r : ℝ) / (m : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hre : θ = (q : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hq
        simp at him
        linarith
      have hθ' : 2 * Real.pi * (r : ℝ) = 2 * Real.pi * ((m : ℝ) * (q : ℝ)) := by
        have := congrArg (· * (m : ℝ)) hre
        dsimp [θ] at this
        rw [div_mul_cancel₀ _ hm_ne] at this
        linarith
      exact hdvd ⟨q, by exact_mod_cast mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hθ'⟩
    have hsum0 : ∑ x ∈ Finset.range m, ζ ^ x = 0 := by
      have hpowm : ζ ^ m = 1 := by
        rw [← Complex.exp_nat_mul, show (m : ℂ) * ((θ : ℂ) * Complex.I) =
            (r : ℂ) * (2 * Real.pi * Complex.I) by
          have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          dsimp [θ]; push_cast; field_simp [hmC], Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne, hpowm, sub_self, zero_div]
    have hpow : ∀ x : ℕ,
        (ζ ^ x).re = Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) := fun x ↦ by
      rw [← Complex.exp_nat_mul, show (x : ℂ) * ((θ : ℂ) * Complex.I) =
          ((2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I by
        dsimp [θ]; push_cast; ring, Complex.exp_ofReal_mul_I_re]
    exact (by simpa [Complex.re_sum] using congrArg Complex.re hsum0) ▸
      Finset.sum_congr rfl fun x _ ↦ (hpow x).symm

/-- Orthonormality of `SimpleGraph.pathFourierVec N`: `pathFourierVec N i ⬝ᵥ pathFourierVec N j =
if i = j then 1 else 0`. -/
theorem dotProduct_pathFourierVec (N : ℕ) (i j : Fin N) :
    pathFourierVec N i ⬝ᵥ pathFourierVec N j = if i = j then 1 else 0 := by
  let M : ℕ := N + 1
  have hM : M = N + 1 := rfl
  have hMne : (M : ℝ) ≠ 0 := by positivity
  let a : ℕ := i.val + 1
  let b : ℕ := j.val + 1
  let g : ℕ → ℝ := fun k ↦
    Real.sin ((a : ℝ) * (k : ℝ) * Real.pi / (M : ℝ)) *
      Real.sin ((b : ℝ) * (k : ℝ) * Real.pi / (M : ℝ))
  have hg0 : g 0 = 0 := by simp [g]
  have hgM : g M = 0 := by
    dsimp [g]
    rw [show (a : ℝ) * (M : ℝ) * Real.pi / (M : ℝ) = (a : ℝ) * Real.pi by field_simp [hMne],
      Real.sin_nat_mul_pi, zero_mul]
  have hg_refl : ∀ l ≤ 2 * M, g (2 * M - l) = g l := fun l hl_le ↦ by
    have hs : ∀ c : ℕ,
        Real.sin ((c : ℝ) * ((2 * M - l : ℕ) : ℝ) * Real.pi / (M : ℝ)) =
          -Real.sin ((c : ℝ) * (l : ℝ) * Real.pi / (M : ℝ)) := fun c ↦ by
      rw [Nat.cast_sub hl_le]
      have harg : (c : ℝ) * ((2 * M : ℕ) - (l : ℝ)) * Real.pi / (M : ℝ) =
          -((c : ℝ) * (l : ℝ) * Real.pi / (M : ℝ)) + ((2 * c : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp [hMne]; ring
      rw [harg, Real.sin_add_nat_mul_pi, show (-1 : ℝ) ^ (2 * c) = 1 by
        rw [pow_mul, neg_one_sq, one_pow], one_mul, Real.sin_neg]
    dsimp [g]; rw [hs a, hs b, neg_mul_neg]
  have hdouble : ∑ k ∈ Finset.range (2 * M), g k = 2 * ∑ k ∈ Finset.range M, g k := by
    rw [two_mul, Finset.sum_range_add]
    have hsecond : ∑ k ∈ Finset.range M, g (M + k) = ∑ k ∈ Finset.range M, g k := by
      rw [hM, Finset.sum_range_succ', add_zero, hgM, add_zero]
      have hrefl_sum : ∑ k ∈ Finset.range N, g (N + 1 + (k + 1)) =
          ∑ k ∈ Finset.range N, g ((N - 1 - k) + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < N := Finset.mem_range.mp hk
        have hstep : N + 1 + (k + 1) = 2 * M - (N - 1 - k + 1) := by omega
        rw [hstep, hg_refl _ (by omega)]
      rw [hrefl_sum, Finset.sum_range_reflect (fun k ↦ g (k + 1)) N,
        Finset.sum_range_succ', hg0, add_zero]
    rw [hsecond, two_mul]
  have hcos_sum :
      ∑ k ∈ Finset.range (2 * M), g k = if i = j then (M : ℝ) else 0 := by
    let f : ℤ → ℕ → ℝ := fun r k ↦ 2 * Real.pi * (r : ℝ) * (k : ℝ) / ((2 * M : ℕ) : ℝ)
    have hsub : ∀ k, f ((i.val : ℤ) - (j.val : ℤ)) k =
        (a : ℝ) * (k : ℝ) * Real.pi / (M : ℝ) - (b : ℝ) * (k : ℝ) * Real.pi / (M : ℝ) := fun k ↦ by
      dsimp [f, a, b]; push_cast; field_simp [hMne]; ring
    have hadd : ∀ k, f ((i.val : ℤ) + (j.val : ℤ) + 2) k =
        (a : ℝ) * (k : ℝ) * Real.pi / (M : ℝ) + (b : ℝ) * (k : ℝ) * Real.pi / (M : ℝ) := fun k ↦ by
      dsimp [f, a, b]; push_cast; field_simp [hMne]; ring
    have hg_cos : ∀ k, g k =
        (1 / 2 : ℝ) * (Real.cos (f ((i.val : ℤ) - (j.val : ℤ)) k) -
          Real.cos (f ((i.val : ℤ) + (j.val : ℤ) + 2) k)) := fun k ↦ by
      dsimp [g]; rw [hsub k, hadd k, Real.cos_sub, Real.cos_add]; ring
    simp_rw [hg_cos, ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp [f]
    rw [sum_cos_root_of_unity (by omega : 0 < 2 * M) ((i.val : ℤ) - (j.val : ℤ)),
      sum_cos_root_of_unity (by omega : 0 < 2 * M) ((i.val : ℤ) + (j.val : ℤ) + 2)]
    have hdvd1 : (((2 * M : ℕ) : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ))) ↔ i = j := by
      have hilt : (i.val : ℤ) < N := Int.ofNat_lt.mpr i.isLt
      have hjlt : (j.val : ℤ) < N := Int.ofNat_lt.mpr j.isLt
      constructor
      · rintro ⟨q, hq⟩
        have hM_eqZ : ((2 * M : ℕ) : ℤ) = 2 * ((N : ℤ) + 1) := by dsimp [M]
        rw [hM_eqZ] at hq
        have hq0 : q = 0 := by
          by_contra hne
          have hq1 : q ≤ -1 ∨ 1 ≤ q := by omega
          rcases hq1 with h1 | h1 <;> nlinarith
        subst hq0
        exact Fin.ext (by omega)
      · intro hij; subst hij; simp
    have hdvd2 : ¬ (((2 * M : ℕ) : ℤ) ∣ ((i.val : ℤ) + (j.val : ℤ) + 2)) := by
      rintro ⟨q, hq⟩
      have hilt : (i.val : ℤ) < N := Int.ofNat_lt.mpr i.isLt
      have hjlt : (j.val : ℤ) < N := Int.ofNat_lt.mpr j.isLt
      have hM_eqZ : ((2 * M : ℕ) : ℤ) = 2 * ((N : ℤ) + 1) := by dsimp [M]
      rw [hM_eqZ] at hq
      have hq_pos : 1 ≤ q := by
        have : q ≤ 0 ∨ 1 ≤ q := by omega
        rcases this with h0 | h1
        · exfalso; nlinarith
        · exact h1
      nlinarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd2), sub_zero]
    by_cases hij : i = j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdvd1.mpr hij) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd1.mp h) hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      ring
  have hsum_range : ∑ k ∈ Finset.range M, g k = if i = j then (M : ℝ) / 2 else 0 := by
    have h2 : 2 * ∑ k ∈ Finset.range M, g k = if i = j then (M : ℝ) else 0 := by
      rw [← hdouble, hcos_sum]
    split_ifs at h2 ⊢ <;> linarith
  have hsum_fin : ∑ v : Fin N, g (v.val + 1) = ∑ k ∈ Finset.range M, g k := by
    rw [hM, Finset.sum_range_succ', hg0, add_zero, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1))]
  have hM_eq : (N : ℝ) + 1 = (M : ℝ) := by dsimp [M]; push_cast; rfl
  have hdot : pathFourierVec N i ⬝ᵥ pathFourierVec N j =
      (2 / (M : ℝ)) * ∑ v : Fin N, g (v.val + 1) := by
    simp only [dotProduct, pathFourierVec_apply, hM_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsq : Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ)) = 2 / (M : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    dsimp [g, a, b]
    push_cast
    rw [mul_mul_mul_comm, hsq]
  rw [hdot, hsum_fin, hsum_range]
  split_ifs with hij
  · field_simp [hMne]
  · simp

/-- Orthonormal Fourier eigenbasis of `pathGraph N` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def pathFourierBasis (N : ℕ) :
    OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ WithLp.toLp 2 (pathFourierVec N i)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, dotProduct_pathFourierVec]
  OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- Definitional expansion of `SimpleGraph.pathFourierBasis`. -/
theorem pathFourierBasis_def (N : ℕ) :
    ⇑(pathFourierBasis N) = fun i : Fin N ↦ WithLp.toLp 2 (pathFourierVec N i) := by
  ext i v
  change (pathFourierBasis N i) v = _
  dsimp [pathFourierBasis]
  rw [OrthonormalBasis.coe_mk]

/-- Evaluation of `SimpleGraph.pathFourierBasis` at index `i : Fin N`. -/
@[simp, grind =]
theorem pathFourierBasis_apply (N : ℕ) (i : Fin N) :
    pathFourierBasis N i = WithLp.toLp 2 (pathFourierVec N i) := by
  dsimp [pathFourierBasis]
  rw [OrthonormalBasis.coe_mk]

/-- Exact spectral formula for diagonal entries of `(pathGraph N).adjMatrix ℝ ^ k`. -/
theorem adjMatrix_pow_pathGraph_diag_eq (N : ℕ) (v : Fin N) (k : ℕ) :
    ((pathGraph N).adjMatrix ℝ ^ k) v v =
      (2 / ((N : ℝ) + 1)) *
        ∑ i : Fin N,
          (Real.sin (((i.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1))) ^ 2 *
            (2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1))) ^ k := by
  have heig : ∀ i : Fin N,
      (pathGraph N).adjMatrix ℝ *ᵥ ⇑(pathFourierBasis N i) =
        pathAdjEigenvalue N i • ⇑(pathFourierBasis N i) := fun i ↦ by
    rw [pathFourierBasis_apply]
    exact adjMatrix_mulVec_pathFourierVec N i
  rw [adjMatrix_pow_diag_eq_sum_sq_mul_pow (pathGraph N) (pathFourierBasis N)
    (pathAdjEigenvalue N) heig v k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pathFourierBasis_apply, WithLp.ofLp_toLp, pathFourierVec_apply, pathAdjEigenvalue_apply,
    mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma pathGraph_walk_parity {N : ℕ} {u v : Fin N} (p : (pathGraph N).Walk u v) :
    (p.length + u.val) % 2 = v.val % 2 := by
  induction p with
  | nil => simp
  | @cons u w v h _ ih =>
    rw [Walk.length_cons, pathGraph_adj] at *
    omega

private def pathWalkToSteps {N : ℕ} : ∀ {u v : Fin N}, (pathGraph N).Walk u v → List DyckStep
  | _, _, .nil => []
  | u, _, .cons (v := w) _ p =>
    (if u.val + 1 = w.val then DyckStep.U else DyckStep.D) :: pathWalkToSteps p

private lemma pathWalkToSteps_length {N : ℕ} {u v : Fin N} (p : (pathGraph N).Walk u v) :
    (pathWalkToSteps p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [pathWalkToSteps, ih]

private lemma pathWalkToSteps_injective {N : ℕ} {u v : Fin N} :
    Function.Injective (pathWalkToSteps (N := N) (u := u) (v := v)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil => cases p₂ <;> simp_all [pathWalkToSteps]
  | @cons u w₁ v h₁ q₁ ih =>
    cases p₂ with
    | nil => simp [pathWalkToSteps] at h
    | @cons _ w₂ _ h₂ q₂ =>
      simp only [pathWalkToSteps, List.cons.injEq] at h
      rw [pathGraph_adj] at h₁ h₂
      have hw : w₁ = w₂ := by
        apply Fin.ext
        by_cases hs : u.val + 1 = w₁.val <;> simp only [hs, ↓reduceIte] at h <;>
          split_ifs at h with hs2 <;> first | omega | cases h.1
      subst hw
      congr 1
      exact ih h.2

private lemma pathWalkToSteps_prefix_height {N : ℕ} {u v : Fin N} (p : (pathGraph N).Walk u v) :
    ((u.val : ℤ) + ((pathWalkToSteps p).count DyckStep.U : ℤ) -
        ((pathWalkToSteps p).count DyckStep.D : ℤ) = (v.val : ℤ)) ∧
      (∀ i : ℕ, ((pathWalkToSteps p).take i).count DyckStep.D ≤
        u.val + ((pathWalkToSteps p).take i).count DyckStep.U) := by
  induction p with
  | nil => simp [pathWalkToSteps]
  | @cons u w v h q ih =>
    have hadj := pathGraph_adj.mp h
    obtain ⟨ih_eq, ih_le⟩ := ih
    by_cases hs : u.val + 1 = w.val
    · rw [show pathWalkToSteps (Walk.cons h q) = DyckStep.U :: pathWalkToSteps q by
        simp [pathWalkToSteps, hs]]
      refine ⟨by simp; omega, fun i ↦ ?_⟩
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.take_succ_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)]
        have hi := ih_le i; omega
    · have hs' : w.val + 1 = u.val := hadj.resolve_left hs
      rw [show pathWalkToSteps (Walk.cons h q) = DyckStep.D :: pathWalkToSteps q by
        simp [pathWalkToSteps, hs]]
      refine ⟨by simp; omega, fun i ↦ ?_⟩
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.take_succ_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : DyckStep.D ≠ .U)]
        have hi := ih_le i; omega

private def dyckStepWalkTarget (x : ℕ) : List DyckStep → ℕ
  | [] => x
  | .U :: s => dyckStepWalkTarget (x + 1) s
  | .D :: s => dyckStepWalkTarget (x - 1) s

private lemma take_succ_U_counts (s : List DyckStep) (i : ℕ) :
    (((DyckStep.U :: s).take (i + 1)).count DyckStep.U = 1 + (s.take i).count DyckStep.U) ∧
    (((DyckStep.U :: s).take (i + 1)).count DyckStep.D = (s.take i).count DyckStep.D) :=
  ⟨by simp [List.take_succ_cons]; omega, by simp [List.take_succ_cons]⟩

private lemma take_succ_D_counts (s : List DyckStep) (i : ℕ) :
    (((DyckStep.D :: s).take (i + 1)).count DyckStep.U = (s.take i).count DyckStep.U) ∧
    (((DyckStep.D :: s).take (i + 1)).count DyckStep.D = 1 + (s.take i).count DyckStep.D) :=
  ⟨by simp [List.take_succ_cons], by simp [List.take_succ_cons]; omega⟩

private lemma dyckStepWalkTarget_eq (x : ℕ) (s : List DyckStep)
    (hnonneg : ∀ i, (s.take i).count DyckStep.D ≤ x + (s.take i).count DyckStep.U) :
    dyckStepWalkTarget x s + s.count DyckStep.D = x + s.count DyckStep.U := by
  induction s generalizing x with
  | nil => simp [dyckStepWalkTarget]
  | cons a s ih =>
    cases a
    · have ih' := ih (x + 1) fun i ↦ by
        have hi := hnonneg (i + 1); have hsc := take_succ_U_counts s i; omega
      simp [dyckStepWalkTarget]; omega
    · have hx : 1 ≤ x := by
        have h1 := hnonneg 1
        simp [List.take] at h1
        omega
      have ih' := ih (x - 1) fun i ↦ by
        have hi := hnonneg (i + 1); have hsc := take_succ_D_counts s i; omega
      simp [dyckStepWalkTarget]; omega

private lemma exists_pathWalk_of_steps {N : ℕ} (x : ℕ) (hx : x < N) (s : List DyckStep)
    (hnonneg : ∀ i, (s.take i).count DyckStep.D ≤ x + (s.take i).count DyckStep.U)
    (hlt : ∀ i, x + (s.take i).count DyckStep.U < N + (s.take i).count DyckStep.D) :
    ∃ (ht : dyckStepWalkTarget x s < N)
      (p : (pathGraph N).Walk ⟨x, hx⟩ ⟨dyckStepWalkTarget x s, ht⟩),
      pathWalkToSteps p = s := by
  induction s generalizing x with
  | nil => exact ⟨hx, .nil, rfl⟩
  | cons a s ih =>
    cases a
    · have hx1 : x + 1 < N := by
        have h1 := hlt 1
        simp [List.take] at h1
        omega
      have hnonneg' :
          ∀ i, (s.take i).count DyckStep.D ≤ (x + 1) + (s.take i).count DyckStep.U :=
        fun i ↦ by have hi := hnonneg (i + 1); have hsc := take_succ_U_counts s i; omega
      have hlt' :
          ∀ i, (x + 1) + (s.take i).count DyckStep.U < N + (s.take i).count DyckStep.D :=
        fun i ↦ by have hi := hlt (i + 1); have hsc := take_succ_U_counts s i; omega
      obtain ⟨ht, q, hq⟩ := ih (x + 1) hx1 hnonneg' hlt'
      refine ⟨ht, Walk.cons (by rw [pathGraph_adj]; left; rfl) q, ?_⟩
      rw [pathWalkToSteps.eq_def]
      simp only [↓reduceIte]
      exact congrArg (DyckStep.U :: ·) hq
    · have hxpos : 1 ≤ x := by
        have h1 := hnonneg 1
        simp [List.take] at h1
        omega
      have hx1 : x - 1 < N := by omega
      have hnonneg' :
          ∀ i, (s.take i).count DyckStep.D ≤ (x - 1) + (s.take i).count DyckStep.U :=
        fun i ↦ by have hi := hnonneg (i + 1); have hsc := take_succ_D_counts s i; omega
      have hlt' :
          ∀ i, (x - 1) + (s.take i).count DyckStep.U < N + (s.take i).count DyckStep.D :=
        fun i ↦ by have hi := hlt (i + 1); have hsc := take_succ_D_counts s i; omega
      obtain ⟨ht, q, hq⟩ := ih (x - 1) hx1 hnonneg' hlt'
      refine ⟨ht, Walk.cons (by rw [pathGraph_adj]; right; dsimp; omega) q, ?_⟩
      have hne : ¬ x + 1 = x - 1 := by omega
      rw [pathWalkToSteps.eq_def]
      simp only [hne, ↓reduceIte]
      exact congrArg (DyckStep.D :: ·) hq

private lemma pathWalkToSteps_copy {N : ℕ} {u v₁ v₂ : Fin N} (hv : v₁ = v₂)
    (p : (pathGraph N).Walk u v₁) :
    pathWalkToSteps (p.copy rfl hv) = pathWalkToSteps p := by
  subst hv; rfl

private lemma count_take_le_count {α : Type*} [BEq α] (a : α) (l : List α)
    (i : ℕ) : (l.take i).count a ≤ l.count a :=
  (List.take_prefix i l).sublist.count_le a

private noncomputable def pathClosedWalkEquivDyckWord {N m : ℕ} (hN : 0 < N) (hm : m < N) :
    { p : (pathGraph N).Walk ⟨0, hN⟩ ⟨0, hN⟩ | p.length = 2 * m } ≃
      { d : DyckWord // d.semilength = m } :=
  let toFun : { p : (pathGraph N).Walk ⟨0, hN⟩ ⟨0, hN⟩ | p.length = 2 * m } →
      { d : DyckWord // d.semilength = m } := fun p ↦
    have hpref := pathWalkToSteps_prefix_height p.1
    have hcnt : (pathWalkToSteps p.1).count DyckStep.U =
        (pathWalkToSteps p.1).count DyckStep.D := by
      have h0 := hpref.1; dsimp at h0; omega
    let d : DyckWord := ⟨pathWalkToSteps p.1, hcnt, fun i ↦ by
      have hi := hpref.2 i; dsimp at hi; omega⟩
    have hsemi : d.semilength = m := by
      have h2 := d.two_mul_semilength_eq_length
      have hlen : d.toList.length = 2 * m := (pathWalkToSteps_length p.1).trans p.2
      omega
    ⟨d, hsemi⟩
  have hinj : Function.Injective toFun := fun p₁ p₂ h ↦ by
    apply Subtype.ext
    apply pathWalkToSteps_injective
    exact congrArg (fun x : { d : DyckWord // d.semilength = m } ↦ x.1.toList) h
  have hsurj : Function.Surjective toFun := fun d ↦ by
    have hnonneg : ∀ i, (d.1.toList.take i).count DyckStep.D ≤
        0 + (d.1.toList.take i).count DyckStep.U := fun i ↦ by
      rw [zero_add]; exact d.1.count_D_le_count_U i
    have hlt : ∀ i, 0 + (d.1.toList.take i).count DyckStep.U <
        N + (d.1.toList.take i).count DyckStep.D := fun i ↦ by
      have h1 := count_take_le_count DyckStep.U d.1.toList i
      have h2 : d.1.toList.count DyckStep.U = m := d.2
      omega
    have htarg : dyckStepWalkTarget 0 d.1.toList = 0 := by
      have ht := dyckStepWalkTarget_eq 0 d.1.toList hnonneg
      rw [d.1.count_U_eq_count_D, zero_add] at ht
      omega
    obtain ⟨ht, p, hp⟩ := exists_pathWalk_of_steps 0 hN d.1.toList hnonneg hlt
    let hend : (⟨dyckStepWalkTarget 0 d.1.toList, ht⟩ : Fin N) = ⟨0, hN⟩ := Fin.ext htarg
    let p' : (pathGraph N).Walk ⟨0, hN⟩ ⟨0, hN⟩ := p.copy rfl hend
    have hsteps : pathWalkToSteps p' = d.1.toList := by
      rw [pathWalkToSteps_copy hend p, hp]
    have hlen : p'.length = 2 * m := by
      rw [← pathWalkToSteps_length p', hsteps, ← d.1.two_mul_semilength_eq_length, d.2]
    refine ⟨⟨p', hlen⟩, Subtype.ext (DyckWord.ext hsteps)⟩
  Equiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- Closed-walk Catalan formula at endpoint `0` of `pathGraph N` (`1 ≤ N`, `k < 2 * N`):
`((pathGraph N).adjMatrix ℕ ^ k) ⟨0, hn⟩ ⟨0, hn⟩ = if Even k then catalan (k / 2) else 0`. -/
theorem adjMatrix_pow_pathGraph_zero_of_lt {N : ℕ} (hn : 1 ≤ N) {k : ℕ} (hk : k < 2 * N) :
    ((pathGraph N).adjMatrix ℕ ^ k) ⟨0, hn⟩ ⟨0, hn⟩ =
      if Even k then catalan (k / 2) else 0 := by
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  by_cases hkeven : Even k
  · simp only [hkeven, ↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := even_iff_exists_two_mul.mp hkeven
    rw [Nat.mul_div_right m zero_lt_two]
    have hm : m < N := by omega
    rw [Fintype.card_congr (pathClosedWalkEquivDyckWord hn hm),
      DyckWord.card_dyckWord_semilength_eq_catalan]
  · simp only [hkeven, ↓reduceIte, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hpar := pathGraph_walk_parity p
    rw [hp] at hpar
    exact hkeven (Nat.even_iff.mpr (by simpa using hpar))

/-- For `1 ≤ N` and `m < N`, the number of closed walks of length `2 * m` at endpoint `0` of
`pathGraph N` equals the `m`-th Catalan number `catalan m`. -/
theorem adjMatrix_pow_pathGraph_zero_even_of_lt {N : ℕ} (hn : 1 ≤ N) {m : ℕ} (hm : m < N) :
    ((pathGraph N).adjMatrix ℕ ^ (2 * m)) ⟨0, hn⟩ ⟨0, hn⟩ = catalan m := by
  rw [adjMatrix_pow_pathGraph_zero_of_lt hn (by omega : 2 * m < 2 * N)]
  simp [Nat.mul_div_right m zero_lt_two]

end PathGraphWalks

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section WalkWitnesses

/-- Sharpness of `k < N` in `adjMatrix_pow_cycleGraph_diag_of_lt`: on `cycleGraph 3` (`K₃`),
there are `2` closed walks of length `3` based at `0` (whereas the odd-length binomial branch would
give `0`). -/
theorem cycleGraph_three_walk_three :
    ((cycleGraph 3).adjMatrix ℕ ^ 3) 0 0 = 2 := by
  decide

/-- Sharpness of `m < N` in `adjMatrix_pow_pathGraph_zero_even_of_lt`: on `pathGraph 2` (`K₂`),
there is only `1` closed walk of length `4` based at `0`. -/
theorem pathGraph_two_walk_four :
    ((pathGraph 2).adjMatrix ℕ ^ 4) 0 0 = 1 := by
  decide

/-- On `pathGraph 2`, the length-`4` closed-walk count at `0` differs strictly from `catalan 2`. -/
theorem pathGraph_two_walk_four_ne_catalan :
    ((pathGraph 2).adjMatrix ℕ ^ 4) 0 0 ≠ catalan 2 := by
  rw [pathGraph_two_walk_four, catalan_two]
  decide

/-- Concrete `k = 2` moment check for `walkSpectralMeasure` on `cycleGraph 4` at vertex `0`. -/
theorem walkSpectralMeasure_cycleGraph_four_witness :
    ∫ x : ℝ, x ^ 2 ∂(walkSpectralMeasure (cycleFourierBasis 4)
      (fun j : Fin 4 ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq 4 j : ℝ) / 4)) 0) = 2 := by
  have heig : ∀ j : Fin 4,
      (cycleGraph 4).adjMatrix ℝ *ᵥ ⇑(cycleFourierBasis 4 j) =
        (2 * Real.cos (2 * Real.pi * (cycleFourierFreq 4 j : ℝ) / 4)) •
          ⇑(cycleFourierBasis 4 j) := fun j ↦ by
    simpa using adjMatrix_mulVec_cycleFourierBasis (N := 4) (by omega) j
  rw [integral_pow_walkSpectralMeasure (cycleGraph 4) (cycleFourierBasis 4) _ heig 0 2,
    ← card_walk_eq_adjMatrix_pow]
  have hwalk : ((cycleGraph 4).adjMatrix ℕ ^ 2) 0 0 = 2 := by decide
  rw [adjMatrix_pow_apply_eq_card_walk] at hwalk
  exact_mod_cast hwalk

end WalkWitnesses

end SimpleGraph
