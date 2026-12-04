/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PDE.TrafficNetwork.WeakSolutions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Coclite–Garavello–Piccoli Global Existence for Traffic Flow on Road Networks

This module states the canonical global existence `megatheorem` of Coclite–Garavello–Piccoli
(2005) (extended to bounded roads with BV Bardos–Leroux–Nédélec external boundary data in
Garavello–Piccoli 2006, Chapters 5 and 8) for Lighthill–Whitham–Richards conservation laws on
directed road networks, derives `@[megatheorem_corollary]` specializations (Kirchhoff balance,
single-junction networks, and Greenshields quadratic fluxes), and proves in Lean under standard
Lean axioms:
- the global stationary constant-state existence base case on any single uncoupled road
  (`stationaryConst_isWeakEntropicNetworkSolution_baseCase`),
- the non-vacuity and sharpness witnesses for `IsCGPNonDegenerateMatrix` (showing a $2 \times 2$
  CGP distribution matrix can violate non-degeneracy, while an asymmetric $2 \times 2$ routing
  matrix satisfies both `IsCGPDistributionMatrix` and `IsCGPNonDegenerateMatrix`), and
- strict concavity sharpness for `IsConcaveTrafficFlux` via a non-strictly-concave triangular flux.

## Main declarations

- `TrafficNetwork.cocliteGaravelloPiccoli_network_existence` (`megatheorem`)
- `TrafficNetwork.cocliteGaravelloPiccoli_network_exists_kirchhoff` (`@[megatheorem_corollary]`)
- `TrafficNetwork.cocliteGaravelloPiccoli_singleJunction_existence` (`@[megatheorem_corollary]`)
- `TrafficNetwork.cocliteGaravelloPiccoli_greenshields_existence` (`@[megatheorem_corollary]`)
- `TrafficNetwork.stationaryConst_isWeakEntropicNetworkSolution_baseCase`
- `TrafficNetwork.exists_isCGPDistributionMatrix_not_nonDegenerate`
- `TrafficNetwork.exists_isCGPDistributionMatrix_and_nonDegenerate`
- `TrafficNetwork.exists_not_isConcaveTrafficFlux_triangular`
-/

@[expose] public section

noncomputable section

namespace TrafficNetwork

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal Matrix

/-- **Coclite–Garavello–Piccoli Global Existence on Road Networks** (G. M. Coclite, M. Garavello,
and B. Piccoli, *Traffic flow on a road network*, *SIAM J. Math. Anal.* 36 (2005), no. 6,
1862–1886, Theorem 5.2; bounded-road initial-boundary value extension with BV Bardos–Leroux–Nédélec
external boundary data in M. Garavello and B. Piccoli, *Traffic Flow on Networks: Conservation Laws
Models*, AIMS Series on Applied Mathematics, Vol. 1 (2006), Chapters 5 and 8): for a finite directed
road network `G` with a $C^2$ bell-shaped strictly concave traffic flux `f` on `[0, ρmax]`
satisfying $f''(\rho) < 0$ everywhere on `[0, ρmax]`, CGP distribution matrices `A J` at every
junction `J` satisfying the non-degeneracy condition `IsCGPNonDegenerateMatrix (A J)` and
`1 ≤ G.inDeg J ≤ G.outDeg J`, bounded-variation initial data `ρ₀ i ∈ [0, ρmax]`, and
bounded-variation external boundary data `ρLeftBdry i, ρRightBdry i ∈ [0, ρmax]`, there exists a
global $C([0, \infty); L^1)$ weak entropic CGP network solution `ρ` in the sense of
`IsWeakEntropicNetworkSolution`. -/
megatheorem cocliteGaravelloPiccoli_network_existence
    {nRoads nJunc : ℕ} (G : RoadNetwork nRoads nJunc) {ρmax : ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveTrafficFlux ρmax f)
    (hf_c2 : ContDiffOn ℝ 2 f (Icc 0 ρmax))
    (hf_d2 : ∀ ρ ∈ Icc 0 ρmax, iteratedDerivWithin 2 f (Icc 0 ρmax) ρ < 0)
    {A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ}
    (hA : ∀ J, IsCGPDistributionMatrix (A J))
    (hP : ∀ J, IsCGPNonDegenerateMatrix (A J))
    (hDeg : ∀ J, 1 ≤ G.inDeg J ∧ G.inDeg J ≤ G.outDeg J)
    (ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ)
    (hρ₀_mem : ∀ i, ∀ x ∈ Icc (G.a i) (G.b i), ρ₀ i x ∈ Icc 0 ρmax)
    (hρ₀_bv : ∀ i, BoundedVariationOn (ρ₀ i) (Icc (G.a i) (G.b i)))
    (hρL_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρLeftBdry i t ∈ Icc 0 ρmax)
    (hρL_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρLeftBdry i) (Icc 0 T))
    (hρR_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρRightBdry i t ∈ Icc 0 ρmax)
    (hρR_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρRightBdry i) (Icc 0 T)) :
    ∃ ρ : Fin nRoads → ℝ → ℝ → ℝ,
      IsWeakEntropicNetworkSolution G ρmax f A ρ₀ ρLeftBdry ρRightBdry ρ

/-- **Global existence with a.e. Kirchhoff flux conservation** under the Coclite–Garavello–Piccoli
(2005) hypotheses. -/
@[megatheorem_corollary]
theorem cocliteGaravelloPiccoli_network_exists_kirchhoff
    {nRoads nJunc : ℕ} (G : RoadNetwork nRoads nJunc) {ρmax : ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveTrafficFlux ρmax f)
    (hf_c2 : ContDiffOn ℝ 2 f (Icc 0 ρmax))
    (hf_d2 : ∀ ρ ∈ Icc 0 ρmax, iteratedDerivWithin 2 f (Icc 0 ρmax) ρ < 0)
    {A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ}
    (hA : ∀ J, IsCGPDistributionMatrix (A J))
    (hP : ∀ J, IsCGPNonDegenerateMatrix (A J))
    (hDeg : ∀ J, 1 ≤ G.inDeg J ∧ G.inDeg J ≤ G.outDeg J)
    (ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ)
    (hρ₀_mem : ∀ i, ∀ x ∈ Icc (G.a i) (G.b i), ρ₀ i x ∈ Icc 0 ρmax)
    (hρ₀_bv : ∀ i, BoundedVariationOn (ρ₀ i) (Icc (G.a i) (G.b i)))
    (hρL_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρLeftBdry i t ∈ Icc 0 ρmax)
    (hρL_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρLeftBdry i) (Icc 0 T))
    (hρR_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρRightBdry i t ∈ Icc 0 ρmax)
    (hρR_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρRightBdry i) (Icc 0 T)) :
    ∃ ρ : Fin nRoads → ℝ → ℝ → ℝ,
      IsWeakEntropicNetworkSolution G ρmax f A ρ₀ ρLeftBdry ρRightBdry ρ ∧
      ∃ ρL ρR : Fin nRoads → ℝ → ℝ,
        ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          (∀ i, HasRightTraceAt (ρ i t) (G.a i) (ρL i t) ∧
            HasLeftTraceAt (ρ i t) (G.b i) (ρR i t)) ∧
          ∀ J : Fin nJunc,
            ∑ k : Fin (G.inDeg J), f (ρR (G.inRoad J k) t) =
              ∑ l : Fin (G.outDeg J), f (ρL (G.outRoad J l) t) := by
  obtain ⟨ρ, hρ⟩ := cocliteGaravelloPiccoli_network_existence G hf hf_c2 hf_d2
    hA hP hDeg ρ₀ ρLeftBdry ρRightBdry hρ₀_mem hρ₀_bv hρL_mem hρL_bv hρR_mem hρR_bv
  exact ⟨ρ, hρ, hρ.kirchhoff_ae hA⟩

/-- **Single-junction specialization of Coclite–Garavello–Piccoli global existence** on a star
network with `n` incoming roads on `[-1, 0]` and `m` outgoing roads on `[0, 1]`
(`1 ≤ n ≤ m`). -/
@[megatheorem_corollary]
theorem cocliteGaravelloPiccoli_singleJunction_existence
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {ρmax : ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveTrafficFlux ρmax f)
    (hf_c2 : ContDiffOn ℝ 2 f (Icc 0 ρmax))
    (hf_d2 : ∀ ρ ∈ Icc 0 ρmax, iteratedDerivWithin 2 f (Icc 0 ρmax) ρ < 0)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCGPDistributionMatrix A) (hP : IsCGPNonDegenerateMatrix A)
    (ρ₀ ρLeftBdry ρRightBdry : Fin (n + m) → ℝ → ℝ)
    (hρ₀_mem : ∀ i, ∀ x ∈ Icc ((singleJunctionNetwork n m).a i)
      ((singleJunctionNetwork n m).b i), ρ₀ i x ∈ Icc 0 ρmax)
    (hρ₀_bv : ∀ i, BoundedVariationOn (ρ₀ i)
      (Icc ((singleJunctionNetwork n m).a i) ((singleJunctionNetwork n m).b i)))
    (hρL_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρLeftBdry i t ∈ Icc 0 ρmax)
    (hρL_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρLeftBdry i) (Icc 0 T))
    (hρR_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρRightBdry i t ∈ Icc 0 ρmax)
    (hρR_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρRightBdry i) (Icc 0 T)) :
    ∃ ρ : Fin (n + m) → ℝ → ℝ → ℝ,
      IsWeakEntropicNetworkSolution (singleJunctionNetwork n m) ρmax f (fun _ ↦ A)
        ρ₀ ρLeftBdry ρRightBdry ρ :=
  cocliteGaravelloPiccoli_network_existence (singleJunctionNetwork n m)
    hf hf_c2 hf_d2 (fun _ ↦ hA) (fun _ ↦ hP) (fun _ ↦ ⟨hn, hnm⟩)
    ρ₀ ρLeftBdry ρRightBdry hρ₀_mem hρ₀_bv hρL_mem hρL_bv hρR_mem hρR_bv

/-- **Greenshields-flux specialization of Coclite–Garavello–Piccoli global existence**: for any
`umax > 0` and `ρmax > 0`, `greenshieldsFlux umax ρmax` automatically satisfies the `C²` strict
concavity and negative second-derivative hypotheses. -/
@[megatheorem_corollary]
theorem cocliteGaravelloPiccoli_greenshields_existence
    {nRoads nJunc : ℕ} (G : RoadNetwork nRoads nJunc) {umax ρmax : ℝ}
    (hu : 0 < umax) (hρ : 0 < ρmax)
    {A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ}
    (hA : ∀ J, IsCGPDistributionMatrix (A J))
    (hP : ∀ J, IsCGPNonDegenerateMatrix (A J))
    (hDeg : ∀ J, 1 ≤ G.inDeg J ∧ G.inDeg J ≤ G.outDeg J)
    (ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ)
    (hρ₀_mem : ∀ i, ∀ x ∈ Icc (G.a i) (G.b i), ρ₀ i x ∈ Icc 0 ρmax)
    (hρ₀_bv : ∀ i, BoundedVariationOn (ρ₀ i) (Icc (G.a i) (G.b i)))
    (hρL_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρLeftBdry i t ∈ Icc 0 ρmax)
    (hρL_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρLeftBdry i) (Icc 0 T))
    (hρR_mem : ∀ i, ∀ t ≥ (0 : ℝ), ρRightBdry i t ∈ Icc 0 ρmax)
    (hρR_bv : ∀ i, ∀ T > (0 : ℝ), BoundedVariationOn (ρRightBdry i) (Icc 0 T)) :
    ∃ ρ : Fin nRoads → ℝ → ℝ → ℝ,
      IsWeakEntropicNetworkSolution G ρmax (greenshieldsFlux umax ρmax) A
        ρ₀ ρLeftBdry ρRightBdry ρ := by
  refine cocliteGaravelloPiccoli_network_existence G
    (isConcaveTrafficFlux_greenshieldsFlux hu hρ)
    (contDiffOn_two_greenshieldsFlux umax ρmax)
    (fun ρ hρ_mem ↦ ?_) hA hP hDeg
    ρ₀ ρLeftBdry ρRightBdry hρ₀_mem hρ₀_bv hρL_mem hρL_bv hρR_mem hρR_bv
  rw [iteratedDerivWithin_two_greenshieldsFlux umax hρ hρ_mem]
  exact neg_lt_zero.mpr (div_pos (mul_pos two_pos hu) hρ)

/-- **Global stationary constant-state base case** (proved under standard Lean axioms): on any
single uncoupled road `[a, b]` (`a < b`) with any flux `f` and constant initial/boundary data
`c ∈ [0, ρmax]`, the stationary constant density `ρ _ _ _ := c` is a global
`IsWeakEntropicNetworkSolution`. -/
theorem stationaryConst_isWeakEntropicNetworkSolution_baseCase
    {a b ρmax c : ℝ} (hab : a < b) (hc : c ∈ Icc 0 ρmax) (f : ℝ → ℝ) :
    let G : RoadNetwork 1 0 := {
      a := fun _ ↦ a
      b := fun _ ↦ b
      a_lt_b := fun _ ↦ hab
      srcJunc := fun _ ↦ none
      dstJunc := fun _ ↦ none
      inDeg := fun J ↦ Fin.elim0 J
      outDeg := fun J ↦ Fin.elim0 J
      inRoadEquiv := fun J ↦ Fin.elim0 J
      outRoadEquiv := fun J ↦ Fin.elim0 J
    }
    let A : ∀ J : Fin 0, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ := fun J ↦ Fin.elim0 J
    IsWeakEntropicNetworkSolution G ρmax f A
      (fun _ _ ↦ c) (fun _ _ ↦ c) (fun _ _ ↦ c) (fun _ _ _ ↦ c) := by
  intro G A
  have hbv : ∀ d : ℝ, BoundedVariationOn (fun _ : ℝ ↦ d) (Icc a b) := fun d ↦ by
    change eVariationOn (fun _ : ℝ ↦ d) (Icc a b) ≠ ⊤
    rw [eVariationOn.constant_on (fun _ hx _ hy ↦ by
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl)]
    exact ENNReal.zero_ne_top
  refine ⟨fun _ _ _ _ _ ↦ hc, fun _ ↦ aestronglyMeasurable_const,
    fun _ _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ _ ↦ hbv (f c), fun _ ↦ ae_of_all _ fun _ ↦ rfl, fun _ _ _ ↦ ?_,
    fun _ ↦ satisfiesRoadConservationWeakOn_const f a b c,
    fun _ ↦ satisfiesRoadKruzkovEntropyOn_const f a b c,
    fun _ _ ↦ c, fun _ _ ↦ c, ae_of_all _ fun _ ↦
      ⟨fun _ ↦ ⟨hasRightTraceAt_const a c, hasLeftTraceAt_const b c⟩,
       fun _ _ ↦ satisfiesBLNLeft_refl f c, fun _ _ ↦ satisfiesBLNRight_refl f c,
       fun J ↦ Fin.elim0 J⟩⟩
  simpa using tendsto_const_nhds

/-- **Non-vacuity and sharpness of CGP distribution matrices**: there exist `2 × 2` CGP distribution
matrices that fail `IsCGPNonDegenerateMatrix` (e.g., all entries equal `1/2`, whose equal rows sum
to `(1, 1)`). -/
theorem exists_isCGPDistributionMatrix_not_nonDegenerate :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsCGPDistributionMatrix A ∧ ¬ IsCGPNonDegenerateMatrix A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 / 2, 1 / 2], ![1 - (1 / 2 : ℝ), 1 - (1 / 2 : ℝ)]]
  have hA : IsCGPDistributionMatrix A := by
    refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> fin_cases i <;> norm_num [A]
    · fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  refine ⟨A, hA, ?_⟩
  rw [isCGPNonDegenerateMatrix_two_iff hA]
  norm_num

/-- **Non-vacuity of CGP distribution + non-degeneracy**: there exists an explicit `2 × 2` matrix
satisfying both `IsCGPDistributionMatrix` and `IsCGPNonDegenerateMatrix` (e.g., `![![2/3, 1/3],
![1/3, 2/3]]`). -/
theorem exists_isCGPDistributionMatrix_and_nonDegenerate :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsCGPDistributionMatrix A ∧ IsCGPNonDegenerateMatrix A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![2 / 3, 1 / 3], ![1 - (2 / 3 : ℝ), 1 - (1 / 3 : ℝ)]]
  have hA : IsCGPDistributionMatrix A := by
    refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> fin_cases i <;> norm_num [A]
    · fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  refine ⟨A, hA, ?_⟩
  rw [isCGPNonDegenerateMatrix_two_iff hA]
  norm_num

/-- **Sharpness of strict concavity for traffic fluxes**: a continuous, piecewise-linear triangular
flux vanishing at `0` and `1` is concave on `[0, 1]` yet fails `IsConcaveTrafficFlux 1` (and does
not possess strictly decreasing/increasing branch inverses). -/
theorem exists_not_isConcaveTrafficFlux_triangular :
    ∃ f : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) f ∧ f 0 = 0 ∧ f 1 = 0 ∧ ¬ IsConcaveTrafficFlux 1 f := by
  let f : ℝ → ℝ := fun ρ ↦ min ρ (1 - ρ)
  refine ⟨f, ?_, by norm_num [f], by norm_num [f], ?_⟩
  · exact (concaveOn_id (convex_Icc 0 1)).inf
      ((concaveOn_const 1 (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1)))
  · intro hf
    have hlt := hf.strictConcaveOn.2 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    norm_num [f] at hlt

end TrafficNetwork
