module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.Combinatorial.RobustNetworkEncoding
public import PaperLib.Optimization.Combinatorial.StaticRoutingLP

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Optimization.Combinatorial.ObliviousTreeRouting

/-!
# Logarithmic Approximation for Linear-Cost Robust Network Design

This module proves the unconditional `144 * log (max 2 |V|)` approximation guarantee for the
deterministic static-routing LP algorithm `PaperLib.RobustNetwork.linearCostLogApprox` on
well-formed encoded dynamic linear-cost robust network design instances, together with primal
attainment, monotonicity, and zero-cost base theorems.

The proof assembles the component-wise Gupta (2004) + Fakcharoenphol–Rao–Talwar (2004) oblivious
routing (`PaperLib.RobustNetwork.component_gupta_routing`) across all connected components of the
network, dualizes the per-edge polytope load constraints via affine Farkas duality
(`Matrix.exists_dual_le_of_forall_le`), and invokes exact optimality of
`PaperLib.Optimization.EllipsoidLP.lpMinimize` on `PaperLib.RobustNetwork.staticRoutingLP`.

## Main results

* `PaperLib.RobustNetwork.exists_opt_linearCost_vector`: primal attainment for every well-formed
  encoded linear-cost instance.
* `PaperLib.RobustNetwork.isLinearCostVectorApprox_mono`: monotonicity of linear-cost approximation
  ratios.
* `PaperLib.RobustNetwork.optCost_eq_zero_of_zero_mem`: optimal cost vanishes when `0 ∈ capSet`.
* `PaperLib.RobustNetwork.isLinearCostVectorApprox_linearCostLogApprox`: unconditional
  `144 * Real.log (max 2 |V|)` approximation guarantee for `linearCostLogApprox`.

## References

* A. Gupta, *A note on the oblivious routing problem*, manuscript (2004).
* J. Fakcharoenphol, S. Rao, and K. Talwar, *A tight bound on approximating arbitrary metrics by
  tree metrics*, Journal of Computer and System Sciences 69(3) (2004), 485–497.
  DOI: 10.1016/j.jcss.2004.04.011.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313. DOI: 10.1007/s11081-005-1741-7.
* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129. DOI: 10.1145/1324215.1324242.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix
open Cslib.Complexity
open PaperLib.Optimization.EllipsoidLP

/-! ### 1. Attainment, monotonicity, and zero-cost base lemmas -/

/-- **Primal attainment for well-formed encoded linear-cost instances**: every well-formed
`EncodedLinearCostInstance` admits a feasible capacity reservation vector `u ∈ inst.capSet`
achieving `∑ e, inst.costVec e * u e = inst.optCost`. -/
theorem exists_opt_linearCost_vector (inst : EncodedLinearCostInstance) (hwf : inst.WellFormed) :
    ∃ u ∈ inst.capSet,
      (∑ e : Fin inst.network.edges.length, inst.costVec e * u e) = inst.optCost := by
  have hwf' := (EncodedLinearCostInstance.wellFormed_iff inst).mp hwf
  rw [EncodedLinearCostInstance.optCost_eq]
  exact exists_eq_minLinearCost (EncodedLinearCostInstance.costVec_nonneg hwf)
    hwf'.2.2.2.2.2.2.2
    (fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu)).1)
    (EncodedLinearCostInstance.isMatrixPolyhedron_capSet hwf)

/-- **Monotonicity of linear-cost approximation ratios**: any `α`-approximation algorithm is also
a `β`-approximation algorithm whenever `α inst ≤ β inst` on all well-formed instances. -/
theorem isLinearCostVectorApprox_mono {alg : EncodedLinearCostInstance → List ℚ}
    {α β : EncodedLinearCostInstance → ℝ}
    (h : IsLinearCostVectorApprox alg α) (hle : ∀ inst, inst.WellFormed → α inst ≤ β inst) :
    IsLinearCostVectorApprox alg β := by
  rw [isLinearCostVectorApprox_iff] at h ⊢
  intro inst hwf
  obtain ⟨hlen, hmem, hcost⟩ := h inst hwf
  refine ⟨hlen, hmem, hcost.trans ?_⟩
  rw [EncodedLinearCostInstance.optCost_eq]
  exact mul_le_mul_of_nonneg_right (hle inst hwf)
    (minLinearCost_nonneg (EncodedLinearCostInstance.costVec_nonneg hwf)
      (fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu)).1))

/-- **Optimal linear cost vanishes when zero capacity is feasible**: if `0 ∈ inst.capSet` for a
well-formed instance, then `inst.optCost = 0`. -/
theorem optCost_eq_zero_of_zero_mem (inst : EncodedLinearCostInstance) (hwf : inst.WellFormed)
    (h0 : (0 : Fin inst.network.edges.length → ℝ) ∈ inst.capSet) :
    inst.optCost = 0 := by
  rw [EncodedLinearCostInstance.optCost_eq]
  refine le_antisymm ?_
    (minLinearCost_nonneg (EncodedLinearCostInstance.costVec_nonneg hwf)
      (fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu)).1))
  have hle := minLinearCost_le (EncodedLinearCostInstance.costVec_nonneg hwf)
    (fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu)).1) h0
  simpa using hle

/-! ### 2. Global `O(log |V|)`-approximate feasible solution to `staticRoutingLP` -/

private theorem exists_edge_dual_multipliers {inst : EncodedLinearCostInstance}
    (hwf : inst.WellFormed)
    (fGlob gGlob : Fin inst.network.commodities.length → Fin inst.network.edges.length → ℝ)
    (uGlob : Fin inst.network.edges.length → ℝ)
    (hload_dom : ∀ e : Fin inst.network.edges.length, ∀ d ∈ inst.demandSet,
      (∑ h : Fin inst.network.commodities.length, d h * (fGlob h e + gGlob h e)) ≤ uGlob e) :
    ∀ e : Fin inst.network.edges.length, ∃ pi : Fin inst.polytope.constraints.length → ℝ,
      (∀ r : Fin inst.polytope.constraints.length, 0 ≤ pi r) ∧
      (∀ h : Fin inst.network.commodities.length, fGlob h e + gGlob h e ≤
        ∑ r : Fin inst.polytope.constraints.length,
          (inst.polytope.constraints[r.1].coeffs.getD h.1 0 : ℝ) * pi r) ∧
      (∀ a : Fin (activeAux inst.polytope inst.network.commodities.length),
        (∑ r : Fin inst.polytope.constraints.length,
          (inst.polytope.constraints[r.1].coeffs.getD
            (inst.network.commodities.length + a.1) 0 : ℝ) * pi r) = 0) ∧
      (∑ r : Fin inst.polytope.constraints.length,
        (inst.polytope.constraints[r.1].bound : ℝ) * pi r) ≤ uGlob e := by
  have hwf' := (EncodedLinearCostInstance.wellFormed_iff inst).mp hwf
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let A := activeAux inst.polytope k
  let M : Matrix (Fin R ⊕ Fin k) (Fin k ⊕ Fin A) ℝ := Matrix.of fun row col =>
    match row, col with
    | .inl r, .inl h => (inst.polytope.constraints[r.1].coeffs.getD h.1 0 : ℝ)
    | .inl r, .inr a => (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ)
    | .inr h', .inl h => if h' = h then -1 else 0
    | .inr _, .inr _ => 0
  let rhsM : (Fin R ⊕ Fin k) → ℝ := fun row =>
    match row with
    | .inl r => (inst.polytope.constraints[r.1].bound : ℝ)
    | .inr _ => 0
  have hM_iff : ∀ (x : (Fin k ⊕ Fin A) → ℝ), M *ᵥ x ≤ rhsM ↔
      (∀ h : Fin k, 0 ≤ x (.inl h)) ∧
      ∀ r : Fin R,
        (∑ h : Fin k, (inst.polytope.constraints[r.1].coeffs.getD h.1 0 : ℝ) * x (.inl h)) +
        (∑ a : Fin A, (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ) * x (.inr a)) ≤
          (inst.polytope.constraints[r.1].bound : ℝ) := by
    intro x
    constructor
    · intro hx
      refine ⟨fun h => ?_, fun r => ?_⟩
      · have h1 := hx (.inr h)
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, M, rhsM, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero] at h1
        have hs : (∑ h' : Fin k, (if h = h' then (-1 : ℝ) else 0) * x (.inl h')) = -x (.inl h) := by
          simp
        rw [hs] at h1; linarith
      · simpa only [mulVec, dotProduct, Fintype.sum_sum_type, M, rhsM, Matrix.of_apply] using
          hx (.inl r)
    · rintro ⟨hx0, hxr⟩ (r | h)
      · simpa only [mulVec, dotProduct, Fintype.sum_sum_type, M, rhsM, Matrix.of_apply] using hxr r
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, M, rhsM, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero]
        have hs : (∑ h' : Fin k, (if h = h' then (-1 : ℝ) else 0) * x (.inl h')) = -x (.inl h) := by
          simp
        rw [hs]; linarith [hx0 h]
  have hA_le : A ≤ inst.polytope.numAux := by
    rw [show A = activeAux inst.polytope k from rfl, activeAux_eq_min]; exact Nat.min_le_left _ _
  have hM_ne : ∃ x : (Fin k ⊕ Fin A) → ℝ, M *ᵥ x ≤ rhsM := by
    obtain ⟨d0, hd0⟩ := hwf'.2.2.2.2.2.1
    obtain ⟨hd0_nn, ψ0, hψ0⟩ :=
      (EncodedPolytope.mem_demandSetAt_iff inst.polytope _ d0).mp
        (EncodedLinearCostInstance.demandSet_eq inst ▸ hd0)
    refine ⟨Sum.elim d0 (fun a : Fin A => ψ0 ⟨a.1, lt_of_lt_of_le a.2 hA_le⟩),
      (hM_iff _).mpr ⟨hd0_nn, fun r => ?_⟩⟩
    have hr := hψ0 _ (List.getElem_mem r.2)
    have htail : (∑ a : Fin inst.polytope.numAux,
        (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ) * ψ0 a) =
        ∑ a : Fin A, (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ) *
          ψ0 ⟨a.1, lt_of_lt_of_le a.2 hA_le⟩ := by
      have h1 := Fin.sum_univ_eq_sum_range
        (fun a => (inst.polytope.constraints[r.1].coeffs.getD (k + a) 0 : ℝ) *
          if h : a < inst.polytope.numAux then ψ0 ⟨a, h⟩ else 0) inst.polytope.numAux
      have h2 := Fin.sum_univ_eq_sum_range
        (fun a => (inst.polytope.constraints[r.1].coeffs.getD (k + a) 0 : ℝ) *
          if h : a < inst.polytope.numAux then ψ0 ⟨a, h⟩ else 0) A
      have h3 : (∑ a ∈ Finset.range inst.polytope.numAux,
          (inst.polytope.constraints[r.1].coeffs.getD (k + a) 0 : ℝ) *
            if h : a < inst.polytope.numAux then ψ0 ⟨a, h⟩ else 0) =
          ∑ a ∈ Finset.range A,
            (inst.polytope.constraints[r.1].coeffs.getD (k + a) 0 : ℝ) *
              if h : a < inst.polytope.numAux then ψ0 ⟨a, h⟩ else 0 := by
        symm
        refine Finset.sum_subset (Finset.range_mono hA_le) fun a ha hnot => ?_
        have ha_lt : a < inst.polytope.numAux := Finset.mem_range.mp ha
        have ha_ge : A ≤ a := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        rw [coeffs_getD_eq_zero_of_ge_activeAux inst.polytope k (List.getElem_mem r.2) ha_ge ha_lt]
        simp
      calc ∑ a : Fin inst.polytope.numAux,
            (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ) * ψ0 a
          = ∑ a : Fin inst.polytope.numAux,
              (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ) *
                if h : a.1 < inst.polytope.numAux then ψ0 ⟨a.1, h⟩ else 0 :=
            Finset.sum_congr rfl fun a _ => by simp [a.2]
        _ = ∑ a ∈ Finset.range A,
              (inst.polytope.constraints[r.1].coeffs.getD (k + a) 0 : ℝ) *
                if h : a < inst.polytope.numAux then ψ0 ⟨a, h⟩ else 0 := h1.trans h3
        _ = ∑ a : Fin A, (inst.polytope.constraints[r.1].coeffs.getD (k + a.1) 0 : ℝ) *
              ψ0 ⟨a.1, lt_of_lt_of_le a.2 hA_le⟩ := by
            rw [← h2]
            exact Finset.sum_congr rfl fun a _ => by simp [lt_of_lt_of_le a.2 hA_le]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← htail]
    exact hr
  intro e
  let objE : (Fin k ⊕ Fin A) → ℝ := Sum.elim (fun h => fGlob h e + gGlob h e) (fun _ => 0)
  have hforall : ∀ x : (Fin k ⊕ Fin A) → ℝ, M *ᵥ x ≤ rhsM → objE ⬝ᵥ x ≤ uGlob e := by
    intro x hx
    obtain ⟨hx0, hxr⟩ := (hM_iff x).mp hx
    have hd_mem : (fun h : Fin k => x (.inl h)) ∈ inst.demandSet := by
      rw [EncodedLinearCostInstance.demandSet_eq, EncodedPolytope.mem_demandSetAt_iff]
      refine ⟨hx0, fun a : Fin inst.polytope.numAux =>
        if h : a.1 < A then x (.inr ⟨a.1, h⟩) else 0, fun c hc => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
      have hsum_eq : (∑ a : Fin inst.polytope.numAux,
          (inst.polytope.constraints[r].coeffs.getD (k + a.1) 0 : ℝ) *
            if h : a.1 < A then x (.inr ⟨a.1, h⟩) else 0) =
          ∑ a : Fin A, (inst.polytope.constraints[r].coeffs.getD (k + a.1) 0 : ℝ) * x (.inr a) := by
        have h1 := Fin.sum_univ_eq_sum_range
          (fun a => (inst.polytope.constraints[r].coeffs.getD (k + a) 0 : ℝ) *
            if h : a < A then x (.inr ⟨a, h⟩) else 0) inst.polytope.numAux
        have h2 := Fin.sum_univ_eq_sum_range
          (fun a => (inst.polytope.constraints[r].coeffs.getD (k + a) 0 : ℝ) *
            if h : a < A then x (.inr ⟨a, h⟩) else 0) A
        have h3 : (∑ a ∈ Finset.range inst.polytope.numAux,
            (inst.polytope.constraints[r].coeffs.getD (k + a) 0 : ℝ) *
              if h : a < A then x (.inr ⟨a, h⟩) else 0) =
            ∑ a ∈ Finset.range A,
              (inst.polytope.constraints[r].coeffs.getD (k + a) 0 : ℝ) *
                if h : a < A then x (.inr ⟨a, h⟩) else 0 := by
          symm
          refine Finset.sum_subset (Finset.range_mono hA_le) fun a _ hnot => ?_
          have ha_ge : ¬a < A := by simpa [Finset.mem_range] using hnot
          simp [ha_ge]
        rw [h1, h3, ← h2]
        exact Finset.sum_congr rfl fun a _ => by simp [a.2]
      rw [hsum_eq]; exact hxr ⟨r, hr⟩
    have hdom := hload_dom e (fun h => x (.inl h)) hd_mem
    have hdot : objE ⬝ᵥ x = ∑ h : Fin k, x (.inl h) * (fGlob h e + gGlob h e) := by
      simp only [dotProduct, Fintype.sum_sum_type, objE, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun h _ => mul_comm _ _
    rw [hdot]; exact hdom
  obtain ⟨y, hy0, hyM, hyb⟩ :=
    Matrix.exists_dual_le_of_forall_le M rhsM objE (uGlob e) hM_ne hforall
  refine ⟨fun r => y (.inl r), fun r => hy0 (.inl r), fun h => ?_, fun a => ?_, ?_⟩
  · have hc := congrFun hyM (.inl h)
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, M, Matrix.of_apply, objE,
      Sum.elim_inl] at hc
    have hμ : (∑ h' : Fin k, y (.inr h') * (if h' = h then (-1 : ℝ) else 0)) = -y (.inr h) := by
      simp
    rw [hμ] at hc
    have hsum_comm : (∑ r : Fin R, y (.inl r) *
        (inst.polytope.constraints[r.1].coeffs.getD h.1 0 : ℝ)) =
        ∑ r : Fin R, (inst.polytope.constraints[r.1].coeffs.getD h.1 0 : ℝ) * y (.inl r) :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hsum_comm] at hc
    have hy_nn : (0 : ℝ) ≤ y (.inr h) := hy0 (.inr h)
    dsimp only [R] at hc
    dsimp only
    linarith
  · have hc := congrFun hyM (.inr a)
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, M, Matrix.of_apply, objE,
      Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero] at hc
    rw [← hc]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · simp only [dotProduct, Fintype.sum_sum_type, rhsM, mul_zero, Finset.sum_const_zero,
      add_zero] at hyb
    exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans_le hyb

private theorem exists_staticRoutingLP_log_feasible {inst : EncodedLinearCostInstance}
    (hwf : inst.WellFormed) :
    ∃ z : Fin (inst.network.edges.length +
      2 * inst.network.commodities.length * inst.network.edges.length +
      inst.network.edges.length * inst.polytope.constraints.length) → ℝ,
      ((LPFeasibility.matrix (staticRoutingLP inst).2.1 (staticRoutingLP inst).1).map
          (Int.cast : ℤ → ℝ) *ᵥ z ≤
        fun i => (LPFeasibility.rhs (staticRoutingLP inst).2.1 i : ℝ)) ∧
      (∑ e : Fin inst.network.edges.length, inst.costVec e * staticU z e) ≤
        144 * Real.log (max 2 inst.network.numVertices) * inst.optCost := by
  classical
  have hwf' := (EncodedLinearCostInstance.wellFormed_iff inst).mp hwf
  have hv := (EncodedNetwork.validEndpoints_iff inst.network).mp hwf'.1
  obtain ⟨uStar, huStar, huStar_opt⟩ := exists_opt_linearCost_vector inst hwf
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let N := inst.network
  let compRel : Setoid (Fin N.numVertices) := {
    r := fun a b => ∃ P : List (Fin m × Bool), OrientedPathConnects N.toNatNetwork a.1 b.1 P
    iseqv := ⟨fun _ => ⟨[], (orientedPathConnects_nil _ _ _).mpr rfl⟩,
      fun ⟨P, hP⟩ => ⟨reverseOrientedPath P, orientedPathConnects_reverse N.toNatNetwork hP⟩,
      fun ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨P ++ Q, orientedPathConnects_append N.toNatNetwork hP hQ⟩⟩
  }
  let Comp := Quotient compRel
  let qComp : Fin N.numVertices → Comp := Quotient.mk compRel
  let fComp : Fintype Comp := Fintype.ofSurjective qComp Quotient.mk_surjective
  let compRoot : Comp → Fin N.numVertices := Function.surjInv Quotient.mk_surjective
  have hcompRoot : ∀ c : Comp, qComp (compRoot c) = c := Function.surjInv_eq Quotient.mk_surjective
  have hinC_iff : ∀ (c : Comp) (v : Fin N.numVertices),
      (∃ P : List (Fin m × Bool), OrientedPathConnects N.toNatNetwork (compRoot c).1 v.1 P) ↔
        qComp v = c := fun c v => by
    constructor
    · intro h
      have : qComp (compRoot c) = qComp v := Quotient.sound h
      rw [hcompRoot c] at this; exact this.symm
    · intro h
      have : qComp (compRoot c) = qComp v := (hcompRoot c).trans h.symm
      exact Quotient.exact this
  let commSrcF (h : Fin k) : Fin N.numVertices :=
    ⟨N.commodities[h.1].1, (hv.2 _ (List.getElem_mem h.2)).1⟩
  let commDstF (h : Fin k) : Fin N.numVertices :=
    ⟨N.commodities[h.1].2, (hv.2 _ (List.getElem_mem h.2)).2⟩
  let edgeSrcF (e : Fin m) : Fin N.numVertices :=
    ⟨N.edges[e.1].1, (hv.1 _ (List.getElem_mem e.2)).1⟩
  have hcomp_ex : ∀ c : Comp,
      ∃ (paths : Fin k → List (Fin m × Bool)) (uC : Fin m → ℝ),
        (∀ e : Fin m, 0 ≤ uC e) ∧
        (∀ h : Fin k, qComp (commSrcF h) = c → qComp (commDstF h) = c →
          OrientedPathConnects N.toNatNetwork
            N.commodities[h.1].1 N.commodities[h.1].2 (paths h)) ∧
        (∀ e : Fin m, qComp (edgeSrcF e) = c →
          ∀ d ∈ inst.demandSet,
            (∑ h : Fin k with qComp (commSrcF h) = c ∧ qComp (commDstF h) = c,
              d h * (pathEdgeCount (paths h) e : ℝ)) ≤ uC e) ∧
        (∑ e : Fin m with qComp (edgeSrcF e) = c, inst.costVec e * uC e) ≤
          144 * Real.log (max 2 N.numVertices) *
            ∑ e : Fin m with qComp (edgeSrcF e) = c, inst.costVec e * uStar e := fun c => by
    obtain ⟨paths, uC, hnn, hconn, hdom, hcost⟩ := component_gupta_routing hwf huStar (compRoot c)
    refine ⟨paths, uC, hnn, ?_, ?_, ?_⟩
    · intro h hs ht
      exact hconn h ((hinC_iff c (commSrcF h)).mpr hs) ((hinC_iff c (commDstF h)).mpr ht)
    · intro e he d hd
      have hdom' := hdom e ((hinC_iff c (edgeSrcF e)).mpr he) d hd
      have hfilt : (Finset.univ.filter fun h : Fin k =>
            qComp (commSrcF h) = c ∧ qComp (commDstF h) = c) =
          (Finset.univ.filter fun h : Fin k =>
            (∃ P, OrientedPathConnects N.toNatNetwork (compRoot c).1 N.commodities[h.1].1 P) ∧
            (∃ P, OrientedPathConnects N.toNatNetwork (compRoot c).1 N.commodities[h.1].2 P)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr (hinC_iff c (commSrcF h)).symm (hinC_iff c (commDstF h)).symm
      rw [hfilt]; exact hdom'
    · have hfiltE : (Finset.univ.filter fun e : Fin m => qComp (edgeSrcF e) = c) =
          (Finset.univ.filter fun e : Fin m =>
            ∃ P, OrientedPathConnects N.toNatNetwork (compRoot c).1 N.edges[e.1].1 P) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hinC_iff c (edgeSrcF e)).symm
      rw [hfiltE]; exact hcost
  let cPaths (c : Comp) : Fin k → List (Fin m × Bool) := (hcomp_ex c).choose
  let cU (c : Comp) : Fin m → ℝ := (hcomp_ex c).choose_spec.choose
  have hcSpec : ∀ c : Comp,
      (∀ e : Fin m, 0 ≤ cU c e) ∧
      (∀ h : Fin k, qComp (commSrcF h) = c → qComp (commDstF h) = c →
        OrientedPathConnects N.toNatNetwork
          N.commodities[h.1].1 N.commodities[h.1].2 (cPaths c h)) ∧
      (∀ e : Fin m, qComp (edgeSrcF e) = c →
        ∀ d ∈ inst.demandSet,
          (∑ h : Fin k with qComp (commSrcF h) = c ∧ qComp (commDstF h) = c,
            d h * (pathEdgeCount (cPaths c h) e : ℝ)) ≤ cU c e) ∧
      (∑ e : Fin m with qComp (edgeSrcF e) = c, inst.costVec e * cU c e) ≤
        144 * Real.log (max 2 N.numVertices) *
          ∑ e : Fin m with qComp (edgeSrcF e) = c, inst.costVec e * uStar e :=
    fun c => (hcomp_ex c).choose_spec.choose_spec
  let edgeComp (e : Fin m) : Comp := qComp (edgeSrcF e)
  let uGlob : Fin m → ℝ := fun e => cU (edgeComp e) e
  let commPath (h : Fin k) : List (Fin m × Bool) :=
    if isCommConnected N N.commodities[h.1].1 N.commodities[h.1].2 then
      cPaths (qComp (commSrcF h)) h
    else []
  let fGlob : Fin k → Fin m → ℝ := fun h e => pathFwd (commPath h) e
  let gGlob : Fin k → Fin m → ℝ := fun h e => pathBwd (commPath h) e
  have hcommPath_conn : ∀ h : Fin k,
      isCommConnected N N.commodities[h.1].1 N.commodities[h.1].2 = true →
      OrientedPathConnects N.toNatNetwork N.commodities[h.1].1 N.commodities[h.1].2
        (commPath h) := by
    intro h hconn
    simp only [commPath, hconn, ↓reduceIte]
    obtain ⟨P, hP⟩ := (isCommConnected_iff_exists_path N _ _).mp hconn
    have hsame : qComp (commSrcF h) = qComp (commDstF h) := Quotient.sound ⟨P, hP⟩
    exact (hcSpec _).2.1 h rfl hsame.symm
  have hedge_in_path_comp : ∀ {a b : Fin N.numVertices} {P : List (Fin m × Bool)},
      OrientedPathConnects N.toNatNetwork a.1 b.1 P →
      ∀ e : Fin m, 0 < pathEdgeCount P e → edgeComp e = qComp a := by
    intro a b P hP e hpos
    have haux : ∀ {a0 : Fin N.numVertices} {Q : List (Fin m × Bool)},
        OrientedPathConnects N.toNatNetwork a0.1 b.1 Q →
        0 < pathEdgeCount Q e → edgeComp e = qComp a0 := by
      intro a0 Q
      induction Q generalizing a0 with
      | nil => intro _ h; simp at h
      | cons eb rest ih =>
          rcases eb with ⟨e', dir⟩
          intro hQ hcnt
          rw [orientedPathConnects_cons] at hQ
          simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst] at hQ
          rw [pathEdgeCount_cons] at hcnt
          by_cases hee : e' = e
          · subst hee
            cases dir
            · have ha : edgeSrcF e' = a0 := Fin.ext hQ.1
              simp [edgeComp, ha]
            · have ha : (⟨N.edges[e'.1].2, (hv.1 _ (List.getElem_mem e'.2)).2⟩ :
                  Fin N.numVertices) = a0 := Fin.ext hQ.1
              have hstep : OrientedPathConnects N.toNatNetwork N.edges[e'.1].1 a0.1
                  [(e', false)] := by
                have h2 : N.edges[e'.1].2 = a0.1 := congrArg Fin.val ha
                simp [orientedPathConnects_cons, h2]
              exact Quotient.sound ⟨[(e', false)], hstep⟩
          · simp only [hee, ↓reduceIte, add_zero] at hcnt
            let a1 : Fin N.numVertices :=
              if dir then ⟨N.edges[e'.1].1, (hv.1 _ (List.getElem_mem e'.2)).1⟩
              else ⟨N.edges[e'.1].2, (hv.1 _ (List.getElem_mem e'.2)).2⟩
            have ha1 : a1.1 = (if dir then N.edges[e'.1].1 else N.edges[e'.1].2) := by
              cases dir <;> rfl
            have hQ' : OrientedPathConnects N.toNatNetwork a1.1 b.1 rest := ha1.symm ▸ hQ.2
            have heq := ih hQ' hcnt
            have hstep : qComp a0 = qComp a1 := by
              refine Quotient.sound ⟨[(e', dir)], ?_⟩
              rw [orientedPathConnects_cons, orientedPathConnects_nil]
              simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
              exact ⟨hQ.1, ha1.symm⟩
            exact heq.trans hstep.symm
    exact haux hP hpos
  have hload_dom : ∀ (e : Fin m), ∀ d ∈ inst.demandSet,
      (∑ h : Fin k, d h * (fGlob h e + gGlob h e)) ≤ uGlob e := by
    intro e d hd
    set c := edgeComp e
    have hsum_eq : (∑ h : Fin k, d h * (fGlob h e + gGlob h e)) =
        ∑ h : Fin k with qComp (commSrcF h) = c ∧ qComp (commDstF h) = c,
          d h * (pathEdgeCount (cPaths c h) e : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [fGlob, gGlob]
      rw [pathFwd_add_pathBwd]
      by_cases hconn : isCommConnected N N.commodities[h.1].1 N.commodities[h.1].2 = true
      · obtain ⟨P, hP⟩ := (isCommConnected_iff_exists_path N _ _).mp hconn
        have hsame : qComp (commSrcF h) = qComp (commDstF h) := Quotient.sound ⟨P, hP⟩
        by_cases hc : qComp (commSrcF h) = c
        · have hc2 : qComp (commDstF h) = c := hsame.symm.trans hc
          simp only [hc, hc2, and_self, ↓reduceIte, commPath, hconn]
        · simp only [hc, false_and, ↓reduceIte]
          have hcnt0 : pathEdgeCount (commPath h) e = 0 := by
            by_contra hne
            have := hedge_in_path_comp (a := commSrcF h) (b := commDstF h)
              (hcommPath_conn h hconn) e (Nat.pos_of_ne_zero hne)
            exact hc this.symm
          simp [hcnt0]
      · have hcf : isCommConnected N N.commodities[h.1].1 N.commodities[h.1].2 = false :=
          Bool.eq_false_iff.mpr hconn
        have hdh0 : d h = 0 := demand_eq_zero_of_not_connected hwf hcf hd
        simp [hdh0]
    rw [hsum_eq]
    exact (hcSpec c).2.2.1 e rfl d hd
  have hpi_ex := exists_edge_dual_multipliers hwf fGlob gGlob uGlob hload_dom
  let piGlob : Fin m → Fin R → ℝ := fun e => (hpi_ex e).choose
  let zGlob : Fin (m + 2 * k * m + m * R) → ℝ := staticPackVec uGlob fGlob gGlob piGlob
  refine ⟨zGlob, (staticRoutingLP_sat_iff inst zGlob).mpr ?_, ?_⟩
  · simp only [zGlob, staticU_packVec, staticF_packVec, staticG_packVec, staticPi_packVec]
    refine ⟨fun e => (hcSpec (edgeComp e)).1 e,
      fun h e => ⟨pathFwd_nonneg _ _, pathBwd_nonneg _ _⟩,
      fun e => (hpi_ex e).choose_spec.1,
      fun h v _ => ?_,
      fun e => (hpi_ex e).choose_spec.2.1,
      fun e => (hpi_ex e).choose_spec.2.2.1,
      fun e => (hpi_ex e).choose_spec.2.2.2⟩
    cases hconn : isCommConnected N N.commodities[h.1].1 N.commodities[h.1].2 with
    | true =>
        simp only [↓reduceIte]
        simpa using pathFlow_conserve N.toNatNetwork (hcommPath_conn h hconn) v
    | false =>
        simp [fGlob, gGlob, commPath, hconn]
  · simp only [zGlob, staticU_packVec]
    have hpart : ∀ F : Fin m → ℝ, (∑ e : Fin m, F e) =
        @Finset.sum Comp ℝ _ (@Finset.univ Comp fComp) fun c =>
          ∑ e : Fin m with edgeComp e = c, F e := fun F => by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by simp
    rw [hpart (fun e => inst.costVec e * uGlob e), ← huStar_opt,
      hpart (fun e => inst.costVec e * uStar e), Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have heq : (∑ e : Fin m with edgeComp e = c, inst.costVec e * uGlob e) =
        ∑ e : Fin m with edgeComp e = c, inst.costVec e * cU c e :=
      Finset.sum_congr rfl fun e he => by
        dsimp only [uGlob]
        rw [show edgeComp e = c from (Finset.mem_filter.mp he).2]
    rw [heq]
    exact (hcSpec c).2.2.2

/-! ### 3. Main unconditional `O(log |V|)` approximation theorem for `linearCostLogApprox` -/

/-- **Unconditional `144 * log (max 2 |V|)` approximation guarantee for `linearCostLogApprox`**:
for every well-formed encoded dynamic linear-cost instance `inst`, `linearCostLogApprox inst`
returns a rational capacity reservation vector `u ∈ inst.capSet` of length `|E|` whose linear
reservation cost is at most `144 * Real.log (max 2 |V|) * inst.optCost`. -/
theorem isLinearCostVectorApprox_linearCostLogApprox :
    IsLinearCostVectorApprox linearCostLogApprox
      (fun inst => 144 * Real.log (max 2 inst.network.numVertices)) := by
  rw [isLinearCostVectorApprox_iff]
  intro inst hwf
  have hwf' := (EncodedLinearCostInstance.wellFormed_iff inst).mp hwf
  let m := inst.network.edges.length
  let nVars := m + 2 * inst.network.commodities.length * m + m * inst.polytope.constraints.length
  let rows := (staticRoutingLP inst).2.1
  let obj := (staticRoutingLP inst).2.2
  have hlp1 : (staticRoutingLP inst).1 = nVars := rfl
  have hD_pos : (0 : ℝ) < (ratDenomProd inst.costs : ℝ) := by
    exact_mod_cast ratDenomProd_pos inst.costs
  have hobj_eq : ∀ z : Fin nVars → ℝ,
      (∑ j : Fin nVars, (obj.getD j.1 0 : ℝ) * z j) =
        (ratDenomProd inst.costs : ℝ) * ∑ e : Fin m, inst.costVec e * staticU z e := by
    intro z
    have hsplit := sum_fin_add_split (a := m)
      (b := 2 * inst.network.commodities.length * m + m * inst.polytope.constraints.length)
      (fun j : Fin (m + (2 * inst.network.commodities.length * m +
        m * inst.polytope.constraints.length)) =>
        (obj.getD j.1 0 : ℝ) * z ⟨j.1, by have := j.2; omega⟩)
    have hre : (∑ j : Fin nVars, (obj.getD j.1 0 : ℝ) * z j) =
        (∑ e : Fin m, (obj.getD e.1 0 : ℝ) * staticU z e) +
        ∑ j : Fin (2 * inst.network.commodities.length * m + m * inst.polytope.constraints.length),
          (obj.getD (m + j.1) 0 : ℝ) * z ⟨m + j.1, by have := j.2; omega⟩ := by
      trans ∑ j : Fin (m + (2 * inst.network.commodities.length * m +
            m * inst.polytope.constraints.length)),
          (obj.getD j.1 0 : ℝ) * z ⟨j.1, by have := j.2; omega⟩
      · exact Fintype.sum_equiv (finCongr (by dsimp [nVars]; omega)) _ _ fun _ => rfl
      · rw [hsplit]
        congr 1
        exact Finset.sum_congr rfl fun e _ => by rw [staticU_apply]
    rw [hre]
    have htail : (∑ j : Fin (2 * inst.network.commodities.length * m +
          m * inst.polytope.constraints.length),
        (obj.getD (m + j.1) 0 : ℝ) * z ⟨m + j.1, by have := j.2; omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hlen : obj.length = m := by
        dsimp only [obj, m]
        rw [staticRoutingLP_obj_eq, clearRatList_length, hwf'.2.2.1]
      rw [List.getD_eq_default _ _ (by omega), Int.cast_zero, zero_mul]
    rw [htail, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he_lt : e.1 < inst.costs.length := hwf'.2.2.1.symm ▸ e.2
    rw [show obj = clearRatList inst.costs from rfl, clearRatList_getD_cast inst.costs he_lt,
      EncodedLinearCostInstance.costVec_eq_getD]
    ring
  obtain ⟨zFeas, hzFeas, hzCost⟩ := exists_staticRoutingLP_log_feasible hwf
  have hzFeas' : (LPFeasibility.matrix rows nVars).map (Int.cast : ℤ → ℝ) *ᵥ zFeas ≤
      fun i => (LPFeasibility.rhs rows i : ℝ) := hzFeas
  have hbdd : BddBelow ((fun z : Fin nVars → ℝ => ∑ j : Fin nVars, (obj.getD j.1 0 : ℝ) * z j) ''
      {z : Fin nVars → ℝ | (LPFeasibility.matrix rows nVars).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
        fun i => (LPFeasibility.rhs rows i : ℝ)}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hobj_eq z]
    have hu_nn := (staticRoutingLP_sat_iff inst z).mp hz |>.1
    exact mul_nonneg hD_pos.le (Finset.sum_nonneg fun e _ =>
      mul_nonneg (EncodedLinearCostInstance.costVec_nonneg hwf e) (hu_nn e))
  obtain ⟨zSol, hzSol, hzLen, hzSatQ, hzOpt⟩ :=
    lpMinimize_spec nVars rows obj ⟨zFeas, hzFeas'⟩ hbdd
  have hres : linearCostLogApprox inst = zSol.take m :=
    linearCostLogApprox_eq_take_of_some hzSol
  rw [hres]
  let zSolR : Fin nVars → ℝ := fun j => (zSol.getD j.1 0 : ℝ)
  have hzSatR : (LPFeasibility.matrix rows nVars).map (Int.cast : ℤ → ℝ) *ᵥ zSolR ≤
      fun i => (LPFeasibility.rhs rows i : ℝ) := fun i => by
    have hi := hzSatQ i
    simp only [mulVec, dotProduct, Matrix.map_apply, zSolR] at hi ⊢
    exact_mod_cast hi
  have huEq : ∀ e : Fin m, ((zSol.take m).getD e.1 0 : ℝ) = staticU zSolR e := fun e => by
    have hm_le : m ≤ zSol.length := by rw [hzLen]; dsimp [nVars]; omega
    rw [staticU_apply]
    dsimp only [zSolR]
    rw [List.getD_eq_getElem (zSol.take m) 0 (by simp [hm_le, e.2]), List.getElem_take,
      List.getD_eq_getElem zSol 0 (by omega)]
  refine ⟨by rw [List.length_take, hzLen]; dsimp [nVars, m]; omega, ?_, ?_⟩
  · have hfun : (fun e : Fin m => ((zSol.take m).getD e.1 0 : ℝ)) = staticU zSolR := funext huEq
    rw [hfun]
    exact staticRoutingLP_sound hwf hzSatR
  · have hsum_eq : (∑ e : Fin m, inst.costVec e * ((zSol.take m).getD e.1 0 : ℝ)) =
        ∑ e : Fin m, inst.costVec e * staticU zSolR e :=
      Finset.sum_congr rfl fun e _ => by rw [huEq e]
    rw [hsum_eq]
    have hopt := hzOpt zFeas hzFeas'
    have hopt' : (∑ j : Fin nVars, (obj.getD j.1 0 : ℝ) * zSolR j) ≤
        ∑ j : Fin nVars, (obj.getD j.1 0 : ℝ) * zFeas j := hopt
    rw [hobj_eq zSolR, hobj_eq zFeas] at hopt'
    exact (le_of_mul_le_mul_left hopt' hD_pos).trans hzCost

/-! ### 4. Private non-vacuity witnesses -/

private example : ∃ inst : EncodedLinearCostInstance,
    inst.WellFormed ∧ inst.optCost = 3 := by
  let N : EncodedNetwork := ⟨2, [(0, 1)], [(0, 1)]⟩
  let P : EncodedPolytope := ⟨1, 0, [⟨[1], 1⟩, ⟨[-1], -1⟩]⟩
  let inst : EncodedLinearCostInstance := ⟨N, [3], P⟩
  have hdemand : inst.demandSet = {fun _ => (1 : ℝ)} := by
    ext d
    rw [EncodedLinearCostInstance.demandSet_eq, EncodedPolytope.mem_demandSetAt_iff]
    dsimp only [inst, N, P]
    simp only [Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hd0, w, h⟩
      have h1 := h ⟨[1], 1⟩ (Or.inl rfl)
      have h2 := h ⟨[-1], -1⟩ (Or.inr rfl)
      simp only [List.length_cons, List.length_nil, zero_add, Fin.sum_univ_zero, add_zero] at h1 h2
      have h1' : (1 : ℝ) * d ⟨0, by simp [inst, N]⟩ ≤ 1 := by
        simpa [Fin.sum_univ_one] using h1
      have h2' : (-1 : ℝ) * d ⟨0, by simp [inst, N]⟩ ≤ -1 := by
        simpa [Fin.sum_univ_one] using h2
      ext i; fin_cases i; linarith
    · rintro rfl
      refine ⟨fun _ => zero_le_one, Fin.elim0, ?_⟩
      rintro c (rfl | rfl) <;> simp
  have hu1 : (fun _ : Fin inst.network.edges.length => (1 : ℝ)) ∈ inst.capSet := by
    rw [EncodedLinearCostInstance.capSet_eq, mem_dynCapSet_iff]
    refine ⟨fun _ => zero_le_one, fun d hd => ?_⟩
    rw [hdemand] at hd; rcases hd with rfl
    rw [isDynRoutable_iff]
    refine ⟨{
      fwd := fun _ _ => 1
      bwd := fun _ _ => 0
      fwd_nonneg := fun _ _ => zero_le_one
      bwd_nonneg := fun _ _ => le_rfl
      conserve := fun h v => by
        dsimp only [inst, N] at h ⊢
        fin_cases h; simp [N]
    }, fun e => by
      dsimp only [inst, N] at e ⊢
      fin_cases e; rw [RoutingFlow.edgeLoad_eq_sum]; simp⟩
  have hwf : inst.WellFormed := by
    rw [EncodedLinearCostInstance.wellFormed_iff, EncodedNetwork.validEndpoints_iff]
    refine ⟨⟨?_, ?_⟩, by decide, by decide, ?_, rfl, ?_, ?_, ⟨_, hu1⟩⟩
    · intro e he
      simp only [inst, N, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl; dsimp only [inst, N]; omega
    · intro h hh
      simp only [inst, N, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl; dsimp only [inst, N]; omega
    · intro q hq
      simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl; norm_num
    · rw [hdemand]; exact Set.singleton_nonempty _
    · rw [hdemand]; exact Bornology.isBounded_singleton
  refine ⟨inst, hwf, le_antisymm ?_ ?_⟩
  · have hle := minLinearCost_le (EncodedLinearCostInstance.costVec_nonneg hwf)
      (fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu)).1) hu1
    rw [EncodedLinearCostInstance.optCost_eq]
    simpa [EncodedLinearCostInstance.costVec_eq_getD, inst, N] using hle
  · rw [EncodedLinearCostInstance.optCost_eq, minLinearCost_eq_sInf]
    have hne := ((EncodedLinearCostInstance.wellFormed_iff inst).mp hwf).2.2.2.2.2.2.2
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hd : (fun _ : Fin 1 => (1 : ℝ)) ∈ inst.demandSet := by rw [hdemand]; rfl
    have hrout := (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu)).2 _ hd
    have hcut := hrout.cut_lower_bound {0}
    have hcut1 : (1 : ℝ) ≤ u 0 := by simpa [inst, N] using hcut
    have hsum : (∑ x : Fin inst.network.edges.length, inst.costVec x * u x) = 3 * u 0 := by
      have hu0 : ∀ f : Fin inst.network.edges.length → ℝ, (∑ x, f x) = f 0 := fun f =>
        Fintype.sum_eq_single 0 fun x hx => by fin_cases x; exact (hx rfl).elim
      rw [hu0, EncodedLinearCostInstance.costVec_eq_getD]
      simp [inst]
    dsimp only
    rw [hsum]
    linarith only [hcut1]

private example : ∃ inst : EncodedLinearCostInstance, ¬inst.WellFormed :=
  ⟨⟨⟨0, [], []⟩, [], ⟨0, 0, []⟩⟩, fun h => by
    rw [EncodedLinearCostInstance.wellFormed_iff] at h; simp at h⟩

end RobustNetwork

end PaperLib
