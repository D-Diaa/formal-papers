module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Species Directed Gas Pipeline Network Mass Balance and Concentration Mixing

Domain-agnostic infrastructure for multi-species directed gas networks with separated pipe
and compressor edge families, node-attached supply and withdrawal gNodes (`GasPipelineNetwork`),
bridged directly to `TauCeti.Combinatorics.Network.Excess`:

1. **Network topology and `TauCeti` bridge (`GasPipelineNetwork`, `edgeFrom`, `edgeTo`,
   `edgeArrow`, `flowAssignment`, `tauCeti_excessAt_flowAssignment`)**: directed network with
   vertex type `V`, pipe edges `E`, compressor edges `C`, gNodes `M`, unified transport edges
   `E ⊕ C`, nodal outgoing/incoming flow and species-weighted flow operators, nodal supply/demand
   aggregators, and exact identification of net nodal outflow with negated `TauCeti.excessAt`.
2. **Multi-species nodal balance and global conservation (`IsNodalNGBalance`, `IsNodalH2Balance`,
   `IsTotalMassBalance`, `IsConcentrationContinuous`, `IsNodeRoleSeparated`)**: adding the two
   species balance equations yields exact total nodal mass conservation; summing over all nodes
   via `TauCeti.sum_excessAt` yields global total mass, hydrogen, and natural gas conservation.
3. **Nodal concentration mixing (`nodal_h2_mixing_formula`, `nodal_ng_mixing_formula`,
   `nodal_concentration_mem_Icc`)**: upstream edge continuity implies exact convex-combination
   mixing at every positive-throughput junction, guaranteeing `[0, 1]` mass-fraction invariance
   across arbitrary looped and multi-inflow networks.
4. **Nontrivial network witnesses**: a 3-node mixed pipe–compressor network and a 4-node merge
   junction mixing two incoming streams of distinct concentrations, plus a non-balance example.

## Main definitions

- `PaperLib.GasNetwork.GasPipelineNetwork`,
  `PaperLib.GasNetwork.GasPipelineNetwork.edgeFrom`,
  `PaperLib.GasNetwork.GasPipelineNetwork.edgeTo`,
  `PaperLib.GasNetwork.GasPipelineNetwork.edgeArrow`,
  `PaperLib.GasNetwork.GasPipelineNetwork.flowAssignment`,
  `PaperLib.GasNetwork.GasPipelineNetwork.IsNodeRoleSeparated`.
- `PaperLib.GasNetwork.GasPipelineNetwork.outgoingFlow`,
  `PaperLib.GasNetwork.GasPipelineNetwork.incomingFlow`,
  `PaperLib.GasNetwork.GasPipelineNetwork.incomingWeightedFlow`,
  `PaperLib.GasNetwork.GasPipelineNetwork.nodalNGSupply`,
  `PaperLib.GasNetwork.GasPipelineNetwork.nodalH2Supply`,
  `PaperLib.GasNetwork.GasPipelineNetwork.nodalDemand`.
- `PaperLib.GasNetwork.IsNodalNGBalance`, `PaperLib.GasNetwork.IsNodalH2Balance`,
  `PaperLib.GasNetwork.IsTotalMassBalance`,
  `PaperLib.GasNetwork.IsConcentrationContinuous`.

## Main results

- `PaperLib.GasNetwork.tauCeti_excessAt_flowAssignment`,
  `PaperLib.GasNetwork.isTotalMassBalance_of_species`,
  `PaperLib.GasNetwork.isTotalMassBalance_iff_excessAt`.
- `PaperLib.GasNetwork.global_total_mass_conservation`,
  `PaperLib.GasNetwork.global_h2_conservation`,
  `PaperLib.GasNetwork.global_ng_conservation`.
- `PaperLib.GasNetwork.nodal_h2_mixing_formula`,
  `PaperLib.GasNetwork.nodal_ng_mixing_formula`,
  `PaperLib.GasNetwork.nodal_concentration_mem_Icc`.
- `PaperLib.GasNetwork.exists_mixed_pipeCompressor_balance`,
  `PaperLib.GasNetwork.exists_merge_junction_mixing`,
  `PaperLib.GasNetwork.exists_not_isTotalMassBalance`.

## References

- D. De Wolf and Y. Smeers, *The Gas Transmission Problem Solved by an Extension of the
  Simplex Algorithm*, Management Science 46(11), 1454–1465, 2000,
  `doi:10.1287/mnsc.46.11.1454.12087`.
- M. S. Bazaraa, J. J. Jarvis, and H. D. Sherali, *Linear Programming and Network Flows*,
  4th ed., Wiley, 2009, `doi:10.1002/9780471703778`.
-/

public section

namespace PaperLib.GasNetwork

open Set

/-! ### 1. Directed Multi-Species Gas Network Structure and `TauCeti` Bridge -/

/-- Directed gas pipeline network with vertices `V`, pipe edges `E`, compressor edges `C`, and
gNodes `M` partitioned by service role (`ngSupplyNodes`, `h2SupplyNodes`, `demandNodes`). -/
@[ext]
structure GasPipelineNetwork (V E C M : Type*) where
  /-- Sending (upstream) physical node of each pipe edge. -/
  pipeFrom : E → V
  /-- Receiving (downstream) physical node of each pipe edge. -/
  pipeTo : E → V
  /-- Sending (suction) physical node of each compressor edge. -/
  compFrom : C → V
  /-- Receiving (discharge) physical node of each compressor edge. -/
  compTo : C → V
  /-- Physical node attached to each gNode. -/
  gNodeBus : M → V
  /-- Set of slack (pressure-reference) physical nodes. -/
  slackNodes : Set V
  /-- Active natural-gas supply gNodes. -/
  ngSupplyNodes : Finset M
  /-- Active hydrogen supply gNodes. -/
  h2SupplyNodes : Finset M
  /-- Active withdrawal (demand) gNodes. -/
  demandNodes : Finset M

namespace GasPipelineNetwork

section Topology

variable {V E C M : Type*} (net : GasPipelineNetwork V E C M)

/-- Unified upstream endpoint map on pipe and compressor transport edges `E ⊕ C`. -/
@[expose]
def edgeFrom : E ⊕ C → V := Sum.elim net.pipeFrom net.compFrom

/-- Unified downstream endpoint map on pipe and compressor transport edges `E ⊕ C`. -/
@[expose]
def edgeTo : E ⊕ C → V := Sum.elim net.pipeTo net.compTo

theorem edgeFrom_def : net.edgeFrom = Sum.elim net.pipeFrom net.compFrom := rfl

theorem edgeTo_def : net.edgeTo = Sum.elim net.pipeTo net.compTo := rfl

@[simp, grind =]
theorem edgeFrom_inl (e : E) : net.edgeFrom (Sum.inl e) = net.pipeFrom e := rfl

@[simp, grind =]
theorem edgeFrom_inr (c : C) : net.edgeFrom (Sum.inr c) = net.compFrom c := rfl

@[simp, grind =]
theorem edgeTo_inl (e : E) : net.edgeTo (Sum.inl e) = net.pipeTo e := rfl

@[simp, grind =]
theorem edgeTo_inr (c : C) : net.edgeTo (Sum.inr c) = net.compTo c := rfl

/-- Arrow family on `V` formed by all directed pipe and compressor edges `E ⊕ C` for
`TauCeti.Assignment` and `TauCeti.excessAt`. -/
abbrev edgeArrow (u v : V) : Type _ :=
  {e : E ⊕ C // net.edgeFrom e = u ∧ net.edgeTo e = v}

/-- `TauCeti.Assignment` induced by a scalar edge vector `ϕ : E ⊕ C → ℝ`. -/
@[expose]
def flowAssignment (ϕ : E ⊕ C → ℝ) : TauCeti.Assignment net.edgeArrow ℝ :=
  fun _ _ e ↦ ϕ e.1

@[simp, grind =]
theorem flowAssignment_apply (ϕ : E ⊕ C → ℝ) {u v : V} (e : net.edgeArrow u v) :
    net.flowAssignment ϕ e = ϕ e.1 := rfl

/-- Node-role separation: no physical node hosts both a supply gNode (NG or H2) and a withdrawal
gNode. Multiple supply gNodes or multiple withdrawal gNodes at the same node remain permitted. -/
@[expose]
def IsNodeRoleSeparated : Prop :=
  ∀ m₁, (m₁ ∈ net.ngSupplyNodes ∨ m₁ ∈ net.h2SupplyNodes) → ∀ m₂ ∈ net.demandNodes,
    net.gNodeBus m₁ ≠ net.gNodeBus m₂

theorem isNodeRoleSeparated_def :
    net.IsNodeRoleSeparated =
      (∀ m₁, (m₁ ∈ net.ngSupplyNodes ∨ m₁ ∈ net.h2SupplyNodes) → ∀ m₂ ∈ net.demandNodes,
        net.gNodeBus m₁ ≠ net.gNodeBus m₂) := rfl

@[grind =]
theorem isNodeRoleSeparated_iff :
    net.IsNodeRoleSeparated ↔
      ∀ m₁, (m₁ ∈ net.ngSupplyNodes ∨ m₁ ∈ net.h2SupplyNodes) → ∀ m₂ ∈ net.demandNodes,
        net.gNodeBus m₁ ≠ net.gNodeBus m₂ := Iff.rfl

end Topology

section NodalOperators

variable {V E C M : Type*} (net : GasPipelineNetwork V E C M) [DecidableEq V]

/-- Total mass flow on transport edges `E ⊕ C` leaving physical node `j`. -/
@[expose]
def outgoingFlow [Fintype E] [Fintype C] (ϕ : E ⊕ C → ℝ) (j : V) : ℝ :=
  ∑ e : E ⊕ C, if net.edgeFrom e = j then ϕ e else 0

/-- Total mass flow on transport edges `E ⊕ C` entering physical node `j`. -/
@[expose]
def incomingFlow [Fintype E] [Fintype C] (ϕ : E ⊕ C → ℝ) (j : V) : ℝ :=
  ∑ e : E ⊕ C, if net.edgeTo e = j then ϕ e else 0

/-- Weight-scaled flow on transport edges `E ⊕ C` entering physical node `j`. -/
@[expose]
def incomingWeightedFlow [Fintype E] [Fintype C] (w ϕ : E ⊕ C → ℝ) (j : V) : ℝ :=
  ∑ e : E ⊕ C, if net.edgeTo e = j then w e * ϕ e else 0

/-- Total natural-gas mass supply attached to physical node `j`. -/
@[expose]
def nodalNGSupply (sNG : M → ℝ) (j : V) : ℝ :=
  ∑ m ∈ net.ngSupplyNodes, if net.gNodeBus m = j then sNG m else 0

/-- Total hydrogen mass supply attached to physical node `j`. -/
@[expose]
def nodalH2Supply (sH2 : M → ℝ) (j : V) : ℝ :=
  ∑ m ∈ net.h2SupplyNodes, if net.gNodeBus m = j then sH2 m else 0

/-- Total blended-gas mass withdrawal attached to physical node `j`. -/
@[expose]
def nodalDemand (d : M → ℝ) (j : V) : ℝ :=
  ∑ m ∈ net.demandNodes, if net.gNodeBus m = j then d m else 0

theorem outgoingFlow_def [Fintype E] [Fintype C] (ϕ : E ⊕ C → ℝ) (j : V) :
    net.outgoingFlow ϕ j = ∑ e : E ⊕ C, if net.edgeFrom e = j then ϕ e else 0 := rfl

theorem incomingFlow_def [Fintype E] [Fintype C] (ϕ : E ⊕ C → ℝ) (j : V) :
    net.incomingFlow ϕ j = ∑ e : E ⊕ C, if net.edgeTo e = j then ϕ e else 0 := rfl

theorem incomingWeightedFlow_def [Fintype E] [Fintype C] (w ϕ : E ⊕ C → ℝ) (j : V) :
    net.incomingWeightedFlow w ϕ j =
      ∑ e : E ⊕ C, if net.edgeTo e = j then w e * ϕ e else 0 := rfl

theorem nodalNGSupply_def (sNG : M → ℝ) (j : V) :
    net.nodalNGSupply sNG j =
      ∑ m ∈ net.ngSupplyNodes, if net.gNodeBus m = j then sNG m else 0 := rfl

theorem nodalH2Supply_def (sH2 : M → ℝ) (j : V) :
    net.nodalH2Supply sH2 j =
      ∑ m ∈ net.h2SupplyNodes, if net.gNodeBus m = j then sH2 m else 0 := rfl

theorem nodalDemand_def (d : M → ℝ) (j : V) :
    net.nodalDemand d j =
      ∑ m ∈ net.demandNodes, if net.gNodeBus m = j then d m else 0 := rfl

/-- Pipe + compressor decomposition of `outgoingFlow` for `Sum.elim ϕP ϕC`. -/
@[simp, grind =]
theorem outgoingFlow_sum_elim [Fintype E] [Fintype C] (ϕP : E → ℝ) (ϕC : C → ℝ) (j : V) :
    net.outgoingFlow (Sum.elim ϕP ϕC) j =
      (∑ e : E, if net.pipeFrom e = j then ϕP e else 0) +
        (∑ c : C, if net.compFrom c = j then ϕC c else 0) := by
  rw [outgoingFlow_def, Fintype.sum_sum_type]
  rfl

/-- Pipe + compressor decomposition of `incomingFlow` for `Sum.elim ϕP ϕC`. -/
@[simp, grind =]
theorem incomingFlow_sum_elim [Fintype E] [Fintype C] (ϕP : E → ℝ) (ϕC : C → ℝ) (j : V) :
    net.incomingFlow (Sum.elim ϕP ϕC) j =
      (∑ e : E, if net.pipeTo e = j then ϕP e else 0) +
        (∑ c : C, if net.compTo c = j then ϕC c else 0) := by
  rw [incomingFlow_def, Fintype.sum_sum_type]
  rfl

/-- Pipe + compressor decomposition of `incomingWeightedFlow`. -/
@[simp, grind =]
theorem incomingWeightedFlow_sum_elim [Fintype E] [Fintype C]
    (wP ϕP : E → ℝ) (wC ϕC : C → ℝ) (j : V) :
    net.incomingWeightedFlow (Sum.elim wP wC) (Sum.elim ϕP ϕC) j =
      (∑ e : E, if net.pipeTo e = j then wP e * ϕP e else 0) +
        (∑ c : C, if net.compTo c = j then wC c * ϕC c else 0) := by
  rw [incomingWeightedFlow_def, Fintype.sum_sum_type]
  rfl

/-- Unit-weight `incomingWeightedFlow` reduces to `incomingFlow`. -/
@[simp, grind =]
theorem incomingWeightedFlow_one [Fintype E] [Fintype C] (ϕ : E ⊕ C → ℝ) (j : V) :
    net.incomingWeightedFlow (fun _ ↦ 1) ϕ j = net.incomingFlow ϕ j := by
  simp [incomingWeightedFlow_def, incomingFlow_def]

/-- Additivity of `incomingWeightedFlow` under adding weights `w₁ + w₂`. -/
theorem incomingWeightedFlow_add_weights [Fintype E] [Fintype C]
    (w₁ w₂ ϕ : E ⊕ C → ℝ) (j : V) :
    net.incomingWeightedFlow (fun e ↦ w₁ e + w₂ e) ϕ j =
      net.incomingWeightedFlow w₁ ϕ j + net.incomingWeightedFlow w₂ ϕ j := by
  simp only [incomingWeightedFlow_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- Nonnegativity of `incomingWeightedFlow` when weights and flows are nonnegative. -/
theorem incomingWeightedFlow_nonneg [Fintype E] [Fintype C] {w ϕ : E ⊕ C → ℝ} {j : V}
    (hw : ∀ e, net.edgeTo e = j → 0 ≤ w e) (hϕ : ∀ e, net.edgeTo e = j → 0 ≤ ϕ e) :
    0 ≤ net.incomingWeightedFlow w ϕ j := by
  rw [incomingWeightedFlow_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (hw e h) (hϕ e h)
  · exact le_rfl

/-- Nonnegativity of `nodalNGSupply` under nonnegative nodal offers. -/
theorem nodalNGSupply_nonneg {sNG : M → ℝ} (hs : ∀ m ∈ net.ngSupplyNodes, 0 ≤ sNG m) (j : V) :
    0 ≤ net.nodalNGSupply sNG j := by
  rw [nodalNGSupply_def]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  split_ifs
  · exact hs m hm
  · exact le_rfl

/-- Nonnegativity of `nodalH2Supply` under nonnegative nodal offers. -/
theorem nodalH2Supply_nonneg {sH2 : M → ℝ} (hs : ∀ m ∈ net.h2SupplyNodes, 0 ≤ sH2 m) (j : V) :
    0 ≤ net.nodalH2Supply sH2 j := by
  rw [nodalH2Supply_def]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  split_ifs
  · exact hs m hm
  · exact le_rfl

/-- Nonnegativity of `nodalDemand` under nonnegative withdrawals. -/
theorem nodalDemand_nonneg {d : M → ℝ} (hd : ∀ m ∈ net.demandNodes, 0 ≤ d m) (j : V) :
    0 ≤ net.nodalDemand d j := by
  rw [nodalDemand_def]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  split_ifs
  · exact hd m hm
  · exact le_rfl

end NodalOperators

end GasPipelineNetwork

/-! ### 2. `TauCeti` Conservation Bridge and Multi-Species Nodal Balance -/

section NetworkConservation

variable {V E C M : Type*} (net : GasPipelineNetwork V E C M)

private lemma sum_edgeArrow_in [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (j : V) :
    (∑ w : V, ∑ e : net.edgeArrow w j, ϕ e.1) = net.incomingFlow ϕ j := by
  let equivIn : (Σ w : V, net.edgeArrow w j) ≃ {e : E ⊕ C // net.edgeTo e = j} :=
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
      invFun := fun q ↦ ⟨net.edgeFrom q.1, ⟨q.1, rfl, q.2⟩⟩
      left_inv := fun ⟨w, ⟨e, hw, hj⟩⟩ ↦ by cases hw; rfl
      right_inv := fun ⟨e, hj⟩ ↦ rfl }
  have h1 : (∑ w : V, ∑ e : net.edgeArrow w j, ϕ e.1) =
      ∑ p : Σ w : V, net.edgeArrow w j, ϕ p.2.1 :=
    (Fintype.sum_sigma (fun p : Σ w : V, net.edgeArrow w j ↦ ϕ p.2.1)).symm
  have h2 : (∑ p : Σ w : V, net.edgeArrow w j, ϕ p.2.1) =
      ∑ q : {e : E ⊕ C // net.edgeTo e = j}, ϕ q.1 :=
    Fintype.sum_equiv equivIn _ (fun q ↦ ϕ q.1) fun ⟨_, _⟩ ↦ rfl
  have h3 : (∑ q : {e : E ⊕ C // net.edgeTo e = j}, ϕ q.1) =
      ∑ e : E ⊕ C, if net.edgeTo e = j then ϕ e else 0 := by
    rw [← Finset.sum_toFinset_eq_subtype (fun e : E ⊕ C ↦ net.edgeTo e = j) ϕ]
    simp [Finset.sum_filter]
  rw [h1, h2, h3, GasPipelineNetwork.incomingFlow_def]

private lemma sum_edgeArrow_out [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (j : V) :
    (∑ w : V, ∑ e : net.edgeArrow j w, ϕ e.1) = net.outgoingFlow ϕ j := by
  let equivOut : (Σ w : V, net.edgeArrow j w) ≃ {e : E ⊕ C // net.edgeFrom e = j} :=
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      invFun := fun q ↦ ⟨net.edgeTo q.1, ⟨q.1, q.2, rfl⟩⟩
      left_inv := fun ⟨w, ⟨e, hj, hw⟩⟩ ↦ by cases hw; rfl
      right_inv := fun ⟨e, hj⟩ ↦ rfl }
  have h1 : (∑ w : V, ∑ e : net.edgeArrow j w, ϕ e.1) =
      ∑ p : Σ w : V, net.edgeArrow j w, ϕ p.2.1 :=
    (Fintype.sum_sigma (fun p : Σ w : V, net.edgeArrow j w ↦ ϕ p.2.1)).symm
  have h2 : (∑ p : Σ w : V, net.edgeArrow j w, ϕ p.2.1) =
      ∑ q : {e : E ⊕ C // net.edgeFrom e = j}, ϕ q.1 :=
    Fintype.sum_equiv equivOut _ (fun q ↦ ϕ q.1) fun ⟨_, _⟩ ↦ rfl
  have h3 : (∑ q : {e : E ⊕ C // net.edgeFrom e = j}, ϕ q.1) =
      ∑ e : E ⊕ C, if net.edgeFrom e = j then ϕ e else 0 := by
    rw [← Finset.sum_toFinset_eq_subtype (fun e : E ⊕ C ↦ net.edgeFrom e = j) ϕ]
    simp [Finset.sum_filter]
  rw [h1, h2, h3, GasPipelineNetwork.outgoingFlow_def]

/-- Exact identification with `TauCeti.excessAt`: the `TauCeti` excess of `net.flowAssignment ϕ` at
vertex `j` equals `net.incomingFlow ϕ j - net.outgoingFlow ϕ j`. -/
theorem tauCeti_excessAt_flowAssignment [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (j : V) :
    TauCeti.excessAt (net.flowAssignment ϕ) j =
      net.incomingFlow ϕ j - net.outgoingFlow ϕ j := by
  rw [TauCeti.excessAt_def]
  simp only [GasPipelineNetwork.flowAssignment_apply]
  rw [sum_edgeArrow_in, sum_edgeArrow_out]

/-- Summing a weighted nodal `Finset M` indicator over all `j : V` yields the global weighted
`Finset M` sum. -/
private lemma sum_nodalGNode_mul [Fintype V] [DecidableEq V]
    (S : Finset M) (bus : M → V) (w : V → ℝ) (f : M → ℝ) :
    (∑ j : V, w j * ∑ m ∈ S, if bus m = j then f m else 0) =
      ∑ m ∈ S, w (bus m) * f m := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm : ∀ j : V, w j * (if bus m = j then f m else 0) =
      if bus m = j then w (bus m) * f m else 0 := fun j ↦ by
    split_ifs with h
    · subst h
      rfl
    · simp
  simp [hterm]

/-- Nodal natural-gas mass balance equation across all transport edges `E ⊕ C` and gNodes `M`. -/
@[expose]
def IsNodalNGBalance [Fintype E] [Fintype C] [DecidableEq V]
    (γNode : V → ℝ) (γEdge ϕ : E ⊕ C → ℝ) (sNG d : M → ℝ) : Prop :=
  ∀ j : V,
    (1 - γNode j) * net.outgoingFlow ϕ j - net.incomingWeightedFlow (fun e ↦ 1 - γEdge e) ϕ j =
      net.nodalNGSupply sNG j - (1 - γNode j) * net.nodalDemand d j

theorem isNodalNGBalance_def [Fintype E] [Fintype C] [DecidableEq V]
    (γNode : V → ℝ) (γEdge ϕ : E ⊕ C → ℝ) (sNG d : M → ℝ) :
    IsNodalNGBalance net γNode γEdge ϕ sNG d =
      (∀ j : V,
        (1 - γNode j) * net.outgoingFlow ϕ j -
            net.incomingWeightedFlow (fun e ↦ 1 - γEdge e) ϕ j =
          net.nodalNGSupply sNG j - (1 - γNode j) * net.nodalDemand d j) := rfl

@[grind =]
theorem isNodalNGBalance_iff [Fintype E] [Fintype C] [DecidableEq V]
    (γNode : V → ℝ) (γEdge ϕ : E ⊕ C → ℝ) (sNG d : M → ℝ) :
    IsNodalNGBalance net γNode γEdge ϕ sNG d ↔
      ∀ j : V,
        (1 - γNode j) * net.outgoingFlow ϕ j -
            net.incomingWeightedFlow (fun e ↦ 1 - γEdge e) ϕ j =
          net.nodalNGSupply sNG j - (1 - γNode j) * net.nodalDemand d j := Iff.rfl

/-- Nodal hydrogen mass balance equation across all transport edges `E ⊕ C` and gNodes `M`. -/
@[expose]
def IsNodalH2Balance [Fintype E] [Fintype C] [DecidableEq V]
    (γNode : V → ℝ) (γEdge ϕ : E ⊕ C → ℝ) (sH2 d : M → ℝ) : Prop :=
  ∀ j : V,
    γNode j * net.outgoingFlow ϕ j - net.incomingWeightedFlow γEdge ϕ j =
      net.nodalH2Supply sH2 j - γNode j * net.nodalDemand d j

theorem isNodalH2Balance_def [Fintype E] [Fintype C] [DecidableEq V]
    (γNode : V → ℝ) (γEdge ϕ : E ⊕ C → ℝ) (sH2 d : M → ℝ) :
    IsNodalH2Balance net γNode γEdge ϕ sH2 d =
      (∀ j : V,
        γNode j * net.outgoingFlow ϕ j - net.incomingWeightedFlow γEdge ϕ j =
          net.nodalH2Supply sH2 j - γNode j * net.nodalDemand d j) := rfl

@[grind =]
theorem isNodalH2Balance_iff [Fintype E] [Fintype C] [DecidableEq V]
    (γNode : V → ℝ) (γEdge ϕ : E ⊕ C → ℝ) (sH2 d : M → ℝ) :
    IsNodalH2Balance net γNode γEdge ϕ sH2 d ↔
      ∀ j : V,
        γNode j * net.outgoingFlow ϕ j - net.incomingWeightedFlow γEdge ϕ j =
          net.nodalH2Supply sH2 j - γNode j * net.nodalDemand d j := Iff.rfl

/-- Total nodal mass balance equation across all transport edges `E ⊕ C`. -/
@[expose]
def IsTotalMassBalance [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (sNG sH2 d : M → ℝ) : Prop :=
  ∀ j : V,
    net.outgoingFlow ϕ j - net.incomingFlow ϕ j =
      net.nodalNGSupply sNG j + net.nodalH2Supply sH2 j - net.nodalDemand d j

theorem isTotalMassBalance_def [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (sNG sH2 d : M → ℝ) :
    IsTotalMassBalance net ϕ sNG sH2 d =
      (∀ j : V,
        net.outgoingFlow ϕ j - net.incomingFlow ϕ j =
          net.nodalNGSupply sNG j + net.nodalH2Supply sH2 j - net.nodalDemand d j) := rfl

@[grind =]
theorem isTotalMassBalance_iff [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (sNG sH2 d : M → ℝ) :
    IsTotalMassBalance net ϕ sNG sH2 d ↔
      ∀ j : V,
        net.outgoingFlow ϕ j - net.incomingFlow ϕ j =
          net.nodalNGSupply sNG j + net.nodalH2Supply sH2 j - net.nodalDemand d j := Iff.rfl

/-- Node-to-edge concentration continuity `γEdge e = γNode (net.edgeFrom e)` on all pipes and
compressors `E ⊕ C`. -/
@[expose]
def IsConcentrationContinuous (γNode : V → ℝ) (γEdge : E ⊕ C → ℝ) : Prop :=
  ∀ e : E ⊕ C, γEdge e = γNode (net.edgeFrom e)

theorem isConcentrationContinuous_def (γNode : V → ℝ) (γEdge : E ⊕ C → ℝ) :
    IsConcentrationContinuous net γNode γEdge =
      (∀ e : E ⊕ C, γEdge e = γNode (net.edgeFrom e)) := rfl

@[grind =]
theorem isConcentrationContinuous_iff (γNode : V → ℝ) (γEdge : E ⊕ C → ℝ) :
    IsConcentrationContinuous net γNode γEdge ↔
      ∀ e : E ⊕ C, γEdge e = γNode (net.edgeFrom e) := Iff.rfl

/-- Adding the natural-gas and hydrogen nodal mass balances implies `IsTotalMassBalance`. -/
theorem isTotalMassBalance_of_species [Fintype E] [Fintype C] [DecidableEq V]
    {γNode : V → ℝ} {γEdge ϕ : E ⊕ C → ℝ} {sNG sH2 d : M → ℝ}
    (hNG : IsNodalNGBalance net γNode γEdge ϕ sNG d)
    (hH2 : IsNodalH2Balance net γNode γEdge ϕ sH2 d) :
    IsTotalMassBalance net ϕ sNG sH2 d := by
  intro j
  have hsum := congrArg₂ (· + ·) (hNG j) (hH2 j)
  have hin :
      net.incomingWeightedFlow (fun e ↦ 1 - γEdge e) ϕ j + net.incomingWeightedFlow γEdge ϕ j =
        net.incomingFlow ϕ j := by
    rw [← net.incomingWeightedFlow_add_weights]
    have h1 : (fun e : E ⊕ C ↦ (1 - γEdge e) + γEdge e) = fun _ ↦ (1 : ℝ) := by
      ext e
      ring
    rw [h1, net.incomingWeightedFlow_one]
  linarith

/-- Total nodal mass balance expressed directly via `TauCeti.excessAt`. -/
theorem isTotalMassBalance_iff_excessAt [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
    (ϕ : E ⊕ C → ℝ) (sNG sH2 d : M → ℝ) :
    IsTotalMassBalance net ϕ sNG sH2 d ↔
      ∀ j : V,
        -TauCeti.excessAt (net.flowAssignment ϕ) j =
          net.nodalNGSupply sNG j + net.nodalH2Supply sH2 j - net.nodalDemand d j := by
  refine forall_congr' fun j ↦ ?_
  rw [tauCeti_excessAt_flowAssignment, neg_sub]

/-- Global total mass conservation via `TauCeti.sum_excessAt`: total natural-gas supply plus
total hydrogen supply equals total withdrawal demand. -/
theorem global_total_mass_conservation [Finite V] [Fintype E] [Fintype C] [DecidableEq V]
    {ϕ : E ⊕ C → ℝ} {sNG sH2 d : M → ℝ}
    (hbal : IsTotalMassBalance net ϕ sNG sH2 d) :
    (∑ m ∈ net.ngSupplyNodes, sNG m) + (∑ m ∈ net.h2SupplyNodes, sH2 m) =
      ∑ m ∈ net.demandNodes, d m := by
  have : Fintype V := Fintype.ofFinite V
  have hEx := (isTotalMassBalance_iff_excessAt net ϕ sNG sH2 d).mp hbal
  have hzero : (∑ j : V, -TauCeti.excessAt (net.flowAssignment ϕ) j) = 0 := by
    rw [Finset.sum_neg_distrib, TauCeti.sum_excessAt, neg_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hEx j] at hzero
  have hsNG : (∑ j : V, net.nodalNGSupply sNG j) = ∑ m ∈ net.ngSupplyNodes, sNG m := by
    simpa [GasPipelineNetwork.nodalNGSupply_def] using
      sum_nodalGNode_mul net.ngSupplyNodes net.gNodeBus (fun _ ↦ (1 : ℝ)) sNG
  have hsH2 : (∑ j : V, net.nodalH2Supply sH2 j) = ∑ m ∈ net.h2SupplyNodes, sH2 m := by
    simpa [GasPipelineNetwork.nodalH2Supply_def] using
      sum_nodalGNode_mul net.h2SupplyNodes net.gNodeBus (fun _ ↦ (1 : ℝ)) sH2
  have hd : (∑ j : V, net.nodalDemand d j) = ∑ m ∈ net.demandNodes, d m := by
    simpa [GasPipelineNetwork.nodalDemand_def] using
      sum_nodalGNode_mul net.demandNodes net.gNodeBus (fun _ ↦ (1 : ℝ)) d
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hzero
  rw [hsNG, hsH2, hd] at hzero
  linarith

/-- Global species conservation helper: for any weighted supply gNode set `S` and nodal
balance of the form `w j * out - in(wEdge) = S_j - w j * d_j`, continuity implies global
equality. -/
private lemma global_species_conservation_aux [Finite V] [Fintype E] [Fintype C] [DecidableEq V]
    (S : Finset M) (w : V → ℝ) (wEdge ϕ : E ⊕ C → ℝ) (s d : M → ℝ)
    (hbal : ∀ j : V,
      w j * net.outgoingFlow ϕ j - net.incomingWeightedFlow wEdge ϕ j =
        (∑ m ∈ S, if net.gNodeBus m = j then s m else 0) - w j * net.nodalDemand d j)
    (hcont : ∀ e : E ⊕ C, wEdge e = w (net.edgeFrom e)) :
    (∑ m ∈ S, s m) = ∑ m ∈ net.demandNodes, w (net.gNodeBus m) * d m := by
  have : Fintype V := Fintype.ofFinite V
  have hout : (∑ j : V, w j * net.outgoingFlow ϕ j) = ∑ e : E ⊕ C, wEdge e * ϕ e := by
    simp only [GasPipelineNetwork.outgoingFlow_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hcont_e : wEdge e = w (net.edgeFrom e) := hcont e
    have hterm : ∀ j : V, w j * (if net.edgeFrom e = j then ϕ e else 0) =
        if net.edgeFrom e = j then wEdge e * ϕ e else 0 := fun j ↦ by
      split_ifs with h
      · subst h
        rw [hcont_e]
      · simp
    simp [hterm]
  have hin : (∑ j : V, net.incomingWeightedFlow wEdge ϕ j) = ∑ e : E ⊕ C, wEdge e * ϕ e := by
    simp only [GasPipelineNetwork.incomingWeightedFlow_def]
    rw [Finset.sum_comm]
    simp
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset V)) ↦ hbal j
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hout, hin, sub_self] at hsum
  have hs : (∑ j : V, ∑ m ∈ S, if net.gNodeBus m = j then s m else 0) = ∑ m ∈ S, s m := by
    simpa using sum_nodalGNode_mul S net.gNodeBus (fun _ ↦ (1 : ℝ)) s
  have hd :
      (∑ j : V, w j * net.nodalDemand d j) =
        ∑ m ∈ net.demandNodes, w (net.gNodeBus m) * d m := by
    simpa [GasPipelineNetwork.nodalDemand_def] using
      sum_nodalGNode_mul net.demandNodes net.gNodeBus w d
  rw [hs, hd] at hsum
  linarith

/-- Global hydrogen conservation: under nodal H2 balance and node-to-edge concentration continuity,
total hydrogen supply equals total delivered hydrogen `∑ m ∈ demandNodes, γNode (gNodeBus m) * d m`.
-/
theorem global_h2_conservation [Finite V] [Fintype E] [Fintype C] [DecidableEq V]
    {γNode : V → ℝ} {γEdge ϕ : E ⊕ C → ℝ} {sH2 d : M → ℝ}
    (hH2 : IsNodalH2Balance net γNode γEdge ϕ sH2 d)
    (hcont : IsConcentrationContinuous net γNode γEdge) :
    (∑ m ∈ net.h2SupplyNodes, sH2 m) =
      ∑ m ∈ net.demandNodes, γNode (net.gNodeBus m) * d m :=
  global_species_conservation_aux net net.h2SupplyNodes γNode γEdge ϕ sH2 d
    (fun j ↦ by simpa [GasPipelineNetwork.nodalH2Supply_def] using hH2 j) hcont

/-- Global natural-gas conservation: under nodal NG balance and concentration continuity, total
natural-gas supply equals total delivered natural gas across demand gNodes. -/
theorem global_ng_conservation [Finite V] [Fintype E] [Fintype C] [DecidableEq V]
    {γNode : V → ℝ} {γEdge ϕ : E ⊕ C → ℝ} {sNG d : M → ℝ}
    (hNG : IsNodalNGBalance net γNode γEdge ϕ sNG d)
    (hcont : IsConcentrationContinuous net γNode γEdge) :
    (∑ m ∈ net.ngSupplyNodes, sNG m) =
      ∑ m ∈ net.demandNodes, (1 - γNode (net.gNodeBus m)) * d m :=
  global_species_conservation_aux net net.ngSupplyNodes (fun j ↦ 1 - γNode j)
    (fun e ↦ 1 - γEdge e) ϕ sNG d
    (fun j ↦ by simpa [GasPipelineNetwork.nodalNGSupply_def] using hNG j)
    (fun e ↦ by rw [hcont e])

/-! ### 3. Nodal Mixing Convex-Combination Law and `[0, 1]` Invariance -/

/-- Exact nodal hydrogen mixing identity at junction `j` under concentration continuity. -/
theorem nodal_h2_mixing_formula [Fintype E] [Fintype C] [DecidableEq V]
    {γNode : V → ℝ} {γEdge ϕ : E ⊕ C → ℝ} {sH2 d : M → ℝ}
    (hH2 : IsNodalH2Balance net γNode γEdge ϕ sH2 d)
    (hcont : IsConcentrationContinuous net γNode γEdge) (j : V) :
    γNode j * (net.outgoingFlow ϕ j + net.nodalDemand d j) =
      net.incomingWeightedFlow (fun e ↦ γNode (net.edgeFrom e)) ϕ j + net.nodalH2Supply sH2 j := by
  have hbal := hH2 j
  have heq : net.incomingWeightedFlow γEdge ϕ j =
      net.incomingWeightedFlow (fun e ↦ γNode (net.edgeFrom e)) ϕ j := by
    simp only [GasPipelineNetwork.incomingWeightedFlow_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [hcont e]
    · rfl
  rw [heq] at hbal
  linarith

/-- Exact nodal natural-gas mixing identity at junction `j` under concentration continuity. -/
theorem nodal_ng_mixing_formula [Fintype E] [Fintype C] [DecidableEq V]
    {γNode : V → ℝ} {γEdge ϕ : E ⊕ C → ℝ} {sNG d : M → ℝ}
    (hNG : IsNodalNGBalance net γNode γEdge ϕ sNG d)
    (hcont : IsConcentrationContinuous net γNode γEdge) (j : V) :
    (1 - γNode j) * (net.outgoingFlow ϕ j + net.nodalDemand d j) =
      net.incomingWeightedFlow (fun e ↦ 1 - γNode (net.edgeFrom e)) ϕ j +
        net.nodalNGSupply sNG j := by
  have hbal := hNG j
  have heq : net.incomingWeightedFlow (fun e ↦ 1 - γEdge e) ϕ j =
      net.incomingWeightedFlow (fun e ↦ 1 - γNode (net.edgeFrom e)) ϕ j := by
    simp only [GasPipelineNetwork.incomingWeightedFlow_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [hcont e]
    · rfl
  rw [heq] at hbal
  linarith

/-- Convex-combination `[0, 1]` invariance at positive-throughput junctions: if inflows, supplies,
and demands are nonnegative, upstream incoming concentrations lie in `[0, 1]`, and total outflow
plus demand at `j` is strictly positive, then `γNode j ∈ Icc 0 1`. -/
theorem nodal_concentration_mem_Icc [Fintype E] [Fintype C] [DecidableEq V]
    {γNode : V → ℝ} {γEdge ϕ : E ⊕ C → ℝ} {sNG sH2 d : M → ℝ}
    (hNG : IsNodalNGBalance net γNode γEdge ϕ sNG d)
    (hH2 : IsNodalH2Balance net γNode γEdge ϕ sH2 d)
    (hcont : IsConcentrationContinuous net γNode γEdge)
    (hsNG : ∀ m ∈ net.ngSupplyNodes, 0 ≤ sNG m)
    (hsH2 : ∀ m ∈ net.h2SupplyNodes, 0 ≤ sH2 m)
    {j : V}
    (hϕin : ∀ e : E ⊕ C, net.edgeTo e = j → 0 ≤ ϕ e)
    (hγin : ∀ e : E ⊕ C, net.edgeTo e = j → γNode (net.edgeFrom e) ∈ Icc 0 1)
    (hthr : 0 < net.outgoingFlow ϕ j + net.nodalDemand d j) :
    γNode j ∈ Icc 0 1 := by
  have hH2_mix := nodal_h2_mixing_formula net hH2 hcont j
  have hNG_mix := nodal_ng_mixing_formula net hNG hcont j
  have hH2_nonneg :
      0 ≤ net.incomingWeightedFlow (fun e ↦ γNode (net.edgeFrom e)) ϕ j +
        net.nodalH2Supply sH2 j :=
    add_nonneg
      (net.incomingWeightedFlow_nonneg (fun e he ↦ (hγin e he).1) hϕin)
      (net.nodalH2Supply_nonneg hsH2 j)
  have hNG_nonneg :
      0 ≤ net.incomingWeightedFlow (fun e ↦ 1 - γNode (net.edgeFrom e)) ϕ j +
        net.nodalNGSupply sNG j :=
    add_nonneg
      (net.incomingWeightedFlow_nonneg (fun e he ↦ sub_nonneg.mpr (hγin e he).2) hϕin)
      (net.nodalNGSupply_nonneg hsNG j)
  have hγ0 : 0 ≤ γNode j := by
    have hmul : 0 ≤ γNode j * (net.outgoingFlow ϕ j + net.nodalDemand d j) := by linarith
    exact nonneg_of_mul_nonneg_left hmul hthr
  have hγ1 : 0 ≤ 1 - γNode j := by
    have hmul : 0 ≤ (1 - γNode j) * (net.outgoingFlow ϕ j + net.nodalDemand d j) := by linarith
    exact nonneg_of_mul_nonneg_left hmul hthr
  exact ⟨hγ0, sub_nonneg.mp hγ1⟩

end NetworkConservation

/-! ### 4. Nontrivial Multi-Species Network Witnesses -/

section Witnesses

/-- Concrete 3-node pipe + compressor network witness (`J0 --C--> J1 --P--> J2`) with mixed
NG (`3/4`) and H2 (`1/4`) supply at `J0` and withdrawal (`1`) at `J2`, satisfying node-role
separation, both species balances, continuity, and interior mixing `γ = 1/4`. -/
theorem exists_mixed_pipeCompressor_balance :
    ∃ (net : GasPipelineNetwork (Fin 3) Unit Unit (Fin 3))
      (γNode : Fin 3 → ℝ) (γEdge ϕ : Unit ⊕ Unit → ℝ) (sNG sH2 d : Fin 3 → ℝ),
      net.IsNodeRoleSeparated ∧
      IsNodalNGBalance net γNode γEdge ϕ sNG d ∧
      IsNodalH2Balance net γNode γEdge ϕ sH2 d ∧
      IsConcentrationContinuous net γNode γEdge ∧
      IsTotalMassBalance net ϕ sNG sH2 d := by
  let net : GasPipelineNetwork (Fin 3) Unit Unit (Fin 3) :=
    { pipeFrom := fun _ ↦ 1
      pipeTo := fun _ ↦ 2
      compFrom := fun _ ↦ 0
      compTo := fun _ ↦ 1
      gNodeBus := id
      slackNodes := {0}
      ngSupplyNodes := {0}
      h2SupplyNodes := {0}
      demandNodes := {2} }
  let γNode : Fin 3 → ℝ := fun _ ↦ 1 / 4
  let γEdge : Unit ⊕ Unit → ℝ := fun _ ↦ 1 / 4
  let ϕ : Unit ⊕ Unit → ℝ := fun _ ↦ 1
  let sNG : Fin 3 → ℝ := ![3 / 4, 0, 0]
  let sH2 : Fin 3 → ℝ := ![1 / 4, 0, 0]
  let d : Fin 3 → ℝ := ![0, 0, 1]
  have hsep : net.IsNodeRoleSeparated := by
    intro m₁ hm₁ m₂ hm₂ hEq
    rcases hm₁ with hm₁ | hm₁
    · simp only [net, Finset.mem_singleton] at hm₁ hm₂
      subst hm₁ hm₂
      simp [net] at hEq
    · simp only [net, Finset.mem_singleton] at hm₁ hm₂
      subst hm₁ hm₂
      simp [net] at hEq
  have hNG : IsNodalNGBalance net γNode γEdge ϕ sNG d := by
    intro j
    have hϕ : ϕ = Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (1 : ℝ)) := by
      ext (e | c) <;> rfl
    have hγ : (fun e : Unit ⊕ Unit ↦ 1 - γEdge e) =
        Sum.elim (fun _ : Unit ↦ 1 - (1 / 4 : ℝ)) (fun _ : Unit ↦ 1 - (1 / 4 : ℝ)) := by
      ext (e | c) <;> rfl
    rw [hϕ, hγ, net.outgoingFlow_sum_elim, net.incomingWeightedFlow_sum_elim]
    fin_cases j <;>
      simp [net, γNode, sNG, d, GasPipelineNetwork.nodalNGSupply_def,
        GasPipelineNetwork.nodalDemand_def]
    ring
  have hH2 : IsNodalH2Balance net γNode γEdge ϕ sH2 d := by
    intro j
    have hϕ : ϕ = Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (1 : ℝ)) := by
      ext (e | c) <;> rfl
    have hγ : γEdge = Sum.elim (fun _ : Unit ↦ (1 / 4 : ℝ)) (fun _ : Unit ↦ (1 / 4 : ℝ)) := by
      ext (e | c) <;> rfl
    rw [hϕ, hγ, net.outgoingFlow_sum_elim, net.incomingWeightedFlow_sum_elim]
    fin_cases j <;>
      simp [net, γNode, sH2, d, GasPipelineNetwork.nodalH2Supply_def,
        GasPipelineNetwork.nodalDemand_def]
  have hcont : IsConcentrationContinuous net γNode γEdge := fun e ↦ rfl
  exact ⟨net, γNode, γEdge, ϕ, sNG, sH2, d, hsep, hNG, hH2, hcont,
    isTotalMassBalance_of_species net hNG hH2⟩

/-- Concrete 4-node merge-junction witness (`J0 -> J2` at `γ₀ = 0`, `J1 -> J2` at `γ₁ = 1/2`,
`J2 -> J3`), producing mixed concentration `γ₂ = 1/3` at junction `2`. -/
theorem exists_merge_junction_mixing :
    ∃ (net : GasPipelineNetwork (Fin 4) (Fin 3) Empty (Fin 3))
      (γNode : Fin 4 → ℝ) (γEdge ϕ : Fin 3 ⊕ Empty → ℝ) (sNG sH2 d : Fin 3 → ℝ),
      IsNodalNGBalance net γNode γEdge ϕ sNG d ∧
      IsNodalH2Balance net γNode γEdge ϕ sH2 d ∧
      IsConcentrationContinuous net γNode γEdge ∧
      γNode 0 < γNode 2 ∧ γNode 2 < γNode 1 := by
  let net : GasPipelineNetwork (Fin 4) (Fin 3) Empty (Fin 3) :=
    { pipeFrom := ![0, 1, 2]
      pipeTo := ![2, 2, 3]
      compFrom := Empty.elim
      compTo := Empty.elim
      gNodeBus := ![0, 1, 3]
      slackNodes := {0}
      ngSupplyNodes := {0, 1}
      h2SupplyNodes := {1}
      demandNodes := {2} }
  let γNode : Fin 4 → ℝ := ![0, 1 / 2, 1 / 3, 1 / 3]
  let γEdge : Fin 3 ⊕ Empty → ℝ := Sum.elim ![0, 1 / 2, 1 / 3] Empty.elim
  let ϕ : Fin 3 ⊕ Empty → ℝ := Sum.elim ![1, 2, 3] Empty.elim
  let sNG : Fin 3 → ℝ := ![1, 1, 0]
  let sH2 : Fin 3 → ℝ := ![0, 1, 0]
  let d : Fin 3 → ℝ := ![0, 0, 3]
  have hNG : IsNodalNGBalance net γNode γEdge ϕ sNG d := by
    intro j
    fin_cases j <;>
      simp [net, γNode, γEdge, ϕ, sNG, d, GasPipelineNetwork.outgoingFlow_def,
        GasPipelineNetwork.incomingWeightedFlow_def, GasPipelineNetwork.nodalNGSupply_def,
        GasPipelineNetwork.nodalDemand_def, Fintype.sum_sum_type, Fin.sum_univ_three] <;> ring
  have hH2 : IsNodalH2Balance net γNode γEdge ϕ sH2 d := by
    intro j
    fin_cases j <;>
      simp [net, γNode, γEdge, ϕ, sH2, d, GasPipelineNetwork.outgoingFlow_def,
        GasPipelineNetwork.incomingWeightedFlow_def, GasPipelineNetwork.nodalH2Supply_def,
        GasPipelineNetwork.nodalDemand_def, Fintype.sum_sum_type, Fin.sum_univ_three]
  have hcont : IsConcentrationContinuous net γNode γEdge := by
    rintro (e | c)
    · fin_cases e <;> rfl
    · exact c.elim
  refine ⟨net, γNode, γEdge, ϕ, sNG, sH2, d, hNG, hH2, hcont, ?_, ?_⟩ <;>
    · simp only [γNode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num

/-- Negative non-tautology witness: uncompensated demand violates `IsTotalMassBalance`. -/
theorem exists_not_isTotalMassBalance :
    ∃ (net : GasPipelineNetwork (Fin 2) Unit Empty (Fin 2))
      (ϕ : Unit ⊕ Empty → ℝ) (sNG sH2 d : Fin 2 → ℝ),
      ¬ IsTotalMassBalance net ϕ sNG sH2 d := by
  let net : GasPipelineNetwork (Fin 2) Unit Empty (Fin 2) :=
    { pipeFrom := fun _ ↦ 0
      pipeTo := fun _ ↦ 1
      compFrom := Empty.elim
      compTo := Empty.elim
      gNodeBus := id
      slackNodes := {0}
      ngSupplyNodes := {0}
      h2SupplyNodes := ∅
      demandNodes := {1} }
  refine ⟨net, fun _ ↦ 0, ![1, 0], ![0, 0], ![0, 2], fun h ↦ ?_⟩
  have h1 := h 1
  simp [net, GasPipelineNetwork.outgoingFlow_def, GasPipelineNetwork.incomingFlow_def,
    GasPipelineNetwork.nodalNGSupply_def, GasPipelineNetwork.nodalH2Supply_def,
    GasPipelineNetwork.nodalDemand_def] at h1

end Witnesses

end PaperLib.GasNetwork
