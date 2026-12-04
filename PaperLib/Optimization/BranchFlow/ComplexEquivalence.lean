module

public import PaperLib.Optimization.BranchFlow.ComplexRelaxation

/-!
# Coupled Complex BIM and BFM Relaxations and Exact Feasibility Equivalences

Full coupled network relaxation predicates, forward and backward BIM ↔ BFM feasibility maps, and
the dispatch-preserving bijection on $\Pi$-section AC power networks:

1. **Coupled network relaxation predicates**:
   `Optimization.piNodalNetPower`, `Optimization.IsComplexBIMFeasible`,
   `Optimization.IsComplexBIMImprovedFeasible`, `Optimization.IsComplexBFMFeasible`, and
   `Optimization.IsComplexBFMImprovedFeasible`.
2. **BIM ↔ BFM feasibility maps and exact equivalence**:
   forward BIM-to-BFM maps (`Optimization.isComplexBFMFeasible_of_bim`,
   `Optimization.isComplexBFMImprovedFeasible_of_bimImproved`), backward BFM-to-BIM
   reconstruction on consistently oriented multigraphs
   (`Optimization.isComplexBIMImprovedFeasible_of_bfmImproved`), and dispatch-preserving bijection
   (`Optimization.complexBIMImprovedEquivBFMImproved`).

## Main declarations

- `Optimization.piNodalNetPower`, `Optimization.IsComplexBIMFeasible`,
  `Optimization.IsComplexBIMImprovedFeasible`, `Optimization.IsComplexBFMFeasible`,
  `Optimization.IsComplexBFMImprovedFeasible`.
- `Optimization.isComplexBFMFeasible_of_bim`,
  `Optimization.isComplexBFMImprovedFeasible_of_bimImproved`,
  `Optimization.isComplexBIMImprovedFeasible_of_bfmImproved`,
  `Optimization.complexBIMImprovedEquivBFMImproved`.
-/

namespace Optimization

section CoupledNetworkEquivalence
variable {V E : Type*}

/-- Net complex outgoing branch-plus-shunt power at bus `i` in a $\Pi$-section network. -/
@[expose] public def piNodalNetPower [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (yShBus : V → ℂ) (wDiag : V → ℝ) (sTotFrom sTotTo : E → ℂ) (i : V) : ℂ :=
  (∑ e : E, ((if fromNode e = i then sTotFrom e else 0) +
    (if toNode e = i then sTotTo e else 0))) + star (yShBus i) * (wDiag i : ℂ)

public theorem piNodalNetPower_def [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (yShBus : V → ℂ) (wDiag : V → ℝ) (sTotFrom sTotTo : E → ℂ) :
    piNodalNetPower fromNode toNode yShBus wDiag sTotFrom sTotTo = fun i ↦
      (∑ e : E, ((if fromNode e = i then sTotFrom e else 0) +
        (if toNode e = i then sTotTo e else 0))) + star (yShBus i) * (wDiag i : ℂ) := rfl

@[simp, grind =] public theorem piNodalNetPower_apply [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (yShBus : V → ℂ) (wDiag : V → ℝ)
    (sTotFrom sTotTo : E → ℂ) (i : V) :
    piNodalNetPower fromNode toNode yShBus wDiag sTotFrom sTotTo i =
      (∑ e : E, ((if fromNode e = i then sTotFrom e else 0) +
        (if toNode e = i then sTotTo e else 0))) + star (yShBus i) * (wDiag i : ℂ) := rfl

/-- Full coupled complex bus-injection model (BIM) second-order cone relaxation feasibility
predicate with nodal complex power balance, generator PQ box bounds, voltage box bounds,
branch thermal and total-current limits, and branch angle sector bounds. -/
@[expose] public def IsComplexBIMFeasible [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (y yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (W : V → V → ℂ) (pGen qGen : V → ℝ) : Prop :=
  (∀ i j : V, W j i = star (W i j)) ∧ IsPiBranchBIMRelaxed fromNode toNode W ∧
    (∀ i : V, 0 ≤ uMin i ∧ uMin i ≤ uMax i ∧
      uMin i ^ 2 ≤ (W i i).re ∧ (W i i).re ≤ uMax i ^ 2) ∧
    (∀ i : V, pMin i ≤ pGen i ∧ pGen i ≤ pMax i ∧ qMin i ≤ qGen i ∧ qGen i ≤ qMax i) ∧
    (∀ i : V, piNodalNetPower fromNode toNode yShBus (fun v ↦ (W v v).re)
      (bimTotalPowerFrom y yShFrom tap fromNode toNode W)
      (bimTotalPowerTo y yShTo tap fromNode toNode W) i = ⟨pGen i - pLoad i, qGen i - qLoad i⟩) ∧
    (∀ e : E, 0 ≤ sMax e ∧ ‖bimTotalPowerFrom y yShFrom tap fromNode toNode W e‖ ≤ sMax e ∧
      ‖bimTotalPowerTo y yShTo tap fromNode toNode W e‖ ≤ sMax e) ∧
    IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo
      (liftedTotalCurrentExprFrom yShFrom tap (fun v ↦ (W v v).re)
        (bimSeriesPowerFrom y tap fromNode toNode W)
        (bimToBfmSeriesCurrent y tap fromNode toNode W) fromNode)
      (liftedTotalCurrentExprTo yShTo (fun v ↦ (W v v).re)
        (bimSeriesPowerTo y tap fromNode toNode W)
        (bimToBfmSeriesCurrent y tap fromNode toNode W) toNode) ∧
    IsPiBranchAngleBounded thetaMin thetaMax (fun e ↦ W (fromNode e) (toNode e))

public theorem isComplexBIMFeasible_def [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (y yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (W : V → V → ℂ) (pGen qGen : V → ℝ) :
    IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
        pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen =
      ((∀ i j : V, W j i = star (W i j)) ∧ IsPiBranchBIMRelaxed fromNode toNode W ∧
        (∀ i : V, 0 ≤ uMin i ∧ uMin i ≤ uMax i ∧
          uMin i ^ 2 ≤ (W i i).re ∧ (W i i).re ≤ uMax i ^ 2) ∧
        (∀ i : V, pMin i ≤ pGen i ∧ pGen i ≤ pMax i ∧ qMin i ≤ qGen i ∧ qGen i ≤ qMax i) ∧
        (∀ i : V, piNodalNetPower fromNode toNode yShBus (fun v ↦ (W v v).re)
          (bimTotalPowerFrom y yShFrom tap fromNode toNode W)
          (bimTotalPowerTo y yShTo tap fromNode toNode W) i =
          ⟨pGen i - pLoad i, qGen i - qLoad i⟩) ∧
        (∀ e : E, 0 ≤ sMax e ∧ ‖bimTotalPowerFrom y yShFrom tap fromNode toNode W e‖ ≤ sMax e ∧
          ‖bimTotalPowerTo y yShTo tap fromNode toNode W e‖ ≤ sMax e) ∧
        IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo
          (liftedTotalCurrentExprFrom yShFrom tap (fun v ↦ (W v v).re)
            (bimSeriesPowerFrom y tap fromNode toNode W)
            (bimToBfmSeriesCurrent y tap fromNode toNode W) fromNode)
          (liftedTotalCurrentExprTo yShTo (fun v ↦ (W v v).re)
            (bimSeriesPowerTo y tap fromNode toNode W)
            (bimToBfmSeriesCurrent y tap fromNode toNode W) toNode) ∧
        IsPiBranchAngleBounded thetaMin thetaMax (fun e ↦ W (fromNode e) (toNode e))) := rfl

public theorem isComplexBIMFeasible_iff [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (y yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (W : V → V → ℂ) (pGen qGen : V → ℝ) :
    IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
        pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen ↔
      (∀ i j : V, W j i = star (W i j)) ∧ IsPiBranchBIMRelaxed fromNode toNode W ∧
        (∀ i : V, 0 ≤ uMin i ∧ uMin i ≤ uMax i ∧
          uMin i ^ 2 ≤ (W i i).re ∧ (W i i).re ≤ uMax i ^ 2) ∧
        (∀ i : V, pMin i ≤ pGen i ∧ pGen i ≤ pMax i ∧ qMin i ≤ qGen i ∧ qGen i ≤ qMax i) ∧
        (∀ i : V, piNodalNetPower fromNode toNode yShBus (fun v ↦ (W v v).re)
          (bimTotalPowerFrom y yShFrom tap fromNode toNode W)
          (bimTotalPowerTo y yShTo tap fromNode toNode W) i =
          ⟨pGen i - pLoad i, qGen i - qLoad i⟩) ∧
        (∀ e : E, 0 ≤ sMax e ∧ ‖bimTotalPowerFrom y yShFrom tap fromNode toNode W e‖ ≤ sMax e ∧
          ‖bimTotalPowerTo y yShTo tap fromNode toNode W e‖ ≤ sMax e) ∧
        IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo
          (liftedTotalCurrentExprFrom yShFrom tap (fun v ↦ (W v v).re)
            (bimSeriesPowerFrom y tap fromNode toNode W)
            (bimToBfmSeriesCurrent y tap fromNode toNode W) fromNode)
          (liftedTotalCurrentExprTo yShTo (fun v ↦ (W v v).re)
            (bimSeriesPowerTo y tap fromNode toNode W)
            (bimToBfmSeriesCurrent y tap fromNode toNode W) toNode) ∧
        IsPiBranchAngleBounded thetaMin thetaMax (fun e ↦ W (fromNode e) (toNode e)) := .rfl

/-- Improved complex BIM relaxation feasibility predicate adding 4D Lifted Nonlinear Cuts
(`IsLiftedNonlinearCut4D`) and graph-supported sparsity (`IsPiGraphSupported`). -/
@[expose] public def IsComplexBIMImprovedFeasible [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (y yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (W : V → V → ℂ) (pGen qGen : V → ℝ) : Prop :=
  IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
      pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen ∧
    (∀ e : E, IsLiftedNonlinearCut4D (uMin (fromNode e)) (uMax (fromNode e))
      (uMin (toNode e)) (uMax (toNode e)) (thetaMin e) (thetaMax e)
      (W (fromNode e) (fromNode e)).re (W (toNode e) (toNode e)).re
      (W (fromNode e) (toNode e))) ∧
    IsPiGraphSupported fromNode toNode W

public theorem isComplexBIMImprovedFeasible_def [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (y yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (W : V → V → ℂ) (pGen qGen : V → ℝ) :
    IsComplexBIMImprovedFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax
        qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen =
      (IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
          pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen ∧
        (∀ e : E, IsLiftedNonlinearCut4D (uMin (fromNode e)) (uMax (fromNode e))
          (uMin (toNode e)) (uMax (toNode e)) (thetaMin e) (thetaMax e)
          (W (fromNode e) (fromNode e)).re (W (toNode e) (toNode e)).re
          (W (fromNode e) (toNode e))) ∧
        IsPiGraphSupported fromNode toNode W) := rfl

public theorem isComplexBIMImprovedFeasible_iff [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (y yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (W : V → V → ℂ) (pGen qGen : V → ℝ) :
    IsComplexBIMImprovedFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax
        qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen ↔
      IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
          pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen ∧
        (∀ e : E, IsLiftedNonlinearCut4D (uMin (fromNode e)) (uMax (fromNode e))
          (uMin (toNode e)) (uMax (toNode e)) (thetaMin e) (thetaMax e)
          (W (fromNode e) (fromNode e)).re (W (toNode e) (toNode e)).re
          (W (fromNode e) (toNode e))) ∧
        IsPiGraphSupported fromNode toNode W := .rfl

/-- Full coupled linked total-current complex branch-flow model (BFM) relaxation feasibility
predicate. -/
@[expose] public def IsComplexBFMFeasible [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (z yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (wDiag : V → ℝ)
    (sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ) (lSeries lTotFrom lTotTo : E → ℝ)
    (pGen qGen : V → ℝ) : Prop :=
  IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries ∧
    (∀ i : V, 0 ≤ uMin i ∧ uMin i ≤ uMax i ∧ uMin i ^ 2 ≤ wDiag i ∧ wDiag i ≤ uMax i ^ 2) ∧
    (∀ i : V, pMin i ≤ pGen i ∧ pGen i ≤ pMax i ∧ qMin i ≤ qGen i ∧ qGen i ≤ qMax i) ∧
    (∀ i : V, piNodalNetPower fromNode toNode yShBus wDiag sTotFrom sTotTo i =
      ⟨pGen i - pLoad i, qGen i - qLoad i⟩) ∧
    (∀ e : E,
      sTotFrom e = sSeriesFrom e +
        star (yShFrom e) * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) ∧
      sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ) ∧
      sTotTo e = sSeriesTo e + star (yShTo e) * (wDiag (toNode e) : ℂ) ∧
      wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
        2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e ∧
      lTotFrom e = liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ∧
      lTotTo e = liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e) ∧
    (∀ e : E, 0 ≤ sMax e ∧ ‖sTotFrom e‖ ≤ sMax e ∧ ‖sTotTo e‖ ≤ sMax e) ∧
    IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo lTotFrom lTotTo ∧
    IsPiBranchAngleBounded thetaMin thetaMax (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom)

public theorem isComplexBFMFeasible_def [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (z yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (wDiag : V → ℝ)
    (sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ) (lSeries lTotFrom lTotTo : E → ℝ)
    (pGen qGen : V → ℝ) :
    IsComplexBFMFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
        pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo sTotFrom
        sTotTo lSeries lTotFrom lTotTo pGen qGen =
      (IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries ∧
        (∀ i : V, 0 ≤ uMin i ∧ uMin i ≤ uMax i ∧
          uMin i ^ 2 ≤ wDiag i ∧ wDiag i ≤ uMax i ^ 2) ∧
        (∀ i : V, pMin i ≤ pGen i ∧ pGen i ≤ pMax i ∧ qMin i ≤ qGen i ∧ qGen i ≤ qMax i) ∧
        (∀ i : V, piNodalNetPower fromNode toNode yShBus wDiag sTotFrom sTotTo i =
          ⟨pGen i - pLoad i, qGen i - qLoad i⟩) ∧
        (∀ e : E,
          sTotFrom e = sSeriesFrom e +
            star (yShFrom e) * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) ∧
          sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ) ∧
          sTotTo e = sSeriesTo e + star (yShTo e) * (wDiag (toNode e) : ℂ) ∧
          wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
            2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e ∧
          lTotFrom e =
            liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ∧
          lTotTo e = liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e) ∧
        (∀ e : E, 0 ≤ sMax e ∧ ‖sTotFrom e‖ ≤ sMax e ∧ ‖sTotTo e‖ ≤ sMax e) ∧
        IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo lTotFrom lTotTo ∧
        IsPiBranchAngleBounded thetaMin thetaMax
          (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom)) := rfl

public theorem isComplexBFMFeasible_iff [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (z yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (wDiag : V → ℝ)
    (sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ) (lSeries lTotFrom lTotTo : E → ℝ)
    (pGen qGen : V → ℝ) :
    IsComplexBFMFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
        pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo sTotFrom
        sTotTo lSeries lTotFrom lTotTo pGen qGen ↔
      IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries ∧
        (∀ i : V, 0 ≤ uMin i ∧ uMin i ≤ uMax i ∧
          uMin i ^ 2 ≤ wDiag i ∧ wDiag i ≤ uMax i ^ 2) ∧
        (∀ i : V, pMin i ≤ pGen i ∧ pGen i ≤ pMax i ∧ qMin i ≤ qGen i ∧ qGen i ≤ qMax i) ∧
        (∀ i : V, piNodalNetPower fromNode toNode yShBus wDiag sTotFrom sTotTo i =
          ⟨pGen i - pLoad i, qGen i - qLoad i⟩) ∧
        (∀ e : E,
          sTotFrom e = sSeriesFrom e +
            star (yShFrom e) * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) ∧
          sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ) ∧
          sTotTo e = sSeriesTo e + star (yShTo e) * (wDiag (toNode e) : ℂ) ∧
          wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
            2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e ∧
          lTotFrom e =
            liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ∧
          lTotTo e = liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e) ∧
        (∀ e : E, 0 ≤ sMax e ∧ ‖sTotFrom e‖ ≤ sMax e ∧ ‖sTotTo e‖ ≤ sMax e) ∧
        IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo lTotFrom lTotTo ∧
        IsPiBranchAngleBounded thetaMin thetaMax
          (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom) := .rfl

/-- Improved complex BFM relaxation feasibility predicate adding 4D Lifted Nonlinear Cuts
(`IsLiftedNonlinearCut4D`) and parallel-branch consistency (`IsPiParallelConsistent`). -/
@[expose] public def IsComplexBFMImprovedFeasible [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (z yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (wDiag : V → ℝ)
    (sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ) (lSeries lTotFrom lTotTo : E → ℝ)
    (pGen qGen : V → ℝ) : Prop :=
  IsComplexBFMFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
      pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo sTotFrom
      sTotTo lSeries lTotFrom lTotTo pGen qGen ∧
    (∀ e : E, IsLiftedNonlinearCut4D (uMin (fromNode e)) (uMax (fromNode e))
      (uMin (toNode e)) (uMax (toNode e)) (thetaMin e) (thetaMax e)
      (wDiag (fromNode e)) (wDiag (toNode e))
      (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e)) ∧
    IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom

public theorem isComplexBFMImprovedFeasible_def [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (z yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (wDiag : V → ℝ)
    (sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ) (lSeries lTotFrom lTotTo : E → ℝ)
    (pGen qGen : V → ℝ) :
    IsComplexBFMImprovedFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax
        qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo
        sTotFrom sTotTo lSeries lTotFrom lTotTo pGen qGen =
      (IsComplexBFMFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
          pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo sTotFrom
          sTotTo lSeries lTotFrom lTotTo pGen qGen ∧
        (∀ e : E, IsLiftedNonlinearCut4D (uMin (fromNode e)) (uMax (fromNode e))
          (uMin (toNode e)) (uMax (toNode e)) (thetaMin e) (thetaMax e)
          (wDiag (fromNode e)) (wDiag (toNode e))
          (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e)) ∧
        IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom) := rfl

public theorem isComplexBFMImprovedFeasible_iff [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (z yShFrom yShTo tap : E → ℂ) (yShBus : V → ℂ)
    (uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ)
    (sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ) (wDiag : V → ℝ)
    (sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ) (lSeries lTotFrom lTotTo : E → ℝ)
    (pGen qGen : V → ℝ) :
    IsComplexBFMImprovedFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax
        qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo
        sTotFrom sTotTo lSeries lTotFrom lTotTo pGen qGen ↔
      IsComplexBFMFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
          pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo sTotFrom
          sTotTo lSeries lTotFrom lTotTo pGen qGen ∧
        (∀ e : E, IsLiftedNonlinearCut4D (uMin (fromNode e)) (uMax (fromNode e))
          (uMin (toNode e)) (uMax (toNode e)) (thetaMin e) (thetaMax e)
          (wDiag (fromNode e)) (wDiag (toNode e))
          (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e)) ∧
        IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom := .rfl

/-- **BIM-to-BFM feasibility map**: every `IsComplexBIMFeasible` solution maps via
`bimToBfmSeriesCurrent` and BIM lifted branch powers to an `IsComplexBFMFeasible` solution
satisfying `IsPiParallelConsistent` with identical terminal/series powers, diagonal voltages,
and generator dispatches. -/
public theorem isComplexBFMFeasible_of_bim [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {y z yShFrom yShTo tap : E → ℂ} {yShBus : V → ℂ}
    {uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ}
    {sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ} {W : V → V → ℂ} {pGen qGen : V → ℝ}
    (htap : ∀ e : E, tap e ≠ 0) (hyz : ∀ e : E, y e * z e = 1)
    (hbim : IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax
      qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen) :
    let wDiag : V → ℝ := fun i ↦ (W i i).re
    let sSeriesFrom : E → ℂ := bimSeriesPowerFrom y tap fromNode toNode W
    let sSeriesTo : E → ℂ := bimSeriesPowerTo y tap fromNode toNode W
    let sTotFrom : E → ℂ := bimTotalPowerFrom y yShFrom tap fromNode toNode W
    let sTotTo : E → ℂ := bimTotalPowerTo y yShTo tap fromNode toNode W
    let lSeries : E → ℝ := bimToBfmSeriesCurrent y tap fromNode toNode W
    let lTotFrom : E → ℝ :=
      liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode
    let lTotTo : E → ℝ := liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode
    IsComplexBFMFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax qMin qMax
        pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo sTotFrom
        sTotTo lSeries lTotFrom lTotTo pGen qGen ∧
      IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom := by
  rw [isComplexBIMFeasible_iff] at hbim
  rcases hbim with ⟨hHerm, hrel, hvBox, hgenBox, hbal, hsMax, hlMax, hang⟩
  have hbfmRel : IsPiBranchBFMRelaxed fromNode tap (fun i ↦ (W i i).re)
      (bimSeriesPowerFrom y tap fromNode toNode W)
      (bimToBfmSeriesCurrent y tap fromNode toNode W) :=
    ⟨((isPiBranchBIMRelaxed_iff _ _ _).mp hrel).1, fun e ↦
      isPiBranchBFMRelaxed_of_bim_branch (htap e)
        (((isPiBranchBIMRelaxed_iff _ _ _).mp hrel).1 _)
        (((isPiBranchBIMRelaxed_iff _ _ _).mp hrel).1 _)
        (hHerm _ _) (((isPiBranchBIMRelaxed_iff _ _ _).mp hrel).2 e)⟩
  have hcross : ∀ e : E,
      bfmToBimCrossProduct z tap fromNode (fun i ↦ (W i i).re)
        (bimSeriesPowerFrom y tap fromNode toNode W) e = W (fromNode e) (toNode e) :=
    fun e ↦ bfmToBimCrossProduct_bimSeriesPowerFrom (htap e) (hyz e)
  have hangBfm : IsPiBranchAngleBounded thetaMin thetaMax
      (bfmToBimCrossProduct z tap fromNode (fun i ↦ (W i i).re)
        (bimSeriesPowerFrom y tap fromNode toNode W)) := by
    rw [isPiBranchAngleBounded_iff] at hang ⊢; intro e; rw [hcross e]; exact hang e
  have hpar : IsPiParallelConsistent z tap fromNode toNode (fun i ↦ (W i i).re)
      (bimSeriesPowerFrom y tap fromNode toNode W) := by
    rw [isPiParallelConsistent_iff]; intro e₁ e₂ hfrom hto; rw [hcross e₁, hcross e₂, hfrom, hto]
  exact ⟨⟨hbfmRel, hvBox, hgenBox, hbal, fun e ↦
    ⟨rfl, bimSeriesPowerTo_eq_neg_add_mul (hyz e) (hHerm _ _),
      rfl, bim_ohm_voltage_eq (hyz e) (hHerm _ _), rfl, rfl⟩,
    hsMax, hlMax, hangBfm⟩, hpar⟩

/-- **Improved BIM-to-BFM feasibility map**: every `IsComplexBIMImprovedFeasible` solution maps
to an `IsComplexBFMImprovedFeasible` solution. -/
public theorem isComplexBFMImprovedFeasible_of_bimImproved [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {y z yShFrom yShTo tap : E → ℂ} {yShBus : V → ℂ}
    {uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ}
    {sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ} {W : V → V → ℂ} {pGen qGen : V → ℝ}
    (htap : ∀ e : E, tap e ≠ 0) (hyz : ∀ e : E, y e * z e = 1)
    (hbim : IsComplexBIMImprovedFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax
      pMin pMax qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen) :
    let wDiag : V → ℝ := fun i ↦ (W i i).re
    let sSeriesFrom : E → ℂ := bimSeriesPowerFrom y tap fromNode toNode W
    let sSeriesTo : E → ℂ := bimSeriesPowerTo y tap fromNode toNode W
    let sTotFrom : E → ℂ := bimTotalPowerFrom y yShFrom tap fromNode toNode W
    let sTotTo : E → ℂ := bimTotalPowerTo y yShTo tap fromNode toNode W
    let lSeries : E → ℝ := bimToBfmSeriesCurrent y tap fromNode toNode W
    let lTotFrom : E → ℝ :=
      liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode
    let lTotTo : E → ℝ := liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode
    IsComplexBFMImprovedFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax
      qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom sSeriesTo
      sTotFrom sTotTo lSeries lTotFrom lTotTo pGen qGen := by
  rw [isComplexBIMImprovedFeasible_iff] at hbim
  rcases hbim with ⟨hfeas, hlnc, _⟩
  rcases isComplexBFMFeasible_of_bim htap hyz hfeas with ⟨hbfm, hpar⟩
  refine ⟨hbfm, fun e ↦ ?_, hpar⟩
  rw [bfmToBimCrossProduct_bimSeriesPowerFrom (htap e) (hyz e)]; exact hlnc e

private lemma bfmToBimMatrix_forward [Fintype E] [DecidableEq V]
    {z tap : E → ℂ} {fromNode toNode : E → V} {wDiag : V → ℝ} {sSeriesFrom : E → ℂ}
    (hOrient : ∀ e₁ e₂ : E, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂))
    (hPar : IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom) (e : E) :
    bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom (fromNode e) (toNode e) =
      bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e := by
  have hne : fromNode e ≠ toNode e := fun heq ↦ hOrient e e ⟨heq, heq.symm⟩
  rw [bfmToBimMatrix_apply]
  split_ifs with h1 h2
  · exact absurd h1 hne
  · exact hPar h2.choose e h2.choose_spec.1 h2.choose_spec.2
  · exact absurd ⟨e, rfl, rfl⟩ h2
  · exact absurd ⟨e, rfl, rfl⟩ h2

private lemma bfmToBimMatrix_reverse [Fintype E] [DecidableEq V]
    {z tap : E → ℂ} {fromNode toNode : E → V} {wDiag : V → ℝ} {sSeriesFrom : E → ℂ}
    (hOrient : ∀ e₁ e₂ : E, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂))
    (hPar : IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom) (e : E) :
    bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom (toNode e) (fromNode e) =
      star (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e) := by
  have hne : toNode e ≠ fromNode e := fun heq ↦ hOrient e e ⟨heq.symm, heq⟩
  rw [bfmToBimMatrix_apply]
  split_ifs with h1 h2 h3
  · exact absurd h1 hne
  · exact absurd h2.choose_spec (hOrient h2.choose e)
  · rw [hPar h3.choose e h3.choose_spec.2 h3.choose_spec.1]
  · exact absurd ⟨e, rfl, rfl⟩ h3

private lemma bfmToBimMatrix_supported [Fintype E] [DecidableEq V]
    (z tap : E → ℂ) (fromNode toNode : E → V) (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) :
    IsPiGraphSupported fromNode toNode
      (bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom) := by
  intro i j hij hfwd hrev
  rw [bfmToBimMatrix_apply]
  split_ifs with h1 h2 h3
  · exact absurd h1 hij
  · exact absurd h2.choose_spec (hfwd h2.choose)
  · exact absurd h3.choose_spec (hrev h3.choose)
  · rfl

private lemma bfmToBimMatrix_hermitian [Fintype E] [DecidableEq V]
    {z tap : E → ℂ} {fromNode toNode : E → V} {wDiag : V → ℝ} {sSeriesFrom : E → ℂ}
    (hOrient : ∀ e₁ e₂ : E, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂))
    (hPar : IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom) (i j : V) :
    bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom j i =
      star (bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom i j) := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hfwd : ∃ e : E, fromNode e = i ∧ toNode e = j
    · obtain ⟨e, rfl, rfl⟩ := hfwd
      rw [bfmToBimMatrix_forward hOrient hPar e, bfmToBimMatrix_reverse hOrient hPar e]
    · by_cases hrev : ∃ e : E, toNode e = i ∧ fromNode e = j
      · obtain ⟨e, rfl, rfl⟩ := hrev
        rw [bfmToBimMatrix_reverse hOrient hPar e, bfmToBimMatrix_forward hOrient hPar e, star_star]
      · rw [bfmToBimMatrix_supported z tap fromNode toNode wDiag sSeriesFrom j i (Ne.symm hij)
            (fun e ⟨h1, h2⟩ ↦ hrev ⟨e, h2, h1⟩) (fun e ⟨h1, h2⟩ ↦ hfwd ⟨e, h2, h1⟩),
          bfmToBimMatrix_supported z tap fromNode toNode wDiag sSeriesFrom i j hij
            (fun e h ↦ hfwd ⟨e, h⟩) (fun e h ↦ hrev ⟨e, h⟩), star_zero]

private lemma bfmToBimMatrix_components [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {y z yShFrom yShTo tap : E → ℂ}
    {wDiag : V → ℝ} {sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ}
    {lSeries lTotFrom lTotTo : E → ℝ}
    (hOrient : ∀ e₁ e₂ : E, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂))
    (htap : ∀ e : E, tap e ≠ 0) (hyz : ∀ e : E, y e * z e = 1)
    (hpar : IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom)
    (hbranch : ∀ e : E,
      sTotFrom e = sSeriesFrom e +
        star (yShFrom e) * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) ∧
      sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ) ∧
      sTotTo e = sSeriesTo e + star (yShTo e) * (wDiag (toNode e) : ℂ) ∧
      wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
        2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e ∧
      lTotFrom e = liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ∧
      lTotTo e = liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e) :
    let W := bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom
    (∀ i j : V, W j i = star (W i j)) ∧
      (∀ e : E, W (fromNode e) (toNode e) =
        bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e) ∧
      (fun v ↦ (W v v).re) = wDiag ∧
      bimSeriesPowerFrom y tap fromNode toNode W = sSeriesFrom ∧
      bimToBfmSeriesCurrent y tap fromNode toNode W = lSeries ∧
      bimSeriesPowerTo y tap fromNode toNode W = sSeriesTo ∧
      bimTotalPowerFrom y yShFrom tap fromNode toNode W = sTotFrom ∧
      bimTotalPowerTo y yShTo tap fromNode toNode W = sTotTo ∧
      liftedTotalCurrentExprFrom yShFrom tap (fun v ↦ (W v v).re)
        (bimSeriesPowerFrom y tap fromNode toNode W)
        (bimToBfmSeriesCurrent y tap fromNode toNode W) fromNode = lTotFrom ∧
      liftedTotalCurrentExprTo yShTo (fun v ↦ (W v v).re)
        (bimSeriesPowerTo y tap fromNode toNode W)
        (bimToBfmSeriesCurrent y tap fromNode toNode W) toNode = lTotTo := by
  set W := bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom
  have hdiag : ∀ v : V, W v v = (wDiag v : ℂ) :=
    fun v ↦ bfmToBimMatrix_diag z tap fromNode toNode wDiag sSeriesFrom v
  have hHerm : ∀ i j : V, W j i = star (W i j) := bfmToBimMatrix_hermitian hOrient hpar
  have hfwd : ∀ e : E, W (fromNode e) (toNode e) =
      bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e :=
    bfmToBimMatrix_forward hOrient hpar
  have hw : (fun v ↦ (W v v).re) = wDiag := by ext v; rw [hdiag, Complex.ofReal_re]
  have hsSerFrom : bimSeriesPowerFrom y tap fromNode toNode W = sSeriesFrom := by
    ext e
    exact bimSeriesPowerFrom_bfmToBimCrossProduct (htap e) (hyz e)
      (by rw [hdiag, Complex.ofReal_re]) (hfwd e)
  have hlSer : bimToBfmSeriesCurrent y tap fromNode toNode W = lSeries := by
    ext e; have hohm := (hbranch e).2.2.2.1
    rw [bimToBfmSeriesCurrent_eq_of_hermitian (hHerm _ _), hdiag, hdiag,
      Complex.ofReal_re, Complex.ofReal_re, hfwd e]
    have hdiv : bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e / tap e =
        ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) -
          star (z e) * sSeriesFrom e := by
      rw [bfmToBimCrossProduct_apply, Complex.ofReal_div, sub_div,
        mul_div_cancel_left₀ _ (htap e), mul_comm (star (z e)) (tap e), mul_assoc,
        mul_div_cancel_left₀ _ (htap e)]
    rw [hdiv, Complex.sub_re, Complex.ofReal_re, hohm]
    have hyz_nsq : Complex.normSq (y e) * Complex.normSq (z e) = 1 := by
      rw [← Complex.normSq_mul, hyz e, Complex.normSq_one]
    have halg : wDiag (fromNode e) / Complex.normSq (tap e) -
        2 * (wDiag (fromNode e) / Complex.normSq (tap e) - (star (z e) * sSeriesFrom e).re) +
        (wDiag (fromNode e) / Complex.normSq (tap e) - 2 * (star (z e) * sSeriesFrom e).re +
          Complex.normSq (z e) * lSeries e) = Complex.normSq (z e) * lSeries e := by ring
    rw [halg, ← mul_assoc, hyz_nsq, one_mul]
  have hsSerTo : bimSeriesPowerTo y tap fromNode toNode W = sSeriesTo := by
    ext e; rw [bimSeriesPowerTo_eq_neg_add_mul (hyz e) (hHerm _ _), hsSerFrom, hlSer]
    exact (hbranch e).2.1.symm
  have hsTotFrom : bimTotalPowerFrom y yShFrom tap fromNode toNode W = sTotFrom := by
    ext e; rw [bimTotalPowerFrom_apply, hsSerFrom, hdiag, Complex.ofReal_re]
    exact (hbranch e).1.symm
  have hsTotTo : bimTotalPowerTo y yShTo tap fromNode toNode W = sTotTo := by
    ext e; rw [bimTotalPowerTo_apply, hsSerTo, hdiag, Complex.ofReal_re]
    exact (hbranch e).2.2.1.symm
  have hlTotFrom :
      liftedTotalCurrentExprFrom yShFrom tap (fun v ↦ (W v v).re)
        (bimSeriesPowerFrom y tap fromNode toNode W)
        (bimToBfmSeriesCurrent y tap fromNode toNode W) fromNode = lTotFrom := by
    rw [hw, hsSerFrom, hlSer]; ext e; exact (hbranch e).2.2.2.2.1.symm
  have hlTotTo :
      liftedTotalCurrentExprTo yShTo (fun v ↦ (W v v).re)
        (bimSeriesPowerTo y tap fromNode toNode W)
        (bimToBfmSeriesCurrent y tap fromNode toNode W) toNode = lTotTo := by
    rw [hw, hsSerTo, hlSer]; ext e; exact (hbranch e).2.2.2.2.2.symm
  exact ⟨hHerm, hfwd, hw, hsSerFrom, hlSer, hsSerTo, hsTotFrom, hsTotTo, hlTotFrom, hlTotTo⟩

/-- **BFM-to-BIM feasibility map**: on any consistently oriented multigraph
(`∀ e₁ e₂, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂)`), `bfmToBimCrossProduct`
(via `bfmToBimMatrix`) maps every `IsComplexBFMImprovedFeasible` solution back to an
`IsComplexBIMImprovedFeasible` solution. -/
public theorem isComplexBIMImprovedFeasible_of_bfmImproved [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {y z yShFrom yShTo tap : E → ℂ} {yShBus : V → ℂ}
    {uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ}
    {sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ} {wDiag : V → ℝ}
    {sSeriesFrom sSeriesTo sTotFrom sTotTo : E → ℂ} {lSeries lTotFrom lTotTo : E → ℝ}
    {pGen qGen : V → ℝ}
    (hOrient : ∀ e₁ e₂ : E, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂))
    (htap : ∀ e : E, tap e ≠ 0) (hyz : ∀ e : E, y e * z e = 1)
    (hbfm : IsComplexBFMImprovedFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax
      pMin pMax qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax wDiag sSeriesFrom
      sSeriesTo sTotFrom sTotTo lSeries lTotFrom lTotTo pGen qGen) :
    IsComplexBIMImprovedFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax
      qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax
      (bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom) pGen qGen := by
  rw [isComplexBFMImprovedFeasible_iff, isComplexBFMFeasible_iff] at hbfm
  rcases hbfm with ⟨⟨hrel, hvBox, hgenBox, hbal, hbranch, hsMax, hlMax, hang⟩, hlnc, hpar⟩
  rcases bfmToBimMatrix_components hOrient htap hyz hpar hbranch with
    ⟨hHerm, hfwd_eq, hwDiag_eq, _, _, _, hsTotFrom_eq, hsTotTo_eq, hlTotFrom_eq, hlTotTo_eq⟩
  set W := bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom
  have hdiag : ∀ v : V, W v v = (wDiag v : ℂ) :=
    fun v ↦ bfmToBimMatrix_diag z tap fromNode toNode wDiag sSeriesFrom v
  have hbimRel : IsPiBranchBIMRelaxed fromNode toNode W := by
    refine ⟨fun i ↦ by
        rw [hdiag, Complex.ofReal_re]; exact ((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hrel).1 i,
      fun e ↦ ?_⟩
    rw [hdiag, hdiag, Complex.ofReal_re, Complex.ofReal_re, hfwd_eq e]
    have hslack := normSq_bfmToBimCrossProduct_slack (htap e) (hbranch e).2.2.2.1
    have hnn := mul_nonneg
      (mul_nonneg (Complex.normSq_nonneg (tap e)) (Complex.normSq_nonneg (z e)))
      (sub_nonneg.mpr (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hrel).2 e).2)
    linarith
  have hbimFeas : IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax
      pMin pMax qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen := by
    rw [isComplexBIMFeasible_iff]
    refine ⟨hHerm, hbimRel, ?_, hgenBox, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hdiag, Complex.ofReal_re]; exact hvBox i
    · rw [hwDiag_eq, hsTotFrom_eq, hsTotTo_eq]; exact hbal
    · rw [hsTotFrom_eq, hsTotTo_eq]; exact hsMax
    · rw [hlTotFrom_eq, hlTotTo_eq]; exact hlMax
    · intro e; dsimp only; rw [hfwd_eq e]; exact hang e
  refine ⟨hbimFeas, fun e ↦ ?_, bfmToBimMatrix_supported z tap fromNode toNode wDiag sSeriesFrom⟩
  rw [hdiag, hdiag, Complex.ofReal_re, Complex.ofReal_re, hfwd_eq e]; exact hlnc e

/-- **Exact equivalence between improved complex BIM and improved complex BFM**: on any
consistently oriented multigraph with `tap e ≠ 0` and `y e * z e = 1`, there is an explicit
bijection between improved BIM solutions `(W, pGen, qGen)` and improved BFM solutions
`(wDiag, sSeriesFrom, sSeriesTo, sTotFrom, sTotTo, lSeries, lTotFrom, lTotTo, pGen, qGen)`
that preserves generator dispatches `(pGen, qGen)` identically. -/
@[expose] public noncomputable def complexBIMImprovedEquivBFMImproved [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {y z yShFrom yShTo tap : E → ℂ} {yShBus : V → ℂ}
    {uMin uMax pMin pMax qMin qMax pLoad qLoad : V → ℝ}
    {sMax iMaxFrom iMaxTo thetaMin thetaMax : E → ℝ}
    (hOrient : ∀ e₁ e₂ : E, ¬(fromNode e₁ = toNode e₂ ∧ toNode e₁ = fromNode e₂))
    (htap : ∀ e : E, tap e ≠ 0) (hyz : ∀ e : E, y e * z e = 1) :
    {x : (V → V → ℂ) × (V → ℝ) × (V → ℝ) //
      IsComplexBIMImprovedFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax pMin pMax
        qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax x.1 x.2.1 x.2.2} ≃
    {y' : (V → ℝ) × (E → ℂ) × (E → ℂ) × (E → ℂ) × (E → ℂ) ×
        (E → ℝ) × (E → ℝ) × (E → ℝ) × (V → ℝ) × (V → ℝ) //
      IsComplexBFMImprovedFeasible fromNode toNode z yShFrom yShTo tap yShBus uMin uMax pMin pMax
        qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax y'.1 y'.2.1 y'.2.2.1
        y'.2.2.2.1 y'.2.2.2.2.1 y'.2.2.2.2.2.1 y'.2.2.2.2.2.2.1 y'.2.2.2.2.2.2.2.1
        y'.2.2.2.2.2.2.2.2.1 y'.2.2.2.2.2.2.2.2.2} where
  toFun x :=
    ⟨(fun i ↦ (x.1.1 i i).re,
      bimSeriesPowerFrom y tap fromNode toNode x.1.1,
      bimSeriesPowerTo y tap fromNode toNode x.1.1,
      bimTotalPowerFrom y yShFrom tap fromNode toNode x.1.1,
      bimTotalPowerTo y yShTo tap fromNode toNode x.1.1,
      bimToBfmSeriesCurrent y tap fromNode toNode x.1.1,
      liftedTotalCurrentExprFrom yShFrom tap (fun i ↦ (x.1.1 i i).re)
        (bimSeriesPowerFrom y tap fromNode toNode x.1.1)
        (bimToBfmSeriesCurrent y tap fromNode toNode x.1.1) fromNode,
      liftedTotalCurrentExprTo yShTo (fun i ↦ (x.1.1 i i).re)
        (bimSeriesPowerTo y tap fromNode toNode x.1.1)
        (bimToBfmSeriesCurrent y tap fromNode toNode x.1.1) toNode,
      x.1.2.1, x.1.2.2),
      isComplexBFMImprovedFeasible_of_bimImproved htap hyz x.2⟩
  invFun y' :=
    ⟨(bfmToBimMatrix z tap fromNode toNode y'.1.1 y'.1.2.1,
      y'.1.2.2.2.2.2.2.2.2.1, y'.1.2.2.2.2.2.2.2.2.2),
      isComplexBIMImprovedFeasible_of_bfmImproved hOrient htap hyz y'.2⟩
  left_inv x := by
    rcases x with ⟨⟨W, pGen, qGen⟩, hx⟩; dsimp only at hx
    rw [isComplexBIMImprovedFeasible_iff, isComplexBIMFeasible_iff] at hx
    rcases hx with ⟨⟨hHerm, hrel, hvBox, hgenBox, hbal, hsMax, hlMax, hang⟩, _, hsupp⟩
    have hfeas : IsComplexBIMFeasible fromNode toNode y yShFrom yShTo tap yShBus uMin uMax
        pMin pMax qMin qMax pLoad qLoad sMax iMaxFrom iMaxTo thetaMin thetaMax W pGen qGen :=
      ⟨hHerm, hrel, hvBox, hgenBox, hbal, hsMax, hlMax, hang⟩
    have hpar : IsPiParallelConsistent z tap fromNode toNode (fun v ↦ (W v v).re)
        (bimSeriesPowerFrom y tap fromNode toNode W) :=
      (isComplexBFMFeasible_of_bim htap hyz hfeas).2
    ext i j
    · dsimp only
      by_cases hij : i = j
      · subst hij; rw [bfmToBimMatrix_diag]
        have hself : W i i = star (W i i) := hHerm i i
        apply Complex.ext
        · rfl
        · have him : (W i i).im = -(W i i).im := by
            have := congrArg Complex.im hself
            simpa [Complex.star_def, Complex.conj_im] using this
          simp only [Complex.ofReal_im]; linarith
      · by_cases hfwd : ∃ e : E, fromNode e = i ∧ toNode e = j
        · obtain ⟨e, rfl, rfl⟩ := hfwd
          rw [bfmToBimMatrix_forward hOrient hpar e,
            bfmToBimCrossProduct_bimSeriesPowerFrom (htap e) (hyz e)]
        · by_cases hrev : ∃ e : E, toNode e = i ∧ fromNode e = j
          · obtain ⟨e, rfl, rfl⟩ := hrev
            rw [bfmToBimMatrix_reverse hOrient hpar e,
              bfmToBimCrossProduct_bimSeriesPowerFrom (htap e) (hyz e),
              ← hHerm (fromNode e) (toNode e)]
          · rw [bfmToBimMatrix_supported z tap fromNode toNode (fun v ↦ (W v v).re)
              (bimSeriesPowerFrom y tap fromNode toNode W) i j hij
              (fun e h ↦ hfwd ⟨e, h⟩) (fun e h ↦ hrev ⟨e, h⟩)]
            exact (hsupp i j hij (not_exists.mp hfwd) (not_exists.mp hrev)).symm
    · rfl
    · rfl
  right_inv y' := by
    rcases y' with ⟨⟨wDiag, sSerFrom, sSerTo, sTotFrom, sTotTo, lSer, lTotFrom, lTotTo,
      pGen, qGen⟩, hy'⟩
    dsimp only at hy'
    rw [isComplexBFMImprovedFeasible_iff, isComplexBFMFeasible_iff] at hy'
    rcases hy' with ⟨⟨_, _, _, _, hbranch, _⟩, _, hpar⟩
    rcases bfmToBimMatrix_components hOrient htap hyz hpar hbranch with
      ⟨_, _, hwDiag_eq, hsSerFrom_eq, hlSer_eq, hsSerTo_eq,
        hsTotFrom_eq, hsTotTo_eq, hlTotFrom_eq, hlTotTo_eq⟩
    apply Subtype.ext; dsimp only
    rw [hlTotFrom_eq, hlTotTo_eq, hwDiag_eq, hsSerFrom_eq, hsSerTo_eq,
      hsTotFrom_eq, hsTotTo_eq, hlSer_eq]

end CoupledNetworkEquivalence

end Optimization
