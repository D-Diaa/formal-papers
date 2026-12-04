module

public import PaperLib.Optimization.Conic.ThreePhasePowerFlow.PowerFlow
public import PaperLib.Optimization.Conic.ThreePhasePowerFlow.SymmetricalComponents

/-!
# Three-Phase Network Power Balance, OPF Feasibility, and Sequence Reduction

Domain-agnostic optimization infrastructure for multi-bus, multi-branch, multi-period
three-phase AC optimal power flow networks (`ThreePhaseGrid`), nodal current and power balance
equations (`nodalOutCurrent`, `nodalOutComplexPower`, `nodalOutActivePower`,
`nodalOutReactivePower`), full OPF feasibility constraints (`IsSlackBalanced`,
`IsActivePowerBalance`, `IsReactivePowerBalance`, `IsGridVoltageBounded`, `IsGridVufBounded`,
`IsGridBranchPowerBounded`, `IsThreePhaseOpfFeasible`), global power conservation, current-voltage
vs. power-voltage KCL equivalence, balanced positive-sequence reduction, and concrete two-bus
radial network witnesses.

## Main definitions

- `PaperLib.Optimization.ThreePhasePowerFlow.ThreePhaseGrid`,
  `PaperLib.Optimization.ThreePhasePowerFlow.ThreePhaseGrid.admittance`: multi-period three-phase
  power network structure and branch complex admittance matrix.
- `PaperLib.Optimization.ThreePhasePowerFlow.nodalOutActivePower`,
  `PaperLib.Optimization.ThreePhasePowerFlow.nodalOutReactivePower`,
  `PaperLib.Optimization.ThreePhasePowerFlow.nodalOutComplexPower`,
  `PaperLib.Optimization.ThreePhasePowerFlow.nodalOutCurrent`: net outgoing nodal power and
  current flow operators across incident branches.
- `PaperLib.Optimization.ThreePhasePowerFlow.IsSlackBalanced`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsActivePowerBalance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsReactivePowerBalance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsGridVoltageBounded`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsGridVufBounded`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsGridBranchPowerBounded`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsThreePhaseOpfFeasible`: network-wide three-phase
  AC OPF constraint predicates.
- `PaperLib.Optimization.ThreePhasePowerFlow.twoBusSeqAdmittance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.twoBusRadialGrid`: concrete two-bus radial network
  witness data.

## Main results

- `PaperLib.Optimization.ThreePhasePowerFlow.nodalOutComplexPower_eq_mul_star_nodalOutCurrent`,
  `PaperLib.Optimization.ThreePhasePowerFlow.re_nodalOutComplexPower_eq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.im_nodalOutComplexPower_eq`: nodal power-current
  factorization and rectangular active/reactive projections.
- `PaperLib.Optimization.ThreePhasePowerFlow.sum_nodalOutActivePower_eq_sum_branchLoss`,
  `PaperLib.Optimization.ThreePhasePowerFlow.sum_load_le_sum_gen_of_isActivePowerBalance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isActivePowerBalance_of_currentBalance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isReactivePowerBalance_of_currentBalance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.nodalOutCurrent_eq_of_powerBalance`,
  `PaperLib.Optimization.ThreePhasePowerFlow.currentBalance_iff_powerBalance`: global active power
  conservation, loss nonnegativity, and current-voltage vs. power-voltage KCL equivalence.
- `PaperLib.Optimization.ThreePhasePowerFlow.branchCurrent_balancedPosSeq_of_diag`,
  `PaperLib.Optimization.ThreePhasePowerFlow.branchComplexPower_balancedPosSeq_of_diag`,
  `PaperLib.Optimization.ThreePhasePowerFlow.rectActivePowerFlow_balancedPosSeq_of_diag`,
  `PaperLib.Optimization.ThreePhasePowerFlow.rectReactivePowerFlow_balancedPosSeq_of_diag`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isSlackBalanced_zero_vuf`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isGridVufBounded_of_balancedPosSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isActivePowerBalance_balancedPosSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isReactivePowerBalance_balancedPosSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isThreePhaseOpfFeasible_balancedPosSeq`: balanced
  positive-sequence reduction to single-phase power flow.
- `exists_isThreePhaseOpfFeasible_twoBusRadialGrid`,
  `not_isThreePhaseOpfFeasible_overvoltage_twoBusRadialGrid` (in
  `PaperLib.Optimization.ThreePhasePowerFlow`): non-vacuity feasibility and overvoltage
  infeasibility witnesses on `twoBusRadialGrid`.

## References

- S. H. Low, *Convex Relaxation of Optimal Power Flow: Part I: Formulations and Equivalence*,
  IEEE Trans. Control Netw. Syst. **1** (2014), 15–27, DOI `10.1109/tcns.2014.2309732`.
- J. Lavaei and S. H. Low, *Zero Duality Gap in Optimal Power Flow Problem*,
  IEEE Trans. Power Syst. **27** (2011), 92–107, DOI `10.1109/tpwrs.2011.2160974`.
- S. H. Low, *Convex relaxation of optimal power flow: A tutorial*, 2013 IREP Symposium Bulk Power
  System Dynamics and Control - IX, IEEE, 2013, 1–15, DOI `10.1109/irep.2013.6629391`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  ISBN `978-0-521-83378-3`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  ISBN `978-0-521-54823-6`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.ThreePhasePowerFlow

/-! ### Three-phase network data and branch admittance -/

section Grid

/-- Data specification of a multi-period three-phase AC distribution network with bus set `N`,
branch set `E`, and time-period set `T`. -/
@[ext]
structure ThreePhaseGrid (N E T : Type*) where
  /-- Source bus of each directed branch. -/
  src : E → N
  /-- Destination bus of each directed branch. -/
  dst : E → N
  /-- Three-phase conductance matrix of each branch. -/
  cond : E → Matrix (Fin 3) (Fin 3) ℝ
  /-- Three-phase susceptance matrix of each branch. -/
  susc : E → Matrix (Fin 3) (Fin 3) ℝ
  /-- Designated slack bus. -/
  slack : N
  /-- Phase-`a` reference voltage phasor at the slack bus across time periods. -/
  slackVoltage : T → ℂ
  /-- Active power load demand at each bus, phase, and time period. -/
  pLoad : N → Fin 3 → T → ℝ
  /-- Reactive power load demand at each bus, phase, and time period. -/
  qLoad : N → Fin 3 → T → ℝ
  /-- Lower bus voltage magnitude limit. -/
  uMin : ℝ
  /-- Upper bus voltage magnitude limit. -/
  uMax : ℝ
  /-- Maximum permissible voltage unbalance factor. -/
  vufMax : ℝ
  /-- Thermal apparent-power rating of each branch. -/
  sMax : E → ℝ

variable {N E T : Type*}

/-- Complex three-phase branch admittance matrix `Y_e = G_e + i B_e` for branch `e`. -/
@[expose]
def ThreePhaseGrid.admittance (grid : ThreePhaseGrid N E T) (e : E) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  admittanceMatrix (grid.cond e) (grid.susc e)

/-- Unfolding identity for `ThreePhaseGrid.admittance`. -/
lemma ThreePhaseGrid.admittance_def (grid : ThreePhaseGrid N E T) (e : E) :
    grid.admittance e = admittanceMatrix (grid.cond e) (grid.susc e) := rfl

/-- Entrywise evaluation of `ThreePhaseGrid.admittance`. -/
@[simp, grind =]
lemma ThreePhaseGrid.admittance_apply (grid : ThreePhaseGrid N E T) (e : E) (p q : Fin 3) :
    grid.admittance e p q = ⟨grid.cond e p q, grid.susc e p q⟩ := rfl

lemma ThreePhaseGrid.admittance_re (grid : ThreePhaseGrid N E T) (e : E) (p q : Fin 3) :
    (grid.admittance e p q).re = grid.cond e p q := rfl

lemma ThreePhaseGrid.admittance_im (grid : ThreePhaseGrid N E T) (e : E) (p q : Fin 3) :
    (grid.admittance e p q).im = grid.susc e p q := rfl

lemma ThreePhaseGrid.admittance_transpose (grid : ThreePhaseGrid N E T) (e : E) :
    (grid.admittance e)ᵀ = admittanceMatrix (grid.cond e)ᵀ (grid.susc e)ᵀ := by
  rw [ThreePhaseGrid.admittance_def, admittanceMatrix_transpose]

lemma ThreePhaseGrid.admittance_conjTranspose (grid : ThreePhaseGrid N E T) (e : E) :
    (grid.admittance e)ᴴ = admittanceMatrix (grid.cond e)ᵀ (-(grid.susc e)ᵀ) := by
  rw [ThreePhaseGrid.admittance_def, admittanceMatrix_conjTranspose]

end Grid

/-! ### Nodal outgoing current and power flows -/

section NodalBalance

variable {N E T : Type*} [Fintype E] [DecidableEq N]

/-- Net active power flowing out of bus `i` at phase `p` and time `t` across all incident
branches of `grid`, computed via the rectangular power flow formula. -/
@[expose]
def nodalOutActivePower (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) : ℝ :=
  ∑ e : E,
    ((if grid.src e = i then
        rectActivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
      else 0) +
     (if grid.dst e = i then
        rectActivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
      else 0))

/-- Net reactive power flowing out of bus `i` at phase `p` and time `t` across all incident
branches of `grid`, computed via the rectangular power flow formula. -/
@[expose]
def nodalOutReactivePower (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) : ℝ :=
  ∑ e : E,
    ((if grid.src e = i then
        rectReactivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
      else 0) +
     (if grid.dst e = i then
        rectReactivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
      else 0))

/-- Net complex power flowing out of bus `i` at phase `p` and time `t` across all incident
branches of `grid`. -/
@[expose]
def nodalOutComplexPower (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) : ℂ :=
  ∑ e : E,
    ((if grid.src e = i then
        branchComplexPower (grid.admittance e)
          (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
      else 0) +
     (if grid.dst e = i then
        branchComplexPower (grid.admittance e)
          (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
      else 0))

/-- Net complex current flowing out of bus `i` at phase `p` and time `t` across all incident
branches of `grid`. -/
@[expose]
def nodalOutCurrent (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) : ℂ :=
  ∑ e : E,
    ((if grid.src e = i then
        branchCurrent (grid.admittance e)
          (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
      else 0) +
     (if grid.dst e = i then
        branchCurrent (grid.admittance e)
          (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
      else 0))

lemma nodalOutActivePower_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutActivePower grid u i p t =
      ∑ e : E,
        ((if grid.src e = i then
            rectActivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
          else 0) +
         (if grid.dst e = i then
            rectActivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
          else 0)) := rfl

lemma nodalOutReactivePower_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutReactivePower grid u i p t =
      ∑ e : E,
        ((if grid.src e = i then
            rectReactivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
          else 0) +
         (if grid.dst e = i then
            rectReactivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
          else 0)) := rfl

lemma nodalOutComplexPower_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutComplexPower grid u i p t =
      ∑ e : E,
        ((if grid.src e = i then
            branchComplexPower (grid.admittance e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
          else 0) +
         (if grid.dst e = i then
            branchComplexPower (grid.admittance e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
          else 0)) := rfl

lemma nodalOutCurrent_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutCurrent grid u i p t =
      ∑ e : E,
        ((if grid.src e = i then
            branchCurrent (grid.admittance e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p
          else 0) +
         (if grid.dst e = i then
            branchCurrent (grid.admittance e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p
          else 0)) := rfl

@[simp]
lemma nodalOutCurrent_const_bus (grid : ThreePhaseGrid N E T) (v : Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutCurrent grid (fun _ ↦ v) i p t = 0 := by
  simp [nodalOutCurrent_def]

@[simp]
lemma nodalOutComplexPower_const_bus (grid : ThreePhaseGrid N E T) (v : Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutComplexPower grid (fun _ ↦ v) i p t = 0 := by
  simp [nodalOutComplexPower_def]

@[simp]
lemma nodalOutActivePower_const_bus (grid : ThreePhaseGrid N E T) (v : Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutActivePower grid (fun _ ↦ v) i p t = 0 := by
  simp [nodalOutActivePower_def]

@[simp]
lemma nodalOutReactivePower_const_bus (grid : ThreePhaseGrid N E T) (v : Fin 3 → T → ℂ) (i : N)
    (p : Fin 3) (t : T) :
    nodalOutReactivePower grid (fun _ ↦ v) i p t = 0 := by
  simp [nodalOutReactivePower_def]

@[simp]
lemma nodalOutCurrent_zero_voltage (grid : ThreePhaseGrid N E T) (i : N) (p : Fin 3) (t : T) :
    nodalOutCurrent grid 0 i p t = 0 :=
  nodalOutCurrent_const_bus grid 0 i p t

@[simp]
lemma nodalOutComplexPower_zero_voltage (grid : ThreePhaseGrid N E T) (i : N) (p : Fin 3)
    (t : T) :
    nodalOutComplexPower grid 0 i p t = 0 :=
  nodalOutComplexPower_const_bus grid 0 i p t

@[simp]
lemma nodalOutActivePower_zero_voltage (grid : ThreePhaseGrid N E T) (i : N) (p : Fin 3)
    (t : T) :
    nodalOutActivePower grid 0 i p t = 0 :=
  nodalOutActivePower_const_bus grid 0 i p t

@[simp]
lemma nodalOutReactivePower_zero_voltage (grid : ThreePhaseGrid N E T) (i : N) (p : Fin 3)
    (t : T) :
    nodalOutReactivePower grid 0 i p t = 0 :=
  nodalOutReactivePower_const_bus grid 0 i p t

@[simp]
lemma nodalOutCurrent_of_isEmpty [IsEmpty E] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (i : N) (p : Fin 3) (t : T) :
    nodalOutCurrent grid u i p t = 0 := by
  simp [nodalOutCurrent_def]

@[simp]
lemma nodalOutComplexPower_of_isEmpty [IsEmpty E] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (i : N) (p : Fin 3) (t : T) :
    nodalOutComplexPower grid u i p t = 0 := by
  simp [nodalOutComplexPower_def]

@[simp]
lemma nodalOutActivePower_of_isEmpty [IsEmpty E] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (i : N) (p : Fin 3) (t : T) :
    nodalOutActivePower grid u i p t = 0 := by
  simp [nodalOutActivePower_def]

@[simp]
lemma nodalOutReactivePower_of_isEmpty [IsEmpty E] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (i : N) (p : Fin 3) (t : T) :
    nodalOutReactivePower grid u i p t = 0 := by
  simp [nodalOutReactivePower_def]

/-- At every bus `i`, phase `p`, and time `t`, the net outgoing complex power equals
`u i p t * star (nodalOutCurrent grid u i p t)`. -/
theorem nodalOutComplexPower_eq_mul_star_nodalOutCurrent (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (i : N) (p : Fin 3) (t : T) :
    nodalOutComplexPower grid u i p t = u i p t * star (nodalOutCurrent grid u i p t) := by
  rw [nodalOutComplexPower_def, nodalOutCurrent_def, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [star_add, mul_add]
  congr 1
  · by_cases hsrc : grid.src e = i <;> simp [hsrc, branchComplexPower_def]
  · by_cases hdst : grid.dst e = i <;> simp [hdst, branchComplexPower_def]

/-- The real part of `nodalOutComplexPower` equals `nodalOutActivePower`. -/
theorem re_nodalOutComplexPower_eq (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ)
    (i : N) (p : Fin 3) (t : T) :
    (nodalOutComplexPower grid u i p t).re = nodalOutActivePower grid u i p t := by
  rw [nodalOutComplexPower_def, nodalOutActivePower_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Complex.add_re]
  congr 1 <;> split_ifs <;>
    simp [ThreePhaseGrid.admittance_def, re_branchComplexPower_eq_rectActivePowerFlow]

/-- The imaginary part of `nodalOutComplexPower` equals `nodalOutReactivePower`. -/
theorem im_nodalOutComplexPower_eq (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ)
    (i : N) (p : Fin 3) (t : T) :
    (nodalOutComplexPower grid u i p t).im = nodalOutReactivePower grid u i p t := by
  rw [nodalOutComplexPower_def, nodalOutReactivePower_def, Complex.im_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Complex.add_im]
  congr 1 <;> split_ifs <;>
    simp [ThreePhaseGrid.admittance_def, im_branchComplexPower_eq_rectReactivePowerFlow]

end NodalBalance

/-! ### Three-phase OPF constraint predicates -/

section OpfPredicates

variable {N E T : Type*}

/-- Slack bus reference constraint enforcing balanced positive-sequence voltages driven by
`grid.slackVoltage t` at `grid.slack`. -/
@[expose]
def IsSlackBalanced (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) : Prop :=
  ∀ t : T, (fun p ↦ u grid.slack p t) = balancedPosSeq (grid.slackVoltage t)

lemma isSlackBalanced_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsSlackBalanced grid u =
      (∀ t : T, (fun p ↦ u grid.slack p t) = balancedPosSeq (grid.slackVoltage t)) := rfl

@[grind =]
lemma isSlackBalanced_iff (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsSlackBalanced grid u ↔
      ∀ t : T, (fun p ↦ u grid.slack p t) = balancedPosSeq (grid.slackVoltage t) := Iff.rfl

/-- Active power KCL constraint `pGen i p t = grid.pLoad i p t + nodalOutActivePower grid u i p t`
across all buses, phases, and time periods. -/
@[expose]
def IsActivePowerBalance [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (pGen : N → Fin 3 → T → ℝ) : Prop :=
  ∀ i : N, ∀ p : Fin 3, ∀ t : T, pGen i p t = grid.pLoad i p t + nodalOutActivePower grid u i p t

lemma isActivePowerBalance_def [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (pGen : N → Fin 3 → T → ℝ) :
    IsActivePowerBalance grid u pGen =
      (∀ i : N, ∀ p : Fin 3, ∀ t : T,
        pGen i p t = grid.pLoad i p t + nodalOutActivePower grid u i p t) := rfl

@[grind =]
lemma isActivePowerBalance_iff [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (pGen : N → Fin 3 → T → ℝ) :
    IsActivePowerBalance grid u pGen ↔
      ∀ i : N, ∀ p : Fin 3, ∀ t : T,
        pGen i p t = grid.pLoad i p t + nodalOutActivePower grid u i p t := Iff.rfl

/-- Reactive power KCL constraint
`qGen i p t = grid.qLoad i p t + nodalOutReactivePower grid u i p t` across all buses, phases, and
time periods. -/
@[expose]
def IsReactivePowerBalance [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (qGen : N → Fin 3 → T → ℝ) : Prop :=
  ∀ i : N, ∀ p : Fin 3, ∀ t : T,
    qGen i p t = grid.qLoad i p t + nodalOutReactivePower grid u i p t

lemma isReactivePowerBalance_def [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (qGen : N → Fin 3 → T → ℝ) :
    IsReactivePowerBalance grid u qGen =
      (∀ i : N, ∀ p : Fin 3, ∀ t : T,
        qGen i p t = grid.qLoad i p t + nodalOutReactivePower grid u i p t) := rfl

@[grind =]
lemma isReactivePowerBalance_iff [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (qGen : N → Fin 3 → T → ℝ) :
    IsReactivePowerBalance grid u qGen ↔
      ∀ i : N, ∀ p : Fin 3, ∀ t : T,
        qGen i p t = grid.qLoad i p t + nodalOutReactivePower grid u i p t := Iff.rfl

/-- Network-wide bus voltage magnitude bounds across all buses `i : N` and time periods `t : T`. -/
@[expose]
def IsGridVoltageBounded (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) : Prop :=
  ∀ i : N, ∀ t : T, IsVoltageBounded grid.uMin grid.uMax (fun p ↦ u i p t)

lemma isGridVoltageBounded_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsGridVoltageBounded grid u =
      (∀ i : N, ∀ t : T, IsVoltageBounded grid.uMin grid.uMax (fun p ↦ u i p t)) := rfl

@[grind =]
lemma isGridVoltageBounded_iff (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsGridVoltageBounded grid u ↔
      ∀ i : N, ∀ t : T, IsVoltageBounded grid.uMin grid.uMax (fun p ↦ u i p t) := Iff.rfl

/-- Under nonnegative limits `0 ≤ grid.uMin` and `0 ≤ grid.uMax`, `IsGridVoltageBounded` holds iff
every per-phase voltage norm lies in `[grid.uMin, grid.uMax]`. -/
theorem isGridVoltageBounded_iff_norm {grid : ThreePhaseGrid N E T} (huMin : 0 ≤ grid.uMin)
    (huMax : 0 ≤ grid.uMax) (u : N → Fin 3 → T → ℂ) :
    IsGridVoltageBounded grid u ↔
      ∀ i : N, ∀ t : T, ∀ p : Fin 3, grid.uMin ≤ ‖u i p t‖ ∧ ‖u i p t‖ ≤ grid.uMax := by
  rw [isGridVoltageBounded_iff]
  refine forall_congr' fun i ↦ forall_congr' fun t ↦ ?_
  exact isVoltageBounded_iff_norm huMin huMax (fun p ↦ u i p t)

/-- Network-wide voltage unbalance factor constraint across all buses `i : N` and time periods
`t : T`. -/
@[expose]
def IsGridVufBounded (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) : Prop :=
  ∀ i : N, ∀ t : T, IsVufBounded grid.vufMax (fun p ↦ u i p t)

lemma isGridVufBounded_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsGridVufBounded grid u =
      (∀ i : N, ∀ t : T, IsVufBounded grid.vufMax (fun p ↦ u i p t)) := rfl

@[grind =]
lemma isGridVufBounded_iff (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsGridVufBounded grid u ↔
      ∀ i : N, ∀ t : T, IsVufBounded grid.vufMax (fun p ↦ u i p t) := Iff.rfl

/-- Under nonnegative `0 ≤ grid.vufMax`, `IsGridVufBounded` holds iff every bus has nonzero
positive-sequence voltage and `‖negSeq‖ ≤ grid.vufMax * ‖posSeq‖`. -/
theorem isGridVufBounded_iff_norm_le {grid : ThreePhaseGrid N E T} (hvuf : 0 ≤ grid.vufMax)
    (u : N → Fin 3 → T → ℂ) :
    IsGridVufBounded grid u ↔
      ∀ i : N, ∀ t : T,
        posSeq (fun p ↦ u i p t) ≠ 0 ∧
          ‖negSeq (fun p ↦ u i p t)‖ ≤ grid.vufMax * ‖posSeq (fun p ↦ u i p t)‖ := by
  rw [isGridVufBounded_iff]
  refine forall_congr' fun i ↦ forall_congr' fun t ↦ ?_
  exact isVufBounded_iff_norm_le hvuf (fun p ↦ u i p t)

/-- Branch thermal apparent-power constraint enforcing `grid.sMax e` in both sending and receiving
directions on every branch `e`, phase `p`, and time period `t`. -/
@[expose]
def IsGridBranchPowerBounded (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) : Prop :=
  ∀ e : E, ∀ p : Fin 3, ∀ t : T,
    IsApparentPowerBounded (grid.sMax e)
        (rectActivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p)
        (rectReactivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p) ∧
      IsApparentPowerBounded (grid.sMax e)
        (rectActivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p)
        (rectReactivePowerFlow (grid.cond e) (grid.susc e)
          (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p)

lemma isGridBranchPowerBounded_def (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsGridBranchPowerBounded grid u =
      (∀ e : E, ∀ p : Fin 3, ∀ t : T,
        IsApparentPowerBounded (grid.sMax e)
            (rectActivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p)
            (rectReactivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p) ∧
          IsApparentPowerBounded (grid.sMax e)
            (rectActivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p)
            (rectReactivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p)) := rfl

@[grind =]
lemma isGridBranchPowerBounded_iff (grid : ThreePhaseGrid N E T) (u : N → Fin 3 → T → ℂ) :
    IsGridBranchPowerBounded grid u ↔
      ∀ e : E, ∀ p : Fin 3, ∀ t : T,
        IsApparentPowerBounded (grid.sMax e)
            (rectActivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p)
            (rectReactivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p) ∧
          IsApparentPowerBounded (grid.sMax e)
            (rectActivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p)
            (rectReactivePowerFlow (grid.cond e) (grid.susc e)
              (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p) := Iff.rfl

/-- Under nonnegative ratings `0 ≤ grid.sMax e`, `IsGridBranchPowerBounded` is equivalent to
complex branch apparent-power norm bounds at both ends of every branch. -/
theorem isGridBranchPowerBounded_iff_norm {grid : ThreePhaseGrid N E T}
    (hsMax : ∀ e : E, 0 ≤ grid.sMax e) (u : N → Fin 3 → T → ℂ) :
    IsGridBranchPowerBounded grid u ↔
      ∀ e : E, ∀ p : Fin 3, ∀ t : T,
        ‖branchComplexPower (grid.admittance e)
            (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p‖ ≤ grid.sMax e ∧
          ‖branchComplexPower (grid.admittance e)
            (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p‖ ≤ grid.sMax e := by
  rw [isGridBranchPowerBounded_iff]
  refine forall_congr' fun e ↦ forall_congr' fun p ↦ forall_congr' fun t ↦ ?_
  rw [ThreePhaseGrid.admittance_def]
  exact and_congr
    (isApparentPowerBounded_rect_iff_norm (hsMax e) (grid.cond e) (grid.susc e) _ _ p)
    (isApparentPowerBounded_rect_iff_norm (hsMax e) (grid.cond e) (grid.susc e) _ _ p)

/-- Complete three-phase AC optimal power flow feasibility predicate combining slack voltage
balance, active/reactive power KCL, voltage magnitude bounds, VUF bounds, and thermal branch
ratings. -/
@[expose]
def IsThreePhaseOpfFeasible [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (pGen qGen : N → Fin 3 → T → ℝ) : Prop :=
  IsSlackBalanced grid u ∧
    IsActivePowerBalance grid u pGen ∧
    IsReactivePowerBalance grid u qGen ∧
    IsGridVoltageBounded grid u ∧
    IsGridVufBounded grid u ∧
    IsGridBranchPowerBounded grid u

lemma isThreePhaseOpfFeasible_def [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (pGen qGen : N → Fin 3 → T → ℝ) :
    IsThreePhaseOpfFeasible grid u pGen qGen =
      (IsSlackBalanced grid u ∧
        IsActivePowerBalance grid u pGen ∧
        IsReactivePowerBalance grid u qGen ∧
        IsGridVoltageBounded grid u ∧
        IsGridVufBounded grid u ∧
        IsGridBranchPowerBounded grid u) := rfl

@[grind =]
lemma isThreePhaseOpfFeasible_iff [Fintype E] [DecidableEq N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (pGen qGen : N → Fin 3 → T → ℝ) :
    IsThreePhaseOpfFeasible grid u pGen qGen ↔
      IsSlackBalanced grid u ∧
        IsActivePowerBalance grid u pGen ∧
        IsReactivePowerBalance grid u qGen ∧
        IsGridVoltageBounded grid u ∧
        IsGridVufBounded grid u ∧
        IsGridBranchPowerBounded grid u := Iff.rfl

end OpfPredicates

/-! ### Global power conservation and current-power KCL equivalence -/

section ConservationAndEquiv

variable {N E T : Type*} [Fintype E] [DecidableEq N]

/-- Global active power conservation: summing `nodalOutActivePower` over all buses and phases
equals the sum of active branch losses `P_{src→dst} + P_{dst→src}` over all branches and phases. -/
theorem sum_nodalOutActivePower_eq_sum_branchLoss [Fintype N] (grid : ThreePhaseGrid N E T)
    (u : N → Fin 3 → T → ℂ) (t : T) :
    ∑ i : N, ∑ p : Fin 3, nodalOutActivePower grid u i p t =
      ∑ e : E, ∑ p : Fin 3,
        (rectActivePowerFlow (grid.cond e) (grid.susc e)
            (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p +
          rectActivePowerFlow (grid.cond e) (grid.susc e)
            (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p) := by
  simp only [nodalOutActivePower_def]
  rw [Finset.sum_comm (s := (Finset.univ : Finset N))]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- When every branch has positive semidefinite conductance and symmetric susceptance, total net
outgoing active power summed across all buses and phases is nonnegative. -/
theorem sum_nodalOutActivePower_nonneg [Fintype N] {grid : ThreePhaseGrid N E T}
    (hGB : ∀ e : E, (grid.cond e).PosSemidef ∧ (grid.susc e)ᵀ = grid.susc e)
    (u : N → Fin 3 → T → ℂ) (t : T) :
    0 ≤ ∑ i : N, ∑ p : Fin 3, nodalOutActivePower grid u i p t := by
  rw [sum_nodalOutActivePower_eq_sum_branchLoss]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  exact sum_rectActivePowerFlow_add_swap_nonneg (hGB e).1 (hGB e).2 _ _

/-- Under active power balance, total generation minus total load equals total active branch
losses. -/
theorem sum_gen_sub_sum_load_eq_sum_branchLoss [Fintype N] {grid : ThreePhaseGrid N E T}
    {u : N → Fin 3 → T → ℂ} {pGen : N → Fin 3 → T → ℝ}
    (hbal : IsActivePowerBalance grid u pGen) (t : T) :
    (∑ i : N, ∑ p : Fin 3, pGen i p t) - (∑ i : N, ∑ p : Fin 3, grid.pLoad i p t) =
      ∑ e : E, ∑ p : Fin 3,
        (rectActivePowerFlow (grid.cond e) (grid.susc e)
            (fun q ↦ u (grid.src e) q t) (fun q ↦ u (grid.dst e) q t) p +
          rectActivePowerFlow (grid.cond e) (grid.susc e)
            (fun q ↦ u (grid.dst e) q t) (fun q ↦ u (grid.src e) q t) p) := by
  have hsum :
      ∑ i : N, ∑ p : Fin 3, pGen i p t =
        (∑ i : N, ∑ p : Fin 3, grid.pLoad i p t) +
          ∑ i : N, ∑ p : Fin 3, nodalOutActivePower grid u i p t := by
    have hpt :
        ∑ i : N, ∑ p : Fin 3, pGen i p t =
          ∑ i : N, ∑ p : Fin 3, (grid.pLoad i p t + nodalOutActivePower grid u i p t) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦
        (isActivePowerBalance_iff grid u pGen).mp hbal i p t
    rw [hpt]
    simp only [Finset.sum_add_distrib]
  rw [hsum, add_sub_cancel_left, sum_nodalOutActivePower_eq_sum_branchLoss]

/-- Under positive semidefinite branch conductances, symmetric susceptances, and active power
balance, total active load cannot exceed total active generation in any time period. -/
theorem sum_load_le_sum_gen_of_isActivePowerBalance [Fintype N] {grid : ThreePhaseGrid N E T}
    {u : N → Fin 3 → T → ℂ} {pGen : N → Fin 3 → T → ℝ}
    (hGB : ∀ e : E, (grid.cond e).PosSemidef ∧ (grid.susc e)ᵀ = grid.susc e)
    (hbal : IsActivePowerBalance grid u pGen) (t : T) :
    ∑ i : N, ∑ p : Fin 3, grid.pLoad i p t ≤ ∑ i : N, ∑ p : Fin 3, pGen i p t := by
  have hloss :
      0 ≤ (∑ i : N, ∑ p : Fin 3, pGen i p t) -
        (∑ i : N, ∑ p : Fin 3, grid.pLoad i p t) := by
    rw [sum_gen_sub_sum_load_eq_sum_branchLoss hbal t,
      ← sum_nodalOutActivePower_eq_sum_branchLoss]
    exact sum_nodalOutActivePower_nonneg hGB u t
  linarith

/-- Current-voltage KCL implies active power balance when the net injected current `iInj`
satisfies `(u * star iInj).re = pGen - pLoad`. -/
theorem isActivePowerBalance_of_currentBalance {grid : ThreePhaseGrid N E T}
    {u : N → Fin 3 → T → ℂ} {pGen : N → Fin 3 → T → ℝ} (iInj : N → Fin 3 → T → ℂ)
    (hI : ∀ i p t, nodalOutCurrent grid u i p t = iInj i p t)
    (hP : ∀ i p t, (u i p t * star (iInj i p t)).re = pGen i p t - grid.pLoad i p t) :
    IsActivePowerBalance grid u pGen := by
  rw [isActivePowerBalance_iff]
  intro i p t
  have hout : nodalOutActivePower grid u i p t = pGen i p t - grid.pLoad i p t := by
    rw [← re_nodalOutComplexPower_eq, nodalOutComplexPower_eq_mul_star_nodalOutCurrent,
      hI i p t, hP i p t]
  linarith

/-- Current-voltage KCL implies reactive power balance when the net injected current `iInj`
satisfies `(u * star iInj).im = qGen - qLoad`. -/
theorem isReactivePowerBalance_of_currentBalance {grid : ThreePhaseGrid N E T}
    {u : N → Fin 3 → T → ℂ} {qGen : N → Fin 3 → T → ℝ} (iInj : N → Fin 3 → T → ℂ)
    (hI : ∀ i p t, nodalOutCurrent grid u i p t = iInj i p t)
    (hQ : ∀ i p t, (u i p t * star (iInj i p t)).im = qGen i p t - grid.qLoad i p t) :
    IsReactivePowerBalance grid u qGen := by
  rw [isReactivePowerBalance_iff]
  intro i p t
  have hout : nodalOutReactivePower grid u i p t = qGen i p t - grid.qLoad i p t := by
    rw [← im_nodalOutComplexPower_eq, nodalOutComplexPower_eq_mul_star_nodalOutCurrent,
      hI i p t, hQ i p t]
  linarith

/-- Under active and reactive power balance, whenever `u i p t ≠ 0`, the net outgoing branch
current is uniquely determined by `star (⟨pGen - pLoad, qGen - qLoad⟩ / u)`. -/
theorem nodalOutCurrent_eq_of_powerBalance {grid : ThreePhaseGrid N E T}
    {u : N → Fin 3 → T → ℂ} {pGen qGen : N → Fin 3 → T → ℝ}
    (hP : IsActivePowerBalance grid u pGen) (hQ : IsReactivePowerBalance grid u qGen)
    {i : N} {p : Fin 3} {t : T} (hu : u i p t ≠ 0) :
    nodalOutCurrent grid u i p t =
      star (⟨pGen i p t - grid.pLoad i p t, qGen i p t - grid.qLoad i p t⟩ / u i p t) := by
  have hre : (nodalOutComplexPower grid u i p t).re = pGen i p t - grid.pLoad i p t := by
    rw [re_nodalOutComplexPower_eq]
    linarith [(isActivePowerBalance_iff grid u pGen).mp hP i p t]
  have him : (nodalOutComplexPower grid u i p t).im = qGen i p t - grid.qLoad i p t := by
    rw [im_nodalOutComplexPower_eq]
    linarith [(isReactivePowerBalance_iff grid u qGen).mp hQ i p t]
  have hcmplx :
      u i p t * star (nodalOutCurrent grid u i p t) =
        ⟨pGen i p t - grid.pLoad i p t, qGen i p t - grid.qLoad i p t⟩ := by
    rw [← nodalOutComplexPower_eq_mul_star_nodalOutCurrent]
    exact Complex.ext hre him
  have hstar :
      star (nodalOutCurrent grid u i p t) =
        ⟨pGen i p t - grid.pLoad i p t, qGen i p t - grid.qLoad i p t⟩ / u i p t :=
    eq_div_of_mul_eq hu (by rw [mul_comm]; exact hcmplx)
  simpa using congrArg star hstar

/-- Equivalence between current-voltage KCL and power-voltage KCL at nonvanishing bus voltages
when `iInj` satisfies `u * star iInj = ⟨pGen - pLoad, qGen - qLoad⟩`. -/
theorem currentBalance_iff_powerBalance {grid : ThreePhaseGrid N E T}
    {u : N → Fin 3 → T → ℂ} {pGen qGen : N → Fin 3 → T → ℝ} {iInj : N → Fin 3 → T → ℂ}
    (hu : ∀ i p t, u i p t ≠ 0)
    (hS : ∀ i p t,
      u i p t * star (iInj i p t) =
        ⟨pGen i p t - grid.pLoad i p t, qGen i p t - grid.qLoad i p t⟩) :
    (∀ i p t, nodalOutCurrent grid u i p t = iInj i p t) ↔
      IsActivePowerBalance grid u pGen ∧ IsReactivePowerBalance grid u qGen := by
  constructor
  · intro hI
    exact ⟨isActivePowerBalance_of_currentBalance iInj hI (fun i p t ↦ by rw [hS i p t]),
      isReactivePowerBalance_of_currentBalance iInj hI (fun i p t ↦ by rw [hS i p t])⟩
  · rintro ⟨hP, hQ⟩ i p t
    rw [nodalOutCurrent_eq_of_powerBalance hP hQ (hu i p t)]
    have hstar :
        star (iInj i p t) =
          ⟨pGen i p t - grid.pLoad i p t, qGen i p t - grid.qLoad i p t⟩ / u i p t :=
      eq_div_of_mul_eq (hu i p t) (by rw [mul_comm]; exact hS i p t)
    simpa using congrArg star hstar.symm

end ConservationAndEquiv

/-! ### Balanced positive-sequence reduction -/

section BalancedPosSeqReduction

private lemma balancedPosSeq_mul_star_balancedPosSeq (u w : ℂ) (p : Fin 3) :
    balancedPosSeq u p * star (balancedPosSeq w p) = u * star w := by
  fin_cases p
  · simp
  · simp only [Fin.mk_one, Fin.isValue, balancedPosSeq_one, star_mul]
    rw [fortescuePhaseShift_sq_conj]
    linear_combination u * star w * fortescuePhaseShift_cube
  · simp only [Fin.reduceFinMk, balancedPosSeq_two, star_mul]
    rw [fortescuePhaseShift_conj]
    linear_combination u * star w * fortescuePhaseShift_cube

/-- Across a sequence-decoupled admittance `phaseImpedanceOfSeq (Matrix.diagonal d)`, balanced
positive-sequence bus voltages yield a balanced positive-sequence branch current scaled by the
positive-sequence admittance `d 1`. -/
theorem branchCurrent_balancedPosSeq_of_diag (d : Fin 3 → ℂ) (ui uj : ℂ) :
    branchCurrent (phaseImpedanceOfSeq (Matrix.diagonal d))
        (balancedPosSeq ui) (balancedPosSeq uj) =
      balancedPosSeq (d 1 * (ui - uj)) := by
  rw [branchCurrent_def, ← balancedPosSeq_sub,
    phaseImpedanceOfSeq_diagonal_mulVec_balancedPosSeq, balancedPosSeq_smul]

/-- Across a sequence-decoupled admittance `phaseImpedanceOfSeq (Matrix.diagonal d)`, the complex
branch power between balanced positive-sequence voltages is identical across all three phases and
equals `ui * star (d 1 * (ui - uj))`. -/
theorem branchComplexPower_balancedPosSeq_of_diag (d : Fin 3 → ℂ) (ui uj : ℂ) (p : Fin 3) :
    branchComplexPower (phaseImpedanceOfSeq (Matrix.diagonal d))
        (balancedPosSeq ui) (balancedPosSeq uj) p =
      ui * star (d 1 * (ui - uj)) := by
  rw [branchComplexPower_def, branchCurrent_balancedPosSeq_of_diag,
    balancedPosSeq_mul_star_balancedPosSeq]

/-- Under `admittanceMatrix G B = phaseImpedanceOfSeq (Matrix.diagonal d)`, the rectangular
active power flow between balanced positive-sequence voltages reduces in every phase `p` to
`(ui * star (d 1 * (ui - uj))).re`. -/
theorem rectActivePowerFlow_balancedPosSeq_of_diag {G B : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℂ} (hY : admittanceMatrix G B = phaseImpedanceOfSeq (Matrix.diagonal d))
    (ui uj : ℂ) (p : Fin 3) :
    rectActivePowerFlow G B (balancedPosSeq ui) (balancedPosSeq uj) p =
      (ui * star (d 1 * (ui - uj))).re := by
  rw [← re_branchComplexPower_eq_rectActivePowerFlow, hY,
    branchComplexPower_balancedPosSeq_of_diag]

/-- Under `admittanceMatrix G B = phaseImpedanceOfSeq (Matrix.diagonal d)`, the rectangular
reactive power flow between balanced positive-sequence voltages reduces in every phase `p` to
`(ui * star (d 1 * (ui - uj))).im`. -/
theorem rectReactivePowerFlow_balancedPosSeq_of_diag {G B : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℂ} (hY : admittanceMatrix G B = phaseImpedanceOfSeq (Matrix.diagonal d))
    (ui uj : ℂ) (p : Fin 3) :
    rectReactivePowerFlow G B (balancedPosSeq ui) (balancedPosSeq uj) p =
      (ui * star (d 1 * (ui - uj))).im := by
  rw [← im_branchComplexPower_eq_rectReactivePowerFlow, hY,
    branchComplexPower_balancedPosSeq_of_diag]

variable {N E T : Type*}

/-- Every slack-balanced voltage profile has zero squared voltage unbalance factor at the slack
bus. -/
theorem isSlackBalanced_zero_vuf {grid : ThreePhaseGrid N E T} {u : N → Fin 3 → T → ℂ}
    (hslack : IsSlackBalanced grid u) (t : T) :
    vufSqRatio (fun p ↦ u grid.slack p t) = 0 := by
  rw [(isSlackBalanced_iff grid u).mp hslack t, vufSqRatio_balancedPosSeq]

/-- Every nonvanishing balanced positive-sequence voltage profile automatically satisfies
`IsGridVufBounded`. -/
theorem isGridVufBounded_of_balancedPosSeq (grid : ThreePhaseGrid N E T) (uSeq : N → T → ℂ)
    (hne : ∀ i t, uSeq i t ≠ 0) :
    IsGridVufBounded grid (fun i p t ↦ balancedPosSeq (uSeq i t) p) := by
  rw [isGridVufBounded_iff]
  intro i t
  exact isVufBounded_balancedPosSeq (uSeq i t) (hne i t)

/-- Balanced positive-sequence voltage magnitudes reduce `IsGridVoltageBounded` to per-bus
positive-sequence squared-norm bounds. -/
theorem isGridVoltageBounded_of_balancedPosSeq {grid : ThreePhaseGrid N E T} {uSeq : N → T → ℂ}
    (hbound : ∀ i t, grid.uMin ^ 2 ≤ Complex.normSq (uSeq i t) ∧
      Complex.normSq (uSeq i t) ≤ grid.uMax ^ 2) :
    IsGridVoltageBounded grid (fun i p t ↦ balancedPosSeq (uSeq i t) p) := by
  rw [isGridVoltageBounded_iff]
  intro i t
  rw [isVoltageBounded_iff]
  intro p
  have hsq : (balancedPosSeq (uSeq i t) p).re ^ 2 + (balancedPosSeq (uSeq i t) p).im ^ 2 =
      Complex.normSq (uSeq i t) := by
    rw [← normSq_balancedPosSeq (uSeq i t) p, Complex.normSq_apply, sq, sq]
  rw [hsq]
  exact hbound i t

/-- Under sequence-decoupled branch admittances, positive-sequence apparent-power bounds at both
ends of every branch imply `IsGridBranchPowerBounded` for balanced positive-sequence voltages. -/
theorem isGridBranchPowerBounded_of_balancedPosSeq {grid : ThreePhaseGrid N E T}
    {uSeq : N → T → ℂ} {d : E → Fin 3 → ℂ}
    (hY : ∀ e : E, grid.admittance e = phaseImpedanceOfSeq (Matrix.diagonal (d e)))
    (hbound : ∀ e t,
      IsApparentPowerBounded (grid.sMax e)
          (uSeq (grid.src e) t * star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).re
          (uSeq (grid.src e) t *
            star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).im ∧
        IsApparentPowerBounded (grid.sMax e)
          (uSeq (grid.dst e) t * star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).re
          (uSeq (grid.dst e) t *
            star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).im) :
    IsGridBranchPowerBounded grid (fun i p t ↦ balancedPosSeq (uSeq i t) p) := by
  rw [isGridBranchPowerBounded_iff]
  intro e p t
  have hYe : admittanceMatrix (grid.cond e) (grid.susc e) =
      phaseImpedanceOfSeq (Matrix.diagonal (d e)) := by
    rw [← ThreePhaseGrid.admittance_def, hY e]
  rw [rectActivePowerFlow_balancedPosSeq_of_diag hYe,
    rectReactivePowerFlow_balancedPosSeq_of_diag hYe,
    rectActivePowerFlow_balancedPosSeq_of_diag hYe,
    rectReactivePowerFlow_balancedPosSeq_of_diag hYe]
  exact hbound e t

/-- Reduction of three-phase active power balance to single-phase positive-sequence active power
balance under balanced positive-sequence voltages, phase-balanced loads, and diagonal sequence
branch admittances. -/
theorem isActivePowerBalance_balancedPosSeq [Fintype E] [DecidableEq N]
    {grid : ThreePhaseGrid N E T} {uSeq : N → T → ℂ} {pGenSeq pLoadSeq : N → T → ℝ}
    {d : E → Fin 3 → ℂ}
    (hY : ∀ e : E, grid.admittance e = phaseImpedanceOfSeq (Matrix.diagonal (d e)))
    (hpLoad : ∀ i p t, grid.pLoad i p t = pLoadSeq i t)
    (hbal : ∀ i t, pGenSeq i t = pLoadSeq i t +
      ∑ e : E,
        ((if grid.src e = i then
            (uSeq (grid.src e) t *
              star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).re
          else 0) +
         (if grid.dst e = i then
            (uSeq (grid.dst e) t *
              star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).re
          else 0))) :
    IsActivePowerBalance grid (fun i p t ↦ balancedPosSeq (uSeq i t) p)
      (fun i _ t ↦ pGenSeq i t) := by
  rw [isActivePowerBalance_iff]
  intro i p t
  rw [hpLoad i p t, nodalOutActivePower_def, hbal i t]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hYe : admittanceMatrix (grid.cond e) (grid.susc e) =
      phaseImpedanceOfSeq (Matrix.diagonal (d e)) := by
    rw [← ThreePhaseGrid.admittance_def, hY e]
  congr 1 <;> split_ifs <;> simp [rectActivePowerFlow_balancedPosSeq_of_diag hYe]

/-- Reduction of three-phase reactive power balance to single-phase positive-sequence reactive
power balance under balanced positive-sequence voltages, phase-balanced loads, and diagonal
sequence branch admittances. -/
theorem isReactivePowerBalance_balancedPosSeq [Fintype E] [DecidableEq N]
    {grid : ThreePhaseGrid N E T} {uSeq : N → T → ℂ} {qGenSeq qLoadSeq : N → T → ℝ}
    {d : E → Fin 3 → ℂ}
    (hY : ∀ e : E, grid.admittance e = phaseImpedanceOfSeq (Matrix.diagonal (d e)))
    (hqLoad : ∀ i p t, grid.qLoad i p t = qLoadSeq i t)
    (hbal : ∀ i t, qGenSeq i t = qLoadSeq i t +
      ∑ e : E,
        ((if grid.src e = i then
            (uSeq (grid.src e) t *
              star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).im
          else 0) +
         (if grid.dst e = i then
            (uSeq (grid.dst e) t *
              star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).im
          else 0))) :
    IsReactivePowerBalance grid (fun i p t ↦ balancedPosSeq (uSeq i t) p)
      (fun i _ t ↦ qGenSeq i t) := by
  rw [isReactivePowerBalance_iff]
  intro i p t
  rw [hqLoad i p t, nodalOutReactivePower_def, hbal i t]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hYe : admittanceMatrix (grid.cond e) (grid.susc e) =
      phaseImpedanceOfSeq (Matrix.diagonal (d e)) := by
    rw [← ThreePhaseGrid.admittance_def, hY e]
  congr 1 <;> split_ifs <;> simp [rectReactivePowerFlow_balancedPosSeq_of_diag hYe]

/-- Full balanced positive-sequence reduction: any single-phase positive-sequence power flow
solution lifts via `balancedPosSeq` to a full `IsThreePhaseOpfFeasible` point on a grid with
sequence-decoupled branches and phase-balanced loads. -/
theorem isThreePhaseOpfFeasible_balancedPosSeq [Fintype E] [DecidableEq N]
    {grid : ThreePhaseGrid N E T} {uSeq : N → T → ℂ}
    {pGenSeq qGenSeq pLoadSeq qLoadSeq : N → T → ℝ} {d : E → Fin 3 → ℂ}
    (hY : ∀ e : E, grid.admittance e = phaseImpedanceOfSeq (Matrix.diagonal (d e)))
    (hpLoad : ∀ i p t, grid.pLoad i p t = pLoadSeq i t)
    (hqLoad : ∀ i p t, grid.qLoad i p t = qLoadSeq i t)
    (hslack : ∀ t, uSeq grid.slack t = grid.slackVoltage t)
    (hne : ∀ i t, uSeq i t ≠ 0)
    (hvolt : ∀ i t, grid.uMin ^ 2 ≤ Complex.normSq (uSeq i t) ∧
      Complex.normSq (uSeq i t) ≤ grid.uMax ^ 2)
    (hpBal : ∀ i t, pGenSeq i t = pLoadSeq i t +
      ∑ e : E,
        ((if grid.src e = i then
            (uSeq (grid.src e) t *
              star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).re
          else 0) +
         (if grid.dst e = i then
            (uSeq (grid.dst e) t *
              star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).re
          else 0)))
    (hqBal : ∀ i t, qGenSeq i t = qLoadSeq i t +
      ∑ e : E,
        ((if grid.src e = i then
            (uSeq (grid.src e) t *
              star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).im
          else 0) +
         (if grid.dst e = i then
            (uSeq (grid.dst e) t *
              star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).im
          else 0)))
    (hbranch : ∀ e t,
      IsApparentPowerBounded (grid.sMax e)
          (uSeq (grid.src e) t * star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).re
          (uSeq (grid.src e) t *
            star (d e 1 * (uSeq (grid.src e) t - uSeq (grid.dst e) t))).im ∧
        IsApparentPowerBounded (grid.sMax e)
          (uSeq (grid.dst e) t * star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).re
          (uSeq (grid.dst e) t *
            star (d e 1 * (uSeq (grid.dst e) t - uSeq (grid.src e) t))).im) :
    IsThreePhaseOpfFeasible grid (fun i p t ↦ balancedPosSeq (uSeq i t) p)
      (fun i _ t ↦ pGenSeq i t) (fun i _ t ↦ qGenSeq i t) := by
  rw [isThreePhaseOpfFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSlackBalanced_iff]
    intro t
    ext p
    rw [hslack t]
  · exact isActivePowerBalance_balancedPosSeq hY hpLoad hpBal
  · exact isReactivePowerBalance_balancedPosSeq hY hqLoad hqBal
  · exact isGridVoltageBounded_of_balancedPosSeq hvolt
  · exact isGridVufBounded_of_balancedPosSeq grid uSeq hne
  · exact isGridBranchPowerBounded_of_balancedPosSeq hY hbranch

end BalancedPosSeqReduction

/-! ### Concrete two-bus radial network witnesses -/

section Witnesses

/-- Nontrivial diagonal sequence admittance `![3 - 3i, 6 - 6i, 6 - 6i]` for the two-bus radial
witness network. -/
@[expose]
noncomputable def twoBusSeqAdmittance : Fin 3 → ℂ :=
  ![⟨3, -3⟩, ⟨6, -6⟩, ⟨6, -6⟩]

/-- Concrete non-degenerate two-bus, one-branch, one-period three-phase radial distribution
network whose branch phase conductance and susceptance matrices come from transforming
`twoBusSeqAdmittance` via `phaseImpedanceOfSeq`. -/
@[expose]
noncomputable def twoBusRadialGrid : ThreePhaseGrid (Fin 2) (Fin 1) (Fin 1) where
  src := fun _ ↦ 0
  dst := fun _ ↦ 1
  cond := fun _ ↦ (phaseImpedanceOfSeq (Matrix.diagonal twoBusSeqAdmittance)).map Complex.re
  susc := fun _ ↦ (phaseImpedanceOfSeq (Matrix.diagonal twoBusSeqAdmittance)).map Complex.im
  slack := 0
  slackVoltage := fun _ ↦ 1
  pLoad := fun i _ _ ↦ if i = 0 then 0 else 57 / 200
  qLoad := fun i _ _ ↦ if i = 0 then 0 else 57 / 200
  uMin := 9 / 10
  uMax := 11 / 10
  vufMax := 1 / 50
  sMax := fun _ ↦ 1

private lemma twoBusRadialGrid_admittance (e : Fin 1) :
    twoBusRadialGrid.admittance e =
      phaseImpedanceOfSeq (Matrix.diagonal twoBusSeqAdmittance) := by
  ext p q
  rw [ThreePhaseGrid.admittance_apply]
  exact Complex.ext rfl rfl

private lemma twoBusSeqMatrix_eq :
    phaseImpedanceOfSeq (Matrix.diagonal twoBusSeqAdmittance) =
      Matrix.of fun i j ↦ if i = j then (⟨5, -5⟩ : ℂ) else ⟨-1, 1⟩ := by
  have h12 : twoBusSeqAdmittance 1 = twoBusSeqAdmittance 2 := rfl
  rw [phaseImpedanceOfSeq_diagonal_of_eq h12]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Fin.reduceEq, ↓reduceIte, twoBusSeqAdmittance, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    exact Complex.ext (by norm_num) (by norm_num)

/-- Every branch of `twoBusRadialGrid` has a positive semidefinite conductance matrix. -/
theorem twoBusRadialGrid_cond_posSemidef (e : Fin 1) :
    (twoBusRadialGrid.cond e).PosSemidef := by
  have hcond : twoBusRadialGrid.cond e = Matrix.of fun i j ↦ if i = j then (5 : ℝ) else -1 := by
    ext i j
    rw [twoBusRadialGrid]
    simp only [Matrix.map_apply]
    rw [twoBusSeqMatrix_eq]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hcond]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad :
        star x ⬝ᵥ ((Matrix.of fun i j : Fin 3 ↦ if i = j then (5 : ℝ) else -1) *ᵥ x) =
          3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
            (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, star_trivial,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hquad]
    positivity

/-- Every branch of `twoBusRadialGrid` has a symmetric susceptance matrix. -/
theorem twoBusRadialGrid_susc_transpose (e : Fin 1) :
    (twoBusRadialGrid.susc e)ᵀ = twoBusRadialGrid.susc e := by
  have hsusc : twoBusRadialGrid.susc e = Matrix.of fun i j ↦ if i = j then (-5 : ℝ) else 1 := by
    ext i j
    rw [twoBusRadialGrid]
    simp only [Matrix.map_apply]
    rw [twoBusSeqMatrix_eq]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hsusc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Non-vacuity witness: `twoBusRadialGrid` admits a feasible three-phase OPF operating point with
strictly positive load at bus `1`, strictly positive active power export from the slack bus `0`,
and strictly positive network losses. -/
theorem exists_isThreePhaseOpfFeasible_twoBusRadialGrid :
    ∃ u pGen qGen,
      IsThreePhaseOpfFeasible twoBusRadialGrid u pGen qGen ∧
        (∀ p, 0 < twoBusRadialGrid.pLoad 1 p 0) ∧
        (∀ p, 0 < nodalOutActivePower twoBusRadialGrid u 0 p 0) ∧
        ∑ i : Fin 2, ∑ p : Fin 3, twoBusRadialGrid.pLoad i p 0 <
          ∑ i : Fin 2, ∑ p : Fin 3, pGen i p 0 := by
  let uSeq : Fin 2 → Fin 1 → ℂ := fun i _ ↦ if i = 0 then 1 else (19 / 20 : ℂ)
  let pGenSeq : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 3 / 10 else 0
  let qGenSeq : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 3 / 10 else 0
  let u : Fin 2 → Fin 3 → Fin 1 → ℂ := fun i p t ↦ balancedPosSeq (uSeq i t) p
  let pGen : Fin 2 → Fin 3 → Fin 1 → ℝ := fun i _ t ↦ pGenSeq i t
  let qGen : Fin 2 → Fin 3 → Fin 1 → ℝ := fun i _ t ↦ qGenSeq i t
  have hs01 :
      uSeq 0 0 * star (twoBusSeqAdmittance 1 * (uSeq 0 0 - uSeq 1 0)) = ⟨3 / 10, 3 / 10⟩ := by
    apply Complex.ext <;> norm_num [uSeq, twoBusSeqAdmittance]
  have hs10 :
      uSeq 1 0 * star (twoBusSeqAdmittance 1 * (uSeq 1 0 - uSeq 0 0)) =
        ⟨-(57 / 200), -(57 / 200)⟩ := by
    apply Complex.ext <;> norm_num [uSeq, twoBusSeqAdmittance]
  have hs01_re :
      (uSeq 0 0 * star (twoBusSeqAdmittance 1 * (uSeq 0 0 - uSeq 1 0))).re = 3 / 10 := by
    rw [hs01]
  have hs01_im :
      (uSeq 0 0 * star (twoBusSeqAdmittance 1 * (uSeq 0 0 - uSeq 1 0))).im = 3 / 10 := by
    rw [hs01]
  have hs10_re :
      (uSeq 1 0 * star (twoBusSeqAdmittance 1 * (uSeq 1 0 - uSeq 0 0))).re = -(57 / 200) := by
    rw [hs10]
  have hs10_im :
      (uSeq 1 0 * star (twoBusSeqAdmittance 1 * (uSeq 1 0 - uSeq 0 0))).im = -(57 / 200) := by
    rw [hs10]
  have hfeas : IsThreePhaseOpfFeasible twoBusRadialGrid u pGen qGen := by
    refine isThreePhaseOpfFeasible_balancedPosSeq (d := fun _ ↦ twoBusSeqAdmittance)
      twoBusRadialGrid_admittance (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) ?_ ?_ ?_ ?_ ?_
    · intro i t
      fin_cases i <;> fin_cases t <;> norm_num [uSeq]
    · intro i t
      fin_cases i <;> fin_cases t <;> norm_num [twoBusRadialGrid, uSeq, Complex.normSq_apply]
    · intro i t
      fin_cases i <;> fin_cases t
      · simp only [twoBusRadialGrid, pGenSeq, Fin.sum_univ_one]
        rw [hs01_re]
        norm_num
      · simp only [twoBusRadialGrid, pGenSeq, Fin.sum_univ_one]
        rw [hs10_re]
        norm_num
    · intro i t
      fin_cases i <;> fin_cases t
      · simp only [twoBusRadialGrid, qGenSeq, Fin.sum_univ_one]
        rw [hs01_im]
        norm_num
      · simp only [twoBusRadialGrid, qGenSeq, Fin.sum_univ_one]
        rw [hs10_im]
        norm_num
    · intro e t
      fin_cases e; fin_cases t
      rw [isApparentPowerBounded_iff, isApparentPowerBounded_iff]
      simp only [twoBusRadialGrid, Fin.isValue]
      rw [hs01_re, hs01_im, hs10_re, hs10_im]
      constructor <;> norm_num
  refine ⟨u, pGen, qGen, hfeas, ?_, ?_, ?_⟩
  · intro p
    norm_num [twoBusRadialGrid]
  · intro p
    have hbal0 :=
      (isActivePowerBalance_iff twoBusRadialGrid u pGen).mp
        ((isThreePhaseOpfFeasible_iff twoBusRadialGrid u pGen qGen).mp hfeas).2.1 0 p 0
    have hload0 : twoBusRadialGrid.pLoad 0 p 0 = 0 := by simp [twoBusRadialGrid]
    have hgen0 : pGen 0 p 0 = 3 / 10 := by simp [pGen, pGenSeq]
    linarith
  · simp [twoBusRadialGrid, pGen, pGenSeq, Fin.sum_univ_two]
    norm_num

/-- Any voltage profile exceeding a nonnegative upper voltage limit `grid.uMax` at some bus,
phase, and time fails `IsThreePhaseOpfFeasible` regardless of generator dispatch. -/
theorem not_isThreePhaseOpfFeasible_of_uMax_lt {N E T : Type*} [Fintype E] [DecidableEq N]
    {grid : ThreePhaseGrid N E T} (huMin : 0 ≤ grid.uMin) (huMax : 0 ≤ grid.uMax)
    {u : N → Fin 3 → T → ℂ} {pGen qGen : N → Fin 3 → T → ℝ}
    {i : N} {p : Fin 3} {t : T} (hgt : grid.uMax < ‖u i p t‖) :
    ¬ IsThreePhaseOpfFeasible grid u pGen qGen := by
  intro hfeas
  have hvolt := ((isThreePhaseOpfFeasible_iff grid u pGen qGen).mp hfeas).2.2.2.1
  have hle := ((isGridVoltageBounded_iff_norm huMin huMax u).mp hvolt i t p).2
  linarith

/-- Sharpness witness: raising bus `1` voltage of `twoBusRadialGrid` to `6 / 5 > 11 / 10` makes
`IsThreePhaseOpfFeasible` unsatisfiable for every choice of active and reactive generation. -/
theorem not_isThreePhaseOpfFeasible_overvoltage_twoBusRadialGrid
    (pGen qGen : Fin 2 → Fin 3 → Fin 1 → ℝ) :
    ¬ IsThreePhaseOpfFeasible twoBusRadialGrid
      (fun i p _ ↦ balancedPosSeq (![(1 : ℂ), 6 / 5] i) p) pGen qGen := by
  refine not_isThreePhaseOpfFeasible_of_uMax_lt (i := 1) (p := 0) (t := 0)
    (by norm_num [twoBusRadialGrid]) (by norm_num [twoBusRadialGrid]) ?_
  simp only [twoBusRadialGrid, Matrix.cons_val_one, balancedPosSeq_zero]
  norm_num [Complex.norm_div]

end Witnesses

end PaperLib.Optimization.ThreePhasePowerFlow
