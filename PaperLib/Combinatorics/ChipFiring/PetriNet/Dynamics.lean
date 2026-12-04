module

public import PaperLib.Combinatorics.ChipFiring.PetriNet.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Petri Net Dynamics and Delayed Firing Trajectories

Discrete-time state evolution of weighted Petri nets with explicit transition firing durations:

1. **Trajectory predicates**: `IsFiringTrajectory N dt K duration qB qE uNeg uPos` (over
   `k ∈ {0, ..., K - 1}`) and `IsWindowTrajectory` (over `k ∈ {1, ..., K}`), coupling place
   markings `qB`, transition markings `qE`, input firing vectors `uNeg`, output firing vectors
   `uPos`, step duration `dt`, and per-transition integer delays `duration : T → ℕ`.
2. **Zero-duration collapse and steady-state equivalence**: when `duration = 0`, output and
   input firing vectors coincide (`uPos k = uNeg k`), transition markings remain constant
   (`qE k = qE 0`), and under constant place markings and nonzero `dt` over an integral domain,
   the trajectory reduces to `N.incidence *ᵥ uNeg k = 0` (`isFiringTrajectory_duration_zero_iff`,
   `isFiringTrajectory_duration_zero_const_place_iff`).
3. **Telescoping laws and global token invariants**: exact cumulative sums for place and transition
   markings (`place_eq_add_sum`, `transition_eq_add_sum`), global place-plus-transition token
   conservation across arbitrary delayed trajectories (`sum_place_add_sum_transition_eq`), and
   multi-step $P$-invariant conservation (`dotProduct_place_eq_of_isPInvariant`).
4. **Delayed-firing witness**: a concrete `Fin 2` trajectory with positive transition delay
   `duration 0 = 1` exhibiting transient transition storage while conserving total tokens.

## Main definitions

- `PaperLib.PetriNet.IsFiringTrajectory`: zero-indexed discrete-time delayed firing trajectory.
- `PaperLib.PetriNet.IsWindowTrajectory`: one-indexed window trajectory on `Finset.Icc 1 K`.

## Main results

- `PaperLib.PetriNet.isWindowTrajectory_iff_isFiringTrajectory`.
- `PaperLib.PetriNet.isFiringTrajectory_duration_zero_iff`,
  `PaperLib.PetriNet.isFiringTrajectory_duration_zero_const_place_iff`.
- `PaperLib.PetriNet.IsFiringTrajectory.place_eq_add_sum`,
  `PaperLib.PetriNet.IsFiringTrajectory.transition_eq_add_sum`,
  `PaperLib.PetriNet.IsFiringTrajectory.sum_place_add_sum_transition_eq`,
  `PaperLib.PetriNet.IsFiringTrajectory.dotProduct_place_eq_of_isPInvariant`,
  `PaperLib.PetriNet.IsFiringTrajectory.sum_place_eq_of_isPlaceConservative`.
- `PaperLib.PetriNet.exists_delayed_firing_trajectory_fin2`.

## References

- F. D. J. Bowden, *A brief survey and synthesis of the roles of time in petri nets*,
  Mathematical and Computer Modelling **31** (2000), no. 10–12, 55–68,
  DOI: `10.1016/s0895-7177(00)00072-8`.
- L. Ghomri, H. Alla, *Modeling and analysis using hybrid Petri nets*, Nonlinear Analysis:
  Hybrid Systems **1** (2007), no. 2, 141–153, DOI: `10.1016/j.nahs.2006.04.004`.
- D. Angeli, P. De Leenheer, E. D. Sontag, *A Petri net approach to the study of persistence in
  chemical reaction networks*, Mathematical Biosciences **210** (2007), no. 2, 598–618,
  DOI: `10.1016/j.mbs.2007.07.003`.
- A. Berman, R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics **9**, SIAM, 1994, DOI: `10.1137/1.9781611971262`.
- R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.PetriNet

section TrajectoryDefinitions

variable {P T R : Type*} [CommRing R] [Fintype T]

/-- Discrete-time Petri net trajectory over horizon `K` (`k = 0, ..., K - 1`) with time step
`dt` and per-transition firing duration `duration : T → ℕ`. -/
def IsFiringTrajectory (N : PetriNet P T R) (dt : R) (K : ℕ) (duration : T → ℕ)
    (qB : ℕ → P → R) (qE uNeg uPos : ℕ → T → R) : Prop :=
  (∀ k < K, qB (k + 1) = N.stepPlace dt (qB k) (uNeg k) (uPos k)) ∧
  (∀ k < K, qE (k + 1) = stepTransition dt (qE k) (uNeg k) (uPos k)) ∧
  (∀ k < K, ∀ t : T, uPos (k + duration t) t = uNeg k t)

lemma isFiringTrajectory_iff {N : PetriNet P T R} {dt : R} {K : ℕ} {duration : T → ℕ}
    {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R} :
    N.IsFiringTrajectory dt K duration qB qE uNeg uPos ↔
      (∀ k < K, qB (k + 1) = N.stepPlace dt (qB k) (uNeg k) (uPos k)) ∧
      (∀ k < K, qE (k + 1) = stepTransition dt (qE k) (uNeg k) (uPos k)) ∧
      (∀ k < K, ∀ t : T, uPos (k + duration t) t = uNeg k t) := Iff.rfl

/-- Place-marking step projection from `IsFiringTrajectory`. -/
theorem IsFiringTrajectory.place_step {N : PetriNet P T R} {dt : R} {K : ℕ} {duration : T → ℕ}
    {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) {k : ℕ} (hk : k < K) :
    qB (k + 1) = N.stepPlace dt (qB k) (uNeg k) (uPos k) := h.1 k hk

/-- Transition-marking step projection from `IsFiringTrajectory`. -/
theorem IsFiringTrajectory.transition_step {N : PetriNet P T R} {dt : R} {K : ℕ}
    {duration : T → ℕ} {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) {k : ℕ} (hk : k < K) :
    qE (k + 1) = stepTransition dt (qE k) (uNeg k) (uPos k) := h.2.1 k hk

/-- Firing-duration delay projection from `IsFiringTrajectory`. -/
theorem IsFiringTrajectory.duration_eq {N : PetriNet P T R} {dt : R} {K : ℕ} {duration : T → ℕ}
    {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) {k : ℕ} (hk : k < K) (t : T) :
    uPos (k + duration t) t = uNeg k t := h.2.2 k hk t

/-- One-indexed discrete-time Petri net trajectory over `k ∈ Finset.Icc 1 K` (`1 ≤ k ≤ K`). -/
def IsWindowTrajectory (N : PetriNet P T R) (dt : R) (K : ℕ) (duration : T → ℕ)
    (qB : ℕ → P → R) (qE uNeg uPos : ℕ → T → R) : Prop :=
  (∀ k ∈ Finset.Icc 1 K, qB (k + 1) = N.stepPlace dt (qB k) (uNeg k) (uPos k)) ∧
  (∀ k ∈ Finset.Icc 1 K, qE (k + 1) = stepTransition dt (qE k) (uNeg k) (uPos k)) ∧
  (∀ k ∈ Finset.Icc 1 K, ∀ t : T, uPos (k + duration t) t = uNeg k t)

lemma isWindowTrajectory_iff {N : PetriNet P T R} {dt : R} {K : ℕ} {duration : T → ℕ}
    {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R} :
    N.IsWindowTrajectory dt K duration qB qE uNeg uPos ↔
      (∀ k ∈ Finset.Icc 1 K, qB (k + 1) = N.stepPlace dt (qB k) (uNeg k) (uPos k)) ∧
      (∀ k ∈ Finset.Icc 1 K, qE (k + 1) = stepTransition dt (qE k) (uNeg k) (uPos k)) ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ t : T, uPos (k + duration t) t = uNeg k t) := Iff.rfl

private lemma forall_mem_Icc_one_iff_forall_lt {Q : ℕ → Prop} (K : ℕ) :
    (∀ k ∈ Finset.Icc 1 K, Q k) ↔ ∀ k < K, Q (k + 1) := by
  constructor
  · intro h k hk
    exact h (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · intro h k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
    exact h m hkK

/-- Equivalence between `1`-indexed `IsWindowTrajectory` on `1..K` and `0`-indexed
`IsFiringTrajectory` on shifted sequences. -/
theorem isWindowTrajectory_iff_isFiringTrajectory (N : PetriNet P T R) (dt : R) (K : ℕ)
    (duration : T → ℕ) (qB : ℕ → P → R) (qE uNeg uPos : ℕ → T → R) :
    N.IsWindowTrajectory dt K duration qB qE uNeg uPos ↔
      N.IsFiringTrajectory dt K duration (fun k ↦ qB (k + 1)) (fun k ↦ qE (k + 1))
        (fun k ↦ uNeg (k + 1)) (fun k ↦ uPos (k + 1)) := by
  rw [isWindowTrajectory_iff, isFiringTrajectory_iff]
  refine and_congr (forall_mem_Icc_one_iff_forall_lt K) (and_congr
    (forall_mem_Icc_one_iff_forall_lt K) ?_)
  constructor
  · intro h k hk t
    have hk' := h (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩) t
    simpa [Nat.add_right_comm] using hk'
  · intro h k hk t
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
    have hm := h m hkK t
    simpa [Nat.add_right_comm] using hm

end TrajectoryDefinitions

section ZeroDurationAndTelescoping

variable {P T R : Type*} [CommRing R] [Fintype T]

/-- When all transition durations vanish (`∀ t, duration t = 0`), input and output firing vectors
coincide at every active step `k < K`. -/
theorem IsFiringTrajectory.uPos_eq_uNeg_of_duration_zero {N : PetriNet P T R} {dt : R} {K : ℕ}
    {duration : T → ℕ} {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) (hd : ∀ t, duration t = 0)
    {k : ℕ} (hk : k < K) :
    uPos k = uNeg k := by
  ext t
  simpa [hd t] using h.duration_eq hk t

/-- Under vanishing transition durations, transition markings remain constant across the entire
horizon `k ≤ K`. -/
theorem IsFiringTrajectory.transition_eq_init_of_duration_zero {N : PetriNet P T R} {dt : R}
    {K : ℕ} {duration : T → ℕ} {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) (hd : ∀ t, duration t = 0)
    {k : ℕ} (hk : k ≤ K) :
    qE k = qE 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < K := hk
    rw [h.transition_step hm, h.uPos_eq_uNeg_of_duration_zero hd hm, stepTransition_same,
      ih hm.le]

/-- Exact characterization of zero-duration Petri net trajectories: input and output firing vectors
coincide, place markings evolve by `N.incidence *ᵥ uNeg k`, and transition markings remain
constant. -/
theorem isFiringTrajectory_duration_zero_iff (N : PetriNet P T R) (dt : R) (K : ℕ)
    (qB : ℕ → P → R) (qE uNeg uPos : ℕ → T → R) :
    N.IsFiringTrajectory dt K (fun _ ↦ 0) qB qE uNeg uPos ↔
      (∀ k < K, uPos k = uNeg k) ∧
      (∀ k < K, qB (k + 1) = qB k + dt • (N.incidence *ᵥ uNeg k)) ∧
      (∀ k ≤ K, qE k = qE 0) := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ h.uPos_eq_uNeg_of_duration_zero (fun _ ↦ rfl) hk, fun k hk ↦ ?_,
      fun k hk ↦ h.transition_eq_init_of_duration_zero (fun _ ↦ rfl) hk⟩
    rw [h.place_step hk, h.uPos_eq_uNeg_of_duration_zero (fun _ ↦ rfl) hk, stepPlace_same]
  · rintro ⟨hu, hqB, hqE⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk t ↦ ?_⟩
    · rw [hu k hk, stepPlace_same, hqB k hk]
    · rw [hu k hk, stepTransition_same, hqE (k + 1) hk, hqE k hk.le]
    · exact congrFun (hu k hk) t

/-- Steady-state collapse over an integral domain with nonzero step `dt ≠ 0`: a zero-duration
trajectory with constant place markings holds iff `uPos k = uNeg k`, `N.incidence *ᵥ uNeg k = 0`
for all `k < K`, and `qE k = qE 0` for all `k ≤ K`. -/
theorem isFiringTrajectory_duration_zero_const_place_iff [IsDomain R]
    (N : PetriNet P T R) {dt : R} (hdt : dt ≠ 0) (K : ℕ) (qB0 : P → R)
    (qE uNeg uPos : ℕ → T → R) :
    N.IsFiringTrajectory dt K (fun _ ↦ 0) (fun _ ↦ qB0) qE uNeg uPos ↔
      (∀ k < K, uPos k = uNeg k) ∧
      (∀ k < K, N.incidence *ᵥ uNeg k = 0) ∧
      (∀ k ≤ K, qE k = qE 0) := by
  rw [isFiringTrajectory_duration_zero_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦
    imp_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have hsmul : dt • (N.incidence *ᵥ uNeg k) = 0 := by
      have h' := congrArg (fun v ↦ v - qB0) h
      simpa using h'.symm
    exact (smul_eq_zero.mp hsmul).resolve_left hdt
  · intro h
    rw [h, smul_zero, add_zero]

/-- Telescoping cumulative place-marking identity over any horizon `k ≤ K` (including positive
transition durations). -/
theorem IsFiringTrajectory.place_eq_add_sum {N : PetriNet P T R} {dt : R} {K : ℕ}
    {duration : T → ℕ} {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) {k : ℕ} (hk : k ≤ K) :
    qB k = qB 0 + dt • (N.post *ᵥ (∑ j ∈ Finset.range k, uPos j)) -
      dt • (N.pre *ᵥ (∑ j ∈ Finset.range k, uNeg j)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < K := hk
    ext p
    rw [h.place_step hm, ih hm.le, Finset.sum_range_succ, Finset.sum_range_succ,
      mulVec_add, mulVec_add, smul_add, smul_add]
    simp only [stepPlace_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Telescoping cumulative transition-marking identity over any horizon `k ≤ K`. -/
theorem IsFiringTrajectory.transition_eq_add_sum {N : PetriNet P T R} {dt : R} {K : ℕ}
    {duration : T → ℕ} {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) {k : ℕ} (hk : k ≤ K) :
    qE k = qE 0 - dt • (∑ j ∈ Finset.range k, uPos j) +
      dt • (∑ j ∈ Finset.range k, uNeg j) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < K := hk
    ext t
    rw [h.transition_step hm, ih hm.le, Finset.sum_range_succ, Finset.sum_range_succ,
      smul_add, smul_add]
    simp only [stepTransition_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Global place-plus-transition token conservation along any trajectory of a unit-weight Petri
net, valid for all `k ≤ K` and arbitrary transition firing durations. -/
theorem IsFiringTrajectory.sum_place_add_sum_transition_eq [Fintype P]
    {N : PetriNet P T R} (hN : N.IsUnitWeight) {dt : R} {K : ℕ} {duration : T → ℕ}
    {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) {k : ℕ} (hk : k ≤ K) :
    (∑ p : P, qB k p) + (∑ t : T, qE k t) = (∑ p : P, qB 0 p) + (∑ t : T, qE 0 t) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < K := hk
    rw [h.place_step hm, h.transition_step hm,
      sum_stepPlace_add_sum_stepTransition hN dt (qB m) (qE m) (uNeg m) (uPos m), ih hm.le]

/-- Multi-step $P$-invariant conservation along any zero-duration Petri net trajectory. -/
theorem IsFiringTrajectory.dotProduct_place_eq_of_isPInvariant [Fintype P]
    {N : PetriNet P T R} {w : P → R} (hw : N.IsPInvariant w) {dt : R} {K : ℕ}
    {duration : T → ℕ} {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) (hd : ∀ t, duration t = 0)
    {k : ℕ} (hk : k ≤ K) :
    w ⬝ᵥ qB k = w ⬝ᵥ qB 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < K := hk
    rw [h.place_step hm, h.uPos_eq_uNeg_of_duration_zero hd hm,
      dotProduct_stepPlace_eq_of_isPInvariant hw dt (qB m) (uNeg m), ih hm.le]

/-- Multi-step total place-token conservation along any zero-duration trajectory of a
place-conservative Petri net. -/
theorem IsFiringTrajectory.sum_place_eq_of_isPlaceConservative [Fintype P]
    {N : PetriNet P T R} (hN : N.IsPlaceConservative) {dt : R} {K : ℕ} {duration : T → ℕ}
    {qB : ℕ → P → R} {qE uNeg uPos : ℕ → T → R}
    (h : N.IsFiringTrajectory dt K duration qB qE uNeg uPos) (hd : ∀ t, duration t = 0)
    {k : ℕ} (hk : k ≤ K) :
    ∑ p : P, qB k p = ∑ p : P, qB 0 p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < K := hk
    rw [h.place_step hm, h.uPos_eq_uNeg_of_duration_zero hd hm,
      sum_stepPlace_eq_of_isPlaceConservative hN dt (qB m) (uNeg m), ih hm.le]

end ZeroDurationAndTelescoping

section DelayedWitness

private def delayedNetFin2 : PetriNet (Fin 2) (Fin 2) ℝ :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, Matrix.of fun i j ↦ if i = j then 0 else 1⟩

private def delayedDurationFin2 : Fin 2 → ℕ := ![1, 0]

private def delayedUNeg : ℕ → Fin 2 → ℝ
  | 0 => ![2, 0]
  | 1 => ![0, 2]
  | _ => ![0, 0]

private def delayedUPos : ℕ → Fin 2 → ℝ
  | 0 => ![0, 0]
  | 1 => ![2, 2]
  | _ => ![0, 0]

private def delayedQB : ℕ → Fin 2 → ℝ
  | 0 => ![3, 0]
  | 1 => ![2, 0]
  | 2 => ![3, 0]
  | _ => ![3, 0]

private def delayedQE : ℕ → Fin 2 → ℝ
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![0, 0]
  | _ => ![0, 0]

/-- Concrete non-degenerate `Fin 2` delayed-firing witness: a unit-weight Petri net with positive
firing delay `duration 0 = 1` over horizon `K = 3` (`dt = 1 / 2`), where transition `0` holds `1`
unit of transient transition marking at `k = 1` while total place-plus-transition tokens remain
conserved (`= 3`) at every step `k ≤ 3`. -/
theorem exists_delayed_firing_trajectory_fin2 :
    ∃ (N : PetriNet (Fin 2) (Fin 2) ℝ) (duration : Fin 2 → ℕ)
      (qB qE uNeg uPos : ℕ → Fin 2 → ℝ),
      N.IsUnitWeight ∧
      duration 0 = 1 ∧
      N.IsFiringTrajectory (1 / 2 : ℝ) 3 duration qB qE uNeg uPos ∧
      qE 1 0 = 1 ∧
      ∀ k ≤ 3, (∑ p : Fin 2, qB k p) + (∑ t : Fin 2, qE k t) = 3 := by
  refine ⟨delayedNetFin2, delayedDurationFin2, delayedQB, delayedQE, delayedUNeg, delayedUPos,
    ?_, rfl, ?_, ?_, ?_⟩
  · rw [isUnitWeight_iff]
    constructor <;> intro t <;> fin_cases t <;> simp [delayedNetFin2]
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases k with _ | _ | _ | k
      · ext p; (fin_cases p <;>
          simp [delayedNetFin2, delayedQB, delayedUNeg, delayedUPos, stepPlace_apply, mulVec,
            dotProduct]); norm_num
      · ext p; (fin_cases p <;>
          simp [delayedNetFin2, delayedQB, delayedUNeg, delayedUPos, stepPlace_apply, mulVec,
            dotProduct]); norm_num
      · ext p; fin_cases p <;>
          simp [delayedNetFin2, delayedQB, delayedUNeg, delayedUPos, stepPlace_apply, mulVec,
            dotProduct]
      · omega
    · intro k hk
      rcases k with _ | _ | _ | k
      · ext t; fin_cases t <;> simp [delayedQE, delayedUNeg, delayedUPos, stepTransition_apply]
      · ext t; fin_cases t <;> simp [delayedQE, delayedUNeg, delayedUPos, stepTransition_apply]
      · ext t; fin_cases t <;> simp [delayedQE, delayedUNeg, delayedUPos, stepTransition_apply]
      · omega
    · intro k hk t
      rcases k with _ | _ | _ | k <;> fin_cases t <;>
        simp [delayedDurationFin2, delayedUNeg, delayedUPos]
  · simp [delayedQE]
  · intro k hk
    rcases k with _ | _ | _ | k
    · simp [delayedQB, delayedQE]
    · simp [delayedQB, delayedQE]; norm_num
    · simp [delayedQB, delayedQE]
    · simp [delayedQB, delayedQE]

end DelayedWitness

end PaperLib.PetriNet
