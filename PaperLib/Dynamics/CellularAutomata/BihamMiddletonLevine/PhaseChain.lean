module

public import PaperLib.Dynamics.CellularAutomata.BihamMiddletonLevine.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import PaperLib.Dynamics.PeriodicPts.PermOrbit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating Two-Phase Biham–Middleton–Levine Chain

This module develops the half-step alternating two-phase Biham–Middleton–Levine (BML)
deterministic Markov chain on $(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$,
cell-level particle transport and transition counting along half-step trajectories, the
involution and permutation structure on the $2 \times 2$ torus, torus translation and
transpose-color symmetries, cycle periods and velocities, and computable `Fin 162` bridges:

1. **Active particle phase and alternating two-phase chain**: `PaperLib.Dynamics.ParticleType`
   (`type1`, `type2`), `ParticleType.flip`, `ParticleType.toNat`, `ParticleType.equivFinTwo`,
   `PaperLib.Dynamics.card_particleType`, `PaperLib.Dynamics.BMLPhaseState`,
   `PaperLib.Dynamics.phaseStep`, `PaperLib.Dynamics.phaseUpdateMap`,
   `PaperLib.Dynamics.phaseFlipMap`, and `PaperLib.Dynamics.IsRecurrentPhaseState`
   (`even_of_phaseStep_iterate_eq_self`).
2. **Cell-level transport and transition counting**: `PaperLib.Dynamics.phaseCellMap`,
   `PaperLib.Dynamics.phaseCellMoved`, `PaperLib.Dynamics.phaseParticlePos`,
   `PaperLib.Dynamics.phaseParticleMoves`, `PaperLib.Dynamics.phaseMoveEquiv`,
   `PaperLib.Dynamics.phaseMoveCount`, `PaperLib.Dynamics.trajectoryMoveCount`,
   `PaperLib.Dynamics.phaseStep_phaseCellMap`,
   `PaperLib.Dynamics.phaseStep_iterate_phaseParticlePos`, and
   `PaperLib.Dynamics.sum_phaseParticleMoves_eq_trajectoryMoveCount`.
3. **2 × 2 involution structure, recurrence, and `Fin 162` encoding**:
   `PaperLib.Dynamics.horizStep_involutive_two`, `PaperLib.Dynamics.vertStep_involutive_two`,
   `PaperLib.Dynamics.phasePermTwoByTwo`, `PaperLib.Dynamics.isRecurrentPhaseState_twoByTwo`,
   `PaperLib.Dynamics.bmlPhaseTwoByTwoEquiv : BMLPhaseState 2 2 ≃ Fin 162`,
   `PaperLib.Dynamics.card_bmlPhaseState_twoByTwo`,
   `PaperLib.Dynamics.exists_not_injective_horizStep_three`, and
   `PaperLib.Dynamics.exists_not_injective_vertStep_three`.
4. **Translation equivariance and transpose-color duality**: `PaperLib.Dynamics.shiftHoriz`,
   `PaperLib.Dynamics.shiftVert`, `PaperLib.Dynamics.BMLCell.dual`,
   `PaperLib.Dynamics.transposeDual`, and
   `PaperLib.Dynamics.detStep_transposeDual_detStep_twoByTwo`.
5. **Cycle periods, velocities, and computable `Nat` code bridges**:
   `PaperLib.Dynamics.cyclePeriod`, `PaperLib.Dynamics.cycleMoveCount`,
   `PaperLib.Dynamics.cycleVelocity`, `PaperLib.Dynamics.sectorEnsembleVelocity`,
   `PaperLib.Dynamics.phaseStepCode`, `PaperLib.Dynamics.totalCountCode`,
   `PaperLib.Dynamics.moveCountCode`, and `PaperLib.Dynamics.phasePermTwoByTwo_pow_24`.
-/

public section

namespace PaperLib.Dynamics

/-! ### Active Particle Phase and Alternating Two-Phase Chain -/

section PhaseChain

/-- Active particle species in the alternating two-phase BML Markov chain: `type1` denotes
eastbound row-moving particles and `type2` denotes southbound column-moving particles. -/
inductive ParticleType : Type
  | type1 : ParticleType
  | type2 : ParticleType
  deriving DecidableEq, Inhabited, Repr

namespace ParticleType

/-- Toggle between horizontal (`type1`) and vertical (`type2`) active particle phases. -/
@[expose] def flip : ParticleType → ParticleType
  | .type1 => .type2
  | .type2 => .type1

@[simp] theorem flip_type1 : ParticleType.type1.flip = .type2 := rfl

@[simp] theorem flip_type2 : ParticleType.type2.flip = .type1 := rfl

@[simp] theorem flip_flip (s : ParticleType) : s.flip.flip = s := by cases s <;> rfl

theorem flip_ne_self (s : ParticleType) : s.flip ≠ s := by cases s <;> decide

/-- Canonical natural-number encoding of `ParticleType`: `type1 ↦ 0`, `type2 ↦ 1`. -/
@[expose] def toNat : ParticleType → ℕ
  | .type1 => 0
  | .type2 => 1

@[simp] theorem toNat_type1 : ParticleType.type1.toNat = 0 := rfl

@[simp] theorem toNat_type2 : ParticleType.type2.toNat = 1 := rfl

theorem toNat_lt (s : ParticleType) : s.toNat < 2 := by cases s <;> decide

theorem toNat_injective : Function.Injective ParticleType.toNat := by
  intro a b h; cases a <;> cases b <;> simp_all [toNat]

@[simp] theorem toNat_inj {a b : ParticleType} : a.toNat = b.toNat ↔ a = b :=
  toNat_injective.eq_iff

/-- Equivalence between `ParticleType` and `Fin 2` via `ParticleType.toNat`. -/
@[expose] def equivFinTwo : ParticleType ≃ Fin 2 where
  toFun s := ⟨s.toNat, s.toNat_lt⟩
  invFun
    | ⟨0, _⟩ => .type1
    | ⟨1, _⟩ => .type2
  left_inv s := by cases s <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

@[simp] theorem equivFinTwo_apply (s : ParticleType) :
    s.equivFinTwo = ⟨s.toNat, s.toNat_lt⟩ := rfl

@[simp] theorem equivFinTwo_symm_zero : ParticleType.equivFinTwo.symm 0 = .type1 := rfl

@[simp] theorem equivFinTwo_symm_one : ParticleType.equivFinTwo.symm 1 = .type2 := rfl

instance instFintype : Fintype ParticleType := Fintype.ofEquiv (Fin 2) equivFinTwo.symm

end ParticleType

/-- The two-element active phase alphabet `ParticleType` has cardinality `2`. -/
@[simp] theorem card_particleType : Fintype.card ParticleType = 2 :=
  Fintype.card_congr ParticleType.equivFinTwo

/-- State space of the alternating two-phase BML chain on `N₁ × N₂`, pairing a lattice
configuration `X : BMLConfig N₁ N₂` with the active particle phase `s : ParticleType`. -/
abbrev BMLPhaseState (N₁ N₂ : ℕ) : Type := BMLConfig N₁ N₂ × ParticleType

/-- Deterministic alternating half-step transition map on `BMLPhaseState N₁ N₂`. -/
@[expose] def phaseStep {N₁ N₂ : ℕ} : BMLPhaseState N₁ N₂ → BMLPhaseState N₁ N₂
  | (X, .type1) => (horizStep X, .type2)
  | (U, .type2) => (vertStep U, .type1)

/-- Definitional unfolding of `phaseStep`. -/
theorem phaseStep_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    phaseStep st =
      match st with
      | (X, .type1) => (horizStep X, .type2)
      | (U, .type2) => (vertStep U, .type1) := rfl

@[simp] theorem phaseStep_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    phaseStep (X, .type1) = (horizStep X, .type2) := rfl

@[simp] theorem phaseStep_type2 {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    phaseStep (U, .type2) = (vertStep U, .type1) := rfl

@[simp] theorem phaseStep_snd {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    (phaseStep st).2 = st.2.flip := by rcases st with ⟨X, s⟩; cases s <;> rfl

/-- Two half-steps starting from `(X, .type1)` realize one full deterministic step `detStep X`. -/
@[simp] theorem phaseStep_two_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    phaseStep^[2] (X, .type1) = (detStep X, .type1) := rfl

/-- Two half-steps starting from `(U, .type2)` realize `horizStep (vertStep U)`. -/
@[simp] theorem phaseStep_two_type2 {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    phaseStep^[2] (U, .type2) = (horizStep (vertStep U), .type2) := rfl

/-- Even iterates `phaseStep^[2 * k]` starting from `(X, .type1)` agree with
`(detStep^[k] X, .type1)`. -/
theorem phaseStep_two_mul_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (k : ℕ) :
    phaseStep^[2 * k] (X, .type1) = (detStep^[k] X, .type1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, phaseStep_two_type1,
      ← Function.iterate_succ_apply' detStep k X]

/-- Configuration-update half-step map fixing the active phase coordinate. -/
@[expose] def phaseUpdateMap {N₁ N₂ : ℕ} : BMLPhaseState N₁ N₂ → BMLPhaseState N₁ N₂
  | (X, .type1) => (horizStep X, .type1)
  | (U, .type2) => (vertStep U, .type2)

/-- Definitional unfolding of `phaseUpdateMap`. -/
theorem phaseUpdateMap_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    phaseUpdateMap st =
      match st with
      | (X, .type1) => (horizStep X, .type1)
      | (U, .type2) => (vertStep U, .type2) := rfl

@[simp] theorem phaseUpdateMap_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    phaseUpdateMap (X, .type1) = (horizStep X, .type1) := rfl

@[simp] theorem phaseUpdateMap_type2 {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    phaseUpdateMap (U, .type2) = (vertStep U, .type2) := rfl

/-- Active-phase flip map on `BMLPhaseState N₁ N₂`. -/
@[expose] def phaseFlipMap {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) : BMLPhaseState N₁ N₂ :=
  (st.1, st.2.flip)

/-- Definitional unfolding of `phaseFlipMap`. -/
theorem phaseFlipMap_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    phaseFlipMap st = (st.1, st.2.flip) := rfl

@[simp] theorem phaseFlipMap_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (s : ParticleType) :
    phaseFlipMap (X, s) = (X, s.flip) := rfl

/-- `phaseFlipMap` is an involution on `BMLPhaseState N₁ N₂`. -/
theorem phaseFlipMap_involutive {N₁ N₂ : ℕ} :
    Function.Involutive (phaseFlipMap : BMLPhaseState N₁ N₂ → BMLPhaseState N₁ N₂) := by
  rintro ⟨X, s⟩; simp

/-- Factorization `phaseStep = phaseFlipMap ∘ phaseUpdateMap`. -/
theorem phaseStep_eq_phaseFlipMap_comp_phaseUpdateMap {N₁ N₂ : ℕ}
    (st : BMLPhaseState N₁ N₂) : phaseStep st = phaseFlipMap (phaseUpdateMap st) := by
  rcases st with ⟨X, s⟩; cases s <;> rfl

/-- A phase state `st : BMLPhaseState N₁ N₂` is recurrent under `phaseStep` if some positive
iterate returns to `st`. -/
@[expose] def IsRecurrentPhaseState {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) : Prop :=
  ∃ t > 0, phaseStep^[t] st = st

/-- Definitional unfolding of `IsRecurrentPhaseState`. -/
theorem isRecurrentPhaseState_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    IsRecurrentPhaseState st ↔ ∃ t > 0, phaseStep^[t] st = st := Iff.rfl

private theorem phaseStep_iterate_snd {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) (t : ℕ) :
    (phaseStep^[t] st).2 = if t % 2 = 0 then st.2 else st.2.flip := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', phaseStep_snd, ih]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega

/-- Every return time `t` of `phaseStep^[t] st = st` is even because each half-step flips
the active particle phase. -/
theorem even_of_phaseStep_iterate_eq_self {N₁ N₂ : ℕ} {st : BMLPhaseState N₁ N₂} {t : ℕ}
    (ht : phaseStep^[t] st = st) : Even t := by
  have hsnd : (phaseStep^[t] st).2 = st.2 := congrArg Prod.snd ht
  rw [phaseStep_iterate_snd] at hsnd
  split_ifs at hsnd with hmod
  · exact ⟨t / 2, by omega⟩
  · exact absurd hsnd st.2.flip_ne_self

end PhaseChain

/-! ### Cell-Level Particle Transport and Transition Counting -/

section CellTransport

/-- Single-half-step cell transport map on `ZMod N₁ × ZMod N₂`: advances an active particle
(`east` during `.type1`, `south` during `.type2`) by one unit if its target neighbor is `.empty`,
and leaves all other cells fixed. -/
@[expose] def phaseCellMap {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    ZMod N₁ × ZMod N₂ → ZMod N₁ × ZMod N₂ := fun p =>
  match st.2 with
  | .type1 => if st.1 p.1 p.2 = .east ∧ st.1 p.1 (p.2 + 1) = .empty then (p.1, p.2 + 1) else p
  | .type2 => if st.1 p.1 p.2 = .south ∧ st.1 (p.1 + 1) p.2 = .empty then (p.1 + 1, p.2) else p

/-- Definitional unfolding of `phaseCellMap`. -/
theorem phaseCellMap_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    phaseCellMap st p =
      match st.2 with
      | .type1 =>
        if st.1 p.1 p.2 = .east ∧ st.1 p.1 (p.2 + 1) = .empty then (p.1, p.2 + 1) else p
      | .type2 =>
        if st.1 p.1 p.2 = .south ∧ st.1 (p.1 + 1) p.2 = .empty then (p.1 + 1, p.2) else p := rfl

@[simp] theorem phaseCellMap_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    phaseCellMap (X, .type1) p =
      if X p.1 p.2 = .east ∧ X p.1 (p.2 + 1) = .empty then (p.1, p.2 + 1) else p := rfl

@[simp] theorem phaseCellMap_type2 {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    phaseCellMap (U, .type2) p =
      if U p.1 p.2 = .south ∧ U (p.1 + 1) p.2 = .empty then (p.1 + 1, p.2) else p := rfl

/-- Boolean indicator testing whether an active particle at `p` advances during `phaseStep st`. -/
@[expose] def phaseCellMoved {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) : Bool :=
  match st.2 with
  | .type1 => decide (st.1 p.1 p.2 = .east ∧ st.1 p.1 (p.2 + 1) = .empty)
  | .type2 => decide (st.1 p.1 p.2 = .south ∧ st.1 (p.1 + 1) p.2 = .empty)

/-- Definitional unfolding of `phaseCellMoved`. -/
theorem phaseCellMoved_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    phaseCellMoved st p =
      match st.2 with
      | .type1 => decide (st.1 p.1 p.2 = .east ∧ st.1 p.1 (p.2 + 1) = .empty)
      | .type2 => decide (st.1 p.1 p.2 = .south ∧ st.1 (p.1 + 1) p.2 = .empty) := rfl

@[simp] theorem phaseCellMoved_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    phaseCellMoved (X, .type1) p = decide (X p.1 p.2 = .east ∧ X p.1 (p.2 + 1) = .empty) := rfl

@[simp] theorem phaseCellMoved_type2 {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    phaseCellMoved (U, .type2) p = decide (U p.1 p.2 = .south ∧ U (p.1 + 1) p.2 = .empty) := rfl

theorem phaseCellMoved_eq_true_iff {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) :
    phaseCellMoved st p = true ↔
      (st.2 = .type1 ∧ st.1 p.1 p.2 = .east ∧ st.1 p.1 (p.2 + 1) = .empty) ∨
        (st.2 = .type2 ∧ st.1 p.1 p.2 = .south ∧ st.1 (p.1 + 1) p.2 = .empty) := by
  rcases st with ⟨X, s⟩; cases s <;> simp

private theorem ne_empty_of_phaseCellMoved {N₁ N₂ : ℕ} {st : BMLPhaseState N₁ N₂}
    {p : ZMod N₁ × ZMod N₂} (h : phaseCellMoved st p = true) : st.1 p.1 p.2 ≠ .empty := by
  rcases (phaseCellMoved_eq_true_iff st p).mp h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp [h1]

/-- Tracked lattice position after `k` half-steps of a particle initially at `p` in `st`. -/
@[expose] def phaseParticlePos {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) : ℕ → ZMod N₁ × ZMod N₂
  | 0 => p
  | k + 1 => phaseCellMap (phaseStep^[k] st) (phaseParticlePos st p k)

@[simp] theorem phaseParticlePos_zero {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) : phaseParticlePos st p 0 = p := rfl

@[simp] theorem phaseParticlePos_succ {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) (k : ℕ) :
    phaseParticlePos st p (k + 1) = phaseCellMap (phaseStep^[k] st) (phaseParticlePos st p k) := rfl

/-- Number of half-step transitions made over `T` half-steps by a particle starting at `p`. -/
@[expose] def phaseParticleMoves {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) (T : ℕ) : ℕ :=
  ∑ k ∈ Finset.range T,
    if phaseCellMoved (phaseStep^[k] st) (phaseParticlePos st p k) then 1 else 0

/-- Definitional unfolding of `phaseParticleMoves`. -/
theorem phaseParticleMoves_def {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) (T : ℕ) :
    phaseParticleMoves st p T =
      ∑ k ∈ Finset.range T,
        if phaseCellMoved (phaseStep^[k] st) (phaseParticlePos st p k) then 1 else 0 := rfl

@[simp] theorem phaseParticleMoves_zero {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) : phaseParticleMoves st p 0 = 0 := rfl

/-- Lattice involution pairing each moving active particle with its vacated destination site
during `phaseStep st`. -/
@[expose] def phaseMoveEquiv {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    (ZMod N₁ × ZMod N₂) ≃ (ZMod N₁ × ZMod N₂) :=
  match st with
  | (X, .type1) => horizMoveEquiv X
  | (U, .type2) => vertMoveEquiv U

@[simp] theorem phaseMoveEquiv_type1 {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    phaseMoveEquiv (X, .type1) = horizMoveEquiv X := rfl

@[simp] theorem phaseMoveEquiv_type2 {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    phaseMoveEquiv (U, .type2) = vertMoveEquiv U := rfl

/-- Exact cell-value transport along `phaseMoveEquiv st` under `phaseStep st`. -/
theorem phaseStep_phaseMoveEquiv {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) :
    (phaseStep st).1 (phaseMoveEquiv st p).1 (phaseMoveEquiv st p).2 = st.1 p.1 p.2 := by
  rcases st with ⟨X, s⟩
  cases s
  · exact horizStep_horizMoveEquiv X p
  · exact vertStep_vertMoveEquiv X p

/-- On every occupied site `p` (`st.1 p.1 p.2 ≠ .empty`), `phaseCellMap st p` coincides with
`phaseMoveEquiv st p`. -/
theorem phaseCellMap_eq_phaseMoveEquiv_of_ne_empty {N₁ N₂ : ℕ}
    (st : BMLPhaseState N₁ N₂) {p : ZMod N₁ × ZMod N₂} (hp : st.1 p.1 p.2 ≠ .empty) :
    phaseCellMap st p = phaseMoveEquiv st p := by
  rcases st with ⟨X, s⟩
  cases s
  · simp only [phaseCellMap_type1, phaseMoveEquiv_type1, horizMoveEquiv_apply]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2.1 hp
    · rfl
  · simp only [phaseCellMap_type2, phaseMoveEquiv_type2, vertMoveEquiv_apply]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2.1 hp
    · rfl

/-- Particle identity preservation across a single half-step: for any occupied site `p`, the cell
state at `phaseCellMap st p` after `phaseStep st` equals the initial cell state at `p`. -/
theorem phaseStep_phaseCellMap {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    {p : ZMod N₁ × ZMod N₂} (hp : st.1 p.1 p.2 ≠ .empty) :
    (phaseStep st).1 (phaseCellMap st p).1 (phaseCellMap st p).2 = st.1 p.1 p.2 := by
  rw [phaseCellMap_eq_phaseMoveEquiv_of_ne_empty st hp]
  exact phaseStep_phaseMoveEquiv st p

/-- Particle identity preservation along arbitrary half-step trajectories
`phaseParticlePos st p k`. -/
theorem phaseStep_iterate_phaseParticlePos {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂)
    {p : ZMod N₁ × ZMod N₂} (hp : st.1 p.1 p.2 ≠ .empty) (k : ℕ) :
    (phaseStep^[k] st).1 (phaseParticlePos st p k).1 (phaseParticlePos st p k).2 =
      st.1 p.1 p.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', phaseParticlePos_succ]
    have hk : (phaseStep^[k] st).1 (phaseParticlePos st p k).1
        (phaseParticlePos st p k).2 ≠ .empty := by rw [ih]; exact hp
    exact (phaseStep_phaseCellMap (phaseStep^[k] st) hk).trans ih

/-- Total number of active particles that advance during the single half-step `phaseStep st`. -/
@[expose] def phaseMoveCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (st : BMLPhaseState N₁ N₂) : ℕ :=
  (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => phaseCellMoved st p = true).card

/-- Definitional unfolding of `phaseMoveCount`. -/
theorem phaseMoveCount_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (st : BMLPhaseState N₁ N₂) :
    phaseMoveCount st =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => phaseCellMoved st p = true).card := rfl

/-- Total half-step particle displacements along the `T`-step trajectory starting from `st`. -/
@[expose] def trajectoryMoveCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (st : BMLPhaseState N₁ N₂) (T : ℕ) : ℕ :=
  ∑ k ∈ Finset.range T, phaseMoveCount (phaseStep^[k] st)

/-- Definitional unfolding of `trajectoryMoveCount`. -/
theorem trajectoryMoveCount_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (st : BMLPhaseState N₁ N₂) (T : ℕ) :
    trajectoryMoveCount st T = ∑ k ∈ Finset.range T, phaseMoveCount (phaseStep^[k] st) := rfl

private def phaseTrajectoryEquiv {N₁ N₂ : ℕ} (st : BMLPhaseState N₁ N₂) :
    ℕ → (ZMod N₁ × ZMod N₂) ≃ (ZMod N₁ × ZMod N₂)
  | 0 => Equiv.refl _
  | k + 1 => (phaseTrajectoryEquiv st k).trans (phaseMoveEquiv (phaseStep^[k] st))

private theorem phaseStep_iterate_phaseTrajectoryEquiv {N₁ N₂ : ℕ}
    (st : BMLPhaseState N₁ N₂) (k : ℕ) (p : ZMod N₁ × ZMod N₂) :
    (phaseStep^[k] st).1 (phaseTrajectoryEquiv st k p).1
        (phaseTrajectoryEquiv st k p).2 = st.1 p.1 p.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', phaseTrajectoryEquiv, Equiv.trans_apply]
    exact (phaseStep_phaseMoveEquiv (phaseStep^[k] st) _).trans ih

private theorem phaseParticlePos_eq_phaseTrajectoryEquiv {N₁ N₂ : ℕ}
    (st : BMLPhaseState N₁ N₂) {p : ZMod N₁ × ZMod N₂} (hp : st.1 p.1 p.2 ≠ .empty)
    (k : ℕ) : phaseParticlePos st p k = phaseTrajectoryEquiv st k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [phaseParticlePos_succ, ih, phaseTrajectoryEquiv, Equiv.trans_apply]
    refine phaseCellMap_eq_phaseMoveEquiv_of_ne_empty (phaseStep^[k] st) ?_
    rw [phaseStep_iterate_phaseTrajectoryEquiv]; exact hp

/-- Summing individual particle move counts `phaseParticleMoves` over all initially occupied sites
equals the total trajectory displacement `trajectoryMoveCount`. -/
theorem sum_phaseParticleMoves_eq_trajectoryMoveCount {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (st : BMLPhaseState N₁ N₂) (T : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : ZMod N₁ × ZMod N₂ => st.1 p.1 p.2 ≠ .empty),
        phaseParticleMoves st p T =
      trajectoryMoveCount st T := by
  simp only [phaseParticleMoves, trajectoryMoveCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub :
      ∑ p ∈ Finset.univ.filter (fun p : ZMod N₁ × ZMod N₂ => st.1 p.1 p.2 ≠ .empty),
          (if phaseCellMoved (phaseStep^[k] st) (phaseParticlePos st p k) then 1 else 0) =
        ∑ q ∈ Finset.univ.filter
            (fun q : ZMod N₁ × ZMod N₂ => (phaseStep^[k] st).1 q.1 q.2 ≠ .empty),
          (if phaseCellMoved (phaseStep^[k] st) q then 1 else 0) := by
    refine Finset.sum_bij (fun p _ => phaseTrajectoryEquiv st k p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, by rw [phaseStep_iterate_phaseTrajectoryEquiv]; exact hp.2⟩
    · intro p₁ _ p₂ _ h
      exact (phaseTrajectoryEquiv st k).injective h
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(phaseTrajectoryEquiv st k).symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (phaseTrajectoryEquiv st k).apply_symm_apply q⟩
      have hval := phaseStep_iterate_phaseTrajectoryEquiv st k ((phaseTrajectoryEquiv st k).symm q)
      rw [(phaseTrajectoryEquiv st k).apply_symm_apply] at hval
      rw [← hval]; exact hq.2
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [phaseParticlePos_eq_phaseTrajectoryEquiv st hp.2 k]
  rw [hsub, phaseMoveCount, Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hmov : phaseCellMoved (phaseStep^[k] st) q = true
  · simp [hmov, ne_empty_of_phaseCellMoved hmov]
  · simp [hmov]

end CellTransport

/-! ### 2 × 2 Involution Structure, Recurrence, and Fin 162 Equivalence -/

section TwoByTwoStructure

private theorem zmod2_zero_sub_one : (0 : ZMod 2) - 1 = 1 := rfl

private theorem zmod2_zero_add_one : (0 : ZMod 2) + 1 = 1 := rfl

private theorem zmod2_one_sub_one : (1 : ZMod 2) - 1 = 0 := rfl

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private theorem horizStep_two_aux (a b : BMLCell) :
    (match (match a with
        | .empty => if b = BMLCell.east then BMLCell.east else BMLCell.empty
        | .east => if b = BMLCell.empty then BMLCell.empty else BMLCell.east
        | .south => BMLCell.south) with
      | .empty => if (match b with
          | .empty => if a = BMLCell.east then BMLCell.east else BMLCell.empty
          | .east => if a = BMLCell.empty then BMLCell.empty else BMLCell.east
          | .south => BMLCell.south) = BMLCell.east then BMLCell.east else BMLCell.empty
      | .east => if (match b with
          | .empty => if a = BMLCell.east then BMLCell.east else BMLCell.empty
          | .east => if a = BMLCell.empty then BMLCell.empty else BMLCell.east
          | .south => BMLCell.south) = BMLCell.empty then BMLCell.empty else BMLCell.east
      | .south => BMLCell.south) = a := by
  cases a <;> cases b <;> rfl

private theorem vertStep_two_aux (a b : BMLCell) :
    (match (match a with
        | .empty => if b = BMLCell.south then BMLCell.south else BMLCell.empty
        | .east => BMLCell.east
        | .south => if b = BMLCell.empty then BMLCell.empty else BMLCell.south) with
      | .empty => if (match b with
          | .empty => if a = BMLCell.south then BMLCell.south else BMLCell.empty
          | .east => BMLCell.east
          | .south => if a = BMLCell.empty then BMLCell.empty else BMLCell.south) = BMLCell.south
        then BMLCell.south else BMLCell.empty
      | .east => BMLCell.east
      | .south => if (match b with
          | .empty => if a = BMLCell.south then BMLCell.south else BMLCell.empty
          | .east => BMLCell.east
          | .south => if a = BMLCell.empty then BMLCell.empty else BMLCell.south) = BMLCell.empty
        then BMLCell.empty else BMLCell.south) = a := by
  cases a <;> cases b <;> rfl

/-- On any `N₁ × 2` torus, the horizontal half-step `horizStep` is an involution. -/
theorem horizStep_involutive_two {N₁ : ℕ} (X : BMLConfig N₁ 2) :
    horizStep (horizStep X) = X := by
  ext i j
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hj with rfl | rfl <;>
    rw [horizStep_apply, horizStep_apply, horizStep_apply] <;>
    simp only [zmod2_zero_sub_one, zmod2_zero_add_one, zmod2_one_sub_one, zmod2_one_add_one]
  · exact horizStep_two_aux (X i 0) (X i 1)
  · exact horizStep_two_aux (X i 1) (X i 0)

/-- On any `2 × N₂` torus, the vertical half-step `vertStep` is an involution. -/
theorem vertStep_involutive_two {N₂ : ℕ} (U : BMLConfig 2 N₂) :
    vertStep (vertStep U) = U := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl <;>
    rw [vertStep_apply, vertStep_apply, vertStep_apply] <;>
    simp only [zmod2_zero_sub_one, zmod2_zero_add_one, zmod2_one_sub_one, zmod2_one_add_one]
  · exact vertStep_two_aux (U 0 j) (U 1 j)
  · exact vertStep_two_aux (U 1 j) (U 0 j)

/-- On `BMLPhaseState 2 2`, `phaseUpdateMap` is an involution. -/
theorem phaseUpdateMap_involutive_twoByTwo :
    Function.Involutive (phaseUpdateMap : BMLPhaseState 2 2 → BMLPhaseState 2 2) := by
  rintro ⟨X, s⟩; cases s
  · simp [horizStep_involutive_two]
  · simp [vertStep_involutive_two]

/-- The alternating half-step map `phaseStep` on `BMLPhaseState 2 2` is a permutation. -/
def phasePermTwoByTwo : Equiv.Perm (BMLPhaseState 2 2) where
  toFun := phaseStep
  invFun
    | (X, .type1) => (vertStep X, .type2)
    | (U, .type2) => (horizStep U, .type1)
  left_inv
    | (X, .type1) => by simp [horizStep_involutive_two]
    | (U, .type2) => by simp [vertStep_involutive_two]
  right_inv
    | (X, .type1) => by simp [vertStep_involutive_two]
    | (U, .type2) => by simp [horizStep_involutive_two]

@[simp] theorem phasePermTwoByTwo_apply (st : BMLPhaseState 2 2) :
    phasePermTwoByTwo st = phaseStep st := by rfl

@[simp] theorem phasePermTwoByTwo_symm_type1 (X : BMLConfig 2 2) :
    phasePermTwoByTwo.symm (X, .type1) = (vertStep X, .type2) := by rfl

@[simp] theorem phasePermTwoByTwo_symm_type2 (U : BMLConfig 2 2) :
    phasePermTwoByTwo.symm (U, .type2) = (horizStep U, .type1) := by rfl

/-- Every state `st : BMLPhaseState 2 2` is recurrent under `phaseStep`. -/
theorem isRecurrentPhaseState_twoByTwo (st : BMLPhaseState 2 2) :
    IsRecurrentPhaseState st := by
  obtain ⟨t, ht_pos, ht_eq⟩ :=
    Equiv.Perm.exists_pos_nat_pow_eq_self_of_finite phasePermTwoByTwo st
  rw [Equiv.Perm.coe_pow] at ht_eq
  exact ⟨t, ht_pos, ht_eq⟩

private abbrev CellQuad := BMLCell × BMLCell × BMLCell × BMLCell

private abbrev cellOfNat : ℕ → BMLCell
  | 0 => .empty | 1 => .east | _ => .south

private abbrev phaseOfNat : ℕ → ParticleType
  | 0 => .type1 | _ => .type2

private def encodeStateQuad : CellQuad × ParticleType → ℕ
  | ((a, b, c, d), s) =>
    a.toNat + 3 * b.toNat + 9 * c.toNat + 27 * d.toNat + 81 * s.toNat

private def decodeStateQuad (n : ℕ) : CellQuad × ParticleType :=
  ( (cellOfNat (n % 3), cellOfNat ((n / 3) % 3),
      cellOfNat ((n / 9) % 3), cellOfNat ((n / 27) % 3)),
    phaseOfNat (n / 81) )

private theorem decodeStateQuad_encodeStateQuad (qs : CellQuad × ParticleType) :
    decodeStateQuad (encodeStateQuad qs) = qs := by
  rcases qs with ⟨⟨a, b, c, d⟩, s⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> rfl

/-- Explicit computable equivalence between `BMLPhaseState 2 2` and `Fin 162`. -/
def bmlPhaseTwoByTwoEquiv : BMLPhaseState 2 2 ≃ Fin 162 where
  toFun st :=
    ⟨ (st.1 0 0).toNat + 3 * (st.1 0 1).toNat + 9 * (st.1 1 0).toNat +
        27 * (st.1 1 1).toNat + 81 * st.2.toNat,
      by
        have h00 := (st.1 0 0).toNat_lt
        have h01 := (st.1 0 1).toNat_lt
        have h10 := (st.1 1 0).toNat_lt
        have h11 := (st.1 1 1).toNat_lt
        have hs := st.2.toNat_lt
        omega ⟩
  invFun n :=
    ( Matrix.of fun i j : ZMod 2 =>
        match i.val, j.val with
        | 0, 0 => match n.1 % 3 with | 0 => .empty | 1 => .east | _ => .south
        | 0, 1 => match (n.1 / 3) % 3 with | 0 => .empty | 1 => .east | _ => .south
        | 1, 0 => match (n.1 / 9) % 3 with | 0 => .empty | 1 => .east | _ => .south
        | _, _ => match (n.1 / 27) % 3 with | 0 => .empty | 1 => .east | _ => .south,
      match n.1 / 81 with | 0 => .type1 | _ => .type2 )
  left_inv
    | (X, s) => by
      have hdec := decodeStateQuad_encodeStateQuad ((X 0 0, X 0 1, X 1 0, X 1 1), s)
      have h00 :
          (match (encodeStateQuad ((X 0 0, X 0 1, X 1 0, X 1 1), s)) % 3 with
            | 0 => .empty | 1 => .east | _ => .south) = X 0 0 :=
        congrArg (fun x => x.1.1) hdec
      have h01 :
          (match ((encodeStateQuad ((X 0 0, X 0 1, X 1 0, X 1 1), s)) / 3) % 3 with
            | 0 => .empty | 1 => .east | _ => .south) = X 0 1 :=
        congrArg (fun x => x.1.2.1) hdec
      have h10 :
          (match ((encodeStateQuad ((X 0 0, X 0 1, X 1 0, X 1 1), s)) / 9) % 3 with
            | 0 => .empty | 1 => .east | _ => .south) = X 1 0 :=
        congrArg (fun x => x.1.2.2.1) hdec
      have h11 :
          (match ((encodeStateQuad ((X 0 0, X 0 1, X 1 0, X 1 1), s)) / 27) % 3 with
            | 0 => .empty | 1 => .east | _ => .south) = X 1 1 :=
        congrArg (fun x => x.1.2.2.2) hdec
      have hs :
          (match (encodeStateQuad ((X 0 0, X 0 1, X 1 0, X 1 1), s)) / 81 with
            | 0 => .type1 | _ => .type2) = s :=
        congrArg Prod.snd hdec
      refine Prod.ext ?_ hs
      ext i j; fin_cases i <;> fin_cases j <;> assumption
  right_inv n := by fin_cases n <;> rfl

@[simp] theorem bmlPhaseTwoByTwoEquiv_apply (st : BMLPhaseState 2 2) :
    (bmlPhaseTwoByTwoEquiv st : ℕ) =
      (st.1 0 0).toNat + 3 * (st.1 0 1).toNat + 9 * (st.1 1 0).toNat +
        27 * (st.1 1 1).toNat + 81 * st.2.toNat := by rfl

@[simp] theorem bmlPhaseTwoByTwoEquiv_symm_apply (n : Fin 162) :
    bmlPhaseTwoByTwoEquiv.symm n =
      ( Matrix.of fun i j : ZMod 2 =>
          match i.val, j.val with
          | 0, 0 => match n.1 % 3 with | 0 => .empty | 1 => .east | _ => .south
          | 0, 1 => match (n.1 / 3) % 3 with | 0 => .empty | 1 => .east | _ => .south
          | 1, 0 => match (n.1 / 9) % 3 with | 0 => .empty | 1 => .east | _ => .south
          | _, _ => match (n.1 / 27) % 3 with | 0 => .empty | 1 => .east | _ => .south,
        match n.1 / 81 with | 0 => .type1 | _ => .type2 ) := by rfl

/-- The $2 \times 2$ alternating phase state space `BMLPhaseState 2 2` has cardinality `162`. -/
theorem card_bmlPhaseState_twoByTwo : Fintype.card (BMLPhaseState 2 2) = 162 :=
  Fintype.card_congr bmlPhaseTwoByTwoEquiv

private def rowHorizA : ZMod 3 → BMLCell
  | ⟨0, _⟩ => .east | ⟨1, _⟩ => .empty | ⟨2, _⟩ => .south

private def rowHorizB : ZMod 3 → BMLCell
  | ⟨0, _⟩ => .empty | ⟨1, _⟩ => .east | ⟨2, _⟩ => .south

private def nonInjHorizA (N₁ : ℕ) : BMLConfig N₁ 3 := Matrix.of fun _ j => rowHorizA j

private def nonInjHorizB (N₁ : ℕ) : BMLConfig N₁ 3 := Matrix.of fun _ j => rowHorizB j

private theorem horizStep_rowHorizA_eq_rowHorizB (j : ZMod 3) :
    (match rowHorizA j with
      | .empty => if rowHorizA (j - 1) = BMLCell.east then BMLCell.east else BMLCell.empty
      | .east => if rowHorizA (j + 1) = BMLCell.empty then BMLCell.empty else BMLCell.east
      | .south => BMLCell.south) =
    (match rowHorizB j with
      | .empty => if rowHorizB (j - 1) = BMLCell.east then BMLCell.east else BMLCell.empty
      | .east => if rowHorizB (j + 1) = BMLCell.empty then BMLCell.empty else BMLCell.east
      | .south => BMLCell.south) := by fin_cases j <;> decide

/-- Sharpness witness for `N₂ = 3`: for every `N₁ : ℕ`, `horizStep` fails to be injective on
`BMLConfig N₁ 3`. -/
theorem exists_not_injective_horizStep_three (N₁ : ℕ) :
    ¬ Function.Injective (horizStep : BMLConfig N₁ 3 → BMLConfig N₁ 3) := by
  intro hinj
  have heq : horizStep (nonInjHorizA N₁) = horizStep (nonInjHorizB N₁) := by
    ext i j
    simp only [horizStep_apply, nonInjHorizA, nonInjHorizB, Matrix.of_apply]
    exact horizStep_rowHorizA_eq_rowHorizB j
  have h00 : nonInjHorizA N₁ 0 0 = nonInjHorizB N₁ 0 0 :=
    congrArg (fun M : BMLConfig N₁ 3 => M 0 0) (hinj heq)
  change BMLCell.east = BMLCell.empty at h00
  exact absurd h00 (by decide)

private def colVertA : ZMod 3 → BMLCell
  | ⟨0, _⟩ => .south | ⟨1, _⟩ => .empty | ⟨2, _⟩ => .east

private def colVertB : ZMod 3 → BMLCell
  | ⟨0, _⟩ => .empty | ⟨1, _⟩ => .south | ⟨2, _⟩ => .east

private def nonInjVertA (N₂ : ℕ) : BMLConfig 3 N₂ := Matrix.of fun i _ => colVertA i

private def nonInjVertB (N₂ : ℕ) : BMLConfig 3 N₂ := Matrix.of fun i _ => colVertB i

private theorem vertStep_colVertA_eq_colVertB (i : ZMod 3) :
    (match colVertA i with
      | .empty => if colVertA (i - 1) = BMLCell.south then BMLCell.south else BMLCell.empty
      | .east => BMLCell.east
      | .south => if colVertA (i + 1) = BMLCell.empty then BMLCell.empty else BMLCell.south) =
    (match colVertB i with
      | .empty => if colVertB (i - 1) = BMLCell.south then BMLCell.south else BMLCell.empty
      | .east => BMLCell.east
      | .south => if colVertB (i + 1) = BMLCell.empty then BMLCell.empty else BMLCell.south) := by
  fin_cases i <;> decide

/-- Sharpness witness for `N₁ = 3`: for every `N₂ : ℕ`, `vertStep` fails to be injective on
`BMLConfig 3 N₂`. -/
theorem exists_not_injective_vertStep_three (N₂ : ℕ) :
    ¬ Function.Injective (vertStep : BMLConfig 3 N₂ → BMLConfig 3 N₂) := by
  intro hinj
  have heq : vertStep (nonInjVertA N₂) = vertStep (nonInjVertB N₂) := by
    ext i j
    simp only [vertStep_apply, nonInjVertA, nonInjVertB, Matrix.of_apply]
    exact vertStep_colVertA_eq_colVertB i
  have h00 : nonInjVertA N₂ 0 0 = nonInjVertB N₂ 0 0 :=
    congrArg (fun M : BMLConfig 3 N₂ => M 0 0) (hinj heq)
  change BMLCell.south = BMLCell.empty at h00
  exact absurd h00 (by decide)

end TwoByTwoStructure

/-! ### Torus Translation Equivariance and Transpose-Color Duality -/

section Symmetries

/-- Horizontal cyclic column shift `(σ_h X)_{i,j} = X_{i, j+1}`. -/
@[expose] def shiftHoriz {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : BMLConfig N₁ N₂ :=
  Matrix.of fun i j => X i (j + 1)

/-- Definitional unfolding of `shiftHoriz`. -/
theorem shiftHoriz_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    shiftHoriz X = Matrix.of fun i j => X i (j + 1) := rfl

@[simp] theorem shiftHoriz_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (i : ZMod N₁) (j : ZMod N₂) :
    shiftHoriz X i j = X i (j + 1) := rfl

/-- Vertical cyclic row shift `(σ_v X)_{i,j} = X_{i+1, j}`. -/
@[expose] def shiftVert {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : BMLConfig N₁ N₂ :=
  Matrix.of fun i j => X (i + 1) j

/-- Definitional unfolding of `shiftVert`. -/
theorem shiftVert_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    shiftVert X = Matrix.of fun i j => X (i + 1) j := rfl

@[simp] theorem shiftVert_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (i : ZMod N₁) (j : ZMod N₂) :
    shiftVert X i j = X (i + 1) j := rfl

/-- `shiftHoriz` and `shiftVert` commute on every torus. -/
theorem shiftHoriz_comm_shiftVert {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    shiftHoriz (shiftVert X) = shiftVert (shiftHoriz X) := rfl

/-- On `N₁ × 2`, `shiftHoriz` is an involution. -/
theorem shiftHoriz_involutive_two {N₁ : ℕ} (X : BMLConfig N₁ 2) :
    shiftHoriz (shiftHoriz X) = X := by ext i j; fin_cases j <;> rfl

/-- On `2 × N₂`, `shiftVert` is an involution. -/
theorem shiftVert_involutive_two {N₂ : ℕ} (X : BMLConfig 2 N₂) :
    shiftVert (shiftVert X) = X := by ext i j; fin_cases i <;> rfl

/-- `horizStep` commutes with `shiftHoriz`. -/
theorem horizStep_shiftHoriz {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    horizStep (shiftHoriz X) = shiftHoriz (horizStep X) := by
  ext i j
  have hsub : (j + 1) - 1 = (j - 1) + 1 := by ring
  simp only [horizStep_apply, shiftHoriz_apply, hsub]; rfl

/-- `vertStep` commutes with `shiftHoriz`. -/
theorem vertStep_shiftHoriz {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    vertStep (shiftHoriz U) = shiftHoriz (vertStep U) := rfl

/-- `detStep` commutes with `shiftHoriz`. -/
theorem detStep_shiftHoriz {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    detStep (shiftHoriz X) = shiftHoriz (detStep X) := by
  rw [detStep_def, horizStep_shiftHoriz, vertStep_shiftHoriz, ← detStep_def]

/-- `horizStep` commutes with `shiftVert`. -/
theorem horizStep_shiftVert {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    horizStep (shiftVert X) = shiftVert (horizStep X) := rfl

/-- `vertStep` commutes with `shiftVert`. -/
theorem vertStep_shiftVert {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    vertStep (shiftVert U) = shiftVert (vertStep U) := by
  ext i j
  have hsub : (i + 1) - 1 = (i - 1) + 1 := by ring
  simp only [vertStep_apply, shiftVert_apply, hsub]; rfl

/-- `detStep` commutes with `shiftVert`. -/
theorem detStep_shiftVert {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    detStep (shiftVert X) = shiftVert (detStep X) := by
  rw [detStep_def, horizStep_shiftVert, vertStep_shiftVert, ← detStep_def]

/-- Particle-species duality swapping `.east ↔ .south` and fixing `.empty`. -/
@[expose] def BMLCell.dual : BMLCell → BMLCell
  | .empty => .empty | .east => .south | .south => .east

@[simp] theorem BMLCell.dual_empty : BMLCell.empty.dual = .empty := rfl

@[simp] theorem BMLCell.dual_east : BMLCell.east.dual = .south := rfl

@[simp] theorem BMLCell.dual_south : BMLCell.south.dual = .east := rfl

@[simp] theorem BMLCell.dual_dual (c : BMLCell) : c.dual.dual = c := by cases c <;> rfl

/-- Transpose-color duality `(D X)_{i,j} = (X_{j,i}).dual` mapping `BMLConfig N₁ N₂` to
`BMLConfig N₂ N₁`. -/
@[expose] def transposeDual {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : BMLConfig N₂ N₁ :=
  Matrix.of fun i j => (X j i).dual

/-- Definitional unfolding of `transposeDual`. -/
theorem transposeDual_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    transposeDual X = Matrix.of fun i j => (X j i).dual := rfl

@[simp] theorem transposeDual_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (i : ZMod N₂) (j : ZMod N₁) : transposeDual X i j = (X j i).dual := rfl

@[simp] theorem transposeDual_transposeDual {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    transposeDual (transposeDual X) = X := by ext i j; simp

private theorem dual_horiz_cell (a b c : BMLCell) :
    (match a with
      | .empty => if b = BMLCell.east then BMLCell.east else BMLCell.empty
      | .east => if c = BMLCell.empty then BMLCell.empty else BMLCell.east
      | .south => BMLCell.south).dual =
    (match a.dual with
      | .empty => if b.dual = BMLCell.south then BMLCell.south else BMLCell.empty
      | .east => BMLCell.east
      | .south => if c.dual = BMLCell.empty then BMLCell.empty else BMLCell.south) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem dual_vert_cell (a b c : BMLCell) :
    (match a with
      | .empty => if b = BMLCell.south then BMLCell.south else BMLCell.empty
      | .east => BMLCell.east
      | .south => if c = BMLCell.empty then BMLCell.empty else BMLCell.south).dual =
    (match a.dual with
      | .empty => if b.dual = BMLCell.east then BMLCell.east else BMLCell.empty
      | .east => if c.dual = BMLCell.empty then BMLCell.empty else BMLCell.east
      | .south => BMLCell.south) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Transpose-color duality intertwines `horizStep` and `vertStep`:
`D (horizStep X) = vertStep (D X)`. -/
theorem transposeDual_horizStep {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    transposeDual (horizStep X) = vertStep (transposeDual X) := by
  ext i j; exact dual_horiz_cell (X j i) (X j (i - 1)) (X j (i + 1))

/-- Transpose-color duality intertwines `vertStep` and `horizStep`:
`D (vertStep U) = horizStep (D U)`. -/
theorem transposeDual_vertStep {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    transposeDual (vertStep U) = horizStep (transposeDual U) := by
  ext i j; exact dual_vert_cell (U j i) (U (j - 1) i) (U (j + 1) i)

/-- On `2 × 2`, transpose-color duality reverses the full deterministic step:
`detStep (transposeDual (detStep X)) = transposeDual X`. -/
theorem detStep_transposeDual_detStep_twoByTwo (X : BMLConfig 2 2) :
    detStep (transposeDual (detStep X)) = transposeDual X := by
  rw [detStep_def, detStep_def, transposeDual_vertStep, transposeDual_horizStep]
  rw [horizStep_involutive_two, vertStep_involutive_two]

end Symmetries

/-! ### Cycle Velocities and Computable `Fin 162` Code Bridges -/

section CycleVelocitiesAndCodes

/-- Cycle period of `st : BMLPhaseState 2 2` under `phasePermTwoByTwo`. -/
noncomputable def cyclePeriod (st : BMLPhaseState 2 2) : ℕ :=
  Function.minimalPeriod phasePermTwoByTwo st

/-- Definitional unfolding of `cyclePeriod`. -/
theorem cyclePeriod_def (st : BMLPhaseState 2 2) :
    cyclePeriod st = Function.minimalPeriod phasePermTwoByTwo st := by rfl

/-- Total particle displacement `M(C)` along the cycle of `st : BMLPhaseState 2 2`. -/
noncomputable def cycleMoveCount (st : BMLPhaseState 2 2) : ℕ :=
  trajectoryMoveCount st (cyclePeriod st)

/-- Definitional unfolding of `cycleMoveCount`. -/
theorem cycleMoveCount_def (st : BMLPhaseState 2 2) :
    cycleMoveCount st = trajectoryMoveCount st (cyclePeriod st) := by rfl

/-- Full-step cycle-average particle velocity `v_full(C) = 2 M(C) / (m T)` of
`st : BMLPhaseState 2 2` (with `0` on the empty-lattice sector `m = 0`). -/
noncomputable def cycleVelocity (st : BMLPhaseState 2 2) : ℚ :=
  (2 * (cycleMoveCount st : ℚ)) /
    (((totalCount st.1 : ℕ) : ℚ) * (cyclePeriod st : ℚ))

/-- Definitional unfolding of `cycleVelocity`. -/
theorem cycleVelocity_def (st : BMLPhaseState 2 2) :
    cycleVelocity st =
      (2 * (cycleMoveCount st : ℚ)) /
        (((totalCount st.1 : ℕ) : ℚ) * (cyclePeriod st : ℚ)) := by rfl

/-- Ensemble-average particle velocity `v̄_m` over all states in `BMLPhaseState 2 2` with total
particle count `totalCount st.1 = m`. -/
noncomputable def sectorEnsembleVelocity (m : ℕ) : ℚ :=
  (∑ st ∈ Finset.univ.filter (fun st : BMLPhaseState 2 2 => totalCount st.1 = m),
      cycleVelocity st) /
    ((Finset.univ.filter (fun st : BMLPhaseState 2 2 => totalCount st.1 = m)).card : ℚ)

/-- Definitional unfolding of `sectorEnsembleVelocity`. -/
theorem sectorEnsembleVelocity_def (m : ℕ) :
    sectorEnsembleVelocity m =
      (∑ st ∈ Finset.univ.filter (fun st : BMLPhaseState 2 2 => totalCount st.1 = m),
          cycleVelocity st) /
        ((Finset.univ.filter (fun st : BMLPhaseState 2 2 => totalCount st.1 = m)).card : ℚ) := by
  rfl

/-- Computable natural-number transition map on `0..161` mirroring `phaseStep` on
`BMLPhaseState 2 2`. -/
@[expose] def phaseStepCode (n : ℕ) : ℕ :=
  let a := n % 3
  let b := (n / 3) % 3
  let c := (n / 9) % 3
  let d := (n / 27) % 3
  match n / 81 with
  | 0 =>
    let p1 : ℕ × ℕ := match a, b with | 1, 0 => (0, 1) | 0, 1 => (1, 0) | x, y => (x, y)
    let p2 : ℕ × ℕ := match c, d with | 1, 0 => (0, 1) | 0, 1 => (1, 0) | x, y => (x, y)
    p1.1 + 3 * p1.2 + 9 * p2.1 + 27 * p2.2 + 81
  | _ =>
    let p1 : ℕ × ℕ := match a, c with | 2, 0 => (0, 2) | 0, 2 => (2, 0) | x, y => (x, y)
    let p2 : ℕ × ℕ := match b, d with | 2, 0 => (0, 2) | 0, 2 => (2, 0) | x, y => (x, y)
    p1.1 + 3 * p2.1 + 9 * p1.2 + 27 * p2.2

/-- Computable particle-count function on `0..161` mirroring `totalCount st.1` on
`BMLPhaseState 2 2`. -/
@[expose] def totalCountCode (n : ℕ) : ℕ :=
  (if n % 3 == 0 then 0 else 1) + (if (n / 3) % 3 == 0 then 0 else 1) +
    (if (n / 9) % 3 == 0 then 0 else 1) + (if (n / 27) % 3 == 0 then 0 else 1)

/-- Computable half-step move-count function on `0..161` mirroring `phaseMoveCount st` on
`BMLPhaseState 2 2`. -/
@[expose] def moveCountCode (n : ℕ) : ℕ :=
  let a := n % 3
  let b := (n / 3) % 3
  let c := (n / 9) % 3
  let d := (n / 27) % 3
  if n / 81 == 0 then
    (if a == 1 && b == 0 then 1 else 0) + (if b == 1 && a == 0 then 1 else 0) +
      (if c == 1 && d == 0 then 1 else 0) + (if d == 1 && c == 0 then 1 else 0)
  else
    (if a == 2 && c == 0 then 1 else 0) + (if c == 2 && a == 0 then 1 else 0) +
      (if b == 2 && d == 0 then 1 else 0) + (if d == 2 && b == 0 then 1 else 0)

private theorem bmlPhaseTwoByTwoEquiv_phaseStep_fin (n : Fin 162) :
    (bmlPhaseTwoByTwoEquiv (phaseStep (bmlPhaseTwoByTwoEquiv.symm n))).1 =
      phaseStepCode n.1 := by
  fin_cases n <;> rfl

/-- `bmlPhaseTwoByTwoEquiv` intertwines `phaseStep` with `phaseStepCode`. -/
theorem bmlPhaseTwoByTwoEquiv_phaseStep (st : BMLPhaseState 2 2) :
    (bmlPhaseTwoByTwoEquiv (phaseStep st)).1 =
      phaseStepCode (bmlPhaseTwoByTwoEquiv st).1 := by
  have h := bmlPhaseTwoByTwoEquiv_phaseStep_fin (bmlPhaseTwoByTwoEquiv st)
  rwa [bmlPhaseTwoByTwoEquiv.symm_apply_apply] at h

/-- Iterating `phaseStep` intertwines with iterating `phaseStepCode`. -/
theorem bmlPhaseTwoByTwoEquiv_phaseStep_iterate (st : BMLPhaseState 2 2) (k : ℕ) :
    (bmlPhaseTwoByTwoEquiv (phaseStep^[k] st)).1 =
      phaseStepCode^[k] (bmlPhaseTwoByTwoEquiv st).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      bmlPhaseTwoByTwoEquiv_phaseStep, ih]

private theorem totalCount_eq_totalCountCode_fin (n : Fin 162) :
    totalCount (bmlPhaseTwoByTwoEquiv.symm n).1 = totalCountCode n.1 := by
  fin_cases n <;> rfl

/-- `totalCount st.1` agrees with `totalCountCode` under `bmlPhaseTwoByTwoEquiv`. -/
theorem totalCount_eq_totalCountCode (st : BMLPhaseState 2 2) :
    totalCount st.1 = totalCountCode (bmlPhaseTwoByTwoEquiv st).1 := by
  have h := totalCount_eq_totalCountCode_fin (bmlPhaseTwoByTwoEquiv st)
  rwa [bmlPhaseTwoByTwoEquiv.symm_apply_apply] at h

private theorem phaseMoveCount_eq_moveCountCode_fin (n : Fin 162) :
    phaseMoveCount (bmlPhaseTwoByTwoEquiv.symm n) = moveCountCode n.1 := by
  fin_cases n <;> decide

/-- `phaseMoveCount st` agrees with `moveCountCode` under `bmlPhaseTwoByTwoEquiv`. -/
theorem phaseMoveCount_eq_moveCountCode (st : BMLPhaseState 2 2) :
    phaseMoveCount st = moveCountCode (bmlPhaseTwoByTwoEquiv st).1 := by
  have h := phaseMoveCount_eq_moveCountCode_fin (bmlPhaseTwoByTwoEquiv st)
  rwa [bmlPhaseTwoByTwoEquiv.symm_apply_apply] at h

private def step1Bst (n : ℕ) : ℕ :=
  (if n < 81 then (if n < 40 then (if n < 20 then (if n < 10 then (if n < 5 then (if n < 2 then
  (if n < 1 then 81 else 84) else (if n < 3 then 83 else (if n < 4 then 82 else 85))) else (if n
  < 7 then (if n < 6 then 86 else 87) else (if n < 8 then 88 else (if n < 9 then 89 else 108))))
  else (if n < 15 then (if n < 12 then (if n < 11 then 111 else 110) else (if n < 13 then 109
  else (if n < 14 then 112 else 113))) else (if n < 17 then (if n < 16 then 114 else 115) else
  (if n < 18 then 116 else (if n < 19 then 99 else 102))))) else (if n < 30 then (if n < 25 then
  (if n < 22 then (if n < 21 then 101 else 100) else (if n < 23 then 103 else (if n < 24 then
  104 else 105))) else (if n < 27 then (if n < 26 then 106 else 107) else (if n < 28 then 90
  else (if n < 29 then 93 else 92)))) else (if n < 35 then (if n < 32 then (if n < 31 then 91
  else 94) else (if n < 33 then 95 else (if n < 34 then 96 else 97))) else (if n < 37 then (if n
  < 36 then 98 else 117) else (if n < 38 then 120 else (if n < 39 then 119 else 118)))))) else
  (if n < 60 then (if n < 50 then (if n < 45 then (if n < 42 then (if n < 41 then 121 else 122)
  else (if n < 43 then 123 else (if n < 44 then 124 else 125))) else (if n < 47 then (if n < 46
  then 126 else 129) else (if n < 48 then 128 else (if n < 49 then 127 else 130)))) else (if n <
  55 then (if n < 52 then (if n < 51 then 131 else 132) else (if n < 53 then 133 else (if n < 54
  then 134 else 135))) else (if n < 57 then (if n < 56 then 138 else 137) else (if n < 58 then
  136 else (if n < 59 then 139 else 140))))) else (if n < 70 then (if n < 65 then (if n < 62
  then (if n < 61 then 141 else 142) else (if n < 63 then 143 else (if n < 64 then 144 else
  147))) else (if n < 67 then (if n < 66 then 146 else 145) else (if n < 68 then 148 else (if n
  < 69 then 149 else 150)))) else (if n < 75 then (if n < 72 then (if n < 71 then 151 else 152)
  else (if n < 73 then 153 else (if n < 74 then 156 else 155))) else (if n < 78 then (if n < 76
  then 154 else (if n < 77 then 157 else 158)) else (if n < 79 then 159 else (if n < 80 then 160
  else 161))))))) else (if n < 121 then (if n < 101 then (if n < 91 then (if n < 86 then (if n <
  83 then (if n < 82 then 0 else 1) else (if n < 84 then 18 else (if n < 85 then 3 else 4)))
  else (if n < 88 then (if n < 87 then 21 else 54) else (if n < 89 then 55 else (if n < 90 then
  72 else 9)))) else (if n < 96 then (if n < 93 then (if n < 92 then 10 else 11) else (if n < 94
  then 12 else (if n < 95 then 13 else 14))) else (if n < 98 then (if n < 97 then 63 else 64)
  else (if n < 99 then 65 else (if n < 100 then 2 else 19))))) else (if n < 111 then (if n < 106
  then (if n < 103 then (if n < 102 then 20 else 5) else (if n < 104 then 22 else (if n < 105
  then 23 else 56))) else (if n < 108 then (if n < 107 then 73 else 74) else (if n < 109 then 27
  else (if n < 110 then 28 else 45)))) else (if n < 116 then (if n < 113 then (if n < 112 then
  30 else 31) else (if n < 114 then 48 else (if n < 115 then 33 else 34))) else (if n < 118 then
  (if n < 117 then 51 else 36) else (if n < 119 then 37 else (if n < 120 then 38 else 39))))))
  else (if n < 141 then (if n < 131 then (if n < 126 then (if n < 123 then (if n < 122 then 40
  else 41) else (if n < 124 then 42 else (if n < 125 then 43 else 44))) else (if n < 128 then
  (if n < 127 then 29 else 46) else (if n < 129 then 47 else (if n < 130 then 32 else 49))))
  else (if n < 136 then (if n < 133 then (if n < 132 then 50 else 35) else (if n < 134 then 52
  else (if n < 135 then 53 else 6))) else (if n < 138 then (if n < 137 then 7 else 24) else (if
  n < 139 then 57 else (if n < 140 then 58 else 75))))) else (if n < 151 then (if n < 146 then
  (if n < 143 then (if n < 142 then 60 else 61) else (if n < 144 then 78 else (if n < 145 then
  15 else 16))) else (if n < 148 then (if n < 147 then 17 else 66) else (if n < 149 then 67 else
  (if n < 150 then 68 else 69)))) else (if n < 156 then (if n < 153 then (if n < 152 then 70
  else 71) else (if n < 154 then 8 else (if n < 155 then 25 else 26))) else (if n < 159 then (if
  n < 157 then 59 else (if n < 158 then 76 else 77)) else (if n < 160 then 62 else (if n < 161
  then 79 else 80))))))))

private def step2Bst (n : ℕ) : ℕ :=
  (if n < 81 then (if n < 40 then (if n < 20 then (if n < 10 then (if n < 5 then (if n < 2 then
  (if n < 1 then 0 else 3) else (if n < 3 then 18 else (if n < 4 then 1 else 4))) else (if n < 7
  then (if n < 6 then 21 else 54) else (if n < 8 then 55 else (if n < 9 then 72 else 27)))) else
  (if n < 15 then (if n < 12 then (if n < 11 then 30 else 45) else (if n < 13 then 28 else (if n
  < 14 then 31 else 48))) else (if n < 17 then (if n < 16 then 33 else 34) else (if n < 18 then
  51 else (if n < 19 then 2 else 5))))) else (if n < 30 then (if n < 25 then (if n < 22 then (if
  n < 21 then 20 else 19) else (if n < 23 then 22 else (if n < 24 then 23 else 56))) else (if n
  < 27 then (if n < 26 then 73 else 74) else (if n < 28 then 9 else (if n < 29 then 12 else
  11)))) else (if n < 35 then (if n < 32 then (if n < 31 then 10 else 13) else (if n < 33 then
  14 else (if n < 34 then 63 else 64))) else (if n < 37 then (if n < 36 then 65 else 36) else
  (if n < 38 then 39 else (if n < 39 then 38 else 37)))))) else (if n < 60 then (if n < 50 then
  (if n < 45 then (if n < 42 then (if n < 41 then 40 else 41) else (if n < 43 then 42 else (if n
  < 44 then 43 else 44))) else (if n < 47 then (if n < 46 then 29 else 32) else (if n < 48 then
  47 else (if n < 49 then 46 else 49)))) else (if n < 55 then (if n < 52 then (if n < 51 then 50
  else 35) else (if n < 53 then 52 else (if n < 54 then 53 else 6))) else (if n < 57 then (if n
  < 56 then 57 else 24) else (if n < 58 then 7 else (if n < 59 then 58 else 75))))) else (if n <
  70 then (if n < 65 then (if n < 62 then (if n < 61 then 60 else 61) else (if n < 63 then 78
  else (if n < 64 then 15 else 66))) else (if n < 67 then (if n < 66 then 17 else 16) else (if n
  < 68 then 67 else (if n < 69 then 68 else 69)))) else (if n < 75 then (if n < 72 then (if n <
  71 then 70 else 71) else (if n < 73 then 8 else (if n < 74 then 59 else 26))) else (if n < 78
  then (if n < 76 then 25 else (if n < 77 then 76 else 77)) else (if n < 79 then 62 else (if n <
  80 then 79 else 80))))))) else (if n < 121 then (if n < 101 then (if n < 91 then (if n < 86
  then (if n < 83 then (if n < 82 then 81 else 84) else (if n < 84 then 99 else (if n < 85 then
  82 else 85))) else (if n < 88 then (if n < 87 then 100 else 135) else (if n < 89 then 138 else
  (if n < 90 then 153 else 108)))) else (if n < 96 then (if n < 93 then (if n < 92 then 111 else
  110) else (if n < 94 then 109 else (if n < 95 then 112 else 113))) else (if n < 98 then (if n
  < 97 then 144 else 147) else (if n < 99 then 146 else (if n < 100 then 83 else 102))))) else
  (if n < 111 then (if n < 106 then (if n < 103 then (if n < 102 then 101 else 86) else (if n <
  104 then 103 else (if n < 105 then 104 else 137))) else (if n < 108 then (if n < 107 then 156
  else 155) else (if n < 109 then 90 else (if n < 110 then 93 else 126)))) else (if n < 116 then
  (if n < 113 then (if n < 112 then 91 else 94) else (if n < 114 then 127 else (if n < 115 then
  96 else 97))) else (if n < 118 then (if n < 117 then 132 else 117) else (if n < 119 then 120
  else (if n < 120 then 119 else 118)))))) else (if n < 141 then (if n < 131 then (if n < 126
  then (if n < 123 then (if n < 122 then 121 else 122) else (if n < 124 then 123 else (if n <
  125 then 124 else 125))) else (if n < 128 then (if n < 127 then 92 else 129) else (if n < 129
  then 128 else (if n < 130 then 95 else 130)))) else (if n < 136 then (if n < 133 then (if n <
  132 then 131 else 98) else (if n < 134 then 133 else (if n < 135 then 134 else 87))) else (if
  n < 138 then (if n < 137 then 88 else 105) else (if n < 139 then 136 else (if n < 140 then 139
  else 154))))) else (if n < 151 then (if n < 146 then (if n < 143 then (if n < 142 then 141
  else 142) else (if n < 144 then 159 else (if n < 145 then 114 else 115))) else (if n < 148
  then (if n < 147 then 116 else 145) else (if n < 149 then 148 else (if n < 150 then 149 else
  150)))) else (if n < 156 then (if n < 153 then (if n < 152 then 151 else 152) else (if n < 154
  then 89 else (if n < 155 then 106 else 107))) else (if n < 159 then (if n < 157 then 140 else
  (if n < 158 then 157 else 158)) else (if n < 160 then 143 else (if n < 161 then 160 else
  161))))))))

private def step6Bst (n : ℕ) : ℕ :=
  (if n < 81 then (if n < 40 then (if n < 20 then (if n < 10 then (if n < 5 then (if n < 2 then
  (if n < 1 then 0 else 3) else (if n < 3 then 18 else (if n < 4 then 1 else 4))) else (if n < 7
  then (if n < 6 then 5 else 54) else (if n < 8 then 7 else (if n < 9 then 72 else 27)))) else
  (if n < 15 then (if n < 12 then (if n < 11 then 30 else 11) else (if n < 13 then 28 else (if n
  < 14 then 31 else 32))) else (if n < 17 then (if n < 16 then 15 else 66) else (if n < 18 then
  65 else (if n < 19 then 2 else 19))))) else (if n < 30 then (if n < 25 then (if n < 22 then
  (if n < 21 then 20 else 21) else (if n < 23 then 22 else (if n < 24 then 23 else 56))) else
  (if n < 27 then (if n < 26 then 75 else 74) else (if n < 28 then 9 else (if n < 29 then 12
  else 29)))) else (if n < 35 then (if n < 32 then (if n < 31 then 10 else 13) else (if n < 33
  then 46 else (if n < 34 then 33 else 16))) else (if n < 37 then (if n < 36 then 51 else 36)
  else (if n < 38 then 39 else (if n < 39 then 38 else 37)))))) else (if n < 60 then (if n < 50
  then (if n < 45 then (if n < 42 then (if n < 41 then 40 else 41) else (if n < 43 then 42 else
  (if n < 44 then 43 else 44))) else (if n < 47 then (if n < 46 then 45 else 48) else (if n < 48
  then 47 else (if n < 49 then 14 else 49)))) else (if n < 55 then (if n < 52 then (if n < 51
  then 50 else 17) else (if n < 53 then 52 else (if n < 54 then 53 else 6))) else (if n < 57
  then (if n < 56 then 55 else 24) else (if n < 58 then 57 else (if n < 59 then 58 else 73)))))
  else (if n < 70 then (if n < 65 then (if n < 62 then (if n < 61 then 60 else 61) else (if n <
  63 then 78 else (if n < 64 then 63 else 34))) else (if n < 67 then (if n < 66 then 35 else 64)
  else (if n < 68 then 67 else (if n < 69 then 68 else 69)))) else (if n < 75 then (if n < 72
  then (if n < 71 then 70 else 71) else (if n < 73 then 8 else (if n < 74 then 25 else 26)))
  else (if n < 78 then (if n < 76 then 59 else (if n < 77 then 76 else 77)) else (if n < 79 then
  62 else (if n < 80 then 79 else 80))))))) else (if n < 121 then (if n < 101 then (if n < 91
  then (if n < 86 then (if n < 83 then (if n < 82 then 81 else 84) else (if n < 84 then 99 else
  (if n < 85 then 82 else 85))) else (if n < 88 then (if n < 87 then 86 else 135) else (if n <
  89 then 88 else (if n < 90 then 153 else 108)))) else (if n < 96 then (if n < 93 then (if n <
  92 then 111 else 92) else (if n < 94 then 109 else (if n < 95 then 112 else 129))) else (if n
  < 98 then (if n < 97 then 96 else 115) else (if n < 99 then 132 else (if n < 100 then 83 else
  100))))) else (if n < 111 then (if n < 106 then (if n < 103 then (if n < 102 then 101 else
  102) else (if n < 104 then 103 else (if n < 105 then 104 else 137))) else (if n < 108 then (if
  n < 107 then 154 else 155) else (if n < 109 then 90 else (if n < 110 then 93 else 110)))) else
  (if n < 116 then (if n < 113 then (if n < 112 then 91 else 94) else (if n < 114 then 95 else
  (if n < 115 then 114 else 145))) else (if n < 118 then (if n < 117 then 146 else 117) else (if
  n < 119 then 120 else (if n < 120 then 119 else 118)))))) else (if n < 141 then (if n < 131
  then (if n < 126 then (if n < 123 then (if n < 122 then 121 else 122) else (if n < 124 then
  123 else (if n < 125 then 124 else 125))) else (if n < 128 then (if n < 127 then 126 else 113)
  else (if n < 129 then 128 else (if n < 130 then 127 else 130)))) else (if n < 136 then (if n <
  133 then (if n < 132 then 131 else 116) else (if n < 134 then 133 else (if n < 135 then 134
  else 87))) else (if n < 138 then (if n < 137 then 136 else 105) else (if n < 139 then 138 else
  (if n < 140 then 139 else 156))))) else (if n < 151 then (if n < 146 then (if n < 143 then (if
  n < 142 then 141 else 142) else (if n < 144 then 159 else (if n < 145 then 144 else 147)))
  else (if n < 148 then (if n < 147 then 98 else 97) else (if n < 149 then 148 else (if n < 150
  then 149 else 150)))) else (if n < 156 then (if n < 153 then (if n < 152 then 151 else 152)
  else (if n < 154 then 89 else (if n < 155 then 140 else 107))) else (if n < 159 then (if n <
  157 then 106 else (if n < 158 then 157 else 158)) else (if n < 160 then 143 else (if n < 161
  then 160 else 161))))))))

private theorem step2Bst_eq_all :
    (List.range 162).all (fun n => decide (step2Bst n = step1Bst (step1Bst n))) = true := by decide

private theorem step6Bst_eq_all :
    (List.range 162).all
      (fun n => decide (step6Bst n = step2Bst (step2Bst (step2Bst n)))) = true := by decide

private theorem step6Bst_pow4_all :
    (List.range 162).all
      (fun n => decide (step6Bst (step6Bst (step6Bst (step6Bst n))) = n)) = true := by decide

private theorem step1Bst_eq_all :
    (List.range 162).all (fun n => decide (step1Bst n = phaseStepCode n)) = true := by decide

private theorem step1Bst_eq {n : ℕ} (hn : n < 162) : step1Bst n = phaseStepCode n :=
  of_decide_eq_true (List.all_eq_true.mp step1Bst_eq_all n (List.mem_range.mpr hn))

private theorem phaseStepCode_lt {n : ℕ} (hn : n < 162) : phaseStepCode n < 162 := by
  have hstep := bmlPhaseTwoByTwoEquiv_phaseStep_fin ⟨n, hn⟩
  rw [← hstep]
  exact (bmlPhaseTwoByTwoEquiv _).2

private theorem step2Bst_eq {n : ℕ} (hn : n < 162) : step2Bst n = phaseStepCode^[2] n := by
  have h := of_decide_eq_true (List.all_eq_true.mp step2Bst_eq_all n (List.mem_range.mpr hn))
  rw [h, step1Bst_eq hn, step1Bst_eq (phaseStepCode_lt hn)]
  rfl

private theorem step6Bst_eq {n : ℕ} (hn : n < 162) : step6Bst n = phaseStepCode^[6] n := by
  have h := of_decide_eq_true (List.all_eq_true.mp step6Bst_eq_all n (List.mem_range.mpr hn))
  have h2_1 : phaseStepCode^[2] n < 162 := phaseStepCode_lt (phaseStepCode_lt hn)
  have h2_2 : phaseStepCode^[2] (phaseStepCode^[2] n) < 162 :=
    phaseStepCode_lt (phaseStepCode_lt h2_1)
  rw [h, step2Bst_eq hn, step2Bst_eq h2_1, step2Bst_eq h2_2]
  rfl

private theorem step6Bst_lt {n : ℕ} (hn : n < 162) : step6Bst n < 162 := by
  rw [step6Bst_eq hn]
  exact phaseStepCode_lt (phaseStepCode_lt (phaseStepCode_lt (phaseStepCode_lt
    (phaseStepCode_lt (phaseStepCode_lt hn)))))

private theorem phasePermTwoByTwo_iterate_eq (st : BMLPhaseState 2 2) (k : ℕ) :
    (phasePermTwoByTwo^[k]) st = phaseStep^[k] st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, phasePermTwoByTwo_apply]

/-- Global order of the $2 \times 2$ alternating chain: `(phasePermTwoByTwo ^ 24) = 1`. -/
theorem phasePermTwoByTwo_pow_24 : phasePermTwoByTwo ^ 24 = 1 := by
  apply Equiv.ext
  intro st
  rw [Equiv.Perm.coe_pow, Equiv.Perm.one_apply, phasePermTwoByTwo_iterate_eq]
  apply bmlPhaseTwoByTwoEquiv.injective
  apply Fin.ext
  have hiter : (bmlPhaseTwoByTwoEquiv (phaseStep^[24] st)).1 =
      phaseStepCode^[24] (bmlPhaseTwoByTwoEquiv st).1 :=
    bmlPhaseTwoByTwoEquiv_phaseStep_iterate st 24
  have h4 := of_decide_eq_true
    (List.all_eq_true.mp step6Bst_pow4_all (bmlPhaseTwoByTwoEquiv st).1
      (List.mem_range.mpr (bmlPhaseTwoByTwoEquiv st).2))
  have h6_1 : step6Bst (bmlPhaseTwoByTwoEquiv st).1 < 162 :=
    step6Bst_lt (bmlPhaseTwoByTwoEquiv st).2
  have h6_2 : step6Bst (step6Bst (bmlPhaseTwoByTwoEquiv st).1) < 162 := step6Bst_lt h6_1
  have h6_3 : step6Bst (step6Bst (step6Bst (bmlPhaseTwoByTwoEquiv st).1)) < 162 :=
    step6Bst_lt h6_2
  rw [step6Bst_eq h6_3, step6Bst_eq h6_2, step6Bst_eq h6_1,
    step6Bst_eq (bmlPhaseTwoByTwoEquiv st).2] at h4
  have h24 : phaseStepCode^[24] (bmlPhaseTwoByTwoEquiv st).1 =
      phaseStepCode^[6] (phaseStepCode^[6] (phaseStepCode^[6]
        (phaseStepCode^[6] (bmlPhaseTwoByTwoEquiv st).1))) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact hiter.trans (h24.trans h4)

end CycleVelocitiesAndCodes

end PaperLib.Dynamics
