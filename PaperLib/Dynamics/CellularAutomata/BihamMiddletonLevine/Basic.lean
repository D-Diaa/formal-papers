module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Biham–Middleton–Levine Traffic Cellular Automaton Foundations

This module develops the foundational definitions, involution bijections, particle conservation
laws, and free-flow propagation lemmas for the deterministic two-dimensional Biham–Middleton–Levine
(BML) traffic cellular automaton on the discrete torus
$(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$:

1. **Cell states and lattice configurations**: `PaperLib.Dynamics.BMLCell` (`empty`, `east`,
   `south`) with numerical encoding `BMLCell.toNat`, equivalence
   `BMLCell.equivFinThree : BMLCell ≃ Fin 3`, particle indicator `BMLCell.isParticle`, cardinality
   `PaperLib.Dynamics.card_bmlCell`, and configuration space
   `PaperLib.Dynamics.BMLConfig N₁ N₂ := Matrix (ZMod N₁) (ZMod N₂) BMLCell`, where row index
   `i : ZMod N₁` increases southward and column index `j : ZMod N₂` increases eastward.
2. **Particle counts and configuration sectors**: `PaperLib.Dynamics.eastCount`,
   `PaperLib.Dynamics.southCount`, `PaperLib.Dynamics.totalCount`, and
   `PaperLib.Dynamics.configSet N₁ N₂ m₁ m₂`, together with lattice capacity bounds
   (`totalCount_le`, `eastCount_add_southCount_le`), particle existence lemmas
   (`exists_east_of_one_le_eastCount`, `exists_south_of_one_le_southCount`), and empty-sector
   characterizations.
3. **Deterministic update maps**: synchronous horizontal half-step `PaperLib.Dynamics.horizStep`,
   synchronous vertical half-step `PaperLib.Dynamics.vertStep`, and full deterministic step
   `PaperLib.Dynamics.detStep X := vertStep (horizStep X)`, with pointwise evaluation and state
   characterization lemmas.
4. **Involution bijections and conservation laws**: explicit lattice involutions
   `PaperLib.Dynamics.horizMoveEquiv` and `PaperLib.Dynamics.vertMoveEquiv` and their composite
   bijection `PaperLib.Dynamics.detMoveEquiv`, proving exact cell-value transport
   (`horizStep_horizMoveEquiv`, `vertStep_vertMoveEquiv`, `detStep_detMoveEquiv`) and conservation
   of `eastCount`, `southCount`, `totalCount`, and `configSet` membership across single steps and
   arbitrary iterates `detStep^[t]`.
5. **Free-step and free-movement dynamics**: `PaperLib.Dynamics.IsFreeHorizStep`,
   `PaperLib.Dynamics.IsFreeVertStep`, `PaperLib.Dynamics.IsFreeStep`, and
   `PaperLib.Dynamics.IsFreeMovement`, proving rigid single-step and multi-step ballistic
   propagation of eastbound and southbound particles (`detStep_iterate_east_of_free`,
   `detStep_iterate_south_of_free`, `detStep_iterate_east_of_isFreeMovement`,
   `detStep_iterate_south_of_isFreeMovement`), together with periodic free-flow and jammed
   fixed-point witnesses on small tori.

## Main declarations

- `PaperLib.Dynamics.BMLCell`, `PaperLib.Dynamics.BMLCell.toNat`,
  `PaperLib.Dynamics.BMLCell.equivFinThree`, `PaperLib.Dynamics.BMLCell.isParticle`,
  `PaperLib.Dynamics.card_bmlCell`, `PaperLib.Dynamics.BMLConfig`
- `PaperLib.Dynamics.eastCount`, `PaperLib.Dynamics.southCount`, `PaperLib.Dynamics.totalCount`,
  `PaperLib.Dynamics.configSet`, `PaperLib.Dynamics.mem_configSet_iff`,
  `PaperLib.Dynamics.totalCount_eq_card_filter`, `PaperLib.Dynamics.eastCount_add_southCount_le`,
  `PaperLib.Dynamics.exists_east_of_one_le_eastCount`,
  `PaperLib.Dynamics.exists_south_of_one_le_southCount`
- `PaperLib.Dynamics.horizStep`, `PaperLib.Dynamics.vertStep`, `PaperLib.Dynamics.detStep`,
  `PaperLib.Dynamics.horizStep_apply`, `PaperLib.Dynamics.vertStep_apply`,
  `PaperLib.Dynamics.detStep_def`, `PaperLib.Dynamics.horizStep_eq_south_iff`,
  `PaperLib.Dynamics.vertStep_eq_east_iff`
- `PaperLib.Dynamics.horizMoveEquiv`, `PaperLib.Dynamics.vertMoveEquiv`,
  `PaperLib.Dynamics.detMoveEquiv`, `PaperLib.Dynamics.horizStep_horizMoveEquiv`,
  `PaperLib.Dynamics.vertStep_vertMoveEquiv`, `PaperLib.Dynamics.detStep_detMoveEquiv`
- `PaperLib.Dynamics.eastCount_horizStep`, `PaperLib.Dynamics.southCount_horizStep`,
  `PaperLib.Dynamics.eastCount_vertStep`, `PaperLib.Dynamics.southCount_vertStep`,
  `PaperLib.Dynamics.eastCount_detStep`, `PaperLib.Dynamics.southCount_detStep`,
  `PaperLib.Dynamics.totalCount_detStep`, `PaperLib.Dynamics.eastCount_detStep_iterate`,
  `PaperLib.Dynamics.southCount_detStep_iterate`, `PaperLib.Dynamics.detStep_mem_configSet`
- `PaperLib.Dynamics.IsFreeHorizStep`, `PaperLib.Dynamics.IsFreeVertStep`,
  `PaperLib.Dynamics.IsFreeStep`, `PaperLib.Dynamics.IsFreeMovement`,
  `PaperLib.Dynamics.horizStep_east_of_isFreeHorizStep`,
  `PaperLib.Dynamics.vertStep_south_of_isFreeVertStep`,
  `PaperLib.Dynamics.detStep_east_of_isFreeStep`, `PaperLib.Dynamics.detStep_south_of_isFreeStep`,
  `PaperLib.Dynamics.detStep_iterate_east_of_free`,
  `PaperLib.Dynamics.detStep_iterate_south_of_free`
- `PaperLib.Dynamics.exists_freeMovement_in_configSet`,
  `PaperLib.Dynamics.exists_jammed_fixedPt_in_configSet`
-/

public section

namespace PaperLib.Dynamics

/-! ### Cell States and Torus Configurations -/

section CellAndConfig

/-- Local site state in the Biham–Middleton–Levine (BML) traffic cellular automaton: empty site,
eastbound particle, or southbound particle. -/
inductive BMLCell : Type
  | empty : BMLCell
  | east : BMLCell
  | south : BMLCell
  deriving DecidableEq, Inhabited, Repr

namespace BMLCell

/-- Canonical natural-number encoding of `BMLCell`: `empty ↦ 0`, `east ↦ 1`, `south ↦ 2`. -/
@[expose] def toNat : BMLCell → ℕ
  | .empty => 0
  | .east => 1
  | .south => 2

@[simp]
theorem toNat_empty : BMLCell.empty.toNat = 0 := rfl

@[simp]
theorem toNat_east : BMLCell.east.toNat = 1 := rfl

@[simp]
theorem toNat_south : BMLCell.south.toNat = 2 := rfl

/-- The numerical encoding `BMLCell.toNat` is strictly bounded by `3`. -/
@[simp]
theorem toNat_lt (c : BMLCell) : c.toNat < 3 := by
  cases c <;> decide

/-- Injectivity of `BMLCell.toNat`. -/
theorem toNat_injective : Function.Injective BMLCell.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [toNat]

@[simp]
theorem toNat_inj {a b : BMLCell} : a.toNat = b.toNat ↔ a = b :=
  toNat_injective.eq_iff

/-- Equivalence between `BMLCell` and `Fin 3` via `BMLCell.toNat`. -/
@[expose] def equivFinThree : BMLCell ≃ Fin 3 where
  toFun c := ⟨c.toNat, c.toNat_lt⟩
  invFun n :=
    match n with
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .east
    | ⟨2, _⟩ => .south
  left_inv c := by cases c <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- Pointwise evaluation of `BMLCell.equivFinThree`. -/
@[simp]
theorem equivFinThree_apply (c : BMLCell) :
    c.equivFinThree = ⟨c.toNat, c.toNat_lt⟩ := rfl

@[simp]
theorem equivFinThree_symm_zero : BMLCell.equivFinThree.symm 0 = .empty := rfl

@[simp]
theorem equivFinThree_symm_one : BMLCell.equivFinThree.symm 1 = .east := rfl

@[simp]
theorem equivFinThree_symm_two : BMLCell.equivFinThree.symm 2 = .south := rfl

instance instFintype : Fintype BMLCell :=
  Fintype.ofEquiv (Fin 3) equivFinThree.symm

/-- Boolean indicator testing whether a `BMLCell` is occupied by an eastbound or southbound
particle. -/
@[expose] def isParticle : BMLCell → Bool
  | .empty => false
  | .east => true
  | .south => true

@[simp]
theorem isParticle_empty : BMLCell.empty.isParticle = false := rfl

@[simp]
theorem isParticle_east : BMLCell.east.isParticle = true := rfl

@[simp]
theorem isParticle_south : BMLCell.south.isParticle = true := rfl

@[simp]
theorem isParticle_eq_true_iff (c : BMLCell) :
    c.isParticle = true ↔ c = .east ∨ c = .south := by
  cases c <;> decide

@[simp]
theorem isParticle_eq_false_iff (c : BMLCell) :
    c.isParticle = false ↔ c = .empty := by
  cases c <;> decide

/-- Exhaustive three-way case disjunction for `BMLCell`. -/
theorem eq_empty_or_east_or_south (c : BMLCell) :
    c = .empty ∨ c = .east ∨ c = .south := by
  cases c <;> simp

end BMLCell

/-- The three-state cell alphabet `BMLCell` has cardinality `3`. -/
@[simp]
theorem card_bmlCell : Fintype.card BMLCell = 3 :=
  Fintype.card_congr BMLCell.equivFinThree

/-- Configuration of the `N₁ × N₂` periodic BML lattice, indexed by row `i : ZMod N₁` (increasing
southward) and column `j : ZMod N₂` (increasing eastward). -/
abbrev BMLConfig (N₁ N₂ : ℕ) : Type :=
  Matrix (ZMod N₁) (ZMod N₂) BMLCell

end CellAndConfig

/-! ### Particle Counts and Configuration Sectors -/

section Counts

/-- Number of eastbound particles in a BML configuration `X : BMLConfig N₁ N₂`. -/
@[expose] def eastCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) : ℕ :=
  (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => X p.1 p.2 = .east).card

/-- Definitional unfolding of `eastCount`. -/
theorem eastCount_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    eastCount X =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => X p.1 p.2 = .east).card := rfl

/-- Number of southbound particles in a BML configuration `X : BMLConfig N₁ N₂`. -/
@[expose] def southCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) : ℕ :=
  (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => X p.1 p.2 = .south).card

/-- Definitional unfolding of `southCount`. -/
theorem southCount_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    southCount X =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => X p.1 p.2 = .south).card := rfl

/-- Total number of particles (eastbound plus southbound) in `X : BMLConfig N₁ N₂`. -/
@[expose] def totalCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) : ℕ :=
  eastCount X + southCount X

/-- Definitional unfolding of `totalCount`. -/
theorem totalCount_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    totalCount X = eastCount X + southCount X := rfl

/-- Set of `N₁ × N₂` BML configurations with `m₁` eastbound and `m₂` southbound particles. -/
@[expose] def configSet (N₁ N₂ m₁ m₂ : ℕ) [NeZero N₁] [NeZero N₂] : Set (BMLConfig N₁ N₂) :=
  {X | eastCount X = m₁ ∧ southCount X = m₂}

/-- Definitional unfolding of `configSet`. -/
theorem configSet_def (N₁ N₂ m₁ m₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    configSet N₁ N₂ m₁ m₂ = {X | eastCount X = m₁ ∧ southCount X = m₂} := rfl

/-- Membership characterization for `configSet`. -/
@[simp, grind =]
theorem mem_configSet_iff (N₁ N₂ m₁ m₂ : ℕ) [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) :
    X ∈ configSet N₁ N₂ m₁ m₂ ↔ eastCount X = m₁ ∧ southCount X = m₂ :=
  Iff.rfl

/-- `totalCount X` equals the cardinality of the set of lattice sites occupied by a particle. -/
theorem totalCount_eq_card_filter {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) :
    totalCount X =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
        (X p.1 p.2).isParticle = true).card := by
  rw [totalCount_def, eastCount_def, southCount_def]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases X p.1 p.2 <;> rfl

/-- `totalCount X` equals the cardinality of sites satisfying
`X p.1 p.2 = .east ∨ X p.1 p.2 = .south`. -/
theorem totalCount_eq_card_filter_or {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) :
    totalCount X =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
        X p.1 p.2 = .east ∨ X p.1 p.2 = .south).card := by
  rw [totalCount_eq_card_filter]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  exact (X p.1 p.2).isParticle_eq_true_iff

/-- Total particle count in `X : BMLConfig N₁ N₂` is at most the lattice size `N₁ * N₂`. -/
theorem totalCount_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    totalCount X ≤ N₁ * N₂ := by
  rw [totalCount_eq_card_filter]
  calc
    (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ =>
        (X p.1 p.2).isParticle = true).card
      ≤ (Finset.univ : Finset (ZMod N₁ × ZMod N₂)).card := Finset.card_filter_le _ _
    _ = N₁ * N₂ := by simp [Fintype.card_prod, ZMod.card]

/-- Sum of eastbound and southbound particle counts is at most the lattice size `N₁ * N₂`. -/
theorem eastCount_add_southCount_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) :
    eastCount X + southCount X ≤ N₁ * N₂ :=
  totalCount_le X

/-- Eastbound particle count is at most `N₁ * N₂`. -/
theorem eastCount_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    eastCount X ≤ N₁ * N₂ :=
  (Nat.le_add_right _ _).trans (eastCount_add_southCount_le X)

/-- Southbound particle count is at most `N₁ * N₂`. -/
theorem southCount_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    southCount X ≤ N₁ * N₂ :=
  (Nat.le_add_left _ _).trans (eastCount_add_southCount_le X)

/-- If `1 ≤ eastCount X`, then `X` contains at least one eastbound particle. -/
theorem exists_east_of_one_le_eastCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {X : BMLConfig N₁ N₂} (h : 1 ≤ eastCount X) :
    ∃ i j, X i j = .east := by
  rw [eastCount_def] at h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter] at hp
  exact ⟨p.1, p.2, hp.2⟩

/-- If `1 ≤ southCount X`, then `X` contains at least one southbound particle. -/
theorem exists_south_of_one_le_southCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {X : BMLConfig N₁ N₂} (h : 1 ≤ southCount X) :
    ∃ i j, X i j = .south := by
  rw [southCount_def] at h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter] at hp
  exact ⟨p.1, p.2, hp.2⟩

/-- `eastCount X = 0` if and only if `X` has no eastbound particles. -/
theorem eastCount_eq_zero_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    eastCount X = 0 ↔ ∀ i j, X i j ≠ .east := by
  rw [eastCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Prod.forall]

/-- `southCount X = 0` if and only if `X` has no southbound particles. -/
theorem southCount_eq_zero_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    southCount X = 0 ↔ ∀ i j, X i j ≠ .south := by
  rw [southCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Prod.forall]

end Counts

/-! ### Deterministic Update Maps -/

section UpdateMaps

/-- Horizontal synchronous half-step of the BML model: every eastbound particle whose eastern
neighbor `(i, j + 1)` is empty advances one column east, while southbound particles stay put. -/
@[expose] def horizStep {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : BMLConfig N₁ N₂ :=
  Matrix.of fun i j =>
    match X i j with
    | .empty => if X i (j - 1) = .east then .east else .empty
    | .east => if X i (j + 1) = .empty then .empty else .east
    | .south => .south

/-- Definitional unfolding of `horizStep`. -/
theorem horizStep_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    horizStep X = Matrix.of fun i j =>
      match X i j with
      | .empty => if X i (j - 1) = .east then .east else .empty
      | .east => if X i (j + 1) = .empty then .empty else .east
      | .south => .south := rfl

/-- Pointwise evaluation of `horizStep`. -/
@[simp]
theorem horizStep_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (i : ZMod N₁) (j : ZMod N₂) :
    horizStep X i j =
      match X i j with
      | .empty => if X i (j - 1) = .east then .east else .empty
      | .east => if X i (j + 1) = .empty then .empty else .east
      | .south => .south := rfl

/-- Vertical synchronous half-step of the BML model: every southbound particle whose southern
neighbor `(i + 1, j)` is empty advances one row south, while eastbound particles stay put. -/
@[expose] def vertStep {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) : BMLConfig N₁ N₂ :=
  Matrix.of fun i j =>
    match U i j with
    | .empty => if U (i - 1) j = .south then .south else .empty
    | .east => .east
    | .south => if U (i + 1) j = .empty then .empty else .south

/-- Definitional unfolding of `vertStep`. -/
theorem vertStep_def {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    vertStep U = Matrix.of fun i j =>
      match U i j with
      | .empty => if U (i - 1) j = .south then .south else .empty
      | .east => .east
      | .south => if U (i + 1) j = .empty then .empty else .south := rfl

/-- Pointwise evaluation of `vertStep`. -/
@[simp]
theorem vertStep_apply {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) (i : ZMod N₁) (j : ZMod N₂) :
    vertStep U i j =
      match U i j with
      | .empty => if U (i - 1) j = .south then .south else .empty
      | .east => .east
      | .south => if U (i + 1) j = .empty then .empty else .south := rfl

/-- One full deterministic time step of the BML model: horizontal half-step followed by
vertical half-step (`vertStep (horizStep X)`). -/
@[expose] def detStep {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : BMLConfig N₁ N₂ :=
  vertStep (horizStep X)

/-- Definitional unfolding of `detStep`. -/
theorem detStep_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    detStep X = vertStep (horizStep X) := rfl

/-- Pointwise evaluation of `detStep`. -/
theorem detStep_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (i : ZMod N₁) (j : ZMod N₂) :
    detStep X i j = vertStep (horizStep X) i j := rfl

/-- Southbound particles are invariant in place under `horizStep`. -/
theorem horizStep_eq_south_iff {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    horizStep X i j = .south ↔ X i j = .south := by
  rw [horizStep_apply]
  cases h : X i j
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp

/-- Characterization of sites occupied by an eastbound particle after `horizStep`. -/
theorem horizStep_eq_east_iff {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    horizStep X i j = .east ↔
      (X i j = .empty ∧ X i (j - 1) = .east) ∨
        (X i j = .east ∧ X i (j + 1) ≠ .empty) := by
  rw [horizStep_apply]
  cases h : X i j
  · by_cases h1 : X i (j - 1) = .east <;> simp [h1]
  · by_cases h1 : X i (j + 1) = .empty <;> simp [h1]
  · simp

/-- Characterization of empty sites after `horizStep`. -/
theorem horizStep_eq_empty_iff {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    horizStep X i j = .empty ↔
      (X i j = .empty ∧ X i (j - 1) ≠ .east) ∨
        (X i j = .east ∧ X i (j + 1) = .empty) := by
  rw [horizStep_apply]
  cases h : X i j
  · by_cases h1 : X i (j - 1) = .east <;> simp [h1]
  · by_cases h1 : X i (j + 1) = .empty <;> simp [h1]
  · simp

/-- Eastbound particles are invariant in place under `vertStep`. -/
theorem vertStep_eq_east_iff {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    vertStep U i j = .east ↔ U i j = .east := by
  rw [vertStep_apply]
  cases h : U i j
  · split_ifs <;> simp
  · simp
  · split_ifs <;> simp

/-- Characterization of sites occupied by a southbound particle after `vertStep`. -/
theorem vertStep_eq_south_iff {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    vertStep U i j = .south ↔
      (U i j = .empty ∧ U (i - 1) j = .south) ∨
        (U i j = .south ∧ U (i + 1) j ≠ .empty) := by
  rw [vertStep_apply]
  cases h : U i j
  · by_cases h1 : U (i - 1) j = .south <;> simp [h1]
  · simp
  · by_cases h1 : U (i + 1) j = .empty <;> simp [h1]

/-- Characterization of empty sites after `vertStep`. -/
theorem vertStep_eq_empty_iff {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    vertStep U i j = .empty ↔
      (U i j = .empty ∧ U (i - 1) j ≠ .south) ∨
        (U i j = .south ∧ U (i + 1) j = .empty) := by
  rw [vertStep_apply]
  cases h : U i j
  · by_cases h1 : U (i - 1) j = .south <;> simp [h1]
  · simp
  · by_cases h1 : U (i + 1) j = .empty <;> simp [h1]

/-- Eastbound occupancy after `detStep` coincides with eastbound occupancy after `horizStep`. -/
@[simp]
theorem detStep_eq_east_iff {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (i : ZMod N₁) (j : ZMod N₂) :
    detStep X i j = .east ↔ horizStep X i j = .east := by
  rw [detStep_def, vertStep_eq_east_iff]

end UpdateMaps

/-! ### Involution Bijections and Conservation Laws -/

section Conservation

/-- Explicit lattice involution pairing each moving eastbound particle `(i, j)` with its vacated
eastern neighbor `(i, j + 1)` and fixing all other sites during `horizStep X`. -/
@[expose] def horizMoveEquiv {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    (ZMod N₁ × ZMod N₂) ≃ (ZMod N₁ × ZMod N₂) :=
  let f : ZMod N₁ × ZMod N₂ → ZMod N₁ × ZMod N₂ := fun p =>
    if X p.1 p.2 = .east ∧ X p.1 (p.2 + 1) = .empty then (p.1, p.2 + 1)
    else if X p.1 p.2 = .empty ∧ X p.1 (p.2 - 1) = .east then (p.1, p.2 - 1)
    else p
  have hf : Function.Involutive f := by
    rintro ⟨i, j⟩
    by_cases h1 : X i j = .east ∧ X i (j + 1) = .empty
    · have hinner : f (i, j) = (i, j + 1) := by
        dsimp only [f]
        simp only [eq_true h1, ↓reduceIte]
      rw [hinner]
      dsimp only [f]
      have hnot : ¬ (X i (j + 1) = .east ∧ X i ((j + 1) + 1) = .empty) :=
        fun h => absurd (h1.2.symm.trans h.1) (by decide)
      have hyes : X i (j + 1) = .empty ∧ X i j = .east := ⟨h1.2, h1.1⟩
      simp only [add_sub_cancel_right, eq_false hnot, eq_true hyes, ↓reduceIte]
    · by_cases h2 : X i j = .empty ∧ X i (j - 1) = .east
      · have hinner : f (i, j) = (i, j - 1) := by
          dsimp only [f]
          simp only [eq_false h1, eq_true h2, ↓reduceIte]
        rw [hinner]
        dsimp only [f]
        have hyes : X i (j - 1) = .east ∧ X i j = .empty := ⟨h2.2, h2.1⟩
        simp only [sub_add_cancel, eq_true hyes, ↓reduceIte]
      · have hinner : f (i, j) = (i, j) := by
          dsimp only [f]
          simp only [eq_false h1, eq_false h2, ↓reduceIte]
        rw [hinner, hinner]
  ⟨f, f, hf, hf⟩

/-- Pointwise evaluation of `horizMoveEquiv`. -/
@[simp]
theorem horizMoveEquiv_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    horizMoveEquiv X p =
      if X p.1 p.2 = .east ∧ X p.1 (p.2 + 1) = .empty then (p.1, p.2 + 1)
      else if X p.1 p.2 = .empty ∧ X p.1 (p.2 - 1) = .east then (p.1, p.2 - 1)
      else p := rfl

/-- `horizMoveEquiv X` is self-inverse. -/
@[simp]
theorem horizMoveEquiv_symm {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    (horizMoveEquiv X).symm = horizMoveEquiv X := rfl

/-- `horizMoveEquiv X` is an involution on `ZMod N₁ × ZMod N₂`. -/
theorem horizMoveEquiv_involutive {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    Function.Involutive (horizMoveEquiv X) :=
  (horizMoveEquiv X).left_inv

/-- Explicit lattice involution pairing each moving southbound particle `(i, j)` with its vacated
southern neighbor `(i + 1, j)` and fixing all other sites during `vertStep U`. -/
@[expose] def vertMoveEquiv {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    (ZMod N₁ × ZMod N₂) ≃ (ZMod N₁ × ZMod N₂) :=
  let f : ZMod N₁ × ZMod N₂ → ZMod N₁ × ZMod N₂ := fun p =>
    if U p.1 p.2 = .south ∧ U (p.1 + 1) p.2 = .empty then (p.1 + 1, p.2)
    else if U p.1 p.2 = .empty ∧ U (p.1 - 1) p.2 = .south then (p.1 - 1, p.2)
    else p
  have hf : Function.Involutive f := by
    rintro ⟨i, j⟩
    by_cases h1 : U i j = .south ∧ U (i + 1) j = .empty
    · have hinner : f (i, j) = (i + 1, j) := by
        dsimp only [f]
        simp only [eq_true h1, ↓reduceIte]
      rw [hinner]
      dsimp only [f]
      have hnot : ¬ (U (i + 1) j = .south ∧ U ((i + 1) + 1) j = .empty) :=
        fun h => absurd (h1.2.symm.trans h.1) (by decide)
      have hyes : U (i + 1) j = .empty ∧ U i j = .south := ⟨h1.2, h1.1⟩
      simp only [add_sub_cancel_right, eq_false hnot, eq_true hyes, ↓reduceIte]
    · by_cases h2 : U i j = .empty ∧ U (i - 1) j = .south
      · have hinner : f (i, j) = (i - 1, j) := by
          dsimp only [f]
          simp only [eq_false h1, eq_true h2, ↓reduceIte]
        rw [hinner]
        dsimp only [f]
        have hyes : U (i - 1) j = .south ∧ U i j = .empty := ⟨h2.2, h2.1⟩
        simp only [sub_add_cancel, eq_true hyes, ↓reduceIte]
      · have hinner : f (i, j) = (i, j) := by
          dsimp only [f]
          simp only [eq_false h1, eq_false h2, ↓reduceIte]
        rw [hinner, hinner]
  ⟨f, f, hf, hf⟩

/-- Pointwise evaluation of `vertMoveEquiv`. -/
@[simp]
theorem vertMoveEquiv_apply {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    vertMoveEquiv U p =
      if U p.1 p.2 = .south ∧ U (p.1 + 1) p.2 = .empty then (p.1 + 1, p.2)
      else if U p.1 p.2 = .empty ∧ U (p.1 - 1) p.2 = .south then (p.1 - 1, p.2)
      else p := rfl

/-- `vertMoveEquiv U` is self-inverse. -/
@[simp]
theorem vertMoveEquiv_symm {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    (vertMoveEquiv U).symm = vertMoveEquiv U := rfl

/-- `vertMoveEquiv U` is an involution on `ZMod N₁ × ZMod N₂`. -/
theorem vertMoveEquiv_involutive {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    Function.Involutive (vertMoveEquiv U) :=
  (vertMoveEquiv U).left_inv

/-- Composite lattice bijection tracking cell values across one full deterministic BML step
`detStep X = vertStep (horizStep X)`. -/
@[expose] def detMoveEquiv {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    (ZMod N₁ × ZMod N₂) ≃ (ZMod N₁ × ZMod N₂) :=
  (horizMoveEquiv X).trans (vertMoveEquiv (horizStep X))

/-- Definitional unfolding of `detMoveEquiv`. -/
theorem detMoveEquiv_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    detMoveEquiv X = (horizMoveEquiv X).trans (vertMoveEquiv (horizStep X)) := rfl

/-- Pointwise evaluation of `detMoveEquiv`. -/
@[simp]
theorem detMoveEquiv_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (p : ZMod N₁ × ZMod N₂) :
    detMoveEquiv X p = vertMoveEquiv (horizStep X) (horizMoveEquiv X p) := rfl

/-- Exact transport of cell values along `horizMoveEquiv X` under `horizStep X`. -/
theorem horizStep_horizMoveEquiv {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) :
    horizStep X (horizMoveEquiv X p).1 (horizMoveEquiv X p).2 = X p.1 p.2 := by
  rcases p with ⟨i, j⟩
  simp only [horizMoveEquiv_apply]
  split_ifs with h1 h2
  · obtain ⟨h1a, h1b⟩ := h1
    simp [horizStep_apply, h1b, h1a]
  · obtain ⟨h2a, h2b⟩ := h2
    simp [horizStep_apply, h2b, h2a]
  · cases h : X i j
    · have hne : X i (j - 1) ≠ .east := fun h' => h2 ⟨h, h'⟩
      simp [horizStep_apply, h, hne]
    · have hne : X i (j + 1) ≠ .empty := fun h' => h1 ⟨h, h'⟩
      simp [horizStep_apply, h, hne]
    · simp [horizStep_apply, h]

/-- Exact transport of cell values along `vertMoveEquiv U` under `vertStep U`. -/
theorem vertStep_vertMoveEquiv {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) :
    vertStep U (vertMoveEquiv U p).1 (vertMoveEquiv U p).2 = U p.1 p.2 := by
  rcases p with ⟨i, j⟩
  simp only [vertMoveEquiv_apply]
  split_ifs with h1 h2
  · obtain ⟨h1a, h1b⟩ := h1
    simp [vertStep_apply, h1b, h1a]
  · obtain ⟨h2a, h2b⟩ := h2
    simp [vertStep_apply, h2b, h2a]
  · cases h : U i j
    · have hne : U (i - 1) j ≠ .south := fun h' => h2 ⟨h, h'⟩
      simp [vertStep_apply, h, hne]
    · simp [vertStep_apply, h]
    · have hne : U (i + 1) j ≠ .empty := fun h' => h1 ⟨h, h'⟩
      simp [vertStep_apply, h, hne]

/-- Exact transport of cell values along `detMoveEquiv X` under `detStep X`. -/
theorem detStep_detMoveEquiv {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂)
    (p : ZMod N₁ × ZMod N₂) :
    detStep X (detMoveEquiv X p).1 (detMoveEquiv X p).2 = X p.1 p.2 := by
  rw [detStep_def, detMoveEquiv_apply]
  exact (vertStep_vertMoveEquiv (horizStep X) (horizMoveEquiv X p)).trans
    (horizStep_horizMoveEquiv X p)

private theorem card_filter_eq_of_equiv {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X Y : BMLConfig N₁ N₂) (σ : (ZMod N₁ × ZMod N₂) ≃ (ZMod N₁ × ZMod N₂))
    (h : ∀ p, Y (σ p).1 (σ p).2 = X p.1 p.2) (c : BMLCell) :
    (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => Y p.1 p.2 = c).card =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => X p.1 p.2 = c).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p => ⟨σ.symm p.1, by rw [← h (σ.symm p.1), σ.apply_symm_apply]; exact p.2⟩
      invFun := fun q => ⟨σ q.1, (h q.1).trans q.2⟩
      left_inv := fun p => Subtype.ext (σ.apply_symm_apply p.1)
      right_inv := fun q => Subtype.ext (σ.symm_apply_apply q.1) }

/-- Conservation of eastbound particle count under `horizStep`. -/
@[simp]
theorem eastCount_horizStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    eastCount (horizStep X) = eastCount X :=
  card_filter_eq_of_equiv X (horizStep X) (horizMoveEquiv X)
    (horizStep_horizMoveEquiv X) .east

/-- Conservation of southbound particle count under `horizStep`. -/
@[simp]
theorem southCount_horizStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    southCount (horizStep X) = southCount X :=
  card_filter_eq_of_equiv X (horizStep X) (horizMoveEquiv X)
    (horizStep_horizMoveEquiv X) .south

/-- Conservation of total particle count under `horizStep`. -/
@[simp]
theorem totalCount_horizStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    totalCount (horizStep X) = totalCount X := by
  simp [totalCount_def]

/-- Conservation of eastbound particle count under `vertStep`. -/
@[simp]
theorem eastCount_vertStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (U : BMLConfig N₁ N₂) :
    eastCount (vertStep U) = eastCount U :=
  card_filter_eq_of_equiv U (vertStep U) (vertMoveEquiv U)
    (vertStep_vertMoveEquiv U) .east

/-- Conservation of southbound particle count under `vertStep`. -/
@[simp]
theorem southCount_vertStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (U : BMLConfig N₁ N₂) :
    southCount (vertStep U) = southCount U :=
  card_filter_eq_of_equiv U (vertStep U) (vertMoveEquiv U)
    (vertStep_vertMoveEquiv U) .south

/-- Conservation of total particle count under `vertStep`. -/
@[simp]
theorem totalCount_vertStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (U : BMLConfig N₁ N₂) :
    totalCount (vertStep U) = totalCount U := by
  simp [totalCount_def]

/-- Conservation of eastbound particle count under `detStep`. -/
@[simp]
theorem eastCount_detStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    eastCount (detStep X) = eastCount X :=
  card_filter_eq_of_equiv X (detStep X) (detMoveEquiv X)
    (detStep_detMoveEquiv X) .east

/-- Conservation of southbound particle count under `detStep`. -/
@[simp]
theorem southCount_detStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    southCount (detStep X) = southCount X :=
  card_filter_eq_of_equiv X (detStep X) (detMoveEquiv X)
    (detStep_detMoveEquiv X) .south

/-- Conservation of total particle count under `detStep`. -/
@[simp]
theorem totalCount_detStep {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (X : BMLConfig N₁ N₂) :
    totalCount (detStep X) = totalCount X := by
  simp [totalCount_def]

/-- Conservation of eastbound particle count along arbitrary iterates `detStep^[t]`. -/
@[simp]
theorem eastCount_detStep_iterate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) (t : ℕ) :
    eastCount (detStep^[t] X) = eastCount X := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', eastCount_detStep, ih]

/-- Conservation of southbound particle count along arbitrary iterates `detStep^[t]`. -/
@[simp]
theorem southCount_detStep_iterate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) (t : ℕ) :
    southCount (detStep^[t] X) = southCount X := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', southCount_detStep, ih]

/-- Conservation of total particle count along arbitrary iterates `detStep^[t]`. -/
@[simp]
theorem totalCount_detStep_iterate {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) (t : ℕ) :
    totalCount (detStep^[t] X) = totalCount X := by
  simp [totalCount_def]

/-- Forward invariance of particle-count sectors `configSet N₁ N₂ m₁ m₂` under `detStep`. -/
theorem detStep_mem_configSet {N₁ N₂ m₁ m₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {X : BMLConfig N₁ N₂} (hX : X ∈ configSet N₁ N₂ m₁ m₂) :
    detStep X ∈ configSet N₁ N₂ m₁ m₂ := by
  simpa [mem_configSet_iff] using hX

/-- Forward invariance of `configSet N₁ N₂ m₁ m₂` along arbitrary iterates `detStep^[t]`. -/
theorem detStep_iterate_mem_configSet {N₁ N₂ m₁ m₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {X : BMLConfig N₁ N₂} (hX : X ∈ configSet N₁ N₂ m₁ m₂) (t : ℕ) :
    detStep^[t] X ∈ configSet N₁ N₂ m₁ m₂ := by
  simpa [mem_configSet_iff] using hX

end Conservation

/-! ### Free-Step and Free-Movement Predicates -/

section FreeMovement

/-- A configuration `X` has an unobstructed horizontal half-step (`IsFreeHorizStep X`) when every
eastbound particle in `X` has an empty eastern neighbor `(i, j + 1)`. -/
@[expose] def IsFreeHorizStep {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : Prop :=
  ∀ i j, X i j = .east → X i (j + 1) = .empty

/-- Definitional unfolding of `IsFreeHorizStep`. -/
theorem isFreeHorizStep_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    IsFreeHorizStep X ↔ ∀ i j, X i j = .east → X i (j + 1) = .empty := Iff.rfl

/-- A configuration `U` has an unobstructed vertical half-step (`IsFreeVertStep U`) when every
southbound particle in `U` has an empty southern neighbor `(i + 1, j)`. -/
@[expose] def IsFreeVertStep {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) : Prop :=
  ∀ i j, U i j = .south → U (i + 1) j = .empty

/-- Definitional unfolding of `IsFreeVertStep`. -/
theorem isFreeVertStep_def {N₁ N₂ : ℕ} (U : BMLConfig N₁ N₂) :
    IsFreeVertStep U ↔ ∀ i j, U i j = .south → U (i + 1) j = .empty := Iff.rfl

/-- A configuration `X` undergoes an unobstructed full deterministic step (`IsFreeStep X`) when
both its horizontal half-step on `X` and its vertical half-step on `horizStep X` are unobstructed.
-/
@[expose] def IsFreeStep {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : Prop :=
  IsFreeHorizStep X ∧ IsFreeVertStep (horizStep X)

/-- Definitional unfolding of `IsFreeStep`. -/
theorem isFreeStep_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    IsFreeStep X ↔ IsFreeHorizStep X ∧ IsFreeVertStep (horizStep X) := Iff.rfl

/-- A configuration `X` enters the free-flow regime (`IsFreeMovement X`) when there exists a time
`t₀ : ℕ` from which every subsequent deterministic step `detStep^[t] X` (`t ≥ t₀`) is free. -/
@[expose] def IsFreeMovement {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, IsFreeStep (detStep^[t] X)

/-- Definitional unfolding of `IsFreeMovement`. -/
theorem isFreeMovement_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    IsFreeMovement X ↔ ∃ t₀ : ℕ, ∀ t ≥ t₀, IsFreeStep (detStep^[t] X) := Iff.rfl

/-- Under an unobstructed horizontal half-step, an eastbound particle at `(i, j)` advances to
`(i, j + 1)`. -/
theorem horizStep_east_of_isFreeHorizStep {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂}
    (hfree : IsFreeHorizStep X) {i : ZMod N₁} {j : ZMod N₂} (hX : X i j = .east) :
    horizStep X i (j + 1) = .east := by
  have hempty : X i (j + 1) = .empty := hfree i j hX
  simp [horizStep_apply, hempty, hX]

/-- Under an unobstructed horizontal half-step, an eastbound particle at `(i, j)` leaves `(i, j)`
empty after `horizStep`. -/
theorem horizStep_empty_of_isFreeHorizStep {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂}
    (hfree : IsFreeHorizStep X) {i : ZMod N₁} {j : ZMod N₂} (hX : X i j = .east) :
    horizStep X i j = .empty := by
  have hempty : X i (j + 1) = .empty := hfree i j hX
  simp [horizStep_apply, hempty, hX]

/-- Under an unobstructed vertical half-step, a southbound particle at `(i, j)` advances to
`(i + 1, j)`. -/
theorem vertStep_south_of_isFreeVertStep {N₁ N₂ : ℕ} {U : BMLConfig N₁ N₂}
    (hfree : IsFreeVertStep U) {i : ZMod N₁} {j : ZMod N₂} (hU : U i j = .south) :
    vertStep U (i + 1) j = .south := by
  have hempty : U (i + 1) j = .empty := hfree i j hU
  simp [vertStep_apply, hempty, hU]

/-- Under an unobstructed vertical half-step, a southbound particle at `(i, j)` leaves `(i, j)`
empty after `vertStep`. -/
theorem vertStep_empty_of_isFreeVertStep {N₁ N₂ : ℕ} {U : BMLConfig N₁ N₂}
    (hfree : IsFreeVertStep U) {i : ZMod N₁} {j : ZMod N₂} (hU : U i j = .south) :
    vertStep U i j = .empty := by
  have hempty : U (i + 1) j = .empty := hfree i j hU
  simp [vertStep_apply, hempty, hU]

/-- Under an unobstructed full step `IsFreeStep X`, every eastbound particle at `(i, j)` advances
to `(i, j + 1)`. -/
theorem detStep_east_of_isFreeStep {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂}
    (hfree : IsFreeStep X) {i : ZMod N₁} {j : ZMod N₂} (hX : X i j = .east) :
    detStep X i (j + 1) = .east := by
  rw [detStep_eq_east_iff]
  exact horizStep_east_of_isFreeHorizStep hfree.1 hX

/-- Under an unobstructed full step `IsFreeStep X`, every southbound particle at `(i, j)` advances
to `(i + 1, j)`. -/
theorem detStep_south_of_isFreeStep {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂}
    (hfree : IsFreeStep X) {i : ZMod N₁} {j : ZMod N₂} (hX : X i j = .south) :
    detStep X (i + 1) j = .south := by
  rw [detStep_def]
  refine vertStep_south_of_isFreeVertStep hfree.2 ?_
  exact (horizStep_eq_south_iff X i j).mpr hX

/-- Multi-step ballistic propagation of eastbound particles along `s` consecutive free steps:
if every step `k < s` is free, an eastbound particle at `(i, j)` reaches `(i, j + s)` after `s`
steps. -/
theorem detStep_iterate_east_of_free {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂} {s : ℕ}
    (hfree : ∀ k < s, IsFreeStep (detStep^[k] X)) {i : ZMod N₁} {j : ZMod N₂}
    (hX : X i j = .east) :
    (detStep^[s] X) i (j + s) = .east := by
  induction s with
  | zero => simpa using hX
  | succ s ih =>
    have hs : (detStep^[s] X) i (j + s) = .east :=
      ih fun k hk => hfree k (Nat.lt_succ_of_lt hk)
    rw [Function.iterate_succ_apply']
    have hstep := detStep_east_of_isFreeStep (hfree s (Nat.lt_succ_self s)) hs
    have hj : (j + (s : ZMod N₂)) + 1 = j + ((s + 1 : ℕ) : ZMod N₂) := by
      push_cast
      ring
    rwa [hj] at hstep

/-- Multi-step ballistic propagation of southbound particles along `s` consecutive free steps:
if every step `k < s` is free, a southbound particle at `(i, j)` reaches `(i + s, j)` after `s`
steps. -/
theorem detStep_iterate_south_of_free {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂} {s : ℕ}
    (hfree : ∀ k < s, IsFreeStep (detStep^[k] X)) {i : ZMod N₁} {j : ZMod N₂}
    (hX : X i j = .south) :
    (detStep^[s] X) (i + s) j = .south := by
  induction s with
  | zero => simpa using hX
  | succ s ih =>
    have hs : (detStep^[s] X) (i + s) j = .south :=
      ih fun k hk => hfree k (Nat.lt_succ_of_lt hk)
    rw [Function.iterate_succ_apply']
    have hstep := detStep_south_of_isFreeStep (hfree s (Nat.lt_succ_self s)) hs
    have hi : (i + (s : ZMod N₁)) + 1 = i + ((s + 1 : ℕ) : ZMod N₁) := by
      push_cast
      ring
    rwa [hi] at hstep

/-- Under `IsFreeMovement X`, after the onset time `t₀`, every eastbound particle present at
step `t₀` advances one column east per step for all `t ≥ t₀`. -/
theorem detStep_iterate_east_of_isFreeMovement {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂}
    (hfree : IsFreeMovement X) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ i j,
      (detStep^[t₀] X) i j = .east → (detStep^[t] X) i (j + (t - t₀ : ℕ)) = .east := by
  obtain ⟨t₀, ht₀⟩ := hfree
  refine ⟨t₀, fun t ht i j hij => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, add_comm t₀ s, Function.iterate_add_apply]
  refine detStep_iterate_east_of_free (fun k _ => ?_) hij
  rw [← Function.iterate_add_apply, add_comm k t₀]
  exact ht₀ (t₀ + k) (Nat.le_add_right t₀ k)

/-- Under `IsFreeMovement X`, after the onset time `t₀`, every southbound particle present at
step `t₀` advances one row south per step for all `t ≥ t₀`. -/
theorem detStep_iterate_south_of_isFreeMovement {N₁ N₂ : ℕ} {X : BMLConfig N₁ N₂}
    (hfree : IsFreeMovement X) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ i j,
      (detStep^[t₀] X) i j = .south → (detStep^[t] X) (i + (t - t₀ : ℕ)) j = .south := by
  obtain ⟨t₀, ht₀⟩ := hfree
  refine ⟨t₀, fun t ht i j hij => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, add_comm t₀ s, Function.iterate_add_apply]
  refine detStep_iterate_south_of_free (fun k _ => ?_) hij
  rw [← Function.iterate_add_apply, add_comm k t₀]
  exact ht₀ (t₀ + k) (Nat.le_add_right t₀ k)

end FreeMovement

/-! ### Non-Vacuity and Dynamical Regime Witnesses -/

section Witnesses

private def freeFlowSample : BMLConfig 3 3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then .east
    else if i = 1 ∧ j = 1 then .south
    else .empty

private theorem freeFlowSample_period : detStep^[3] freeFlowSample = freeFlowSample := by
  decide

private theorem freeFlowSample_iterate_mod (t : ℕ) :
    detStep^[t] freeFlowSample = detStep^[t % 3] freeFlowSample := by
  have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  congr 1
  induction (t / 3) with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, freeFlowSample_period]

/-- Non-vacuity witness on the `3 × 3` torus: `configSet 3 3 1 1` is inhabited by a
configuration with both eastbound and southbound particles undergoing periodic free movement. -/
theorem exists_freeMovement_in_configSet :
    ∃ X ∈ configSet 3 3 1 1, IsFreeMovement X := by
  refine ⟨freeFlowSample, ⟨by decide, by decide⟩, 0, fun t _ => ?_⟩
  rw [freeFlowSample_iterate_mod]
  have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hmod with h | h | h <;> rw [h] <;>
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

private def jammedSample : BMLConfig 2 2 :=
  Matrix.of fun i j => if i = j then .east else .south

private theorem jammedSample_fixed : detStep jammedSample = jammedSample := by
  decide

private theorem jammedSample_not_free : ¬ IsFreeStep jammedSample := by
  intro hfree
  have h00 : jammedSample 0 0 = .east := rfl
  have h01 : jammedSample 0 (0 + 1) = .empty := hfree.1 0 0 h00
  exact absurd h01 (by decide)

/-- Dynamical separation witness on the `2 × 2` torus: `configSet 2 2 2 2` contains a completely
jammed fixed point of `detStep` that does not enter free movement. -/
theorem exists_jammed_fixedPt_in_configSet :
    ∃ X ∈ configSet 2 2 2 2, detStep X = X ∧ ¬ IsFreeMovement X := by
  refine ⟨jammedSample, ⟨by decide, by decide⟩, jammedSample_fixed, ?_⟩
  rintro ⟨t₀, ht₀⟩
  have hiter : ∀ t, detStep^[t] jammedSample = jammedSample := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, jammedSample_fixed]
  have hfree0 : IsFreeStep jammedSample := by
    simpa only [hiter t₀] using ht₀ t₀ le_rfl
  exact jammedSample_not_free hfree0

end Witnesses

end PaperLib.Dynamics
