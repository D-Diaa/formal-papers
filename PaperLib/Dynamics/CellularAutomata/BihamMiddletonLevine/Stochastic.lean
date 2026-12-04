module

public import PaperLib.Dynamics.CellularAutomata.BihamMiddletonLevine.Basic

import PaperLib.Dynamics.CellularAutomata.BihamMiddletonLevine.CongruenceObstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Relational and Stochastic-Direction-Choice Biham–Middleton–Levine Dynamics

This module develops the occupancy-projection relational dynamics for the Biham–Middleton–Levine
(BML) traffic cellular automaton with stochastic direction choice on the discrete torus
$(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$:

1. **Occupancy matrices and particle-count sectors**: `PaperLib.Dynamics.occupancyOf`,
   `PaperLib.Dynamics.occupancyCount`, and `PaperLib.Dynamics.occupancySet N₁ N₂ m`, together with
   the lift existence theorem `PaperLib.Dynamics.exists_config_occupancyOf_eq` showing that every
   occupancy matrix `D` with `occupancyCount D = m₁ + m₂` lifts to a configuration in
   `configSet N₁ N₂ m₁ m₂`.
2. **Single-step and multi-step relational dynamics**: `PaperLib.Dynamics.stochasticStepRel` and
   `PaperLib.Dynamics.stochasticStepRelPow`, modeling arbitrary admissible particle-type
   assignments at each discrete step followed by synchronous BML movement, together with
   particle-count invariance and deterministic trajectory projection
   (`stochasticStepRelPow_of_detStep_iterate`).
3. **Free-movement obstruction and sharpness**: `PaperLib.Dynamics.IsStochasticFreeStep`,
   `PaperLib.Dynamics.IsStochasticFreeMovement`, and the obstruction theorem
   `PaperLib.Dynamics.not_isStochasticFreeMovement_of_gcd_lt_three` proving that no occupancy
   matrix with `2 ≤ occupancyCount D` enters stochastic free movement when `Nat.gcd N₁ N₂ < 3`,
   along with sharpness witnesses for `occupancyCount D ≤ 1` on `2 × 2` and `occupancyCount D = 2`
   on `3 × 3`.

## Main declarations

- `PaperLib.Dynamics.occupancyOf`, `PaperLib.Dynamics.occupancyOf_def`,
  `PaperLib.Dynamics.occupancyOf_apply`
- `PaperLib.Dynamics.occupancyCount`, `PaperLib.Dynamics.occupancyCount_def`,
  `PaperLib.Dynamics.occupancyCount_occupancyOf`, `PaperLib.Dynamics.occupancyCount_le`
- `PaperLib.Dynamics.occupancySet`, `PaperLib.Dynamics.occupancySet_def`,
  `PaperLib.Dynamics.mem_occupancySet_iff`, `PaperLib.Dynamics.occupancyOf_mem_occupancySet_iff`,
  `PaperLib.Dynamics.exists_config_occupancyOf_eq`
- `PaperLib.Dynamics.stochasticStepRel`, `PaperLib.Dynamics.stochasticStepRel_def`,
  `PaperLib.Dynamics.stochasticStepRel_occupancyOf`,
  `PaperLib.Dynamics.occupancyCount_eq_of_stochasticStepRel`,
  `PaperLib.Dynamics.mem_occupancySet_of_stochasticStepRel`
- `PaperLib.Dynamics.stochasticStepRelPow`, `PaperLib.Dynamics.stochasticStepRelPow_zero`,
  `PaperLib.Dynamics.stochasticStepRelPow_succ`, `PaperLib.Dynamics.stochasticStepRelPow_one`,
  `PaperLib.Dynamics.stochasticStepRelPow_trans`,
  `PaperLib.Dynamics.stochasticStepRelPow_of_detStep_iterate`,
  `PaperLib.Dynamics.occupancyCount_eq_of_stochasticStepRelPow`,
  `PaperLib.Dynamics.mem_occupancySet_of_stochasticStepRelPow`
- `PaperLib.Dynamics.IsStochasticFreeStep`, `PaperLib.Dynamics.isStochasticFreeStep_def`,
  `PaperLib.Dynamics.IsStochasticFreeMovement`, `PaperLib.Dynamics.isStochasticFreeMovement_def`
- `PaperLib.Dynamics.not_isStochasticFreeMovement_of_gcd_lt_three`,
  `PaperLib.Dynamics.exists_isStochasticFreeMovement_of_occupancyCount_le_one`,
  `PaperLib.Dynamics.exists_isStochasticFreeMovement_of_occupancyCount_eq_one`,
  `PaperLib.Dynamics.exists_free_stochastic_trajectory_of_gcd_eq_three`
-/

public section

namespace PaperLib.Dynamics

/-! ### Occupancy Matrices and Configuration Lifts -/

section Occupancy

/-- Occupancy matrix `D : Matrix (ZMod N₁) (ZMod N₂) Bool` recording which sites of a BML
configuration `X : BMLConfig N₁ N₂` are occupied by a particle (`true`) versus empty (`false`). -/
@[expose] def occupancyOf {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) : Matrix (ZMod N₁) (ZMod N₂) Bool :=
  Matrix.of fun i j => (X i j).isParticle

/-- Definitional unfolding of `occupancyOf`. -/
theorem occupancyOf_def {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    occupancyOf X = Matrix.of fun i j => (X i j).isParticle := rfl

@[simp]
theorem occupancyOf_apply {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) (i : ZMod N₁) (j : ZMod N₂) :
    occupancyOf X i j = (X i j).isParticle := rfl

/-- Total number of occupied sites in an occupancy matrix `D : Matrix (ZMod N₁) (ZMod N₂) Bool`. -/
@[expose] def occupancyCount {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (D : Matrix (ZMod N₁) (ZMod N₂) Bool) : ℕ :=
  (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => D p.1 p.2 = true).card

/-- Definitional unfolding of `occupancyCount`. -/
theorem occupancyCount_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (D : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    occupancyCount D =
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => D p.1 p.2 = true).card := rfl

/-- The occupancy count of `occupancyOf X` equals `totalCount X`. -/
@[simp]
theorem occupancyCount_occupancyOf {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) :
    occupancyCount (occupancyOf X) = totalCount X := by
  rw [occupancyCount_def, totalCount_eq_card_filter]
  rfl

/-- Lattice capacity bound: `occupancyCount D ≤ N₁ * N₂`. -/
theorem occupancyCount_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (D : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    occupancyCount D ≤ N₁ * N₂ := by
  rw [occupancyCount_def]
  calc
    (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => D p.1 p.2 = true).card
      ≤ (Finset.univ : Finset (ZMod N₁ × ZMod N₂)).card := Finset.card_filter_le _ _
    _ = N₁ * N₂ := by simp [Fintype.card_prod]

/-- Set of `N₁ × N₂` occupancy matrices with exactly `m` occupied sites. -/
@[expose] def occupancySet (N₁ N₂ m : ℕ) [NeZero N₁] [NeZero N₂] :
    Set (Matrix (ZMod N₁) (ZMod N₂) Bool) :=
  {D | occupancyCount D = m}

/-- Definitional unfolding of `occupancySet`. -/
theorem occupancySet_def (N₁ N₂ m : ℕ) [NeZero N₁] [NeZero N₂] :
    occupancySet N₁ N₂ m = {D | occupancyCount D = m} := rfl

/-- Membership characterization for `occupancySet`. -/
@[simp, grind =]
theorem mem_occupancySet_iff (N₁ N₂ m : ℕ) [NeZero N₁] [NeZero N₂]
    (D : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    D ∈ occupancySet N₁ N₂ m ↔ occupancyCount D = m :=
  Iff.rfl

/-- `occupancyOf X ∈ occupancySet N₁ N₂ m` if and only if `totalCount X = m`. -/
theorem occupancyOf_mem_occupancySet_iff {N₁ N₂ m : ℕ} [NeZero N₁] [NeZero N₂]
    (X : BMLConfig N₁ N₂) :
    occupancyOf X ∈ occupancySet N₁ N₂ m ↔ totalCount X = m := by
  simp [mem_occupancySet_iff]

/-- Every occupancy matrix `D` with `occupancyCount D = m₁ + m₂` lifts to a configuration
`X ∈ configSet N₁ N₂ m₁ m₂` satisfying `occupancyOf X = D`. -/
theorem exists_config_occupancyOf_eq {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (D : Matrix (ZMod N₁) (ZMod N₂) Bool) {m₁ m₂ : ℕ} (hm : m₁ + m₂ = occupancyCount D) :
    ∃ X ∈ configSet N₁ N₂ m₁ m₂, occupancyOf X = D := by
  classical
  set S : Finset (ZMod N₁ × ZMod N₂) :=
    Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => D p.1 p.2 = true
  have hm₂_le : m₂ ≤ S.card := by
    have hcard : S.card = occupancyCount D := rfl
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hm₂_le
  let X : BMLConfig N₁ N₂ := Matrix.of fun i j =>
    if (i, j) ∈ T then BMLCell.south
    else if D i j then BMLCell.east
    else BMLCell.empty
  have hocc : occupancyOf X = D := by
    ext i j
    simp only [occupancyOf_apply, X, Matrix.of_apply]
    split_ifs with hT hD
    · have hS : (i, j) ∈ S := hTS hT
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp [hS]
    · simp [hD]
    · simp [hD]
  have hsouth : southCount X = m₂ := by
    rw [southCount_def]
    have hfilt :
        (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ => X p.1 p.2 = .south) = T := by
      ext p
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, X, Matrix.of_apply]
      by_cases hpT : (p.1, p.2) ∈ T
      · simp [hpT]
      · by_cases hpD : D p.1 p.2 = true <;> simp [hpT, hpD]
    rw [hfilt, hTcard]
  have htot : eastCount X + southCount X = m₁ + m₂ := by
    calc
      eastCount X + southCount X = totalCount X := rfl
      _ = occupancyCount (occupancyOf X) := (occupancyCount_occupancyOf X).symm
      _ = occupancyCount D := by rw [hocc]
      _ = m₁ + m₂ := hm.symm
  refine ⟨X, ?_, hocc⟩
  rw [mem_configSet_iff]
  exact ⟨by omega, hsouth⟩

end Occupancy

/-! ### Relational Transition Dynamics -/

section RelationalDynamics

/-- Single-step relational transition `stochasticStepRel D₁ D₂`: `D₂` is the occupancy matrix of
`detStep X` for some particle-type assignment `X` with `occupancyOf X = D₁`. -/
@[expose] def stochasticStepRel {N₁ N₂ : ℕ}
    (D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool) : Prop :=
  ∃ X : BMLConfig N₁ N₂, occupancyOf X = D₁ ∧ occupancyOf (detStep X) = D₂

/-- Definitional unfolding of `stochasticStepRel`. -/
theorem stochasticStepRel_def {N₁ N₂ : ℕ}
    (D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    stochasticStepRel D₁ D₂ ↔
      ∃ X : BMLConfig N₁ N₂, occupancyOf X = D₁ ∧ occupancyOf (detStep X) = D₂ :=
  Iff.rfl

/-- Every deterministic step `X ↦ detStep X` induces a single-step relational transition on
occupancy matrices. -/
theorem stochasticStepRel_occupancyOf {N₁ N₂ : ℕ} (X : BMLConfig N₁ N₂) :
    stochasticStepRel (occupancyOf X) (occupancyOf (detStep X)) :=
  ⟨X, rfl, rfl⟩

/-- `stochasticStepRel` preserves `occupancyCount`. -/
theorem occupancyCount_eq_of_stochasticStepRel {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool} (h : stochasticStepRel D₁ D₂) :
    occupancyCount D₂ = occupancyCount D₁ := by
  obtain ⟨X, rfl, rfl⟩ := h
  simp [totalCount_detStep]

/-- `occupancySet N₁ N₂ m` is forward-invariant under `stochasticStepRel`. -/
theorem mem_occupancySet_of_stochasticStepRel {N₁ N₂ m : ℕ} [NeZero N₁] [NeZero N₂]
    {D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool} (h : stochasticStepRel D₁ D₂)
    (hD₁ : D₁ ∈ occupancySet N₁ N₂ m) :
    D₂ ∈ occupancySet N₁ N₂ m := by
  rw [mem_occupancySet_iff] at hD₁ ⊢
  exact (occupancyCount_eq_of_stochasticStepRel h).trans hD₁

/-- `t`-step relational composition `stochasticStepRelPow t D₁ D₂` of `stochasticStepRel`. -/
@[expose] def stochasticStepRelPow {N₁ N₂ : ℕ} :
    ℕ → Matrix (ZMod N₁) (ZMod N₂) Bool → Matrix (ZMod N₁) (ZMod N₂) Bool → Prop
  | 0, D₁, D₂ => D₁ = D₂
  | t + 1, D₁, D₂ => ∃ E, stochasticStepRelPow t D₁ E ∧ stochasticStepRel E D₂

@[simp]
theorem stochasticStepRelPow_zero {N₁ N₂ : ℕ}
    (D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    stochasticStepRelPow 0 D₁ D₂ ↔ D₁ = D₂ :=
  Iff.rfl

@[simp]
theorem stochasticStepRelPow_succ {N₁ N₂ : ℕ} (t : ℕ)
    (D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    stochasticStepRelPow (t + 1) D₁ D₂ ↔
      ∃ E, stochasticStepRelPow t D₁ E ∧ stochasticStepRel E D₂ :=
  Iff.rfl

/-- One-step relational power agrees with `stochasticStepRel`. -/
theorem stochasticStepRelPow_one {N₁ N₂ : ℕ}
    (D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    stochasticStepRelPow 1 D₁ D₂ ↔ stochasticStepRel D₁ D₂ := by
  simp

/-- Transitivity of `stochasticStepRelPow` under addition of step counts. -/
theorem stochasticStepRelPow_trans {N₁ N₂ : ℕ} {s t : ℕ}
    {D₁ D₂ D₃ : Matrix (ZMod N₁) (ZMod N₂) Bool}
    (hs : stochasticStepRelPow s D₁ D₂) (ht : stochasticStepRelPow t D₂ D₃) :
    stochasticStepRelPow (s + t) D₁ D₃ := by
  induction t generalizing D₃ with
  | zero =>
    rw [stochasticStepRelPow_zero] at ht
    subst ht
    simpa using hs
  | succ t ih =>
    obtain ⟨E, hE, hstep⟩ := ht
    exact ⟨E, ih hE, hstep⟩

/-- Every `t`-step deterministic trajectory `detStep^[t] X` projects to a `t`-step relational
transition from `occupancyOf X` to `occupancyOf (detStep^[t] X)`. -/
theorem stochasticStepRelPow_of_detStep_iterate {N₁ N₂ : ℕ}
    (X : BMLConfig N₁ N₂) (t : ℕ) :
    stochasticStepRelPow t (occupancyOf X) (occupancyOf (detStep^[t] X)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine ⟨occupancyOf (detStep^[t] X), ih, ?_⟩
    rw [Function.iterate_succ_apply']
    exact stochasticStepRel_occupancyOf (detStep^[t] X)

/-- `stochasticStepRelPow t` preserves `occupancyCount`. -/
theorem occupancyCount_eq_of_stochasticStepRelPow {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {t : ℕ} {D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool}
    (h : stochasticStepRelPow t D₁ D₂) :
    occupancyCount D₂ = occupancyCount D₁ := by
  induction t generalizing D₂ with
  | zero =>
    rw [stochasticStepRelPow_zero] at h
    subst h
    rfl
  | succ t ih =>
    obtain ⟨E, hE, hstep⟩ := h
    exact (occupancyCount_eq_of_stochasticStepRel hstep).trans (ih hE)

/-- `occupancySet N₁ N₂ m` is forward-invariant under `stochasticStepRelPow t`. -/
theorem mem_occupancySet_of_stochasticStepRelPow {N₁ N₂ m : ℕ} [NeZero N₁] [NeZero N₂]
    {t : ℕ} {D₁ D₂ : Matrix (ZMod N₁) (ZMod N₂) Bool}
    (h : stochasticStepRelPow t D₁ D₂) (hD₁ : D₁ ∈ occupancySet N₁ N₂ m) :
    D₂ ∈ occupancySet N₁ N₂ m := by
  rw [mem_occupancySet_iff] at hD₁ ⊢
  exact (occupancyCount_eq_of_stochasticStepRelPow h).trans hD₁

end RelationalDynamics

/-! ### Stochastic Free-Movement Obstruction and Sharpness -/

section ObstructionAndSharpness

/-- An occupancy matrix `D` has an unobstructed stochastic step (`IsStochasticFreeStep D`) when
every particle-type assignment `X` lifting `D` undergoes an unobstructed full step `IsFreeStep X`.
-/
@[expose] def IsStochasticFreeStep {N₁ N₂ : ℕ} (D : Matrix (ZMod N₁) (ZMod N₂) Bool) : Prop :=
  ∀ X : BMLConfig N₁ N₂, occupancyOf X = D → IsFreeStep X

/-- Definitional unfolding of `IsStochasticFreeStep`. -/
theorem isStochasticFreeStep_def {N₁ N₂ : ℕ} (D : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    IsStochasticFreeStep D ↔ ∀ X : BMLConfig N₁ N₂, occupancyOf X = D → IsFreeStep X :=
  Iff.rfl

/-- An occupancy matrix `D` enters stochastic free movement (`IsStochasticFreeMovement D`) when
there exists `t₀ : ℕ` such that every `t`-step reachable occupancy matrix `E` (`t ≥ t₀`)
satisfies `IsStochasticFreeStep E`. -/
@[expose] def IsStochasticFreeMovement {N₁ N₂ : ℕ} (D : Matrix (ZMod N₁) (ZMod N₂) Bool) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ E : Matrix (ZMod N₁) (ZMod N₂) Bool,
    stochasticStepRelPow t D E → IsStochasticFreeStep E

/-- Definitional unfolding of `IsStochasticFreeMovement`. -/
theorem isStochasticFreeMovement_def {N₁ N₂ : ℕ} (D : Matrix (ZMod N₁) (ZMod N₂) Bool) :
    IsStochasticFreeMovement D ↔
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ E : Matrix (ZMod N₁) (ZMod N₂) Bool,
        stochasticStepRelPow t D E → IsStochasticFreeStep E :=
  Iff.rfl

/-- Congruence obstruction in the relational / stochastic-direction-choice BML model: on any
nonempty `N₁ × N₂` torus with `Nat.gcd N₁ N₂ < 3`, no occupancy matrix containing at least two
particles (`2 ≤ occupancyCount D`) enters stochastic free movement. -/
theorem not_isStochasticFreeMovement_of_gcd_lt_three {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hgcd : Nat.gcd N₁ N₂ < 3) {D : Matrix (ZMod N₁) (ZMod N₂) Bool}
    (hm : 2 ≤ occupancyCount D) :
    ¬ IsStochasticFreeMovement D := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨Xinit, _, hXinit⟩ :=
    exists_config_occupancyOf_eq D (m₁ := occupancyCount D) (m₂ := 0) (by omega)
  let E₀ : Matrix (ZMod N₁) (ZMod N₂) Bool := occupancyOf (detStep^[t₀] Xinit)
  have hreach₀ : stochasticStepRelPow t₀ D E₀ := by
    rw [← hXinit]
    exact stochasticStepRelPow_of_detStep_iterate Xinit t₀
  have hcount₀ : 2 ≤ occupancyCount E₀ := by
    rw [occupancyCount_eq_of_stochasticStepRelPow hreach₀]
    exact hm
  obtain ⟨X₀, hX₀_mem, hX₀_occ⟩ :=
    exists_config_occupancyOf_eq E₀ (m₁ := occupancyCount E₀ - 1) (m₂ := 1) (by omega)
  rw [mem_configSet_iff] at hX₀_mem
  have hfree₀ : IsFreeMovement X₀ := by
    refine ⟨0, fun s _ => ?_⟩
    have hreach_s : stochasticStepRelPow (t₀ + s) D (occupancyOf (detStep^[s] X₀)) := by
      refine stochasticStepRelPow_trans hreach₀ ?_
      rw [← hX₀_occ]
      exact stochasticStepRelPow_of_detStep_iterate X₀ s
    exact ht₀ (t₀ + s) (Nat.le_add_right t₀ s) _ hreach_s (detStep^[s] X₀) rfl
  exact not_isFreeMovement_of_gcd_lt_three hgcd (by omega) (by omega) hfree₀

/-- Sharpness with respect to `2 ≤ occupancyCount D`: on the `2 × 2` torus
(`Nat.gcd 2 2 = 2 < 3`), every occupancy matrix `D` with `occupancyCount D ≤ 1` undergoes
stochastic free movement from time `t₀ = 0`. -/
theorem exists_isStochasticFreeMovement_of_occupancyCount_le_one
    {D : Matrix (ZMod 2) (ZMod 2) Bool} (hm : occupancyCount D ≤ 1) :
    IsStochasticFreeMovement D := by
  refine ⟨0, fun t _ E hreach => ?_⟩
  have hcountE : occupancyCount E ≤ 1 := by
    rw [occupancyCount_eq_of_stochasticStepRelPow hreach]
    exact hm
  intro X hX
  have htotX : totalCount X ≤ 1 := by
    rw [← occupancyCount_occupancyOf, hX]
    exact hcountE
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hne
    have hocc_j1 : (X i (j + 1)).isParticle = true := by
      cases hcell : X i (j + 1) <;> simp_all
    have hge2 : 2 ≤ occupancyCount (occupancyOf X) := by
      have hsub :
          ({(i, j), (i, j + 1)} : Finset (ZMod 2 × ZMod 2)) ⊆
            Finset.univ.filter fun p : ZMod 2 × ZMod 2 => occupancyOf X p.1 p.2 = true := by
        intro p hp
        rw [Finset.mem_filter]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [Finset.mem_univ, true_and, occupancyOf_apply, hij, BMLCell.isParticle_east]
        · simp only [Finset.mem_univ, true_and, occupancyOf_apply, hocc_j1]
      have hne_pair : (i, j) ≠ (i, j + 1) := by
        intro hpair
        have hj : j = j + 1 := congrArg Prod.snd hpair
        fin_cases j <;> cases hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_pair] at hcard
      exact hcard
    rw [occupancyCount_occupancyOf] at hge2
    omega
  · by_contra hne
    have hocc_i1 : (horizStep X (i + 1) j).isParticle = true := by
      cases hcell : horizStep X (i + 1) j <;> simp_all
    have hge2 : 2 ≤ occupancyCount (occupancyOf (horizStep X)) := by
      have hsub :
          ({(i, j), (i + 1, j)} : Finset (ZMod 2 × ZMod 2)) ⊆
            Finset.univ.filter fun p : ZMod 2 × ZMod 2 =>
              occupancyOf (horizStep X) p.1 p.2 = true := by
        intro p hp
        rw [Finset.mem_filter]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [Finset.mem_univ, true_and, occupancyOf_apply, hij, BMLCell.isParticle_south]
        · simp only [Finset.mem_univ, true_and, occupancyOf_apply, hocc_i1]
      have hne_pair : (i, j) ≠ (i + 1, j) := by
        intro hpair
        have hi : i = i + 1 := congrArg Prod.fst hpair
        fin_cases i <;> cases hi
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_pair] at hcard
      exact hcard
    rw [occupancyCount_occupancyOf, totalCount_horizStep] at hge2
    omega

/-- Sharpness with respect to `2 ≤ occupancyCount D`: on the `2 × 2` torus
(`Nat.gcd 2 2 = 2 < 3`), there exists an occupancy matrix `D` with `occupancyCount D = 1` that
undergoes stochastic free movement. -/
theorem exists_isStochasticFreeMovement_of_occupancyCount_eq_one :
    ∃ D : Matrix (ZMod 2) (ZMod 2) Bool, occupancyCount D = 1 ∧ IsStochasticFreeMovement D := by
  let D : Matrix (ZMod 2) (ZMod 2) Bool := Matrix.of fun i j => decide (i = 0 ∧ j = 0)
  have hcount : occupancyCount D = 1 := by decide
  exact ⟨D, hcount, exists_isStochasticFreeMovement_of_occupancyCount_le_one (by omega)⟩

/-- Sharpness with respect to `Nat.gcd N₁ N₂ < 3`: on the `3 × 3` torus (`Nat.gcd 3 3 = 3`),
there exists an occupancy matrix `D` with `occupancyCount D = 2` admitting an infinite
unobstructed `stochasticStepRel`-trajectory. -/
theorem exists_free_stochastic_trajectory_of_gcd_eq_three :
    ∃ (D : Matrix (ZMod 3) (ZMod 3) Bool) (traj : ℕ → Matrix (ZMod 3) (ZMod 3) Bool),
      occupancyCount D = 2 ∧
      traj 0 = D ∧
      (∀ t : ℕ, stochasticStepRel (traj t) (traj (t + 1))) ∧
      (∀ t : ℕ, ∃ X : BMLConfig 3 3,
        occupancyOf X = traj t ∧ IsFreeStep X ∧ occupancyOf (detStep X) = traj (t + 1)) := by
  obtain ⟨Xinit, hmem, t₀, ht₀⟩ := exists_freeMovement_in_configSet
  let X₀ : BMLConfig 3 3 := detStep^[t₀] Xinit
  have hmem₀ : X₀ ∈ configSet 3 3 1 1 := detStep_iterate_mem_configSet hmem t₀
  rw [mem_configSet_iff] at hmem₀
  refine ⟨occupancyOf X₀, fun t => occupancyOf (detStep^[t] X₀), ?_, rfl, ?_, ?_⟩
  · rw [occupancyCount_occupancyOf, totalCount_def, hmem₀.1, hmem₀.2]
  · intro t
    change stochasticStepRel (occupancyOf (detStep^[t] X₀)) (occupancyOf (detStep^[t + 1] X₀))
    rw [Function.iterate_succ_apply']
    exact stochasticStepRel_occupancyOf (detStep^[t] X₀)
  · intro t
    refine ⟨detStep^[t] X₀, rfl, ?_, ?_⟩
    · have hiter : detStep^[t] X₀ = detStep^[t₀ + t] Xinit := by
        simp only [X₀, ← Function.iterate_add_apply, add_comm]
      rw [hiter]
      exact ht₀ (t₀ + t) (Nat.le_add_right t₀ t)
    · change occupancyOf (detStep (detStep^[t] X₀)) = occupancyOf (detStep^[t + 1] X₀)
      rw [Function.iterate_succ_apply']

end ObstructionAndSharpness

end PaperLib.Dynamics
