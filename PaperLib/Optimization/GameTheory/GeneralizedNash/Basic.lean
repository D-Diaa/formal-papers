module

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import PaperLib.Optimization.GameTheory.Kakutani
import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Generalized Nash Equilibrium Problems, Rosen Slices, and Arrow–Debreu Existence

Foundational theory for generalized Nash equilibrium problems (`GNEP`) and Rosen's
shared-constraint generalized Nash equilibrium problems (`RGNEP`) on `PiLp 2 E`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product player updates**: `PaperLib.GameTheory.playerUpdate`,
   `PaperLib.GameTheory.playerExcept`, `PaperLib.GameTheory.insertExcept`, `@[simp]` API,
   continuity, $\ell^2$ norm/distance identities, and
   `PaperLib.GameTheory.inner_playerUpdate_sub_self`.
2. **Shared-constraint slices and Cavazzuti sets**: `PaperLib.GameTheory.rosenSlice`,
   `PaperLib.GameTheory.rosenSliceMinus`, `PaperLib.GameTheory.rosenProj`,
   `PaperLib.GameTheory.rosenBox`, and `PaperLib.GameTheory.cavazzutiCross`, with inclusion,
   convexity, compactness, and upper hemicontinuity.
3. **Equilibria and Arrow–Debreu existence**: `PaperLib.GameTheory.IsMinNashEquilibriumOn`,
   `PaperLib.GameTheory.IsGenNashEquilibriumOn`, `PaperLib.GameTheory.IsRosenGenNashEquilibrium`,
   bridges, and `PaperLib.GameTheory.exists_isGenNashEquilibriumOn_arrowDebreu` via
   `GameTheory.kakutani_fixed_point`.
4. **Positive and sharpness witnesses**: coupled `GNEP` witness
   (`PaperLib.GameTheory.coupledHalfIntervalXMap`, `PaperLib.GameTheory.coupledNegCoordLoss`,
   `PaperLib.GameTheory.existsUnique_isGenNashEquilibriumOn_coupledHalfInterval`) and
   lower-hemicontinuity sharpness witness (`PaperLib.GameTheory.jumpClosedGraphXMap`,
   `PaperLib.GameTheory.jumpCounterexampleLoss`,
   `PaperLib.GameTheory.exists_upperHemicontinuousOn_not_lowerHemicontinuousOn_no_gnep`).

## Main definitions

- `PaperLib.GameTheory.playerExcept`, `PaperLib.GameTheory.playerUpdate`,
  `PaperLib.GameTheory.insertExcept`: rival subprofiles, unilateral coordinate updates, and
  reassembly on `PiLp 2 E`.
- `PaperLib.GameTheory.rosenProj`, `PaperLib.GameTheory.rosenSlice`,
  `PaperLib.GameTheory.rosenSliceMinus`, `PaperLib.GameTheory.rosenBox`,
  `PaperLib.GameTheory.cavazzutiCross`: coordinate projections, Rosen feasible slices,
  slice-product boxes, and Cavazzuti unilateral deviation crosses.
- `PaperLib.GameTheory.IsMinNashEquilibriumOn`, `PaperLib.GameTheory.IsGenNashEquilibriumOn`,
  `PaperLib.GameTheory.IsRosenGenNashEquilibrium`: minimization Nash, generalized Nash, and Rosen
  shared-constraint equilibrium predicates.
- `PaperLib.GameTheory.coupledHalfIntervalXMap`, `PaperLib.GameTheory.coupledNegCoordLoss`,
  `PaperLib.GameTheory.jumpClosedGraphXMap`, `PaperLib.GameTheory.jumpCounterexampleLoss`:
  coupled existence and lower-hemicontinuity sharpness examples.

## Main results

- `PaperLib.GameTheory.continuous_playerUpdate`, `PaperLib.GameTheory.continuous_playerExcept`,
  `PaperLib.GameTheory.continuous_insertExcept`, `PaperLib.GameTheory.norm_playerUpdate_sub_self`,
  `PaperLib.GameTheory.inner_playerUpdate_sub_self`: topological and Hilbert-space identities for
  unilateral updates.
- `PaperLib.GameTheory.subset_piLpStrategySet_rosenProj`,
  `PaperLib.GameTheory.rosenSlice_subset_rosenProj`, `PaperLib.GameTheory.cavazzutiCross_subset`,
  `PaperLib.GameTheory.cavazzutiCross_subset_rosenBox`, `PaperLib.GameTheory.convex_rosenProj`,
  `PaperLib.GameTheory.convex_rosenSlice`, `PaperLib.GameTheory.isCompact_rosenProj`,
  `PaperLib.GameTheory.isCompact_rosenSlice`,
  `PaperLib.GameTheory.upperHemicontinuousOn_rosenSlice`,
  `PaperLib.GameTheory.upperHemicontinuousOn_rosenSliceMinus`: geometric and semicontinuity
  properties of Rosen slices.
- `PaperLib.GameTheory.exists_isGenNashEquilibriumOn_arrowDebreu`,
  `PaperLib.GameTheory.exists_isMinNashEquilibriumOn_of_quasiconvexOn`: Arrow–Debreu and
  Debreu–Glicksberg–Fan equilibrium existence theorems.
- `PaperLib.GameTheory.existsUnique_isGenNashEquilibriumOn_coupledHalfInterval`,
  `PaperLib.GameTheory.exists_upperHemicontinuousOn_not_lowerHemicontinuousOn_no_gnep`: positive
  coupled witness and lower-hemicontinuity sharpness counterexample.

## References

- K. J. Arrow and G. Debreu, *Existence of an Equilibrium for a Competitive Economy*,
  Econometrica 22 (1954), 265–290, doi:10.2307/1907353.
- J. B. Rosen, *Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*,
  Econometrica 33 (1965), 520–534, doi:10.2307/1911749.
- F. Facchinei and C. Kanzow, *Generalized Nash equilibrium problems*,
  4OR 5 (2007), 173–210, doi:10.1007/s10288-007-0054-4.
- F. Facchinei and C. Kanzow, *Generalized Nash Equilibrium Problems*,
  Annals of Operations Research 175 (2009), 177–211, doi:10.1007/s10479-009-0653-x.
-/

public section

open Filter Set Topology

namespace PaperLib.GameTheory

open _root_.GameTheory

/-! ### Product player updates and rival projections -/

section PlayerUpdate
variable {N : Type*} {E : N → Type*}

/-- Rival-player subprofile `x_{-ν}` obtained by restricting `x : PiLp 2 E` to players `μ ≠ ν`. -/
def playerExcept (x : PiLp 2 E) (ν : N) : ∀ μ : {μ // μ ≠ ν}, E μ.1 := fun μ ↦ x μ.1

/-- Definitional equality for `PaperLib.GameTheory.playerExcept`. -/
theorem playerExcept_def (x : PiLp 2 E) (ν : N) :
    playerExcept x ν = fun μ : {μ // μ ≠ ν} ↦ x μ.1 := by rfl

/-- Pointwise evaluation of `PaperLib.GameTheory.playerExcept`. -/
@[simp, grind =] theorem playerExcept_apply (x : PiLp 2 E) (ν : N) (μ : {μ // μ ≠ ν}) :
    playerExcept x ν μ = x μ.1 := by rfl

section Decidable
variable [DecidableEq N]

/-- Unilateral update of profile `x : PiLp 2 E` replacing player `ν`'s strategy by `y : E ν`. -/
def playerUpdate (x : PiLp 2 E) (ν : N) (y : E ν) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) ν y)

/-- Definitional equality for `PaperLib.GameTheory.playerUpdate`. -/
theorem playerUpdate_def (x : PiLp 2 E) (ν : N) (y : E ν) :
    playerUpdate x ν y = WithLp.toLp 2 (Function.update (WithLp.ofLp x) ν y) := by rfl

/-- Evaluating `playerUpdate x ν y` at the updated player `ν` returns `y`. -/
@[simp, grind =] theorem playerUpdate_self (x : PiLp 2 E) (ν : N) (y : E ν) :
    playerUpdate x ν y ν = y := by simp [playerUpdate]

/-- Evaluating `playerUpdate x ν y` at any player `μ ≠ ν` returns `x μ`. -/
@[simp, grind =] theorem playerUpdate_of_ne (x : PiLp 2 E) {ν μ : N} (h : μ ≠ ν) (y : E ν) :
    playerUpdate x ν y μ = x μ := by simp [playerUpdate, h]

/-- Pointwise evaluation formula for `PaperLib.GameTheory.playerUpdate`. -/
theorem playerUpdate_apply (x : PiLp 2 E) (ν μ : N) (y : E ν) :
    playerUpdate x ν y μ = if h : μ = ν then h ▸ y else x μ := by
  rcases eq_or_ne μ ν with rfl | h <;> simp [*]

/-- Updating player `ν` with her own coordinate `x ν` leaves `x` unchanged. -/
@[simp, grind =] theorem playerUpdate_eq_self (x : PiLp 2 E) (ν : N) :
    playerUpdate x ν (x ν) = x := by simp [playerUpdate]

/-- Successive updates at the same coordinate `ν` overwrite the earlier value. -/
@[simp, grind =] theorem playerUpdate_idem (x : PiLp 2 E) (ν : N) (y z : E ν) :
    playerUpdate (playerUpdate x ν y) ν z = playerUpdate x ν z := by simp [playerUpdate]

/-- Updating player `ν` leaves the rival subprofile `playerExcept x ν` unchanged. -/
@[simp, grind =] theorem playerExcept_playerUpdate (x : PiLp 2 E) (ν : N) (y : E ν) :
    playerExcept (playerUpdate x ν y) ν = playerExcept x ν := by ext μ; simp [μ.2]

/-- Assemble `(y, x_{-ν}) : PiLp 2 E` from `y : E ν` and `xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1`. -/
def insertExcept (ν : N) (y : E ν) (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : PiLp 2 E :=
  WithLp.toLp 2 fun μ ↦ if h : μ = ν then h ▸ y else xMinus ⟨μ, h⟩

/-- Definitional equality for `PaperLib.GameTheory.insertExcept`. -/
theorem insertExcept_def (ν : N) (y : E ν) (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) :
    insertExcept ν y xMinus =
      WithLp.toLp 2 (fun μ ↦ if h : μ = ν then h ▸ y else xMinus ⟨μ, h⟩) := by rfl

/-- Evaluating `insertExcept ν y xMinus` at player `ν` returns `y`. -/
@[simp, grind =] theorem insertExcept_self (ν : N) (y : E ν)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : insertExcept ν y xMinus ν = y := by simp [insertExcept]

/-- Evaluating `insertExcept ν y xMinus` at a rival player `μ ≠ ν` returns `xMinus ⟨μ, h⟩`. -/
@[simp, grind =] theorem insertExcept_of_ne (ν : N) (y : E ν)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) {μ : N} (h : μ ≠ ν) :
    insertExcept ν y xMinus μ = xMinus ⟨μ, h⟩ := by simp [insertExcept, h]

/-- Inserting `y` with rival subprofile `playerExcept x ν` agrees with `playerUpdate x ν y`. -/
@[simp, grind =] theorem insertExcept_playerExcept (x : PiLp 2 E) (ν : N) (y : E ν) :
    insertExcept ν y (playerExcept x ν) = playerUpdate x ν y := by
  ext μ; rcases eq_or_ne μ ν with rfl | h <;> simp [*]

/-- Reassembling `x ν` and `playerExcept x ν` recovers `x`. -/
theorem insertExcept_self_playerExcept (x : PiLp 2 E) (ν : N) :
    insertExcept ν (x ν) (playerExcept x ν) = x := by simp

/-- Restricting `insertExcept ν y xMinus` to rival players `μ ≠ ν` recovers `xMinus`. -/
@[simp, grind =] theorem playerExcept_insertExcept (ν : N) (y : E ν)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) :
    playerExcept (insertExcept ν y xMinus) ν = xMinus := by ext μ; simp [μ.2]

/-- Updating player `ν` after `insertExcept ν y xMinus` replaces `y` by `z`. -/
@[simp, grind =] theorem playerUpdate_insertExcept (ν : N) (y z : E ν)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) :
    playerUpdate (insertExcept ν y xMinus) ν z = insertExcept ν z xMinus := by
  ext μ; rcases eq_or_ne μ ν with rfl | h <;> simp [*]

/-- Membership of `playerUpdate x ν y` in `piLpStrategySet K` when `x ∈ piLpStrategySet K`. -/
theorem mem_piLpStrategySet_playerUpdate_iff {K : ∀ ν, Set (E ν)} {x : PiLp 2 E} {ν : N}
    {y : E ν} (hx : x ∈ piLpStrategySet K) :
    playerUpdate x ν y ∈ piLpStrategySet K ↔ y ∈ K ν := by
  refine ⟨fun h ↦ by simpa using h ν, fun hy μ ↦ ?_⟩
  rcases eq_or_ne μ ν with rfl | hμ
  · simpa using hy
  · simpa [hμ] using hx μ

end Decidable

section ContinuityAndAlgebra
/-- Continuity of the rival-profile projection `playerExcept · ν`. -/
@[continuity, fun_prop] theorem continuous_playerExcept [∀ μ, TopologicalSpace (E μ)] (ν : N) :
    Continuous (fun x : PiLp 2 E ↦ playerExcept x ν) :=
  continuous_pi fun μ ↦ PiLp.continuous_apply 2 E μ.1

section TopDecidable
variable [DecidableEq N] [∀ μ, TopologicalSpace (E μ)]

/-- Joint continuity of `playerUpdate` in the base profile and replacement strategy. -/
@[continuity, fun_prop] theorem continuous_playerUpdate (ν : N) :
    Continuous (fun p : PiLp 2 E × E ν ↦ playerUpdate p.1 ν p.2) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun μ ↦ ?_)
  rcases eq_or_ne μ ν with rfl | h
  · exact continuous_snd.congr fun p ↦ (Function.update_self _ _ _).symm
  · exact ((PiLp.continuous_apply 2 E μ).comp continuous_fst).congr
      fun p ↦ (Function.update_of_ne h _ _).symm

/-- Continuity of `playerUpdate` in the replacement strategy for a fixed base profile. -/
@[continuity, fun_prop] theorem continuous_playerUpdate_right (x : PiLp 2 E) (ν : N) :
    Continuous (fun y : E ν ↦ playerUpdate x ν y) :=
  (continuous_playerUpdate ν).comp (continuous_const.prodMk continuous_id)

/-- Joint continuity of `insertExcept ν` in `(y, xMinus)`. -/
@[continuity, fun_prop] theorem continuous_insertExcept (ν : N) :
    Continuous (fun p : E ν × (∀ μ : {μ // μ ≠ ν}, E μ.1) ↦ insertExcept ν p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun μ ↦ ?_)
  rcases eq_or_ne μ ν with rfl | h
  · exact continuous_fst.congr fun p ↦ by simp
  · exact ((continuous_apply (⟨μ, h⟩ : {κ // κ ≠ ν})).comp continuous_snd).congr
      fun p ↦ by simp [h]

/-- Continuity of `insertExcept ν · xMinus` in the player strategy. -/
@[continuity, fun_prop] theorem continuous_insertExcept_left (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : Continuous (fun y : E ν ↦ insertExcept ν y xMinus) :=
  (continuous_insertExcept ν).comp (continuous_id.prodMk continuous_const)

end TopDecidable

/-- Affine combinations commute with `playerUpdate`. -/
theorem playerUpdate_smul_add_smul [DecidableEq N] [∀ μ, AddCommGroup (E μ)]
    [∀ μ, Module ℝ (E μ)] (x : PiLp 2 E) (ν : N) {y₁ y₂ : E ν} {a b : ℝ} (hab : a + b = 1) :
    playerUpdate x ν (a • y₁ + b • y₂) = a • playerUpdate x ν y₁ + b • playerUpdate x ν y₂ := by
  ext μ; change playerUpdate x ν (a • y₁ + b • y₂) μ =
    a • playerUpdate x ν y₁ μ + b • playerUpdate x ν y₂ μ
  rcases eq_or_ne μ ν with rfl | h <;> simp [*, ← add_smul]

/-- Affine combinations commute with `insertExcept`. -/
theorem insertExcept_smul_add_smul [DecidableEq N] [∀ μ, AddCommGroup (E μ)]
    [∀ μ, Module ℝ (E μ)] (ν : N) {y₁ y₂ : E ν} (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1)
    {a b : ℝ} (hab : a + b = 1) :
    insertExcept ν (a • y₁ + b • y₂) xMinus =
      a • insertExcept ν y₁ xMinus + b • insertExcept ν y₂ xMinus := by
  ext μ; change insertExcept ν (a • y₁ + b • y₂) xMinus μ =
    a • insertExcept ν y₁ xMinus μ + b • insertExcept ν y₂ xMinus μ
  rcases eq_or_ne μ ν with rfl | h <;> simp [*, ← add_smul]

end ContinuityAndAlgebra

section NormAndInner
variable [Fintype N] [DecidableEq N] [∀ μ, NormedAddCommGroup (E μ)]

/-- The $\ell^2$ norm of `playerUpdate x ν y - x` equals `‖y - x ν‖`. -/
@[simp] theorem norm_playerUpdate_sub_self (x : PiLp 2 E) (ν : N) (y : E ν) :
    ‖playerUpdate x ν y - x‖ = ‖y - x ν‖ := by
  have hsq : ‖playerUpdate x ν y - x‖ ^ 2 = ‖y - x ν‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ν] <;> simp +contextual
  nlinarith [norm_nonneg (playerUpdate x ν y - x), norm_nonneg (y - x ν)]

/-- Inner product with `playerUpdate x ν y - x` reduces to player `ν`'s component inner product. -/
@[simp] theorem inner_playerUpdate_sub_self [∀ μ, InnerProductSpace ℝ (E μ)]
    (z x : PiLp 2 E) (ν : N) (y : E ν) :
    inner ℝ z (playerUpdate x ν y - x) = inner ℝ (z ν) (y - x ν) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single ν] <;> simp +contextual

/-- Symmetric inner-product identity for `playerUpdate x ν y - x` in the left argument. -/
@[simp] theorem inner_sub_self_playerUpdate [∀ μ, InnerProductSpace ℝ (E μ)]
    (x z : PiLp 2 E) (ν : N) (y : E ν) :
    inner ℝ (playerUpdate x ν y - x) z = inner ℝ (y - x ν) (z ν) := by
  rw [real_inner_comm, inner_playerUpdate_sub_self, real_inner_comm]

end NormAndInner
end PlayerUpdate

/-! ### Shared-constraint slices, projections, and Cavazzuti sets -/

section RosenSlices
variable {N : Type*} {E : N → Type*}

/-- Coordinate projection `K_ν = {y : E ν | ∃ x ∈ X, x ν = y}` of `X : Set (PiLp 2 E)`. -/
def rosenProj (X : Set (PiLp 2 E)) (ν : N) : Set (E ν) := {y : E ν | ∃ x ∈ X, x ν = y}

/-- Definitional equality for `PaperLib.GameTheory.rosenProj`. -/
theorem rosenProj_def (X : Set (PiLp 2 E)) (ν : N) :
    rosenProj X ν = {y : E ν | ∃ x ∈ X, x ν = y} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.rosenProj`. -/
@[grind =] theorem mem_rosenProj_iff {X : Set (PiLp 2 E)} {ν : N} {y : E ν} :
    y ∈ rosenProj X ν ↔ ∃ x ∈ X, x ν = y := Iff.rfl

/-- Every shared constraint set `X` lies in `piLpStrategySet (rosenProj X)`. -/
theorem subset_piLpStrategySet_rosenProj (X : Set (PiLp 2 E)) :
    X ⊆ piLpStrategySet (rosenProj X) := fun x hx _ ↦ ⟨x, hx, rfl⟩

/-- For nonempty sets `K`, `rosenProj (piLpStrategySet K) ν` equals `K ν`. -/
theorem rosenProj_piLpStrategySet {K : ∀ ν, Set (E ν)} (hne : ∀ μ, (K μ).Nonempty) (ν : N) :
    rosenProj (piLpStrategySet K) ν = K ν := by
  classical
  ext y; refine ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx ν, fun hy ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_piLpStrategySet hne
  exact ⟨playerUpdate x₀ ν y, (mem_piLpStrategySet_playerUpdate_iff hx₀).mpr hy, by simp⟩

/-- Convexity of `X` implies convexity of every coordinate projection `rosenProj X ν`. -/
theorem convex_rosenProj [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℝ (E μ)]
    {X : Set (PiLp 2 E)} (hX : Convex ℝ X) (ν : N) : Convex ℝ (rosenProj X ν) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
  exact ⟨a • x₁ + b • x₂, hX hx₁ hx₂ ha hb hab, rfl⟩

/-- Compactness of `X` implies compactness of every coordinate projection `rosenProj X ν`. -/
theorem isCompact_rosenProj [∀ μ, TopologicalSpace (E μ)] {X : Set (PiLp 2 E)}
    (hX : IsCompact X) (ν : N) : IsCompact (rosenProj X ν) := hX.image (PiLp.continuous_apply 2 E ν)

section SlicesDecidable
variable [DecidableEq N]

/-- Player `ν`'s feasible slice `{y : E ν | playerUpdate x ν y ∈ X}` at profile `x`. -/
def rosenSlice (X : Set (PiLp 2 E)) (ν : N) (x : PiLp 2 E) : Set (E ν) :=
  {y : E ν | playerUpdate x ν y ∈ X}

/-- Definitional equality for `PaperLib.GameTheory.rosenSlice`. -/
theorem rosenSlice_def (X : Set (PiLp 2 E)) (ν : N) (x : PiLp 2 E) :
    rosenSlice X ν x = {y : E ν | playerUpdate x ν y ∈ X} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.rosenSlice`. -/
@[simp, grind =] theorem mem_rosenSlice_iff {X : Set (PiLp 2 E)} {ν : N} {x : PiLp 2 E}
    {y : E ν} : y ∈ rosenSlice X ν x ↔ playerUpdate x ν y ∈ X := Iff.rfl

/-- If `x ∈ X`, then `x ν` belongs to `rosenSlice X ν x`. -/
theorem self_mem_rosenSlice {X : Set (PiLp 2 E)} (ν : N) {x : PiLp 2 E} (hx : x ∈ X) :
    x ν ∈ rosenSlice X ν x := by simpa [mem_rosenSlice_iff] using hx

/-- Updating player `ν`'s coordinate does not change `rosenSlice X ν`. -/
@[simp] theorem rosenSlice_playerUpdate (X : Set (PiLp 2 E)) (ν : N) (x : PiLp 2 E) (y : E ν) :
    rosenSlice X ν (playerUpdate x ν y) = rosenSlice X ν x := by ext z; simp [mem_rosenSlice_iff]

/-- For `x ∈ piLpStrategySet K`, `rosenSlice (piLpStrategySet K) ν x` equals `K ν`. -/
theorem rosenSlice_piLpStrategySet {K : ∀ ν, Set (E ν)} {ν : N} {x : PiLp 2 E}
    (hx : x ∈ piLpStrategySet K) : rosenSlice (piLpStrategySet K) ν x = K ν := by
  ext y; exact mem_piLpStrategySet_playerUpdate_iff hx

/-- Rival-indexed feasible slice `{y : E ν | insertExcept ν y xMinus ∈ X}` for player `ν`. -/
def rosenSliceMinus (X : Set (PiLp 2 E)) (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : Set (E ν) :=
  {y : E ν | insertExcept ν y xMinus ∈ X}

/-- Definitional equality for `PaperLib.GameTheory.rosenSliceMinus`. -/
theorem rosenSliceMinus_def (X : Set (PiLp 2 E)) (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) :
    rosenSliceMinus X ν xMinus = {y : E ν | insertExcept ν y xMinus ∈ X} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.rosenSliceMinus`. -/
@[simp, grind =] theorem mem_rosenSliceMinus_iff {X : Set (PiLp 2 E)} {ν : N}
    {xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1} {y : E ν} :
    y ∈ rosenSliceMinus X ν xMinus ↔ insertExcept ν y xMinus ∈ X := Iff.rfl

/-- Evaluating `rosenSliceMinus X ν` at `playerExcept x ν` equals `rosenSlice X ν x`. -/
@[simp] theorem rosenSliceMinus_playerExcept (X : Set (PiLp 2 E)) (ν : N) (x : PiLp 2 E) :
    rosenSliceMinus X ν (playerExcept x ν) = rosenSlice X ν x := by
  ext y; simp [mem_rosenSliceMinus_iff, mem_rosenSlice_iff]

/-- Rosen's slice-product box $\mathcal{X}(x) = \prod_\nu X_\nu(x^{-\nu})$ in `PiLp 2 E`. -/
def rosenBox (X : Set (PiLp 2 E)) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  {y : PiLp 2 E | ∀ ν, y ν ∈ rosenSlice X ν x}

/-- Definitional equality for `PaperLib.GameTheory.rosenBox`. -/
theorem rosenBox_def (X : Set (PiLp 2 E)) (x : PiLp 2 E) :
    rosenBox X x = {y : PiLp 2 E | ∀ ν, y ν ∈ rosenSlice X ν x} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.rosenBox`. -/
@[grind =] theorem mem_rosenBox_iff {X : Set (PiLp 2 E)} {x y : PiLp 2 E} :
    y ∈ rosenBox X x ↔ ∀ ν, y ν ∈ rosenSlice X ν x := Iff.rfl

/-- `rosenBox X x` equals `piLpStrategySet (fun ν ↦ rosenSlice X ν x)`. -/
theorem rosenBox_eq_piLpStrategySet (X : Set (PiLp 2 E)) (x : PiLp 2 E) :
    rosenBox X x = piLpStrategySet (fun ν ↦ rosenSlice X ν x) := by rfl

/-- If `x ∈ X`, then `x ∈ rosenBox X x`. -/
theorem self_mem_rosenBox {X : Set (PiLp 2 E)} {x : PiLp 2 E} (hx : x ∈ X) : x ∈ rosenBox X x :=
  fun ν ↦ self_mem_rosenSlice ν hx

/-- Cavazzuti's unilateral deviation cross $\mathcal{S}(x) = \bigcup_\nu X_\nu(x^{-\nu}) \times
\{x^{-\nu}\}$ in `PiLp 2 E`. -/
def cavazzutiCross (X : Set (PiLp 2 E)) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  ⋃ ν : N, {y : PiLp 2 E | ∃ z ∈ rosenSlice X ν x, y = playerUpdate x ν z}

/-- Definitional equality for `PaperLib.GameTheory.cavazzutiCross`. -/
theorem cavazzutiCross_def (X : Set (PiLp 2 E)) (x : PiLp 2 E) :
    cavazzutiCross X x =
      ⋃ ν : N, {y : PiLp 2 E | ∃ z ∈ rosenSlice X ν x, y = playerUpdate x ν z} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.cavazzutiCross`. -/
@[grind =] theorem mem_cavazzutiCross_iff {X : Set (PiLp 2 E)} {x y : PiLp 2 E} :
    y ∈ cavazzutiCross X x ↔ ∃ ν : N, ∃ z ∈ rosenSlice X ν x, y = playerUpdate x ν z := by
  simp [cavazzutiCross]

/-- When `N` is nonempty and `x ∈ X`, `x` itself belongs to `cavazzutiCross X x`. -/
theorem self_mem_cavazzutiCross [Nonempty N] {X : Set (PiLp 2 E)} {x : PiLp 2 E} (hx : x ∈ X) :
    x ∈ cavazzutiCross X x := by
  obtain ⟨ν⟩ := ‹Nonempty N›
  exact mem_cavazzutiCross_iff.mpr
    ⟨ν, x ν, self_mem_rosenSlice ν hx, (playerUpdate_eq_self x ν).symm⟩

/-- Every player slice `rosenSlice X ν x` is contained in the projection `rosenProj X ν`. -/
theorem rosenSlice_subset_rosenProj (X : Set (PiLp 2 E)) (ν : N) (x : PiLp 2 E) :
    rosenSlice X ν x ⊆ rosenProj X ν := fun y hy ↦ ⟨playerUpdate x ν y, hy, playerUpdate_self x ν y⟩

/-- Every rival-indexed slice `rosenSliceMinus X ν xMinus` is contained in `rosenProj X ν`. -/
theorem rosenSliceMinus_subset_rosenProj (X : Set (PiLp 2 E)) (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : rosenSliceMinus X ν xMinus ⊆ rosenProj X ν :=
  fun y hy ↦ ⟨insertExcept ν y xMinus, hy, insertExcept_self ν y xMinus⟩

/-- Cavazzuti's cross `cavazzutiCross X x` is contained in `X`. -/
theorem cavazzutiCross_subset (X : Set (PiLp 2 E)) (x : PiLp 2 E) : cavazzutiCross X x ⊆ X := by
  intro y hy; rcases mem_cavazzutiCross_iff.mp hy with ⟨_, _, hz, rfl⟩; exact hz

/-- For any `x ∈ X`, Cavazzuti's cross `cavazzutiCross X x` is contained in `rosenBox X x`. -/
theorem cavazzutiCross_subset_rosenBox {X : Set (PiLp 2 E)} {x : PiLp 2 E} (hx : x ∈ X) :
    cavazzutiCross X x ⊆ rosenBox X x := by
  intro y hy μ; rcases mem_cavazzutiCross_iff.mp hy with ⟨ν, z, hz, rfl⟩
  rcases eq_or_ne μ ν with rfl | hμ
  · simpa using hz
  · simpa [hμ] using self_mem_rosenSlice μ hx

section Convexity
variable [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℝ (E μ)]

/-- Convexity of `X` implies convexity of every player slice `rosenSlice X ν x`. -/
theorem convex_rosenSlice {X : Set (PiLp 2 E)} (hX : Convex ℝ X) (ν : N) (x : PiLp 2 E) :
    Convex ℝ (rosenSlice X ν x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_rosenSlice_iff, playerUpdate_smul_add_smul x ν hab]; exact hX hy₁ hy₂ ha hb hab

/-- Convexity of `X` implies convexity of every rival-indexed slice `rosenSliceMinus X ν xMinus`. -/
theorem convex_rosenSliceMinus {X : Set (PiLp 2 E)} (hX : Convex ℝ X) (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : Convex ℝ (rosenSliceMinus X ν xMinus) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_rosenSliceMinus_iff, insertExcept_smul_add_smul ν xMinus hab]; exact hX hy₁ hy₂ ha hb hab
end Convexity

section Topology
variable [∀ μ, TopologicalSpace (E μ)]

/-- Closedness of `X` implies closedness of every player slice `rosenSlice X ν x`. -/
theorem isClosed_rosenSlice {X : Set (PiLp 2 E)} (hX : IsClosed X) (ν : N) (x : PiLp 2 E) :
    IsClosed (rosenSlice X ν x) := hX.preimage (continuous_playerUpdate_right x ν)

/-- Closedness of `X` implies closedness of every rival-indexed slice `rosenSliceMinus`. -/
theorem isClosed_rosenSliceMinus {X : Set (PiLp 2 E)} (hX : IsClosed X) (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : IsClosed (rosenSliceMinus X ν xMinus) :=
  hX.preimage (continuous_insertExcept_left ν xMinus)

variable [∀ μ, T2Space (E μ)]

/-- Compactness of `X` in a Hausdorff product implies compactness of `rosenSlice X ν x`. -/
theorem isCompact_rosenSlice {X : Set (PiLp 2 E)} (hX : IsCompact X) (ν : N) (x : PiLp 2 E) :
    IsCompact (rosenSlice X ν x) :=
  let _ : T2Space (PiLp 2 E) := (PiLp.homeomorph 2 E).symm.t2Space
  (isCompact_rosenProj hX ν).of_isClosed_subset (isClosed_rosenSlice hX.isClosed ν x)
    (rosenSlice_subset_rosenProj X ν x)

/-- Compactness of `X` in a Hausdorff product implies compactness of `rosenSliceMinus`. -/
theorem isCompact_rosenSliceMinus {X : Set (PiLp 2 E)} (hX : IsCompact X) (ν : N)
    (xMinus : ∀ μ : {μ // μ ≠ ν}, E μ.1) : IsCompact (rosenSliceMinus X ν xMinus) :=
  let _ : T2Space (PiLp 2 E) := (PiLp.homeomorph 2 E).symm.t2Space
  (isCompact_rosenProj hX ν).of_isClosed_subset (isClosed_rosenSliceMinus hX.isClosed ν xMinus)
    (rosenSliceMinus_subset_rosenProj X ν xMinus)

/-- When `X` is compact in a Hausdorff product, `rosenSlice X ν` is upper hemicontinuous. -/
theorem upperHemicontinuous_rosenSlice {X : Set (PiLp 2 E)} (hX : IsCompact X) (ν : N) :
    UpperHemicontinuous (rosenSlice X ν) := by
  let _ : T2Space (PiLp 2 E) := (PiLp.homeomorph 2 E).symm.t2Space
  rw [← upperHemicontinuousOn_univ_iff]
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (isCompact_rosenProj hX ν)
    (fun x _ ↦ rosenSlice_subset_rosenProj X ν x) (hX.isClosed.preimage ?_)
  exact (continuous_playerUpdate ν).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- When `X` is compact in a Hausdorff product, `rosenSlice X ν` is upper hemicontinuous on `X`. -/
theorem upperHemicontinuousOn_rosenSlice {X : Set (PiLp 2 E)} (hX : IsCompact X) (ν : N) :
    UpperHemicontinuousOn (rosenSlice X ν) X :=
  (upperHemicontinuous_rosenSlice hX ν).upperHemicontinuousOn X

/-- When `X` is compact in a Hausdorff product, `rosenSliceMinus X ν` is upper hemicontinuous. -/
theorem upperHemicontinuous_rosenSliceMinus {X : Set (PiLp 2 E)} (hX : IsCompact X) (ν : N) :
    UpperHemicontinuous (rosenSliceMinus X ν) := by
  let _ : T2Space (PiLp 2 E) := (PiLp.homeomorph 2 E).symm.t2Space
  rw [← upperHemicontinuousOn_univ_iff]
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (isCompact_rosenProj hX ν)
    (fun xMinus _ ↦ rosenSliceMinus_subset_rosenProj X ν xMinus) (hX.isClosed.preimage ?_)
  exact (continuous_insertExcept ν).comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))

/-- When `X` is compact in a Hausdorff product, `rosenSliceMinus X ν` is upper hemicontinuous
on `Set.pi Set.univ (fun μ ↦ rosenProj X μ.1)`. -/
theorem upperHemicontinuousOn_rosenSliceMinus {X : Set (PiLp 2 E)} (hX : IsCompact X) (ν : N) :
    UpperHemicontinuousOn (rosenSliceMinus X ν)
      (Set.pi Set.univ fun μ : {μ // μ ≠ ν} ↦ rosenProj X μ.1) :=
  (upperHemicontinuous_rosenSliceMinus hX ν).upperHemicontinuousOn _

end Topology
end SlicesDecidable
end RosenSlices

/-! ### Equilibrium predicates for NEP, GNEP, and Rosen GNEP -/

section EquilibriumPredicates
variable {N : Type*} [DecidableEq N] {E : N → Type*}

/-- Constrained minimization Nash equilibrium (`NEP`) for loss functions `θ` on `K`. -/
def IsMinNashEquilibriumOn (K : ∀ ν, Set (E ν)) (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Prop :=
  (∀ ν, x ν ∈ K ν) ∧ ∀ ν, ∀ y ∈ K ν, θ ν x ≤ θ ν (playerUpdate x ν y)

/-- Definitional equality for `PaperLib.GameTheory.IsMinNashEquilibriumOn`. -/
theorem isMinNashEquilibriumOn_def (K : ∀ ν, Set (E ν)) (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    IsMinNashEquilibriumOn K θ x =
      ((∀ ν, x ν ∈ K ν) ∧ ∀ ν, ∀ y ∈ K ν, θ ν x ≤ θ ν (playerUpdate x ν y)) := by rfl

/-- Logical characterization of `PaperLib.GameTheory.IsMinNashEquilibriumOn`. -/
@[grind =] theorem isMinNashEquilibriumOn_iff {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} : IsMinNashEquilibriumOn K θ x ↔
      (∀ ν, x ν ∈ K ν) ∧ ∀ ν, ∀ y ∈ K ν, θ ν x ≤ θ ν (playerUpdate x ν y) := Iff.rfl

/-- Every coordinate of a `IsMinNashEquilibriumOn` profile lies in `K ν`. -/
theorem IsMinNashEquilibriumOn.mem {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E}
    (h : IsMinNashEquilibriumOn K θ x) : ∀ ν, x ν ∈ K ν := h.1

/-- Unilateral minimization inequality for `IsMinNashEquilibriumOn`. -/
theorem IsMinNashEquilibriumOn.le {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E}
    (h : IsMinNashEquilibriumOn K θ x) {ν : N} {y : E ν} (hy : y ∈ K ν) :
    θ ν x ≤ θ ν (playerUpdate x ν y) := h.2 ν y hy

/-- Bridge between `IsMinNashEquilibriumOn` on `PiLp 2 E` and `GameTheory.IsNashEquilibriumOn`. -/
theorem isMinNashEquilibriumOn_iff_isNashEquilibriumOn {K : ∀ ν, Set (E ν)}
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} : IsMinNashEquilibriumOn K θ x ↔
      IsNashEquilibriumOn K (fun ν z ↦ -θ ν (WithLp.toLp 2 z)) (WithLp.ofLp x) := by
  rw [isMinNashEquilibriumOn_iff, isNashEquilibriumOn_iff]; simp [playerUpdate]

/-- Generalized Nash equilibrium (`GNEP`) for constraint maps `XMap` and loss functions `θ`. -/
def IsGenNashEquilibriumOn (XMap : ∀ ν, (∀ μ : {μ // μ ≠ ν}, E μ.1) → Set (E ν))
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Prop :=
  (∀ ν, x ν ∈ XMap ν (playerExcept x ν)) ∧
    ∀ ν, ∀ y ∈ XMap ν (playerExcept x ν), θ ν x ≤ θ ν (playerUpdate x ν y)

/-- Definitional equality for `PaperLib.GameTheory.IsGenNashEquilibriumOn`. -/
theorem isGenNashEquilibriumOn_def (XMap : ∀ ν, (∀ μ : {μ // μ ≠ ν}, E μ.1) → Set (E ν))
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    IsGenNashEquilibriumOn XMap θ x =
      ((∀ ν, x ν ∈ XMap ν (playerExcept x ν)) ∧
        ∀ ν, ∀ y ∈ XMap ν (playerExcept x ν), θ ν x ≤ θ ν (playerUpdate x ν y)) := by rfl

/-- Logical characterization of `PaperLib.GameTheory.IsGenNashEquilibriumOn`. -/
@[grind =] theorem isGenNashEquilibriumOn_iff
    {XMap : ∀ ν, (∀ μ : {μ // μ ≠ ν}, E μ.1) → Set (E ν)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} : IsGenNashEquilibriumOn XMap θ x ↔
      (∀ ν, x ν ∈ XMap ν (playerExcept x ν)) ∧
        ∀ ν, ∀ y ∈ XMap ν (playerExcept x ν), θ ν x ≤ θ ν (playerUpdate x ν y) := Iff.rfl

/-- Every coordinate of a `IsGenNashEquilibriumOn` profile lies in `XMap ν (playerExcept x ν)`. -/
theorem IsGenNashEquilibriumOn.mem {XMap : ∀ ν, (∀ μ : {μ // μ ≠ ν}, E μ.1) → Set (E ν)}
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} (h : IsGenNashEquilibriumOn XMap θ x) :
    ∀ ν, x ν ∈ XMap ν (playerExcept x ν) := h.1

/-- Unilateral minimization inequality for `IsGenNashEquilibriumOn`. -/
theorem IsGenNashEquilibriumOn.le {XMap : ∀ ν, (∀ μ : {μ // μ ≠ ν}, E μ.1) → Set (E ν)}
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} (h : IsGenNashEquilibriumOn XMap θ x)
    {ν : N} {y : E ν} (hy : y ∈ XMap ν (playerExcept x ν)) :
    θ ν x ≤ θ ν (playerUpdate x ν y) := h.2 ν y hy

/-- When `XMap ν _ = K ν` is constant, `IsGenNashEquilibriumOn` equals `IsMinNashEquilibriumOn`. -/
@[simp] theorem isGenNashEquilibriumOn_const_iff {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} :
    IsGenNashEquilibriumOn (fun ν _ ↦ K ν) θ x ↔ IsMinNashEquilibriumOn K θ x := Iff.rfl

/-- Rosen generalized Nash equilibrium (`RGNEP`) for shared constraint set `X` and losses `θ`. -/
def IsRosenGenNashEquilibrium (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    Prop := x ∈ X ∧ ∀ ν, ∀ y ∈ rosenSlice X ν x, θ ν x ≤ θ ν (playerUpdate x ν y)

/-- Definitional equality for `PaperLib.GameTheory.IsRosenGenNashEquilibrium`. -/
theorem isRosenGenNashEquilibrium_def (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ)
    (x : PiLp 2 E) : IsRosenGenNashEquilibrium X θ x =
      (x ∈ X ∧ ∀ ν, ∀ y ∈ rosenSlice X ν x, θ ν x ≤ θ ν (playerUpdate x ν y)) := by rfl

/-- Logical characterization of `PaperLib.GameTheory.IsRosenGenNashEquilibrium`. -/
@[grind =] theorem isRosenGenNashEquilibrium_iff {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} : IsRosenGenNashEquilibrium X θ x ↔
      x ∈ X ∧ ∀ ν, ∀ y ∈ rosenSlice X ν x, θ ν x ≤ θ ν (playerUpdate x ν y) := Iff.rfl

/-- Any Rosen generalized Nash equilibrium belongs to the shared constraint set `X`. -/
theorem IsRosenGenNashEquilibrium.mem {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} (h : IsRosenGenNashEquilibrium X θ x) : x ∈ X := h.1

/-- Unilateral minimization inequality along `rosenSlice X ν x` for `IsRosenGenNashEquilibrium`. -/
theorem IsRosenGenNashEquilibrium.le {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} (h : IsRosenGenNashEquilibrium X θ x) {ν : N} {y : E ν}
    (hy : y ∈ rosenSlice X ν x) : θ ν x ≤ θ ν (playerUpdate x ν y) := h.2 ν y hy

/-- On a nonempty player set `N`, Rosen generalized Nash equilibria on `X` coincide with generalized
Nash equilibria for the slice correspondence `rosenSliceMinus X`. -/
theorem isRosenGenNashEquilibrium_iff_isGenNashEquilibriumOn [Nonempty N]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} :
    IsRosenGenNashEquilibrium X θ x ↔ IsGenNashEquilibriumOn (rosenSliceMinus X) θ x := by
  rw [isRosenGenNashEquilibrium_iff, isGenNashEquilibriumOn_iff]
  simp only [rosenSliceMinus_playerExcept]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨fun ν ↦ self_mem_rosenSlice ν hx, hmin⟩, fun ⟨hmem, hmin⟩ ↦ ?_⟩
  obtain ⟨ν₀⟩ := ‹Nonempty N›
  exact ⟨by simpa [mem_rosenSlice_iff] using hmem ν₀, hmin⟩

/-- When `X = piLpStrategySet K`, Rosen generalized Nash equilibria coincide with minimization Nash
equilibria `IsMinNashEquilibriumOn K θ`. -/
theorem isRosenGenNashEquilibrium_piLpStrategySet_iff {K : ∀ ν, Set (E ν)}
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} :
    IsRosenGenNashEquilibrium (piLpStrategySet K) θ x ↔ IsMinNashEquilibriumOn K θ x := by
  rw [isRosenGenNashEquilibrium_iff, isMinNashEquilibriumOn_iff, mem_piLpStrategySet_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun ν y hy ↦ ?_⟩, fun ⟨hx, hmin⟩ ↦ ⟨hx, fun ν y hy ↦ ?_⟩⟩
  · exact hmin ν y ((rosenSlice_piLpStrategySet hx).symm ▸ hy)
  · rw [rosenSlice_piLpStrategySet hx] at hy; exact hmin ν y hy

end EquilibriumPredicates

/-! ### Arrow–Debreu generalized Nash equilibrium existence theorem -/

section ArrowDebreuExistence
private lemma exists_seq_tendsto_of_lowerHemicontinuousOn {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [FirstCountableTopology β] {D : Set α} {T : α → Set β}
    (hT : LowerHemicontinuousOn T D) {x₀ : α} (hx₀ : x₀ ∈ D) {xseq : ℕ → α}
    (hxD : ∀ n, xseq n ∈ D) (htx : Tendsto xseq atTop (𝓝 x₀)) {y₀ : β} (hy₀ : y₀ ∈ T x₀) :
    ∃ yseq : ℕ → β, (∀ᶠ n in atTop, yseq n ∈ T (xseq n)) ∧ Tendsto yseq atTop (𝓝 y₀) := by
  have hsub : Tendsto (fun n ↦ (⟨xseq n, hxD n⟩ : ↥D)) atTop (𝓝 ⟨x₀, hx₀⟩) :=
    tendsto_subtype_rng.mpr htx
  exact LowerHemicontinuousAt.exists_seq_tendsto
    ((lowerHemicontinuous_restrict_iff.mpr hT) ⟨x₀, hx₀⟩) hsub hy₀

private lemma tendsto_theta_playerUpdate {N : Type*} [DecidableEq N] {E : N → Type*}
    [∀ μ, TopologicalSpace (E μ)] {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ} {ν : N}
    (hθ_cont : ContinuousOn (θ ν) (piLpStrategySet K)) {xseq : ℕ → PiLp 2 E} {x : PiLp 2 E}
    (hx : x ∈ piLpStrategySet K) (hxseq : ∀ n, xseq n ∈ piLpStrategySet K)
    (htx : Tendsto xseq atTop (𝓝 x)) {wseq : ℕ → E ν} {w : E ν} (hw : w ∈ K ν)
    (hwseq : ∀ᶠ n in atTop, wseq n ∈ K ν) (htw : Tendsto wseq atTop (𝓝 w)) :
    Tendsto (fun n ↦ θ ν (playerUpdate (xseq n) ν (wseq n))) atTop
      (𝓝 (θ ν (playerUpdate x ν w))) :=
  ((hθ_cont.continuousWithinAt ((mem_piLpStrategySet_playerUpdate_iff hx).mpr hw)).tendsto).comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_playerUpdate ν).tendsto (x, w) |>.comp
      (htx.prodMk_nhds htw), hwseq.mono fun n hwn ↦
        (mem_piLpStrategySet_playerUpdate_iff (hxseq n)).mpr hwn⟩)

/-- **Arrow–Debreu existence theorem** for generalized Nash equilibrium problems (`GNEP`): on a
finite player set `N` and finite-dimensional real normed spaces `E ν`, if each `K ν` is nonempty
compact convex, each `θ ν` is continuous on `piLpStrategySet K` and quasiconvex in its own
coordinate on `K ν`, and each constraint map `XMap ν` on `K_{-ν}` takes nonempty compact convex
values in `K ν` and is upper and lower hemicontinuous on `K_{-ν}`, then there exists a generalized
Nash equilibrium `x ∈ piLpStrategySet K`. -/
theorem exists_isGenNashEquilibriumOn_arrowDebreu
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {XMap : ∀ ν, (∀ μ : {μ // μ ≠ ν}, E μ.1) → Set (E ν)}
    {θ : N → PiLp 2 E → ℝ}
    (hK_ne : ∀ ν, (K ν).Nonempty) (hK_comp : ∀ ν, IsCompact (K ν)) (hK_conv : ∀ ν, Convex ℝ (K ν))
    (hθ_cont : ∀ ν, ContinuousOn (θ ν) (piLpStrategySet K))
    (hqc : ∀ ν, ∀ x ∈ piLpStrategySet K, QuasiconvexOn ℝ (K ν) (fun y ↦ θ ν (playerUpdate x ν y)))
    (hX_sub : ∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
      XMap ν xMinus ⊆ K ν)
    (hX_ne : ∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
      (XMap ν xMinus).Nonempty)
    (hX_comp : ∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
      IsCompact (XMap ν xMinus))
    (hX_conv : ∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
      Convex ℝ (XMap ν xMinus))
    (hX_uhc : ∀ ν,
      UpperHemicontinuousOn (XMap ν) (Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1)))
    (hX_lhc : ∀ ν,
      LowerHemicontinuousOn (XMap ν) (Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1))) :
    ∃ x ∈ piLpStrategySet K, IsGenNashEquilibriumOn XMap θ x := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let KS : Set (PiLp 2 E) := piLpStrategySet K
  let KMinus (ν : N) : Set (∀ μ : {μ // μ ≠ ν}, E μ.1) :=
    Set.pi Set.univ fun μ : {μ // μ ≠ ν} ↦ K μ.1
  have hxM : ∀ ν, ∀ x ∈ KS, playerExcept x ν ∈ KMinus ν := fun _ _ hx μ _ ↦ hx μ.1
  let B (x : PiLp 2 E) : Set (PiLp 2 E) := {y : PiLp 2 E | ∀ ν, y ν ∈ XMap ν (playerExcept x ν) ∧
    ∀ z ∈ XMap ν (playerExcept x ν), θ ν (playerUpdate x ν (y ν)) ≤ θ ν (playerUpdate x ν z)}
  have hB_sub : ∀ x ∈ KS, B x ⊆ KS := fun x hx y hy ν ↦ hX_sub ν _ (hxM ν x hx) (hy ν).1
  have hB_ne : ∀ x ∈ KS, (B x).Nonempty := fun x hx ↦ by
    have hcoord : ∀ ν, ∃ yν ∈ XMap ν (playerExcept x ν), ∀ z ∈ XMap ν (playerExcept x ν),
        θ ν (playerUpdate x ν yν) ≤ θ ν (playerUpdate x ν z) := fun ν ↦ by
      obtain ⟨yν, hyν, hmin⟩ := (hX_comp ν _ (hxM ν x hx)).exists_isMinOn (hX_ne ν _ (hxM ν x hx))
        ((hθ_cont ν).comp (continuous_playerUpdate_right x ν).continuousOn fun z hz ↦
          (mem_piLpStrategySet_playerUpdate_iff hx).mpr (hX_sub ν _ (hxM ν x hx) hz))
      exact ⟨yν, hyν, fun z hz ↦ isMinOn_iff.mp hmin z hz⟩
    choose y hy_mem hy_min using hcoord; exact ⟨WithLp.toLp 2 y, fun ν ↦ ⟨hy_mem ν, hy_min ν⟩⟩
  have hB_conv : ∀ x ∈ KS, Convex ℝ (B x) := fun x hx y₁ hy₁ y₂ hy₂ a b ha hb hab ν ↦
    ⟨hX_conv ν _ (hxM ν x hx) (hy₁ ν).1 (hy₂ ν).1 ha hb hab, fun z hz ↦
      ((hqc ν x hx (θ ν (playerUpdate x ν z))) ⟨hX_sub ν _ (hxM ν x hx) (hy₁ ν).1,
        (hy₁ ν).2 z hz⟩ ⟨hX_sub ν _ (hxM ν x hx) (hy₂ ν).1, (hy₂ ν).2 z hz⟩ ha hb hab).2⟩
  have hB_closed : _root_.GameTheory.HasClosedGraphOn KS KS B := by
    have hKS_closed : IsClosed KS := (isCompact_piLpStrategySet hK_comp).isClosed
    have hseq_closed : _root_.HasClosedGraphOn KS B := by
      refine (_root_.hasClosedGraphOn_iff_seq_of_isClosed hKS_closed hB_sub).mpr ?_
      intro xseq yseq x y hx hxseq hyseq htx hty
      have hy : y ∈ KS := hKS_closed.mem_of_tendsto hty
        (Eventually.of_forall fun n ↦ hB_sub (xseq n) (hxseq n) (hyseq n))
      intro ν
      have htxM := (continuous_playerExcept ν).tendsto x |>.comp htx
      have hty_ν := (PiLp.continuous_apply 2 E ν).tendsto y |>.comp hty
      have hy_mem : y ν ∈ XMap ν (playerExcept x ν) :=
        (isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact (hX_uhc ν)
          fun w hw ↦ hX_comp ν w hw).mem_of_tendsto ((tendsto_subtype_rng.mpr htxM).prodMk_nhds
            (tendsto_subtype_rng.mpr hty_ν) : Tendsto (fun n : ℕ ↦
              ((⟨playerExcept (xseq n) ν, hxM ν (xseq n) (hxseq n)⟩ : ↥(KMinus ν)),
               (⟨yseq n ν, hX_sub ν _ (hxM ν (xseq n) (hxseq n)) (hyseq n ν).1⟩ : ↥(K ν))))
              atTop (𝓝 (⟨playerExcept x ν, hxM ν x hx⟩, ⟨y ν, hy ν⟩)))
            (Eventually.of_forall fun n ↦ (hyseq n ν).1)
      refine ⟨hy_mem, fun z hz ↦ ?_⟩
      obtain ⟨zseq, hzseq_mem, htz⟩ := exists_seq_tendsto_of_lowerHemicontinuousOn
        (hX_lhc ν) (hxM ν x hx) (fun n ↦ hxM ν (xseq n) (hxseq n)) htxM hz
      exact le_of_tendsto_of_tendsto (tendsto_theta_playerUpdate (hθ_cont ν) hx hxseq htx (hy ν)
          (Eventually.of_forall fun n ↦ hX_sub ν _ (hxM ν (xseq n) (hxseq n)) (hyseq n ν).1) hty_ν)
        (tendsto_theta_playerUpdate (hθ_cont ν) hx hxseq htx (hX_sub ν _ (hxM ν x hx) hz)
          (hzseq_mem.mono fun n hzn ↦ hX_sub ν _ (hxM ν (xseq n) (hxseq n)) hzn) htz)
        (hzseq_mem.mono fun n hzn ↦ (hyseq n ν).2 _ hzn)
    rw [_root_.GameTheory.hasClosedGraphOn_iff]
    convert hseq_closed.isClosed_correspondenceSubspaceGraph
      using 1; ext p; exact _root_.mem_correspondenceSubspaceGraph_iff
  obtain ⟨x, hxKS, hxB⟩ := kakutani_fixed_point (nonempty_piLpStrategySet hK_ne)
    (isCompact_piLpStrategySet hK_comp) (convex_piLpStrategySet hK_conv)
    hB_sub hB_ne hB_conv hB_closed
  exact ⟨x, hxKS, fun ν ↦ (hxB ν).1, fun ν z hz ↦ by simpa using (hxB ν).2 z hz⟩

/-- **Debreu–Glicksberg–Fan minimization equilibrium theorem** on `PiLp 2 E`: deduced from
`exists_isGenNashEquilibriumOn_arrowDebreu` by taking constant constraint maps `fun ν _ ↦ K ν`. -/
theorem exists_isMinNashEquilibriumOn_of_quasiconvexOn
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ}
    (hK_ne : ∀ ν, (K ν).Nonempty) (hK_comp : ∀ ν, IsCompact (K ν))
    (hθ_cont : ∀ ν, ContinuousOn (θ ν) (piLpStrategySet K))
    (hqc : ∀ ν, ∀ x ∈ piLpStrategySet K, QuasiconvexOn ℝ (K ν) (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsMinNashEquilibriumOn K θ x := by
  obtain ⟨x₀, hx₀⟩ := nonempty_piLpStrategySet hK_ne
  have hK_conv : ∀ ν, Convex ℝ (K ν) := fun ν ↦ (hqc ν x₀ hx₀).convex
  obtain ⟨x, -, hx⟩ := exists_isGenNashEquilibriumOn_arrowDebreu hK_ne hK_comp hK_conv hθ_cont hqc
    (XMap := fun ν _ ↦ K ν) (fun _ _ _ ↦ Subset.rfl) (fun ν _ _ ↦ hK_ne ν)
    (fun ν _ _ ↦ hK_comp ν) (fun ν _ _ ↦ hK_conv ν)
    (fun ν ↦ upperHemicontinuousOn_of_isClosed_subspace_graph (hK_comp ν)
      (fun _ _ ↦ Subset.rfl) (by convert isClosed_univ using 1; ext p; exact iff_true_intro p.2.2))
    (fun ν ↦ lowerHemicontinuousOn_iff.mpr fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h)
  exact ⟨x, isGenNashEquilibriumOn_const_iff.mp hx⟩

end ArrowDebreuExistence

/-! ### Nontrivial positive and lower-hemicontinuity sharpness witnesses -/

section GNEPWitnesses
private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ ν : Fin 2, P ν := by
  intro ν; fin_cases ν <;> [exact h0; exact h1]

private lemma fin2_mem_pi_Icc_iff {ν : Fin 2} {hν : ν + 1 ≠ ν}
    {xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ} :
    xMinus ∈ Set.pi Set.univ (fun _ : {μ : Fin 2 // μ ≠ ν} ↦ Set.Icc (0 : ℝ) 1) ↔
      xMinus ⟨ν + 1, hν⟩ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ h ⟨ν + 1, hν⟩ trivial, fun h μ _ ↦ ?_⟩
  rcases μ with ⟨μ, hμ⟩; fin_cases ν <;> fin_cases μ <;> first | exact absurd rfl hμ | exact h

private lemma quasiconvexOn_Icc_linear (c : ℝ) :
    QuasiconvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun y : ℝ ↦ c * y) := fun r x hx y hy a b ha hb hab ↦
  ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab, by
    calc c * (a • x + b • y) = a * (c * x) + b * (c * y) := by dsimp [smul_eq_mul]; ring
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = r := by rw [← add_mul, hab, one_mul]⟩

/-- Coupled feasible interval map `X_ν(x_{-ν}) = [0, 1 - x_{ν + 1} / 2]` for `ν : Fin 2`. -/
noncomputable def coupledHalfIntervalXMap (ν : Fin 2)
    (xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) (1 - xMinus ⟨ν + 1, by fin_cases ν <;> decide⟩ / 2)

/-- Definitional equality for `PaperLib.GameTheory.coupledHalfIntervalXMap`. -/
theorem coupledHalfIntervalXMap_def (ν : Fin 2) (xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ) :
    coupledHalfIntervalXMap ν xMinus =
      Set.Icc (0 : ℝ) (1 - xMinus ⟨ν + 1, by fin_cases ν <;> decide⟩ / 2) := by rfl

/-- Membership characterization for `PaperLib.GameTheory.coupledHalfIntervalXMap`. -/
@[grind =] theorem mem_coupledHalfIntervalXMap_iff {ν : Fin 2}
    {xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ} {y : ℝ} {hν : ν + 1 ≠ ν} :
    y ∈ coupledHalfIntervalXMap ν xMinus ↔ 0 ≤ y ∧ y ≤ 1 - xMinus ⟨ν + 1, hν⟩ / 2 := Iff.rfl

/-- Negated coordinate loss `θ_ν(x) = -x_ν` for `ν : Fin 2`. -/
def coupledNegCoordLoss (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x ν

/-- Definitional equality for `PaperLib.GameTheory.coupledNegCoordLoss`. -/
theorem coupledNegCoordLoss_def (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coupledNegCoordLoss ν x = -x ν := by rfl

/-- Pointwise evaluation for `PaperLib.GameTheory.coupledNegCoordLoss`. -/
@[grind =] theorem coupledNegCoordLoss_apply (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coupledNegCoordLoss ν x = -x ν := by rfl

private lemma coupledHalfInterval_subset {ν : Fin 2} {xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ}
    (hx : xMinus ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) :
    coupledHalfIntervalXMap ν xMinus ⊆ Set.Icc (0 : ℝ) 1 := fun _ hy ↦ by
  have hν : ν + 1 ≠ ν := by fin_cases ν <;> decide
  exact ⟨(mem_coupledHalfIntervalXMap_iff (hν := hν)).mp hy |>.1, by
    linarith [((fin2_mem_pi_Icc_iff (hν := hν)).mp hx).1,
      ((mem_coupledHalfIntervalXMap_iff (hν := hν)).mp hy).2]⟩

private lemma coupledHalfInterval_uhc (ν : Fin 2) :
    UpperHemicontinuousOn (coupledHalfIntervalXMap ν)
      (Set.pi Set.univ fun _ : {μ : Fin 2 // μ ≠ ν} ↦ Set.Icc (0 : ℝ) 1) := by
  have hν : ν + 1 ≠ ν := by fin_cases ν <;> decide
  refine upperHemicontinuousOn_of_isClosed_subspace_graph isCompact_Icc
    (fun _ hx ↦ coupledHalfInterval_subset hx) ?_
  have heq : {p : ↥(Set.pi Set.univ fun _ : {μ : Fin 2 // μ ≠ ν} ↦ Set.Icc (0 : ℝ) 1) ×
      ↥(Set.Icc (0 : ℝ) 1) | (p.2 : ℝ) ∈ coupledHalfIntervalXMap ν (p.1 : _)} =
      {p | 0 ≤ (p.2 : ℝ)} ∩ {p | (p.2 : ℝ) ≤ 1 - p.1.1 ⟨ν + 1, hν⟩ / 2} := by
    ext p; simp [mem_coupledHalfIntervalXMap_iff (hν := hν)]
  rw [heq]; exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) (continuous_const.sub
      (((continuous_apply (⟨ν + 1, hν⟩ : {μ : Fin 2 // μ ≠ ν})).comp
        (continuous_subtype_val.comp continuous_fst)).div_const 2)))

private lemma coupledHalfInterval_lhc (ν : Fin 2) :
    LowerHemicontinuousOn (coupledHalfIntervalXMap ν)
      (Set.pi Set.univ fun _ : {μ : Fin 2 // μ ≠ ν} ↦ Set.Icc (0 : ℝ) 1) := by
  have hν : ν + 1 ≠ ν := by fin_cases ν <;> decide
  rw [← lowerHemicontinuous_restrict_iff]; intro x₀
  refine LowerHemicontinuousAt.of_sequences fun xseq hx y₀ hy₀ ↦ ?_
  let g (w : {μ // μ ≠ ν} → ℝ) : ℝ := 1 - w ⟨ν + 1, hν⟩ / 2
  have hg_pos : 0 < g x₀.1 := by dsimp [g]; linarith [((fin2_mem_pi_Icc_iff (hν := hν)).mp x₀.2).2]
  have hgtend : Tendsto (fun n ↦ g (xseq n).1) atTop (𝓝 (g x₀.1)) := tendsto_const_nhds.sub
    ((((continuous_apply (⟨ν + 1, hν⟩ : {μ : Fin 2 // μ ≠ ν})).comp
      continuous_subtype_val).tendsto x₀ |>.comp hx).div_const 2)
  refine ⟨fun n ↦ (g (xseq n).1 / g x₀.1) * y₀, fun n ↦ ?_,
    by simpa [div_self hg_pos.ne'] using (hgtend.div_const (g x₀.1)).mul_const y₀⟩
  have hgn : 0 ≤ g (xseq n).1 := by
    dsimp [g]; linarith [((fin2_mem_pi_Icc_iff (hν := hν)).mp (xseq n).2).2]
  have hy₀' := (mem_coupledHalfIntervalXMap_iff (hν := hν)).mp hy₀
  change _ ∈ coupledHalfIntervalXMap ν (xseq n).1; rw [mem_coupledHalfIntervalXMap_iff (hν := hν)]
  exact ⟨mul_nonneg (div_nonneg hgn hg_pos.le) hy₀'.1, by
    calc (g (xseq n).1 / g x₀.1) * y₀ = g (xseq n).1 * (y₀ / g x₀.1) := by ring
      _ ≤ g (xseq n).1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hg_pos).mpr hy₀'.2) hgn
      _ = g (xseq n).1 := mul_one _⟩

/-- **Positive coupled Arrow–Debreu witness**: `coupledHalfIntervalXMap` and `coupledNegCoordLoss`
satisfy every hypothesis of `exists_isGenNashEquilibriumOn_arrowDebreu` on `[0, 1]^2`. -/
theorem exists_isGenNashEquilibriumOn_coupledHalfInterval :
    ∃ x ∈ piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
      IsGenNashEquilibriumOn coupledHalfIntervalXMap coupledNegCoordLoss x :=
  exists_isGenNashEquilibriumOn_arrowDebreu (fun _ ↦ Set.nonempty_Icc.mpr zero_le_one)
    (fun _ ↦ isCompact_Icc) (fun _ ↦ convex_Icc 0 1)
    (fun ν ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) ν).neg.continuousOn)
    (fun _ _ _ ↦ by simpa [playerUpdate, coupledNegCoordLoss] using quasiconvexOn_Icc_linear (-1))
    (fun _ _ hx ↦ coupledHalfInterval_subset hx)
    (fun ν _ hx ↦ by
      have hν : ν + 1 ≠ ν := by fin_cases ν <;> decide
      exact Set.nonempty_Icc.mpr (by linarith [((fin2_mem_pi_Icc_iff (hν := hν)).mp hx).2]))
    (fun _ _ _ ↦ isCompact_Icc) (fun _ _ _ ↦ convex_Icc _ _)
    coupledHalfInterval_uhc coupledHalfInterval_lhc

/-- Exact characterization of the unique equilibrium `(2 / 3, 2 / 3)` for
`coupledHalfIntervalXMap` and `coupledNegCoordLoss`. -/
theorem isGenNashEquilibriumOn_coupledHalfInterval_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsGenNashEquilibriumOn coupledHalfIntervalXMap coupledNegCoordLoss x ↔
      x = WithLp.toLp 2 ![2 / 3, 2 / 3] := by
  rw [isGenNashEquilibriumOn_iff]; refine ⟨fun ⟨hmem, hmin⟩ ↦ ?_, ?_⟩
  · have hm0 := (mem_coupledHalfIntervalXMap_iff (hν := by decide)).mp (hmem 0)
    have hm1 := (mem_coupledHalfIntervalXMap_iff (hν := by decide)).mp (hmem 1)
    change 0 ≤ x 0 ∧ x 0 ≤ 1 - x 1 / 2 at hm0; change 0 ≤ x 1 ∧ x 1 ≤ 1 - x 0 / 2 at hm1
    have hopt0 := hmin 0 (1 - x 1 / 2) ⟨by linarith [hm1.2], le_rfl⟩
    have hopt1 := hmin 1 (1 - x 0 / 2) ⟨by linarith [hm0.2], le_rfl⟩
    simp only [coupledNegCoordLoss_apply, playerUpdate_self, neg_le_neg_iff] at hopt0 hopt1
    ext i; fin_cases i
    · exact show x 0 = 2 / 3 by linarith
    · exact show x 1 = 2 / 3 by linarith
  · rintro rfl; refine ⟨fun ν ↦ ?_, fun ν y hy ↦ ?_⟩
    · fin_cases ν <;> norm_num [coupledHalfIntervalXMap]
    · fin_cases ν <;>
      · have hy' := (mem_coupledHalfIntervalXMap_iff (hν := by decide)).mp hy
        simp only [coupledNegCoordLoss_apply, playerUpdate_self, neg_le_neg_iff]
        norm_num at hy' ⊢; linarith

/-- Existence and uniqueness of the coupled generalized Nash equilibrium `(2 / 3, 2 / 3)`. -/
theorem existsUnique_isGenNashEquilibriumOn_coupledHalfInterval :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      IsGenNashEquilibriumOn coupledHalfIntervalXMap coupledNegCoordLoss x := by
  obtain ⟨x, -, hx⟩ := exists_isGenNashEquilibriumOn_coupledHalfInterval
  exact ⟨x, hx, fun y hy ↦ ((isGenNashEquilibriumOn_coupledHalfInterval_iff y).mp hy).trans
    ((isGenNashEquilibriumOn_coupledHalfInterval_iff x).mp hx).symm⟩

/-- Constraint correspondence on `Fin 2` with a closed-graph jump at `x^1 = 1 / 2` for player `0`
and constant `[0, 1]` for player `1`. -/
noncomputable def jumpClosedGraphXMap (ν : Fin 2)
    (xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ) : Set ℝ :=
  if h : ν = 0 then
    let t := xMinus ⟨1, by rw [h]; decide⟩
    if t < 1 / 2 then {1} else if 1 / 2 < t then {0} else Set.Icc (0 : ℝ) 1
  else Set.Icc (0 : ℝ) 1

/-- Definitional equality for `PaperLib.GameTheory.jumpClosedGraphXMap`. -/
theorem jumpClosedGraphXMap_def (ν : Fin 2) (xMinus : {μ : Fin 2 // μ ≠ ν} → ℝ) :
    jumpClosedGraphXMap ν xMinus =
      if h : ν = 0 then
        let t := xMinus ⟨1, by rw [h]; decide⟩
        if t < 1 / 2 then {1} else if 1 / 2 < t then {0} else Set.Icc (0 : ℝ) 1
      else Set.Icc (0 : ℝ) 1 := by rfl

/-- Player `0` slice formula for `PaperLib.GameTheory.jumpClosedGraphXMap`. -/
@[simp, grind =] theorem jumpClosedGraphXMap_zero (xMinus : {μ : Fin 2 // μ ≠ 0} → ℝ) :
    jumpClosedGraphXMap 0 xMinus =
      let t := xMinus ⟨1, by decide⟩
      if t < 2⁻¹ then {1} else if 2⁻¹ < t then {0} else Set.Icc (0 : ℝ) 1 := by
  simp [jumpClosedGraphXMap]

/-- Player `1` slice formula for `PaperLib.GameTheory.jumpClosedGraphXMap`. -/
@[simp, grind =] theorem jumpClosedGraphXMap_one (xMinus : {μ : Fin 2 // μ ≠ 1} → ℝ) :
    jumpClosedGraphXMap 1 xMinus = Set.Icc (0 : ℝ) 1 := by rfl

/-- Bilinear-linear loss functions `θ_0(x) = x^0` and `θ_1(x) = (1 - 2 x^0) x^1`. -/
def jumpCounterexampleLoss (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ν = 0 then x 0 else (1 - 2 * x 0) * x 1

/-- Definitional equality for `PaperLib.GameTheory.jumpCounterexampleLoss`. -/
theorem jumpCounterexampleLoss_def (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    jumpCounterexampleLoss ν x = if ν = 0 then x 0 else (1 - 2 * x 0) * x 1 := by rfl

/-- Player `0` evaluation for `PaperLib.GameTheory.jumpCounterexampleLoss`. -/
@[simp, grind =] theorem jumpCounterexampleLoss_zero (x : EuclideanSpace ℝ (Fin 2)) :
    jumpCounterexampleLoss 0 x = x 0 := by rfl

/-- Player `1` evaluation for `PaperLib.GameTheory.jumpCounterexampleLoss`. -/
@[simp, grind =] theorem jumpCounterexampleLoss_one (x : EuclideanSpace ℝ (Fin 2)) :
    jumpCounterexampleLoss 1 x = (1 - 2 * x 0) * x 1 := by rfl

private lemma jumpClosedGraphXMap_zero_subset (xMinus : {μ : Fin 2 // μ ≠ 0} → ℝ) :
    jumpClosedGraphXMap 0 xMinus ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy; simp only [jumpClosedGraphXMap, ↓reduceDIte] at hy
  split_ifs at hy <;> simp_all [Set.mem_singleton_iff]

private lemma upperHemicontinuousOn_jumpClosedGraphXMap_zero :
    UpperHemicontinuousOn (jumpClosedGraphXMap 0)
      (Set.pi Set.univ fun _ : {μ : Fin 2 // μ ≠ 0} ↦ Set.Icc (0 : ℝ) 1) := by
  let K0 : Set ({μ : Fin 2 // μ ≠ 0} → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  refine upperHemicontinuousOn_of_isClosed_subspace_graph isCompact_Icc
    (fun xMinus _ ↦ jumpClosedGraphXMap_zero_subset xMinus) ?_
  have heq : {p : ↥K0 × ↥(Set.Icc (0 : ℝ) 1) | (p.2 : ℝ) ∈ jumpClosedGraphXMap 0 (p.1 : _)} =
      (({p | p.1.1 ⟨1, by decide⟩ ≤ 1 / 2} ∩ {p | (p.2 : ℝ) = 1}) ∪
        ({p | 1 / 2 ≤ p.1.1 ⟨1, by decide⟩} ∩ {p | (p.2 : ℝ) = 0})) ∪
        {p | p.1.1 ⟨1, by decide⟩ = 1 / 2} := by
    ext p; simp only [jumpClosedGraphXMap, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    rcases lt_trichotomy (p.1.1 ⟨1, by decide⟩) (2⁻¹ : ℝ) with hlt | heq0 | hgt
    · have hne := hlt.ne; have hnle := not_le.mpr hlt; simp [hlt, hlt.le, hne, hnle]
    · simp [heq0]
    · have hne := hgt.ne'; have hnle := not_le.mpr hgt
      simp [hgt, hgt.le, not_lt.mpr hgt.le, hne, hnle]
  have h1 : Continuous (fun p : ↥K0 × ↥(Set.Icc (0 : ℝ) 1) ↦ p.1.1 ⟨1, by decide⟩) :=
    (continuous_apply (⟨1, by decide⟩ : {μ : Fin 2 // μ ≠ 0})).comp
      (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun p : ↥K0 × ↥(Set.Icc (0 : ℝ) 1) ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  rw [heq]; exact (((isClosed_le h1 continuous_const).inter (isClosed_eq h2 continuous_const)).union
    ((isClosed_le continuous_const h1).inter (isClosed_eq h2 continuous_const))).union
    (isClosed_eq h1 continuous_const)

private lemma not_lowerHemicontinuousOn_jumpClosedGraphXMap_zero :
    ¬ LowerHemicontinuousOn (jumpClosedGraphXMap 0)
        (Set.pi Set.univ fun _ : {μ : Fin 2 // μ ≠ 0} ↦ Set.Icc (0 : ℝ) 1) := by
  intro hlhc
  let x₀ : {μ : Fin 2 // μ ≠ 0} → ℝ := fun _ ↦ 1 / 2
  let xseq : ℕ → {μ : Fin 2 // μ ≠ 0} → ℝ := fun n _ ↦ 1 / 2 - (1 / 4) * (1 / ((n : ℝ) + 1))
  have hxseq : ∀ n, xseq n ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := fun n _ _ ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp [xseq]; exact ⟨by linarith, by linarith⟩
  have htx : Tendsto xseq atTop (𝓝 x₀) := tendsto_pi_nhds.mpr (fun _ ↦ by
    simpa [xseq, x₀] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)))
  obtain ⟨yseq, hyseq_mem, hty⟩ := exists_seq_tendsto_of_lowerHemicontinuousOn hlhc
    (fun _ _ ↦ by norm_num [x₀]) hxseq htx (y₀ := (0 : ℝ)) (by simp [x₀])
  have hyseq_one : ∀ᶠ n in atTop, (1 : ℝ) = yseq n := hyseq_mem.mono fun n hyn ↦ by
    have hlt : xseq n ⟨1, by decide⟩ < 1 / 2 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat; dsimp [xseq]; linarith
    rw [jumpClosedGraphXMap, dite_eq_left rfl] at hyn; dsimp at hyn
    rw [ite_eq_left hlt] at hyn; exact (Set.mem_singleton_iff.mp hyn).symm
  exact one_ne_zero
    (tendsto_nhds_unique ((tendsto_const_nhds (x := (1 : ℝ))).congr' hyseq_one) hty)

/-- **Sharpness of lower hemicontinuity in Arrow–Debreu's theorem**: `jumpClosedGraphXMap` and
`jumpCounterexampleLoss` satisfy every hypothesis of `exists_isGenNashEquilibriumOn_arrowDebreu`
except `LowerHemicontinuousOn` for player `0`, and admit no generalized Nash equilibrium. -/
theorem exists_upperHemicontinuousOn_not_lowerHemicontinuousOn_no_gnep :
    let K : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    (∀ ν, ContinuousOn (jumpCounterexampleLoss ν) (piLpStrategySet K)) ∧
      (∀ ν, ∀ x ∈ piLpStrategySet K,
        QuasiconvexOn ℝ (K ν) (fun y ↦ jumpCounterexampleLoss ν (playerUpdate x ν y))) ∧
      (∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
        jumpClosedGraphXMap ν xMinus ⊆ K ν) ∧
      (∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
        (jumpClosedGraphXMap ν xMinus).Nonempty) ∧
      (∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
        IsCompact (jumpClosedGraphXMap ν xMinus)) ∧
      (∀ ν, ∀ xMinus ∈ Set.pi Set.univ (fun μ : {μ // μ ≠ ν} ↦ K μ.1),
        Convex ℝ (jumpClosedGraphXMap ν xMinus)) ∧
      (∀ ν, UpperHemicontinuousOn (jumpClosedGraphXMap ν)
        (Set.pi Set.univ fun μ : {μ // μ ≠ ν} ↦ K μ.1)) ∧
      ¬ LowerHemicontinuousOn (jumpClosedGraphXMap 0)
        (Set.pi Set.univ fun μ : {μ // μ ≠ 0} ↦ K μ.1) ∧
      ¬ ∃ x, IsGenNashEquilibriumOn jumpClosedGraphXMap jumpCounterexampleLoss x := by
  intro K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, not_lowerHemicontinuousOn_jumpClosedGraphXMap_zero, ?_⟩
  · refine fin2_cases _ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn ?_
    exact ((continuous_const.sub (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).continuousOn
  · intro ν x _; refine fin2_cases (fun μ ↦ QuasiconvexOn ℝ (K μ)
        (fun y ↦ jumpCounterexampleLoss μ (playerUpdate x μ y))) ?_ ?_ ν
    · simpa [playerUpdate] using quasiconvexOn_Icc_linear 1
    · simpa [playerUpdate] using quasiconvexOn_Icc_linear (1 - 2 * x 0)
  · exact fin2_cases _ (fun xMinus _ ↦ jumpClosedGraphXMap_zero_subset xMinus) (fun _ _ _ hy ↦ hy)
  · refine fin2_cases _ (fun _ _ ↦ ?_) (fun _ _ ↦ Set.nonempty_Icc.mpr zero_le_one)
    simp only [jumpClosedGraphXMap, ↓reduceDIte]; split_ifs <;> simp
  · refine fin2_cases _ (fun _ _ ↦ ?_) (fun _ _ ↦ isCompact_Icc)
    simp only [jumpClosedGraphXMap, ↓reduceDIte]
    split_ifs <;> first | exact isCompact_singleton | exact isCompact_Icc
  · refine fin2_cases _ (fun _ _ ↦ ?_) (fun _ _ ↦ convex_Icc 0 1)
    simp only [jumpClosedGraphXMap, ↓reduceDIte]
    split_ifs <;> first | exact convex_singleton _ | exact convex_Icc 0 1
  · refine fin2_cases _ upperHemicontinuousOn_jumpClosedGraphXMap_zero ?_
    refine upperHemicontinuousOn_of_isClosed_subspace_graph isCompact_Icc (fun _ _ _ hy ↦ hy) ?_
    convert isClosed_univ using 1; ext p; simp
  · rintro ⟨x, hmem, hmin⟩
    have hm0 := hmem 0
    rw [jumpClosedGraphXMap, dite_eq_left rfl] at hm0
    dsimp only at hm0
    rw [playerExcept_apply] at hm0
    have hopt1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 - 2 * x 0) * x 1 ≤ (1 - 2 * x 0) * y := fun y hy ↦ by
      simpa [playerUpdate_of_ne x (by decide : (0 : Fin 2) ≠ 1)] using hmin 1 y (by simpa using hy)
    rcases lt_trichotomy (x 1) (1 / 2 : ℝ) with hlt | heq | hgt
    · have hx0 : x 0 = 1 := Set.mem_singleton_iff.mp (by rwa [ite_eq_left hlt] at hm0)
      have h := hopt1 1 ⟨zero_le_one, le_rfl⟩; rw [hx0] at h; linarith
    · have hm0' : x 0 ∈ Set.Icc (0 : ℝ) 1 := by simpa [heq, lt_irrefl] using hm0
      have hopt0 := hmin 0 0 (by simp [heq, one_div])
      simp only [jumpCounterexampleLoss_zero, playerUpdate_self] at hopt0
      have h := hopt1 0 ⟨le_rfl, zero_le_one⟩; rw [le_antisymm hopt0 hm0'.1, heq] at h; linarith
    · have hx0 : x 0 = 0 := Set.mem_singleton_iff.mp
        (by rwa [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt] at hm0)
      have h := hopt1 0 ⟨le_rfl, zero_le_one⟩; rw [hx0] at h; linarith

end GNEPWitnesses
end PaperLib.GameTheory
end
