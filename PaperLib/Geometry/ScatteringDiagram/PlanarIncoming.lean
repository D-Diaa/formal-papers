module

public import PaperLib.Geometry.ScatteringDiagram.Consistency

/-!
# Planar Coordinate-Line Diagrams, Outgoing Diagonal Rays, and Loop Monodromy

Standard planar lattice `(ℤ × ℤ, ℝ × ℝ)` (`planarStdLatticeCast`), horizontal and vertical
coordinate-line walls (`planarFstLineWall`, `planarSndLineWall`), outgoing third-quadrant diagonal
ray wall (`planarOutgoingDiagRayWall`), uncompleted two-line diagram
(`planarIncomingTwoLineDiagram`)
and five-chamber pentagon diagram (`planarPentagonDiagram`), singular-locus and support bounds,
admissibility of `planarPentagonLoop`, non-trivial second-order commutator loop monodromy
`θ^{(2)}_{γ_loop, 𝔇_in} = exp([X₂, Y₂])`, and resulting second-order inconsistency of `𝔇_in` when
`[X₂, Y₂] ≠ 0` (including the rank-two tropical vertex witness).

## Main declarations
* `TauCeti.planarStdLatticeCast`, `TauCeti.isIntegralLattice_planarStdLatticeCast`,
  `TauCeti.planarPentagonLoop`
* `TauCeti.planarFstLineWall`, `TauCeti.planarSndLineWall`, `TauCeti.planarOutgoingDiagRayWall`,
  `TauCeti.planarIncomingTwoLineDiagram`, `TauCeti.planarPentagonDiagram`
* `TauCeti.isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop`,
  `TauCeti.isOrderAdmissiblePath_planarPentagonDiagram_loop`
* `TauCeti.orderPathProduct_two_planarIncomingTwoLineDiagram_loop`,
  `TauCeti.not_isConsistentAtOrder_two_planarIncomingTwoLineDiagram`,
  `TauCeti.not_isConsistentAtOrder_two_tropicalIncomingTwoLineDiagram`
-/

@[expose] public section

open Set
open scoped DirectSum

namespace TauCeti

/-! ### 1. Planar Lattice, Coordinate Lines, and Outgoing Diagonal Ray -/

section PlanarPentagon

/-- Standard integral lattice embedding `ℤ × ℤ →+ ℝ × ℝ` sending `(a, b)` to `(a, b)`. -/
def planarStdLatticeCast : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

/-- Coordinate formula for `planarStdLatticeCast`. -/
@[simp, grind =] theorem planarStdLatticeCast_apply (p : ℤ × ℤ) :
    planarStdLatticeCast p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl

/-- `planarStdLatticeCast : ℤ × ℤ →+ ℝ × ℝ` is an integral lattice (`Toric.IsIntegralLattice`). -/
theorem isIntegralLattice_planarStdLatticeCast : Toric.IsIntegralLattice planarStdLatticeCast :=
  let h1 := Toric.isIntegralLattice_of_basis (.singleton Unit ℤ) (.singleton Unit ℝ) (by simp)
  h1.prod h1

/-- Real character extension of `rankTwoFstNormal` is the second coordinate projection. -/
@[simp, grind =] theorem realCharacter_planarFstNormal :
    isIntegralLattice_planarStdLatticeCast.realCharacter rankTwoFstNormal =
      LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarStdLatticeCast.eq_realCharacter fun _ ↦ by simp).symm

/-- Real character extension of `rankTwoSndNormal` is the negated first coordinate projection. -/
@[simp, grind =] theorem realCharacter_planarSndNormal :
    isIntegralLattice_planarStdLatticeCast.realCharacter rankTwoSndNormal =
      -LinearMap.fst ℝ ℝ ℝ :=
  (isIntegralLattice_planarStdLatticeCast.eq_realCharacter fun _ ↦ by simp).symm

/-- Real linear extension of the outgoing diagonal normal `-(m₁ + m₂)` evaluates `(u, v)` to
`u - v`. -/
@[grind =] theorem realCharacter_planarOutDiagNormal :
    isIntegralLattice_planarStdLatticeCast.realCharacter
        (-(rankTwoFstNormal + rankTwoSndNormal)) =
      LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarStdLatticeCast.eq_realCharacter fun _ ↦ by
    simp [sub_eq_add_neg, add_comm]).symm

/-- Nonvanishing of `rankTwoFstNormal : ℤ × ℤ →+ ℤ`. -/
theorem rankTwoFstNormal_ne_zero : rankTwoFstNormal ≠ 0 :=
  fun h0 ↦ by simpa using DFunLike.congr_fun h0 (0, 1)

/-- Nonvanishing of `rankTwoSndNormal : ℤ × ℤ →+ ℤ`. -/
theorem rankTwoSndNormal_ne_zero : rankTwoSndNormal ≠ 0 :=
  fun h0 ↦ by simpa using DFunLike.congr_fun h0 (1, 0)

/-- Nonvanishing of the outgoing diagonal normal `-(rankTwoFstNormal + rankTwoSndNormal)`. -/
theorem rankTwoOutDiagNormal_ne_zero : -(rankTwoFstNormal + rankTwoSndNormal) ≠ 0 :=
  fun h0 ↦ by simpa using DFunLike.congr_fun h0 (1, 0)

private lemma realCharacter_fst_planar :
    isIntegralLattice_planarStdLatticeCast.realCharacter (AddMonoidHom.fst ℤ ℤ) =
      LinearMap.fst ℝ ℝ ℝ :=
  (isIntegralLattice_planarStdLatticeCast.eq_realCharacter fun _ ↦ by simp).symm

/-- Closed polygonal pentagon loop `[(2, 1), (-1, 1), (-1, -2), (2, -1), (2, 1)]` in `ℝ × ℝ`. -/
def planarPentagonLoop : List (ℝ × ℝ) := [(2, 1), (-1, 1), (-1, -2), (2, -1), (2, 1)]

section PlanarWallDefs

variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] {ρ : Γ →+ ℤ × ℤ} {ℒ : Γ → Submodule R L}
  [GradedLieAlgebra ℒ] (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ)

/-- Horizontal coordinate-line wall `L₁ = {(u, v) ∈ ℝ² | v = 0}` with normal `m₁(a, b) = b` and
Lie element `CompletedLie.ofLie X`. -/
noncomputable def planarFstLineWall {n₁ : Γ} {X : L} (hX : X ∈ H.wall n₁ rankTwoFstNormal) :
    ScatteringWall d isIntegralLattice_planarStdLatticeCast H :=
  ScatteringWall.ofHyperplane d isIntegralLattice_planarStdLatticeCast H
    rankTwoFstNormal rankTwoFstNormal_ne_zero 0 (CompletedLie.ofLie X)
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H hX)

/-- Vertical coordinate-line wall `L₂ = {(u, v) ∈ ℝ² | u = 0}` with normal `m₂(a, b) = -a` and
Lie element `CompletedLie.ofLie Y`. -/
noncomputable def planarSndLineWall {n₂ : Γ} {Y : L} (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    ScatteringWall d isIntegralLattice_planarStdLatticeCast H :=
  ScatteringWall.ofHyperplane d isIntegralLattice_planarStdLatticeCast H
    rankTwoSndNormal rankTwoSndNormal_ne_zero 0 (CompletedLie.ofLie Y)
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H hY)

/-- Outgoing third-quadrant diagonal ray `R_out = {(u, v) ∈ ℝ² | u - v = 0 ∧ u ≤ 0}` with normal
`-(m₁ + m₂)(a, b) = a - b` and Lie element `CompletedLie.ofLie ⁅X, Y⁆`. -/
noncomputable def planarOutgoingDiagRayWall {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    ScatteringWall d isIntegralLattice_planarStdLatticeCast H :=
  have hbr_mem : ⁅X, Y⁆ ∈ H.wall (n₁ + n₂) (-(rankTwoFstNormal + rankTwoSndNormal)) := by
    have hnorm : wallBracketNormal ρ n₁ n₂ rankTwoFstNormal rankTwoSndNormal =
        rankTwoFstNormal + rankTwoSndNormal := by
      ext ⟨a, b⟩; simp [wallBracketNormal_apply, hm₁, hm₂]; omega
    have hresc : H.wall (n₁ + n₂) (-(rankTwoFstNormal + rankTwoSndNormal)) =
        H.wall (n₁ + n₂) (rankTwoFstNormal + rankTwoSndNormal) := by
      rw [show -(rankTwoFstNormal + rankTwoSndNormal) =
        (-1 : ℤ) • (rankTwoFstNormal + rankTwoSndNormal) by ext; simp [add_comm],
        H.rescale _ _ (-1) (by decide)]
    exact hresc.symm ▸ (hnorm ▸ H.bracket_mem hX hY)
  ScatteringWall.ofHalfHyperplane d isIntegralLattice_planarStdLatticeCast H
    (-(rankTwoFstNormal + rankTwoSndNormal)) rankTwoOutDiagNormal_ne_zero 0
    (AddMonoidHom.fst ℤ ℤ) 0
    ⟨(-1, -1), by rw [realCharacter_planarOutDiagNormal]; norm_num,
      by rw [realCharacter_fst_planar]; norm_num⟩
    (CompletedLie.ofLie ⁅X, Y⁆)
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H hbr_mem)

/-- Carrier of `planarFstLineWall` is the horizontal axis `{p | p.2 = 0}`. -/
@[simp, grind =] theorem planarFstLineWall_carrier {n₁ : Γ} {X : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) :
    (planarFstLineWall d H hX).carrier = {p : ℝ × ℝ | p.2 = 0} := by
  ext p; simp [planarFstLineWall]

/-- Integral normal of `planarFstLineWall` is `rankTwoFstNormal`. -/
@[simp, grind =] theorem planarFstLineWall_normal {n₁ : Γ} {X : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) :
    (planarFstLineWall d H hX).normal = rankTwoFstNormal := rfl

/-- Completed Lie element of `planarFstLineWall` is `CompletedLie.ofLie X`. -/
@[simp, grind =] theorem planarFstLineWall_elem {n₁ : Γ} {X : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) :
    (planarFstLineWall d H hX).elem = CompletedLie.ofLie X := rfl

/-- Carrier of `planarSndLineWall` is the vertical axis `{p | p.1 = 0}`. -/
@[simp, grind =] theorem planarSndLineWall_carrier {n₂ : Γ} {Y : L}
    (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    (planarSndLineWall d H hY).carrier = {p : ℝ × ℝ | p.1 = 0} := by
  ext p; simp [planarSndLineWall]

/-- Integral normal of `planarSndLineWall` is `rankTwoSndNormal`. -/
@[simp, grind =] theorem planarSndLineWall_normal {n₂ : Γ} {Y : L}
    (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    (planarSndLineWall d H hY).normal = rankTwoSndNormal := rfl

/-- Completed Lie element of `planarSndLineWall` is `CompletedLie.ofLie Y`. -/
@[simp, grind =] theorem planarSndLineWall_elem {n₂ : Γ} {Y : L}
    (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    (planarSndLineWall d H hY).elem = CompletedLie.ofLie Y := rfl

/-- Carrier of `planarOutgoingDiagRayWall` is the third-quadrant diagonal ray. -/
@[simp, grind =] theorem planarOutgoingDiagRayWall_carrier {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarOutgoingDiagRayWall d H hX hY hm₁ hm₂).carrier =
      {p : ℝ × ℝ | p.1 - p.2 = 0 ∧ p.1 ≤ 0} := by
  ext p
  simp [planarOutgoingDiagRayWall, realCharacter_fst_planar, sub_eq_add_neg]

/-- Integral normal of `planarOutgoingDiagRayWall` is `-(rankTwoFstNormal + rankTwoSndNormal)`. -/
@[simp, grind =] theorem planarOutgoingDiagRayWall_normal {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarOutgoingDiagRayWall d H hX hY hm₁ hm₂).normal =
      -(rankTwoFstNormal + rankTwoSndNormal) := rfl

/-- Completed Lie element of `planarOutgoingDiagRayWall` is `CompletedLie.ofLie ⁅X, Y⁆`. -/
@[simp, grind =] theorem planarOutgoingDiagRayWall_elem {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarOutgoingDiagRayWall d H hX hY hm₁ hm₂).elem = CompletedLie.ofLie ⁅X, Y⁆ := rfl

/-- Uncompleted incoming two-line diagram `𝔇_in` on `Fin 2` (`0 ↦ L₁`, `1 ↦ L₂`). -/
noncomputable def planarIncomingTwoLineDiagram {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    ScatteringDiagram (Fin 2) d isIntegralLattice_planarStdLatticeCast H :=
  ScatteringDiagram.ofFinite ![planarFstLineWall d H hX, planarSndLineWall d H hY]

/-- Five-chamber completed planar pentagon diagram `𝔇_pent` on `Fin 3`
(`0 ↦ L₁`, `1 ↦ L₂`, `2 ↦ R_out`). -/
noncomputable def planarPentagonDiagram {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    ScatteringDiagram (Fin 3) d isIntegralLattice_planarStdLatticeCast H :=
  ScatteringDiagram.ofFinite ![planarFstLineWall d H hX, planarSndLineWall d H hY,
    planarOutgoingDiagRayWall d H hX hY hm₁ hm₂]

/-- Definitional expansion of `planarIncomingTwoLineDiagram`. -/
theorem planarIncomingTwoLineDiagram_def {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    planarIncomingTwoLineDiagram d H hX hY =
      ScatteringDiagram.ofFinite ![planarFstLineWall d H hX, planarSndLineWall d H hY] := rfl

/-- Index-`0` wall of `planarIncomingTwoLineDiagram` is `planarFstLineWall`. -/
@[simp, grind =] theorem planarIncomingTwoLineDiagram_wall_zero {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    (planarIncomingTwoLineDiagram d H hX hY).wall 0 = planarFstLineWall d H hX := rfl

/-- Index-`1` wall of `planarIncomingTwoLineDiagram` is `planarSndLineWall`. -/
@[simp, grind =] theorem planarIncomingTwoLineDiagram_wall_one {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    (planarIncomingTwoLineDiagram d H hX hY).wall 1 = planarSndLineWall d H hY := rfl

/-- Definitional expansion of `planarPentagonDiagram`. -/
theorem planarPentagonDiagram_def {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    planarPentagonDiagram d H hX hY hm₁ hm₂ =
      ScatteringDiagram.ofFinite ![planarFstLineWall d H hX, planarSndLineWall d H hY,
        planarOutgoingDiagRayWall d H hX hY hm₁ hm₂] := rfl

/-- Index-`0` wall of `planarPentagonDiagram` is `planarFstLineWall`. -/
@[simp, grind =] theorem planarPentagonDiagram_wall_zero {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).wall 0 = planarFstLineWall d H hX := rfl

/-- Index-`1` wall of `planarPentagonDiagram` is `planarSndLineWall`. -/
@[simp, grind =] theorem planarPentagonDiagram_wall_one {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).wall 1 = planarSndLineWall d H hY := rfl

/-- Index-`2` wall of `planarPentagonDiagram` is `planarOutgoingDiagRayWall`. -/
@[simp, grind =] theorem planarPentagonDiagram_wall_two {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).wall 2 =
      planarOutgoingDiagRayWall d H hX hY hm₁ hm₂ := rfl

private lemma intrinsicFrontier_diagRay_subset_zero :
    intrinsicFrontier ℝ {p : ℝ × ℝ | p.1 - p.2 = 0 ∧ p.1 ≤ 0} ⊆ {(0, 0)} := by
  let g₀ : (ℝ × ℝ) →ᴬ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
  let g₁ : (ℝ × ℝ) →ᴬ[ℝ] ℝ :=
    (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
  let g₂ : (ℝ × ℝ) →ᴬ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
  let g : Fin 3 → ((ℝ × ℝ) →ᴬ[ℝ] ℝ) := ![g₀, g₁, g₂]
  have hg₀ : ∀ p : ℝ × ℝ, g₀ p = p.1 - p.2 := fun _ ↦ rfl
  have hg₁ : ∀ p : ℝ × ℝ, g₁ p = p.2 - p.1 := fun _ ↦ rfl
  have hg₂ : ∀ p : ℝ × ℝ, g₂ p = p.1 := fun _ ↦ rfl
  have hP : {p : ℝ × ℝ | p.1 - p.2 = 0 ∧ p.1 ≤ 0} = {p : ℝ × ℝ | ∀ j : Fin 3, g j p ≤ 0} := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, g, hg₀, hg₁, hg₂]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, h2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, h3⟩⟩
  rw [intrinsicFrontier_eq_iUnion_active g hP]
  intro ⟨u, v⟩ huv
  obtain ⟨j, ⟨⟨u₀, v₀⟩, hp₀, hlt₀⟩, hpP, hgz⟩ := Set.mem_iUnion₂.mp huv
  simp only [Set.mem_ofPred_eq] at hp₀ hpP
  fin_cases j
  · dsimp [g] at hlt₀; rw [hg₀] at hlt₀; linarith [hp₀.1]
  · dsimp [g] at hlt₀; rw [hg₁] at hlt₀; linarith [hp₀.1]
  · dsimp [g] at hgz; rw [hg₂] at hgz
    exact Set.mem_singleton_iff.mpr (Prod.ext hgz (by linarith [hpP.1, hgz]))

private lemma orderSingularLocus_planarIncoming_subset_zero {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) (k : ℕ) :
    (planarIncomingTwoLineDiagram d H hX hY).orderSingularLocus k ⊆ {(0, 0)} := by
  intro p hp
  rcases (planarIncomingTwoLineDiagram d H hX hY).mem_orderSingularLocus_iff.mp hp with
    ⟨⟨j, _⟩, hfr⟩ | ⟨⟨j₁, _⟩, ⟨j₂, _⟩, hdir, hp₁, hp₂⟩
  · fin_cases j
    · dsimp [planarIncomingTwoLineDiagram, planarFstLineWall] at hfr
      rw [ScatteringWall.intrinsicFrontier_hyperplane isIntegralLattice_planarStdLatticeCast
        rankTwoFstNormal_ne_zero 0] at hfr
      exact hfr.elim
    · dsimp [planarIncomingTwoLineDiagram, planarSndLineWall] at hfr
      rw [ScatteringWall.intrinsicFrontier_hyperplane isIntegralLattice_planarStdLatticeCast
        rankTwoSndNormal_ne_zero 0] at hfr
      exact hfr.elim
  · fin_cases j₁ <;> fin_cases j₂
    · exact (hdir rfl).elim
    · dsimp [planarIncomingTwoLineDiagram] at hp₁ hp₂
      rw [planarFstLineWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarSndLineWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext hp₂ hp₁)
    · dsimp [planarIncomingTwoLineDiagram] at hp₁ hp₂
      rw [planarSndLineWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarFstLineWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext hp₁ hp₂)
    · exact (hdir rfl).elim

private lemma orderSingularLocus_planarPentagon_subset_zero {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) (k : ℕ) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).orderSingularLocus k ⊆ {(0, 0)} := by
  intro ⟨u, v⟩ hp
  rcases (planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSingularLocus_iff.mp hp with
    ⟨⟨j, _⟩, hfr⟩ | ⟨⟨j₁, _⟩, ⟨j₂, _⟩, hdir, hp₁, hp₂⟩
  · fin_cases j
    · dsimp [planarPentagonDiagram, planarFstLineWall] at hfr
      rw [ScatteringWall.intrinsicFrontier_hyperplane isIntegralLattice_planarStdLatticeCast
        rankTwoFstNormal_ne_zero 0] at hfr
      exact hfr.elim
    · dsimp [planarPentagonDiagram, planarSndLineWall] at hfr
      rw [ScatteringWall.intrinsicFrontier_hyperplane isIntegralLattice_planarStdLatticeCast
        rankTwoSndNormal_ne_zero 0] at hfr
      exact hfr.elim
    · dsimp [planarPentagonDiagram] at hfr
      rw [planarOutgoingDiagRayWall_carrier] at hfr
      exact intrinsicFrontier_diagRay_subset_zero hfr
  · fin_cases j₁ <;> fin_cases j₂
    · exact (hdir rfl).elim
    · dsimp [planarPentagonDiagram] at hp₁ hp₂
      rw [planarFstLineWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarSndLineWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext hp₂ hp₁)
    · dsimp [planarPentagonDiagram] at hp₁ hp₂
      rw [planarFstLineWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarOutgoingDiagRayWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext (by linarith [hp₂.1, hp₁]) hp₁)
    · dsimp [planarPentagonDiagram] at hp₁ hp₂
      rw [planarSndLineWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarFstLineWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext hp₁ hp₂)
    · exact (hdir rfl).elim
    · dsimp [planarPentagonDiagram] at hp₁ hp₂
      rw [planarSndLineWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarOutgoingDiagRayWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext hp₁ (by linarith [hp₂.1, hp₁]))
    · dsimp [planarPentagonDiagram] at hp₁ hp₂
      rw [planarOutgoingDiagRayWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarFstLineWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext (by linarith [hp₁.1, hp₂]) hp₂)
    · dsimp [planarPentagonDiagram] at hp₁ hp₂
      rw [planarOutgoingDiagRayWall_carrier, Set.mem_ofPred_eq] at hp₁
      rw [planarSndLineWall_carrier, Set.mem_ofPred_eq] at hp₂
      exact Set.mem_singleton_iff.mpr (Prod.ext hp₂ (by linarith [hp₁.1, hp₂]))
    · exact (hdir rfl).elim

private lemma orderSupport_planarIncoming_subset {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) (k : ℕ) :
    (planarIncomingTwoLineDiagram d H hX hY).orderSupport k ⊆
      {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by
  intro p hp
  obtain ⟨j, _, hmem⟩ := (planarIncomingTwoLineDiagram d H hX hY).mem_orderSupport_iff.mp hp
  fin_cases j
  · dsimp [planarIncomingTwoLineDiagram] at hmem; rw [planarFstLineWall_carrier] at hmem
    exact Or.inr hmem
  · dsimp [planarIncomingTwoLineDiagram] at hmem; rw [planarSndLineWall_carrier] at hmem
    exact Or.inl hmem

private lemma orderSupport_planarPentagon_subset {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) (k : ℕ) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).orderSupport k ⊆
      {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0 ∨ (p.1 - p.2 = 0 ∧ p.1 ≤ 0)} := by
  intro p hp
  obtain ⟨j, _, hmem⟩ := (planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mp hp
  fin_cases j
  · dsimp [planarPentagonDiagram] at hmem; rw [planarFstLineWall_carrier] at hmem
    exact Or.inr (Or.inl hmem)
  · dsimp [planarPentagonDiagram] at hmem; rw [planarSndLineWall_carrier] at hmem
    exact Or.inl hmem
  · dsimp [planarPentagonDiagram] at hmem; rw [planarOutgoingDiagRayWall_carrier] at hmem
    exact Or.inr (Or.inr hmem)

private lemma notMem_pentagonWalls_of_coords {p : ℝ × ℝ}
    (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (hdiag : p.1 - p.2 ≠ 0 ∨ 0 < p.1) :
    p ∉ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0 ∨ (q.1 - q.2 = 0 ∧ q.1 ≤ 0)} := by
  rintro (hq1 | hq2 | ⟨hqd, hqle⟩)
  · exact h1 hq1
  · exact h2 hq2
  · rcases hdiag with hne | hgt
    · exact hne hqd
    · linarith

private lemma seg_admissible_planarPentagon {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) (k : ℕ)
    {x y : ℝ × ℝ}
    (hx : x ∉ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0 ∨ (q.1 - q.2 = 0 ∧ q.1 ≤ 0)})
    (hy : y ∉ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0 ∨ (q.1 - q.2 = 0 ∧ q.1 ≤ 0)})
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap x y t ≠ (0, 0))
    (ht0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (AffineMap.lineMap x y t).2 = 0 → y.2 - x.2 ≠ 0)
    (ht1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (AffineMap.lineMap x y t).1 = 0 → -(y.1 - x.1) ≠ 0)
    (ht2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (AffineMap.lineMap x y t).1 - (AffineMap.lineMap x y t).2 = 0 ∧
        (AffineMap.lineMap x y t).1 ≤ 0 → (y.1 - x.1) - (y.2 - x.2) ≠ 0) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment k x y := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  refine ⟨fun h ↦ hx (orderSupport_planarPentagon_subset d H hX hY hm₁ hm₂ k h),
    fun h ↦ hy (orderSupport_planarPentagon_subset d H hX hY hm₁ hm₂ k h),
    fun t ht hs ↦ h0 t ht (Set.mem_singleton_iff.mp
      (orderSingularLocus_planarPentagon_subset_zero d H hX hY hm₁ hm₂ k hs)),
    fun t ht j _ hmem ↦ ?_⟩
  fin_cases j
  · dsimp [D, planarPentagonDiagram] at hmem ⊢
    rw [planarFstLineWall_carrier] at hmem
    simpa [planarFstLineWall] using ht0 t ht hmem
  · dsimp [D, planarPentagonDiagram] at hmem ⊢
    rw [planarSndLineWall_carrier] at hmem
    simpa [planarSndLineWall] using ht1 t ht hmem
  · dsimp [D, planarPentagonDiagram] at hmem ⊢
    rw [planarOutgoingDiagRayWall_carrier] at hmem
    change isIntegralLattice_planarStdLatticeCast.realCharacter
      (-(rankTwoFstNormal + rankTwoSndNormal)) (y - x) ≠ 0
    rw [realCharacter_planarOutDiagNormal]
    exact ht2 t ht hmem

private lemma seg_admissible_planarIncoming {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) (k : ℕ)
    {x y : ℝ × ℝ}
    (hx : x.1 ≠ 0 ∧ x.2 ≠ 0) (hy : y.1 ≠ 0 ∧ y.2 ≠ 0)
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap x y t ≠ (0, 0))
    (ht0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (AffineMap.lineMap x y t).2 = 0 → y.2 - x.2 ≠ 0)
    (ht1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (AffineMap.lineMap x y t).1 = 0 → -(y.1 - x.1) ≠ 0) :
    (planarIncomingTwoLineDiagram d H hX hY).IsOrderAdmissibleSegment k x y := by
  let D := planarIncomingTwoLineDiagram d H hX hY
  refine ⟨fun h ↦ (orderSupport_planarIncoming_subset d H hX hY k h).elim hx.1 hx.2,
    fun h ↦ (orderSupport_planarIncoming_subset d H hX hY k h).elim hy.1 hy.2,
    fun t ht hs ↦ h0 t ht (Set.mem_singleton_iff.mp
      (orderSingularLocus_planarIncoming_subset_zero d H hX hY k hs)),
    fun t ht j _ hmem ↦ ?_⟩
  fin_cases j
  · dsimp [D, planarIncomingTwoLineDiagram] at hmem ⊢
    rw [planarFstLineWall_carrier] at hmem
    simpa [planarFstLineWall] using ht0 t ht hmem
  · dsimp [D, planarIncomingTwoLineDiagram] at hmem ⊢
    rw [planarSndLineWall_carrier] at hmem
    simpa [planarSndLineWall] using ht1 t ht hmem

/-- `planarPentagonLoop` is admissible at every truncation order `k` for
`planarIncomingTwoLineDiagram`. -/
theorem isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) (k : ℕ) :
    (planarIncomingTwoLineDiagram d H hX hY).IsOrderAdmissiblePath k planarPentagonLoop := by
  dsimp [planarPentagonLoop]
  refine ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
    ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
      ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
        ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
          ScatteringDiagram.isOrderAdmissiblePath_singleton.mpr fun h ↦ by
            rcases orderSupport_planarIncoming_subset d H hX hY k h with h1 | h2
            · norm_num at h1
            · norm_num at h2⟩⟩⟩⟩
  · refine seg_admissible_planarIncoming d H hX hY k ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (fun t _ h0 ↦ ?_) (fun t _ hv ↦ ?_) (fun _ _ _ ↦ by norm_num)
    · have h2 := congrArg Prod.snd h0; simp [AffineMap.lineMap_apply_module] at h2
    · simp [AffineMap.lineMap_apply_module] at hv
  · refine seg_admissible_planarIncoming d H hX hY k ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (fun t _ h0 ↦ ?_) (fun _ _ _ ↦ by norm_num) (fun t _ hu ↦ ?_)
    · have h1 := congrArg Prod.fst h0; simp [AffineMap.lineMap_apply_module] at h1; linarith
    · simp [AffineMap.lineMap_apply_module] at hu; linarith
  · refine seg_admissible_planarIncoming d H hX hY k ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (fun t ht h0 ↦ ?_) (fun t ht hv ↦ ?_) (fun _ _ _ ↦ by norm_num)
    · have h2 := congrArg Prod.snd h0; simp [AffineMap.lineMap_apply_module] at h2
      linarith [ht.1, ht.2]
    · simp [AffineMap.lineMap_apply_module] at hv; linarith [ht.1, ht.2]
  · refine seg_admissible_planarIncoming d H hX hY k ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (fun t _ h0 ↦ ?_) (fun _ _ _ ↦ by norm_num) (fun t _ hu ↦ ?_)
    · have h1 := congrArg Prod.fst h0; simp [AffineMap.lineMap_apply_module] at h1; linarith
    · simp [AffineMap.lineMap_apply_module] at hu; linarith

/-- `planarPentagonLoop` is admissible at every truncation order `k` for
`planarPentagonDiagram`. -/
theorem isOrderAdmissiblePath_planarPentagonDiagram_loop {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) (k : ℕ) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissiblePath k planarPentagonLoop := by
  have hp0 := notMem_pentagonWalls_of_coords (p := (2, 1)) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have hp1 := notMem_pentagonWalls_of_coords (p := (-1, 1)) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have hp2 := notMem_pentagonWalls_of_coords (p := (-1, -2)) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have hp3 := notMem_pentagonWalls_of_coords (p := (2, -1)) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  dsimp [planarPentagonLoop]
  refine ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
    ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
      ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
        ScatteringDiagram.isOrderAdmissiblePath_cons_cons.mpr ⟨?_,
          ScatteringDiagram.isOrderAdmissiblePath_singleton.mpr fun h ↦
            hp0 (orderSupport_planarPentagon_subset d H hX hY hm₁ hm₂ k h)⟩⟩⟩⟩
  · refine seg_admissible_planarPentagon d H hX hY hm₁ hm₂ k hp0 hp1
      (fun t _ h0 ↦ ?_) (fun t _ hv ↦ ?_) (fun _ _ _ ↦ by norm_num) (fun t _ ⟨hd, hle⟩ ↦ ?_)
    · have h2 := congrArg Prod.snd h0; simp [AffineMap.lineMap_apply_module] at h2
    · simp [AffineMap.lineMap_apply_module] at hv
    · simp [AffineMap.lineMap_apply_module] at hd hle; linarith
  · refine seg_admissible_planarPentagon d H hX hY hm₁ hm₂ k hp1 hp2
      (fun t _ h0 ↦ ?_) (fun _ _ _ ↦ by norm_num) (fun t _ hu ↦ ?_) (fun _ _ _ ↦ by norm_num)
    · have h1 := congrArg Prod.fst h0; simp [AffineMap.lineMap_apply_module] at h1; linarith
    · simp [AffineMap.lineMap_apply_module] at hu; linarith
  · refine seg_admissible_planarPentagon d H hX hY hm₁ hm₂ k hp2 hp3
      (fun t ht h0 ↦ ?_) (fun t ht hv ↦ ?_) (fun _ _ _ ↦ by norm_num) (fun t ht ⟨hd, _⟩ ↦ ?_)
    · have h2 := congrArg Prod.snd h0; simp [AffineMap.lineMap_apply_module] at h2
      linarith [ht.1, ht.2]
    · simp [AffineMap.lineMap_apply_module] at hv; linarith [ht.1, ht.2]
    · simp [AffineMap.lineMap_apply_module] at hd; linarith [ht.1, ht.2]
  · refine seg_admissible_planarPentagon d H hX hY hm₁ hm₂ k hp3 hp0
      (fun t _ h0 ↦ ?_) (fun _ _ _ ↦ by norm_num) (fun t _ hu ↦ ?_) (fun t _ ⟨_, hle⟩ ↦ ?_)
    · have h1 := congrArg Prod.fst h0; simp [AffineMap.lineMap_apply_module] at h1; linarith
    · simp [AffineMap.lineMap_apply_module] at hu; linarith
    · simp [AffineMap.lineMap_apply_module] at hle; linarith

/-- Every triple Lie bracket vanishes in the second-order truncation `d.truncatedLie ℒ 2`. -/
theorem classTwo_truncatedLie_two :
    ∀ a b c : d.truncatedLie ℒ 2, ⁅a, ⁅b, c⁆⁆ = 0 := by
  have hbot := d.lowerCentralSeries_truncatedLie_eq_bot ℒ 2
  intro a b c
  have hbc :
      ⁅b, c⁆ ∈ LieModule.lowerCentralSeries R (d.truncatedLie ℒ 2) (d.truncatedLie ℒ 2) 1 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial trivial
  have habc :
      ⁅a, ⁅b, c⁆⁆ ∈ LieModule.lowerCentralSeries R (d.truncatedLie ℒ 2) (d.truncatedLie ℒ 2) 2 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial hbc
  rwa [hbot, LieSubmodule.mem_bot] at habc


end PlanarWallDefs

/-! ### 2. Second-Order Monodromy and Five-Chamber Consistency -/

section PlanarBCH

variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {ρ : Γ →+ ℤ × ℤ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ)

private lemma singleWallFactor_planarIncoming {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (k : ℕ) {x y : ℝ × ℝ}
    (hxy : (planarIncomingTwoLineDiagram d H hX hY).IsOrderAdmissibleSegment k x y)
    (j₀ : Fin 2) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmem₀ : AffineMap.lineMap x y t₀ ∈
      ((planarIncomingTwoLineDiagram d H hX hY).wall j₀).carrier)
    (hmiss : ∀ j : Fin 2, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap x y t ∈ ((planarIncomingTwoLineDiagram d H hX hY).wall j).carrier →
        j = j₀ ∧ t = t₀) :
    (planarIncomingTwoLineDiagram d H hX hY).orderSegmentProduct k x y hxy =
      NilpotentBCHGroup.exp
        (wallCrossingSign isIntegralLattice_planarStdLatticeCast
          ((planarIncomingTwoLineDiagram d H hX hY).wall j₀).normal (y - x) •
            (((planarIncomingTwoLineDiagram d H hX hY).wall j₀).elem).proj k) := by
  let D := planarIncomingTwoLineDiagram d H hX hY
  by_cases hact : j₀ ∈ D.activeIndices k
  · have hcp : D.crossingParams hxy = {t₀} := by
      ext t; rw [D.mem_crossingParams_iff, Finset.mem_singleton]
      refine ⟨fun ⟨ht, j, _, hm⟩ ↦ (hmiss j t ht hm).2,
        fun ht ↦ ht ▸ ⟨ht₀, j₀, hact, hmem₀⟩⟩
    have hat : D.activeIndicesAt k (AffineMap.lineMap x y t₀) = {j₀} := by
      ext j; rw [D.mem_activeIndicesAt_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, hm⟩ ↦ (hmiss j t₀ ht₀ hm).1, fun hj ↦ hj ▸ ⟨hact, hmem₀⟩⟩
    rw [D.orderSegmentProduct_of_crossingParams_singleton hcp,
      D.localWallCrossing_of_activeIndicesAt_singleton hat]
  · have hzero : ((D.wall j₀).elem).proj k = 0 := by
      simpa [D.mem_activeIndices_iff] using hact
    have hemp : D.crossingParams hxy = ∅ := by
      ext t; simp only [D.mem_crossingParams_iff, Finset.notMem_empty, iff_false, not_and]
      rintro ht ⟨j, hj_act, hm⟩
      obtain ⟨rfl, _⟩ := hmiss j t ht hm
      exact hact hj_act
    rw [D.orderSegmentProduct_eq_one_of_crossingParams_empty hemp, hzero, smul_zero,
      NilpotentBCHGroup.exp_zero]

/-- **Second-order loop monodromy of the uncompleted two-line diagram**: along
`planarPentagonLoop`, `θ^{(2)}_{γ_loop, 𝔇_in} = exp([X₂, Y₂])`. -/
theorem orderPathProduct_two_planarIncomingTwoLineDiagram_loop {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal) :
    (planarIncomingTwoLineDiagram d H hX hY).orderPathProduct 2 planarPentagonLoop
        (isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop d H hX hY 2) =
      NilpotentBCHGroup.exp
        ⁅(LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2),
          LieSubmodule.Quotient.mk Y⁆ := by
  let D := planarIncomingTwoLineDiagram d H hX hY
  let X₂ : d.truncatedLie ℒ 2 := LieSubmodule.Quotient.mk X
  let Y₂ : d.truncatedLie ℒ 2 := LieSubmodule.Quotient.mk Y
  have hloop : D.IsOrderAdmissiblePath 2 [(2, 1), (-1, 1), (-1, -2), (2, -1), (2, 1)] :=
    isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop d H hX hY 2
  change D.orderPathProduct 2 [(2, 1), (-1, 1), (-1, -2), (2, -1), (2, 1)] hloop =
    NilpotentBCHGroup.exp ⁅X₂, Y₂⁆
  obtain ⟨hs1, hrest1⟩ := D.isOrderAdmissiblePath_cons_cons.mp hloop
  obtain ⟨hs2, hrest2⟩ := D.isOrderAdmissiblePath_cons_cons.mp hrest1
  obtain ⟨hs3, hrest3⟩ := D.isOrderAdmissiblePath_cons_cons.mp hrest2
  obtain ⟨hs4, _⟩ := D.isOrderAdmissiblePath_cons_cons.mp hrest3
  have hp1 : D.orderSegmentProduct 2 (2, 1) (-1, 1) hs1 = NilpotentBCHGroup.exp (-Y₂) := by
    rw [singleWallFactor_planarIncoming d H hX hY 2 hs1 1 (2 / 3 : ℝ) ⟨by norm_num, by norm_num⟩
      (by simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module]; norm_num)
      (fun j t _ hm ↦ by
        fin_cases j
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm
          exact ⟨rfl, by linarith⟩)]
    have hsign : wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoSndNormal
        ((-1, 1) - (2, 1)) = -1 :=
      wallCrossingSign_of_pos (by rw [realCharacter_planarSndNormal]; norm_num)
    change NilpotentBCHGroup.exp
      (wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoSndNormal
        ((-1, 1) - (2, 1)) • Y₂) = NilpotentBCHGroup.exp (-Y₂)
    rw [hsign, neg_one_smul]
  have hp2 : D.orderSegmentProduct 2 (-1, 1) (-1, -2) hs2 = NilpotentBCHGroup.exp X₂ := by
    rw [singleWallFactor_planarIncoming d H hX hY 2 hs2 0 (1 / 3 : ℝ) ⟨by norm_num, by norm_num⟩
      (by simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module]; norm_num)
      (fun j t _ hm ↦ by
        fin_cases j
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm
          exact ⟨rfl, by linarith⟩
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm; linarith)]
    have hsign : wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoFstNormal
        ((-1, -2) - (-1, 1)) = 1 :=
      wallCrossingSign_of_neg (by rw [realCharacter_planarFstNormal]; norm_num)
    change NilpotentBCHGroup.exp
      (wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoFstNormal
        ((-1, -2) - (-1, 1)) • X₂) = NilpotentBCHGroup.exp X₂
    rw [hsign, one_smul]
  have hp3 : D.orderSegmentProduct 2 (-1, -2) (2, -1) hs3 = NilpotentBCHGroup.exp Y₂ := by
    rw [singleWallFactor_planarIncoming d H hX hY 2 hs3 1 (1 / 3 : ℝ) ⟨by norm_num, by norm_num⟩
      (by simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module]; norm_num)
      (fun j t ht hm ↦ by
        fin_cases j
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm
          linarith [ht.1, ht.2]
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm
          exact ⟨rfl, by linarith⟩)]
    have hsign : wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoSndNormal
        ((2, -1) - (-1, -2)) = 1 :=
      wallCrossingSign_of_neg (by rw [realCharacter_planarSndNormal]; norm_num)
    change NilpotentBCHGroup.exp
      (wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoSndNormal
        ((2, -1) - (-1, -2)) • Y₂) = NilpotentBCHGroup.exp Y₂
    rw [hsign, one_smul]
  have hp4 : D.orderSegmentProduct 2 (2, -1) (2, 1) hs4 = NilpotentBCHGroup.exp (-X₂) := by
    rw [singleWallFactor_planarIncoming d H hX hY 2 hs4 0 (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
      (by simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module]; norm_num)
      (fun j t _ hm ↦ by
        fin_cases j
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm
          exact ⟨rfl, by linarith⟩
        · simp [planarIncomingTwoLineDiagram, AffineMap.lineMap_apply_module] at hm; linarith)]
    have hsign : wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoFstNormal
        ((2, 1) - (2, -1)) = -1 :=
      wallCrossingSign_of_pos (by rw [realCharacter_planarFstNormal]; norm_num)
    change NilpotentBCHGroup.exp
      (wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoFstNormal
        ((2, 1) - (2, -1)) • X₂) = NilpotentBCHGroup.exp (-X₂)
    rw [hsign, neg_one_smul]
  rw [D.orderPathProduct_cons_cons, D.orderPathProduct_cons_cons, D.orderPathProduct_cons_cons,
    D.orderPathProduct_cons_cons, D.orderPathProduct_singleton, mul_one, hp1, hp2, hp3, hp4]
  have hcomm := NilpotentBCHGroup.exp_mul_exp_mul_inv_mul_inv_of_classTwo
    (classTwo_truncatedLie_two (ℒ := ℒ) d) (-Y₂) X₂
  rw [NilpotentBCHGroup.inv_exp, neg_neg, NilpotentBCHGroup.inv_exp] at hcomm
  have hassoc :
      NilpotentBCHGroup.exp (-Y₂) * (NilpotentBCHGroup.exp X₂ *
        (NilpotentBCHGroup.exp Y₂ * NilpotentBCHGroup.exp (-X₂))) =
      NilpotentBCHGroup.exp (-Y₂) * NilpotentBCHGroup.exp X₂ *
        NilpotentBCHGroup.exp Y₂ * NilpotentBCHGroup.exp (-X₂) := by
    rw [← mul_assoc, ← mul_assoc]
  rw [hassoc, hcomm, neg_lie, ← lie_skew X₂ Y₂]

/-- Whenever `[X₂, Y₂] ≠ 0` in `d.truncatedLie ℒ 2`, the uncompleted two-line diagram
`planarIncomingTwoLineDiagram` is **inconsistent** at order `2`. -/
theorem not_isConsistentAtOrder_two_planarIncomingTwoLineDiagram {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hbr : ⁅((CompletedLie.ofLie (d := d) (ℒ := ℒ) X).proj 2),
      (CompletedLie.ofLie (d := d) (ℒ := ℒ) Y).proj 2⁆ ≠ 0) :
    ¬ (planarIncomingTwoLineDiagram d H hX hY).IsConsistentAtOrder 2 := by
  intro hcons
  have h1 := hcons.orderPathProduct_loop_eq_one (p := (2, 1))
    (rest := [(-1, 1), (-1, -2), (2, -1)])
    (isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop d H hX hY 2)
  change (planarIncomingTwoLineDiagram d H hX hY).orderPathProduct 2 planarPentagonLoop
    (isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop d H hX hY 2) = 1 at h1
  rw [orderPathProduct_two_planarIncomingTwoLineDiagram_loop, NilpotentBCHGroup.exp_eq_one_iff]
    at h1
  apply hbr
  simpa only [CompletedLie.proj_ofLie] using h1

end PlanarBCH

/-! ### 3. Rank-Two Tropical Vertex Inconsistency Witness -/

section TropicalIncomingWitness

/-- In `TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant`, the order-`2` Lie projections of the
coordinate wall generators `rankTwoFstWallGen` and `rankTwoSndWallGen` do not commute. -/
theorem lie_proj_two_rankTwoWallGen_ne_zero :
    ⁅(CompletedLie.ofLie (d := nonnegQuadrantPositiveDegrees)
        (ℒ := tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant) rankTwoFstWallGen).proj 2,
      (CompletedLie.ofLie (d := nonnegQuadrantPositiveDegrees)
        (ℒ := tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant) rankTwoSndWallGen).proj 2⁆ ≠ 0 := by
  rw [← LieHom.map_lie, ← LieHom.map_lie, lie_rankTwoFstWallGen_rankTwoSndWallGen,
    CompletedLie.proj_ofLie]
  intro h0
  have hmem := (nonnegQuadrantPositiveDegrees.mem_degreeIdeal_iff _).mp
    ((LieSubmodule.Quotient.mk_eq_zero _).mp h0) (1, 1) (by simp)
  have hgrade : rankTwoDiagWallGen ∈ tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant (1, 1) :=
    ofHomogeneous_mem_tropicalVertexGrade (1, 1) (by simp) (by decide) _ (by simp)
  rw [DirectSum.decompose_of_mem_same _ hgrade] at hmem
  simpa using DFunLike.congr_fun (TropicalVertexLie.ofHomogeneous_eq_zero_iff.mp hmem) (1, 0)

/-- Negative consistency witness on `TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant`: the uncompleted
two-line coordinate diagram is **not** consistent at order `2`. -/
theorem not_isConsistentAtOrder_two_tropicalIncomingTwoLineDiagram :
    ¬ (planarIncomingTwoLineDiagram nonnegQuadrantPositiveDegrees
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant)
        rankTwoFstWallGen_mem_wall rankTwoSndWallGen_mem_wall).IsConsistentAtOrder 2 :=
  not_isConsistentAtOrder_two_planarIncomingTwoLineDiagram
    nonnegQuadrantPositiveDegrees
    (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant)
    rankTwoFstWallGen_mem_wall rankTwoSndWallGen_mem_wall
    lie_proj_two_rankTwoWallGen_ne_zero

end TropicalIncomingWitness

end PlanarPentagon

end TauCeti
