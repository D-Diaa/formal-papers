/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Grid.Symmetry
public import TauCeti.Algebra.Bigraded.Stabilization
public import TauCeti.KnotTheory.Grid.Homology.FullyBlockedBigraded
public import TauCeti.KnotTheory.Grid.Stabilization.NorthEast.Grading

import TauCeti.KnotTheory.Grid.Differential.Symmetry
import TauCeti.KnotTheory.Grid.Homology.Symmetry
import TauCeti.KnotTheory.Grid.Unknot.PoincareSeries

/-!
# Symmetries and Full Grid-Move Invariance of Stabilized Blocked Grid Homology

For grid diagrams with an odd number of link components (`TauCeti.OddComponentGridDiagram`), fully
blocked grid homology over `ZMod 2` carries an internal `(M_O, A)` bigrading with Poincaré series
`TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries :
TauCeti.Bigraded.Series`. This module proves that cyclic row and column shifts, diagonal
transposition, coordinate half-turn rotation, and elementary row or column commutations preserve the
unstabilized bigraded Poincaré series, whereas every elementary stabilization (of either marking
type and in any local corner) multiplies it by `TauCeti.Bigraded.W`. Consequently, arbitrary
sequences of grid moves preserve the `⊗ W`-stable class and its unique `W`-indivisible
representative `TauCeti.Bigraded.reducedRep`, descending to a move-invariant bigraded series
`PaperLib.KnotTheory.Grid.GridLink.reducedFullyBlockedPoincareSeries` on `TauCeti.GridLink`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Grid.GridChain.halfTurnEquiv`: the `R`-linear automorphism on
  `TauCeti.GridChain R n` induced by `TauCeti.GridState.halfTurn`.
* `PaperLib.KnotTheory.Grid.GridLink.reducedFullyBlockedPoincareSeries`: the canonical
  `W`-reduced fully blocked Poincaré series on `TauCeti.GridLink` (vanishing when the component
  count is not odd).

## Main results

Under `namespace PaperLib.KnotTheory.Grid`:

* `GridDiagram.fullyBlockedRectangleCount_rotate_halfTurn`,
  `GridDiagram.fullyBlockedDifferential_rotate_apply`: half-turn chain intertwining of the fully
  blocked differential over `ZMod 2`.
* `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_relabelRows_finRotate`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_relabelColumns_finRotate`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_transpose`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_rotate`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_of_isRowCommutation`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo`:
  invariance of the unstabilized fully blocked Poincaré series under size-preserving symmetries and
  commutations.
* `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_stabilizeX_succ`,
  `OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization`,
  `OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_isMove`,
  `OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo`,
  `OddComponentGridDiagram.stableMk_bigradedFullyBlockedHomologyPoincareSeries_eq_of_movesTo`,
  `OddComponentGridDiagram.reducedRep_bigradedFullyBlockedHomologyPoincareSeries_eq_of_movesTo`:
  stabilization factor `W` and full grid-move invariance of the stable class and canonical
  `W`-reduced representative.
* `GridLink.reducedFullyBlockedPoincareSeries_toGridLink_odd`,
  `GridLink.reducedFullyBlockedPoincareSeries_toGridLink_of_odd`,
  `GridLink.reducedFullyBlockedPoincareSeries_toGridLink_of_isKnot`,
  `GridLink.reducedFullyBlockedPoincareSeries_toGridLink_of_not_odd`,
  `GridLink.reducedFullyBlockedPoincareSeries_eq_zero_of_not_odd`,
  `GridLink.reducedFullyBlockedPoincareSeries_eq_zero_of_even`,
  `GridLink.isReduced_reducedFullyBlockedPoincareSeries`,
  `GridLink.reducedFullyBlockedPoincareSeries_transpose`,
  `GridLink.reducedFullyBlockedPoincareSeries_rotate`,
  `GridLink.reducedFullyBlockedPoincareSeries_unknot`,
  `GridLink.reducedFullyBlockedPoincareSeries_torusLink_one_one`: quotient descent to
  `TauCeti.GridLink`, symmetry invariance, and evaluation on the unknot and Hopf grid link.

## References

* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*
  (2007), Geometry & Topology 11, 2339–2412, Section 3.1, doi:10.2140/gt.2007.11.2339.
* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links* (2015),
  Mathematical Surveys and Monographs 208, Chapters 3–5 (§§4.3–4.4, §§5.1–5.2),
  doi:10.1090/surv/208.

## Tags

grid diagram, grid homology, Poincaré series, grid moves, stabilization, link invariant
-/

public section

namespace PaperLib.KnotTheory.Grid

open TauCeti

/-! ### Half-turn chain automorphism and differential intertwining -/

namespace GridChain

open TauCeti.GridChain

/-- The linear automorphism on `TauCeti.GridChain R n` induced by `TauCeti.GridState.halfTurn`. -/
noncomputable def halfTurnEquiv (R : Type*) [Semiring R] (n : ℕ) :
    GridChain R n ≃ₗ[R] GridChain R n :=
  Finsupp.domLCongr (Function.Involutive.toPerm GridState.halfTurn GridState.halfTurn_involutive)

/-- Action of `PaperLib.KnotTheory.Grid.GridChain.halfTurnEquiv` on a single generator
`Finsupp.single x a`. -/
@[simp] theorem halfTurnEquiv_single (R : Type*) [Semiring R] (n : ℕ) (x : GridState n) (a : R) :
    halfTurnEquiv R n (Finsupp.single x a) = Finsupp.single x.halfTurn a :=
  Finsupp.domLCongr_single _ x a

/-- Coefficientwise evaluation of `PaperLib.KnotTheory.Grid.GridChain.halfTurnEquiv`. -/
@[simp] theorem halfTurnEquiv_apply (R : Type*) [Semiring R] (n : ℕ) (c : GridChain R n)
    (y : GridState n) : halfTurnEquiv R n c y = c y.halfTurn := by
  rw [halfTurnEquiv, Finsupp.domLCongr_apply]
  exact Finsupp.equivMapDomain_apply _ _ _

/-- The half-turn chain automorphism is its own inverse. -/
@[simp] theorem halfTurnEquiv_symm (R : Type*) [Semiring R] (n : ℕ) :
    (halfTurnEquiv R n).symm = halfTurnEquiv R n := by
  rw [halfTurnEquiv, Finsupp.domLCongr_symm,
    Function.Involutive.toPerm_symm GridState.halfTurn_involutive]

end GridChain

namespace GridDiagram

open TauCeti.GridDiagram

/-- Coordinate half-turn rotation and state half-turn preserve fully blocked empty-rectangle counts
modulo `2`. -/
theorem fullyBlockedRectangleCount_rotate_halfTurn {n : ℕ} (G : GridDiagram n)
    (x y : GridState n) :
    G.rotate.fullyBlockedRectangleCount x.halfTurn y.halfTurn =
      G.fullyBlockedRectangleCount x y := by
  rw [fullyBlockedRectangleCount_eq_constantCoeff, fullyBlockedRectangleCount_eq_constantCoeff,
    unblockedCoefficient_rotate_halfTurn (R := ZMod 2), MvPolynomial.constantCoeff_rename]

/-- `PaperLib.KnotTheory.Grid.GridChain.halfTurnEquiv` intertwines the fully blocked differentials
of `G` and `G.rotate`. -/
@[simp] theorem fullyBlockedDifferential_rotate_apply {n : ℕ} (G : GridDiagram n)
    (c : GridChain (ZMod 2) n) :
    G.rotate.fullyBlockedDifferential (GridChain.halfTurnEquiv (ZMod 2) n c) =
      GridChain.halfTurnEquiv (ZMod 2) n (G.fullyBlockedDifferential c) := by
  have key : G.rotate.fullyBlockedDifferential ∘ₗ
      (GridChain.halfTurnEquiv (ZMod 2) n).toLinearMap =
      (GridChain.halfTurnEquiv (ZMod 2) n).toLinearMap ∘ₗ G.fullyBlockedDifferential := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (Finsupp.ext fun y ↦ ?_)
    obtain ⟨y, rfl⟩ : ∃ y', y'.halfTurn = y := ⟨y.halfTurn, GridState.halfTurn_halfTurn y⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
      GridChain.halfTurnEquiv_single, fullyBlockedDifferential_single_apply,
      GridChain.halfTurnEquiv_apply, GridState.halfTurn_halfTurn,
      fullyBlockedRectangleCount_rotate_halfTurn]
  exact DFunLike.congr_fun key c

end GridDiagram

/-! ### Symmetries and full grid-move invariance of stabilized blocked grid homology -/

namespace OddComponentGridDiagram

open TauCeti.OddComponentGridDiagram

section FixedSize

variable {n : ℕ}

private theorem poincareSeries_eq_of_intertwining {G G' : OddComponentGridDiagram n}
    (ec : GridChain (ZMod 2) n ≃ₗ[ZMod 2] GridChain (ZMod 2) n) (f : GridState n → GridState n)
    (hsingle : ∀ x : GridState n, ec (Finsupp.single x 1) = Finsupp.single (f x) 1)
    (hdiff : ∀ c, G'.1.fullyBlockedDifferential (ec c) = ec (G.1.fullyBlockedDifferential c))
    (hdeg : ∀ x : GridState n, G'.bidegree (f x) = G.bidegree x) :
    G'.bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries := by
  refine (G.bigradedFullyBlockedHomologyPoincareSeries_eq_of_linearEquiv
    (G.1.fullyBlockedHomologyEquivOfIntertwining G'.1 ec hdiff) fun g y ↦ ?_).symm
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    rw [bigradedFullyBlockedHomologyProjection_mk,
      GridDiagram.fullyBlockedHomologyEquivOfIntertwining_apply_mk,
      GridDiagram.fullyBlockedHomologyEquivOfIntertwining_apply_mk,
      bigradedFullyBlockedHomologyProjection_mk]
    congr 1
    apply Subtype.ext
    rw [GridDiagram.fullyBlockedCyclesEquivOfIntertwining_apply]
    have hmap := G.map_bigradedChainInclusion_bigradedChainProjection G' ec.toLinearMap 0
      (fun x y hy ↦ by
        rw [add_zero] at hy
        rw [LinearEquiv.coe_coe, hsingle]
        exact Finsupp.single_eq_of_ne' fun hxy ↦ hy (hxy ▸ hdeg x)) g z
    rw [add_zero] at hmap
    exact hmap.trans (congrArg
      (fun d ↦ G'.bigradedChainInclusion (ZMod 2) g (G'.bigradedChainProjection (ZMod 2) g d))
      (G.1.fullyBlockedCyclesEquivOfIntertwining_apply G'.1 ec hdiff z).symm)

/-- Cyclic row shift preserves the bigraded Poincaré series of fully blocked grid homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_relabelRows_finRotate
    (G : OddComponentGridDiagram n) :
    (G.relabelRows (finRotate n)).bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries :=
  poincareSeries_eq_of_intertwining (GridChain.relabelRowsEquiv (finRotate n))
    (GridState.relabelRows (finRotate n)) (fun x ↦ GridChain.relabelRowsEquiv_single _ x 1)
    (fun c ↦ by
      rw [val_relabelRows]
      exact G.1.fullyBlockedDifferential_relabelRows_finRotate_apply c)
    fun x ↦ Prod.ext
      (by
        rw [bidegree_fst, bidegree_fst, val_relabelRows]
        have h := G.1.maslovO_relabelRows_finRotate x
        rw [GridDiagram.maslovO_eq_intCast, GridDiagram.maslovO_eq_intCast] at h
        exact_mod_cast h)
      (by
        rw [bidegree_snd, bidegree_snd]
        exact G.alexanderℤ_relabelRows_finRotate x)

/-- Cyclic column shift preserves the bigraded Poincaré series of fully blocked grid homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_relabelColumns_finRotate
    (G : OddComponentGridDiagram n) :
    (G.relabelColumns (finRotate n)).bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries :=
  poincareSeries_eq_of_intertwining (GridChain.relabelColumnsEquiv (finRotate n))
    (GridState.relabelColumns (finRotate n)) (fun x ↦ GridChain.relabelColumnsEquiv_single _ x 1)
    (fun c ↦ by
      rw [val_relabelColumns]
      exact G.1.fullyBlockedDifferential_relabelColumns_finRotate_apply c)
    fun x ↦ Prod.ext
      (by
        rw [bidegree_fst, bidegree_fst, val_relabelColumns]
        have h := G.1.maslovO_relabelColumns_finRotate x
        rw [GridDiagram.maslovO_eq_intCast, GridDiagram.maslovO_eq_intCast] at h
        exact_mod_cast h)
      (by
        rw [bidegree_snd, bidegree_snd]
        exact G.alexanderℤ_relabelColumns_finRotate x)

/-- Diagonal transposition preserves the bigraded Poincaré series of fully blocked grid homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_transpose
    (G : OddComponentGridDiagram n) :
    G.transpose.bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries :=
  poincareSeries_eq_of_intertwining (GridChain.transposeEquiv (ZMod 2) n) GridState.transpose
    (fun x ↦ GridChain.transposeEquiv_single x 1)
    (fun c ↦ by
      rw [val_transpose]
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using
        DFunLike.congr_fun G.1.fullyBlockedDifferential_transpose c)
    fun x ↦ Prod.ext
      (by
        rw [bidegree_fst, bidegree_fst, val_transpose]
        exact G.1.maslovOℤ_transpose x)
      (by
        rw [bidegree_snd, bidegree_snd]
        exact G.alexanderℤ_transpose x)

/-- Half-turn rotation preserves the bigraded Poincaré series of fully blocked grid homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_rotate (G : OddComponentGridDiagram n) :
    G.rotate.bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries :=
  poincareSeries_eq_of_intertwining (GridChain.halfTurnEquiv (ZMod 2) n) GridState.halfTurn
    (fun x ↦ GridChain.halfTurnEquiv_single (ZMod 2) n x 1)
    (fun c ↦ by
      rw [val_rotate]
      exact PaperLib.KnotTheory.Grid.GridDiagram.fullyBlockedDifferential_rotate_apply G.1 c)
    fun x ↦ Prod.ext
      (by
        rw [bidegree_fst, bidegree_fst, val_rotate]
        exact G.1.maslovOℤ_rotate_halfTurn x)
      (by
        rw [bidegree_snd, bidegree_snd]
        exact G.alexanderℤ_rotate_halfTurn x)

/-- An elementary row commutation preserves the bigraded Poincaré series of fully blocked grid
homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_of_isRowCommutation
    {G G' : OddComponentGridDiagram n} (h : GridDiagram.IsRowCommutation G.1 G'.1) :
    G.bigradedFullyBlockedHomologyPoincareSeries =
      G'.bigradedFullyBlockedHomologyPoincareSeries := by
  rw [← bigradedFullyBlockedHomologyPoincareSeries_transpose G,
    ← bigradedFullyBlockedHomologyPoincareSeries_transpose G']
  exact bigradedFullyBlockedHomologyPoincareSeries_eq_of_isColumnCommutation
    ((GridDiagram.isColumnCommutation_transpose G.1 G'.1).mpr h)

/-- Any elementary row or column commutation preserves the bigraded Poincaré series of fully
blocked grid homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation
    {G G' : OddComponentGridDiagram n} (h : GridDiagram.IsCommutation G.1 G'.1) :
    G.bigradedFullyBlockedHomologyPoincareSeries =
      G'.bigradedFullyBlockedHomologyPoincareSeries :=
  ((GridDiagram.isCommutation_iff G.1 G'.1).mp h).elim
    bigradedFullyBlockedHomologyPoincareSeries_eq_of_isRowCommutation
    bigradedFullyBlockedHomologyPoincareSeries_eq_of_isColumnCommutation

/-- Any sequence of cyclic shifts and commutations preserves the bigraded Poincaré series of fully
blocked grid homology. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
    {G G' : OddComponentGridDiagram n} (h : GridDiagram.CommutationMovesTo G.1 G'.1) :
    G.bigradedFullyBlockedHomologyPoincareSeries =
      G'.bigradedFullyBlockedHomologyPoincareSeries :=
  h.induction_on
    (motive := fun A B ↦ ∀ (hA : Odd A.componentCount) (hB : Odd B.componentCount),
      bigradedFullyBlockedHomologyPoincareSeries ⟨A, hA⟩ =
        bigradedFullyBlockedHomologyPoincareSeries ⟨B, hB⟩)
    (fun H hA hB ↦ by
      rw [show (⟨H.relabelRows (finRotate n), hB⟩ : OddComponentGridDiagram n) =
        OddComponentGridDiagram.relabelRows ⟨H, hA⟩ (finRotate n) from
        Subtype.ext (val_relabelRows ⟨H, hA⟩ (finRotate n)).symm,
        bigradedFullyBlockedHomologyPoincareSeries_relabelRows_finRotate])
    (fun H hA hB ↦ by
      rw [show (⟨H.relabelColumns (finRotate n), hB⟩ : OddComponentGridDiagram n) =
        OddComponentGridDiagram.relabelColumns ⟨H, hA⟩ (finRotate n) from
        Subtype.ext (val_relabelColumns ⟨H, hA⟩ (finRotate n)).symm,
        bigradedFullyBlockedHomologyPoincareSeries_relabelColumns_finRotate])
    (fun hcomm hA hB ↦ bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation
      (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) hcomm)
    (fun _ _ _ ↦ rfl) (fun _ ih hA hB ↦ (ih hB hA).symm)
    (fun hAB _ ih ih' hA hC ↦
      have hB : Odd _ := hAB.movesTo.componentCount_eq ▸ hA
      (ih hA hB).trans (ih' hB hC)) G.2 G'.2

/-- Northeast corner `X`-stabilization multiplies the bigraded Poincaré series of fully blocked
grid homology by `TauCeti.Bigraded.W`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_stabilizeX_succ
    (G : OddComponentGridDiagram n) (s : Fin n) :
    bigradedFullyBlockedHomologyPoincareSeries
        (TauCeti.OddComponentGridDiagram.stabilizeXSucc G s) =
      G.bigradedFullyBlockedHomologyPoincareSeries * Bigraded.W := by
  rw [← bigradedFullyBlockedHomologyPoincareSeries_rotate
      (TauCeti.OddComponentGridDiagram.stabilizeXSucc G s),
    TauCeti.OddComponentGridDiagram.rotate_stabilizeXSucc G s,
    bigradedFullyBlockedHomologyPoincareSeries_stabilizeX,
    bigradedFullyBlockedHomologyPoincareSeries_rotate]

/-- Every elementary stabilization (of either marking type and in any local corner) multiplies the
bigraded Poincaré series of fully blocked grid homology by `TauCeti.Bigraded.W`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization
    {G : OddComponentGridDiagram n} {H : OddComponentGridDiagram (n + 1)}
    (h : GridDiagram.IsStabilization G.1 H.1) :
    H.bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries * Bigraded.W := by
  obtain ⟨s, hs | hs⟩ := h.exists_commutationMovesTo
  · rw [bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo (G := H)
      (G' := G.stabilizeX s) hs, bigradedFullyBlockedHomologyPoincareSeries_stabilizeX]
  · rw [bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo (G := H)
      (G' := TauCeti.OddComponentGridDiagram.stabilizeXSucc G s) hs,
      bigradedFullyBlockedHomologyPoincareSeries_stabilizeX_succ]

end FixedSize

/-- Every elementary grid move preserves the `⊗ W`-stable equivalence class of the bigraded
Poincaré series of fully blocked grid homology. -/
theorem isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_isMove
    {n m : ℕ} {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : GridDiagram.IsMove ⟨n, G.1⟩ ⟨m, G'.1⟩) :
    Bigraded.IsStablyEquiv G.bigradedFullyBlockedHomologyPoincareSeries
      G'.bigradedFullyBlockedHomologyPoincareSeries := by
  cases h with
  | cyclicRows h =>
    rcases h with h | h
    · rw [Subtype.ext (h.trans (G.val_relabelRows _).symm),
        bigradedFullyBlockedHomologyPoincareSeries_relabelRows_finRotate]
    · rw [Subtype.ext (h.trans (G'.val_relabelRows _).symm),
        bigradedFullyBlockedHomologyPoincareSeries_relabelRows_finRotate]
  | cyclicColumns h =>
    rcases h with h | h
    · rw [Subtype.ext (h.trans (G.val_relabelColumns _).symm),
        bigradedFullyBlockedHomologyPoincareSeries_relabelColumns_finRotate]
    · rw [Subtype.ext (h.trans (G'.val_relabelColumns _).symm),
        bigradedFullyBlockedHomologyPoincareSeries_relabelColumns_finRotate]
  | commutation h => rw [bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation h]
  | stabilization h =>
    rw [bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization h,
      ← pow_one Bigraded.W]
    exact (Bigraded.isStablyEquiv_mul_W_pow _ 1).symm
  | destabilization h =>
    rw [bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization (G := G') (H := G)
      ((GridDiagram.isDestabilization_iff_isStabilization _ _).mp h), ← pow_one Bigraded.W]
    exact Bigraded.isStablyEquiv_mul_W_pow _ 1

/-- Odd-component grid diagrams connected by an arbitrary sequence of grid moves have stably
equivalent fully blocked Poincaré series. -/
theorem isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo
    {n m : ℕ} {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : GridDiagram.MovesTo G.1 G'.1) :
    Bigraded.IsStablyEquiv G.bigradedFullyBlockedHomologyPoincareSeries
      G'.bigradedFullyBlockedHomologyPoincareSeries :=
  h.induction_on
    (motive := fun A B ↦ ∀ (hA : Odd A.2.componentCount) (hB : Odd B.2.componentCount),
      Bigraded.IsStablyEquiv (bigradedFullyBlockedHomologyPoincareSeries ⟨A.2, hA⟩)
        (bigradedFullyBlockedHomologyPoincareSeries ⟨B.2, hB⟩))
    (fun hm hA hB ↦ isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_isMove
      (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) hm)
    (fun _ _ _ ↦ Bigraded.isStablyEquiv_refl _) (fun _ ih hA hB ↦ (ih hB hA).symm)
    (fun hAB _ ih ih' hA hC ↦
      have hB : Odd _ := hAB.componentCount_eq ▸ hA
      (ih hA hB).trans (ih' hB hC)) G.2 G'.2

/-- Odd-component grid diagrams connected by an arbitrary sequence of grid moves define the same
element of `TauCeti.Bigraded.StableSeries`. -/
theorem stableMk_bigradedFullyBlockedHomologyPoincareSeries_eq_of_movesTo
    {n m : ℕ} {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : GridDiagram.MovesTo G.1 G'.1) :
    Bigraded.stableMk G.bigradedFullyBlockedHomologyPoincareSeries =
      Bigraded.stableMk G'.bigradedFullyBlockedHomologyPoincareSeries :=
  Bigraded.stableMk_eq_stableMk_iff.mpr
    (isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo h)

/-- Odd-component grid diagrams connected by an arbitrary sequence of grid moves have identical
canonical `W`-reduced fully blocked Poincaré series. -/
theorem reducedRep_bigradedFullyBlockedHomologyPoincareSeries_eq_of_movesTo
    {n m : ℕ} {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : GridDiagram.MovesTo G.1 G'.1) :
    Bigraded.reducedRep G.bigradedFullyBlockedHomologyPoincareSeries =
      Bigraded.reducedRep G'.bigradedFullyBlockedHomologyPoincareSeries :=
  Bigraded.isStablyEquiv_iff_reducedRep_eq.mp
    (isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo h)

end OddComponentGridDiagram

/-! ### Descent of the reduced fully blocked Poincaré series to `GridLink` -/

namespace GridLink

open TauCeti.GridLink

private noncomputable def diagramReducedPoincareSeries (n : ℕ) (G : GridDiagram n) :
    Bigraded.Series :=
  if h : Odd G.componentCount then
    Bigraded.reducedRep (OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries ⟨G, h⟩)
  else 0

private theorem diagramReducedPoincareSeries_eq_of_movesTo {n m : ℕ} {G : GridDiagram n}
    {G' : GridDiagram m} (hm : GridDiagram.MovesTo G G') :
    diagramReducedPoincareSeries n G = diagramReducedPoincareSeries m G' := by
  by_cases hG : Odd G.componentCount
  · have hG' : Odd G'.componentCount := hm.componentCount_eq ▸ hG
    simp only [diagramReducedPoincareSeries, dite_true, hG, hG']
    exact
      OddComponentGridDiagram.reducedRep_bigradedFullyBlockedHomologyPoincareSeries_eq_of_movesTo
        (G := ⟨G, hG⟩) (G' := ⟨G', hG'⟩) hm
  · have hG' : ¬ Odd G'.componentCount := hm.componentCount_eq ▸ hG
    simp only [diagramReducedPoincareSeries, hG, hG', dite_false]

/-- The canonical `W`-reduced fully blocked Poincaré series of a grid link `L`: equal to
`TauCeti.Bigraded.reducedRep G.bigradedFullyBlockedHomologyPoincareSeries` for any presenting
odd-component grid diagram `G`, and `0` when `L` has an even number of link components. -/
noncomputable def reducedFullyBlockedPoincareSeries : GridLink → Bigraded.Series :=
  GridLink.lift diagramReducedPoincareSeries
    (fun G ↦ diagramReducedPoincareSeries_eq_of_movesTo G.cyclicRows_movesTo)
    (fun G ↦ diagramReducedPoincareSeries_eq_of_movesTo G.cyclicColumns_movesTo)
    (fun h ↦ diagramReducedPoincareSeries_eq_of_movesTo h.movesTo)
    (fun h ↦ diagramReducedPoincareSeries_eq_of_movesTo h.movesTo)

private theorem reducedFullyBlockedPoincareSeries_toGridLink_eq {n : ℕ} (G : GridDiagram n) :
    reducedFullyBlockedPoincareSeries G.toGridLink = diagramReducedPoincareSeries n G :=
  lift_toGridLink diagramReducedPoincareSeries
    (fun H ↦ diagramReducedPoincareSeries_eq_of_movesTo H.cyclicRows_movesTo)
    (fun H ↦ diagramReducedPoincareSeries_eq_of_movesTo H.cyclicColumns_movesTo)
    (fun h ↦ diagramReducedPoincareSeries_eq_of_movesTo h.movesTo)
    (fun h ↦ diagramReducedPoincareSeries_eq_of_movesTo h.movesTo) G

/-- On an odd-component grid diagram `G`, `reducedFullyBlockedPoincareSeries` equals the
`W`-reduced representative of its bigraded fully blocked homology Poincaré series. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_toGridLink_odd {n : ℕ}
    (G : OddComponentGridDiagram n) :
    reducedFullyBlockedPoincareSeries G.1.toGridLink =
      Bigraded.reducedRep G.bigradedFullyBlockedHomologyPoincareSeries := by
  rw [reducedFullyBlockedPoincareSeries_toGridLink_eq]
  simp only [diagramReducedPoincareSeries, G.2, dite_true]

/-- On a diagram `G` with an odd number of link components, `reducedFullyBlockedPoincareSeries`
evaluates to `TauCeti.Bigraded.reducedRep` of its fully blocked Poincaré series. -/
theorem reducedFullyBlockedPoincareSeries_toGridLink_of_odd {n : ℕ} {G : GridDiagram n}
    (hG : Odd G.componentCount) :
    reducedFullyBlockedPoincareSeries G.toGridLink =
      Bigraded.reducedRep
        (OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries ⟨G, hG⟩) :=
  reducedFullyBlockedPoincareSeries_toGridLink_odd ⟨G, hG⟩

/-- On a knot grid diagram `G`, `reducedFullyBlockedPoincareSeries` evaluates to the reduced
representative of `hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries`. -/
theorem reducedFullyBlockedPoincareSeries_toGridLink_of_isKnot {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) :
    reducedFullyBlockedPoincareSeries G.toGridLink =
      Bigraded.reducedRep
        hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries :=
  reducedFullyBlockedPoincareSeries_toGridLink_odd hG.toOddComponentGridDiagram

/-- On a diagram `G` whose component count is not odd, `reducedFullyBlockedPoincareSeries`
vanishes. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_toGridLink_of_not_odd {n : ℕ} {G : GridDiagram n}
    (hG : ¬ Odd G.componentCount) : reducedFullyBlockedPoincareSeries G.toGridLink = 0 := by
  rw [reducedFullyBlockedPoincareSeries_toGridLink_eq]
  simp only [diagramReducedPoincareSeries, hG, dite_false]

/-- On any grid link `L` whose component count is not odd (equivalently, even),
`reducedFullyBlockedPoincareSeries L = 0`. -/
theorem reducedFullyBlockedPoincareSeries_eq_zero_of_not_odd {L : GridLink}
    (hL : ¬ Odd L.componentCount) : reducedFullyBlockedPoincareSeries L = 0 := by
  induction L using GridLink.ind with
  | h G =>
    rw [componentCount_toGridLink] at hL
    exact reducedFullyBlockedPoincareSeries_toGridLink_of_not_odd hL

/-- On any grid link `L` with an even number of components, `reducedFullyBlockedPoincareSeries L`
vanishes. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_eq_zero_of_even {L : GridLink}
    (hL : Even L.componentCount) : reducedFullyBlockedPoincareSeries L = 0 :=
  reducedFullyBlockedPoincareSeries_eq_zero_of_not_odd (Nat.not_odd_iff_even.mpr hL)

/-- For every grid link `L`, `reducedFullyBlockedPoincareSeries L` is `W`-reduced. -/
@[simp] theorem isReduced_reducedFullyBlockedPoincareSeries (L : GridLink) :
    Bigraded.IsReduced (reducedFullyBlockedPoincareSeries L) := by
  induction L using GridLink.ind with
  | h G =>
    by_cases hG : Odd G.componentCount
    · rw [reducedFullyBlockedPoincareSeries_toGridLink_of_odd hG]
      exact Bigraded.isReduced_reducedRep _
    · rw [reducedFullyBlockedPoincareSeries_toGridLink_of_not_odd hG]
      exact Bigraded.isReduced_zero

private theorem reducedFullyBlockedPoincareSeries_toGridLink_eq_of_componentCount_eq
    {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    (hcnt : G'.componentCount = G.componentCount)
    (hser : ∀ hG : Odd G.componentCount,
      TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries
          ⟨G', hcnt.symm ▸ hG⟩ =
        TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries ⟨G, hG⟩) :
    reducedFullyBlockedPoincareSeries G'.toGridLink =
      reducedFullyBlockedPoincareSeries G.toGridLink := by
  by_cases hG : Odd G.componentCount
  · have hG' : Odd G'.componentCount := hcnt.symm ▸ hG
    rw [reducedFullyBlockedPoincareSeries_toGridLink_of_odd hG',
      reducedFullyBlockedPoincareSeries_toGridLink_of_odd hG]
    exact congrArg Bigraded.reducedRep (hser hG)
  · have hG' : ¬ Odd G'.componentCount := hcnt.symm ▸ hG
    rw [reducedFullyBlockedPoincareSeries_toGridLink_of_not_odd hG',
      reducedFullyBlockedPoincareSeries_toGridLink_of_not_odd hG]

/-- Diagonal transposition preserves
`PaperLib.KnotTheory.Grid.GridLink.reducedFullyBlockedPoincareSeries`. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_transpose (L : GridLink) :
    reducedFullyBlockedPoincareSeries L.transpose = reducedFullyBlockedPoincareSeries L := by
  induction L using GridLink.ind with
  | h G =>
    rw [transpose_toGridLink]
    exact reducedFullyBlockedPoincareSeries_toGridLink_eq_of_componentCount_eq
      G.componentCount_transpose fun hG ↦
        OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_transpose ⟨G, hG⟩

/-- Half-turn rotation preserves
`PaperLib.KnotTheory.Grid.GridLink.reducedFullyBlockedPoincareSeries`. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_rotate (L : GridLink) :
    reducedFullyBlockedPoincareSeries L.rotate = reducedFullyBlockedPoincareSeries L := by
  induction L using GridLink.ind with
  | h G =>
    rw [rotate_toGridLink]
    exact reducedFullyBlockedPoincareSeries_toGridLink_eq_of_componentCount_eq
      G.componentCount_rotate fun hG ↦
        OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_rotate ⟨G, hG⟩

/-- The reduced fully blocked Poincaré series of the unknot equals `1`. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_unknot :
    reducedFullyBlockedPoincareSeries unknot = 1 := by
  rw [← GridDiagram.toGridLink_unknot 0,
    reducedFullyBlockedPoincareSeries_toGridLink_of_isKnot (GridDiagram.isKnot_unknot 0),
    OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_unknot 0,
    Bigraded.reducedRep_W_pow]

/-- The reduced fully blocked Poincaré series of the two-component Hopf grid link vanishes. -/
@[simp] theorem reducedFullyBlockedPoincareSeries_torusLink_one_one :
    reducedFullyBlockedPoincareSeries (GridDiagram.torusLink 1 1).toGridLink = 0 := by
  refine reducedFullyBlockedPoincareSeries_eq_zero_of_even ?_
  rw [componentCount_toGridLink, GridDiagram.componentCount_torusLink_one_one]
  exact ⟨1, rfl⟩

end GridLink

end PaperLib.KnotTheory.Grid
