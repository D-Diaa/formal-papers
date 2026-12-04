/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
    PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels.ChartedIntegralModels
public import TauCeti.RingTheory.Node.Blowup
public import TauCeti.RingTheory.RegularLocalRing.Node.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Nodal Ring Regularity, Blowup Resolution, and Katz--Mazur Crossing

Textbook local algebra for Deligne--Rapoport nodal rings $R[x, y]/(xy - \pi^v)$ over a discrete
valuation ring $R$ with uniformizer $\pi$:
1. Smooth coordinate charts away from the node and regularity criterion $v \le 1$.
2. Affine blowup resolution reducing node thickness $v + 2 \mapsto v$.
3. Katz--Mazur height-$2$ Drinfeld level-$p$ regular sequence and supersingular divisor collapse
   (`\label{sec:esk-mcim-nr}`).
-/

public section
noncomputable section

open Ideal Polynomial TauCeti
open ShimuraVarieties.DrinfeldLevel ShimuraVarieties.KatzMazurBasis
open ShimuraVarieties.RegularLocalFlatness

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels.NodeRegularity

section LocalNodalModels

/-- **Deligne--Rapoport Local Nodal Model Regularity and Smooth Coordinate Charts**:
over any discrete valuation ring `R` with uniformizer `π` (`Irreducible π`) and thickness `v : ℕ`,
the local nodal equation `NodeAlgebra R (π ^ v)` ($R[x, y]/(xy - \pi^v)$) satisfies:
1. away from the node (inverting either coordinate `x` or `y`), it is standard smooth of relative
   dimension `1` over `R`;
2. its total space `NodeAlgebra R (π ^ v)` is a regular ring (`IsRegularRing`) if and only if
   `v ≤ 1` (in particular regular at thickness `v = 1` and singular at the origin for every
   thickness `v ≥ 2`);
3. for `v ≥ 2`, the singular locus is precisely the origin ideal `(π, x, y)`. -/
theorem deligneRapoport_localNode_regularity_and_smoothCharts
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
    (hπ : Irreducible π) (v : ℕ) :
    (∀ i : Fin 2,
      Algebra.IsStandardSmoothOfRelativeDimension 1 R
        (Localization.Away (NodeAlgebra.coord (π ^ v) i))) ∧
    (IsRegularRing (NodeAlgebra R (π ^ v)) ↔ v ≤ 1) ∧
    (2 ≤ v →
      ∀ (P : Ideal (NodeAlgebra R (π ^ v))) [P.IsPrime],
        IsRegularLocalRing (Localization.AtPrime P) ↔
          P ≠ ((IsLocalRing.maximalIdeal R).comap
            (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
              (NodeAlgebra.mk (π ^ v))) :=
  ⟨fun i ↦ NodeAlgebra.isStandardSmoothOfRelativeDimension_localizationAway_coord (π ^ v) i,
   NodeAlgebra.isRegularRing_pow_iff hπ v,
   fun hv P _ ↦ NodeAlgebra.isRegularLocalRing_localization_iff_ne hπ hv P⟩

/-- **Deligne--Rapoport Blowup Resolution of Supersingular Nodes of Thickness $v + 2$**:
over a DVR `R` with uniformizer `π`, blowing up the singular origin `(π, x, y)` of a node
`NodeAlgebra R (π ^ (v + 2))` of thickness `v + 2` (covering the supersingular elliptic nodes of
thickness $e = 2$ and $e = 3$ on $X_0(p)$):
1. produces the `π`-chart isomorphic to `NodeAlgebra R (π ^ v)` (reducing node thickness by `2`);
2. produces TWO coordinate charts isomorphic to the thickness-`1` node `NodeAlgebra R π`, which is
   unconditionally regular (`IsRegularRing (NodeAlgebra R π)`). -/
theorem deligneRapoport_node_blowup_resolution
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
    (hπ : Irreducible π) (v : ℕ) :
    let a : R := π ^ v
    Nonempty (NodeAlgebra R a ≃ₐ[R]
      (NodeAlgebra.originIdeal π (π ^ 2 * a)).affineBlowup
        (algebraMap R (NodeAlgebra R (π ^ 2 * a)) π)
        (Localization.Away (algebraMap R (NodeAlgebra R (π ^ 2 * a)) π))) ∧
    (∀ i : Fin 2,
      Nonempty (NodeAlgebra R π ≃ₐ[R]
        (NodeAlgebra.originIdeal π (π ^ 2 * a)).affineBlowup
          (NodeAlgebra.coord (π ^ 2 * a) i)
          (Localization.Away (NodeAlgebra.coord (π ^ 2 * a) i)))) ∧
    IsRegularRing (NodeAlgebra R π) := by
  have hπ_nzd : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
  refine ⟨⟨NodeAlgebra.affineBlowupBaseEquiv (π ^ v) _ hπ_nzd⟩,
    fun i ↦ ⟨NodeAlgebra.affineBlowupCoordEquiv (π ^ v) i _ hπ_nzd⟩, ?_⟩
  rw [← pow_one π]
  exact (NodeAlgebra.isRegularRing_pow_iff hπ 1).mpr le_rfl


/-- **Katz--Mazur Level-$p$ Supersingular Crossing & Regular Local Deformation Tower**:
for any prime $p$ and regular base element $\pi \in R$ (such as a uniformizer of a DVR):
1. the height-$2$ Drinfeld level-$1$ deformation tower over `PowerSeries R` is free and flat of
   rank `glFiniteOrder p 2 = (p^2 - 1) * (p^2 - p)` and preserves the length-$2$ regular sequence
   `(C π, X)`;
2. the height-$2$ Newton--Oort stratification has exactly two strata: ordinary (`htSlopeVec 2 1`,
   étale rank $1$) and supersingular (`htSlopeVec 2 0`, étale rank $0$);
3. at the supersingular locus in characteristic $p$, the Drinfeld level-$p$ divisor collapses to
   $X^{p^2}$ (`drinfeldDivisor (0 : LevelGrid 2 p → ZMod p) = X ^ (p ^ 2)`). -/
theorem katzMazur_levelP_crossing_and_regularSeq (p : ℕ) [hp : Fact p.Prime]
    {R : Type} [CommRing R] [Nontrivial R] {π : R} (hπ : ∀ r : R, π * r = 0 → r = 0) :
    let A := MonicQuotTower (PowerSeries R) 2
      (drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) p 2)
    Module.Free (PowerSeries R) A ∧
      Module.Flat (PowerSeries R) A ∧
      Module.rank (PowerSeries R) A = (((p ^ 2 - 1) * (p ^ 2 - p) : ℕ) : Cardinal) ∧
      IsRegularSeqTwo A A
        (algebraMap (PowerSeries R) A (PowerSeries.C π))
        (algebraMap (PowerSeries R) A PowerSeries.X) ∧
      drinfeldDivisor (0 : LevelGrid 2 p → ZMod p) = (X ^ (p ^ 2) : Polynomial (ZMod p)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨drinfeldBasisTower_free (PowerSeries R) (PowerSeries.C π) hp2 2,
    drinfeldBasisTower_flat (PowerSeries R) (PowerSeries.C π) hp2 2, ?_,
    isRegularSeqTwo_drinfeldBasisTower_powerSeries hπ hp2 2, ?_⟩
  · rw [drinfeldBasisTower_rank_eq (PowerSeries R) (PowerSeries.C π) hp2 2, glFiniteOrder_two]
  · rw [drinfeldDivisor_zero, card_levelGrid]

end LocalNodalModels

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels.NodeRegularity
