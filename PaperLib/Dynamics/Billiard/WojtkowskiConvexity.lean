/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Billiard.ReturnSection

/-!
# Incompatibility of Wojtkowski Hyperbolicity Criteria with Strict Convexity

This module proves, unconditionally under standard Lean axioms, that Wojtkowski's focusing
hyperbolicity criteria (`Dynamics.PiecewiseC4BilliardBoundary.SatisfiesWojtkowskiCriteria`) are
incompatible with strict convexity (`Dynamics.PiecewiseC4BilliardBoundary.IsStrictlyConvex`) for
any closed piecewise-$C^4$ planar billiard boundary (`Dynamics.PiecewiseC4BilliardBoundary`):

* If the boundary has $m \ge 2$ smooth $C^4$ arcs, strict convexity forces every arc to be strictly
  focusing and every interior vertex angle to satisfy $\alpha_i \le \pi$, whereas Wojtkowski's
  junction criterion forces $\alpha_i > \pi$ at every junction of two focusing arcs.
* If the boundary consists of a single smooth closed $C^4$ curve ($m = 1$) that is strictly
  focusing, Wojtkowski's monotonicity criterion requires $\rho_0'$ to be strictly decreasing on
  $[0, \ell_0]$, contradicting endpoint periodicity $\rho_0'(0) = \rho_0'(\ell_0)$.

## Main results

* `Dynamics.PiecewiseC4BilliardBoundary`
  `.not_satisfiesWojtkowskiCriteria_of_two_le_numArcs_of_isStrictlyConvex`:
  incompatibility when `2 ≤ B.numArcs`.
* `Dynamics.PiecewiseC4BilliardBoundary`
  `.not_satisfiesWojtkowskiCriteria_of_numArcs_eq_one_of_isFocusingArc`:
  incompatibility when `B.numArcs = 1` and every arc is focusing.
* `Dynamics.PiecewiseC4BilliardBoundary.not_isStrictlyConvex_of_satisfiesWojtkowskiCriteria`:
  every boundary satisfying Wojtkowski's criteria fails strict convexity.
* `Dynamics.PiecewiseC4BilliardBoundary.not_satisfiesWojtkowskiCriteria_of_isStrictlyConvex`:
  every strictly convex boundary fails Wojtkowski's criteria.
* `Dynamics.PiecewiseC4BilliardBoundary.circleBilliardBoundary_not_satisfiesWojtkowskiCriteria`:
  the unit circle fails Wojtkowski's criteria.
* `Dynamics.PiecewiseC4BilliardBoundary.twoArcWojtkowskiBoundary_not_isStrictlyConvex`:
  the two-arc nephroid Wojtkowski witness fails strict convexity.

## References

* M. Wojtkowski, *Principles for the design of billiards with nonvanishing Lyapunov exponents*,
  Comm. Math. Phys. **105** (1986), no. 3, 391–414, doi:10.1007/BF01205934.
* N. Chernov and R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs **127**,
  American Mathematical Society, Providence, RI, 2006, doi:10.1090/surv/127.
* S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library **30**, American
  Mathematical Society, Providence, RI, 2005, doi:10.1090/stml/030.
-/

public section

namespace Dynamics

namespace PiecewiseC4BilliardBoundary

/-- A strictly convex piecewise-$C^4$ planar billiard boundary with at least two smooth arcs
cannot satisfy Wojtkowski's hyperbolicity criteria: at vertex `0`, strict convexity gives an
interior angle `≤ π` while Wojtkowski's criterion for adjacent focusing arcs requires `> π`. -/
theorem not_satisfiesWojtkowskiCriteria_of_two_le_numArcs_of_isStrictlyConvex
    (B : PiecewiseC4BilliardBoundary) (h2 : 2 ≤ B.numArcs) (hconv : B.IsStrictlyConvex) :
    ¬ B.SatisfiesWojtkowskiCriteria := by
  intro hwojt
  let i : Fin B.numArcs := ⟨0, B.hnumArcs⟩
  have hpi : Real.pi < B.vertexInteriorAngle i :=
    hwojt.1 h2 i (hconv.1 i) (hconv.1 (B.nextArc i))
  have hle : B.vertexInteriorAngle i ≤ Real.pi := hconv.2 h2 i
  exact not_lt_of_ge hle hpi

/-- A single-arc smooth closed billiard boundary whose unique arc is strictly focusing cannot
satisfy Wojtkowski's hyperbolicity criteria: strict monotonicity of `deriv (B.radiusOfCurvature i)`
on `[0, B.arcLength i]` contradicts endpoint periodicity at `0` and `B.arcLength i`. -/
theorem not_satisfiesWojtkowskiCriteria_of_numArcs_eq_one_of_isFocusingArc
    (B : PiecewiseC4BilliardBoundary) (h1 : B.numArcs = 1) (hfoc : ∀ i, B.IsFocusingArc i) :
    ¬ B.SatisfiesWojtkowskiCriteria := by
  intro hwojt
  let i : Fin B.numArcs := ⟨0, B.hnumArcs⟩
  have hpos : 0 < B.arcLength i := B.harcLength_pos i
  have hanti : StrictAntiOn (deriv (B.radiusOfCurvature i)) (Set.Icc 0 (B.arcLength i)) :=
    hwojt.2 i (hfoc i)
  have hlt : deriv (B.radiusOfCurvature i) (B.arcLength i) < deriv (B.radiusOfCurvature i) 0 :=
    hanti ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos
  have heq : deriv (B.radiusOfCurvature i) 0 = deriv (B.radiusOfCurvature i) (B.arcLength i) :=
    B.deriv_radiusOfCurvature_endpoints_eq_of_numArcs_eq_one h1 i
  exact hlt.ne heq.symm

/-- Every piecewise-$C^4$ planar billiard boundary satisfying Wojtkowski's hyperbolicity criteria
fails strict convexity. -/
theorem not_isStrictlyConvex_of_satisfiesWojtkowskiCriteria
    (B : PiecewiseC4BilliardBoundary) (hwojt : B.SatisfiesWojtkowskiCriteria) :
    ¬ B.IsStrictlyConvex := by
  intro hconv
  have hcases : B.numArcs = 1 ∨ 2 ≤ B.numArcs := by
    have hpos : 0 < B.numArcs := B.hnumArcs
    omega
  rcases hcases with h1 | h2
  · exact B.not_satisfiesWojtkowskiCriteria_of_numArcs_eq_one_of_isFocusingArc h1 hconv.1 hwojt
  · exact B.not_satisfiesWojtkowskiCriteria_of_two_le_numArcs_of_isStrictlyConvex h2 hconv hwojt

/-- Every strictly convex piecewise-$C^4$ planar billiard boundary fails Wojtkowski's
hyperbolicity criteria. -/
theorem not_satisfiesWojtkowskiCriteria_of_isStrictlyConvex
    (B : PiecewiseC4BilliardBoundary) (hconv : B.IsStrictlyConvex) :
    ¬ B.SatisfiesWojtkowskiCriteria :=
  fun hwojt ↦ B.not_isStrictlyConvex_of_satisfiesWojtkowskiCriteria hwojt hconv

/-- The unit circle boundary `Dynamics.circleBilliardBoundary` does not satisfy Wojtkowski's
hyperbolicity criteria. -/
theorem circleBilliardBoundary_not_satisfiesWojtkowskiCriteria :
    ¬ circleBilliardBoundary.SatisfiesWojtkowskiCriteria :=
  circleBilliardBoundary.not_satisfiesWojtkowskiCriteria_of_isStrictlyConvex
    circleBilliardBoundary_isStrictlyConvex

/-- The two-arc nephroid boundary `Dynamics.twoArcWojtkowskiBoundary` is not strictly convex. -/
theorem twoArcWojtkowskiBoundary_not_isStrictlyConvex :
    ¬ twoArcWojtkowskiBoundary.IsStrictlyConvex :=
  twoArcWojtkowskiBoundary.not_isStrictlyConvex_of_satisfiesWojtkowskiCriteria
    twoArcWojtkowskiBoundary_satisfiesWojtkowskiCriteria

end PiecewiseC4BilliardBoundary

end Dynamics
