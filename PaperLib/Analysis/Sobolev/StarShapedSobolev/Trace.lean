/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

/-!
# Star-Shaped Support Geometry and the Rellich--Payne Boundary $L^2$ Trace Inequality

This module develops star-shaped support domain geometry for `MeasureTheory.GaussGreenBundle`
on $\mathbb{R}^n$, together with the Rellich--Payne radial divergence identity and boundary
$L^2(\partial\Omega)$ trace inequality for $C^1$ functions on bounded star-shaped domains. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.StarShapedSobolev.boundarySupportMin`,
  `PaperLib.StarShapedSobolev.domainRadiusMax`: boundary radial support infimum
  $\rho_0 = \inf_{x \in \partial\Omega} \langle x - x_0, \nu(x)\rangle$ and closure radius
  supremum $d = \sup_{x \in \overline{\Omega}} \|x - x_0\|$.
* `PaperLib.StarShapedSobolev.starShapedM1`, `PaperLib.StarShapedSobolev.starShapedM2`:
  two-dimensional geometric trace constants $m_1 = \frac{3}{2\rho_0}$ and
  $m_2 = 1 + \frac{d}{\rho_0}$.
* `PaperLib.StarShapedSobolev.IsStarShapedSupport`: bounded open `MeasureTheory.GaussGreenBundle`
  domain predicate with interior star center $x_0$, uniform positive boundary support
  $\rho_0 \le \langle x - x_0, \nu(x)\rangle$, and closure radius bound $\|x - x_0\| \le d$.

## Main results

* `PaperLib.StarShapedSobolev.boundarySupportMin_ball`,
  `PaperLib.StarShapedSobolev.domainRadiusMax_ball`,
  `PaperLib.StarShapedSobolev.isStarShapedSupport_ball`,
  `PaperLib.StarShapedSobolev.isStarShapedSupport_unitBall`: positive Euclidean ball and
  unit-ball witnesses.
* `PaperLib.StarShapedSobolev.not_isStarShapedSupport_unitBallReversedNormal`,
  `PaperLib.StarShapedSobolev.not_isStarShapedSupport_origin_outside`,
  `PaperLib.StarShapedSobolev.not_isStarShapedSupport_nonpos_rho0`: negative sharpness witnesses
  for reversed normals, exterior centers, and nonpositive support constants.
* `PaperLib.StarShapedSobolev.fderivDivergence_sub_const`,
  `PaperLib.StarShapedSobolev.fderivDivergence_sq_smul_sub`: Rellich--Payne radial divergence
  identities.
* `PaperLib.StarShapedSobolev.integral_boundary_sq_le_of_isStarShapedSupport`,
  `PaperLib.StarShapedSobolev.integral_boundary_sq_le_m1_m2_abs`,
  `PaperLib.StarShapedSobolev.integral_boundary_sq_le_m1_m2`: $n$-dimensional and
  two-dimensional Rellich--Payne boundary $L^2(\partial\Omega)$ trace inequalities.

## References

* V. Maz'ya, *Sobolev Spaces*, 2nd ed., Springer, 2011, doi:10.1007/978-3-642-15564-2.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, doi:10.1007/978-0-387-70914-7.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011,
  doi:10.1137/1.9781611972030.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, doi:10.1007/978-3-642-61798-0.
* S. Hofmann and S. Kim, *The Green function estimates for strongly elliptic systems of second
  order*, manuscripta mathematica **124** (2007), no. 2, 139–172,
  doi:10.1007/s00229-007-0107-1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace PaperLib.StarShapedSobolev

open TauCeti.PDE

/-! ### Geometric Support Constants and Star-Shaped Domain Predicate -/

section BoundarySupportMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infimum $\inf_{x \in \partial\Omega} \langle x - x_0, \nu(x)\rangle$ of the radial support
function along the topological frontier $\partial\Omega$ with respect to center $x_0$ and normal
field $\nu$. -/
def boundarySupportMin (Ω : Set E) (x₀ : E) (ν : E → E) : ℝ :=
  sInf ((fun x ↦ ⟪x - x₀, ν x⟫_ℝ) '' frontier Ω)

/-- Definitional unfolding of `boundarySupportMin`. -/
theorem boundarySupportMin_def (Ω : Set E) (x₀ : E) (ν : E → E) :
    boundarySupportMin Ω x₀ ν = sInf ((fun x ↦ ⟪x - x₀, ν x⟫_ℝ) '' frontier Ω) := by rfl

/-- Pointwise evaluation formula for `boundarySupportMin`. -/
@[grind =] theorem boundarySupportMin_apply (Ω : Set E) (x₀ : E) (ν : E → E) :
    boundarySupportMin Ω x₀ ν = sInf ((fun x ↦ ⟪x - x₀, ν x⟫_ℝ) '' frontier Ω) := by rfl

/-- When the boundary radial support image is bounded below, `boundarySupportMin Ω x₀ ν`
minorizes $\langle x - x_0, \nu(x)\rangle$ at every frontier point $x \in \partial\Omega$. -/
theorem boundarySupportMin_le {Ω : Set E} {x₀ : E} {ν : E → E}
    (hbdd : BddBelow ((fun y ↦ ⟪y - x₀, ν y⟫_ℝ) '' frontier Ω))
    {x : E} (hx : x ∈ frontier Ω) :
    boundarySupportMin Ω x₀ ν ≤ ⟪x - x₀, ν x⟫_ℝ :=
  csInf_le hbdd (mem_image_of_mem _ hx)

/-- If $\partial\Omega$ is nonempty and $c \le \langle x - x_0, \nu(x)\rangle$ on all of
$\partial\Omega$, then $c \le \mathrm{boundarySupportMin}\,\Omega\,x_0\,\nu$. -/
theorem le_boundarySupportMin_of_forall {Ω : Set E} {x₀ : E} {ν : E → E}
    (hne : (frontier Ω).Nonempty) {c : ℝ}
    (hc : ∀ x ∈ frontier Ω, c ≤ ⟪x - x₀, ν x⟫_ℝ) :
    c ≤ boundarySupportMin Ω x₀ ν :=
  le_csInf (hne.image _) (forall_mem_image.mpr hc)

end BoundarySupportMin

section DomainRadiusMax

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Supremum $\sup_{x \in \overline{\Omega}} \|x - x_0\|$ of the Euclidean distance to $x_0$
over the closure $\overline{\Omega}$. -/
def domainRadiusMax (Ω : Set E) (x₀ : E) : ℝ :=
  sSup ((fun x ↦ ‖x - x₀‖) '' closure Ω)

/-- Definitional unfolding of `domainRadiusMax`. -/
theorem domainRadiusMax_def (Ω : Set E) (x₀ : E) :
    domainRadiusMax Ω x₀ = sSup ((fun x ↦ ‖x - x₀‖) '' closure Ω) := by rfl

/-- Pointwise evaluation formula for `domainRadiusMax`. -/
@[grind =] theorem domainRadiusMax_apply (Ω : Set E) (x₀ : E) :
    domainRadiusMax Ω x₀ = sSup ((fun x ↦ ‖x - x₀‖) '' closure Ω) := by rfl

/-- When the radial distance image on $\overline{\Omega}$ is bounded above, `domainRadiusMax`
majorizes $\|x - x_0\|$ at every point $x \in \overline{\Omega}$. -/
theorem le_domainRadiusMax {Ω : Set E} {x₀ : E}
    (hbdd : BddAbove ((fun y ↦ ‖y - x₀‖) '' closure Ω))
    {x : E} (hx : x ∈ closure Ω) :
    ‖x - x₀‖ ≤ domainRadiusMax Ω x₀ :=
  le_csSup hbdd (mem_image_of_mem _ hx)

/-- If $\overline{\Omega}$ is nonempty and $\|x - x_0\| \le d$ for all $x \in \overline{\Omega}$,
then `domainRadiusMax Ω x₀ ≤ d`. -/
theorem domainRadiusMax_le_of_forall {Ω : Set E} {x₀ : E} (hne : (closure Ω).Nonempty)
    {d : ℝ} (hd : ∀ x ∈ closure Ω, ‖x - x₀‖ ≤ d) :
    domainRadiusMax Ω x₀ ≤ d :=
  csSup_le (hne.image _) (forall_mem_image.mpr hd)

/-- `domainRadiusMax Ω x₀` is always nonnegative. -/
theorem domainRadiusMax_nonneg (Ω : Set E) (x₀ : E) : 0 ≤ domainRadiusMax Ω x₀ :=
  Real.sSup_nonneg (forall_mem_image.mpr fun x _ ↦ norm_nonneg (x - x₀))

end DomainRadiusMax

section StarShapedConstants

/-- Geometric trace constant $m_1 = \frac{3}{2\rho_0}$ associated with support constant
$\rho_0 > 0$. -/
def starShapedM1 (ρ₀ : ℝ) : ℝ :=
  3 / (2 * ρ₀)

/-- Definitional unfolding of `starShapedM1`. -/
theorem starShapedM1_def (ρ₀ : ℝ) : starShapedM1 ρ₀ = 3 / (2 * ρ₀) := by rfl

/-- Evaluation formula for `starShapedM1`. -/
@[grind =] theorem starShapedM1_apply (ρ₀ : ℝ) : starShapedM1 ρ₀ = 3 / (2 * ρ₀) := by rfl

/-- `starShapedM1 ρ₀` is strictly positive whenever `0 < ρ₀`. -/
theorem starShapedM1_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : 0 < starShapedM1 ρ₀ := by
  rw [starShapedM1_apply]; positivity

/-- Geometric trace constant $m_2 = 1 + \frac{d}{\rho_0}$ associated with support constant
$\rho_0 > 0$ and closure radius bound $d \ge 0$. -/
def starShapedM2 (ρ₀ d : ℝ) : ℝ :=
  1 + d / ρ₀

/-- Definitional unfolding of `starShapedM2`. -/
theorem starShapedM2_def (ρ₀ d : ℝ) : starShapedM2 ρ₀ d = 1 + d / ρ₀ := by rfl

/-- Evaluation formula for `starShapedM2`. -/
@[grind =] theorem starShapedM2_apply (ρ₀ d : ℝ) : starShapedM2 ρ₀ d = 1 + d / ρ₀ := by rfl

/-- `1 ≤ starShapedM2 ρ₀ d` whenever `0 < ρ₀` and `0 ≤ d`. -/
theorem one_le_starShapedM2 {ρ₀ d : ℝ} (hρ₀ : 0 < ρ₀) (hd : 0 ≤ d) :
    1 ≤ starShapedM2 ρ₀ d := by
  rw [starShapedM2_apply]; linarith [div_nonneg hd hρ₀.le]

/-- `1 < starShapedM2 ρ₀ d` whenever `0 < ρ₀` and `0 < d`. -/
theorem one_lt_starShapedM2 {ρ₀ d : ℝ} (hρ₀ : 0 < ρ₀) (hd : 0 < d) :
    1 < starShapedM2 ρ₀ d := by
  rw [starShapedM2_apply]; linarith [div_pos hd hρ₀]

/-- `starShapedM2 ρ₀ d` is strictly positive whenever `0 < ρ₀` and `0 ≤ d`. -/
theorem starShapedM2_pos {ρ₀ d : ℝ} (hρ₀ : 0 < ρ₀) (hd : 0 ≤ d) :
    0 < starShapedM2 ρ₀ d :=
  zero_lt_one.trans_le (one_le_starShapedM2 hρ₀ hd)

end StarShapedConstants

section StarShapedSupportPredicate

variable {n : ℕ}

/-- Predicate asserting that a `GaussGreenBundle n` domain $D$ is an open bounded Gauss--Green
domain star-shaped with uniform support $\rho_0 > 0$ about interior center $x_0$ and closure
radius bound $d$:
$\rho_0 \le \langle x - x_0, \nu(x)\rangle$ on $\partial\Omega$ and $\|x - x_0\| \le d$ on
$\overline{\Omega}$. -/
def IsStarShapedSupport (D : GaussGreenBundle n) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ₀ d : ℝ) : Prop :=
  IsGaussGreenBoundaryDomain D.interiorSet D ∧ IsOpen D.interiorSet ∧ x₀ ∈ D.interiorSet ∧
    0 < ρ₀ ∧ (∀ x ∈ D.boundarySet, ρ₀ ≤ ⟪x - x₀, D.outwardNormal x⟫_ℝ) ∧
    (∀ x ∈ closure D.interiorSet, ‖x - x₀‖ ≤ d)

/-- Definitional unfolding of `IsStarShapedSupport`. -/
theorem isStarShapedSupport_def (D : GaussGreenBundle n) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ₀ d : ℝ) :
    IsStarShapedSupport D x₀ ρ₀ d =
      (IsGaussGreenBoundaryDomain D.interiorSet D ∧ IsOpen D.interiorSet ∧ x₀ ∈ D.interiorSet ∧
        0 < ρ₀ ∧ (∀ x ∈ D.boundarySet, ρ₀ ≤ ⟪x - x₀, D.outwardNormal x⟫_ℝ) ∧
        (∀ x ∈ closure D.interiorSet, ‖x - x₀‖ ≤ d)) := by rfl

/-- Characterization of `IsStarShapedSupport D x₀ ρ₀ d`. -/
@[grind =] theorem isStarShapedSupport_iff {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} :
    IsStarShapedSupport D x₀ ρ₀ d ↔
      IsGaussGreenBoundaryDomain D.interiorSet D ∧ IsOpen D.interiorSet ∧ x₀ ∈ D.interiorSet ∧
        0 < ρ₀ ∧ (∀ x ∈ D.boundarySet, ρ₀ ≤ ⟪x - x₀, D.outwardNormal x⟫_ℝ) ∧
        (∀ x ∈ closure D.interiorSet, ‖x - x₀‖ ≤ d) := by rfl

/-- A star-shaped support domain satisfies `IsGaussGreenBoundaryDomain`. -/
theorem IsStarShapedSupport.isGaussGreen {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    IsGaussGreenBoundaryDomain D.interiorSet D := hD.1

/-- The interior set of a star-shaped support domain is open in $\mathbb{R}^n$. -/
theorem IsStarShapedSupport.isOpen {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    IsOpen D.interiorSet := hD.2.1

/-- The star center $x_0$ belongs to the interior set of $D$. -/
theorem IsStarShapedSupport.origin_mem {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    x₀ ∈ D.interiorSet := hD.2.2.1

/-- The boundary radial support lower bound $\rho_0$ is strictly positive. -/
theorem IsStarShapedSupport.rho0_pos {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    0 < ρ₀ := hD.2.2.2.1

/-- On $D.\mathrm{boundarySet}$, $\rho_0 \le \langle x - x_0, \nu(x)\rangle$. -/
theorem IsStarShapedSupport.le_inner_outwardNormal {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    ∀ x ∈ D.boundarySet, ρ₀ ≤ ⟪x - x₀, D.outwardNormal x⟫_ℝ := hD.2.2.2.2.1

/-- On $\overline{D.\mathrm{interiorSet}}$, $\|x - x_0\| \le d$. -/
theorem IsStarShapedSupport.norm_sub_le {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    ∀ x ∈ closure D.interiorSet, ‖x - x₀‖ ≤ d := hD.2.2.2.2.2

/-- The boundary set of a star-shaped support domain equals the topological frontier. -/
theorem IsStarShapedSupport.boundarySet_eq {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    D.boundarySet = frontier D.interiorSet :=
  (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.1

/-- The interior measure of a star-shaped support domain equals Lebesgue volume. -/
theorem IsStarShapedSupport.interiorMeasure_eq {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    D.interiorMeasure = volume :=
  (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.1

/-- The outward normal of a star-shaped support domain has unit Euclidean norm on
$D.\mathrm{boundarySet}$. -/
theorem IsStarShapedSupport.norm_outwardNormal_eq_one {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    ∀ x ∈ D.boundarySet, ‖D.outwardNormal x‖ = 1 := by
  intro x hx; rw [hD.boundarySet_eq] at hx
  exact (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.1 x hx

/-- A star-shaped support domain is bounded in $\mathbb{R}^n$. -/
theorem IsStarShapedSupport.isBounded {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    Bornology.IsBounded D.interiorSet :=
  isBounded_closedBall.subset fun x hx ↦ by
    simpa [mem_closedBall, dist_eq_norm] using hD.norm_sub_le x (subset_closure hx)

/-- The closure radius bound $d$ of a star-shaped support domain is nonnegative. -/
theorem IsStarShapedSupport.diamBound_nonneg {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    0 ≤ d := by
  simpa using hD.norm_sub_le x₀ (subset_closure hD.origin_mem)

/-- Whenever the boundary set is nonempty, $\rho_0 \le d$. -/
theorem IsStarShapedSupport.rho0_le_diamBound {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    (hne : D.boundarySet.Nonempty) : ρ₀ ≤ d := by
  obtain ⟨x, hx⟩ := hne
  have hx_cl : x ∈ closure D.interiorSet := frontier_subset_closure (hD.boundarySet_eq ▸ hx)
  calc ρ₀ ≤ ⟪x - x₀, D.outwardNormal x⟫_ℝ := hD.le_inner_outwardNormal x hx
    _ ≤ ‖x - x₀‖ * ‖D.outwardNormal x‖ := real_inner_le_norm _ _
    _ = ‖x - x₀‖ := by rw [hD.norm_outwardNormal_eq_one x hx, mul_one]
    _ ≤ d := hD.norm_sub_le x hx_cl

/-- Whenever the boundary set is nonempty, $\rho_0 \le \mathrm{boundarySupportMin}$. -/
theorem IsStarShapedSupport.le_boundarySupportMin {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    (hne : D.boundarySet.Nonempty) :
    ρ₀ ≤ boundarySupportMin D.interiorSet x₀ D.outwardNormal :=
  le_boundarySupportMin_of_forall (hD.boundarySet_eq ▸ hne) fun x hx ↦
    hD.le_inner_outwardNormal x (hD.boundarySet_eq.symm ▸ hx)

/-- The closure radius supremum is bounded above by $d$. -/
theorem IsStarShapedSupport.domainRadiusMax_le {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d) :
    domainRadiusMax D.interiorSet x₀ ≤ d :=
  domainRadiusMax_le_of_forall ⟨x₀, subset_closure hD.origin_mem⟩ hD.norm_sub_le

/-- Every function continuous on $\overline{D.\mathrm{interiorSet}}$ is integrable on
$D.\mathrm{interiorSet}$ with respect to Lebesgue `volume`. -/
theorem IsStarShapedSupport.integrableOn_interior_of_continuousOn {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (closure D.interiorSet)) :
    IntegrableOn φ D.interiorSet volume :=
  (hφ.integrableOn_compact hD.isBounded.isCompact_closure).mono_set subset_closure

/-- Every function continuous on $\overline{D.\mathrm{interiorSet}}$ is integrable on
$D.\mathrm{boundarySet}$ with respect to the finite measure $D.\mathrm{boundaryMeasure}$. -/
theorem IsStarShapedSupport.integrableOn_boundary_of_continuousOn {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (closure D.interiorSet)) :
    IntegrableOn φ D.boundarySet D.boundaryMeasure := by
  have hfin : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.1
  have hmeas_bd : MeasurableSet D.boundarySet := by
    rw [hD.boundarySet_eq]; exact isClosed_frontier.measurableSet
  have hbd_sub : D.boundarySet ⊆ closure D.interiorSet := by
    rw [hD.boundarySet_eq]; exact frontier_subset_closure
  obtain ⟨C, hC⟩ := hD.isBounded.isCompact_closure.exists_bound_of_continuousOn hφ
  refine Integrable.mono' (integrable_const C)
    ((hφ.mono hbd_sub).aestronglyMeasurable hmeas_bd) ?_
  filter_upwards [ae_restrict_mem hmeas_bd] with x hx
  exact hC x (hbd_sub hx)

end StarShapedSupportPredicate

/-! ### Positive and Negative Euclidean Ball Witnesses -/

section Witnesses

private lemma inner_ball_outwardNormal {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (hx : x ∈ frontier (ball x₀ R)) :
    ⟪x - x₀, (ballGaussGreenBundle x₀ R).outwardNormal x⟫_ℝ = R := by
  rw [frontier_ball x₀ hR.ne', mem_sphere_iff_norm] at hx
  rw [ballGaussGreenBundle_outwardNormal, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx]
  field_simp

/-- On every ball $B(x_0, R) \subset \mathbb{R}^n$ ($n > 0$, $R > 0$) with radial unit normal,
`boundarySupportMin` equals $R$. -/
theorem boundarySupportMin_ball {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    boundarySupportMin (ball x₀ R) x₀ (ballGaussGreenBundle x₀ R).outwardNormal = R := by
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  let x₁ : EuclideanSpace ℝ (Fin n) := x₀ + R • u
  have hx₁ : x₁ ∈ frontier (ball x₀ R) := by
    rw [frontier_ball x₀ hR.ne', mem_sphere_iff_norm]
    simp [x₁, norm_smul, hu, Real.norm_of_nonneg hR.le]
  have himg :
      (fun x ↦ ⟪x - x₀, (ballGaussGreenBundle x₀ R).outwardNormal x⟫_ℝ) '' frontier (ball x₀ R) =
        {R} := by
    ext r
    simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨x₁, hx₁, (inner_ball_outwardNormal hR hx₁).trans hr.symm⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact inner_ball_outwardNormal hR hx
  rw [boundarySupportMin_apply, himg, csInf_singleton]

/-- On every ball $B(x_0, R) \subset \mathbb{R}^n$ ($n > 0$, $R > 0$), `domainRadiusMax` equals
$R$. -/
theorem domainRadiusMax_ball {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    domainRadiusMax (ball x₀ R) x₀ = R := by
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  let x₁ : EuclideanSpace ℝ (Fin n) := x₀ + R • u
  have hx₁ : x₁ ∈ closedBall x₀ R := by
    rw [mem_closedBall, dist_eq_norm]
    simp [x₁, norm_smul, hu, Real.norm_of_nonneg hR.le]
  have hgreat : IsGreatest ((fun x ↦ ‖x - x₀‖) '' closedBall x₀ R) R := by
    refine ⟨⟨x₁, hx₁, ?_⟩, ?_⟩
    · simp [x₁, norm_smul, hu, Real.norm_of_nonneg hR.le]
    · rintro y ⟨x, hx, rfl⟩
      simpa [mem_closedBall, dist_eq_norm] using hx
  rw [domainRadiusMax_apply, closure_ball x₀ hR.ne']
  exact hgreat.csSup_eq

/-- Positive witness: every open ball $B(x_0, R) \subset \mathbb{R}^n$ ($n \ge 2$, $R > 0$)
satisfies `IsStarShapedSupport (ballGaussGreenBundle x₀ R) x₀ R R`. -/
theorem isStarShapedSupport_ball {n : ℕ} (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    IsStarShapedSupport (ballGaussGreenBundle x₀ R) x₀ R R := by
  refine isStarShapedSupport_iff.mpr ⟨?_, ?_, ?_, hR, ?_, ?_⟩
  · rw [ballGaussGreenBundle_interiorSet]
    exact isGaussGreenBoundaryDomain_ball hn x₀ hR
  · rw [ballGaussGreenBundle_interiorSet]; exact isOpen_ball
  · rw [ballGaussGreenBundle_interiorSet]; exact mem_ball_self hR
  · intro x hx
    rw [ballGaussGreenBundle_boundarySet] at hx
    exact (inner_ball_outwardNormal hR hx).ge
  · intro x hx
    rw [ballGaussGreenBundle_interiorSet, closure_ball x₀ hR.ne', mem_closedBall,
      dist_eq_norm] at hx
    exact hx

/-- Positive witness: in every dimension $n \ge 2$, the canonical unit ball
`unitBallNeumannDomain n` satisfies `IsStarShapedSupport (unitBallNeumannDomain n) 0 1 1`. -/
theorem isStarShapedSupport_unitBall {n : ℕ} (hn : 2 ≤ n) :
    IsStarShapedSupport (unitBallNeumannDomain n) 0 1 1 := by
  rw [unitBallNeumannDomain_def]
  exact isStarShapedSupport_ball hn 0 zero_lt_one

/-- Negative witness: for every positive dimension $n > 0$, reversing the outward normal on the
unit ball (`unitBallReversedNormalDomain n`) violates `IsStarShapedSupport` for every center $x_0$
and every $(\rho_0, d)$. -/
theorem not_isStarShapedSupport_unitBallReversedNormal {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ₀ d : ℝ) :
    ¬ IsStarShapedSupport (unitBallReversedNormalDomain n) x₀ ρ₀ d := by
  intro h
  have hx₀ : ‖x₀‖ < 1 := by
    have hm := h.origin_mem
    rwa [unitBallReversedNormalDomain_interiorSet, mem_ball, dist_zero_right] at hm
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu_norm : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hu_bd : u ∈ (unitBallReversedNormalDomain n).boundarySet := by
    rw [unitBallReversedNormalDomain_boundarySet, mem_sphere, dist_zero_right]
    exact hu_norm
  have hsupp := h.le_inner_outwardNormal u hu_bd
  rw [unitBallReversedNormalDomain_outwardNormal] at hsupp
  dsimp only at hsupp
  rw [hu_norm, inv_one, one_smul, inner_neg_right, inner_sub_left,
    real_inner_self_eq_norm_sq, hu_norm, one_pow] at hsupp
  have hcs : ⟪x₀, u⟫_ℝ ≤ ‖x₀‖ := by
    simpa [hu_norm] using real_inner_le_norm x₀ u
  linarith [h.rho0_pos]

/-- Negative witness: placing the star center $x_0$ outside $B(0, 1)$ violates
`IsStarShapedSupport (unitBallNeumannDomain n) x₀ ρ₀ d`. -/
theorem not_isStarShapedSupport_origin_outside {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (ρ₀ d : ℝ) :
    ¬ IsStarShapedSupport (unitBallNeumannDomain n) x₀ ρ₀ d :=
  fun h ↦ hx₀ (by simpa [unitBallNeumannDomain_interiorSet] using h.origin_mem)

/-- Negative witness: any nonpositive radial support constant $\rho_0 \le 0$ violates
`IsStarShapedSupport`. -/
theorem not_isStarShapedSupport_nonpos_rho0 {n : ℕ} (D : GaussGreenBundle n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≤ 0) (d : ℝ) :
    ¬ IsStarShapedSupport D x₀ ρ₀ d :=
  fun h ↦ hρ₀.not_gt h.rho0_pos

end Witnesses

/-! ### Rellich--Payne Radial Divergence Identity and Boundary $L^2$ Trace Inequality -/

section RellichPayneTrace

variable {n : ℕ}

/-- Coordinate divergence of the shifted position field $y \mapsto y - x_0$ on $\mathbb{R}^n$
equals the dimension $n$. -/
theorem fderivDivergence_sub_const (x₀ x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ y - x₀) x = (n : ℝ) := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j - x₀ j) x (EuclideanSpace.single j 1) =
        1 := by
    intro j
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j - x₀ j) pj x :=
      pj.hasFDerivAt.sub_const (x₀ j)
    rw [hfd.fderiv]; simp [pj]
  simp [hterm]

/-- Rellich--Payne pointwise divergence identity: for any $V \in C^1(\mathbb{R}^n)$,
$\mathrm{div}\big(V^2 (y - x_0)\big)(x) = n V(x)^2 + 2 V(x) \langle \nabla V(x), x - x_0\rangle$.
-/
theorem fderivDivergence_sq_smul_sub {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ (V y ^ 2) • (y - x₀)) x =
      (n : ℝ) * V x ^ 2 + 2 * V x * ⟪gradient V x, x - x₀⟫_ℝ := by
  have hV2 : ContDiff ℝ 1 (fun y ↦ V y ^ 2) := hV.pow 2
  have hrad : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀) :=
    contDiff_id.sub contDiff_const
  rw [fderivDivergence_smul_eq hV2 hrad x, fderivDivergence_sub_const x₀ x]
  have hgrad_sq : gradient (fun y ↦ V y ^ 2) x = (2 * V x) • gradient V x := by
    have hVx : DifferentiableAt ℝ V x := hV.differentiable one_ne_zero x
    ext i
    rw [gradient_apply_eq_fderiv, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
    have hpow : HasFDerivAt (fun y ↦ V y ^ 2) ((2 * V x) • fderiv ℝ V x) x := by
      have hmul := hVx.hasFDerivAt.fun_mul hVx.hasFDerivAt
      convert hmul using 1
      · ext y; ring
      · ext v; simp; ring
    rw [hpow.fderiv]; simp [mul_assoc]
  rw [hgrad_sq, real_inner_smul_left]
  ring

/-- $n$-dimensional Rellich--Payne boundary $L^2$ trace inequality on a star-shaped support
domain $D$:
$$
\int_{\partial\Omega} V^2\,dS \le \frac{n}{\rho_0} \int_\Omega V^2\,dx
+ \frac{2d}{\rho_0} \int_\Omega |V|\,\|\nabla V\|\,dx.
$$ -/
theorem integral_boundary_sq_le_of_isStarShapedSupport {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V) :
    ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure ≤
      (n : ℝ) / ρ₀ * ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure +
        (2 * d / ρ₀) *
          ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure := by
  have hgg := isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (V y ^ 2) • (y - x₀)
  have hF : ContDiff ℝ 1 F := (hV.pow 2).smul (contDiff_id.sub contDiff_const)
  obtain ⟨hint_div, hint_flux, heq_div⟩ := hgg.2.2.2.2.2.2.2 F hF
  have hint_flux' : IntegrableOn (fun x ↦ ⟪F x, D.outwardNormal x⟫_ℝ)
      D.boundarySet D.boundaryMeasure := by
    rwa [hD.boundarySet_eq]
  have heq_div' : ∫ x in D.interiorSet, fderivDivergence F x =
      ∫ x in D.boundarySet, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    simpa only [← hD.boundarySet_eq] using heq_div
  have hgrad_cont : Continuous (gradient V) :=
    (contDiff_gradient (k := (0 : ℕ)) hV).continuous
  have hint_V2_bd : IntegrableOn (fun x ↦ V x ^ 2) D.boundarySet D.boundaryMeasure :=
    hD.integrableOn_boundary_of_continuousOn (hV.continuous.pow 2).continuousOn
  have hint_V2_int : IntegrableOn (fun x ↦ V x ^ 2) D.interiorSet volume :=
    hD.integrableOn_interior_of_continuousOn (hV.continuous.pow 2).continuousOn
  have hint_gradV_int :
      IntegrableOn (fun x ↦ |V x| * ‖gradient V x‖) D.interiorSet volume :=
    hD.integrableOn_interior_of_continuousOn
      (hV.continuous.abs.mul hgrad_cont.norm).continuousOn
  have hbd_meas : MeasurableSet D.boundarySet := by
    rw [hD.boundarySet_eq]; exact isClosed_frontier.measurableSet
  have hint_meas : MeasurableSet D.interiorSet := hD.isOpen.measurableSet
  have hbd_lower :
      ρ₀ * ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure ≤
        ∫ x in D.boundarySet, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_V2_bd.const_mul ρ₀) hint_flux' hbd_meas fun x hx ↦ ?_
    dsimp only [F]
    rw [real_inner_smul_left, mul_comm ρ₀]
    exact mul_le_mul_of_nonneg_left (hD.le_inner_outwardNormal x hx) (sq_nonneg _)
  have hint_upper :
      ∫ x in D.interiorSet, fderivDivergence F x ≤
        ((n : ℝ) * ∫ x in D.interiorSet, V x ^ 2) +
          (2 * d) * ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ := by
    have hpt : ∀ x ∈ D.interiorSet,
        fderivDivergence F x ≤ (n : ℝ) * V x ^ 2 + (2 * d) * (|V x| * ‖gradient V x‖) := by
      intro x hx
      rw [fderivDivergence_sq_smul_sub hV x₀ x]
      have hcs : |⟪gradient V x, x - x₀⟫_ℝ| ≤ ‖gradient V x‖ * d :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hD.norm_sub_le x (subset_closure hx)) (norm_nonneg _))
      have hterm : 2 * V x * ⟪gradient V x, x - x₀⟫_ℝ ≤
          (2 * d) * (|V x| * ‖gradient V x‖) := by
        calc 2 * V x * ⟪gradient V x, x - x₀⟫_ℝ
          _ ≤ |2 * V x * ⟪gradient V x, x - x₀⟫_ℝ| := le_abs_self _
          _ = 2 * |V x| * |⟪gradient V x, x - x₀⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * |V x| * (‖gradient V x‖ * d) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (2 * d) * (|V x| * ‖gradient V x‖) := by ring
      linarith
    have h1 : IntegrableOn (fun x ↦ (n : ℝ) * V x ^ 2) D.interiorSet volume :=
      hint_V2_int.const_mul (n : ℝ)
    have h2 : IntegrableOn (fun x ↦ (2 * d) * (|V x| * ‖gradient V x‖)) D.interiorSet volume :=
      hint_gradV_int.const_mul (2 * d)
    calc ∫ x in D.interiorSet, fderivDivergence F x
      _ ≤ ∫ x in D.interiorSet, ((n : ℝ) * V x ^ 2 + (2 * d) * (|V x| * ‖gradient V x‖)) :=
          setIntegral_mono_on hint_div (h1.add h2) hint_meas hpt
      _ = (∫ x in D.interiorSet, (n : ℝ) * V x ^ 2) +
            ∫ x in D.interiorSet, (2 * d) * (|V x| * ‖gradient V x‖) :=
          integral_add h1 h2
      _ = ((n : ℝ) * ∫ x in D.interiorSet, V x ^ 2) +
            (2 * d) * ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ := by
          rw [integral_const_mul, integral_const_mul]
  have hcomb :
      ρ₀ * ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure ≤
        (n : ℝ) * ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure +
          (2 * d) * ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure := by
    rw [hD.interiorMeasure_eq]
    exact hbd_lower.trans (heq_div'.symm.trans_le hint_upper)
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hD.rho0_pos.le)
  have hρ₀_ne : ρ₀ ≠ 0 := hD.rho0_pos.ne'
  calc ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure
    _ = ρ₀⁻¹ * (ρ₀ * ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure) := by
        rw [← mul_assoc, inv_mul_cancel₀ hρ₀_ne, one_mul]
    _ ≤ ρ₀⁻¹ * ((n : ℝ) * ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure +
          (2 * d) * ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure) := hmul
    _ = (n : ℝ) / ρ₀ * ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure +
          (2 * d / ρ₀) * ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure := by
        ring

/-- Two-dimensional Rellich--Payne boundary $L^2$ trace inequality expressed via the geometric
constants `starShapedM1` and `starShapedM2` for any $V \in C^1(\mathbb{R}^2)$:
$$
\int_{\partial\Omega} V^2\,dS \le \frac{4 m_1}{3} \int_\Omega V^2\,dx
+ 2(m_2 - 1) \int_\Omega |V|\,\|\nabla V\|\,dx.
$$ -/
theorem integral_boundary_sq_le_m1_m2_abs {D : GaussGreenBundle 2}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure ≤
      (4 * starShapedM1 ρ₀ / 3) * ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure +
        (2 * (starShapedM2 ρ₀ d - 1)) *
          ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure := by
  have hbase := integral_boundary_sq_le_of_isStarShapedSupport hD hV
  have hρ₀_ne : ρ₀ ≠ 0 := hD.rho0_pos.ne'
  have hm1 : ((2 : ℕ) : ℝ) / ρ₀ = 4 * starShapedM1 ρ₀ / 3 := by
    rw [starShapedM1_apply]; push_cast; field_simp; ring
  have hm2 : 2 * d / ρ₀ = 2 * (starShapedM2 ρ₀ d - 1) := by
    rw [starShapedM2_apply]; field_simp; ring
  rwa [hm1, hm2] at hbase

/-- Two-dimensional Rellich--Payne boundary $L^2$ trace inequality for functions $V \in
C^1(\mathbb{R}^2)$ that are nonnegative on $D.\mathrm{interiorSet}$:
$$
\int_{\partial\Omega} V^2\,dS \le \frac{4 m_1}{3} \int_\Omega V^2\,dx
+ 2(m_2 - 1) \int_\Omega V\,\|\nabla V\|\,dx.
$$ -/
theorem integral_boundary_sq_le_m1_m2 {D : GaussGreenBundle 2}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_nonneg : ∀ x ∈ D.interiorSet, 0 ≤ V x) :
    ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure ≤
      (4 * starShapedM1 ρ₀ / 3) * ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure +
        (2 * (starShapedM2 ρ₀ d - 1)) *
          ∫ x in D.interiorSet, V x * ‖gradient V x‖ ∂D.interiorMeasure := by
  have hbase := integral_boundary_sq_le_m1_m2_abs hD hV
  have hcongr :
      ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure =
        ∫ x in D.interiorSet, V x * ‖gradient V x‖ ∂D.interiorMeasure := by
    rw [hD.interiorMeasure_eq]
    refine setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ ?_
    rw [abs_of_nonneg (hV_nonneg x hx)]
  rwa [hcongr] at hbase

end RellichPayneTrace

end PaperLib.StarShapedSobolev

end
