module

public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.Basic
public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.HurwitzBound
public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.IsoClass
public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.RiemannHurwitz
public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.Defs
public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.Equivariance
public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.ModuliCone
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Defs
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Divisor
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Residue

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The Belyi--Strebel Quadratic Differential and Dessin Pole--Zero Profile

Following Mulase and Penkava, every analytic Belyi map `β : X → OnePoint ℂ` pulls back a universal
rational quadratic differential `mulasePenkavaStrebel` on the Riemann sphere `OnePoint ℂ` whose
critical horizontal trajectory on `OnePoint ℂ` is the real unit interval `[0, 1]` of flat
arc-length `1 / 2` and whose sole double pole lies at `∞` with quadratic residue `-1 / (4 π²)`.
Pulling back `mulasePenkavaStrebel` along `P.β` yields an explicit meromorphic Belyi--Strebel
quadratic differential `P.strebelDifferential` on `P.X` whose point-by-point divisor orders and
double-pole quadratic residues read off the black-vertex, white-vertex, and face-perimeter
geometry of the dessin d'enfants of `P`:

1. **Universal Mulase--Penkava Strebel differential on `OnePoint ℂ`**:
   `mulasePenkavaStrebel = mulasePenkavaCoeff • sphereCoordinateDifferential.sq` has affine chart
   coefficient `1 / (4 π² z (1 - z))`, simple poles (`order = -1`) at `0` and `1`, order `0` and
   holomorphy on `ℂ \ {0, 1}`, and a Jenkins--Strebel ring pole (`order = -2`,
   `quadResidue = -1 / (4 π²)`, circumference `1`) at `∞`, so
   `div(mulasePenkavaStrebel) = -[0] - [1] - 2[∞]` of degree `-4`. Along `t ∈ (0, 1)`, its affine
   chart coefficient is real and strictly positive, with flat arc-length integral
   `∫ t in 0..1, 1 / (2 π √(t (1 - t))) = 1 / 2`.
2. **Belyi--Strebel pullback, ramification profile, and Gauss--Bonnet degree**:
   for any `P : AnalyticBelyiPair.{u}`, `P.strebelDifferential` is contravariantly functorial
   along Belyi morphisms and isomorphisms (`Hom.pullback_strebelDifferential`,
   `Iso.pullback_strebelDifferential`), everywhere meromorphic of finite order, and has exact
   pointwise orders `e_x - 2` over `0` and `1`, `-2` over `∞` with Jenkins--Strebel ring pole of
   circumference `e_x` (summing over `β⁻¹(∞)` to `deg P.β`), and `0` (with holomorphy) away from
   `{0, 1, ∞}`. Cleanliness `P.IsClean` holds iff `P.strebelDifferential.order x = 0` for all
   `x ∈ β⁻¹(1)` (with pole-free and critical-zero characterizations away from `∞`), and the global
   divisor degree satisfies `deg div(P.strebelDifferential) = 4 g(P) - 4`.
3. **Canonical Mulase--Penkava half-edge metric and concrete evaluations**:
   the canonical half-edge dessin weight `unitHalfDessinWeight = 1 / 2` on `BipartiteRibbonGraph`
   and unit edge weight `unitEdgeWeight = 1` on `RibbonGraph` match under Tutte subdivision and
   evaluate face perimeters to combinatorial face degrees. Concrete evaluations on `pow hn`,
   `chebyshev`, and `superelliptic` (`g = 1`) exhibit simple poles at degree-`1` leaves, vanishing
   order at clean degree-`2` white midpoints, double zeros at degree-`4` torus vertices, and
   Jenkins--Strebel ring poles over `∞`.

## Main declarations

* `TauCeti.RiemannSurface.mulasePenkavaCoeff`, `TauCeti.RiemannSurface.mulasePenkavaStrebel`,
  `TauCeti.RiemannSurface.divisor_mulasePenkavaStrebel`,
  `TauCeti.RiemannSurface.quadResidue_mulasePenkavaStrebel_infty`,
  `TauCeti.RiemannSurface.isStrebelRingPole_mulasePenkavaStrebel_infty`,
  `TauCeti.RiemannSurface.integral_mulasePenkava_arcLength`.
* `TauCeti.AnalyticBelyiPair.strebelDifferential`,
  `TauCeti.AnalyticBelyiPair.Hom.pullback_strebelDifferential`,
  `TauCeti.AnalyticBelyiPair.Iso.pullback_strebelDifferential`.
* `TauCeti.AnalyticBelyiPair.order_strebelDifferential_of_eq_zero`,
  `TauCeti.AnalyticBelyiPair.order_strebelDifferential_of_eq_one`,
  `TauCeti.AnalyticBelyiPair.isClean_iff_forall_order_strebelDifferential_eq_zero_of_eq_one`,
  `TauCeti.AnalyticBelyiPair.IsClean.forall_order_strebelDifferential_nonneg_iff`,
  `TauCeti.AnalyticBelyiPair.IsClean.forall_one_le_order_strebelDifferential_iff`,
  `TauCeti.AnalyticBelyiPair.order_strebelDifferential_of_eq_infty`,
  `TauCeti.AnalyticBelyiPair.quadResidue_strebelDifferential_of_eq_infty`,
  `TauCeti.AnalyticBelyiPair.isStrebelRingPole_strebelDifferential_of_eq_infty`,
  `TauCeti.AnalyticBelyiPair.sum_localMultiplicity_fiber_infty`,
  `TauCeti.AnalyticBelyiPair.holomorphicAt_strebelDifferential_of_notMem`,
  `TauCeti.AnalyticBelyiPair.degree_divisor_strebelDifferential`.
* `TauCeti.BipartiteRibbonGraph.unitHalfDessinWeight`,
  `PaperLib.RibbonGraph.unitEdgeWeight`,
  `PaperLib.RibbonGraph.subdivideWeight_unitEdgeWeight`.
* Concrete profile evaluations on `AnalyticBelyiPair.pow`, `AnalyticBelyiPair.chebyshev`, and
  `AnalyticBelyiPair.superelliptic`.
-/

@[expose] public noncomputable section

open Equiv Equiv.Perm Filter Function IsManifold MeasureTheory OnePoint Set Topology
open scoped Manifold

universe u v

namespace TauCeti

open PaperLib
/-! ### 1. Universal Mulase--Penkava Strebel differential on `OnePoint ℂ` -/

namespace RiemannSurface

open AlgebraicGeometry WeilDivisor

/-- Rational coefficient function `ρ_MP : OnePoint ℂ → ℂ` of the universal Mulase--Penkava
differential, equal to `0` at `∞` and `1 / (4 π² z (1 - z))` at finite points `z : ℂ`. -/
def mulasePenkavaCoeff : OnePoint ℂ → ℂ :=
  fun x ↦ OnePoint.rec 0 (fun z : ℂ ↦ 1 / (4 * (Real.pi : ℂ) ^ 2 * z * (1 - z))) x

/-- Definitional formula for `mulasePenkavaCoeff`. -/
theorem mulasePenkavaCoeff_def :
    mulasePenkavaCoeff =
      fun x ↦ OnePoint.rec 0 (fun z : ℂ ↦ 1 / (4 * (Real.pi : ℂ) ^ 2 * z * (1 - z))) x := rfl

/-- The Mulase--Penkava coefficient function vanishes at `∞ : OnePoint ℂ`. -/
@[simp, grind =]
theorem mulasePenkavaCoeff_infty : mulasePenkavaCoeff (∞ : OnePoint ℂ) = 0 := rfl

/-- At any finite point `z : ℂ`, `mulasePenkavaCoeff` evaluates to `1 / (4 π² z (1 - z))`. -/
@[simp, grind =]
theorem mulasePenkavaCoeff_coe (z : ℂ) :
    mulasePenkavaCoeff (z : OnePoint ℂ) = 1 / (4 * (Real.pi : ℂ) ^ 2 * z * (1 - z)) := rfl

/-- The **universal Mulase--Penkava Strebel quadratic differential**
`q_MP = ρ_MP • dz^{\otimes 2} = dz^{\otimes 2} / (4 π² z (1 - z))` on `OnePoint ℂ`. -/
def mulasePenkavaStrebel : QuadraticDifferential (OnePoint ℂ) :=
  mulasePenkavaCoeff • sphereCoordinateDifferential.sq

/-- Definitional formula for `mulasePenkavaStrebel`. -/
theorem mulasePenkavaStrebel_def :
    mulasePenkavaStrebel = mulasePenkavaCoeff • sphereCoordinateDifferential.sq := rfl

/-- In the affine coordinate chart on `OnePoint ℂ`, `mulasePenkavaStrebel` has local coefficient
`z ↦ 1 / (4 π² z (1 - z))`. -/
@[simp, grind =]
theorem coeff_mulasePenkavaStrebel_affineChart (z : ℂ) :
    mulasePenkavaStrebel.coeff affineChart z = 1 / (4 * (Real.pi : ℂ) ^ 2 * z * (1 - z)) := by
  rw [mulasePenkavaStrebel_def, QuadraticDifferential.coeff_smul, QuadraticDifferential.coeff_sq,
    coeff_sphereCoordinateDifferential_affineChart]
  simp

private theorem four_mul_pi_sq_ne_zero : (4 * (Real.pi : ℂ) ^ 2 : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

private theorem analyticAt_denom_mulasePenkava (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ 4 * (Real.pi : ℂ) ^ 2 * w * (1 - w)) z :=
  ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id))

private theorem meromorphicAt_coeff_mulasePenkava_affineChart (z : ℂ) :
    _root_.MeromorphicAt (mulasePenkavaStrebel.coeff affineChart) z := by
  have heq : mulasePenkavaStrebel.coeff affineChart =
      (fun _ : ℂ ↦ (1 : ℂ)) / (fun w : ℂ ↦ 4 * (Real.pi : ℂ) ^ 2 * w * (1 - w)) := by
    funext w; simp
  rw [heq]
  exact analyticAt_const.meromorphicAt.div (analyticAt_denom_mulasePenkava z).meromorphicAt

private theorem sub_zero_mul_coeff_mulasePenkavaStrebel_invChart_eventuallyEq :
    (fun w : ℂ ↦ (w - 0) * mulasePenkavaStrebel.coeff invChart w) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w : ℂ ↦ (w - 0) ^ (-1 : ℤ) • (1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1))) := by
  have he_aff : affineChart ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
    simpa only [OnePoint.chartAt_coe] using
      (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ))
  have he_inv : invChart ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
    simpa only [OnePoint.chartAt_infty] using
      (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ))
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  have hsymm : invChart.symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := OnePoint.invChart_symm_of_ne_zero hw0
  have hsrc_aff : invChart.symm w ∈ affineChart.source := by simp [hsymm]
  have hsrc_inv : invChart.symm w ∈ invChart.source := by simp [hsymm, hw0]
  have htr := mulasePenkavaStrebel.coeff_eq_coeff_mul_deriv_sq he_aff he_inv hsrc_aff hsrc_inv
  rw [invChart.right_inv (by simp)] at htr
  have haff : mulasePenkavaStrebel.coeff affineChart (affineChart (invChart.symm w)) =
      1 / (4 * (Real.pi : ℂ) ^ 2 * w⁻¹ * (1 - w⁻¹)) := by
    rw [hsymm, OnePoint.affineChart_coe, coeff_mulasePenkavaStrebel_affineChart]
  have hderiv : deriv (affineChart ∘ invChart.symm) w = -(w ^ 2)⁻¹ := by
    rw [OnePoint.affineChart_comp_invChart_symm, deriv_inv]
  rw [htr, haff, hderiv]
  simp only [sub_zero, zpow_neg_one, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hw1 : w = 1
  · subst hw1; simp
  · have hsub1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hsub_inv : 1 - w⁻¹ ≠ 0 := fun h ↦ hw1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    field_simp [hw0, hpi, hsub1, hsub_inv]

private theorem coeff_mulasePenkavaStrebel_invChart_eventuallyEq :
    mulasePenkavaStrebel.coeff invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w : ℂ ↦ (w - 0) ^ (-2 : ℤ) • (1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1))) := by
  filter_upwards [sub_zero_mul_coeff_mulasePenkavaStrebel_invChart_eventuallyEq,
    self_mem_nhdsWithin] with w hw hw0
  have hw_ne : w ≠ 0 := hw0
  simp only [sub_zero, zpow_neg_one, smul_eq_mul] at hw ⊢
  calc
    mulasePenkavaStrebel.coeff invChart w
      = w⁻¹ * (w * mulasePenkavaStrebel.coeff invChart w) := (inv_mul_cancel_left₀ hw_ne _).symm
    _ = w⁻¹ * (w⁻¹ * (1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1)))) := by rw [hw]
    _ = w ^ (-2 : ℤ) * (1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1))) := by
        rw [zpow_neg, zpow_two, mul_inv_rev]; ring

private theorem analyticAt_invChart_factor_zero :
    AnalyticAt ℂ (fun w : ℂ ↦ 1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1))) 0 :=
  analyticAt_const.div (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero four_mul_pi_sq_ne_zero (by norm_num))

/-- `mulasePenkavaStrebel` is meromorphic at every point of `OnePoint ℂ`. -/
theorem meromorphicAt_mulasePenkavaStrebel (x : OnePoint ℂ) :
    mulasePenkavaStrebel.MeromorphicAt x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
    have hsub : _root_.MeromorphicAt (fun w : ℂ ↦ w - 0) 0 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    refine ((hsub.zpow (-2)).mul analyticAt_invChart_factor_zero.meromorphicAt).congr ?_
    filter_upwards [coeff_mulasePenkavaStrebel_invChart_eventuallyEq] with w hw
    rw [hw]; rfl
  | coe z =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    exact meromorphicAt_coeff_mulasePenkava_affineChart z

/-- `mulasePenkavaStrebel` is holomorphic at every finite point `z ∈ ℂ \ {0, 1}`. -/
theorem holomorphicAt_mulasePenkavaStrebel_coe_of_ne {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    mulasePenkavaStrebel.HolomorphicAt (z : OnePoint ℂ) := by
  rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  have heq : mulasePenkavaStrebel.coeff affineChart =
      fun w : ℂ ↦ 1 / (4 * (Real.pi : ℂ) ^ 2 * w * (1 - w)) :=
    funext coeff_mulasePenkavaStrebel_affineChart
  rw [heq]
  exact analyticAt_const.div (analyticAt_denom_mulasePenkava z)
    (mul_ne_zero (mul_ne_zero four_mul_pi_sq_ne_zero hz0) (sub_ne_zero.mpr hz1.symm))

private theorem meromorphicOrderAt_eventuallyEq_zpow_smul {f g : ℂ → ℂ} {z₀ : ℂ} (k : ℤ)
    (hg_an : AnalyticAt ℂ g z₀) (hg_ne : g z₀ ≠ 0)
    (hev : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ k • g z) :
    _root_.meromorphicOrderAt f z₀ = (k : WithTop ℤ) := by
  have hsub : _root_.MeromorphicAt (fun z : ℂ ↦ z - z₀) z₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [_root_.meromorphicOrderAt_congr hev]
  change _root_.meromorphicOrderAt (((fun z ↦ z - z₀) ^ k) • g) z₀ = (k : WithTop ℤ)
  rw [_root_.meromorphicOrderAt_smul (hsub.zpow k) hg_an.meromorphicAt,
    _root_.meromorphicOrderAt_zpow hsub, meromorphicOrderAt_id_sub_const,
    hg_an.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hg_ne)]
  simp

/-- `mulasePenkavaStrebel` has a simple pole (`order = -1`) at `0 : OnePoint ℂ`. -/
@[simp, grind =]
theorem order_mulasePenkavaStrebel_zero :
    mulasePenkavaStrebel.order ((0 : ℂ) : OnePoint ℂ) = (-1 : ℤ) := by
  rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  refine meromorphicOrderAt_eventuallyEq_zpow_smul (-1)
    (g := fun z ↦ 1 / (4 * (Real.pi : ℂ) ^ 2 * (1 - z)))
    (analyticAt_const.div (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
      (mul_ne_zero four_mul_pi_sq_ne_zero (by norm_num)))
    (by simp only [sub_zero, mul_one]; exact one_div_ne_zero four_mul_pi_sq_ne_zero) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  rw [coeff_mulasePenkavaStrebel_affineChart]
  simp only [sub_zero, zpow_neg_one, smul_eq_mul]
  by_cases hz1 : z = 1
  · subst hz1; simp
  · have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    field_simp [hz0, four_mul_pi_sq_ne_zero, hsub]

/-- `mulasePenkavaStrebel` has a simple pole (`order = -1`) at `1 : OnePoint ℂ`. -/
@[simp, grind =]
theorem order_mulasePenkavaStrebel_one :
    mulasePenkavaStrebel.order ((1 : ℂ) : OnePoint ℂ) = (-1 : ℤ) := by
  rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  refine meromorphicOrderAt_eventuallyEq_zpow_smul (-1)
    (g := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2 * z)))
    ((analyticAt_const.div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero four_mul_pi_sq_ne_zero one_ne_zero)).neg)
    (by simp only [mul_one, neg_ne_zero]; exact one_div_ne_zero four_mul_pi_sq_ne_zero) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [coeff_mulasePenkavaStrebel_affineChart]
  simp only [zpow_neg_one, smul_eq_mul]
  by_cases hz0 : z = 0
  · subst hz0; simp
  · field_simp [hz0, hz1, h1z, four_mul_pi_sq_ne_zero]; ring

/-- At every finite point `z ∈ ℂ \ {0, 1}`, `mulasePenkavaStrebel` has order `0`. -/
theorem order_mulasePenkavaStrebel_coe_of_ne {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    mulasePenkavaStrebel.order (z : OnePoint ℂ) = 0 := by
  have han : AnalyticAt ℂ (mulasePenkavaStrebel.coeff (chartAt ℂ (z : OnePoint ℂ)))
      (chartAt ℂ (z : OnePoint ℂ) (z : OnePoint ℂ)) :=
    holomorphicAt_mulasePenkavaStrebel_coe_of_ne hz0 hz1
  have hne : mulasePenkavaStrebel.coeff (chartAt ℂ (z : OnePoint ℂ))
      (chartAt ℂ (z : OnePoint ℂ) (z : OnePoint ℂ)) ≠ 0 := by
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe, coeff_mulasePenkavaStrebel_affineChart]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero four_mul_pi_sq_ne_zero hz0)
      (sub_ne_zero.mpr hz1.symm))
  rw [QuadraticDifferential.order_def, han.meromorphicOrderAt_eq,
    analyticOrderAt_eq_zero.mpr (Or.inr hne)]
  rfl

/-- At `∞ : OnePoint ℂ`, `mulasePenkavaStrebel` has quadratic residue `-1 / (4 π²)`. -/
@[simp, grind =]
theorem quadResidue_mulasePenkavaStrebel_infty :
    mulasePenkavaStrebel.quadResidue (∞ : OnePoint ℂ) = -(1 / (4 * (Real.pi : ℂ) ^ 2)) := by
  rw [QuadraticDifferential.quadResidue_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
    Contour.residue_congr_nhdsNE sub_zero_mul_coeff_mulasePenkavaStrebel_invChart_eventuallyEq]
  have hres : Contour.residue
      (fun w : ℂ ↦ (w - 0) ^ (-1 : ℤ) • (1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1)))) 0 =
      (fun w : ℂ ↦ 1 / (4 * (Real.pi : ℂ) ^ 2 * (w - 1))) 0 := by
    simpa using Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) (by norm_num)
      analyticAt_invChart_factor_zero (EventuallyEq.refl _ _)
  rw [hres]
  ring

/-- `mulasePenkavaStrebel` has a double pole (`order = -2`) at `∞ : OnePoint ℂ`. -/
@[simp, grind =]
theorem order_mulasePenkavaStrebel_infty :
    mulasePenkavaStrebel.order (∞ : OnePoint ℂ) = (-2 : ℤ) := by
  rw [QuadraticDifferential.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
  exact meromorphicOrderAt_eventuallyEq_zpow_smul (-2) analyticAt_invChart_factor_zero
    (one_div_ne_zero (mul_ne_zero four_mul_pi_sq_ne_zero (by norm_num)))
    coeff_mulasePenkavaStrebel_invChart_eventuallyEq

/-- `mulasePenkavaStrebel` has finite order at every point of `OnePoint ℂ`. -/
theorem order_mulasePenkavaStrebel_ne_top (x : OnePoint ℂ) :
    mulasePenkavaStrebel.order x ≠ ⊤ := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz0 : z = 0
    · subst hz0; simp
    · by_cases hz1 : z = 1
      · subst hz1; simp
      · rw [order_mulasePenkavaStrebel_coe_of_ne hz0 hz1]; exact WithTop.zero_ne_top

/-- **Divisor of the Mulase--Penkava Strebel differential**:
`div(mulasePenkavaStrebel) = -[0] - [1] - 2[∞]`. -/
theorem divisor_mulasePenkavaStrebel :
    mulasePenkavaStrebel.divisor =
      - WeilDivisor.ofPoint ((0 : ℂ) : OnePoint ℂ) -
        WeilDivisor.ofPoint ((1 : ℂ) : OnePoint ℂ) -
        (2 : ℤ) • WeilDivisor.ofPoint (∞ : OnePoint ℂ) := by
  classical
  refine WeilDivisor.ext fun x ↦ ?_
  rw [QuadraticDifferential.coeff_divisor meromorphicAt_mulasePenkavaStrebel]
  induction x using OnePoint.rec with
  | infty =>
    simp
  | coe z =>
    by_cases hz0 : z = 0
    · subst hz0
      have h01 : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by simp
      simp [OnePoint.coe_ne_infty, coeff_ofPoint_of_ne h01]
    · by_cases hz1 : z = 1
      · subst hz1
        have h10 : ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by simp
        simp [OnePoint.coe_ne_infty, coeff_ofPoint_of_ne h10]
      · have hne0 : (z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hz0]
        have hne1 : (z : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by simp [hz1]
        simp [order_mulasePenkavaStrebel_coe_of_ne hz0 hz1, OnePoint.coe_ne_infty,
          coeff_ofPoint_of_ne hne0, coeff_ofPoint_of_ne hne1]

/-- The divisor of `mulasePenkavaStrebel` on `OnePoint ℂ` has degree `-4`. -/
@[simp, grind =]
theorem degree_divisor_mulasePenkavaStrebel :
    WeilDivisor.degree mulasePenkavaStrebel.divisor = -4 :=
  QuadraticDifferential.degree_divisor_sphere meromorphicAt_mulasePenkavaStrebel
    order_mulasePenkavaStrebel_ne_top

/-- The point `∞ : OnePoint ℂ` is a Jenkins--Strebel ring pole of circumference `1` for
`mulasePenkavaStrebel`. -/
theorem isStrebelRingPole_mulasePenkavaStrebel_infty :
    mulasePenkavaStrebel.IsStrebelRingPole (∞ : OnePoint ℂ) 1 := by
  rw [QuadraticDifferential.isStrebelRingPole_iff]
  refine ⟨zero_lt_one, meromorphicAt_mulasePenkavaStrebel ∞, order_mulasePenkavaStrebel_infty, ?_⟩
  rw [quadResidue_mulasePenkavaStrebel_infty]
  push_cast
  ring

/-- Along the real axis `t : ℝ`, the affine chart coefficient of `mulasePenkavaStrebel` is real
(`Im = 0`). -/
@[grind =]
theorem im_coeff_mulasePenkavaStrebel_affineChart_coe (t : ℝ) :
    (mulasePenkavaStrebel.coeff affineChart (t : ℂ)).im = 0 := by
  have hcast : mulasePenkavaStrebel.coeff affineChart (t : ℂ) =
      ((1 / (4 * Real.pi ^ 2 * t * (1 - t)) : ℝ) : ℂ) := by
    rw [coeff_mulasePenkavaStrebel_affineChart]; push_cast; rfl
  rw [hcast, Complex.ofReal_im]

/-- Along every interior point `t ∈ (0, 1)` of the real unit interval, the affine chart coefficient
of `mulasePenkavaStrebel` has strictly positive real part `1 / (4 π² t (1 - t)) > 0`. -/
theorem re_coeff_mulasePenkavaStrebel_affineChart_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (mulasePenkavaStrebel.coeff affineChart (t : ℂ)).re := by
  rcases ht with ⟨ht0, ht1⟩
  have hcast : mulasePenkavaStrebel.coeff affineChart (t : ℂ) =
      ((1 / (4 * Real.pi ^ 2 * t * (1 - t)) : ℝ) : ℂ) := by
    rw [coeff_mulasePenkavaStrebel_affineChart]; push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  have h1t : 0 < 1 - t := by linarith
  positivity

private theorem integrableOn_mulasePenkava_arcLength_left :
    IntegrableOn (fun t : ℝ ↦ 1 / (2 * Real.pi * Real.sqrt (t * (1 - t))))
      (Ioc (0 : ℝ) (1 / 2)) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) (1 / 2)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmaj : IntegrableOn (fun t : ℝ ↦ (Real.sqrt 2 / (2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)))
      (Ioc (0 : ℝ) (1 / 2)) volume := h1.const_mul _
  refine hmaj.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))) fun t ht ↦ ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Real.sqrt_pos.mpr (mul_pos ht.1 (by linarith [ht.2]))).ne'
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ⟨ht0, ht1⟩ ↦ ?_
    have hpos : 0 < 2 * Real.pi * Real.sqrt (t * (1 - t)) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos ht0 (by linarith)))
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr hpos.le)]
    have hsqrt_le : Real.sqrt (t / 2) ≤ Real.sqrt (t * (1 - t)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hdiv : 1 / (2 * Real.pi * Real.sqrt (t * (1 - t))) ≤
        1 / (2 * Real.pi * Real.sqrt (t / 2)) :=
      one_div_le_one_div_of_le (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
        (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
    have hrew : 1 / (2 * Real.pi * Real.sqrt (t / 2)) =
        (Real.sqrt 2 / (2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div ht0.le, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hsq2, hsqt, Real.pi_ne_zero]
    exact hdiv.trans_eq hrew

/-- The flat `√q_MP` arc-length density `t ↦ 1 / (2 π √(t (1 - t)))` is interval-integrable on
`[0, 1]`. -/
theorem intervalIntegrable_mulasePenkava_arcLength :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (2 * Real.pi * Real.sqrt (t * (1 - t))))
      volume 0 1 := by
  have hleft : IntervalIntegrable (fun t : ℝ ↦ 1 / (2 * Real.pi * Real.sqrt (t * (1 - t))))
      volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      integrableOn_mulasePenkava_arcLength_left
  have hright : IntervalIntegrable (fun t : ℝ ↦ 1 / (2 * Real.pi * Real.sqrt (t * (1 - t))))
      volume (1 / 2) 1 := by
    have hcomp := hleft.comp_sub_left 1
    simp only [sub_zero] at hcomp
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at hcomp
    exact hcomp.symm.congr fun t _ ↦ by
      have heq : (1 - t) * (1 - (1 - t)) = t * (1 - t) := by ring
      change 1 / (2 * Real.pi * Real.sqrt ((1 - t) * (1 - (1 - t)))) =
        1 / (2 * Real.pi * Real.sqrt (t * (1 - t)))
      rw [heq]
  exact hleft.trans hright

/-- **Flat `√q_MP` arc-length of the real segment `(0, 1)`**:
`∫ t in 0..1, 1 / (2 π √(t (1 - t))) = 1 / 2`. -/
theorem integral_mulasePenkava_arcLength :
    (∫ t in (0 : ℝ)..1, 1 / (2 * Real.pi * Real.sqrt (t * (1 - t)))) = (1 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ Real.arcsin (2 * t - 1) / (2 * Real.pi)
  have hcont : ContinuousOn F (Icc 0 1) :=
    (Real.continuous_arcsin.comp
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1)).continuousOn.div_const _
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (1 / (2 * Real.pi * Real.sqrt (t * (1 - t)))) t := by
    intro t ⟨ht0, ht1⟩
    have hinner : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have hd := (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp t hinner
    have hd' : HasDerivAt F ((1 / Real.sqrt (1 - (2 * t - 1) ^ 2) * 2) / (2 * Real.pi)) t := by
      simpa only [F, Function.comp_def] using hd.div_const (2 * Real.pi)
    have hsq : 1 - (2 * t - 1) ^ 2 = (2 : ℝ) ^ 2 * (t * (1 - t)) := by ring
    have h4 : Real.sqrt (1 - (2 * t - 1) ^ 2) = 2 * Real.sqrt (t * (1 - t)) := by
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hval : (1 / Real.sqrt (1 - (2 * t - 1) ^ 2) * 2) / (2 * Real.pi) =
        1 / (2 * Real.pi * Real.sqrt (t * (1 - t))) := by
      rw [h4]
      have hsqt : Real.sqrt (t * (1 - t)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos ht0 (by linarith))).ne'
      field_simp [hsqt, Real.pi_ne_zero]
    rwa [hval] at hd'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    intervalIntegrable_mulasePenkava_arcLength]
  simp only [F]
  norm_num [Real.arcsin_one, Real.arcsin_neg_one]
  field_simp [Real.pi_ne_zero]
  ring

end RiemannSurface

/-! ### 2. Belyi--Strebel pullback, ramification profile, and Gauss--Bonnet degree -/

namespace AnalyticBelyiPair

open AlgebraicGeometry RiemannSurface ThricePuncturedSphere WeilDivisor

/-- The **Belyi--Strebel quadratic differential** `q_P = β^* q_MP` on the Riemann surface `P.X` of
an analytic Belyi pair `P = (X, β)`. -/
def strebelDifferential (P : AnalyticBelyiPair.{u}) : QuadraticDifferential P.X :=
  mulasePenkavaStrebel.pullback P.β

/-- Definitional formula for `AnalyticBelyiPair.strebelDifferential`. -/
theorem strebelDifferential_def (P : AnalyticBelyiPair.{u}) :
    P.strebelDifferential = mulasePenkavaStrebel.pullback P.β := rfl

/-- Pulling back `Q.strebelDifferential` along a Belyi morphism `f : P.Hom Q` recovers
`P.strebelDifferential`. -/
@[simp, grind =]
theorem Hom.pullback_strebelDifferential {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}
    (f : P.Hom Q) : Q.strebelDifferential.pullback f = P.strebelDifferential := by
  rw [Q.strebelDifferential_def, P.strebelDifferential_def,
    ← mulasePenkavaStrebel.pullback_comp f.mdifferentiable Q.β.holomorphic, f.β_comp]

/-- Pulling back `Q.strebelDifferential` along a Belyi isomorphism `e : P.Iso Q` recovers
`P.strebelDifferential`. -/
@[simp, grind =]
theorem Iso.pullback_strebelDifferential {P Q : AnalyticBelyiPair.{u}} (e : P.Iso Q) :
    Q.strebelDifferential.pullback e = P.strebelDifferential :=
  by simpa only [Iso.coe_toHom] using e.toHom.pullback_strebelDifferential

section Profile

variable (P : AnalyticBelyiPair.{u})

/-- `P.strebelDifferential` is meromorphic at every point of `P.X`. -/
theorem meromorphicAt_strebelDifferential (x : P.X) : P.strebelDifferential.MeromorphicAt x :=
  (meromorphicAt_mulasePenkavaStrebel (P.β x)).pullback
    (Eventually.of_forall fun y ↦ P.β.holomorphic y)

/-- `P.strebelDifferential` has finite order at every point of `P.X`. -/
theorem order_strebelDifferential_ne_top (x : P.X) : P.strebelDifferential.order x ≠ ⊤ :=
  QuadraticDifferential.order_pullback_ne_top (meromorphicAt_mulasePenkavaStrebel (P.β x))
    (order_mulasePenkavaStrebel_ne_top (P.β x))
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x)

/-- **Black-vertex order formula**: at any point `x : P.X` over `0`, `P.strebelDifferential` has
order `localMultiplicity P.β x - 2`. -/
theorem order_strebelDifferential_of_eq_zero {x : P.X}
    (hx : P.β x = ((0 : ℂ) : OnePoint ℂ)) :
    P.strebelDifferential.order x = (((localMultiplicity P.β x : ℤ) - 2 : ℤ) : WithTop ℤ) := by
  rw [strebelDifferential_def, QuadraticDifferential.order_pullback_of_eq_int
    (meromorphicAt_mulasePenkavaStrebel (P.β x))
    (by rw [hx, order_mulasePenkavaStrebel_zero])
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x)]
  congr 1
  ring

/-- **White-vertex order formula**: at any point `x : P.X` over `1`, `P.strebelDifferential` has
order `localMultiplicity P.β x - 2`. -/
theorem order_strebelDifferential_of_eq_one {x : P.X}
    (hx : P.β x = ((1 : ℂ) : OnePoint ℂ)) :
    P.strebelDifferential.order x = (((localMultiplicity P.β x : ℤ) - 2 : ℤ) : WithTop ℤ) := by
  rw [strebelDifferential_def, QuadraticDifferential.order_pullback_of_eq_int
    (meromorphicAt_mulasePenkavaStrebel (P.β x))
    (by rw [hx, order_mulasePenkavaStrebel_one])
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x)]
  congr 1
  ring

/-- **Face-center pole order**: at every point `x : P.X` over `∞`, `P.strebelDifferential` has an
exact double pole (`order = -2`), independently of `localMultiplicity P.β x`. -/
theorem order_strebelDifferential_of_eq_infty {x : P.X}
    (hx : P.β x = (∞ : OnePoint ℂ)) :
    P.strebelDifferential.order x = (-2 : ℤ) := by
  rw [strebelDifferential_def, QuadraticDifferential.order_pullback_of_eq_int
    (meromorphicAt_mulasePenkavaStrebel (P.β x))
    (by rw [hx, order_mulasePenkavaStrebel_infty])
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x)]
  congr 1
  ring

/-- **Face-center quadratic residue**: at every point `x : P.X` over `∞` of local multiplicity
`e_x = localMultiplicity P.β x`, `P.strebelDifferential` has double-pole quadratic residue
`-(e_x / (2 π))²`. -/
theorem quadResidue_strebelDifferential_of_eq_infty {x : P.X}
    (hx : P.β x = (∞ : OnePoint ℂ)) :
    P.strebelDifferential.quadResidue x =
      -(((localMultiplicity P.β x : ℂ) / (2 * Real.pi)) ^ 2) := by
  rw [strebelDifferential_def, QuadraticDifferential.quadResidue_pullback
    (meromorphicAt_mulasePenkavaStrebel (P.β x))
    (by rw [hx, order_mulasePenkavaStrebel_infty]; rfl)
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x),
    hx, quadResidue_mulasePenkavaStrebel_infty]
  ring

/-- **Jenkins--Strebel ring poles over `∞`**: every point `x : P.X` over `∞` is a Jenkins--Strebel
ring pole of `P.strebelDifferential` of circumference `localMultiplicity P.β x`. -/
theorem isStrebelRingPole_strebelDifferential_of_eq_infty {x : P.X}
    (hx : P.β x = (∞ : OnePoint ℂ)) :
    P.strebelDifferential.IsStrebelRingPole x (localMultiplicity P.β x : ℝ) := by
  have hpole : mulasePenkavaStrebel.IsStrebelRingPole (P.β x) 1 := by
    rw [hx]; exact isStrebelRingPole_mulasePenkavaStrebel_infty
  rw [strebelDifferential_def]
  simpa only [mul_one] using hpole.pullback
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x)

/-- **Sum of face circumferences over `∞`**: summing the Jenkins--Strebel pole circumferences
`localMultiplicity P.β x` over the fiber `β⁻¹(∞)` yields `degree P.β`. -/
theorem sum_localMultiplicity_fiber_infty :
    ∑ x ∈ (P.β.finite_fiber (∞ : OnePoint ℂ)).toFinset, (localMultiplicity P.β x : ℝ) =
      (degree P.β : ℝ) := by
  exact_mod_cast (fiberMultiplicitySum_eq_sum (P.β.finite_fiber (∞ : OnePoint ℂ))).symm.trans
    (fiberMultiplicitySum_eq_degree P.β.holomorphic P.β.not_eventuallyConst (∞ : OnePoint ℂ))

/-- Away from `{0, 1, ∞}`, the Belyi map `P.β` is unramified (`localMultiplicity P.β x = 1`). -/
theorem localMultiplicity_eq_one_of_notMem {x : P.X}
    (hx : P.β x ∉ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} :
      Set (OnePoint ℂ))) :
    localMultiplicity P.β x = 1 :=
  (P.β.notMem_branchValues_iff (P.β x)).mp (fun hb ↦ hx (P.branchValues_subset hb)) x rfl

/-- Away from `{0, 1, ∞}`, `P.strebelDifferential` is holomorphic at `x`. -/
theorem holomorphicAt_strebelDifferential_of_notMem {x : P.X}
    (hx : P.β x ∉ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} :
      Set (OnePoint ℂ))) :
    P.strebelDifferential.HolomorphicAt x := by
  have hβ_hol : P.β x ≠ (∞ : OnePoint ℂ) ∧ P.β x ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      P.β x ≠ ((1 : ℂ) : OnePoint ℂ) := by
    refine ⟨fun h ↦ hx (by simp [h]), fun h ↦ hx (by simp [h]), fun h ↦ hx (by simp [h])⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (z : OnePoint ℂ) = P.β x :=
    OnePoint.ne_infty_iff_exists.mp hβ_hol.1
  have hz0 : z ≠ 0 := fun h0 ↦ hβ_hol.2.1 (by rw [← hz, h0])
  have hz1 : z ≠ 1 := fun h1 ↦ hβ_hol.2.2 (by rw [← hz, h1])
  have hq : AnalyticAt ℂ (mulasePenkavaStrebel.coeff (chartAt ℂ (P.β x)))
      (chartAt ℂ (P.β x) (P.β x)) := by
    rw [← hz]; exact holomorphicAt_mulasePenkavaStrebel_coe_of_ne hz0 hz1
  have hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P.β y :=
    Eventually.of_forall fun y ↦ P.β.holomorphic y
  have hg : AnalyticAt ℂ ((chartAt ℂ (P.β x) ∘ P.β) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    analyticAt_chartAt_comp_comp_chartAt_symm hf
  have hq' : AnalyticAt ℂ (mulasePenkavaStrebel.coeff (chartAt ℂ (P.β x)))
      (((chartAt ℂ (P.β x) ∘ P.β) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
    simpa only [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hq
  rw [strebelDifferential_def, QuadraticDifferential.holomorphicAt_def]
  exact ((hq'.comp hg).mul (hg.deriv.pow 2)).congr
    (mulasePenkavaStrebel.coeff_pullback_eventuallyEq hf).symm

/-- Away from `{0, 1, ∞}`, `P.strebelDifferential` has order `0` at `x`. -/
theorem order_strebelDifferential_of_notMem {x : P.X}
    (hx : P.β x ∉ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} :
      Set (OnePoint ℂ))) :
    P.strebelDifferential.order x = 0 := by
  have hβ : P.β x ≠ (∞ : OnePoint ℂ) ∧ P.β x ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      P.β x ≠ ((1 : ℂ) : OnePoint ℂ) :=
    ⟨fun h ↦ hx (by simp [h]), fun h ↦ hx (by simp [h]), fun h ↦ hx (by simp [h])⟩
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hβ.1
  have hz0 : z ≠ 0 := fun h0 ↦ hβ.2.1 (by rw [← hz, h0])
  have hz1 : z ≠ 1 := fun h1 ↦ hβ.2.2 (by rw [← hz, h1])
  have hord : mulasePenkavaStrebel.order (P.β x) = ((0 : ℤ) : WithTop ℤ) := by
    rw [← hz, order_mulasePenkavaStrebel_coe_of_ne hz0 hz1]; rfl
  rw [strebelDifferential_def, QuadraticDifferential.order_pullback_of_eq_int
    (meromorphicAt_mulasePenkavaStrebel (P.β x)) hord
    (Eventually.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst x),
    P.localMultiplicity_eq_one_of_notMem hx]
  rfl

private theorem isClean_iff_forall_minimalPeriod_σ1 {n : ℕ} (t : PermutationTriple n) :
    t.IsClean ↔ ∀ i : Fin n, Function.minimalPeriod t.σ1 i = 2 := by
  refine ⟨fun ht i ↦ ht.minimalPeriod_σ1 i, fun h ↦ ?_⟩
  rw [t.isClean_iff]
  refine ⟨Equiv.ext fun i ↦ ?_, fun i hfix ↦ ?_⟩
  · have hper := Function.isPeriodicPt_minimalPeriod t.σ1 i
    rw [h i] at hper
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Function.IsPeriodicPt,
      Function.IsFixedPt, Function.iterate_succ_apply', Function.iterate_zero_apply] using hper
  · have hper : Function.IsPeriodicPt t.σ1 1 i := by
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one] using hfix
    have hdvd : Function.minimalPeriod t.σ1 i ∣ 1 := hper.minimalPeriod_dvd
    rw [h i] at hdvd
    exact absurd hdvd (by decide)

/-- An analytic Belyi pair `P` is clean if and only if every white vertex `x ∈ β⁻¹(1)` has local
multiplicity `2`. -/
theorem isClean_iff_forall_localMultiplicity_eq_two_of_eq_one :
    PaperLib.AnalyticBelyiPair.IsClean P ↔
      ∀ x : P.X, P.β x = ((1 : ℂ) : OnePoint ℂ) → localMultiplicity P.β x = 2 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  set t := P.isCoveringMap_restrict.monodromyTriple ν
  have hmap := PaperLib.AnalyticBelyiPair.map_localMultiplicity_fiber_one_univ P ν
  rw [PaperLib.AnalyticBelyiPair.isClean_iff_monodromyTriple P ν]
  refine ⟨fun ht x hx ↦ ?_, fun hx ↦ (isClean_iff_forall_minimalPeriod_σ1 t).mpr fun i ↦ ?_⟩
  · have hmem : localMultiplicity P.β x ∈
        (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) :=
      Multiset.mem_map.mpr ⟨x, (P.β.finite_fiber _).mem_toFinset.mpr hx, rfl⟩
    rw [hmap, fullCycleType_def, ht.parts_partition_σ1] at hmem
    exact (Multiset.mem_replicate.mp hmem).2
  · classical
    let Q := Quotient (SameCycle.setoid t.σ1)
    let _ : Fintype Q := Fintype.ofFinite Q
    let f : Q → ℕ := Quotient.lift (Function.minimalPeriod t.σ1)
      fun a b hab ↦ hab.minimalPeriod_eq
    have hfull := fullCycleType_eq_map_univ t.σ1 (Equiv.refl Q) (f := f) (fun _ ↦ rfl)
    have hmem_ct : Function.minimalPeriod t.σ1 i ∈ fullCycleType t.σ1 := by
      rw [hfull]
      exact Multiset.mem_map.mpr ⟨Quotient.mk (SameCycle.setoid t.σ1) i,
        Finset.mem_univ _, rfl⟩
    rw [← hmap] at hmem_ct
    obtain ⟨x, hxmem, hxeq⟩ := Multiset.mem_map.mp hmem_ct
    have hx1 : P.β x = ((1 : ℂ) : OnePoint ℂ) := (P.β.finite_fiber _).mem_toFinset.mp hxmem
    exact hxeq.symm.trans (hx x hx1)

/-- **Strebel characterization of clean Belyi pairs**: `P` is clean if and only if
`P.strebelDifferential` has order `0` at every white vertex `x ∈ β⁻¹(1)`. -/
theorem isClean_iff_forall_order_strebelDifferential_eq_zero_of_eq_one :
    PaperLib.AnalyticBelyiPair.IsClean P ↔ ∀ x : P.X, P.β x = ((1 : ℂ) : OnePoint ℂ) →
      P.strebelDifferential.order x = 0 := by
  rw [P.isClean_iff_forall_localMultiplicity_eq_two_of_eq_one]
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  rw [P.order_strebelDifferential_of_eq_one hx]
  change localMultiplicity P.β x = 2 ↔
    (((localMultiplicity P.β x : ℤ) - 2 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
  rw [WithTop.coe_eq_coe]
  omega

/-- For a clean Belyi pair `P`, `P.strebelDifferential` has no poles away from `β⁻¹(∞)`
(`0 ≤ order x` for all `x ∉ β⁻¹(∞)`) if and only if every black vertex `x ∈ β⁻¹(0)` has degree
`localMultiplicity P.β x ≥ 2`. -/
theorem IsClean.forall_order_strebelDifferential_nonneg_iff {P : AnalyticBelyiPair.{u}}
    (hP : PaperLib.AnalyticBelyiPair.IsClean P) :
    (∀ x : P.X, P.β x ≠ (∞ : OnePoint ℂ) → 0 ≤ P.strebelDifferential.order x) ↔
      ∀ x : P.X, P.β x = ((0 : ℂ) : OnePoint ℂ) → 2 ≤ localMultiplicity P.β x := by
  have hclean := P.isClean_iff_forall_order_strebelDifferential_eq_zero_of_eq_one.mp hP
  refine ⟨fun h x hx0 ↦ ?_, fun h x hxinf ↦ ?_⟩
  · have hnn := h x (by rw [hx0]; exact OnePoint.coe_ne_infty 0)
    rw [P.order_strebelDifferential_of_eq_zero hx0] at hnn
    have hle : (0 : ℤ) ≤ (localMultiplicity P.β x : ℤ) - 2 :=
      WithTop.coe_nonneg.mp hnn
    omega
  · by_cases hx0 : P.β x = ((0 : ℂ) : OnePoint ℂ)
    · rw [P.order_strebelDifferential_of_eq_zero hx0]
      have h2 := h x hx0
      exact WithTop.coe_nonneg.mpr (by omega)
    · by_cases hx1 : P.β x = ((1 : ℂ) : OnePoint ℂ)
      · rw [hclean x hx1]
      · rw [P.order_strebelDifferential_of_notMem (by simp [hx0, hx1, hxinf])]

/-- For a clean Belyi pair `P`, `P.strebelDifferential` has critical zeros of order at least `1`
at every black vertex (`1 ≤ order x` for all `x ∈ β⁻¹(0)`, while white midpoints over `1` have
`order = 0`) if and only if every black vertex `x ∈ β⁻¹(0)` has degree
`localMultiplicity P.β x ≥ 3`. -/
theorem IsClean.forall_one_le_order_strebelDifferential_iff {P : AnalyticBelyiPair.{u}}
    (hP : PaperLib.AnalyticBelyiPair.IsClean P) :
    ((∀ x : P.X, P.β x = ((1 : ℂ) : OnePoint ℂ) → P.strebelDifferential.order x = 0) ∧
      (∀ x : P.X, P.β x = ((0 : ℂ) : OnePoint ℂ) →
        (1 : WithTop ℤ) ≤ P.strebelDifferential.order x)) ↔
      ∀ x : P.X, P.β x = ((0 : ℂ) : OnePoint ℂ) → 3 ≤ localMultiplicity P.β x := by
  have hclean := P.isClean_iff_forall_order_strebelDifferential_eq_zero_of_eq_one.mp hP
  rw [and_iff_right hclean]
  refine forall_congr' fun x ↦ imp_congr_right fun hx0 ↦ ?_
  rw [P.order_strebelDifferential_of_eq_zero hx0]
  change ((1 : ℤ) : WithTop ℤ) ≤ (((localMultiplicity P.β x : ℤ) - 2 : ℤ) : WithTop ℤ) ↔
    3 ≤ localMultiplicity P.β x
  rw [WithTop.coe_le_coe]
  omega

/-- **Global Belyi--Strebel Gauss--Bonnet degree formula**: on any analytic Belyi pair `P` of
genus `g = PaperLib.AnalyticBelyiPair.genus P`, the divisor of `P.strebelDifferential` has degree
`4g - 4`. -/
@[simp, grind =]
theorem degree_divisor_strebelDifferential :
    WeilDivisor.degree P.strebelDifferential.divisor =
      4 * (PaperLib.AnalyticBelyiPair.genus P : ℤ) - 4 := by
  obtain ⟨K, hK, hdegK⟩ :=
    open FiniteHolomorphicMap in
    exists_isCanonicalDivisor_degree_eq_neg_two_mul_degree_add_ramificationDegree P.β
  rw [QuadraticDifferential.degree_divisor_eq_two_mul_canonical P.meromorphicAt_strebelDifferential
      P.order_strebelDifferential_ne_top hK,
    hdegK, ← PaperLib.AnalyticBelyiPair.totalRamification_eq_ramificationDegree P,
    PaperLib.AnalyticBelyiPair.totalRamification_eq P]
  have hd : 1 ≤ degree P.β := degree_pos P.β
  omega

end Profile

end AnalyticBelyiPair

/-! ### 3. Canonical Mulase--Penkava half-edge metric and `MetricRibbon` compatibility -/

namespace BipartiteRibbonGraph

section UnitHalfMetric

variable (Γ : BipartiteRibbonGraph.{u})

/-- The **canonical Mulase--Penkava half-edge dessin weight** assigning flat length `1 / 2`
(matching `∫_0^1 dt / (2 π √(t (1 - t))) = 1 / 2`) to every edge of a bipartite ribbon graph `Γ`. -/
def unitHalfDessinWeight : Γ.E → ℝ := fun _ ↦ (1 / 2 : ℝ)

/-- Definitional formula for `BipartiteRibbonGraph.unitHalfDessinWeight`. -/
theorem unitHalfDessinWeight_def : Γ.unitHalfDessinWeight = fun _ ↦ (1 / 2 : ℝ) := rfl

/-- Evaluation of `BipartiteRibbonGraph.unitHalfDessinWeight` at an edge `e : Γ.E`. -/
@[simp, grind =]
theorem unitHalfDessinWeight_apply (e : Γ.E) : Γ.unitHalfDessinWeight e = (1 / 2 : ℝ) := rfl

/-- `unitHalfDessinWeight` is a strictly positive metric dessin on `Γ`. -/
theorem isMetricDessin_unitHalfDessinWeight :
    PaperLib.BipartiteRibbonGraph.IsMetricDessin Γ Γ.unitHalfDessinWeight := by
  rw [PaperLib.BipartiteRibbonGraph.isMetricDessin_iff]
  intro _
  norm_num [unitHalfDessinWeight_apply]

/-- The total length of `Γ` under `unitHalfDessinWeight` equals `|E| / 2`. -/
@[simp, grind =]
theorem totalDessinLength_unitHalfDessinWeight :
    PaperLib.BipartiteRibbonGraph.totalDessinLength Γ Γ.unitHalfDessinWeight =
      (Fintype.card Γ.E : ℝ) / 2 := by
  rw [PaperLib.BipartiteRibbonGraph.totalDessinLength_def]
  simp only [unitHalfDessinWeight_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Under `unitHalfDessinWeight`, the bipartite face perimeter of every face `f : Γ.Face` equals
its combinatorial face degree `Γ.faceDegree f` (matching the Jenkins--Strebel pole circumference
`e_x` over `∞`). -/
@[grind =]
theorem dessinFacePerimeterLinearMap_unitHalfDessinWeight (f : Γ.Face) :
    PaperLib.BipartiteRibbonGraph.dessinFacePerimeterLinearMap Γ Γ.unitHalfDessinWeight f =
      (Γ.faceDegree f : ℝ) := by
  rw [PaperLib.BipartiteRibbonGraph.dessinFacePerimeterLinearMap_apply, Γ.faceDegree_def,
    Fintype.card_subtype]
  simp only [unitHalfDessinWeight_apply, Finset.sum_const, nsmul_eq_mul]
  ring

end UnitHalfMetric

end BipartiteRibbonGraph

end TauCeti
namespace PaperLib.RibbonGraph
open TauCeti

section UnitEdgeMetric

variable (M : RibbonGraph.{u})

/-- The **canonical unit edge weight** assigning flat length `1` (`= 1 / 2 + 1 / 2`) to every full
unoriented edge of a clean ribbon graph `M`. -/
def unitEdgeWeight : M.Edge → ℝ := fun _ ↦ (1 : ℝ)

/-- Definitional formula for `RibbonGraph.unitEdgeWeight`. -/
theorem unitEdgeWeight_def : M.unitEdgeWeight = fun _ ↦ (1 : ℝ) := rfl

/-- Evaluation of `RibbonGraph.unitEdgeWeight` at an edge `e : M.Edge`. -/
@[simp, grind =]
theorem unitEdgeWeight_apply (e : M.Edge) : M.unitEdgeWeight e = 1 := rfl

/-- `unitEdgeWeight` is a strictly positive metric on `M`. -/
theorem isMetric_unitEdgeWeight : M.IsMetric M.unitEdgeWeight := by
  rw [M.isMetric_iff]
  intro _
  norm_num [unitEdgeWeight_apply]

/-- Tutte's half-edge subdivision carries `M.unitEdgeWeight` on `M` to
`M.toBipartite.unitHalfDessinWeight` on the clean bipartite subdivision `M.toBipartite`. -/
@[simp, grind =]
theorem subdivideWeight_unitEdgeWeight :
    PaperLib.RibbonGraph.subdivideWeight M M.unitEdgeWeight =
      M.toBipartite.unitHalfDessinWeight := by
  ext d
  let d' : M.D := d
  change PaperLib.RibbonGraph.subdivideWeight M M.unitEdgeWeight d' =
    M.toBipartite.unitHalfDessinWeight d
  rw [PaperLib.RibbonGraph.subdivideWeight_apply, M.dartWeight_def, M.unitEdgeWeight_apply,
    mul_one]
  rfl

/-- Total length of `M.unitEdgeWeight` equals `M.edgeCount`. -/
@[simp, grind =]
theorem totalLength_unitEdgeWeight : M.totalLength M.unitEdgeWeight = (M.edgeCount : ℝ) := by
  rw [M.totalLength_def, M.edgeCount_def]
  simp [unitEdgeWeight_apply]

/-- Face perimeter under `M.unitEdgeWeight` equals the combinatorial face degree `M.faceDegree`. -/
@[grind =]
theorem facePerimeterLinearMap_unitEdgeWeight (f : M.Face) :
    M.facePerimeterLinearMap M.unitEdgeWeight f = (M.faceDegree f : ℝ) :=
  M.facePerimeterLinearMap_const_one f

end UnitEdgeMetric

end PaperLib.RibbonGraph
namespace TauCeti

open PaperLib
/-! ### 4. Concrete evaluations on power, Chebyshev, and superelliptic Belyi pairs -/

namespace AnalyticBelyiPair

open AlgebraicGeometry RiemannSurface WeilDivisor

section ConcreteWitnesses

/-- At `0`, the Strebel differential of the degree-`n` power Belyi pair `pow hn` (`z ↦ z ^ n`) has
order `n - 2` (simple pole for `n = 1`, regular nonzero point for `n = 2`, zero of order `n - 2`
for `n ≥ 3`). -/
@[simp, grind =]
theorem order_strebelDifferential_pow_zero {n : ℕ} (hn : n ≠ 0) :
    (pow hn).strebelDifferential.order ((0 : ℂ) : OnePoint ℂ) =
      (((n : ℤ) - 2 : ℤ) : WithTop ℤ) := by
  have hx0 : (pow hn).β ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simp [coe_β_pow, zero_pow hn]
  have hmult : localMultiplicity (pow hn).β ((0 : ℂ) : OnePoint ℂ) = n := by
    rw [coe_β_pow]; exact localMultiplicity_onePointMap_pow_zero
  rw [(pow hn).order_strebelDifferential_of_eq_zero hx0, hmult]

/-- At `1` (a degree-`1` white leaf of the `n`-star), the Strebel differential of `pow hn` has a
simple pole (`order = -1`). -/
@[simp, grind =]
theorem order_strebelDifferential_pow_one {n : ℕ} (hn : n ≠ 0) :
    (pow hn).strebelDifferential.order ((1 : ℂ) : OnePoint ℂ) = (-1 : ℤ) := by
  have hx1 : (pow hn).β ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    simp [coe_β_pow]
  have hmult : localMultiplicity (pow hn).β ((1 : ℂ) : OnePoint ℂ) = 1 := by
    rw [coe_β_pow]; exact localMultiplicity_onePointMap_pow_coe_of_ne_zero hn one_ne_zero
  rw [(pow hn).order_strebelDifferential_of_eq_one hx1, hmult]
  rfl

/-- At `∞`, the Strebel differential of `pow hn` has a double pole (`order = -2`). -/
@[simp, grind =]
theorem order_strebelDifferential_pow_infty {n : ℕ} (hn : n ≠ 0) :
    (pow hn).strebelDifferential.order (∞ : OnePoint ℂ) = (-2 : ℤ) :=
  (pow hn).order_strebelDifferential_of_eq_infty (by simp [coe_β_pow])

/-- At `∞`, `(pow hn).strebelDifferential` has a Jenkins--Strebel ring pole of circumference `n`. -/
theorem isStrebelRingPole_strebelDifferential_pow_infty {n : ℕ} (hn : n ≠ 0) :
    (pow hn).strebelDifferential.IsStrebelRingPole (∞ : OnePoint ℂ) (n : ℝ) := by
  have hpole := (pow hn).isStrebelRingPole_strebelDifferential_of_eq_infty
    (x := (∞ : OnePoint ℂ)) (by simp [coe_β_pow])
  have hmult : localMultiplicity (pow hn).β (∞ : OnePoint ℂ) = n := by
    rw [coe_β_pow]; exact localMultiplicity_onePointMap_pow_infty
  rwa [hmult] at hpole

/-- The divisor of `(pow hn).strebelDifferential` has degree `-4`. -/
@[grind =]
theorem degree_divisor_strebelDifferential_pow {n : ℕ} (hn : n ≠ 0) :
    WeilDivisor.degree (pow hn).strebelDifferential.divisor = -4 := by
  rw [(pow hn).degree_divisor_strebelDifferential, PaperLib.AnalyticBelyiPair.genus_pow hn]
  norm_num

/-- At the clean midpoint `1 / 2` over `1` of the Chebyshev Belyi pair `z ↦ 4 z (1 - z)`,
`chebyshev.strebelDifferential` has order `0` (neither a pole nor a zero). -/
@[simp, grind =]
theorem order_strebelDifferential_chebyshev_half :
    chebyshev.strebelDifferential.order ((2⁻¹ : ℂ) : OnePoint ℂ) = 0 := by
  have hx1 : chebyshev.β ((2⁻¹ : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [coe_β_chebyshev, OnePoint.map_some, OnePoint.coe_eq_coe]; norm_num
  exact (chebyshev.isClean_iff_forall_order_strebelDifferential_eq_zero_of_eq_one.mp
    PaperLib.AnalyticBelyiPair.isClean_chebyshev) _ hx1

/-- At the degree-`1` black endpoint `0` over `0`, `chebyshev.strebelDifferential` has a simple
pole (`order = -1`). -/
@[simp, grind =]
theorem order_strebelDifferential_chebyshev_zero :
    chebyshev.strebelDifferential.order ((0 : ℂ) : OnePoint ℂ) = (-1 : ℤ) := by
  have hx0 : chebyshev.β ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simp [coe_β_chebyshev]
  have hmult : localMultiplicity chebyshev.β ((0 : ℂ) : OnePoint ℂ) = 1 := by
    rw [coe_β_chebyshev]
    exact localMultiplicity_onePointMap_four_mul_mul_one_sub_coe_of_ne (by norm_num)
  rw [chebyshev.order_strebelDifferential_of_eq_zero hx0, hmult]; rfl

/-- At the degree-`1` black endpoint `1` over `0`, `chebyshev.strebelDifferential` has a simple
pole (`order = -1`). -/
@[simp, grind =]
theorem order_strebelDifferential_chebyshev_one :
    chebyshev.strebelDifferential.order ((1 : ℂ) : OnePoint ℂ) = (-1 : ℤ) := by
  have hx0 : chebyshev.β ((1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simp [coe_β_chebyshev]
  have hmult : localMultiplicity chebyshev.β ((1 : ℂ) : OnePoint ℂ) = 1 := by
    rw [coe_β_chebyshev]
    exact localMultiplicity_onePointMap_four_mul_mul_one_sub_coe_of_ne (by norm_num)
  rw [chebyshev.order_strebelDifferential_of_eq_zero hx0, hmult]; rfl

/-- At `∞`, `chebyshev.strebelDifferential` has a double pole (`order = -2`). -/
@[simp, grind =]
theorem order_strebelDifferential_chebyshev_infty :
    chebyshev.strebelDifferential.order (∞ : OnePoint ℂ) = (-2 : ℤ) :=
  chebyshev.order_strebelDifferential_of_eq_infty (by simp [coe_β_chebyshev])

/-- At `∞`, `chebyshev.strebelDifferential` has a Jenkins--Strebel ring pole of
circumference `2`. -/
theorem isStrebelRingPole_strebelDifferential_chebyshev_infty :
    chebyshev.strebelDifferential.IsStrebelRingPole (∞ : OnePoint ℂ) 2 := by
  have hpole := chebyshev.isStrebelRingPole_strebelDifferential_of_eq_infty
    (x := (∞ : OnePoint ℂ)) (by simp [coe_β_chebyshev])
  have hmult : localMultiplicity chebyshev.β (∞ : OnePoint ℂ) = 2 := by
    rw [coe_β_chebyshev]; exact localMultiplicity_onePointMap_four_mul_mul_one_sub_infty
  simpa only [hmult, Nat.cast_ofNat] using hpole

/-- The divisor of `chebyshev.strebelDifferential` has degree `-4`. -/
@[grind =]
theorem degree_divisor_strebelDifferential_chebyshev :
    WeilDivisor.degree chebyshev.strebelDifferential.divisor = -4 := by
  rw [chebyshev.degree_divisor_strebelDifferential, PaperLib.AnalyticBelyiPair.genus_chebyshev]
  norm_num

/-- On the genus-`1` superelliptic torus Belyi pair `y⁴ = t (t - 1)`, the divisor of
`superelliptic.strebelDifferential` has degree `0 = 4 * 1 - 4`. -/
@[grind =]
theorem degree_divisor_strebelDifferential_superelliptic :
    WeilDivisor.degree superelliptic.strebelDifferential.divisor = 0 := by
  rw [superelliptic.degree_divisor_strebelDifferential,
    PaperLib.AnalyticBelyiPair.genus_superelliptic]
  norm_num

/-- At the unique black vertex over `0` (`e_x = 4`) of the superelliptic torus Belyi pair,
`superelliptic.strebelDifferential` has a double zero (`order = 2`). -/
theorem order_strebelDifferential_superelliptic_of_eq_zero {x : superelliptic.X}
    (hx : superelliptic.β x = ((0 : ℂ) : OnePoint ℂ)) :
    superelliptic.strebelDifferential.order x = (2 : ℤ) := by
  have hmem : localMultiplicity superelliptic.β x ∈
      (superelliptic.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.val.map
        (localMultiplicity superelliptic.β) :=
    Multiset.mem_map.mpr ⟨x, (superelliptic.β.finite_fiber _).mem_toFinset.mpr hx, rfl⟩
  rw [map_localMultiplicity_fiber_zero_superelliptic, Multiset.mem_singleton] at hmem
  rw [superelliptic.order_strebelDifferential_of_eq_zero hx, hmem]; rfl

/-- At the unique white vertex over `1` (`e_x = 4`) of the superelliptic torus Belyi pair,
`superelliptic.strebelDifferential` has a double zero (`order = 2`). -/
theorem order_strebelDifferential_superelliptic_of_eq_one {x : superelliptic.X}
    (hx : superelliptic.β x = ((1 : ℂ) : OnePoint ℂ)) :
    superelliptic.strebelDifferential.order x = (2 : ℤ) := by
  have hmem : localMultiplicity superelliptic.β x ∈
      (superelliptic.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map
        (localMultiplicity superelliptic.β) :=
    Multiset.mem_map.mpr ⟨x, (superelliptic.β.finite_fiber _).mem_toFinset.mpr hx, rfl⟩
  rw [map_localMultiplicity_fiber_one_superelliptic, Multiset.mem_singleton] at hmem
  rw [superelliptic.order_strebelDifferential_of_eq_one hx, hmem]; rfl

/-- Every pole over `∞` (`e_x = 2`) of the superelliptic torus Belyi pair is a Jenkins--Strebel
ring pole of `superelliptic.strebelDifferential` of circumference `2`. -/
theorem isStrebelRingPole_strebelDifferential_superelliptic_of_eq_infty {x : superelliptic.X}
    (hx : superelliptic.β x = (∞ : OnePoint ℂ)) :
    superelliptic.strebelDifferential.IsStrebelRingPole x 2 := by
  have hmem : localMultiplicity superelliptic.β x ∈
      (superelliptic.β.finite_fiber (∞ : OnePoint ℂ)).toFinset.val.map
        (localMultiplicity superelliptic.β) :=
    Multiset.mem_map.mpr ⟨x, (superelliptic.β.finite_fiber _).mem_toFinset.mpr hx, rfl⟩
  rw [map_localMultiplicity_fiber_inf_superelliptic] at hmem
  have hm2 : localMultiplicity superelliptic.β x = 2 := by simpa using hmem
  have hpole := superelliptic.isStrebelRingPole_strebelDifferential_of_eq_infty hx
  simpa only [hm2, Nat.cast_ofNat] using hpole

/-- **Complete concrete Strebel profile witness on the nontrivial genus-`1` superelliptic torus**:
`superelliptic.X` is nontrivial and carries a black vertex with a double zero (`order = 2`), a
white vertex with a double zero (`order = 2`), and two distinct Jenkins--Strebel ring poles over
`∞` of circumference `2` each (`deg div = 2 + 2 - 2 - 2 = 0`). -/
theorem exists_strebel_profile_superelliptic :
    Nontrivial superelliptic.X ∧
      (∃ x₀ : superelliptic.X, superelliptic.β x₀ = ((0 : ℂ) : OnePoint ℂ) ∧
        superelliptic.strebelDifferential.order x₀ = (2 : ℤ)) ∧
      (∃ x₁ : superelliptic.X, superelliptic.β x₁ = ((1 : ℂ) : OnePoint ℂ) ∧
        superelliptic.strebelDifferential.order x₁ = (2 : ℤ)) ∧
      (∃ p₁ p₂ : superelliptic.X, p₁ ≠ p₂ ∧
        superelliptic.β p₁ = (∞ : OnePoint ℂ) ∧ superelliptic.β p₂ = (∞ : OnePoint ℂ) ∧
        superelliptic.strebelDifferential.IsStrebelRingPole p₁ 2 ∧
        superelliptic.strebelDifferential.IsStrebelRingPole p₂ 2) := by
  obtain ⟨x₀, hx₀⟩ := superelliptic.β.surjective ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨x₁, hx₁⟩ := superelliptic.β.surjective ((1 : ℂ) : OnePoint ℂ)
  have hne01 : x₀ ≠ x₁ := fun h ↦ by
    have := hx₀.symm.trans (congrArg superelliptic.β h |>.trans hx₁)
    exact absurd this (by simp)
  have hcard : (superelliptic.β.finite_fiber (∞ : OnePoint ℂ)).toFinset.card = 2 := by
    have hc := congrArg Multiset.card map_localMultiplicity_fiber_inf_superelliptic
    simpa using hc
  obtain ⟨p₁, p₂, hp₁, hp₂, hpne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 <
    (superelliptic.β.finite_fiber (∞ : OnePoint ℂ)).toFinset.card)
  have hp₁' : superelliptic.β p₁ = (∞ : OnePoint ℂ) :=
    (superelliptic.β.finite_fiber _).mem_toFinset.mp hp₁
  have hp₂' : superelliptic.β p₂ = (∞ : OnePoint ℂ) :=
    (superelliptic.β.finite_fiber _).mem_toFinset.mp hp₂
  exact ⟨⟨x₀, x₁, hne01⟩,
    ⟨x₀, hx₀, order_strebelDifferential_superelliptic_of_eq_zero hx₀⟩,
    ⟨x₁, hx₁, order_strebelDifferential_superelliptic_of_eq_one hx₁⟩,
    ⟨p₁, p₂, hpne, hp₁', hp₂',
      isStrebelRingPole_strebelDifferential_superelliptic_of_eq_infty hp₁',
      isStrebelRingPole_strebelDifferential_superelliptic_of_eq_infty hp₂'⟩⟩

end ConcreteWitnesses

end AnalyticBelyiPair

end TauCeti
