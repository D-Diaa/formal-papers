module

public import PaperLib.Geometry.Sphere.SphericalConvexity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Geodesic Variation of the Weighted Spherical Karcher Objective

Core definitions and first/second geodesic variation theory for the weighted spherical Karcher
objective on origin-centered spheres `Metric.sphere (0 : E) r`:

* The weighted spherical Karcher objective `Metric.sphericalKarcherObj`, global minimizer predicate
  `Metric.IsSphericalKarcherMean`, and tangential criticality predicate
  `Metric.IsSphericalKarcherCritical` (built on `Metric.sphericalLogVec`), together with radial
  rescaling and continuity APIs.
* The smooth extension `Metric.sphericalHalfDistSqSmooth` of `(1 / 2) * Real.arccos s ^ 2` across
  the diagonal `s = 1` via a parametric integral.
* First and second variation formulas along unit-speed great circles and general `C²` unit-sphere
  curves, the hemisphere cancellation identity, and the radial inward drift inequality
  `Metric.inner_sphericalLogVec_ge_sub`.

## Main declarations

* `Metric.sphericalKarcherObj`, `Metric.sphericalKarcherObj_def`,
  `Metric.sphericalKarcherObj_apply`, `Metric.sphericalKarcherObj_unitSphereRadial`,
  `Metric.sphericalKarcherObj_eq_mul_symm`, `Metric.continuous_sphericalKarcherObj`.
* `Metric.IsSphericalKarcherMean`, `Metric.isSphericalKarcherMean_def`,
  `Metric.isSphericalKarcherMean_iff`, `Metric.isSphericalKarcherMean_unitSphereRadial_iff`.
* `Metric.IsSphericalKarcherCritical`, `Metric.isSphericalKarcherCritical_def`,
  `Metric.isSphericalKarcherCritical_iff`, `Metric.isSphericalKarcherCritical_one_iff`,
  `Metric.isSphericalKarcherCritical_unitSphereRadial_iff`.
* `Metric.sphericalHalfDistSqSmooth`, `Metric.sphericalHalfDistSqSmooth_def`,
  `Metric.sphericalHalfDistSqSmooth_contDiffOn`,
  `Metric.sphericalHalfDistSqSmooth_eq_half_arccos_sq`,
  `Metric.hasDerivAt_sphericalHalfDistSqSmooth_one`,
  `Metric.hasDerivAt_sphericalHalfDistSqSmooth_of_mem_Ioo`,
  `Metric.contDiffAt_sphericalHalfDistSqSmooth_inner`,
  `Metric.deriv_sphericalHalfDistSqSmooth_inner_unit`.
* `Metric.contDiffAt_half_sphericalDist_sq_comp`,
  `Metric.iteratedDeriv_two_half_sphericalDist_sq_comp_zero`,
  `Metric.contDiffAt_half_sphericalDist_sq_greatCircle`,
  `Metric.hasDerivAt_half_sphericalDist_sq_greatCircle`,
  `Metric.iteratedDeriv_two_half_sphericalDist_sq_greatCircle_self`,
  `Metric.iteratedDeriv_two_half_sphericalDist_sq_greatCircle_of_ne`,
  `Metric.hemisphere_cancellation_self`, `Metric.hemisphere_cancellation_of_ne`,
  `Metric.hemisphere_cancellation_nonneg`, `Metric.hemisphere_cancellation_pos`,
  `Metric.inner_sphericalLogVec_ge_sub`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Metric

/-! ### Weighted Spherical Karcher Objective, Mean, Log, and Criticality -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted spherical Karcher objective `(1 / 2) * ∑ i, w i * sphericalDist r x (q i) ^ 2`
on `sphere (0 : E) r`. -/
noncomputable def sphericalKarcherObj (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, w i * sphericalDist r x (q i) ^ 2

/-- Definitional unfolding of `Metric.sphericalKarcherObj`. -/
theorem sphericalKarcherObj_def (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    sphericalKarcherObj r q w x = (1 / 2 : ℝ) * ∑ i, w i * sphericalDist r x (q i) ^ 2 := (rfl)

/-- Evaluation formula for `Metric.sphericalKarcherObj`. -/
@[simp, grind =]
theorem sphericalKarcherObj_apply (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    sphericalKarcherObj r q w x = (1 / 2 : ℝ) * ∑ i, w i * sphericalDist r x (q i) ^ 2 := (rfl)

/-- Radial rescaling `Homeomorph.unitSphereRadial E hr` scales `Metric.sphericalKarcherObj` by
`r ^ 2`. -/
theorem sphericalKarcherObj_unitSphereRadial {r : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (x : sphere (0 : E) 1) :
    sphericalKarcherObj r (fun i ↦ Homeomorph.unitSphereRadial E hr (q i)) w
        (Homeomorph.unitSphereRadial E hr x) =
      r ^ 2 * sphericalKarcherObj 1 q w x := by
  simp only [sphericalKarcherObj_apply, sphericalDist_unitSphereRadial hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Rewriting `Metric.sphericalKarcherObj` at radius `r > 0` via `(unitSphereRadial E hr).symm`. -/
theorem sphericalKarcherObj_eq_mul_symm {r : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    sphericalKarcherObj r q w x =
      r ^ 2 * sphericalKarcherObj 1 (fun i ↦ (Homeomorph.unitSphereRadial E hr).symm (q i)) w
        ((Homeomorph.unitSphereRadial E hr).symm x) := by
  simpa using sphericalKarcherObj_unitSphereRadial hr
    (fun i ↦ (Homeomorph.unitSphereRadial E hr).symm (q i)) w
    ((Homeomorph.unitSphereRadial E hr).symm x)

/-- Continuity of `Metric.sphericalKarcherObj r q w` on `sphere (0 : E) r`. -/
theorem continuous_sphericalKarcherObj (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) :
    Continuous (sphericalKarcherObj r q w) := by
  classical
  have hterm : ∀ i, Continuous fun x : sphere (0 : E) r ↦ w i * sphericalDist r x (q i) ^ 2 := by
    intro i
    have hq : ‖(q i : E)‖ = r := mem_sphere_zero_iff_norm.1 (q i).2
    have heq : (fun x : sphere (0 : E) r ↦ InnerProductGeometry.angle (x : E) (q i : E)) =
        fun x : sphere (0 : E) r ↦ Real.arccos (⟪(x : E), (q i : E)⟫ / (r * r)) :=
      funext fun x ↦ by simp only [InnerProductGeometry.angle, mem_sphere_zero_iff_norm.1 x.2, hq]
    have hang : Continuous fun x : sphere (0 : E) r ↦
        InnerProductGeometry.angle (x : E) (q i : E) := by
      rw [heq]
      exact Real.continuous_arccos.comp
        ((continuous_subtype_val.inner continuous_const).div_const _)
    simp only [sphericalDist_apply]; exact continuous_const.mul ((continuous_const.mul hang).pow 2)
  have hsum : ∀ s : Finset ι,
      Continuous fun x : sphere (0 : E) r ↦ ∑ i ∈ s, w i * sphericalDist r x (q i) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s his ih =>
      have hadd : Continuous fun x : sphere (0 : E) r ↦
          w i * sphericalDist r x (q i) ^ 2 + ∑ j ∈ s, w j * sphericalDist r x (q j) ^ 2 :=
        (hterm i).add ih
      simpa only [Finset.sum_insert his] using hadd
  change Continuous fun x ↦ (1 / 2 : ℝ) * ∑ i, w i * sphericalDist r x (q i) ^ 2
  exact continuous_const.mul (hsum Finset.univ)

/-- Global minimizer predicate for `Metric.sphericalKarcherObj` on `sphere (0 : E) r`. -/
def IsSphericalKarcherMean (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) : Prop :=
  ∀ y : sphere (0 : E) r, sphericalKarcherObj r q w x ≤ sphericalKarcherObj r q w y

/-- Definitional unfolding of `Metric.IsSphericalKarcherMean`. -/
theorem isSphericalKarcherMean_def (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    IsSphericalKarcherMean r q w x ↔
      ∀ y : sphere (0 : E) r, sphericalKarcherObj r q w x ≤ sphericalKarcherObj r q w y := Iff.rfl

/-- Characterization of `Metric.IsSphericalKarcherMean`. -/
@[simp, grind =]
theorem isSphericalKarcherMean_iff (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    IsSphericalKarcherMean r q w x ↔
      ∀ y : sphere (0 : E) r, sphericalKarcherObj r q w x ≤ sphericalKarcherObj r q w y := Iff.rfl

/-- Radial rescaling `Homeomorph.unitSphereRadial` preserves `Metric.IsSphericalKarcherMean`. -/
theorem isSphericalKarcherMean_unitSphereRadial_iff {r : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    IsSphericalKarcherMean r q w x ↔
      IsSphericalKarcherMean 1 (fun i ↦ (Homeomorph.unitSphereRadial E hr).symm (q i)) w
        ((Homeomorph.unitSphereRadial E hr).symm x) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  refine ⟨fun hx u ↦ ?_, fun hx y ↦ ?_⟩
  · have hxy := hx (Homeomorph.unitSphereRadial E hr u)
    rw [sphericalKarcherObj_eq_mul_symm hr q w x,
      sphericalKarcherObj_eq_mul_symm hr q w (Homeomorph.unitSphereRadial E hr u)] at hxy
    simp only [Homeomorph.symm_apply_apply] at hxy; exact le_of_mul_le_mul_left hxy hr2
  · rw [sphericalKarcherObj_eq_mul_symm hr q w x, sphericalKarcherObj_eq_mul_symm hr q w y]
    exact mul_le_mul_of_nonneg_left (hx ((Homeomorph.unitSphereRadial E hr).symm y)) hr2.le

/-- Tangential criticality predicate `∑ i, w i • sphericalLogVec (r⁻¹ • x) (r⁻¹ • q i) = 0`. -/
def IsSphericalKarcherCritical (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) : Prop :=
  ∑ i, w i • sphericalLogVec (r⁻¹ • (x : E)) (r⁻¹ • (q i : E)) = 0

/-- Definitional unfolding of `Metric.IsSphericalKarcherCritical`. -/
theorem isSphericalKarcherCritical_def (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    IsSphericalKarcherCritical r q w x ↔
      ∑ i, w i • sphericalLogVec (r⁻¹ • (x : E)) (r⁻¹ • (q i : E)) = 0 := Iff.rfl

/-- Characterization of `Metric.IsSphericalKarcherCritical`. -/
@[simp, grind =]
theorem isSphericalKarcherCritical_iff (r : ℝ) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    IsSphericalKarcherCritical r q w x ↔
      ∑ i, w i • sphericalLogVec (r⁻¹ • (x : E)) (r⁻¹ • (q i : E)) = 0 := Iff.rfl

/-- At `r = 1`, `Metric.IsSphericalKarcherCritical` simplifies to
`∑ i, w i • sphericalLogVec (x : E) (q i : E) = 0`. -/
theorem isSphericalKarcherCritical_one_iff {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) 1) (w : ι → ℝ) (x : sphere (0 : E) 1) :
    IsSphericalKarcherCritical 1 q w x ↔ ∑ i, w i • sphericalLogVec (x : E) (q i : E) = 0 := by
  simp [isSphericalKarcherCritical_iff]

/-- Radial rescaling `Homeomorph.unitSphereRadial` preserves `Metric.IsSphericalKarcherCritical`. -/
theorem isSphericalKarcherCritical_unitSphereRadial_iff {r : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι]
    (q : ι → sphere (0 : E) r) (w : ι → ℝ) (x : sphere (0 : E) r) :
    IsSphericalKarcherCritical r q w x ↔
      IsSphericalKarcherCritical 1 (fun i ↦ (Homeomorph.unitSphereRadial E hr).symm (q i)) w
        ((Homeomorph.unitSphereRadial E hr).symm x) := by
  simp [isSphericalKarcherCritical_iff, Homeomorph.coe_unitSphereRadial_symm_apply]

end Definitions

/-! ### Smooth Extension of Squared Geodesic Distance Across the Diagonal -/

section SmoothExtension

private noncomputable def ψKernel (p : ℝ × ℝ) : ℝ := (1 - p.1 * p.2 ^ 2) ^ (-(1 / 2 : ℝ))

private noncomputable def ψInt (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, ψKernel (v, u)

/-- Smooth extension of `s ↦ (1 / 2) * Real.arccos s ^ 2` across `s = 1` onto `Ioi (-1 : ℝ)` via
`(1 - s) * (∫ u in 0..1, (1 - ((1 - s) / 2) * u ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2`. -/
noncomputable def sphericalHalfDistSqSmooth (s : ℝ) : ℝ :=
  (1 - s) * (ψInt ((1 - s) / 2)) ^ 2

/-- Definitional unfolding of `Metric.sphericalHalfDistSqSmooth`. -/
theorem sphericalHalfDistSqSmooth_def (s : ℝ) :
    sphericalHalfDistSqSmooth s =
      (1 - s) * (∫ u in (0 : ℝ)..1, (1 - ((1 - s) / 2) * u ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 := (rfl)

/-- At `s = 1`, `Metric.sphericalHalfDistSqSmooth` vanishes. -/
@[simp, grind =]
theorem sphericalHalfDistSqSmooth_one : sphericalHalfDistSqSmooth 1 = 0 := by
  simp [sphericalHalfDistSqSmooth]

private lemma ψKernel_contDiffOn :
    ContDiffOn ℝ ∞ ψKernel {p : ℝ × ℝ | p.1 * p.2 ^ 2 < 1} := fun p hp ↦ by
  change ContDiffWithinAt ℝ ∞ ((fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) ∘
    fun q : ℝ × ℝ ↦ 1 - q.1 * q.2 ^ 2) _ p
  exact ((Real.contDiffAt_rpow_const_of_ne (sub_pos.2 hp).ne').comp p
    (by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 1 - q.1 * q.2 ^ 2) p)).contDiffWithinAt

private lemma mem_ψKernel_domain {v u : ℝ} (hv : v < 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    v * u ^ 2 < 1 := by
  rcases le_or_gt v 0 with hv0 | hv0
  · exact (mul_nonpos_of_nonpos_of_nonneg hv0 (sq_nonneg u)).trans_lt zero_lt_one
  · exact (mul_le_of_le_one_right hv0.le (pow_le_one₀ hu.1 hu.2)).trans_lt hv

private lemma ψInt_hasDerivAt_aux {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G {p : ℝ × ℝ | p.1 * p.2 ^ 2 < 1}) {v : ℝ} (hv : v < 1) :
    HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..1, G (x, u))
      (∫ u in (0 : ℝ)..1, fderiv ℝ G (v, u) (1, 0)) v := by
  have hsub : {v} ×ˢ uIcc (0 : ℝ) 1 ⊆ {p : ℝ × ℝ | p.1 * p.2 ^ 2 < 1} := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩; dsimp only at hx hu; rw [mem_singleton_iff.1 hx]
    exact mem_ψKernel_domain (u := u) hv (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu)
  exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
    (isOpen_lt (by fun_prop) continuous_const) (hG.of_le (by simp)) hsub).2

private lemma ψInt_contDiffOn : ContDiffOn ℝ 2 ψInt (Iio 1) := by
  have hopen : IsOpen {p : ℝ × ℝ | p.1 * p.2 ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψKernel p (1, 0)
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G₁ p (1, 0)
  have hG₁ : ContDiffOn ℝ ∞ G₁ {p : ℝ × ℝ | p.1 * p.2 ^ 2 < 1} :=
    (ψKernel_contDiffOn.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  have hG₂ : ContDiffOn ℝ ∞ G₂ {p : ℝ × ℝ | p.1 * p.2 ^ 2 < 1} :=
    (hG₁.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  let H₁ : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..1, G₁ (v, u)
  let H₂ : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..1, G₂ (v, u)
  have hd0 : ∀ v ∈ Iio (1 : ℝ), HasDerivAt ψInt (H₁ v) v := fun v hv ↦
    ψInt_hasDerivAt_aux ψKernel_contDiffOn hv
  have hd1 : ∀ v ∈ Iio (1 : ℝ), HasDerivAt H₁ (H₂ v) v := fun v hv ↦ ψInt_hasDerivAt_aux hG₁ hv
  have hH1_c1 : ContDiffOn ℝ 1 H₁ (Iio 1) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Iio.uniqueDiffOn]
    exact ⟨fun v hv ↦ (hd1 v hv).differentiableAt.differentiableWithinAt,
      fun v hv ↦ ((ψInt_hasDerivAt_aux hG₂ hv).differentiableAt.continuousAt.continuousWithinAt)
        |>.congr (fun w hw ↦ by rw [derivWithin_of_isOpen isOpen_Iio hw, (hd1 w hw).deriv])
        (by rw [derivWithin_of_isOpen isOpen_Iio hv, (hd1 v hv).deriv])⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞ω) + 1 : ℕ∞ω) by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  exact ⟨fun v hv ↦ (hd0 v hv).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), hH1_c1.congr fun v hv ↦ (hd0 v hv).deriv⟩

/-- `Metric.sphericalHalfDistSqSmooth` is `C²` on `Ioi (-1 : ℝ)`. -/
theorem sphericalHalfDistSqSmooth_contDiffOn :
    ContDiffOn ℝ 2 sphericalHalfDistSqSmooth (Ioi (-1)) := by
  have hlin : ContDiff ℝ 2 (fun s : ℝ ↦ (1 - s) / 2) :=
    ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).div_const (2 : ℝ)
  have hmaps : MapsTo (fun s : ℝ ↦ (1 - s) / 2) (Ioi (-1)) (Iio 1) := fun s (hs : -1 < s) ↦ by
    change (1 - s) / 2 < 1; linarith
  exact ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn.mul
    ((ψInt_contDiffOn.comp hlin.contDiffOn hmaps).pow 2)

/-- On `Ioc (-1 : ℝ) 1`, `Metric.sphericalHalfDistSqSmooth s = (1 / 2) * Real.arccos s ^ 2`. -/
theorem sphericalHalfDistSqSmooth_eq_half_arccos_sq {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 1) :
    sphericalHalfDistSqSmooth s = (1 / 2 : ℝ) * Real.arccos s ^ 2 := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs1; · simp
  set v : ℝ := (1 - s) / 2; set a : ℝ := √v
  have hv0 : 0 < v := by simp only [v]; linarith
  have hv1 : v < 1 := by simp only [v]; linarith [hs.1]
  have ha0 : 0 < a := Real.sqrt_pos.2 hv0
  have ha1 : a < 1 := Real.sqrt_lt' zero_lt_one |>.2 (by simpa using hv1)
  have ha2 : a ^ 2 = v := Real.sq_sqrt hv0.le
  have hG : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ a⁻¹ * Real.arcsin (a * x))
      (ψKernel (v, u)) u := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hd := ((Real.hasDerivAt_arcsin (by nlinarith [ha0, hu.1] : -1 < a * u).ne'
      (by nlinarith [ha0, ha1, hu.1, hu.2] : a * u < 1).ne).comp u
      ((hasDerivAt_id u).const_mul a)).const_mul a⁻¹
    refine hd.congr_deriv ?_
    have hpos : 0 < 1 - v * u ^ 2 := sub_pos.2 (mem_ψKernel_domain hv1 hu)
    rw [ψKernel, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
      show 1 - (a * u) ^ 2 = 1 - v * u ^ 2 by rw [mul_pow, ha2]]
    field_simp [ha0.ne']
  have hpoly : Continuous fun t : ℝ ↦ 1 - v * t ^ 2 := by fun_prop
  have hcont : ContinuousOn (fun u ↦ ψKernel (v, u)) (uIcc 0 1) := fun u hu ↦
    ((hpoly.continuousAt (x := u)).rpow_const (Or.inl (sub_pos.2 (mem_ψKernel_domain (u := u) hv1
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu))).ne')).continuousWithinAt
  have hint : ψInt v = a⁻¹ * Real.arcsin a := by
    rw [ψInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hG hcont.intervalIntegrable]; simp
  have hsin_eq : Real.sin (Real.arccos s / 2) = a := by
    have hsin_pos : 0 ≤ Real.sin (Real.arccos s / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (Real.arccos_nonneg s) zero_le_two)
        ((div_le_div_of_nonneg_right (Real.arccos_le_pi s) zero_le_two).trans
          (div_le_self Real.pi_pos.le one_le_two))
    have hsq : Real.sin (Real.arccos s / 2) ^ 2 = v := by
      have h2 := Real.cos_two_mul' (Real.arccos s / 2)
      rw [show 2 * (Real.arccos s / 2) = Real.arccos s by ring, Real.cos_arccos hs.1.le hs1.le,
        Real.cos_sq'] at h2
      simp only [v]; linarith
    rw [← Real.sqrt_sq hsin_pos, hsq]
  have harc : Real.arcsin a = Real.arccos s / 2 :=
    hsin_eq ▸ Real.arcsin_sin (by linarith [Real.arccos_nonneg s, Real.pi_pos])
      (div_le_div_of_nonneg_right (Real.arccos_le_pi s) zero_le_two)
  rw [sphericalHalfDistSqSmooth, show (1 - s) / 2 = v by rfl, hint, harc, mul_pow, inv_pow, ha2,
    show 1 - s = 2 * v by simp only [v]; ring]
  field_simp [hv0.ne']

/-- Derivative of `Metric.sphericalHalfDistSqSmooth` at `s = 1` equals `-1`. -/
theorem hasDerivAt_sphericalHalfDistSqSmooth_one :
    HasDerivAt sphericalHalfDistSqSmooth (-1) 1 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-1 / 2) 1 := by
    simpa using ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)).div_const 2
  have hInt := (ψInt_hasDerivAt_aux ψKernel_contDiffOn
    (by norm_num : (1 - (1 : ℝ)) / 2 < 1)).comp 1 hlin
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)
  have h0 : (∫ u in (0 : ℝ)..1, ψKernel (0, u)) = 1 := by simp [ψKernel]
  refine (hsub.fun_mul (hInt.pow 2)).congr_deriv ?_; simp [Function.comp_def, h0]

/-- Derivative of `Metric.sphericalHalfDistSqSmooth` on `Ioo (-1 : ℝ) 1`. -/
theorem hasDerivAt_sphericalHalfDistSqSmooth_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt sphericalHalfDistSqSmooth (-Real.arccos s / √(1 - s ^ 2)) s := by
  have hev : sphericalHalfDistSqSmooth =ᶠ[𝓝 s] fun t ↦ (1 / 2 : ℝ) * Real.arccos t ^ 2 :=
    eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦
      sphericalHalfDistSqSmooth_eq_half_arccos_sq ⟨ht.1, ht.2.le⟩
  have hsqrt : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])).ne'
  refine (((((Real.hasDerivAt_arccos hs.1.ne' hs.2.ne).pow 2).const_mul
    (1 / 2 : ℝ)).congr_of_eventuallyEq hev)).congr_deriv ?_
  norm_num; field_simp [hsqrt]

private lemma iteratedDeriv_two_sphericalHalfDistSqSmooth_cos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    iteratedDeriv 2 sphericalHalfDistSqSmooth (Real.cos θ) =
      (1 - θ * Real.cos θ / Real.sin θ) / Real.sin θ ^ 2 := by
  have hs1 : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  have hs2 : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hev : deriv sphericalHalfDistSqSmooth =ᶠ[𝓝 (Real.cos θ)]
      fun t ↦ -Real.arccos t / √(1 - t ^ 2) :=
    eventually_of_mem (Ioo_mem_nhds hs1 hs2) fun t ht ↦
      (hasDerivAt_sphericalHalfDistSqSmooth_of_mem_Ioo ht).deriv
  have hnum : HasDerivAt (fun t : ℝ ↦ -Real.arccos t) (1 / √(1 - Real.cos θ ^ 2))
      (Real.cos θ) := by simpa using (Real.hasDerivAt_arccos hs1.ne' hs2.ne).fun_neg
  have hsq_pos : 0 < 1 - Real.cos θ ^ 2 := by nlinarith [hs1, hs2]
  have hden : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2))
      ((-2 * Real.cos θ) / (2 * √(1 - Real.cos θ ^ 2))) (Real.cos θ) :=
    (((hasDerivAt_const _ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (Real.cos θ))).congr_deriv
      (by simp)).sqrt hsq_pos.ne'
  have hdiv := (hnum.div hden (Real.sqrt_pos.2 hsq_pos).ne').congr_of_eventuallyEq hev
  have hsqrt : √(1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin_pos.le]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdiv.deriv, hsqrt, Real.arccos_cos hθ.1.le hθ.2.le]
  field_simp [hsin_pos.ne']

end SmoothExtension

/-! ### First and Second Variation and Hemisphere Identities -/

section Variation

private lemma sin_lt_self_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 1 < θ / Real.sin θ :=
  (one_lt_div (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).2 (Real.sin_lt hθ.1)

private lemma mul_cos_lt_sin_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    θ * Real.cos θ < Real.sin θ := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hf : ∀ t, HasDerivAt f (t * Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
      (by simp)
  have hmono : StrictMonoOn f (Icc 0 Real.pi) := strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hf t).deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  simpa [f] using hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1

private lemma one_sub_mul_cos_div_sin_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < 1 - θ * Real.cos θ / Real.sin θ :=
  sub_pos.2 ((div_lt_one (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).2 (mul_cos_lt_sin_of_mem_Ioo hθ))

private lemma ne_neg_of_inner_pos_of_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x q h : E} (hxh : 0 < ⟪x, h⟫) (hqh : 0 ≤ ⟪q, h⟫) : q ≠ -x := by
  rintro rfl; rw [inner_neg_left] at hqh; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Angle between distinct non-antipodal unit vectors lies strictly in `Ioo 0 Real.pi`. -/
theorem angle_mem_Ioo_of_norm_one {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hqx : q ≠ x) (hqnx : q ≠ -x) :
    InnerProductGeometry.angle x q ∈ Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg x q) ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi x q) ?_⟩
  · intro h0; obtain ⟨_, r, hr, hrq⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0.symm
    have hnorm : ‖q‖ = r * ‖x‖ := by rw [hrq, norm_smul, Real.norm_of_nonneg hr.le]
    rw [hx, hq, mul_one] at hnorm; exact hqx (by rw [hrq, ← hnorm, one_smul])
  · intro hpi; obtain ⟨_, r, hr, hrq⟩ := InnerProductGeometry.angle_eq_pi_iff.1 hpi
    have hnorm : ‖q‖ = (-r) * ‖x‖ := by rw [hrq, norm_smul, Real.norm_eq_abs, abs_of_neg hr]
    rw [hx, hq, mul_one] at hnorm; exact hqnx (by rw [hrq, show r = -1 by linarith, neg_one_smul])

private lemma cos_angle_eq_inner {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) :
    Real.cos (InnerProductGeometry.angle x q) = ⟪x, q⟫ := by
  rw [InnerProductGeometry.cos_angle, hx, hq, mul_one, div_one]

/-- Inner product of non-antipodal unit vectors `x` and `q` lies in `Ioc (-1 : ℝ) 1`. -/
theorem inner_sphere_mem_Ioc_of_ne_neg {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hqnx : q ≠ -x) : ⟪x, q⟫ ∈ Ioc (-1 : ℝ) 1 := by
  have hle : |⟪x, q⟫| ≤ 1 := by simpa [hx, hq] using abs_real_inner_le_norm x q
  refine ⟨lt_of_le_of_ne (abs_le.1 hle).1 fun heq ↦ hqnx ?_, (abs_le.1 hle).2⟩
  have hsq : ‖q + x‖ ^ 2 = 0 := by rw [norm_add_sq_real, hq, hx, real_inner_comm, ← heq]; ring
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

private lemma half_sphericalDist_sq_eventuallyEq_smooth {σ : ℝ → sphere (0 : E) 1}
    (hσc : ContinuousAt (fun t ↦ (σ t : E)) 0) {q : sphere (0 : E) 1}
    (hq0 : (q : E) ≠ -(σ 0 : E)) :
    (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) q ^ 2) =ᶠ[𝓝 0]
      fun t ↦ sphericalHalfDistSqSmooth ⟪(σ t : E), (q : E)⟫ := by
  have hmem : ⟪(σ 0 : E), (q : E)⟫ ∈ Ioi (-1 : ℝ) :=
    (inner_sphere_mem_Ioc_of_ne_neg (norm_eq_of_mem_sphere (σ 0))
      (norm_eq_of_mem_sphere q) hq0).1
  filter_upwards [(hσc.inner continuousAt_const).preimage_mem_nhds
    (isOpen_Ioi.mem_nhds hmem)] with t ht
  have hle : ⟪(σ t : E), (q : E)⟫ ≤ 1 := by
    simpa [norm_eq_of_mem_sphere (σ t), norm_eq_of_mem_sphere q] using
      real_inner_le_norm (σ t : E) (q : E)
  rw [sphericalDist_one, InnerProductGeometry.angle, norm_eq_of_mem_sphere (σ t),
    norm_eq_of_mem_sphere q, mul_one, div_one,
    sphericalHalfDistSqSmooth_eq_half_arccos_sq ⟨ht, hle⟩]

/-- Chain-rule identity relating the derivative of `Metric.sphericalHalfDistSqSmooth ⟪x, q⟫`
along a tangent vector `w` at `x` to `-⟪sphericalLogVec x q, w⟫`. -/
theorem deriv_sphericalHalfDistSqSmooth_inner_unit {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hqnx : q ≠ -x) {w : E} (hxw : ⟪x, w⟫ = 0) :
    deriv sphericalHalfDistSqSmooth ⟪x, q⟫ * ⟪w, q⟫ = -⟪sphericalLogVec x q, w⟫ := by
  by_cases hqx : q = x
  · subst hqx; rw [real_inner_self_eq_norm_sq, hx, one_pow,
      hasDerivAt_sphericalHalfDistSqSmooth_one.deriv, real_inner_comm, hxw, sphericalLogVec_self,
      inner_zero_left]; ring
  · set θ := InnerProductGeometry.angle x q
    have hθ := angle_mem_Ioo_of_norm_one hx hq hqx hqnx
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos : Real.cos θ = ⟪x, q⟫ := cos_angle_eq_inner hx hq
    rw [(hasDerivAt_sphericalHalfDistSqSmooth_of_mem_Ioo (hcos ▸ Real.mapsTo_cos_Ioo hθ)).deriv,
      ← hcos, Real.arccos_cos hθ.1.le hθ.2.le,
      show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin_pos.le, sphericalLogVec_of_ne hqx, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, hxw, mul_zero, sub_zero, real_inner_comm w q]
    ring

/-- At non-antipodal unit vectors `x` and `q`, `Metric.sphericalHalfDistSqSmooth` is `C²` at
`⟪x, q⟫`. -/
theorem contDiffAt_sphericalHalfDistSqSmooth_inner {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hqnx : q ≠ -x) :
    ContDiffAt ℝ 2 sphericalHalfDistSqSmooth ⟪x, q⟫ :=
  sphericalHalfDistSqSmooth_contDiffOn.contDiffAt
    (isOpen_Ioi.mem_nhds (inner_sphere_mem_Ioc_of_ne_neg hx hq hqnx).1)

/-- Along a `C²` unit-sphere curve `σ`, the half squared spherical distance to `q ≠ -σ 0` is
`C²` at `0`. -/
theorem contDiffAt_half_sphericalDist_sq_comp {σ : ℝ → sphere (0 : E) 1}
    (hσ : ContDiffAt ℝ 2 (fun t ↦ (σ t : E)) 0) {q : sphere (0 : E) 1}
    (hqx : (q : E) ≠ -(σ 0 : E)) :
    ContDiffAt ℝ 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) q ^ 2) 0 :=
  ((contDiffAt_sphericalHalfDistSqSmooth_inner (norm_eq_of_mem_sphere (σ 0))
      (norm_eq_of_mem_sphere q) hqx).comp 0
    (hσ.inner ℝ (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (q : E)) 0))).congr_of_eventuallyEq
    (by simpa [Function.comp_def] using
      half_sphericalDist_sq_eventuallyEq_smooth hσ.continuousAt hqx)

private lemma deriv_half_sphericalDist_sq_comp_zero {σ : ℝ → sphere (0 : E) 1}
    (hσ : ContDiffAt ℝ 2 (fun t ↦ (σ t : E)) 0) {q : sphere (0 : E) 1}
    (hqx : (q : E) ≠ -(σ 0 : E)) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) q ^ 2)
      (-⟪sphericalLogVec (σ 0 : E) (q : E), deriv (fun t ↦ (σ t : E)) 0⟫) 0 := by
  have hσ1 : DifferentiableAt ℝ (fun t ↦ (σ t : E)) 0 := hσ.differentiableAt two_ne_zero
  have hperp : ⟪(σ 0 : E), deriv (fun t ↦ (σ t : E)) 0⟫ = 0 := by
    have hc1 : HasDerivAt (fun t ↦ ‖(σ t : E)‖ ^ 2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; rw [norm_eq_of_mem_sphere (σ t), one_pow])
    linarith [hσ1.hasDerivAt.norm_sq.unique hc1]
  have hψd := (contDiffAt_sphericalHalfDistSqSmooth_inner (norm_eq_of_mem_sphere (σ 0))
    (norm_eq_of_mem_sphere q) hqx).differentiableAt two_ne_zero
  have hc : HasDerivAt (fun t ↦ ⟪(σ t : E), (q : E)⟫) ⟪deriv (fun t ↦ (σ t : E)) 0, (q : E)⟫ 0 := by
    simpa using hσ1.hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (q : E))
  have hcomp := (hψd.hasDerivAt.comp 0 hc).congr_of_eventuallyEq
    (half_sphericalDist_sq_eventuallyEq_smooth hσ.continuousAt hqx)
  rwa [deriv_sphericalHalfDistSqSmooth_inner_unit (norm_eq_of_mem_sphere (σ 0))
    (norm_eq_of_mem_sphere q) hqx hperp] at hcomp

/-- Second variation at `0` of half squared spherical distance to `q ≠ -σ 0` along any `C²`
unit-sphere curve `σ` with nonzero initial velocity. -/
theorem iteratedDeriv_two_half_sphericalDist_sq_comp_zero {σ : ℝ → sphere (0 : E) 1}
    (hσ : ContDiffAt ℝ 2 (fun t ↦ (σ t : E)) 0) {q : sphere (0 : E) 1}
    (hqx : (q : E) ≠ -(σ 0 : E)) (hvel : deriv (fun t ↦ (σ t : E)) 0 ≠ 0) :
    let x := (σ 0 : E); let u := deriv (fun t ↦ (σ t : E)) 0; let a := ‖u‖; let v := a⁻¹ • u
    let τ := iteratedDeriv 2 (fun t ↦ (σ t : E)) 0 + a ^ 2 • x
    iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (σ t) q ^ 2) 0 =
      (by classical exact if q = σ 0 then a ^ 2
        else
          let θ := InnerProductGeometry.angle x (q : E)
          a ^ 2 * (θ * Real.cos θ / Real.sin θ +
            (1 - θ * Real.cos θ / Real.sin θ) * (⟪(q : E), v⟫ ^ 2 / Real.sin θ ^ 2))) -
        ⟪sphericalLogVec x (q : E), τ⟫ := by
  classical
  intro x u a v τ
  have hσ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t ↦ (σ t : E)) t :=
    ((hσ.of_le one_le_two).eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
  have hperp_ev : (fun t ↦ ⟪(σ t : E), deriv (fun s ↦ (σ s : E)) t⟫) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hσ_ev] with t ht
    have hc1 : HasDerivAt (fun s ↦ ‖(σ s : E)‖ ^ 2) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [norm_eq_of_mem_sphere (σ s), one_pow])
    linarith [ht.hasDerivAt.norm_sq.unique hc1]
  have hσ1 := hσ.differentiableAt two_ne_zero
  have hσ2 := (hσ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hσ'' : ⟪x, iteratedDeriv 2 (fun t ↦ (σ t : E)) 0⟫ = -a ^ 2 := by
    have hd1 := hσ1.hasDerivAt.inner ℝ hσ2.hasDerivAt
    have hd0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hperp_ev
    have h0 := hd1.unique hd0
    rw [real_inner_self_eq_norm_sq] at h0; rw [iteratedDeriv_succ, iteratedDeriv_one]
    change ⟪x, deriv (deriv (fun t ↦ (σ t : E))) 0⟫ + a ^ 2 = 0 at h0; linarith
  have hxτ : ⟪x, τ⟫ = 0 := by
    simp only [τ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [norm_eq_of_mem_sphere (σ 0), one_pow, mul_one, hσ'', neg_add_cancel]
  have hxu : ⟪x, u⟫ = 0 := by simpa [x, u] using hperp_ev.self_of_nhds
  have hψ := contDiffAt_sphericalHalfDistSqSmooth_inner (norm_eq_of_mem_sphere (σ 0))
    (norm_eq_of_mem_sphere q) hqx
  have hc : ContDiffAt ℝ 2 (fun t ↦ ⟪(σ t : E), (q : E)⟫) 0 :=
    hσ.inner ℝ (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (q : E)) 0)
  have hc' : deriv (fun t ↦ ⟪(σ t : E), (q : E)⟫) 0 = ⟪u, (q : E)⟫ := by
    simpa [u] using (hσ1.hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (q : E))).deriv
  have hc'' : iteratedDeriv 2 (fun t ↦ ⟪(σ t : E), (q : E)⟫) 0 =
      ⟪iteratedDeriv 2 (fun t ↦ (σ t : E)) 0, (q : E)⟫ := by
    have hderiv_ev : deriv (fun t ↦ ⟪(σ t : E), (q : E)⟫) =ᶠ[𝓝 0]
        fun t ↦ ⟪deriv (fun s ↦ (σ s : E)) t, (q : E)⟫ :=
      hσ_ev.mono fun t ht ↦ by
        simpa using (ht.hasDerivAt.inner ℝ (hasDerivAt_const t (q : E))).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq]
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hσ2.hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (q : E))).deriv
  have hcomp := TauCeti.iteratedDeriv_two_comp hψ hc
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, fderiv_eq_smul_deriv] at hcomp
  simp only [smul_eq_mul] at hcomp
  rw [(half_sphericalDist_sq_eventuallyEq_smooth hσ.continuousAt hqx).iteratedDeriv_eq,
    show (sphericalHalfDistSqSmooth ∘ fun t ↦ ⟪(σ t : E), (q : E)⟫) =
      fun t ↦ sphericalHalfDistSqSmooth ⟪(σ t : E), (q : E)⟫ from rfl] at *
  rw [hcomp, hc', hc'']
  have hσ''_eq : iteratedDeriv 2 (fun t ↦ (σ t : E)) 0 = -a ^ 2 • x + τ := by
    simp only [τ, neg_smul]; abel
  have ha_pos : 0 < a := norm_pos_iff.2 hvel
  by_cases hqx' : q = σ 0
  · subst hqx'; simp only [ite_true]
    have hτ0 : ⟪τ, (σ 0 : E)⟫ = 0 := by rw [real_inner_comm]; exact hxτ
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (σ 0), one_pow, real_inner_comm x u, hxu,
      zero_mul, zero_mul, zero_add, hasDerivAt_sphericalHalfDistSqSmooth_one.deriv, hσ''_eq,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (σ 0), one_pow, mul_one, hτ0, add_zero, sphericalLogVec_self,
      inner_zero_left, sub_zero]
    ring
  · have hq_ne : (q : E) ≠ x := fun h ↦ hqx' (Subtype.ext h)
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hqx']
    set θ := InnerProductGeometry.angle x (q : E)
    have hθ := angle_mem_Ioo_of_norm_one (norm_eq_of_mem_sphere (σ 0))
      (norm_eq_of_mem_sphere q) hq_ne hqx
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos : Real.cos θ = ⟪x, (q : E)⟫ :=
      cos_angle_eq_inner (norm_eq_of_mem_sphere (σ 0)) (norm_eq_of_mem_sphere q)
    have hd1 : deriv sphericalHalfDistSqSmooth ⟪x, (q : E)⟫ = -θ / Real.sin θ := by
      rw [(hasDerivAt_sphericalHalfDistSqSmooth_of_mem_Ioo
          (hcos ▸ Real.mapsTo_cos_Ioo hθ)).deriv, ← hcos, Real.arccos_cos hθ.1.le hθ.2.le,
        show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq hsin_pos.le]
    have hd2 : iteratedDeriv 2 sphericalHalfDistSqSmooth ⟪x, (q : E)⟫ =
        (1 - θ * Real.cos θ / Real.sin θ) / Real.sin θ ^ 2 :=
      hcos ▸ iteratedDeriv_two_sphericalHalfDistSqSmooth_cos hθ
    have hτ_term : deriv sphericalHalfDistSqSmooth ⟪x, (q : E)⟫ * ⟪τ, (q : E)⟫ =
        -⟪sphericalLogVec x (q : E), τ⟫ :=
      deriv_sphericalHalfDistSqSmooth_inner_unit (norm_eq_of_mem_sphere (σ 0))
        (norm_eq_of_mem_sphere q) hqx hxτ
    have hux : ⟪u, (q : E)⟫ = a * ⟪(q : E), v⟫ := by
      simp only [v, real_inner_smul_right, real_inner_comm (q : E) u]; field_simp [ha_pos.ne']
    change ⟪u, (q : E)⟫ * ⟪u, (q : E)⟫ * iteratedDeriv 2 sphericalHalfDistSqSmooth ⟪x, (q : E)⟫ +
      ⟪iteratedDeriv 2 (fun t ↦ (σ t : E)) 0, (q : E)⟫ *
        deriv sphericalHalfDistSqSmooth ⟪x, (q : E)⟫ = _
    rw [hσ''_eq, inner_add_left, real_inner_smul_left, add_mul,
      mul_comm ⟪τ, (q : E)⟫ (deriv sphericalHalfDistSqSmooth ⟪x, (q : E)⟫), hτ_term, hd2, hd1,
      ← hcos, hux]
    field_simp [hsin_pos.ne']; ring

/-- Smoothness at `0` of `TauCeti.greatCircle x v hxv` coerced to `E`. -/
theorem contDiffAt_coe_greatCircle (x v : sphere (0 : E) 1) (hxv : ⟪(x : E), (v : E)⟫ = 0) :
    ContDiffAt ℝ 2 (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) 0 := by
  simp only [TauCeti.coe_greatCircle_apply]
  exact ((Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)).contDiffAt

/-- Along `TauCeti.greatCircle x v hxv`, half squared spherical distance to `q ≠ -x` is `C²`. -/
theorem contDiffAt_half_sphericalDist_sq_greatCircle (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hqx : (q : E) ≠ -(x : E)) :
    ContDiffAt ℝ 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2)
      0 :=
  contDiffAt_half_sphericalDist_sq_comp (contDiffAt_coe_greatCircle x v hxv)
    (by rw [TauCeti.greatCircle_zero]; exact hqx)

/-- First variation at `0` along `TauCeti.greatCircle x v hxv` is `-⟪sphericalLogVec x q, v⟫`. -/
theorem hasDerivAt_half_sphericalDist_sq_greatCircle (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hqx : (q : E) ≠ -(x : E)) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2)
      (-⟪sphericalLogVec (x : E) (q : E), (v : E)⟫) 0 := by
  have hd := deriv_half_sphericalDist_sq_comp_zero (contDiffAt_coe_greatCircle x v hxv)
    (by rw [TauCeti.greatCircle_zero]; exact hqx)
  have hderiv0 : deriv (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) 0 = (v : E) := by
    rw [TauCeti.deriv_coe_greatCircle]; simp
  rw [hderiv0, TauCeti.greatCircle_zero] at hd; exact hd

private lemma iteratedDeriv_two_greatCircle_eq (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hqx : (q : E) ≠ -(x : E)) :
    let θ := InnerProductGeometry.angle (x : E) (q : E)
    iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2)
        0 =
      (by classical exact if q = x then 1
        else θ * Real.cos θ / Real.sin θ +
          (1 - θ * Real.cos θ / Real.sin θ) * (⟪(q : E), (v : E)⟫ ^ 2 / Real.sin θ ^ 2)) := by
  classical
  have hderiv0 : deriv (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) 0 = (v : E) := by
    rw [TauCeti.deriv_coe_greatCircle]; simp
  have hv_ne : deriv (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) 0 ≠ 0 :=
    hderiv0 ▸ ne_zero_of_mem_unit_sphere v
  have h2 := iteratedDeriv_two_half_sphericalDist_sq_comp_zero (contDiffAt_coe_greatCircle x v hxv)
    (by rw [TauCeti.greatCircle_zero]; exact hqx) hv_ne
  have hσ'' : iteratedDeriv 2 (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) 0 = -(x : E) := by
    have hev : deriv (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) =
        fun t ↦ (-Real.sin t) • (x : E) + Real.cos t • (v : E) := funext fun t ↦ by
      rw [TauCeti.deriv_coe_greatCircle, TauCeti.coe_greatCircle_add_pi_div_two]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev]
    simpa using (((Real.hasDerivAt_sin 0).neg.smul_const (x : E)).add
      ((Real.hasDerivAt_cos 0).smul_const (v : E))).deriv
  have ha : ‖deriv (fun t ↦ (TauCeti.greatCircle x v hxv t : E)) 0‖ = 1 := by
    rw [hderiv0, norm_eq_of_mem_sphere v]
  simp only [hderiv0, hσ'', TauCeti.greatCircle_zero] at h2; simpa [ha] using h2

/-- Second variation along a unit-speed great circle at `q = x`: equals `1`. -/
theorem iteratedDeriv_two_half_sphericalDist_sq_greatCircle_self (x v : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) :
    iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) x ^ 2)
        0 = 1 := by
  have hnx : (x : E) ≠ -(x : E) := fun h0 ↦ ne_zero_of_mem_unit_sphere x <|
    (smul_eq_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).1
      (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h0)
  simpa using iteratedDeriv_two_greatCircle_eq x v x hxv hnx

/-- Second variation along a unit-speed great circle at `q ≠ x` (`q ≠ -x`). -/
theorem iteratedDeriv_two_half_sphericalDist_sq_greatCircle_of_ne (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hqx : q ≠ x) (hqnx : (q : E) ≠ -(x : E)) :
    iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2)
        0 =
      let θ := InnerProductGeometry.angle (x : E) (q : E)
      θ * Real.cos θ / Real.sin θ +
        (1 - θ * Real.cos θ / Real.sin θ) * (⟪(q : E), (v : E)⟫ ^ 2 / Real.sin θ ^ 2) := by
  classical
  simpa [ite_eq_right_iff.2 fun h ↦ absurd h hqx] using
    iteratedDeriv_two_greatCircle_eq x v q hxv hqnx

/-- Hemisphere cancellation identity at `q = x` in `0 < ⟪(x : E), h⟫`: equals `1`. -/
theorem hemisphere_cancellation_self {h : E} (x v : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hxh : 0 < ⟪(x : E), h⟫) :
    iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) x ^ 2)
        0 + ⟪sphericalLogVec (x : E) (x : E), h⟫ / ⟪(x : E), h⟫ = 1 := by
  have hterm : ⟪sphericalLogVec (x : E) (x : E), h⟫ / ⟪(x : E), h⟫ = 0 :=
    (div_eq_iff hxh.ne').2 (by rw [sphericalLogVec_self, inner_zero_left, zero_mul])
  rw [iteratedDeriv_two_half_sphericalDist_sq_greatCircle_self, hterm, add_zero]

/-- Hemisphere cancellation identity at `q ≠ x`: adding `⟪sphericalLogVec x q, h⟫ / ⟪x, h⟫`
cancels `θ * cos θ / sin θ` identically. -/
theorem hemisphere_cancellation_of_ne {h : E} (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hqx : q ≠ x) (hxh : 0 < ⟪(x : E), h⟫)
    (hqh : 0 ≤ ⟪(q : E), h⟫) :
    iteratedDeriv 2 (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2)
        0 + ⟪sphericalLogVec (x : E) (q : E), h⟫ / ⟪(x : E), h⟫ =
      let θ := InnerProductGeometry.angle (x : E) (q : E)
      (1 - θ * Real.cos θ / Real.sin θ) * (⟪(q : E), (v : E)⟫ ^ 2 / Real.sin θ ^ 2) +
        (θ / Real.sin θ) * (⟪(q : E), h⟫ / ⟪(x : E), h⟫) := by
  have hqnx := ne_neg_of_inner_pos_of_inner_nonneg hxh hqh
  have hq_ne : (q : E) ≠ (x : E) := fun h' ↦ hqx (Subtype.ext h')
  rw [iteratedDeriv_two_half_sphericalDist_sq_greatCircle_of_ne x v q hxv hqx hqnx,
    sphericalLogVec_of_ne hq_ne, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  set θ := InnerProductGeometry.angle (x : E) (q : E); dsimp only
  rw [cos_angle_eq_inner (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere q)]
  have hθ :=
    angle_mem_Ioo_of_norm_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere q) hq_ne hqnx
  field_simp [hxh.ne', (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']; ring

/-- Nonnegativity of the hemisphere cancellation sum for `q` in the closed hemisphere. -/
theorem hemisphere_cancellation_nonneg {h : E} (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hxh : 0 < ⟪(x : E), h⟫) (hqh : 0 ≤ ⟪(q : E), h⟫) :
    0 ≤ iteratedDeriv 2
        (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2) 0 +
      ⟪sphericalLogVec (x : E) (q : E), h⟫ / ⟪(x : E), h⟫ := by
  by_cases hqx : q = x
  · subst q; rw [hemisphere_cancellation_self x v hxv hxh]; exact zero_le_one
  · rw [hemisphere_cancellation_of_ne x v q hxv hqx hxh hqh]
    have hθ := angle_mem_Ioo_of_norm_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere q)
      (fun h' ↦ hqx (Subtype.ext h')) (ne_neg_of_inner_pos_of_inner_nonneg hxh hqh)
    have h1 := (one_sub_mul_cos_div_sin_pos hθ).le
    have h2 := div_nonneg (sq_nonneg ⟪(q : E), (v : E)⟫)
      (sq_nonneg (Real.sin (InnerProductGeometry.angle (x : E) (q : E))))
    have h3 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le; have h4 := hθ.1.le; positivity

/-- Strict positivity of the hemisphere cancellation sum whenever `0 < ⟪(q : E), h⟫`. -/
theorem hemisphere_cancellation_pos {h : E} (x v q : sphere (0 : E) 1)
    (hxv : ⟪(x : E), (v : E)⟫ = 0) (hxh : 0 < ⟪(x : E), h⟫) (hqh : 0 < ⟪(q : E), h⟫) :
    0 < iteratedDeriv 2
        (fun t ↦ (1 / 2 : ℝ) * sphericalDist 1 (TauCeti.greatCircle x v hxv t) q ^ 2) 0 +
      ⟪sphericalLogVec (x : E) (q : E), h⟫ / ⟪(x : E), h⟫ := by
  by_cases hqx : q = x
  · subst q; rw [hemisphere_cancellation_self x v hxv hxh]; exact zero_lt_one
  · rw [hemisphere_cancellation_of_ne x v q hxv hqx hxh hqh.le]
    have hθ := angle_mem_Ioo_of_norm_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere q)
      (fun h' ↦ hqx (Subtype.ext h')) (ne_neg_of_inner_pos_of_inner_nonneg hxh hqh.le)
    have h1 := (one_sub_mul_cos_div_sin_pos hθ).le
    have h2 := div_nonneg (sq_nonneg ⟪(q : E), (v : E)⟫)
      (sq_nonneg (Real.sin (InnerProductGeometry.angle (x : E) (q : E))))
    have h3 := mul_pos (div_pos hθ.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) (div_pos hqh hxh)
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1 h2) h3

/-- Radial inward drift inequality: `⟪q, h⟫ - ⟪x, h⟫ ≤ ⟪sphericalLogVec x q, h⟫`. -/
theorem inner_sphericalLogVec_ge_sub {x q h : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hxh : 0 < ⟪x, h⟫) (hqh : 0 ≤ ⟪q, h⟫) :
    ⟪q, h⟫ - ⟪x, h⟫ ≤ ⟪sphericalLogVec x q, h⟫ := by
  by_cases hqx : q = x
  · subst hqx; simp
  · have hθ := angle_mem_Ioo_of_norm_one hx hq hqx (ne_neg_of_inner_pos_of_inner_nonneg hxh hqh)
    set θ := InnerProductGeometry.angle x q
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos : Real.cos θ = ⟪x, q⟫ := cos_angle_eq_inner hx hq
    rw [sphericalLogVec_of_ne hqx, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      ← hcos]
    have h1 := le_mul_of_one_le_left hqh (sin_lt_self_of_mem_Ioo hθ).le
    have h2 := mul_le_of_le_one_left hxh.le
      ((div_le_one hsin_pos).2 (mul_cos_lt_sin_of_mem_Ioo hθ).le)
    calc ⟪q, h⟫ - ⟪x, h⟫ ≤ (θ / Real.sin θ) * ⟪q, h⟫ - (θ * Real.cos θ / Real.sin θ) * ⟪x, h⟫ :=
          sub_le_sub h1 h2
      _ = (θ / Real.sin θ) * (⟪q, h⟫ - Real.cos θ * ⟪x, h⟫) := by ring

end Variation

end Metric
